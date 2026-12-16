package strictjson

import (
	"errors"
	"fmt"
	"net/url"
	"regexp"
	"strings"
)

var embeddedURLPattern = regexp.MustCompile(`[a-zA-Z][a-zA-Z0-9+.-]*://[^\s"'<>]+`)

// RedactURL strips userinfo credentials, query-string parameters, and URL
// fragments from raw so secrets embedded in URLs are never echoed in logs or
// error messages. Malformed URLs fail closed and never echo raw credentials or
// query strings.
func RedactURL(raw string) string {
	if raw == "" {
		return ""
	}
	u, err := url.Parse(raw)
	if err == nil && (u.Scheme != "" || u.Host != "" || u.User != nil || u.RawQuery != "" || u.ForceQuery || u.Fragment != "" || u.RawFragment != "") {
		if u.Opaque != "" {
			return "<redacted-url>"
		}
		hadUser := u.User != nil
		hadQuery := u.RawQuery != "" || u.ForceQuery
		hadFrag := u.Fragment != "" || u.RawFragment != ""

		clean := *u
		clean.User = nil
		clean.RawQuery = ""
		clean.ForceQuery = false
		clean.Fragment = ""
		clean.RawFragment = ""

		out := clean.String()
		if hadUser && clean.Scheme != "" && clean.Host != "" {
			prefix := clean.Scheme + "://"
			if strings.HasPrefix(out, prefix) {
				out = prefix + "<redacted>@" + strings.TrimPrefix(out, prefix)
			}
		} else if hadUser && strings.HasPrefix(out, "//") {
			out = "//<redacted>@" + strings.TrimPrefix(out, "//")
		}
		if hadQuery {
			out += "?<redacted>"
		}
		if hadFrag {
			out += "#<redacted>"
		}
		return out
	}
	return redactMalformedURL(raw)
}

func redactMalformedURL(raw string) string {
	schemeIdx := strings.Index(raw, "://")
	if schemeIdx <= 0 {
		return "<redacted-url>"
	}
	scheme := raw[:schemeIdx]
	rest := raw[schemeIdx+3:]

	hasFrag := false
	if idx := strings.IndexByte(rest, '#'); idx >= 0 {
		rest = rest[:idx]
		hasFrag = true
	}
	hasQuery := false
	if idx := strings.IndexByte(rest, '?'); idx >= 0 {
		rest = rest[:idx]
		hasQuery = true
	}

	atIdx := strings.LastIndexByte(rest, '@')
	slashIdx := strings.IndexByte(rest, '/')
	if atIdx >= 0 && slashIdx >= 0 && slashIdx < atIdx {
		return "<redacted-url>"
	}
	authority := rest
	pathPart := ""
	if slashIdx >= 0 {
		authority = rest[:slashIdx]
		pathPart = rest[slashIdx:]
	}
	if at := strings.LastIndexByte(authority, '@'); at >= 0 {
		authority = "<redacted>@" + authority[at+1:]
	}

	out := scheme + "://" + authority + pathPart
	if hasQuery {
		out += "?<redacted>"
	}
	if hasFrag {
		out += "#<redacted>"
	}
	return out
}

// RedactURLsInString replaces any embedded scheme://... URLs in s with their
// redacted forms.
func RedactURLsInString(s string) string {
	return embeddedURLPattern.ReplaceAllStringFunc(s, func(match string) string {
		trimmed := strings.TrimRight(match, ",;.)]")
		suffix := match[len(trimmed):]
		return RedactURL(trimmed) + suffix
	})
}

type redactedError struct {
	msg   string
	cause error
}

func (e *redactedError) Error() string { return e.msg }
func (e *redactedError) Unwrap() error { return e.cause }

type redactedMultiError struct {
	msg    string
	causes []error
}

func (e *redactedMultiError) Error() string   { return e.msg }
func (e *redactedMultiError) Unwrap() []error { return e.causes }

// RedactError returns an error with any URL userinfo, query-string secrets, and
// fragments redacted from *url.Error values and embedded URL strings. It
// preserves *url.Error (as a sanitized copy), Unwrap() error and
// Unwrap() []error chains, and unchanged underlying sentinel or typed errors
// (such as context.DeadlineExceeded or *net.OpError) for errors.Is and
// errors.As; outer wrapper errors whose own text or children required
// redaction are replaced with redacted wrappers so unredacted outer structs
// cannot leak secrets.
func RedactError(err error) error {
	out, _ := redactError(err)
	return out
}

func redactError(err error) (error, bool) {
	if err == nil {
		return nil, false
	}
	if urlErr, ok := err.(*url.Error); ok {
		safeURL := RedactURL(urlErr.URL)
		safeInner, innerChanged := redactError(urlErr.Err)
		if safeURL == urlErr.URL && !innerChanged {
			return urlErr, false
		}
		return &url.Error{
			Op:  urlErr.Op,
			URL: safeURL,
			Err: safeInner,
		}, true
	}
	if multi, ok := err.(interface{ Unwrap() []error }); ok {
		rawKids := multi.Unwrap()
		kids := make([]error, len(rawKids))
		changed := false
		for i, kid := range rawKids {
			var kidChanged bool
			kids[i], kidChanged = redactError(kid)
			if kidChanged {
				changed = true
			}
		}
		origMsg := err.Error()
		redactedMsg := RedactURLsInString(origMsg)
		if !changed && redactedMsg == origMsg {
			return err, false
		}
		return &redactedMultiError{
			msg:    redactedMsg,
			causes: kids,
		}, true
	}

	origMsg := err.Error()
	redactedMsg := RedactURLsInString(origMsg)
	if inner := errors.Unwrap(err); inner != nil {
		safeInner, innerChanged := redactError(inner)
		if redactedMsg == origMsg && !innerChanged {
			return err, false
		}
		return &redactedError{
			msg:   redactedMsg,
			cause: safeInner,
		}, true
	}
	if redactedMsg == origMsg {
		return err, false
	}
	return &redactedError{msg: redactedMsg}, true
}

// FormatHTTPError formats an HTTP operation error with rawURL and err redacted
// so URL userinfo and query-string secrets cannot leak.
func FormatHTTPError(op, rawURL string, err error) error {
	safeURL := RedactURL(rawURL)
	if err == nil {
		return fmt.Errorf("%s %s", op, safeURL)
	}
	return fmt.Errorf("%s %s: %w", op, safeURL, RedactError(err))
}
