package certkit

import (
	"errors"
	"fmt"
	"reflect"
)

// FlushChecked flushes w (for example a *tabwriter.Writer or *bufio.Writer)
// and returns any flush or underlying write error instead of discarding it.
// A nil writer is an error, including a typed nil of any nilable kind
// (pointer, slice, map, func, chan, or interface).
func FlushChecked(w interface{ Flush() error }) error {
	if w == nil {
		return errors.New("flush: nil writer")
	}
	switch v := reflect.ValueOf(w); v.Kind() {
	case reflect.Chan, reflect.Func, reflect.Interface, reflect.Map, reflect.Pointer, reflect.Slice:
		if v.IsNil() {
			return errors.New("flush: nil writer")
		}
	}
	if err := w.Flush(); err != nil {
		return fmt.Errorf("flush: %w", err)
	}
	return nil
}
