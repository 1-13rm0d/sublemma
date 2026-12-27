module

@[expose] public section

set_option autoImplicit false

namespace Sublemma.Data.SparseGridWindow

/-- Sliding-window membership test for index `j` in the half-open window `[w0, w0 + wl)`. -/
def inWindow (w0 wl j : Nat) : Bool :=
  decide (w0 ≤ j ∧ j < w0 + wl)

/-- Active-cell predicate for a 3-index sparse grid `(i, j, t)` whose second coordinate `j`
is restricted by `window i t = (w0, wl)`. -/
def active (window : Nat → Nat → Nat × Nat) (i j t : Nat) : Bool :=
  let (w0, wl) := window i t
  inWindow w0 wl j

/-- Filtered active core of a 3-index sparse grid list. -/
def core (window : Nat → Nat → Nat × Nat) (grid : List (Nat × Nat × Nat)) :
    List (Nat × Nat × Nat) :=
  grid.filter (fun z => active window z.1 z.2.1 z.2.2)

/-- Every element of a filtered sparse core satisfies the active-window predicate. -/
theorem mem_core_active {window : Nat → Nat → Nat × Nat} {grid : List (Nat × Nat × Nat)}
    {z : Nat × Nat × Nat} (hz : z ∈ core window grid) :
    active window z.1 z.2.1 z.2.2 = true :=
  (List.mem_filter.mp hz).2

/-- Every element of a filtered sparse core belongs to the underlying grid list. -/
theorem mem_core_grid {window : Nat → Nat → Nat × Nat} {grid : List (Nat × Nat × Nat)}
    {z : Nat × Nat × Nat} (hz : z ∈ core window grid) :
    z ∈ grid :=
  (List.mem_filter.mp hz).1

/-- Extract the exact lower and upper index bounds from `active window i j t = true`
once `window i t = (w0, wl)` is evaluated. -/
theorem active_bounds {window : Nat → Nat → Nat × Nat} {i j t w0 wl : Nat}
    (hw : window i t = (w0, wl))
    (ha : active window i j t = true) :
    w0 ≤ j ∧ j < w0 + wl := by
  unfold active inWindow at ha
  rw [hw] at ha
  exact of_decide_eq_true ha

/-- Direct index bounds for any element `z ∈ core window grid` given `window z.1 z.2.2 = (w0, wl)`. -/
theorem mem_core_bounds {window : Nat → Nat → Nat × Nat} {grid : List (Nat × Nat × Nat)}
    {z : Nat × Nat × Nat} {w0 wl : Nat}
    (hz : z ∈ core window grid)
    (hw : window z.1 z.2.2 = (w0, wl)) :
    w0 ≤ z.2.1 ∧ z.2.1 < w0 + wl :=
  active_bounds hw (mem_core_active hz)

/-- An empty window `(w0, 0)` rules out membership in the filtered sparse core. -/
theorem not_mem_core_of_empty_window {window : Nat → Nat → Nat × Nat}
    {grid : List (Nat × Nat × Nat)} {z : Nat × Nat × Nat} {w0 : Nat}
    (hz : z ∈ core window grid)
    (hw : window z.1 z.2.2 = (w0, 0)) :
    False := by
  have ⟨hlo, hhi⟩ := mem_core_bounds hz hw
  omega

/-- Generic `List.mem_filter` sliding-window bound for any element type `α` with
coordinate extractor `coord : α → Nat` and window function `window : α → Nat × Nat`. -/
theorem mem_filter_window_bounds {α : Type} {xs : List α} {coord : α → Nat}
    {window : α → Nat × Nat} {x : α} {w0 wl : Nat}
    (hx : x ∈ xs.filter (fun a => let (a0, al) := window a; inWindow a0 al (coord a)))
    (hw : window x = (w0, wl)) :
    w0 ≤ coord x ∧ coord x < w0 + wl := by
  have hact := (List.mem_filter.mp hx).2
  rw [hw] at hact
  exact of_decide_eq_true hact

end Sublemma.Data.SparseGridWindow
