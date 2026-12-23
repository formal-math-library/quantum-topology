import Canon.Diagram.Circle
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# The Lando graph of a Kauffman state

A Kauffman state turns a link diagram into circles, and each crossing leaves a chord between the two
arcs that replace it.  The chords with both ends on one circle are the vertices of the Lando graph,
which has an edge when the ends of two chords alternate on the circle.

## Main definitions

* `Published2.LandoGraph.Interlaced D s c c'`: the ends of the chords of two crossings alternate.
* `Published2.LandoGraph.graph D s`: the Lando graph.
-/

namespace Published2.LandoGraph

open Diagram

/-- The chords of the crossings `c` and `c'` are **interlaced** in the state `s` of the link diagram
`D`: a trip once around a circle of the state, beginning at `c`, comes past `c'`, then again past
`c`, and then again past `c'`.

See more: standard notion (J. González-Meneses, P. Manchón, M. Silvero, A geometric description of the extreme Khovanov cohomology) -/
def Interlaced (D : PD) (s : D.State) (c c' : D.Crossing) : Prop :=
  ∃ (d : D.Dart) (i j k : ℕ), 0 < i ∧ i < j ∧ j < k ∧
    k < Function.minimalPeriod (D.smooth s ∘ D.edge) d ∧ d.1 = c ∧
    ((D.smooth s ∘ D.edge)^[i] d).1 = c' ∧ ((D.smooth s ∘ D.edge)^[j] d).1 = c ∧
    ((D.smooth s ∘ D.edge)^[k] d).1 = c'

theorem Interlaced.symm {D : PD} {s : D.State} {c c' : D.Crossing} (h : Interlaced D s c c') :
    Interlaced D s c' c := by
  obtain ⟨d, i, j, k, hi, hij, hjk, hk, h1, h2, h3, h4⟩ := h
  have hd := Function.minimalPeriod_pos_iff_mem_periodicPts.1 (Nat.zero_lt_of_lt hk)
  refine ⟨_, j - i, k - i, Function.minimalPeriod (D.smooth s ∘ D.edge) d - i, by omega, by omega,
    by omega, ?_, h2, ?_, ?_, ?_⟩
  · rw [Function.minimalPeriod_apply_iterate hd]
    omega
  · rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
  · rwa [← Function.iterate_add_apply, Nat.sub_add_cancel (hij.trans hjk).le]
  · rwa [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), Function.iterate_minimalPeriod]

/-- The **Lando graph** of a state `s` of the link diagram `D`. Its vertices are the crossings whose
two smoothing arcs lie on one circle of the state, and it has an edge between two different
crossings when their chords are interlaced.

See more: standard notion (J. González-Meneses, P. Manchón, M. Silvero, A geometric description of the extreme Khovanov cohomology) -/
def graph (D : PD) (s : D.State) :
    SimpleGraph {c : D.Crossing // D.dartCircle s (c, 0) = D.dartCircle s (c, 2)} where
  Adj c c' := c ≠ c' ∧ Interlaced D s c c'
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end Published2.LandoGraph
