import Canon.Knot.LabelledGraph
import Mathlib.Data.Set.Card

/-!
# Great webs

A set of vertices of one sign that is nearly closed under the edges, with all other vertices on
one side of those edges, carries a Scharlemann cycle.
-/

namespace Knot.LabelledGraph

/-- A great web contains a Scharlemann cycle.  Let a finite labelled graph be drawn on a surface,
so that `face` gives the face of each corner, every simple cycle separates the faces, and the
faces are connected across the edges.  Let `L` be a nonempty set of vertices of one sign and `A`
a set of edges, given by their endpoints, that all have both ends in `L`, such that fewer than `m`
endpoints at vertices of `L` are outside `A`.  Suppose that all corners at vertices outside `L`
lie in one region of the surface cut along `A`.  Then some vertices of `L` and some label form a
Scharlemann cycle.

Catalogue: qt-thm-w-port-exists-scharlemann-cycle-of-inner
Convention: a labelled graph obeys the parity rule, without which our reading of the text fails in Lean (two positive vertices, each label joined to itself); the surface is given only by the faces of the corners. -/
theorem exists_isScharlemannCycle_of_greatWeb {V F : Type*} [Finite V] [Finite F] {m : ℕ}
    [NeZero m] (Γ : LabelledGraph V m) (face : V × ZMod m → F) (hface : Γ.IsFaceMap face)
    (hsep : Γ.CyclesSeparate face) (hconn : ∀ c c', Γ.SameRegion face ∅ (face c) (face c'))
    {L : Set V} (hL : L.Nonempty) (hsign : ∀ v ∈ L, ∀ w ∈ L, Γ.vertexSign v = Γ.vertexSign w)
    {A : Set (V × ZMod m)} (hA : ∀ d ∈ A, Γ.partner d ∈ A) (hAL : ∀ d ∈ A, d.1 ∈ L)
    (hexit : {d : V × ZMod m | d.1 ∈ L ∧ d ∉ A}.ncard < m)
    (hgreat : ∀ c c' : V × ZMod m, c.1 ∉ L → c'.1 ∉ L → Γ.SameRegion face A (face c) (face c')) :
    ∃ (p : ℕ) (_ : NeZero p) (v : ZMod p → V) (i : ZMod m),
      Γ.IsScharlemannCycle face L v i :=
  sorry

end Knot.LabelledGraph
