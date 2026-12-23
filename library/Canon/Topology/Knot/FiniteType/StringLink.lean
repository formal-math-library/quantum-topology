import Canon.Knot.MilnorMu
import Canon.Topology.Knot.FiniteType.WeightSystem
import Canon.Topology.Knot.StringLink.Monoid.Core
import Canon.Topology.Knot.StringLink.LowerCentral
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Nilpotent

noncomputable section

open scoped Manifold

namespace FreeGroup

variable {ι : Type*} [DecidableEq ι]

def magnusWordCoeff : List (ι × Bool) → List ι → ℤ
  | [], J => if J = [] then 1 else 0
  | (j, b) :: w, J => ((List.range (J.length + 1)).map fun r =>
      if (J.take r).all (fun i => decide (i = j)) then
        (if b then (if r ≤ 1 then 1 else 0) else (-1) ^ r) * magnusWordCoeff w (J.drop r)
      else 0).sum

def magnusCoeff (J : List ι) (w : FreeGroup ι) : ℤ := magnusWordCoeff w.toWord J

end FreeGroup

/-- The values of Milnor's number `μ(i₁ ⋯ i_s j)` of a link `γ` of `n` oriented circles in the
three-sphere, for the sequence `I = i₁ ⋯ i_s j` of its components.

The component `j` is read as an element of the group of the link, the fundamental group of the
complement of all components: as its longitude, a parallel copy with linking number zero with the
component itself.  So the index `j` may occur among `i₁, …, i_s`, as in `μ(1122)`.  The longitude is
written as a word in the meridians, modulo commutators of length `s + 1`, and `μ(i₁ ⋯ i_s j)` is the
coefficient of `X_{i₁} ⋯ X_{i_s}` in the Magnus expansion of this word.  It depends on the base
point, the paths and the words that are chosen; the set collects the numbers for all choices, and it
has one element where Milnor's number is an invariant of the link.  The words are those of
`Knot.IsMilnorWords` and the number is `Knot.milnorMu`.

The meridian of the component `j` is a letter of these words too.  Where `j` does not occur among
`i₁, …, i_s`, setting this letter to `1` gives the source's word and the same coefficient.  The
number of a sequence of fewer than two indices is `0`.

See more: ohtsuki-problems-invariants p.37
Convention: the source reads the last component as a loop in the complement of the others, so that its index may not occur among `i₁, …, i_s`; here it is the longitude in the group of the whole link, as Milnor has it. Where the index does not occur, the coefficient is that of the source. -/
def LinkPattern.Link.milnorMuValues {n : ℕ}
    (γ : (LinkPattern.ofCircles n :
      LinkPattern (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).Link)
    (I : List (Fin n)) : Set ℤ :=
  {μ | ∃ w : Fin n → FreeGroup (Fin n),
    Knot.IsMilnorWords (fun i t => γ.toFun (.inl ⟨i, Circle.exp t⟩)) I.length w ∧
      Knot.milnorMu w I = μ}

namespace Khovanov.PlaneDiagram

def component (D : PlaneDiagram) (i : Fin D.n) : PlaneDiagram where
  n := 1
  toFun _ := D.toFun i
  smooth _ := D.smooth i
  periodic _ := D.periodic i
  eq _ _ s t h := ⟨Subsingleton.elim _ _, (D.eq i i s t h).2⟩
  deriv_ne_zero _ := D.deriv_ne_zero i
  no_triple _ _ _ := D.no_triple i i i
  transverse _ _ := D.transverse i i
  finite := D.finite.subset fun _ ⟨_, _, s, t, h⟩ => ⟨i, i, s, t, h⟩

def ohyamaDelta1 (D : PlaneDiagram) : ℤ := if D.n = 0 then 0 else D.conwayCoeff (D.n - 1)

def ohyamaDelta2 (D : PlaneDiagram) : ℤ :=
  D.conwayCoeff (D.n + 1) - D.ohyamaDelta1 * ∑ i, (D.component i).conwayCoeff 2

end Khovanov.PlaneDiagram
