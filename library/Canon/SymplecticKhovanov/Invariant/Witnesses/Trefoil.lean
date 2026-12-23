/-
The conventions of the theorem of Abouzaid and Smith, checked on the trefoil.
-/
import Canon.Lemmas.Supplements.SymplecticKhovanov.CochainCohomology
import Canon.Lemmas.Khovanov.MirrorHomology
import Canon.SymplecticKhovanov.Invariant.Sanity

/-!
# The trefoil and the theorem of Abouzaid and Smith

In the comparison of symplectic Khovanov cohomology with Khovanov homology two signs are a matter of
convention, that of the crossings of the closure of a braid and that of the quantum degree.  Seidel
and Smith find the cohomology of the left-handed trefoil by geometry.  The library has the same
groups for it, and they are Khovanov's for one choice of the signs alone.

## Main result

* `SymplecticKhovanov.cohomology_leftTrefoil`
-/

open scoped DirectSum
open Braid Diagram Diagram.Example KhovanovB KhovanovB.BasicSanity KhovanovB.HomologySanity Module

namespace SymplecticKhovanov

/-- The bidegrees of the Khovanov homology of the two trefoils. -/
private def bidegrees : Bool → List (ℤ × ℤ)
  | true => [(0, 1), (0, 3), (2, 5), (3, 9)]
  | false => [(0, -1), (0, -3), (-2, -5), (-3, -9)]

/-- Three equal crossings on two strands. -/
private def word (b : Bool) : List (Fin (2 - 1) × Bool) := [(0, b), (0, b), (0, b)]

/-- The orientation of the mirror image of the trefoil. -/
private def mirrorOrientation : BasicSanity.trefoil.mirror.Orientation :=
  ⟨trefoilOrientation.out, trefoilOrientation.out_edge, trefoilOrientation.out_opp,
    trefoilOrientation.loopDir⟩

private theorem finrank_homology_closure (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (b : Bool)
    (i j : ℤ) : finrank F (homology F (closureDiagram (word b)) (closureOrientation (word b)) i j) =
      if (i, j) ∈ bidegrees b then 1 else 0 := by
  cases b
  · rw [(homology_isoCarrying_diagram F BasicSanity.trefoil.mirror (closureDiagram (word false))
      mirrorOrientation (closureOrientation (word false)) (by decide +kernel) i j).some.finrank_eq,
      finrank_homology_mirror F trefoilOrientation mirrorOrientation rfl,
      (InvariantTest.finrank_homology_trefoil F h2 (-i) (-j)).2]
    refine if_congr ?_ rfl rfl
    simp only [bidegrees, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    omega
  · rw [(homology_isoCarrying_diagram F BasicSanity.trefoil (closureDiagram (word true))
      trefoilOrientation (closureOrientation (word true)) (by decide +kernel) i j).some.finrank_eq,
      (InvariantTest.finrank_homology_trefoil F h2 i j).2]
    rfl

private theorem finrank_directSum_closure (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (b : Bool)
    (j : ℤ → ℤ) :
    finrank F
        (⨁ i : ℤ, homology F (closureDiagram (word b)) (closureOrientation (word b)) i (j i)) =
      ∑ i ∈ ({-3, -2, 0, 2, 3} : Finset ℤ), if (i, j i) ∈ bidegrees b then 1 else 0 := by
  have (i : ℤ) : Module.Finite F
      (homology F (closureDiagram (word b)) (closureOrientation (word b)) i (j i)) :=
    finiteDimensional_homology F _ _ _
  rw [finrank_directSum_of_subsingleton _ {-3, -2, 0, 2, 3} fun i hi => ?_]
  · exact Finset.sum_congr rfl fun i _ => finrank_homology_closure F h2 b i (j i)
  · rw [← finrank_zero_iff (R := F), finrank_homology_closure F h2, if_neg]
    cases b <;> simp only [bidegrees, Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false] at hi ⊢ <;> omega

/-- **The trefoil fixes the conventions.**  The symplectic Khovanov cohomology of the left-handed
trefoil, the closure of three negative crossings on two strands, has the dimensions of
`H^{k-1}(S²) ⊕ H^{k-3}(ℝP³)` over a field of characteristic zero, as Seidel and Smith find by
geometry.  It is the sum of the Khovanov homology groups of bidegrees `(i, i - k)` of this closure;
with the bidegrees `(i, k - i)`, with positive crossings or with both it is not. -/
theorem cohomology_leftTrefoil (F : Type) [Field F] [CharZero F]
    (D : InvariantData 2 (BraidGroup.σ 0 ^ 3)⁻¹) (V : ℤ → ModuleCat.{0} F)
    (hV : D.IsCohomologyOver F V) :
    (∀ k, finrank F (V k) = if k = 1 ∨ k = 6 then 1 else if k = 3 then 2 else 0) ∧
      ∀ positive rising : Bool, (∀ k, Nonempty (V k ≃ₗ[F] ⨁ i : ℤ,
        homology F (@closureDiagram 2 [(0, positive), (0, positive), (0, positive)])
          (@closureOrientation 2 [(0, positive), (0, positive), (0, positive)]) i
            (if rising then i - k else k - i))) ↔ positive = false ∧ rising = true := by
  have hword : ∀ β, BraidGroup.mk 2 (FreeGroup.mk (word false)) = β → ∀ D : InvariantData 2 β,
      D.IsCohomologyOver F V → ∀ k, Nonempty (V k ≃ₗ[F] ⨁ i : ℤ,
        homology F (closureDiagram (word false)) (closureOrientation (word false)) i (i - k)) := by
    rintro _ rfl D hV k
    have ⟨o, _⟩ := hV
    obtain ⟨e⟩ := (Supplements.isCohomologyOver_iff D o).1 hV k
    obtain ⟨f⟩ := InvariantTest.cohomologyOver_closure one_le_two (word false) F D o k
    exact ⟨e.symm.trans f⟩
  replace hword := hword _ (by rw [pow_three, mul_inv_rev, mul_inv_rev, mul_assoc]; rfl) D hV
  have hdim : ∀ k, finrank F (V k) = if k = 1 ∨ k = 6 then 1 else if k = 3 then 2 else 0 := by
    intro k
    rw [(hword k).some.finrank_eq, finrank_directSum_closure F two_ne_zero]
    simp only [bidegrees, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num
    split_ifs <;> omega
  refine ⟨hdim, fun positive rising => ⟨fun h => ?_, ?_⟩⟩
  · have key (k : ℤ) := (hdim k).symm.trans ((h k).some.finrank_eq.trans
      (finrank_directSum_closure F two_ne_zero positive fun i => if rising then i - k else k - i))
    have h1 := key (-1)
    have h2 := key 7
    revert h1 h2
    cases positive <;> cases rising <;> decide
  · rintro ⟨rfl, rfl⟩
    exact hword

end SymplecticKhovanov
