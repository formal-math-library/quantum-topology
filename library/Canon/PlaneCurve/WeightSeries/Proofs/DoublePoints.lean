/-
The conjecture of Oblomkov, Rasmussen and Shende for double points, reduced to two-strand words.
-/
import Canon.Lemmas.Braid.Generators
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Milnor
import Canon.PlaneCurve.WeightSeries.Proofs.SmoothGerms

/-!
# Double points

The braid group on two strands is infinite cyclic and the exponent sum of the braid of a double
point is `μ + 1`, so the link of a double point of Milnor number `μ` is the torus link
`T(2, μ + 1)`: the conjecture for it is one identity, for the word `σ^(μ+1)` at the base point `0`.

## Main results

* `ConjectureProofs.ORS.conjecture_of_order_eq_two`: one identity gives the conjecture for a
  double point.
-/

open scoped Manifold
open LaurentPolynomial (T C)
open Soergel PlaneCurve SkeinStructure.PlaneCurve

noncomputable section

namespace ConjectureProofs.ORS

variable {f : convergentSeries}

/-- The exponent sum of a power of the generator on two strands. -/
theorem toAdd_exponentSum_replicate (k : ℕ) :
    Multiplicative.toAdd (Braid.BraidGroup.exponentSum 2
      (Braid.BraidGroup.mk 2 (FreeGroup.mk (List.replicate k ((0 : Fin (2 - 1)), true))))) = k := by
  rw [Braid.BraidGroup.toAdd_exponentSum_mk]
  simp [List.countP_replicate]

/-- **Double points**: the conjecture for a germ of multiplicity two follows from the identity
for the word `σ^(μ+1)`. -/
theorem conjecture_of_order_eq_two
    (hf0 : MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin 2) ℂ) = 0) (hf : Squarefree f)
    (hd : SkeinStructure.PlaneCurve.IsOrder f 2)
    (h : IdentityFor f 2 (List.replicate (milnorNumber f + 1) ((0 : Fin (2 - 1)), true)) 0) :
    (∃ (n : ℕ) (L : SphereLink n.succ) (s : ℕ) (w : List (Fin (s - 1) × Bool))
        (K : SpaceLink n.succ),
      IsSingularityLink f L ∧ Braid.IsClosure (Braid.BraidGroup.mk s (FreeGroup.mk w)) K ∧
        K.toSphere.Equivalent L) ∧
    ∀ (n : ℕ) (L : SphereLink n.succ) (s : ℕ) (w : List (Fin (s - 1) × Bool))
        (K : SpaceLink n.succ) (r : Fin s),
      IsSingularityLink f L → Braid.IsClosure (Braid.BraidGroup.mk s (FreeGroup.mk w)) K →
        K.toSphere.Equivalent L →
        HahnSeries.C (1 + C (T 2) * T 1) * reducedPoincareSeries ℚ s w r =
          HahnSeries.single (-1 : ℤ) (C (T 1)) * (1 - HahnSeries.single 2 1) *
            nestedWeightSeries f := by
  obtain ⟨u, hu, hform⟩ := exists_unit_form_ne_zero hd
  obtain ⟨S, hc, hp, -⟩ := exists_rootSystem_of_form_ne_zero hf0 hf hd hu hform
  obtain ⟨β, hβ⟩ := S.exists_hasBraid
  have he := exponentSum_eq_milnorNumber hf0 hf hd hform hu hc hp hβ
  have hw : Braid.BraidGroup.mk 2 (FreeGroup.mk
      (List.replicate (milnorNumber f + 1) ((0 : Fin (2 - 1)), true))) = β := by
    refine Braid.BraidGroup.twoEquivInt.injective (Multiplicative.toAdd.injective ?_)
    simp only [Braid.BraidGroup.twoEquivInt_apply]
    rw [toAdd_exponentSum_replicate, he]
    push_cast
    ring
  obtain ⟨n, L, hL⟩ := exists_isSingularityLink hf.ne_zero hf0
  obtain ⟨K, hK, hKL⟩ := exists_isClosure_equivalent hu hc hp hβ hL
  exact conjecture_of_identityFor hf0 hf hL (hw.symm ▸ hK) hKL.symm h

end ConjectureProofs.ORS
