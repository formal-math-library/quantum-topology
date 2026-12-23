import Canon.Other.Proofs.Lemmas.Skein.Diagram.Monomials
import Canon.Other.Proofs.Lemmas.Skein.Diagram.TrivialLoop

/-!
# Diagrams from disjoint curves

Of disjoint simple closed curves those that bound no disc form a simple diagram. The product of
the flat lifts of all of them is, up to a unit, `-(A² + A⁻²)` for each of the others times the
flat lift of this diagram.

## Main definitions

* `Canon.SimpleDiagram.ofCurves`

## Main results

* `Canon.SimpleDiagram.exponent_ofCurves`
* `Canon.SimpleDiagram.exists_prod_flatLift_eq_smul`
-/

noncomputable section

open scoped Manifold ContDiff
open Finsupp (single)

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

namespace SimpleDiagram

open Classical in
/-- The simple diagram of the curves of a disjoint family that bound no disc. -/
def ofCurves {n : ℕ} (γ : Fin n → SimpleClosedCurve I F)
    (hγ : Pairwise fun i j => Disjoint (γ i).range (γ j).range) : SimpleDiagram I F where
  numComponents := Fintype.card {i // ¬(γ i).BoundsDisc}
  component j := γ ((Fintype.equivFin {i // ¬(γ i).BoundsDisc}).symm j)
  disjoint := hγ.comp_of_injective (Subtype.val_injective.comp (Equiv.injective _))
  not_boundsDisc j := ((Fintype.equivFin {i // ¬(γ i).BoundsDisc}).symm j).2

open Classical in
/-- The diagram of a disjoint family has the curves that bound no disc as components. -/
theorem exponent_ofCurves {n : ℕ} (γ : Fin n → SimpleClosedCurve I F)
    (hγ : Pairwise fun i j => Disjoint (γ i).range (γ j).range) :
    (ofCurves γ hγ).exponent =
      ∑ i, if (γ i).BoundsDisc then 0 else single (Quot.mk _ (γ i)) 1 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add,
    Finset.sum_subtype _ (p := fun i => ¬(γ i).BoundsDisc) (fun i => by simp)
      (fun i => single (Quot.mk SimpleClosedCurve.IsIsotopic (γ i)) 1),
    ← (Fintype.equivFin {i // ¬(γ i).BoundsDisc}).symm.sum_comp]
  rfl

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F]

open Classical in
/-- The product of the flat lifts of disjoint curves is, up to a unit, `-(A² + A⁻²)` for each one
that bounds a disc times the flat lift of the diagram of the others. -/
theorem exists_prod_flatLift_eq_smul (hE : Module.finrank ℝ E = 2) (o : ManifoldOrientation I F)
    (R : Type*) [CommRing R] (A : Rˣ) {n : ℕ} (γ : Fin n → SimpleClosedCurve I F)
    (hγ : Pairwise fun i j => Disjoint (γ i).range (γ j).range) :
    ∃ u : Rˣ, (List.ofFn fun i => SkeinAlgebra.mk o R A (γ i).flatLift).prod =
      ((u : R) * (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) ^ ∑ i, if (γ i).BoundsDisc then 1 else 0) •
        SkeinAlgebra.mk o R A (ofCurves γ hγ).flatLift := by
  simp only [← SkeinAlgebra.monomial_exponent, exponent_ofCurves]
  induction n with
  | zero => exact ⟨1, by simp [SkeinAlgebra.monomial_zero]⟩
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih (fun i => γ i.succ) (hγ.comp_of_injective (Fin.succ_injective n))
    have hmem := exponent_ofCurves γ hγ
    rw [List.ofFn_succ, List.prod_cons, hu, Fin.sum_univ_succ, Fin.sum_univ_succ] at *
    by_cases hi : (γ 0).BoundsDisc
    · obtain ⟨v, hv⟩ := SimpleClosedCurve.exists_mk_flatLift_of_boundsDisc hE o R A hi
      refine ⟨v * u, ?_⟩
      rw [hv, if_pos hi, if_pos hi, zero_add, smul_mul_smul_comm, one_mul, Units.val_mul,
        add_comm 1, pow_succ]
      congr 1
      ring
    · refine ⟨u, ?_⟩
      rw [if_neg hi] at hmem
      rw [if_neg hi, if_neg hi, zero_add, mul_smul_comm,
        SkeinAlgebra.monomial_add o R A ⟨_, hmem⟩, SkeinAlgebra.monomial_single]

end SimpleDiagram

end Canon

end
