import Canon.Braid.Arnold.Sanity
import Canon.Lemmas.Links3.Braid.ArnoldLift
import Canon.Published3.Braid.ArnoldRelations

/-!
# Tests for Arnold's relations

The generators of Arnold's algebra satisfy the relations, and the families that satisfy them are
the images of the generators under ring homomorphisms.  Independent elements of degree one of an
exterior algebra satisfy all the relations but the one with three terms.
-/

namespace Published3.ArnoldRelationsSanity

open Braid

/-- The generators of Arnold's algebra satisfy Arnold's relations. -/
theorem isArnoldFamily_gen (n : ℕ) :
    IsArnoldFamily fun i j : Fin n => ArnoldAlgebra.gen i j where
  symm := ArnoldSanity.gen_comm
  diag := ArnoldSanity.gen_self
  sq := ArnoldSanity.gen_mul_self
  anticomm i j k l := eq_neg_of_add_eq_zero_left (ArnoldSanity.gen_mul_add_mul i j k l)
  threeTerm _ _ _ := ArnoldSanity.gen_three_term

/-- **The universal property.** A family satisfies Arnold's relations exactly when a homomorphism
from Arnold's algebra carries the generators to it, and then there is only one. -/
theorem isArnoldFamily_iff_existsUnique {n : ℕ} {A : Type} [Ring A] (ω : Fin n → Fin n → A) :
    IsArnoldFamily ω ↔ ∃! Φ : ArnoldAlgebra n →+* A, ∀ i j, Φ (ArnoldAlgebra.gen i j) = ω i j := by
  constructor
  · intro hω
    refine ⟨hω.lift.toRingHom, hω.lift_gen, fun Ψ hΨ => ?_⟩
    have h : Ψ.toIntAlgHom = hω.lift := arnoldAlgebra_algHom_ext fun i j _ =>
      (hΨ i j).trans (hω.lift_gen i j).symm
    exact congrArg (fun f : ArnoldAlgebra n →ₐ[ℤ] A => f.toRingHom) h
  · rintro ⟨Φ, hΦ, -⟩
    have h := isArnoldFamily_gen n
    exact
      { symm := fun i j => by rw [← hΦ, ← hΦ, h.symm]
        diag := fun i => by rw [← hΦ, h.diag, map_zero]
        sq := fun i j => by rw [← hΦ, ← map_mul, h.sq, map_zero]
        anticomm := fun i j k l => by
          rw [← hΦ, ← hΦ, ← map_mul, ← map_mul, h.anticomm, map_neg]
        threeTerm := fun i j k hij hjk hki => by
          simp only [← hΦ, ← map_mul, ← map_add, h.threeTerm i j k hij hjk hki, map_zero] }

/-- The relation with three terms also holds when the points are not different. -/
theorem threeTerm_of_eq {ι A : Type} [Ring A] {ω : ι → ι → A} (h : IsArnoldFamily ω) (i j k : ι) :
    ω i j * ω j k + ω j k * ω k i + ω k i * ω i j = 0 := by
  by_cases hij : i = j
  · subst hij
    rw [h.diag, zero_mul, mul_zero, zero_add, add_zero, h.symm k i, h.sq]
  by_cases hjk : j = k
  · subst hjk
    rw [h.diag, mul_zero, zero_mul, zero_add, zero_add, h.symm j i, h.sq]
  by_cases hki : k = i
  · subst hki
    rw [h.diag, mul_zero, zero_mul, add_zero, add_zero, h.symm k j, h.sq]
  exact h.threeTerm i j k hij hjk hki

/-- With two points the relations say that the one element has square zero. -/
theorem isArnoldFamily_two {A : Type} [Ring A] (a : A) :
    IsArnoldFamily (fun i j : Fin 2 => if i = j then 0 else a) ↔ a * a = 0 := by
  constructor
  · intro h
    simpa using h.sq 0 1
  · intro h
    refine ⟨fun i j => by simp only [eq_comm], fun i => by simp, fun i j => ?_,
      fun i j k l => ?_, fun i j k hij hjk hki => by omega⟩
    · split_ifs <;> simp [h]
    · split_ifs <;> simp [h]

/-- **An example with three points.** The integral matrices `a` and `b` of size four anticommute and
have square zero; with `a` for two of the pairs and `b` for the third they satisfy the relations. -/
theorem isArnoldFamily_matrix :
    IsArnoldFamily (A := Matrix (Fin 4) (Fin 4) ℤ) fun i j : Fin 3 =>
      if i = j then 0
      else if i = 0 ∨ j = 0 then !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0]
      else !![0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, -1, 0, 0] := by
  constructor <;> decide

/-- **The relation with three terms does not follow from the others**: in the exterior algebra on
the pairs of three points it fails for the elements of the pairs, and all the others hold. -/
theorem not_isArnoldFamily_exterior :
    (∀ i j : Fin 3, arnoldExterior i j = arnoldExterior j i) ∧
      (∀ i : Fin 3, arnoldExterior i i = 0) ∧
      (∀ i j : Fin 3, arnoldExterior i j * arnoldExterior i j = 0) ∧
      (∀ i j k l : Fin 3, arnoldExterior i j * arnoldExterior k l =
        -(arnoldExterior k l * arnoldExterior i j)) ∧
      ¬ IsArnoldFamily fun i j : Fin 3 => arnoldExterior i j := by
  refine ⟨fun i j => ?_, fun i => by simp [arnoldExterior], fun i j => ?_, fun i j k l => ?_, ?_⟩
  · by_cases h : i = j
    · rw [h]
    · simp [arnoldExterior, h, Ne.symm h, Sym2.eq_swap (a := i) (b := j)]
  · rw [arnoldExterior]
    split_ifs <;> simp
  · refine eq_neg_of_add_eq_zero_left ?_
    simp only [arnoldExterior]
    split_ifs <;> simp [ExteriorAlgebra.ι_add_mul_swap]
  intro h
  let f : ({p : Sym2 (Fin 3) // ¬ p.IsDiag} →₀ ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
    Finsupp.linearCombination ℤ fun p =>
      if p.1 = s(0, 1) then Pi.single 0 1 else if p.1 = s(1, 2) then Pi.single 1 1 else 0
  have e := congrArg (ExteriorAlgebra.map f) (h.threeTerm 0 1 2 (by decide) (by decide) (by decide))
  have e01 : ExteriorAlgebra.map f (arnoldExterior 0 1) =
      ExteriorAlgebra.ι ℤ (Pi.single 0 1 : Fin 2 → ℤ) := by simp [f, arnoldExterior]
  have e12 : ExteriorAlgebra.map f (arnoldExterior 1 2) =
      ExteriorAlgebra.ι ℤ (Pi.single 1 1 : Fin 2 → ℤ) := by simp [f, arnoldExterior]
  have e20 : ExteriorAlgebra.map f (arnoldExterior 2 0) = 0 := by simp [f, arnoldExterior]
  simp only [map_add, map_mul, map_zero, e01, e12, e20, mul_zero, zero_mul, add_zero] at e
  let F : ∀ i, (Fin 2 → ℤ) [⋀^Fin i]→ₗ[ℤ] ℤ :=
    fun i => if hi : i = 2 then hi ▸ (Pi.basisFun ℤ (Fin 2)).det else 0
  have h' := congrArg (ExteriorAlgebra.liftAlternating F) e
  simp [F, ExteriorAlgebra.liftAlternating_ι_mul] at h'
  have h1 : Matrix.det (Matrix.of ![Pi.single (0 : Fin 2) (1 : ℤ), Pi.single 1 1]) = 1 := by
    simp [Matrix.det_fin_two]
  exact one_ne_zero (h1.symm.trans h')

end Published3.ArnoldRelationsSanity
