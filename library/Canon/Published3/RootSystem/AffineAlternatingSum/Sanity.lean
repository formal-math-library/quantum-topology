/-
Tests for alternating sums over the affine Weyl group.
-/
import Canon.Published3.RootSystem.AffineAlternatingSum
import Canon.Lemmas.Links3.RootSystem.AffineWeylTypeA1
import Canon.Lemmas.RootSystem.TripleBond
import Canon.Lemmas.Tilting.QuantumGroupFusion
import Canon.Published3.RootSystem.AffineWeylGroup.Sanity
import Canon.RootSystem.Multiplicity.Sanity

/-!
# Tests for `Canon.Published3.RootSystem.AffineAlternatingSum`

* For a simple Lie algebra and a root of unity of odd order it gives the fusion multiplicities of
  the official category of the quantum group.
* For `l = 0`, where the affine Weyl group is the Weyl group, it is the tensor product multiplicity
  of the Lie algebra.
* The sum is alternating: an element `w` of the affine Weyl group multiplies it by its sign.  On the
  walls of the alcoves it is `0`.
* Type `A₁`: a sum has two terms, at a weight and at its mirror image in the upper wall of the
  alcove, and gives the fusion rules of `SU(2)`.
-/

namespace Published3.AffineAlternatingSumSanity

open QuantumGroup CartanDatum

section General

variable {I : Type*} [Fintype I] (C : CartanDatum I) (l : ℕ) (x y : I → ℤ)

/-- Moving the weight by an element of the affine Weyl group multiplies the sum by its sign. -/
theorem affineAlternatingSum_dotAction (w : RootOfUnity.affineWeylGroup C l) (z : I → ℤ) :
    affineAlternatingSum C l x y (C.dotAction (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) z) =
      ((LinearEquiv.det (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)).linear : ℤˣ) : ℤ) *
        affineAlternatingSum C l x y z := by
  let sign (w : RootOfUnity.affineWeylGroup C l) : ℤ :=
    ((LinearEquiv.det (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)).linear : ℤˣ) : ℤ)
  have h := finsum_comp_equiv (Equiv.mulRight w) (f := fun u : RootOfUnity.affineWeylGroup C l =>
    sign w • (sign u * C.tensorMultiplicity x y (C.dotAction (u : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) z)))
  rw [affineAlternatingSum, affineAlternatingSum, ← smul_eq_mul, smul_finsum, ← h]
  refine finsum_congr fun u => ?_
  have hsign : sign (u * w) = sign u * sign w := by
    have h1 : ((u * w : RootOfUnity.affineWeylGroup C l) : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)).linear =
      (u : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)).linear * (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)).linear := rfl
    simp only [sign, h1, map_mul, Units.val_mul]
  have hsq : sign w * sign w = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hdot : C.dotAction (u : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ))
      (C.dotAction (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) z) =
        C.dotAction ((u * w : RootOfUnity.affineWeylGroup C l) : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) z := by
    simp [dotAction]
  simp only [Equiv.coe_mulRight, hsign, hdot, smul_eq_mul]
  linear_combination (-sign u * C.tensorMultiplicity x y (C.dotAction
    ((u * w : RootOfUnity.affineWeylGroup C l) : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) z)) * hsq

/-- The sum is `0` at a weight that is fixed by a reflection, that is, on a wall of an alcove. -/
theorem affineAlternatingSum_eq_zero {w : RootOfUnity.affineWeylGroup C l}
    (hw : ((LinearEquiv.det (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)).linear : ℤˣ) : ℤ) = -1) {z : I → ℤ}
    (hz : C.dotAction (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) z = z) : affineAlternatingSum C l x y z = 0 := by
  have h := affineAlternatingSum_dotAction C l x y w z
  rw [hz, hw] at h
  omega

/-- For `l = 0` the sum is the multiplicity in the tensor product of the Lie algebra. -/
theorem affineAlternatingSum_zero (hC : C.IsFiniteType) {z : I → ℤ} (hz : C.IsDominant z) :
    affineAlternatingSum C 0 x y z = C.tensorMultiplicity x y z := by
  have h1 : C.dotAction ((1 : RootOfUnity.affineWeylGroup C 0) : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) z = z :=
    add_sub_cancel_right z C.rho
  rw [affineAlternatingSum, finsum_eq_single _ 1 fun w hw => ?_]
  · rw [h1]
    exact (congrArg (· * _) (congrArg Units.val (map_one LinearEquiv.det))).trans (one_mul _)
  · obtain ⟨s, hs, hsw⟩ := (AffineWeylGroupSanity.mem_affineWeylGroup_zero_iff C hC _).1 w.2
    refine mul_eq_zero_of_right _ (if_neg fun h => hw (Subtype.ext (hsw.trans ?_)))
    rw [(hC.eq_one_of_apply_pos hs (ν := z + C.rho)
      (ν' := s (z + C.rho)) (fun i => ?_) (fun i => ?_) rfl).1]
    · rfl
    · exact Int.lt_add_one_of_le (hz i)
    · have h2 := h.2.2 i
      rw [hsw, dotAction, Pi.sub_apply] at h2
      exact Int.lt_of_lt_of_le one_pos (sub_nonneg.1 h2)

end General

/-- **The fusion rules of the quantum group.**  For a simple Lie algebra and a complex root of unity
`ζ` of odd order, at least the Coxeter number and prime to `3` in type `G₂`, the multiplicity of the
simple object of a weight `z` in the product of those of `x` and `y` in the official category of the
quantum group is the alternating sum of the multiplicities of the Lie algebra. -/
theorem fusionCoeff_quantumGroupCategory {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (ζ : ℂˣ) (hC : C.IsSimple) (hodd : Odd (orderOf ζ)) (hh : C.coxeterNumber ≤ orderOf ζ)
    (hG : C.HasFactorG2 → ¬ 3 ∣ orderOf ζ) {x y z : I → ℤ} (hx : x ∈ C.alcove (orderOf ζ))
    (hy : y ∈ C.alcove (orderOf ζ)) (hz : z ∈ C.alcove (orderOf ζ))
    (Tx Ty Tz : (Tilting.quantumGroupCategory.tilting C ζ).FullSubcategory)
    (hTx : Tilting.IsIndecomposableTilting C ζ x Tx.obj)
    (hTy : Tilting.IsIndecomposableTilting C ζ y Ty.obj)
    (hTz : Tilting.IsIndecomposableTilting C ζ z Tz.obj) :
    (TensorCat.fusionCoeff ℂ ((Tilting.quantumGroupCategory.functor C ζ).obj Tx)
      ((Tilting.quantumGroupCategory.functor C ζ).obj Ty)
      ((Tilting.quantumGroupCategory.functor C ζ).obj Tz) : ℤ) =
        affineAlternatingSum C (orderOf ζ) x y z := by
  have hcop := C.coprime_lacingNumber_of_odd hC hodd hG
  have h : RootOfUnity.affineWeylGroup C (orderOf ζ) = C.affineWeylGroup (orderOf ζ) :=
    AffineWeylGroupSanity.affineWeylGroup_eq C hC.1 fun i => by
      rw [RootOfUnitySanity.signOrder_eq_div_gcd, reducedOrder, if_pos hodd,
        coprime_d_of_coprime_lacingNumber C hC hcop i, Nat.div_one]
  rw [affineAlternatingSum, h]
  exact (Tilting.quantumGroupCategory.fusionCoeff_eq_finsum C ζ hC hodd hh hG x hx y hy z hz
    Tx Ty Tz hTx hTy hTz).2

/-- **Type `A₁`.**  At a root of unity of order `2 ℓ`, for a weight `z` between `0` and `ℓ - 2` and
a tensor product in which no weight above `2 ℓ - 2` occurs, the sum has two terms, at `z` and at its
mirror image `2 ℓ - 2 - z` in the wall `ℓ - 1`. -/
theorem affineAlternatingSum_typeA1_eq_sub {ℓ : ℕ} {x y : Fin 1 → ℤ} {z : ℤ} (h0 : 0 ≤ z)
    (h1 : z + 2 ≤ ℓ) (hm : ∀ κ, (typeA 1).tensorMultiplicity x y κ ≠ 0 → κ 0 + 2 ≤ 2 * ℓ) :
    affineAlternatingSum (typeA 1) (2 * ℓ) x y ![z] = (typeA 1).tensorMultiplicity x y ![z] -
      (typeA 1).tensorMultiplicity x y ![2 * ℓ - 2 - z] := by
  obtain ⟨s, hs, hdet⟩ := Links.AffineWeylTypeA1.exists_reflection ℓ
  rw [affineAlternatingSum, Links.AffineWeylTypeA1.finsum_eq h0 h1 hs _ fun w hw =>
    ⟨(ite_ne_right_iff.1 (right_ne_zero_of_mul hw)).1.2.2 0, hm _ (right_ne_zero_of_mul hw)⟩]
  have h2 : (typeA 1).dotAction (s : (Fin 1 → ℤ) ≃ᵃ[ℤ] (Fin 1 → ℤ)) ![z] = ![2 * ℓ - 2 - z] := by
    rw [dotAction, hs]
    funext i
    fin_cases i
    simp [rho]
    ring
  have h3 : (typeA 1).dotAction ((1 : RootOfUnity.affineWeylGroup (typeA 1) (2 * ℓ)) :
      (Fin 1 → ℤ) ≃ᵃ[ℤ] (Fin 1 → ℤ)) ![z] = ![z] := add_sub_cancel_right _ _
  have h4 : ((1 : RootOfUnity.affineWeylGroup (typeA 1) (2 * ℓ)) :
      (Fin 1 → ℤ) ≃ᵃ[ℤ] (Fin 1 → ℤ)).linear = 1 := rfl
  rw [h2, h3, h4, hdet, map_one, Units.val_one]
  ring

/-- **The fusion rules of `SU(2)`.**  At a root of unity of order `2 ℓ`, for weights `x`, `y`, `z`
between `0` and `ℓ - 2`, the alternating sum of the multiplicities of `𝔰𝔩₂` is `1` if `x + y + z` is
even and at most `2 (ℓ - 2)` and `x`, `y`, `z` satisfy the triangle inequalities, and `0`
otherwise. -/
theorem affineAlternatingSum_tensorMultiplicity_typeA1 {ℓ x y z : ℕ} (hx : x + 2 ≤ ℓ)
    (hy : y + 2 ≤ ℓ) (hz : z + 2 ≤ ℓ) :
    affineAlternatingSum (typeA 1) (2 * ℓ) ![(x : ℤ)] ![(y : ℤ)] ![(z : ℤ)] =
      if 2 ∣ x + y + z ∧ x + y + z ≤ 2 * (ℓ - 2) ∧ x ≤ y + z ∧ y ≤ x + z ∧ z ≤ x + y then 1
      else 0 := by
  have hvec : ∀ n : ℤ, (![n] : Fin 1 → ℤ) = fun _ => n := fun n => by
    funext i
    fin_cases i
    rfl
  have hN : ∀ a : ℕ, (typeA 1).tensorMultiplicity ![(x : ℤ)] ![(y : ℤ)] ![(a : ℤ)] =
      if (x : ℤ) - y ≤ a ∧ (y : ℤ) - x ≤ a ∧ (a : ℤ) ≤ x + y ∧ (2 : ℤ) ∣ x + y + a then 1
      else 0 := fun a => by
    rw [hvec, hvec, hvec]
    exact tensorMultiplicity_of_unique (typeA 1) x y a
  rw [affineAlternatingSum_typeA1_eq_sub (by omega) (by omega)]
  · have h1 : 2 * (ℓ : ℤ) - 2 - z = ((2 * ℓ - 2 - z : ℕ) : ℤ) := by omega
    rw [h1, hN, hN]
    split_ifs <;> omega
  · intro t ht
    rw [Links.AffineWeylTypeA1.eq_vec t] at ht
    have h2 : 0 ≤ t 0 := by
      by_contra h
      exact ht (tensorMultiplicity_of_not_isDominant _ _ _ fun hd => h (hd 0))
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le h2
    rw [ha, hN] at ht
    rw [ha]
    have h3 := (ite_ne_right_iff.1 ht).1
    omega

end Published3.AffineAlternatingSumSanity
