/-
The conjecture of Berest and Samuelson, as we formalise it, fails in Lean for the torus knot of type (4, 3).
-/
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Lemmas.Skein.QuantumTorus
import Canon.Skein.DAHADeformation.Proofs.ConjectureProofs.KnotReduction
import Canon.Skein.DAHADeformation.Proofs.ConjectureProofs.TorusKnot.Equation
import Canon.Skein.DAHADeformation.Proofs.ConjectureProofs.TorusKnot.Generation
import Canon.Skein.DAHADeformation.Proofs.ConjectureProofs.TorusKnot.Values

/-!
# The negation of the conjecture

At `A = 1 / 10` and `t₁ = 1` preservation of the nonsymmetric module by `T₀` gives a skein `u`
that solves a linear equation with right hand side built from one skein `x`. Seen in the sphere
through the colours of the longitude, every skein has, after division by the eigenvalue of a
power of the full twist, an expansion in Laurent polynomials at `A ^ (2 n)`, because the side
skeins generate over the meridian. The equation then equates the absolute values of the two
limits of `x`, which differ.

## Main results

* `ConjectureProofs.DAHA.not_knot_daha_deformation_conjecture`.
-/

open Skein Skein.QuantumTorus Polynomial
open scoped Manifold
open Metric

noncomputable section

namespace ConjectureProofs.DAHA

open _root_.DAHA.RankOne

variable (A : ℂˣ)

/-- The value in the sphere, by a functional `φ`, of the `n`-th colour of the longitude. -/
def colourValue (φ : SphereSkeinModule ℂ A →ₗ[ℂ] ℂ)
    (ρ : symmetricSubalgebra A detForm →ₐ[ℂ] Module.End ℂ (KnotSkeinModule knot43 ℂ A))
    (v : KnotSkeinModule knot43 ℂ A) (n : ℕ) : ℂ :=
  φ (inclusionToSphere knot43 ℂ A
    (ρ (aeval (threaded A detForm (0, 1)) (Chebyshev.S ℂ ((n : ℤ) - 1))) v))

variable {A} (φ : SphereSkeinModule ℂ A →ₗ[ℂ] ℂ)
  {ρ : symmetricSubalgebra A detForm →ₐ[ℂ] Module.End ℂ (KnotSkeinModule knot43 ℂ A)}
  (hρ : IsKnotPeripheralAction knot43 A ρ)

include hρ

/-- The meridian multiplies the value of the colour `n` by `-(A ^ (2 n) + A ^ (-2 n))`. -/
theorem colourValue_meridian (v : KnotSkeinModule knot43 ℂ A) (n : ℕ) :
    colourValue A φ ρ (ρ (threaded A detForm (1, 0)) v) n =
      -(((A ^ (2 * n) : ℂˣ) : ℂ) + (((A ^ (2 * n))⁻¹ : ℂˣ) : ℂ)) * colourValue A φ ρ v n := by
  obtain ⟨T, hT, h, rfl⟩ := hρ
  simp only [colourValue]
  rw [inclusion_peripheralAction_meridian h ℂ A, map_smul, smul_eq_mul]
  have e : 2 * ((n : ℤ) - 1) + 2 = ((2 * n : ℕ) : ℤ) := by push_cast; ring
  rw [e, zpow_natCast, zpow_neg, zpow_natCast]

/-- The longitude shifts the colours. -/
theorem colourValue_longitude (v : KnotSkeinModule knot43 ℂ A) (n : ℕ) :
    colourValue A φ ρ (ρ (threaded A detForm (0, 1)) v) (n + 1) =
      colourValue A φ ρ v (n + 2) + colourValue A φ ρ v n := by
  obtain ⟨T, hT, h, rfl⟩ := hρ
  simp only [colourValue]
  rw [inclusion_peripheralAction_longitude h ℂ A, map_add]
  congr 6 <;> push_cast <;> ring_nf

/-- Every skein has an expansion, after division by the eigenvalue of a power of the full
twist. -/
theorem exists_hasExpansion_colourValue (hA : ‖(A : ℂ)‖ < 1)
    (hφ : φ (SkeinModule.mk (Manifold.sphereOrientation 3) ℂ A ∅) = 1) :
    ∃ k : ℤ,
      (∀ n, colourValue A φ ρ (torusKnotSkein A 0 0) n =
        ((twistFactor A k n : ℂˣ) : ℂ) * torusKnotValue A 1 1 n) ∧
      ∀ v, ∃ H, HasExpansion A
        (fun n => (((twistFactor A k n)⁻¹ : ℂˣ) : ℂ) * colourValue A φ ρ v n) H := by
  have hne : (A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0 := fun e => by
    have h := congrArg norm (sub_eq_zero.1 e)
    rw [norm_pow, norm_pow, Units.val_inv_eq_inv_val, norm_inv] at h
    have h2 := (pow_left_inj₀ (norm_nonneg _) (inv_nonneg.2 (norm_nonneg _)) two_ne_zero).1 h
    rw [h2] at hA
    have h3 : 1 < ‖(A : ℂ)‖⁻¹ := one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 A.ne_zero, h2 ▸ hA⟩
    linarith
  obtain ⟨k, hk⟩ := inclusion_longitude_torusKnotSkein A hne hρ
  have hval : ∀ i l n, colourValue A φ ρ (torusKnotSkein A i l) n =
      ((twistFactor A k n : ℂˣ) : ℂ) * torusKnotValue A
        ((threaded A detForm (1, -1) : symmetricSubalgebra A detForm) ^ i)
        ((threaded A detForm (1, -1) : symmetricSubalgebra A detForm) ^ l) n := fun i l n => by
    rw [colourValue, hk, map_smul, hφ, smul_eq_mul, mul_one]
  refine ⟨k, fun n => by simpa using hval 0 0 n, fun v => ?_⟩
  have hv : v ∈ Submodule.span ℂ (Set.range fun p : ℕ × ℕ × ℕ =>
      (ρ (threaded A detForm (1, 0)) ^ p.1) (torusKnotSkein A p.2.1 p.2.2)) := by
    rw [span_meridian_torusKnotSkein_eq_top A hρ]
    trivial
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨j, i, l⟩, rfl⟩ := hx
    dsimp only
    induction j with
    | zero =>
      obtain ⟨H, hH⟩ := exists_hasExpansion_torusKnotValue A hA i l
      refine ⟨fun π _ => H π, ?_⟩
      convert hH using 1
      funext n
      rw [pow_zero, Module.End.one_apply, hval, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_mul]
    | succ j ih =>
      obtain ⟨H, hH⟩ := ih
      refine ⟨fun π z => -((z : ℂ) + ((z⁻¹ : ℂˣ) : ℂ)) * H π z, ?_⟩
      convert hH.mul_meridian using 1
      funext n
      rw [pow_succ', Module.End.mul_apply, colourValue_meridian φ hρ]
      ring
  | zero => exact ⟨0, by convert HasExpansion.zero; simp [colourValue]⟩
  | add x y _ _ hx hy =>
    obtain ⟨H, hH⟩ := hx
    obtain ⟨G, hG⟩ := hy
    refine ⟨fun π z => H π z + G π z, ?_⟩
    convert hH.add hG using 1
    funext n
    simp [colourValue, mul_add]
  | smul r x _ hx =>
    obtain ⟨H, hH⟩ := hx
    refine ⟨fun π z => r * H π z, ?_⟩
    convert hH.const_mul r using 1
    funext n
    simp [colourValue, mul_left_comm]

/-- For the torus knot of type `(4, 3)` at `A = 1 / 10`, preservation of the nonsymmetric module
by `T₀` at `(1, 2)` fails wherever the localisation is injective. -/
theorem not_preserves_affineHeckeOperator (hA : (A : ℂ) = 1 / 10)
    (hinj : Function.Injective (β := LocalizedInducedModule ρ)
      (localizationMap A (InducedModule ρ))) :
    ¬ ∀ x : InducedModule ρ, ∃ y, affineHeckeOperator A 1 (Units.mk0 2 two_ne_zero) •
      localizationMap A (InducedModule ρ) x = localizationMap A (InducedModule ρ) y := by
  intro hpres
  have hA1 : ‖(A : ℂ)‖ < 1 := by norm_num [hA]
  obtain ⟨e, -, -, he, -⟩ := SkeinModule.exists_linearEquiv_sphere (Manifold.sphereOrientation 3) A
  set φ : SphereSkeinModule ℂ A →ₗ[ℂ] ℂ := e.toLinearMap
  obtain ⟨k, hJv, hexp⟩ := exists_hasExpansion_colourValue φ hρ hA1 he
  set x := torusKnotSkein A 0 0
  obtain ⟨u, hu⟩ := exists_denominator_smul_eq (isNonsymmetricModule_inducedModule ρ) hinj
    (t₂ := Units.mk0 (2 : ℂ) two_ne_zero) (by norm_num [Units.val_inv_eq_inv_val]) x (hpres _)
  obtain ⟨HJ, hJ⟩ := hexp x
  obtain ⟨HG, hG⟩ := hexp u
  set μ : symmetricSubalgebra A detForm := threaded A detForm (1, 0)
  set lon : symmetricSubalgebra A detForm := threaded A detForm (0, 1)
  set d : ℂ := (A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 with hd
  have hflip : threaded A detForm (-1, 1) = threaded A detForm (1, -1) :=
    Subtype.ext (by rw [coe_threaded, coe_threaded]; simp [add_comm])
  have e1 : μ * lon =
      (A : ℂ) • threaded A detForm (1, 1) + ((A⁻¹ : ℂˣ) : ℂ) • threaded A detForm (1, -1) := by
    rw [threaded_mul_threaded]
    simp [detForm]
  have e2 : lon * μ =
      ((A⁻¹ : ℂˣ) : ℂ) • threaded A detForm (1, 1) + (A : ℂ) • threaded A detForm (1, -1) := by
    rw [threaded_mul_threaded, show ((0 : ℤ), (1 : ℤ)) - (1, 0) = (-1, 1) from rfl, hflip]
    simp [detForm]
  have eT : d • ((A : ℂ) ^ 2 • threaded A detForm (1, 1) -
        ((A⁻¹ : ℂˣ) : ℂ) ^ 2 • threaded A detForm (1, -1)) =
      ((A : ℂ) ^ 3 + ((A⁻¹ : ℂˣ) : ℂ) ^ 3) • (μ * lon) -
        ((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ)) • (lon * μ) := by
    rw [e1, e2]
    have h1 : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := A.mul_inv
    generalize ((A⁻¹ : ℂˣ) : ℂ) = B at hd h1 ⊢
    match_scalars
    · rw [hd]; linear_combination -((A : ℂ) * B + B ^ 2) * h1
    · rw [hd]; linear_combination -((A : ℂ) * B + (A : ℂ) ^ 2) * h1
  have eTx : d • ((A : ℂ) ^ 2 • ρ (threaded A detForm (1, 1)) x -
        ((A⁻¹ : ℂˣ) : ℂ) ^ 2 • ρ (threaded A detForm (1, -1)) x) =
      ((A : ℂ) ^ 3 + ((A⁻¹ : ℂˣ) : ℂ) ^ 3) • ρ μ (ρ lon x) -
        ((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ)) • ρ lon (ρ μ x) := by
    simpa using congrArg (fun a => ρ a x) eT
  have hu' : d • ((((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ)) ^ 2) • u - ρ μ (ρ μ u)) =
      (d * (((A⁻¹ : ℂˣ) : ℂ) - A)) • ρ μ x +
        (((A : ℂ) ^ 3 + ((A⁻¹ : ℂˣ) : ℂ) ^ 3) • ρ μ (ρ lon x) -
          ((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ)) • ρ lon (ρ μ x)) := by
    have h1 : ((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ)) ^ 2 = (A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 + 2 := by
      have : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := A.mul_inv
      linear_combination 2 * this
    rw [h1, hu, mul_smul, ← eTx]
    simp only [smul_sub, smul_add, add_sub_assoc]
  have heq : ∀ n : ℕ,
      let l := fun j : ℕ => -(((A ^ (2 * j) : ℂˣ) : ℂ) + (((A ^ (2 * j))⁻¹ : ℂˣ) : ℂ))
      d * (((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ)) ^ 2 - l (n + 1) ^ 2) * colourValue A φ ρ u (n + 1) =
        d * (((A⁻¹ : ℂˣ) : ℂ) - A) * l (n + 1) * colourValue A φ ρ x (n + 1) +
          ((A : ℂ) ^ 3 + ((A⁻¹ : ℂˣ) : ℂ) ^ 3) * l (n + 1) *
            (colourValue A φ ρ x (n + 2) + colourValue A φ ρ x n) -
          ((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ)) *
            (l (n + 2) * colourValue A φ ρ x (n + 2) + l n * colourValue A φ ρ x n) := by
    intro n l
    have h := congrArg (fun v => colourValue A φ ρ v (n + 1)) hu'
    have hlin : ∀ (a : ℂ) v, colourValue A φ ρ (a • v) (n + 1) = a * colourValue A φ ρ v (n + 1) :=
      fun a v => by simp [colourValue]
    have hadd : ∀ v w, colourValue A φ ρ (v + w) (n + 1) =
        colourValue A φ ρ v (n + 1) + colourValue A φ ρ w (n + 1) :=
      fun v w => by simp [colourValue]
    have hsub : ∀ v w, colourValue A φ ρ (v - w) (n + 1) =
        colourValue A φ ρ v (n + 1) - colourValue A φ ρ w (n + 1) :=
      fun v w => by simp [colourValue]
    simp only [hlin, hadd, hsub, colourValue_longitude φ hρ, colourValue_meridian φ hρ, μ, lon] at h
    simp only [l]
    linear_combination h
  have hc : ∀ n : ℕ, twistFactor A k (n + 1) =
      twistFactor A k n * (-(A * A ^ (2 * n))) ^ k := fun n => by
    rw [twistFactor, twistFactor, ← mul_zpow]
    congr 1
    rw [neg_eq_neg_one_mul (A * A ^ (2 * n)),
      show ((n + 1 : ℕ) : ℤ) ^ 2 - 1 = ((n : ℤ) ^ 2 - 1) + (1 + (2 * n : ℕ)) by push_cast; ring,
      show ((n + 1 : ℕ) : ℤ) - 1 = ((n : ℤ) - 1) + 1 by push_cast; ring,
      zpow_add, zpow_add, zpow_add, zpow_one, zpow_one, zpow_natCast]
    exact (mul_mul_mul_comm _ _ _ _)
  have hJ' : HasExpansion A (torusKnotValue A 1 1) HJ := by
    convert hJ using 1
    funext n
    rw [hJv, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have h := apply_eq_of_hasExpansion hA1 (Or.inl rfl) k (twistFactor A k) hc hJ hG heq 1
  refine norm_ne_norm_of_hasExpansion A hA hJ' ?_
  rw [h, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    show (1 : ZMod 2) + 1 = 0 from rfl]

omit hρ in
/-- **The negation of the conjecture of Berest and Samuelson**: as we formalise it, the claim fails in Lean for the torus knot of
type `(4, 3)` at `A = 1 / 10`. -/
theorem not_knot_daha_deformation_conjecture :
    ¬ ∀ (A : ℂˣ), (∀ n : ℕ, 0 < n → (A : ℂ) ^ n ≠ 1) →
      ∀ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
    (∃! ρ, IsKnotPeripheralAction (R := ℂ) K A ρ) ∧
    ∀ ρ, IsKnotPeripheralAction (R := ℂ) K A ρ →
    IsNonsymmetricModule ρ (toInducedModule ρ) ∧
    Function.Injective (β := LocalizedInducedModule ρ) (localizationMap A (InducedModule ρ)) ∧
    ∀ t₁ t₂ : ℂˣ,
      (∀ a ∈ deformedAlgebra A t₁ t₂, ∀ x : InducedModule ρ, ∃ y,
        a • localizationMap A (InducedModule ρ) x = localizationMap A (InducedModule ρ) y) ∧
      ∃ act : sphericalAlgebra A t₁ t₂ →ₙₐ[ℂ] Module.End ℂ (KnotSkeinModule K ℂ A),
        (∀ a x, localizationMap A (InducedModule ρ) (toInducedModule ρ (act a x)) =
          (a : DifferenceAlgebra ℂ A) •
            localizationMap A (InducedModule ρ) (toInducedModule ρ x)) ∧
        (∃ he, act ⟨toDifferenceAlgebra A (symmetrizer A), he⟩ = 1) ∧
        (t₁ = 1 → t₂ = 1 → ∀ w : QuantumTorus.symmetricSubalgebra A detForm,
          ∃ hw, act ⟨toDifferenceAlgebra A (symmetrizer A * ofTorus A w * symmetrizer A), hw⟩ =
            ρ w) := by
  intro h
  set A : ℂˣ := Units.mk0 (1 / 10) (by norm_num) with hA
  have hroot : ∀ n : ℕ, 0 < n → (A : ℂ) ^ n ≠ 1 := fun n hn e => by
    have h1 : ‖(A : ℂ)‖ < 1 := by norm_num [A]
    have h2 := congrArg norm e
    rw [norm_pow, norm_one] at h2
    exact (pow_lt_one₀ (norm_nonneg _) h1 hn.ne').ne h2
  obtain ⟨ρ, hρ, -⟩ := existsUnique_isKnotPeripheralAction knot43 ℂ A
  obtain ⟨hinj, hp⟩ := knot_daha_deformation_iff.1 (h A hroot knot43) ρ hρ
  exact not_preserves_affineHeckeOperator hρ rfl hinj (hp 1 (Units.mk0 2 two_ne_zero))

end ConjectureProofs.DAHA

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
