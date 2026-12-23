/-
Tests for the contravariant forms of the Weyl modules.
-/
import Canon.Lemmas.QuantumGroup.NaturalModule
import Canon.Lemmas.QuantumGroup.RestrictedCrossRelations
import Canon.Lemmas.Tilting.RankOneTensor
import Canon.Published3.QuantumGroup.WeylForm

/-!
# Tests for the contravariant forms of the Weyl modules

* The two forms have value `1` at the highest weight vector and the stated adjoints, which
  determines them; the first is symmetric and the second is hermitian.
* The values at the vectors `F_i^(r) v` are Gaussian binomial coefficients, up to a power of the
  parameter for the polarization.
-/

namespace Published3.WeylFormSanity

open _root_.QuantumGroup QuantumGroup Tilting

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ} {x : I → ℤ}

/-- The divided powers of `E_i` undo those of `F_i` up to Gaussian binomial coefficients. -/
theorem E_smul_F_smul_highestWeightVector (i : I) (r s : ℕ) :
    RestrictedUq.E (RootDatum.rootLattice C) B ζ i r •
        RestrictedUq.F (RootDatum.rootLattice C) B ζ i s • WeylModule.highestWeightVector C B ζ x =
      if r ≤ s then qBinomialInt (ζ ^ C.d i) (x i + r - s) r •
        RestrictedUq.F (RootDatum.rootLattice C) B ζ i (s - r) •
          WeylModule.highestWeightVector C B ζ x
      else 0 :=
  RestrictedUq.E_apply_F_apply_of_highestWeight (ρ := WeylModule.action C B ζ x)
    (WeylModule.highestWeightVector_mem_weightSpace C B ζ x) i
    (fun _ hr => WeylModule.E_smul_highestWeightVector C B ζ x i hr) r s

section Polarization

/-- `(v, v) = 1` and `(u a, b) = (a, φ(u) b)`. -/
theorem weylPolarization_spec :
    weylPolarization C B ζ x (WeylModule.highestWeightVector C B ζ x)
        (WeylModule.highestWeightVector C B ζ x) = 1 ∧
      ∀ (u : RestrictedUq (RootDatum.rootLattice C) B ζ) (a b : WeylModule C B ζ x),
        weylPolarization C B ζ x (u • a) b = weylPolarization C B ζ x a
          (specialisedPolarAdjoint (RootDatum.rootLattice C) B ζ u • b) :=
  (ContravariantForm.existsUnique_weylPolarization C x B ζ).choose_spec.1

/-- The polarization is the only bilinear form with these properties. -/
theorem eq_weylPolarization {β : LinearMap.BilinForm B (WeylModule C B ζ x)}
    (h1 : β (WeylModule.highestWeightVector C B ζ x) (WeylModule.highestWeightVector C B ζ x) = 1)
    (h2 : ∀ (u : RestrictedUq (RootDatum.rootLattice C) B ζ) (a b : WeylModule C B ζ x),
      β (u • a) b = β a (specialisedPolarAdjoint (RootDatum.rootLattice C) B ζ u • b)) :
    β = weylPolarization C B ζ x :=
  (ContravariantForm.existsUnique_weylPolarization C x B ζ).choose_spec.2 β ⟨h1, h2⟩

/-- The polarization is symmetric. -/
theorem weylPolarization_comm (a b : WeylModule C B ζ x) :
    weylPolarization C B ζ x a b = weylPolarization C B ζ x b a := by
  have h : (weylPolarization C B ζ x).flip = weylPolarization C B ζ x := by
    refine eq_weylPolarization weylPolarization_spec.1 fun u a b => ?_
    change weylPolarization C B ζ x b (u • a) = weylPolarization C B ζ x
      (specialisedPolarAdjoint (RootDatum.rootLattice C) B ζ u • b) a
    rw [weylPolarization_spec.2, PolarAdjoint.specialisedPolarAdjoint_specialisedPolarAdjoint]
  exact (LinearMap.congr_fun₂ h a b).symm

/-- `(F_i^(r) v, F_i^(s) v)` is `0` for `r ≠ s`, and it is the Gaussian binomial coefficient of
`x_i` and `r` at `ζ_i = ζ ^ (d i)`, up to a power of `ζ_i`, for `r = s`. -/
theorem weylPolarization_F_smul (i : I) (r s : ℕ) :
    weylPolarization C B ζ x
        (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r •
          WeylModule.highestWeightVector C B ζ x)
        (RestrictedUq.F (RootDatum.rootLattice C) B ζ i s •
          WeylModule.highestWeightVector C B ζ x) =
      if r = s then (((ζ ^ C.d i) ^ ((r : ℤ) * (x i - r)) : Bˣ) : B) *
        qBinomialInt (ζ ^ C.d i) (x i) r else 0 := by
  set v := WeylModule.highestWeightVector C B ζ x with hv
  have hK (r s : ℕ) :
      RestrictedUq.K (RootDatum.rootLattice C) B ζ ((RootDatum.rootLattice C).root i) ^ r •
        RestrictedUq.F (RootDatum.rootLattice C) B ζ i s • v =
      (((ζ ^ C.d i) ^ (x i - C.cartan i i * (s : ℤ)) : Bˣ) : B) ^ r •
        RestrictedUq.F (RootDatum.rootLattice C) B ζ i s • v :=
    RestrictedUq.K_root_pow_apply_of_mem_weightSpace (RestrictedUq.F_apply_mem_weightSpace_sub
      (ρ := WeylModule.action C B ζ x) (WeylModule.highestWeightVector_mem_weightSpace C B ζ x) i s)
      i r
  have h (r s : ℕ) : weylPolarization C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r • v)
        (RestrictedUq.F (RootDatum.rootLattice C) B ζ i s • v) =
      ((ζ ^ C.d i : Bˣ) : B) ^ (r ^ 2) * ((((ζ ^ C.d i) ^ (x i - 2 * (s : ℤ)) : Bˣ) : B) ^ r *
        weylPolarization C B ζ x v (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r •
          RestrictedUq.F (RootDatum.rootLattice C) B ζ i s • v)) := by
    rw [weylPolarization_spec.2, PolarAdjoint.specialisedPolarAdjoint_F, smul_assoc, ← smul_smul,
      hK, smul_comm (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r), map_smul, map_smul,
      C.cartan_diag]
    rfl
  have h0 {t : ℕ} (ht : t ≠ 0) : weylPolarization C B ζ x v
      (RestrictedUq.F (RootDatum.rootLattice C) B ζ i t • v) = 0 := by
    have h1 := h t 0
    rw [E_smul_F_smul_highestWeightVector, if_neg (by omega), map_zero, mul_zero, mul_zero,
      RestrictedUq.F_zero, one_smul, weylPolarization_comm] at h1
    exact h1
  rw [h, E_smul_F_smul_highestWeightVector]
  rcases lt_trichotomy r s with hrs | rfl | hrs
  · rw [if_pos hrs.le, if_neg hrs.ne, map_smul, h0 (by omega), smul_zero, mul_zero, mul_zero]
  · rw [if_pos le_rfl, if_pos rfl, Nat.sub_self, RestrictedUq.F_zero, one_smul, map_smul,
      weylPolarization_spec.1, smul_eq_mul, mul_one, add_sub_cancel_right, ← mul_assoc]
    congr 1
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    generalize ζ ^ C.d i = z
    rw [← zpow_natCast z, ← zpow_natCast (z ^ _) r, ← zpow_mul, ← zpow_add]
    congr 2
    push_cast
    ring
  · rw [if_neg (by omega), if_neg hrs.ne', map_zero, mul_zero, mul_zero]

/-- At a parameter with `ζ + ζ⁻¹ = 0`, for example the complex number `i`, the polarization of the
Weyl module of dimension three of quantum `𝔰𝔩₂` is degenerate. -/
theorem exists_ne_zero_weylPolarization_eq_zero [Nontrivial B]
    (hζ : (ζ : B) + ((ζ⁻¹ : Bˣ) : B) = 0) : ∃ a : WeylModule (CartanDatum.typeA 1) B ζ fun _ => 2,
      a ≠ 0 ∧ ∀ b, weylPolarization (CartanDatum.typeA 1) B ζ (fun _ => 2) a b = 0 := by
  have hx : (fun _ : Fin 1 => (2 : ℤ)) default = (2 : ℕ) := rfl
  refine ⟨weylVec _ B ζ _ 1, fun h => one_ne_zero (α := B) ?_, fun b => ?_⟩
  · have h1 := (F_smul_highestWeightVector_eq_symm_single _ B ζ _ 2 hx default 1).symm.trans h
    rw [LinearEquiv.map_eq_zero_iff] at h1
    have h2 := congrFun h1 1
    rwa [Pi.single_eq_same] at h2
  · rw [eq_sum_smul_weylVec _ B ζ _ 2 hx b, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, weylVec, weylVec, weylPolarization_F_smul]
    split_ifs
    · have h2 : qBinomialInt (ζ ^ (CartanDatum.typeA 1).d default) 2 1 = 0 := by
        refine (qBinomialInt_natCast _ 2 1).trans ?_
        rw [qBinomial_one_right, show (CartanDatum.typeA 1).d default = 1 from rfl, pow_one]
        exact (qInt_two ζ).trans hζ
      rw [h2, mul_zero, smul_zero]
    · rw [smul_zero]

end Polarization

section Hermitian

variable {σ : B →+* B} {hσ : ∀ b, σ (σ b) = b} {hζ : Units.map (σ : B →* B) ζ = ζ⁻¹}

/-- `⟨v, v⟩ = 1` and `⟨u a, b⟩ = ⟨a, u* b⟩`. -/
theorem weylHermitianForm_spec :
    weylHermitianForm C x σ hσ hζ (WeylModule.highestWeightVector C B ζ x)
        (WeylModule.highestWeightVector C B ζ x) = 1 ∧
      ∀ (u : RestrictedUq (RootDatum.rootLattice C) B ζ) (a b : WeylModule C B ζ x),
        weylHermitianForm C x σ hσ hζ (u • a) b = weylHermitianForm C x σ hσ hζ a
          ((specialisedStarStructure (RootDatum.rootLattice C) σ hσ hζ).star u • b) :=
  (ContravariantForm.existsUnique_weylHermitianForm C x σ hσ hζ).choose_spec.1

/-- The hermitian form is the only sesquilinear form with these properties. -/
theorem eq_weylHermitianForm {β : WeylModule C B ζ x →ₛₗ[σ] WeylModule C B ζ x →ₗ[B] B}
    (h1 : β (WeylModule.highestWeightVector C B ζ x) (WeylModule.highestWeightVector C B ζ x) = 1)
    (h2 : ∀ (u : RestrictedUq (RootDatum.rootLattice C) B ζ) (a b : WeylModule C B ζ x),
      β (u • a) b =
        β a ((specialisedStarStructure (RootDatum.rootLattice C) σ hσ hζ).star u • b)) :
    β = weylHermitianForm C x σ hσ hζ :=
  (ContravariantForm.existsUnique_weylHermitianForm C x σ hσ hζ).choose_spec.2 β ⟨h1, h2⟩

/-- The form is hermitian. -/
theorem weylHermitianForm_conj (a b : WeylModule C B ζ x) :
    σ (weylHermitianForm C x σ hσ hζ a b) = weylHermitianForm C x σ hσ hζ b a := by
  let β : WeylModule C B ζ x →ₛₗ[σ] WeylModule C B ζ x →ₗ[B] B :=
    LinearMap.mk₂'ₛₗ σ (RingHom.id B) (fun a b => σ (weylHermitianForm C x σ hσ hζ b a))
      (fun a a' b => by rw [map_add, map_add]) (fun c a b => by rw [map_smul, smul_eq_mul, map_mul,
        smul_eq_mul])
      (fun a b b' => by rw [map_add, LinearMap.add_apply, map_add]) (fun c a b => by
        rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, map_mul, hσ]
        rfl)
  have h : β = weylHermitianForm C x σ hσ hζ := by
    refine eq_weylHermitianForm ?_ fun u a b => ?_
    · change σ _ = 1
      rw [weylHermitianForm_spec.1, map_one]
    · change σ _ = σ _
      rw [weylHermitianForm_spec.2,
        (specialisedStarStructure (RootDatum.rootLattice C) σ hσ hζ).star_involutive u]
  exact LinearMap.congr_fun₂ h b a

/-- `⟨F_i^(r) v, F_i^(s) v⟩` is `0` for `r ≠ s`, and it is the Gaussian binomial coefficient of
`x_i` and `r` at `ζ_i = ζ ^ (d i)` for `r = s`. -/
theorem weylHermitianForm_F_smul (i : I) (r s : ℕ) :
    weylHermitianForm C x σ hσ hζ
        (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r •
          WeylModule.highestWeightVector C B ζ x)
        (RestrictedUq.F (RootDatum.rootLattice C) B ζ i s •
          WeylModule.highestWeightVector C B ζ x) =
      if r = s then qBinomialInt (ζ ^ C.d i) (x i) r else 0 := by
  have hF (r : ℕ) : (specialisedStarStructure (RootDatum.rootLattice C) σ hσ hζ).star
      (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r) =
        RestrictedUq.E (RootDatum.rootLattice C) B ζ i r := by
    rw [← (StarStructure.existsUnique_specialisation_starRing (RootDatum.rootLattice C) ζ σ hζ
      hσ).choose_spec.1.2.1 i r]
    exact (specialisedStarStructure (RootDatum.rootLattice C) σ hσ hζ).star_involutive _
  have h (r s : ℕ) := weylHermitianForm_spec (hσ := hσ) (hζ := hζ) (x := x).2
    (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r) (WeylModule.highestWeightVector C B ζ x)
    (RestrictedUq.F (RootDatum.rootLattice C) B ζ i s • WeylModule.highestWeightVector C B ζ x)
  simp only [hF, E_smul_F_smul_highestWeightVector] at h
  have h0 {t : ℕ} (ht : t ≠ 0) : weylHermitianForm C x σ hσ hζ
      (WeylModule.highestWeightVector C B ζ x)
      (RestrictedUq.F (RootDatum.rootLattice C) B ζ i t •
        WeylModule.highestWeightVector C B ζ x) = 0 := by
    have h1 := h t 0
    rw [if_neg (by omega), map_zero, RestrictedUq.F_zero, one_smul] at h1
    rw [← weylHermitianForm_conj, h1, map_zero]
  rw [h]
  rcases lt_trichotomy r s with hrs | rfl | hrs
  · rw [if_pos hrs.le, if_neg hrs.ne, map_smul, h0 (by omega), smul_zero]
  · rw [if_pos le_rfl, if_pos rfl, Nat.sub_self, RestrictedUq.F_zero, one_smul, map_smul,
      weylHermitianForm_spec.1, smul_eq_mul, mul_one, add_sub_cancel_right]
  · rw [if_neg (by omega), if_neg hrs.ne', map_zero]

end Hermitian

end Published3.WeylFormSanity
