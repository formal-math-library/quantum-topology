/-
Tests of the star structures of a quantum group.
-/
import Canon.Published3.QuantumGroup.StarStructure
import Canon.Published3.QuantumGroup.ChevalleyInvolution
import Canon.Published3.QuantumGroup.Symmetries
import Canon.Lemmas.QuantumGroup.GeneratorNonzero
import Canon.QuantumGroup.UqBar
import Mathlib.Analysis.Complex.Circle

/-!
# Tests of the star structures of a quantum group

* The star structure exchanges `E_i` and `F_i`, inverts the `K_μ` and is antilinear.
* Over `ℚ(q)` it is the composite of the bar involution, the Chevalley involution and the
  antiinvolution `σ` of Khovanov and Lauda.
* Over the complex numbers it exists for every `q` on the unit circle, and for no other `q` as soon
  as the quantum group has a generator `E_i`.
* On the integral form and on its specialisations it exchanges the divided powers `E_i^(n)` and
  `F_i^(n)`.
-/

noncomputable section

namespace Published3.QuantumGroup.StarStructureSanity

open _root_.QuantumGroup ComplexConjugate

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)

section Generic

variable {k : Type*} [Field k] {q : kˣ} (σ : k →+* k) (hσ : ∀ c, σ (σ c) = c)
  (hq : Units.map (σ : k →* k) q = q⁻¹)

/-- The star structure on the generators. -/
theorem starStructure_generators (i : I) (μ : Λ) :
    (starStructure R σ hσ hq).star (Uq.E k q R i) = Uq.F k q R i ∧
      (starStructure R σ hσ hq).star (Uq.F k q R i) = Uq.E k q R i ∧
        (starStructure R σ hσ hq).star (Uq.K k q R μ) = Uq.K k q R (-μ) := by
  obtain ⟨h1, h2, h3⟩ := (StarStructure.existsUnique_starRing R σ hq hσ).choose_spec.1
  refine ⟨h2 i, ?_, h3 μ⟩
  rw [← h2 i]
  exact (starStructure R σ hσ hq).star_involutive _

/-- The star structure is antilinear. -/
theorem starStructure_smul (c : k) (x : Uq k q R) :
    (starStructure R σ hσ hq).star (c • x) = σ c • (starStructure R σ hσ hq).star x :=
  (StarStructure.existsUnique_starRing R σ hq hσ).choose_spec.1.1 c x

/-- The product of two generators. -/
theorem starStructure_E_mul_K (i : I) (μ : Λ) :
    (starStructure R σ hσ hq).star (Uq.E k q R i * Uq.K k q R μ) =
      Uq.K k q R (-μ) * Uq.F k q R i := by
  refine ((starStructure R σ hσ hq).star_mul _ _).trans ?_
  rw [(starStructure_generators R σ hσ hq i μ).1, (starStructure_generators R σ hσ hq i μ).2.2]

end Generic

/-- Over `ℚ(q)` the star structure is the composite of three symmetries of the quantum group: the
bar involution, the Chevalley involution and the antiinvolution `σ`. -/
theorem starStructure_ratFuncBar (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) :
    (starStructure R ratFuncBar ratFuncBar_ratFuncBar StarStructure.units_map_ratFuncBar).star x =
      sigma (RatFunc ℚ) (genericParameter ℚ) R
        (chevalleyInvolution (RatFunc ℚ) (genericParameter ℚ) R (Uq.barInvolution R x)) := by
  have h1 : Uq.barInvolution R = Uq.barHom R ratFuncBar StarStructure.units_map_ratFuncBar := by
    obtain ⟨-, h2, h3, h4, h5⟩ := (Uq.existsUnique_bar R).choose_spec.1
    exact Uq.ringHom_ext_semilinear h2 (Uq.barHom_smul R _ _)
      (fun i => (h3 i).trans (Uq.barHom_E R _ _ i).symm)
      (fun i => (h4 i).trans (Uq.barHom_F R _ _ i).symm)
      (fun μ => (h5 μ).trans (Uq.barHom_K R _ _ μ).symm)
  rw [h1]
  exact StarStructure.star_eq_starMap R ratFuncBar StarStructure.units_map_ratFuncBar
    (StarStructure.existsUnique_starRing R ratFuncBar StarStructure.units_map_ratFuncBar
      ratFuncBar_ratFuncBar).choose_spec.1 x

/-- Over the complex numbers the condition on `q` holds on the whole unit circle. -/
theorem units_map_conj_circle (z : Circle) :
    Units.map (starRingEnd ℂ : ℂ →* ℂ) (Circle.toUnits z) = (Circle.toUnits z)⁻¹ := by
  ext
  simpa using (Circle.coe_inv_eq_conj z).symm

/-- Over the complex numbers there is no such star structure when `q` is not on the unit circle, as
soon as there is a generator `E_i`. -/
theorem norm_eq_one_of_starRing {q : ℂˣ} (i : I) (s : StarRing (Uq ℂ q R))
    (h1 : ∀ (c : ℂ) x, s.star (c • x) = conj c • s.star x)
    (h2 : s.star (Uq.E ℂ q R i) = Uq.F ℂ q R i)
    (h3 : ∀ μ, s.star (Uq.K ℂ q R μ) = Uq.K ℂ q R (-μ)) : ‖(q : ℂ)‖ = 1 := by
  have hp : R.pairing i (R.root i) = 2 * C.d i := by
    rw [LatticeDatum.pairing_root, C.cartan_diag, mul_comm]
  have hd := C.d_pos i
  have hr : R.root i ≠ -R.root i := by
    intro h
    have h := congrArg (R.pairing i) h
    rw [map_neg, hp] at h
    omega
  have key : ∀ n : ℕ, n ≠ 0 → ‖(q : ℂ)‖ ^ n = 1 → ‖(q : ℂ)‖ = 1 := fun n hn h =>
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 h
  by_cases hq : ((q ^ C.d i : ℂˣ) : ℂ) - ((q ^ C.d i)⁻¹ : ℂˣ) = 0
  · refine key (C.d i + C.d i) (by omega) ?_
    have h : q ^ C.d i = (q ^ C.d i)⁻¹ := Units.ext (sub_eq_zero.1 hq)
    have h := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) (mul_eq_one_iff_eq_inv.2 h)
    rwa [← pow_add, Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one] at h
  · have h4 := congrArg s.star (Uq.K_mul_E (k := ℂ) (q := q) (R := R) (R.root i) i)
    have h5 := Uq.K_mul_F (k := ℂ) (q := q) (R := R) (-R.root i) i
    rw [h1, s.star_mul, s.star_mul, h2, h3, h5, smul_smul] at h4
    have h6 := Uq.F_mul_K_ne_zero ℂ q R i (-R.root i) hq hr
    have h7 := smul_left_injective ℂ h6 ((one_smul ℂ _).trans h4)
    rw [map_neg, neg_neg, hp] at h7
    have h8 := congrArg norm h7
    rw [norm_one, norm_mul, RCLike.norm_conj, ← sq, Units.val_zpow_eq_zpow_val, norm_zpow] at h8
    refine key (2 * C.d i * 2) (by omega) ?_
    rw [pow_mul, ← zpow_natCast _ (2 * C.d i)]
    exact_mod_cast h8.symm

private theorem coe_lusztigStarStructure (x : Uq.lusztigForm ℤ ℚ R) :
    ((lusztigStarStructure R).star x : Uq (RatFunc ℚ) (genericParameter ℚ) R) =
      StarStructure.starMap R ratFuncBar StarStructure.units_map_ratFuncBar x := by
  have h := (StarStructure.existsUnique_starRing R ratFuncBar StarStructure.units_map_ratFuncBar
    ratFuncBar_ratFuncBar).choose_spec.1
  exact ((StarStructure.existsUnique_integral_starRing R _ h).choose_spec.1 x).trans
    (StarStructure.star_eq_starMap R _ _ h _)

/-- The integral form: the star structure exchanges the divided powers `E_i^(n)` and `F_i^(n)`. -/
theorem lusztigStarStructure_dividedPower (i : I) (n : ℕ) {x y : Uq.lusztigForm ℤ ℚ R}
    (hx : (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) =
      dividedPowerB (genericParameter ℚ ^ C.d i) (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) n)
    (hy : (y : Uq (RatFunc ℚ) (genericParameter ℚ) R) =
      dividedPowerB (genericParameter ℚ ^ C.d i) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) n) :
    (lusztigStarStructure R).star x = y ∧ (lusztigStarStructure R).star y = x := by
  have h : (lusztigStarStructure R).star x = y := by
    refine Subtype.ext ?_
    rw [hy, coe_lusztigStarStructure, hx,
      StarStructure.starMap_dividedPower _ _ _ _ (StarStructure.units_map_ratFuncBar_pow _),
      StarStructure.starMap_E]
  exact ⟨h, h ▸ (lusztigStarStructure R).star_involutive x⟩

/-- The integral form: the star structure inverts the elements `K_μ`. -/
theorem lusztigStarStructure_K (μ : Λ) {x : Uq.lusztigForm ℤ ℚ R}
    (hx : (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) =
      Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ) :
    (lusztigStarStructure R).star x * x = 1 := by
  refine Subtype.ext ?_
  have h := coe_lusztigStarStructure R x
  rw [hx, StarStructure.starMap_K] at h
  exact (congrArg₂ (· * ·) h hx).trans (Uq.K_neg_mul_K μ)

/-- The integral form: the scalar `q` becomes `q⁻¹`. -/
theorem lusztigStarStructure_parameter_smul {x y : Uq.lusztigForm ℤ ℚ R}
    (h : (y : Uq (RatFunc ℚ) (genericParameter ℚ) R) =
      (genericParameter ℚ : RatFunc ℚ) • (x : Uq (RatFunc ℚ) (genericParameter ℚ) R)) :
    ((lusztigStarStructure R).star x : Uq (RatFunc ℚ) (genericParameter ℚ) R) =
      (genericParameter ℚ : RatFunc ℚ) •
        ((lusztigStarStructure R).star y : Uq (RatFunc ℚ) (genericParameter ℚ) R) := by
  have h1 : ratFuncBar (genericParameter ℚ : RatFunc ℚ) =
      (((genericParameter ℚ)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) :=
    congrArg Units.val StarStructure.units_map_ratFuncBar
  rw [coe_lusztigStarStructure, coe_lusztigStarStructure, h, StarStructure.starMap_smul, h1,
    smul_smul, Units.mul_inv, one_smul]

section Specialisation

variable {B : Type*} [CommRing B] {ζ : Bˣ} (σ : B →+* B) (hσ : ∀ b, σ (σ b) = b)
  (hζ : Units.map (σ : B →* B) ζ = ζ⁻¹)

/-- The specialisation: the values on the generators. -/
theorem specialisedStarStructure_generators (i : I) (n : ℕ) (μ : Λ) :
    (specialisedStarStructure R σ hσ hζ).star (RestrictedUq.E R B ζ i n) =
        RestrictedUq.F R B ζ i n ∧
      (specialisedStarStructure R σ hσ hζ).star (RestrictedUq.F R B ζ i n) =
        RestrictedUq.E R B ζ i n ∧
      (specialisedStarStructure R σ hσ hζ).star (RestrictedUq.K R B ζ μ) =
        RestrictedUq.K R B ζ (-μ) := by
  obtain ⟨-, h2, h3⟩ :=
    (StarStructure.existsUnique_specialisation_starRing R ζ σ hζ hσ).choose_spec.1
  refine ⟨h2 i n, ?_, h3 μ⟩
  rw [← h2 i n]
  exact (specialisedStarStructure R σ hσ hζ).star_involutive _

/-- The star structure of the specialisation is antilinear. -/
theorem specialisedStarStructure_smul (b : B) (x : RestrictedUq R B ζ) :
    (specialisedStarStructure R σ hσ hζ).star (b • x) =
      σ b • (specialisedStarStructure R σ hσ hζ).star x :=
  (StarStructure.existsUnique_specialisation_starRing R ζ σ hζ hσ).choose_spec.1.1 b x

/-- The map from the integral form to its specialisation preserves the star structures. -/
theorem specialisedStarStructure_ofLusztigForm (x : Uq.lusztigForm ℤ ℚ R) :
    (specialisedStarStructure R σ hσ hζ).star (RestrictedUq.ofLusztigForm R B ζ x) =
      RestrictedUq.ofLusztigForm R B ζ ((lusztigStarStructure R).star x) := by
  refine (StarStructure.star_eq_specialisationStarMap R ζ σ hζ
    (StarStructure.existsUnique_specialisation_starRing R ζ σ hζ hσ).choose_spec.1 _).trans
      ((StarStructure.specialisationStarMap_of R ζ σ hζ x).trans (congrArg _ (Subtype.ext ?_)))
  rw [coe_lusztigStarStructure, StarStructure.coe_integralStarMap]

end Specialisation

end Published3.QuantumGroup.StarStructureSanity

end
