import Canon.Skein.Algebra.Twisting
import Mathlib.Algebra.Quaternion
import Mathlib.Tactic.FinCases

noncomputable section

open Set Kauffman
open scoped TensorProduct Manifold

local notation "𝕀" => Ioo (-1 : ℝ) 1

namespace TwistingSanity

section Twisting

variable {H : Type*} [AddCommGroup H] (ω : H →+ H →+ ℤ)

/-- Degenerate case: `[0] = 1` in `A`, for every biadditive form.
Catalogue: qt-def-twisting-algebra-a-generated-by-h-z. -/
theorem twistingAlgebra_of_zero : TwistingAlgebra.of ω 0 = 1 := by
  have h1 := RingQuot.mkAlgHom_rel ℂ (s := TwistingAlgebra.rel ω) (Or.inl ⟨0, rfl, rfl⟩)
  have h2 := RingQuot.mkAlgHom_rel ℂ (s := TwistingAlgebra.rel ω) (Or.inr ⟨0, 0, rfl, rfl⟩)
  rw [map_mul, map_one] at h1
  simp only [map_mul, map_zero, neg_zero, zpow_zero, one_smul, add_zero] at h2
  exact h2.symm.trans h1

/-- For an alternating form (`γ · γ = 0`, as for the intersection form), `[2γ] = 1`.
Catalogue: qt-def-twisting-algebra-a-generated-by-h-z. -/
theorem twistingAlgebra_of_two_nsmul (hω : ∀ γ, ω γ γ = 0) (γ : H) :
    TwistingAlgebra.of ω (2 • γ) = 1 := by
  have h1 := RingQuot.mkAlgHom_rel ℂ (s := TwistingAlgebra.rel ω) (Or.inl ⟨γ, rfl, rfl⟩)
  have h2 := RingQuot.mkAlgHom_rel ℂ (s := TwistingAlgebra.rel ω) (Or.inr ⟨γ, γ, rfl, rfl⟩)
  rw [map_mul, map_one] at h1
  simp only [map_mul, hω, neg_zero, zpow_zero, one_smul] at h2
  rw [two_nsmul]
  exact h2.symm.trans h1

end Twisting

/-- The standard symplectic form `(a, b) · (c, d) = ad - bc` on `ℤ²`. -/
def sympForm : ℤ × ℤ →+ ℤ × ℤ →+ ℤ :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => x.1 * y.2 - x.2 * y.1) fun y y' => by
      simp only [Prod.fst_add, Prod.snd_add]; ring) fun x x' => by
    refine AddMonoidHom.ext fun y => ?_
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, Prod.fst_add, Prod.snd_add]; ring

/-- Sign of the twist: on `ℤ²` with `e₁ · e₂ = 1`, `[e₁][e₂][e₁ + e₂] = i^{-1} = -i`.
Catalogue: qt-def-twisting-algebra-a-generated-by-h-z. -/
theorem twistingAlgebra_sympForm :
    TwistingAlgebra.of sympForm (1, 0) * TwistingAlgebra.of sympForm (0, 1) *
      TwistingAlgebra.of sympForm (1, 1) = algebraMap ℂ _ (-Complex.I) := by
  have h1 := RingQuot.mkAlgHom_rel ℂ (s := TwistingAlgebra.rel sympForm)
    (Or.inl ⟨((1, 1) : ℤ × ℤ), rfl, rfl⟩)
  have h2 := RingQuot.mkAlgHom_rel ℂ (s := TwistingAlgebra.rel sympForm)
    (Or.inr ⟨((1, 0) : ℤ × ℤ), ((0, 1) : ℤ × ℤ), rfl, rfl⟩)
  have hω : sympForm (1, 0) (0, 1) = 1 := by simp [sympForm]
  have hs : ((1, 0) : ℤ × ℤ) + (0, 1) = (1, 1) := by simp
  rw [map_mul, map_one] at h1
  rw [map_mul, map_smul, hω, hs] at h2
  unfold TwistingAlgebra.of
  rw [h2, smul_mul_assoc, h1, zpow_neg, zpow_one, Complex.inv_I, Algebra.algebraMap_eq_smul_one]

/-- Non-collapse: on `ℤ` with the zero form, `[1] ≠ 1` (the character `[n] ↦ (-1)ⁿ` exists).
Catalogue: qt-def-twisting-algebra-a-generated-by-h-z. -/
theorem twistingAlgebra_of_one_ne_one : TwistingAlgebra.of (0 : ℤ →+ ℤ →+ ℤ) 1 ≠ 1 := by
  let χ : TwistingAlgebra (0 : ℤ →+ ℤ →+ ℤ) →ₐ[ℂ] ℂ :=
    RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ fun n : ℤ => (-1 : ℂ) ^ n, by
      rintro x y (⟨γ, rfl, rfl⟩ | ⟨γ, δ, rfl, rfl⟩)
      · simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply]
        rw [← mul_zpow]; norm_num
      · simp only [map_mul, FreeAlgebra.lift_ι_apply, AddMonoidHom.zero_apply, neg_zero,
          zpow_zero, one_smul]
        rw [zpow_add₀ (by norm_num)]⟩
  intro h
  have := congrArg χ h
  norm_num [χ, TwistingAlgebra.of] at this

/-- `[L] ⊗ [γ] ∈ A(Σ)` for every framed link `L` and every integral class `γ` lifting the mod-2
class of `L` (`γ = [L] + 2c`; so `A(Σ)` twists by `[γ]` mod 2, not by `[L]` itself).
Catalogue: qt-con-the-degree-0-subalgebra-a. -/
theorem tmul_mem_degreeZeroSubalgebra (g : ℕ) {E₂ H₂ : Type*} [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [TopologicalSpace H₂]
    {𝓝 : ModelWithCorners ℝ E₂ H₂} {F : Type*} [TopologicalSpace F] [ChartedSpace H₂ F]
    [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E₂ = 2)] (φ : F ≃ₜ FiniteTypeSurface g ∅)
    (o : ManifoldOrientation (𝓝.prod 𝓘(ℝ, ℝ)) (F × 𝕀))
    (L : FramedLink (F × 𝕀)) (c : FiniteTypeSurface.FirstHomology g ∅) :
    SkeinAlgebra.of F o ℂ (-1) L ⊗ₜ[ℂ] TwistingAlgebra.of (FiniteTypeSurface.intersectionForm g ∅)
      (FiniteTypeSurface.linkHomologyClass (SurfaceFramedLink.transport φ L) + (2 : ℤ) • c) ∈
      ClosedSurface.degreeZeroSubalgebra g φ o := by
  refine Algebra.subset_adjoin ⟨QuotientAddGroup.mk (FiniteTypeSurface.linkHomologyClass
      (SurfaceFramedLink.transport φ L)), _, _,
    Submodule.subset_span ⟨L, rfl, rfl⟩, Submodule.subset_span ⟨_, ?_, rfl⟩, rfl⟩
  rw [← QuotientAddGroup.mk_neg, QuotientAddGroup.eq]
  exact AddMonoidHom.mem_range.2
    ⟨-FiniteTypeSurface.linkHomologyClass (SurfaceFramedLink.transport φ L) - c, by
      change (2 : ℤ) •
        (-FiniteTypeSurface.linkHomologyClass (SurfaceFramedLink.transport φ L) - c) = _
      abel⟩

/-- Degenerate case (the empty multicurve): `1 ⊗ [2c] ∈ A(Σ)` for every `c ∈ H₁(Σ; ℤ)`.
Catalogue: qt-con-the-degree-0-subalgebra-a. -/
theorem one_tmul_mem_degreeZeroSubalgebra (g : ℕ) {E₂ H₂ : Type*} [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [TopologicalSpace H₂]
    {𝓝 : ModelWithCorners ℝ E₂ H₂} {F : Type*} [TopologicalSpace F] [ChartedSpace H₂ F]
    [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E₂ = 2)] (φ : F ≃ₜ FiniteTypeSurface g ∅)
    (o : ManifoldOrientation (𝓝.prod 𝓘(ℝ, ℝ)) (F × 𝕀)) (c : FiniteTypeSurface.FirstHomology g ∅) :
    (1 : SkeinAlgebra F o ℂ (-1)) ⊗ₜ[ℂ]
      TwistingAlgebra.of (FiniteTypeSurface.intersectionForm g ∅) ((2 : ℤ) • c) ∈
      ClosedSurface.degreeZeroSubalgebra g φ o := by
  have : IsEmpty (FramedLink.empty (F × 𝕀)).ι :=
    inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (SurfaceFramedLink.transport φ (FramedLink.empty (F × 𝕀))).ι :=
    inferInstanceAs (IsEmpty Empty)
  have he : SkeinAlgebra.of F o ℂ (-1) (FramedLink.empty _) = 1 := by
    have := RingQuot.mkAlgHom_rel ℂ (s := stackRel F o ℂ (-1))
      (Or.inr (Or.inl ⟨FramedLink.empty _,
        Set.eq_empty_iff_forall_notMem.2 fun _ ⟨k, _⟩ => isEmptyElim k, rfl, rfl⟩))
    rwa [map_one] at this
  rw [← he]
  refine Algebra.subset_adjoin ⟨0, _, _, Submodule.subset_span ⟨FramedLink.empty _, ?_, rfl⟩,
    Submodule.subset_span ⟨_, ?_, rfl⟩, rfl⟩
  · simp only [FiniteTypeSurface.linkHomologyClass, Finset.univ_eq_empty, Finset.sum_empty,
      QuotientAddGroup.mk_zero]
  · rw [neg_zero, QuotientAddGroup.eq_zero_iff]
    exact AddMonoidHom.mem_range.2 ⟨c, rfl⟩

section UqSo3

variable (R : Type*) [CommRing R]

/-- Degenerate case `A = 1` (`δ = 0`): the relations say `X₁X₂ = X₂X₁`.
Catalogue: qt-def-u-q-so3. -/
theorem nonstandardUqSo3_commute_at_one :
    NonstandardUqSo3.gen R 1 0 * NonstandardUqSo3.gen R 1 1 =
      NonstandardUqSo3.gen R 1 1 * NonstandardUqSo3.gen R 1 0 := by
  have h := RingQuot.mkAlgHom_rel R (s := NonstandardUqSo3.rel R 1) ⟨0, rfl, rfl⟩
  simp only [map_sub, map_mul, map_zero, inv_one, Units.val_one, one_pow, sub_self, zero_smul,
    one_smul, zero_add] at h
  exact sub_eq_zero.1 h

/-- A character: `Xᵢ ↦ A + A⁻¹` (at `A = -1`, the trivial character `γ ↦ -tr 1 = -2`)
respects the relations, since `(A - A⁻¹)(A + A⁻¹)² = (A² - A⁻²)(A + A⁻¹)`.
Catalogue: qt-def-u-q-so3. -/
theorem nonstandardUqSo3_exists_character (A : Rˣ) :
    ∃ χ : NonstandardUqSo3 R A →ₐ[R] R, ∀ i, χ (NonstandardUqSo3.gen R A i) = (A : R) + ↑A⁻¹ := by
  refine ⟨RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun _ => (A : R) + ↑A⁻¹, ?_⟩, fun i => ?_⟩
  · rintro x y ⟨i, rfl, rfl⟩
    simp only [map_sub, map_smul, map_mul, FreeAlgebra.lift_ι_apply, smul_eq_mul]
    ring
  · simp [NonstandardUqSo3.gen]

/-- A noncommutative representation in the quaternions: `Xᵢ ↦ (A - A⁻¹) eᵢ` (`e₁e₂ = e₃`
cyclically, `eᵢ eⱼ = -eⱼ eᵢ`), which fixes the order of the factors in `[Xᵢ, Xᵢ₊₁]_A`.
Catalogue: qt-def-u-q-so3. -/
theorem nonstandardUqSo3_exists_quaternion (A : Rˣ) :
    ∃ ρ : NonstandardUqSo3 R A →ₐ[R] QuaternionAlgebra R (-1) 0 (-1),
      ρ (NonstandardUqSo3.gen R A 0) = ⟨0, (A : R) - ↑A⁻¹, 0, 0⟩ ∧
      ρ (NonstandardUqSo3.gen R A 1) = ⟨0, 0, (A : R) - ↑A⁻¹, 0⟩ ∧
      ρ (NonstandardUqSo3.gen R A 2) = ⟨0, 0, 0, (A : R) - ↑A⁻¹⟩ := by
  let e : Fin 3 → QuaternionAlgebra R (-1) 0 (-1) := ![⟨0, (A : R) - ↑A⁻¹, 0, 0⟩,
    ⟨0, 0, (A : R) - ↑A⁻¹, 0⟩, ⟨0, 0, 0, (A : R) - ↑A⁻¹⟩]
  refine ⟨RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R e, ?_⟩, ?_, ?_, ?_⟩
  · rintro x y ⟨i, rfl, rfl⟩
    fin_cases i <;> ext <;> simp [e] <;> ring
  all_goals simp [NonstandardUqSo3.gen, e]

end UqSo3

end TwistingSanity

namespace TwistingSanity

/-- When the intersection form of `Σ_g` vanishes (mathematically exactly `g = 0`), `A(Σ_g)` is not
the one-point type: `[γ] ↦ 1` is a character, so `1 ≠ 0`. Rules out the collapsed algebra.
Catalogue: qt-def-twisting-algebra-a-generated-by-h-z. -/
theorem homologyTwistingAlgebra_nontrivial (g : ℕ)
    (h : FiniteTypeSurface.intersectionForm g ∅ = 0) :
    Nontrivial (ClosedSurface.HomologyTwistingAlgebra g) := by
  let χ : ClosedSurface.HomologyTwistingAlgebra g →ₐ[ℂ] ℂ :=
    RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ fun _ => (1 : ℂ), by
      rintro x y (⟨γ, rfl, rfl⟩ | ⟨γ, δ, rfl, rfl⟩)
      · simp
      · simp [h]⟩
  exact ⟨⟨1, 0, fun h0 => by simpa using congrArg χ h0⟩⟩

/-- The empty link has integral class `0` (the only link whose class is computable here; the value
coincides with the fallback `0`).
Catalogue: qt-con-the-degree-0-subalgebra-a. -/
theorem linkHomologyClass_empty {g : ℕ} {V : Finset (ClosedSurface g)} :
    FiniteTypeSurface.linkHomologyClass (FramedLink.empty (FiniteTypeSurface g V × 𝕀)) = 0 := by
  have : IsEmpty (FramedLink.empty (FiniteTypeSurface g V × 𝕀)).ι :=
    inferInstanceAs (IsEmpty Empty)
  simp only [FiniteTypeSurface.linkHomologyClass, Finset.univ_eq_empty, Finset.sum_empty]

/-- When the skein algebra is nontrivial, its degree-`0` piece is not `⊥`: it contains the class of
the empty link, which is `1 ≠ 0`. Rules out the junk value `⊥` (not `⊤`).
Catalogue: qt-con-the-degree-0-subalgebra-a. -/
theorem skeinGradedPiece_zero_ne_bot {g : ℕ} {V : Finset (ClosedSurface g)}
    {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [TopologicalSpace H₂] {𝓝 : ModelWithCorners ℝ E₂ H₂} {F : Type*} [TopologicalSpace F]
    [ChartedSpace H₂ F] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E₂ = 2)] (φ : F ≃ₜ FiniteTypeSurface g V)
    (o : ManifoldOrientation (𝓝.prod 𝓘(ℝ, ℝ)) (F × 𝕀)) (R : Type*) [CommRing R] (A : Rˣ)
    [Nontrivial (SkeinAlgebra F o R A)] :
    skeinGradedPiece φ o R A 0 ≠ ⊥ := by
  have : IsEmpty (FramedLink.empty (F × 𝕀)).ι :=
    inferInstanceAs (IsEmpty Empty)
  have hI : IsEmpty (SurfaceFramedLink.transport φ (FramedLink.empty (F × 𝕀))).ι :=
    inferInstanceAs (IsEmpty Empty)
  have he : SkeinAlgebra.of F o R A (FramedLink.empty _) = 1 := by
    have := RingQuot.mkAlgHom_rel R (s := stackRel F o R A)
      (Or.inr (Or.inl ⟨FramedLink.empty _,
        Set.eq_empty_iff_forall_notMem.2 fun _ ⟨k, _⟩ => isEmptyElim k, rfl, rfl⟩))
    rwa [map_one] at this
  intro hb
  have hm : SkeinAlgebra.of F o R A (FramedLink.empty _) ∈ skeinGradedPiece φ o R A 0 :=
    Submodule.subset_span ⟨FramedLink.empty _, by
      simp only [FiniteTypeSurface.linkHomologyClass, Finset.univ_eq_empty, Finset.sum_empty,
        QuotientAddGroup.mk_zero], rfl⟩
  rw [hb, Submodule.mem_bot, he] at hm
  exact one_ne_zero hm

/-- When the intersection form of `Σ_g` vanishes, the degree-`0` piece of `A` is not `⊥`: it
contains `[0] = 1 ≠ 0`. Rules out the junk value `⊥` (not `⊤`).
Catalogue: qt-con-the-degree-0-subalgebra-a. -/
theorem twistingGradedPiece_zero_ne_bot (g : ℕ)
    (h : FiniteTypeSurface.intersectionForm g ∅ = 0) :
    ClosedSurface.twistingGradedPiece g 0 ≠ ⊥ := by
  have := homologyTwistingAlgebra_nontrivial g h
  intro hb
  have hm : TwistingAlgebra.of (FiniteTypeSurface.intersectionForm g ∅) 0 ∈
      ClosedSurface.twistingGradedPiece g 0 :=
    Submodule.subset_span ⟨0, QuotientAddGroup.mk_zero _, rfl⟩
  rw [hb, Submodule.mem_bot, twistingAlgebra_of_zero] at hm
  exact one_ne_zero hm

end TwistingSanity
