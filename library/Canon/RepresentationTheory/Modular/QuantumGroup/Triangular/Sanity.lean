import Canon.RepresentationTheory.Modular.QuantumGroup.Triangular
import Mathlib.CategoryTheory.Adjunction.Unique

noncomputable section

open CategoryTheory TensorProduct QuantumGroup QuantumGroup.DrinfeldJimbo FractionRing
  DeformedWeightModule

universe w

namespace TriangularSanity

section U2

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A P C : Matrix ι ι ℤ) (R : Type*) [CommRing R]
  (ζ : Rˣ)

/-- `K_μ K_ν = K_{μ+ν}` in `U_q`. -/
theorem K_mul_K (μ ν : ι → ℤ) : (K μ * K ν : DrinfeldJimbo ℚ A P C) = K (μ + ν) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc ℚ) (Rel.K_add (k := ℚ) (A := A) (P := P) (C := C) μ ν)
  rw [map_mul] at h
  exact h

end U2

section Parabolic

variable {k U : Type*} [CommRing k] [Ring U] [Algebra k U] (f : U) (U0 Uplus : Subalgebra k U)

/-- `F_α s e ∈ P(α)` for `s ∈ U⁰`, `e ∈ U⁺`: the factors come in the order `U(-α) U⁰ U⁺`.
Catalogue: rt-con-subalgebra-p-u-u-0u. -/
theorem mul_mem_parabolicPart {s e : U} (hs : s ∈ U0) (he : e ∈ Uplus) :
    f * s * e ∈ parabolicPart f U0 Uplus :=
  Submodule.mul_mem_mul (Submodule.mul_mem_mul
    ((Subalgebra.mem_toSubmodule _).2 (Algebra.subset_adjoin (Set.mem_singleton f)))
    ((Subalgebra.mem_toSubmodule _).2 hs)) ((Subalgebra.mem_toSubmodule _).2 he)

/-- `F_α ∈ P(α)`.
Catalogue: rt-con-subalgebra-p-u-u-0u. -/
theorem self_mem_parabolicPart : f ∈ parabolicPart f U0 Uplus := by
  simpa using mul_mem_parabolicPart f U0 Uplus U0.one_mem Uplus.one_mem

/-- Degenerate: with `F_α = 0` and `U⁰ = U⁺ = k`, `P(α) = k·1`.
Catalogue: rt-con-subalgebra-p-u-u-0u. -/
theorem parabolicPart_zero_bot : parabolicPart (0 : U) (⊥ : Subalgebra k U) ⊥ = 1 := by
  unfold parabolicPart
  simp [Algebra.adjoin_singleton_zero, Algebra.toSubmodule_bot]

/-- In `ℚ[x₀, x₁, x₂, x₃]` with `F_α = x₀`, `U⁰ = ℚ[x₁]`, `U⁺ = ℚ[x₂]`: `x₃ ∉ P(α)` (`P(α)` is
spanned by the products `a s e`, not all of `U`).
Catalogue: rt-con-subalgebra-p-u-u-0u. -/
theorem X_three_not_mem_parabolicPart :
    (MvPolynomial.X 3 : MvPolynomial (Fin 4) ℚ) ∉ parabolicPart (MvPolynomial.X 0)
      (Algebra.adjoin ℚ {MvPolynomial.X 1}) (Algebra.adjoin ℚ {MvPolynomial.X 2}) := by
  have hT : ∀ i : Fin 4, i ≠ 3 → Algebra.adjoin ℚ {(MvPolynomial.X i : MvPolynomial (Fin 4) ℚ)} ≤
      MvPolynomial.supported ℚ {3}ᶜ :=
    fun i hi => Algebra.adjoin_le (Set.singleton_subset_iff.2 (MvPolynomial.X_mem_supported.2 hi))
  intro h
  have h3 : (MvPolynomial.X 3 : MvPolynomial (Fin 4) ℚ) ∈ MvPolynomial.supported ℚ {3}ᶜ := by
    let T := Subalgebra.toSubmodule (MvPolynomial.supported ℚ {(3 : Fin 4)}ᶜ)
    refine (Submodule.mul_le (P := T).2 (fun a ha e he => ?_) h :)
    refine (Subalgebra.mem_toSubmodule _).2 (mul_mem ?_ (hT 2 (by decide) he))
    exact (Subalgebra.mem_toSubmodule _).1 (Submodule.mul_le (P := T).2 (fun f hf s hs =>
      (Subalgebra.mem_toSubmodule _).2 (mul_mem (hT 0 (by decide) hf) (hT 1 (by decide) hs))) ha)
  exact MvPolynomial.X_mem_supported.1 h3 rfl

end Parabolic

section LocalAtOne

/-- `v⁻¹ ∈ A'`: `A'` is a localization of `ℚ[v, v⁻¹]` (at `v - 1`, not at `v`).
Catalogue: rt-con-localization-u-u-v-1. -/
theorem inv_X_mem_localRingAtOne : (RatFunc.X : RatFunc ℚ)⁻¹ ∈ localRingAtOne :=
  Subring.subset_closure (Or.inr ⟨Polynomial.X, by simp, by rw [RatFunc.algebraMap_X]⟩)

/-- `(v + 1)⁻¹ ∈ A'` (`v + 1` is a unit at `v = 1`).
Catalogue: rt-con-localization-u-u-v-1. -/
theorem inv_X_add_one_mem_localRingAtOne : (RatFunc.X + 1 : RatFunc ℚ)⁻¹ ∈ localRingAtOne :=
  Subring.subset_closure (Or.inr ⟨Polynomial.X + 1, by norm_num,
    by simp [RatFunc.algebraMap_X]⟩)

open Polynomial in
/-- The fractions `p / q` with `q(1) ≠ 0`, written without division. -/
def fracGoodAtOne : Subring (RatFunc ℚ) where
  carrier := {f | ∃ p q : ℚ[X], q.eval 1 ≠ 0 ∧
    f * algebraMap ℚ[X] (RatFunc ℚ) q = algebraMap ℚ[X] (RatFunc ℚ) p}
  mul_mem' := by
    rintro f g ⟨p₁, q₁, hq₁, h₁⟩ ⟨p₂, q₂, hq₂, h₂⟩
    refine ⟨p₁ * p₂, q₁ * q₂, by simp [hq₁, hq₂], ?_⟩
    simp only [map_mul]; rw [← h₁, ← h₂]; ring
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro f g ⟨p₁, q₁, hq₁, h₁⟩ ⟨p₂, q₂, hq₂, h₂⟩
    refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by simp [hq₁, hq₂], ?_⟩
    simp only [map_mul, map_add]; rw [← h₁, ← h₂]; ring
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' := by
    rintro f ⟨p, q, hq, h⟩
    exact ⟨-p, q, hq, by simp [neg_mul, h]⟩

open Polynomial in
theorem mem_fracGoodAtOne {f : RatFunc ℚ} : f ∈ fracGoodAtOne ↔ ∃ p q : ℚ[X], q.eval 1 ≠ 0 ∧
    f * algebraMap ℚ[X] (RatFunc ℚ) q = algebraMap ℚ[X] (RatFunc ℚ) p := Iff.rfl

/-- `(v - 1)⁻¹ ∉ A'`: `A'` is the localization at `v - 1`, not all of `ℚ(v)`.
Catalogue: rt-con-localization-u-u-v-1. -/
theorem inv_X_sub_one_not_mem_localRingAtOne :
    (RatFunc.X - 1 : RatFunc ℚ)⁻¹ ∉ localRingAtOne := by
  intro hmem
  have hle : localRingAtOne ≤ fracGoodAtOne := by
    unfold localRingAtOne
    rw [Subring.closure_le]
    rintro x (⟨p, rfl⟩ | ⟨g, hg, rfl⟩)
    · exact mem_fracGoodAtOne.2 ⟨p, 1, by simp, by simp⟩
    · have hg0 : algebraMap (Polynomial ℚ) (RatFunc ℚ) g ≠ 0 :=
        RatFunc.algebraMap_ne_zero fun h0 => hg (by simp [h0])
      exact mem_fracGoodAtOne.2 ⟨1, g, hg, by simp [hg0]⟩
  obtain ⟨p, q, hq, h⟩ := mem_fracGoodAtOne.1 (hle hmem)
  have h1 : (Polynomial.X - 1 : Polynomial ℚ) ≠ 0 := by
    simpa using Polynomial.X_sub_C_ne_zero (1 : ℚ)
  have hX : (RatFunc.X - 1 : RatFunc ℚ) ≠ 0 := by
    simpa using RatFunc.algebraMap_ne_zero h1
  have hq' : algebraMap (Polynomial ℚ) (RatFunc ℚ) q =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (p * (Polynomial.X - 1)) := by
    rw [map_mul, ← h]
    simp only [map_sub, RatFunc.algebraMap_X, map_one]
    rw [mul_comm (RatFunc.X - 1 : RatFunc ℚ)⁻¹, mul_assoc, inv_mul_cancel₀ hX, mul_one]
  have hq'' := IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ) hq'
  apply hq
  rw [hq'']
  simp

end LocalAtOne

section QuasiR

/-- `a_1 = -(v^d - v^{-d})`.
Catalogue: rt-con-lusztig-s-quasi-r-matrix. -/
theorem quasiRCoeff_one (d : ℤ) : quasiRCoeff d 1 =
    -(((ratParam ℚ ^ d : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
      ((ratParam ℚ ^ (-d) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) := by
  simp [quasiRCoeff, balancedInt]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A P C : Matrix ι ι ℤ)

/-- The first summand of `R_α` is `a_1 K_α⁻¹ E_α ⊗ F_α K_α`.
Catalogue: rt-con-lusztig-s-quasi-r-matrix. -/
theorem rankOneQuasiRMatrix_one (a : ι) : rankOneQuasiRMatrix A P C a 1 =
    quasiRCoeff (A a a / 2) 1 • ((K (-C a) * E a : DrinfeldJimbo ℚ A P C) ⊗ₜ[RatFunc ℚ]
      (F a * K (C a) : DrinfeldJimbo ℚ A P C)) := by
  simp [rankOneQuasiRMatrix, balancedDividedPower, balancedFactorial, balancedInt]

end QuasiR

section RootLocalization

/-- For one root (`S = A = ℤ`, `h = 2`), `A^β = A`: `h_β` itself is not inverted in `A^β`.
Catalogue: rt-con-localizations-s-algebra-standing-assumption. -/
theorem rootLocalizationExcept_unit :
    rootLocalizationExcept ℤ ℤ (fun _ : Unit => (2 : ℤ)) () = ⊥ := by
  refine le_antisymm (Algebra.adjoin_le ?_) bot_le
  rintro x ⟨α, hα, -⟩
  exact absurd (Subsingleton.elim α ()) hα

/-- For one root, `ℤ` satisfies the standing assumption `A = ⋂ A^β`.
Catalogue: rt-con-localizations-s-algebra-standing-assumption. -/
theorem isRootIntersection_unit : IsRootIntersection ℤ ℤ (fun _ : Unit => (2 : ℤ)) :=
  le_antisymm (iInf_le_of_le () (le_of_eq rootLocalizationExcept_unit)) bot_le

/-- `1/2 ∈ A^∅` for `A = ℤ`, `h = 2`.
Catalogue: rt-con-localizations-s-algebra-standing-assumption. -/
theorem half_mem_rootLocalization :
    (2 : FractionRing ℤ)⁻¹ ∈ rootLocalization ℤ ℤ (fun _ : Unit => (2 : ℤ)) :=
  Algebra.subset_adjoin ⟨(), by simp⟩

end RootLocalization

section Wall

variable (U0 : Type*) [CommRing U0] [IsDomain U0] {ι : Type*} (br : ι → ℤ → U0)

/-- For `p = 1` there is no `j` with `0 < j < p`: `B = U⁰`.
Catalogue: rt-con-subalgebra-b-field-fractions-u-0-localizations-b-b-b-0-b-0. -/
theorem wallLocalization_one : wallLocalization U0 br 1 = ⊥ := by
  refine le_antisymm (Algebra.adjoin_le ?_) bot_le
  rintro x ⟨α, j, hj0, hj1, -⟩
  exfalso
  omega

/-- For one positive root `β`, `B_β = B`.
Catalogue: rt-con-subalgebra-b-field-fractions-u-0-localizations-b-b-b-0-b-0. -/
theorem wallLocalizationExcept_unit (br : Unit → ℤ → U0) (p : ℕ) :
    wallLocalizationExcept U0 br p () = wallLocalization U0 br p := by
  have h : Algebra.adjoin U0 {x : FractionRing U0 |
      ∃ α : Unit, α ≠ () ∧ x = (algebraMap U0 _ (br α 0))⁻¹} = ⊥ := by
    refine le_antisymm (Algebra.adjoin_le ?_) bot_le
    rintro x ⟨α, hα, -⟩
    exact absurd (Subsingleton.elim α ()) hα
  rw [wallLocalizationExcept, h, sup_bot_eq]

/-- `H_β⁻¹ ∈ B_0`.
Catalogue: rt-con-subalgebra-b-field-fractions-u-0-localizations-b-b-b-0-b-0. -/
theorem inv_mem_wallLocalizationAll (p : ℕ) (β : ι) :
    (algebraMap U0 (FractionRing U0) (br β 0))⁻¹ ∈ wallLocalizationAll U0 br p :=
  Algebra.mem_sup_right (Algebra.subset_adjoin ⟨β, rfl⟩)

end Wall

section WallCases

variable (U0 : Type*) [CommRing U0] [IsDomain U0] {ι : Type*}

/-- Adjoining each `(br α j)⁻¹`, `0 < j < p`, gives the same subalgebra as adjoining the inverse
of each product `∏_{j=1}^{p-1} br α j`, when no `br α j` with `0 < j < p` vanishes.
Catalogue: rt-con-subalgebra-b-field-fractions-u-0-localizations-b-b-b-0-b-0. -/
theorem wallLocalization_eq_adjoin_prod (br : ι → ℤ → U0) (p : ℕ)
    (hbr : ∀ α j, 0 < j → j < (p : ℤ) → br α j ≠ 0) :
    wallLocalization U0 br p = Algebra.adjoin U0 (Set.range fun α =>
      (algebraMap U0 (FractionRing U0) (∏ j ∈ Finset.Ioo (0 : ℤ) p, br α j))⁻¹) := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro x ⟨α, j, hj0, hjp, rfl⟩
    have hmem : j ∈ Finset.Ioo (0 : ℤ) p := Finset.mem_Ioo.2 ⟨hj0, hjp⟩
    have hne : algebraMap U0 (FractionRing U0) (∏ i ∈ (Finset.Ioo (0 : ℤ) p).erase j, br α i) ≠ 0 :=
      (IsFractionRing.injective U0 (FractionRing U0)).ne_iff' (map_zero _) |>.2 <|
        Finset.prod_ne_zero_iff.2 fun i hi => by
          obtain ⟨hi1, hi2⟩ := Finset.mem_Ioo.1 (Finset.mem_of_mem_erase hi)
          exact hbr α i hi1 hi2
    have key : (algebraMap U0 (FractionRing U0) (br α j))⁻¹ =
        (algebraMap U0 (FractionRing U0) (∏ i ∈ Finset.Ioo (0 : ℤ) p, br α i))⁻¹ *
          algebraMap U0 (FractionRing U0) (∏ i ∈ (Finset.Ioo (0 : ℤ) p).erase j, br α i) := by
      rw [← Finset.mul_prod_erase _ _ hmem, map_mul, mul_inv, mul_assoc, inv_mul_cancel₀ hne,
        mul_one]
    rw [key]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨α, rfl⟩) (Subalgebra.algebraMap_mem _ _)
  · rintro x ⟨α, rfl⟩
    dsimp only
    rw [map_prod, ← Finset.prod_inv_distrib]
    exact Subalgebra.prod_mem _ fun j hj => Algebra.subset_adjoin
      ⟨α, j, (Finset.mem_Ioo.1 hj).1, (Finset.mem_Ioo.1 hj).2, rfl⟩

/-- Case 1, `U⁰ = ℚ[H]`: the wall element `H + 2`.
Catalogue: rt-con-subalgebra-b-field-fractions-u-0-localizations-b-b-b-0-b-0. -/
theorem caseOneWall_two :
    caseOneWall (Polynomial ℚ) (fun _ : Unit => (Polynomial.X : Polynomial ℚ)) () 2 =
      Polynomial.X + 2 := by
  simp [caseOneWall]

/-- Case 1 in characteristic `3`, one positive root: `(H + 1)⁻¹ ∈ B` (here `p = 3`).
Catalogue: rt-con-subalgebra-b-field-fractions-u-0-localizations-b-b-b-0-b-0. -/
theorem inv_add_one_mem_wallLocalizationCaseOne (V : Type) [CommRing V] [IsDomain V] [CharP V 3]
    (H : Unit → V) :
    (algebraMap V (FractionRing V) (H () + 1))⁻¹ ∈ wallLocalizationCaseOne V H := by
  refine Algebra.subset_adjoin ⟨(), 1, one_pos, ?_, by simp [caseOneWall]⟩
  rw [ringChar.eq V 3]
  norm_num

/-- Case 1, one positive root: `H⁻¹ ∈ B_∅`.
Catalogue: rt-con-subalgebra-b-field-fractions-u-0-localizations-b-b-b-0-b-0. -/
theorem inv_mem_wallLocalizationAllCaseOne (H : Unit → U0) :
    (algebraMap U0 (FractionRing U0) (H ()))⁻¹ ∈ wallLocalizationAllCaseOne U0 H :=
  Algebra.mem_sup_right (Algebra.subset_adjoin ⟨(), by simp [caseOneWall]⟩)

/-- Case 1, one positive root `β`: `B_β = B`.
Catalogue: rt-con-subalgebra-b-field-fractions-u-0-localizations-b-b-b-0-b-0. -/
theorem wallLocalizationExceptCaseOne_unit (H : Unit → U0) :
    wallLocalizationExceptCaseOne U0 H () = wallLocalizationCaseOne U0 H := by
  have h : Algebra.adjoin U0 {x : FractionRing U0 |
      ∃ α : Unit, α ≠ () ∧ x = (algebraMap U0 _ (caseOneWall U0 H α 0))⁻¹} = ⊥ := by
    refine le_antisymm (Algebra.adjoin_le ?_) bot_le
    rintro x ⟨α, hα, -⟩
    exact absurd (Subsingleton.elim α ()) hα
  rw [wallLocalizationExceptCaseOne, wallLocalizationExcept, h, sup_bot_eq]
  rfl

/-- Case 2, `U⁰ = k = ℚ`, `K = 2`, `ζ = 2`, `d = 1`: `[K; 1] = (4 - 1/4)/(2 - 1/2) = 5/2`.
Catalogue: rt-con-subalgebra-b-field-fractions-u-0-localizations-b-b-b-0-b-0. -/
theorem caseTwoWall_two :
    caseTwoWall ℚ (k := ℚ) (Units.mk0 2 two_ne_zero) (fun _ : Unit => Units.mk0 2 two_ne_zero)
      (fun _ => 1) () 1 = 5 / 2 := by
  simp [caseTwoWall]
  norm_num

variable {k : Type*} [Field k] [Algebra k U0] (ζ : kˣ) (K : ι → U0ˣ) (d : ι → ℤ)

/-- Case 2: `[K_α; j]⁻¹ ∈ B` for `0 < j < p`, `p` the order of `ζ`.
Catalogue: rt-con-subalgebra-b-field-fractions-u-0-localizations-b-b-b-0-b-0. -/
theorem inv_caseTwoWall_mem_wallLocalizationCaseTwo (α : ι) {j : ℤ} (hj : 0 < j)
    (hjp : j < orderOf ζ) :
    (algebraMap U0 (FractionRing U0) (caseTwoWall U0 ζ K d α j))⁻¹ ∈
      wallLocalizationCaseTwo U0 ζ K d :=
  Algebra.subset_adjoin ⟨α, j, hj, hjp, rfl⟩

/-- Case 2: `[K_α; 0]⁻¹ ∈ B^β` for `α ≠ β`.
Catalogue: rt-con-subalgebra-b-field-fractions-u-0-localizations-b-b-b-0-b-0. -/
theorem inv_caseTwoWall_zero_mem_wallLocalizationExceptCaseTwo {α β : ι} (h : α ≠ β) :
    (algebraMap U0 (FractionRing U0) (caseTwoWall U0 ζ K d α 0))⁻¹ ∈
      wallLocalizationExceptCaseTwo U0 ζ K d β :=
  Algebra.mem_sup_right (Algebra.subset_adjoin ⟨α, h, rfl⟩)

/-- Case 2: `[K_α; 0]⁻¹ ∈ B^∅`.
Catalogue: rt-con-subalgebra-b-field-fractions-u-0-localizations-b-b-b-0-b-0. -/
theorem inv_caseTwoWall_zero_mem_wallLocalizationAllCaseTwo (α : ι) :
    (algebraMap U0 (FractionRing U0) (caseTwoWall U0 ζ K d α 0))⁻¹ ∈
      wallLocalizationAllCaseTwo U0 ζ K d :=
  Algebra.mem_sup_right (Algebra.subset_adjoin ⟨α, rfl⟩)

end WallCases

section Categories

/-- The rank-one Case-1 shifts `τ_n(H) = H + n` of `U⁰ = ℚ[H]` (a helper datum). -/
def shiftRankOne (n : ℤ) : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ :=
  Polynomial.aeval (Polynomial.X + Polynomial.C (n : ℚ))

/-- Rank-one Case 1 (`A = ℚ`, `π(H) = 0`): `H` acts on `M_n` by `n`, i.e. 2.3(D) is the shifted
weight condition `s m = π(τ_n s) m`, not `s m = π(s) m`.
Catalogue: rt-def-subsidiary-categories-c-c. -/
theorem weight_rankOne (𝒱 : ℤ → Submodule ℚ (Polynomial ℚ))
    (M : DeformedWeightModule.{0} 𝒱 (AlgHom.id ℚ (Polynomial ℚ)) shiftRankOne
      (Polynomial.aeval (0 : ℚ)))
    {n : ℤ} {m : M.carrier} (hm : m ∈ M.grading n) :
    (Polynomial.X : Polynomial ℚ) • m = (n : ℚ) • m := by
  rw [show (Polynomial.X : Polynomial ℚ) = AlgHom.id ℚ _ Polynomial.X from rfl, M.weight _ hm]
  simp [shiftRankOne]

variable {k A X : Type*} [CommRing k] [CommRing A] [Algebra k A] [AddCommMonoid X] [DecidableEq X]
  {U : Type*} [Ring U] [Algebra k U] (U0 Uplus : Subalgebra k U) (𝒰 : X → Submodule k U)
  (τ : X → U0 →ₐ[k] U0) (π : U0 →ₐ[k] A)

/-- In `C'_A`, an element `u ∈ U⁺` of degree `μ` maps `M_ν` into `M_{μ+ν}`.
Catalogue: rt-def-subsidiary-categories-c-c. -/
theorem borel_smul_mem (M : BorelCategory.{w} U0 Uplus 𝒰 τ π) {u : U} (hu : u ∈ Uplus) {μ ν : X}
    (hμ : u ∈ 𝒰 μ) {m : M.carrier} (hm : m ∈ M.grading ν) :
    (⟨u, Algebra.mem_sup_right hu⟩ : ↥(U0 ⊔ Uplus)) • m ∈ M.grading (μ + ν) :=
  M.smul_mem hμ hm

/-- The unit `M → Φ'_A(M)` of `Φ'_A : C''_A → C'_A` (`m ↦ 1 ⊗ m`).
Catalogue: rt-con-induction-functor-c-c. -/
theorem inductionToBorel_unit (Φ : InductionToBorel.{w} U0 Uplus 𝒰 τ π)
    (M : TorusCategory.{w} U0 𝒰 τ π) :
    Nonempty (M ⟶ (restrict (Subalgebra.inclusion (le_sup_left : U0 ≤ U0 ⊔ Uplus)) (fun h => h)
      (AlgHom.comp_id _)).obj (Φ.functor.obj M)) :=
  ⟨Φ.adj.unit.app M⟩

/-- The unit `M → Z_A(M)` of `Z_A : C'_A → C_A` (`m ↦ 1 ⊗ m`), defined on `C'_A`.
Catalogue: rt-con-induction-functor-z-c-c-via-u-u-0u. -/
theorem inductionFromBorel_unit (Z : InductionFromBorel.{w} U0 Uplus 𝒰 τ π)
    (M : BorelCategory.{w} U0 Uplus 𝒰 τ π) :
    Nonempty (M ⟶ (restrict (U0 ⊔ Uplus).val (fun h => h) (AlgHom.ext fun _ => rfl)).obj
      (Z.functor.obj M)) :=
  ⟨Z.adj.unit.app M⟩

/-- `Φ'_A` is unique up to isomorphism (a left adjoint of restriction `C'_A → C''_A`).
Catalogue: rt-con-induction-functor-c-c. -/
theorem inductionToBorel_unique (Φ Φ' : InductionToBorel.{w} U0 Uplus 𝒰 τ π) :
    Nonempty (Φ.functor ≅ Φ'.functor) :=
  ⟨Φ.adj.leftAdjointUniq Φ'.adj⟩

/-- `Z_A` is unique up to isomorphism (a left adjoint of restriction `C_A → C'_A`).
Catalogue: rt-con-induction-functor-z-c-c-via-u-u-0u. -/
theorem inductionFromBorel_unique (Z Z' : InductionFromBorel.{w} U0 Uplus 𝒰 τ π) :
    Nonempty (Z.functor ≅ Z'.functor) :=
  ⟨Z.adj.leftAdjointUniq Z'.adj⟩

/-- `Φ_A` is unique up to isomorphism (a left adjoint of restriction `C_A → C''_A`).
Catalogue: rt-con-induction-functor-c-c-2. -/
theorem inductionFromTorus_unique (Ψ Ψ' : InductionFromTorus.{w} U0 𝒰 τ π) :
    Nonempty (Ψ.functor ≅ Ψ'.functor) :=
  ⟨Ψ.adj.leftAdjointUniq Ψ'.adj⟩

/-- Restricting `C_A → C'_A → C''_A` is restricting along `U⁰ ⊂ U` (a helper isomorphism). -/
def restrictTorusIso :
    restrict.{w} (𝒱 := 𝒰) (τ := τ) (π := π) (𝒱' := fun μ => (𝒰 μ).comap U0.val.toLinearMap)
      (ι0' := AlgHom.id k U0) U0.val (fun h => h) (AlgHom.comp_id _) ≅
    restrict.{w} (𝒱 := 𝒰) (τ := τ) (π := π)
      (𝒱' := fun μ => (𝒰 μ).comap (U0 ⊔ Uplus).val.toLinearMap)
      (ι0' := Subalgebra.inclusion (le_sup_left : U0 ≤ U0 ⊔ Uplus)) (U0 ⊔ Uplus).val
      (fun h => h) (AlgHom.ext fun _ => rfl) ⋙
    restrict (𝒱' := fun μ => (𝒰 μ).comap U0.val.toLinearMap) (ι0' := AlgHom.id k U0)
      (Subalgebra.inclusion (le_sup_left : U0 ≤ U0 ⊔ Uplus)) (fun h => h) (AlgHom.comp_id _) :=
  NatIso.ofComponents (fun _ =>
    { hom := ⟨⟨⟨id, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ h => h⟩
      inv := ⟨⟨⟨id, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ h => h⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }) (fun _ => rfl)

/-- Transitivity: `Z_A ∘ Φ'_A` is an induction functor along `U⁰ ⊂ U`, i.e. left adjoint to the
forgetful functor `C_A → C''_A` (`U ⊗_{U⁰U⁺} (U⁰U⁺ ⊗_{U⁰} M) = U ⊗_{U⁰} M`).
Catalogue: rt-con-induction-functor-z-c-c-via-u-u-0u. -/
theorem exists_inductionFromTorus_comp (Φ : InductionToBorel.{w} U0 Uplus 𝒰 τ π)
    (Z : InductionFromBorel.{w} U0 Uplus 𝒰 τ π) :
    ∃ Ψ : InductionFromTorus.{w} U0 𝒰 τ π, Ψ.functor = Φ.functor ⋙ Z.functor :=
  ⟨⟨Φ.functor ⋙ Z.functor,
    (Φ.adj.comp Z.adj).ofNatIsoRight (restrictTorusIso U0 Uplus 𝒰 τ π).symm⟩, rfl⟩

/-- `Φ_A ≅ Z_A ∘ Φ'_A`: the induction `C''_A → C_A` factors through `C'_A` (AJS §2.6 Remark,
§2.10).
Catalogue: rt-con-induction-functor-c-c-2. -/
theorem inductionFromTorus_iso_comp (Φ : InductionToBorel.{w} U0 Uplus 𝒰 τ π)
    (Z : InductionFromBorel.{w} U0 Uplus 𝒰 τ π) (Ψ : InductionFromTorus.{w} U0 𝒰 τ π) :
    Nonempty (Ψ.functor ≅ Φ.functor ⋙ Z.functor) :=
  let ⟨Ψ', h⟩ := exists_inductionFromTorus_comp U0 Uplus 𝒰 τ π Φ Z
  ⟨(Ψ.adj.leftAdjointUniq Ψ'.adj).trans (eqToIso h)⟩

end Categories

section Identity

variable {k V U0 A X : Type*} [CommRing k] [Ring V] [Algebra k V] [Ring U0] [Algebra k U0]
  [CommRing A] [Algebra k A] [AddCommMonoid X] [DecidableEq X] {𝒱 : X → Submodule k V}
  {ι0 : U0 →ₐ[k] V} {τ : X → U0 →ₐ[k] U0} {π : U0 →ₐ[k] A}

/-- Degenerate: the zero module with the zero grading is an object (of `C_A`, `C'_A`, `C''_A`).
Catalogue: rt-def-subsidiary-categories-c-c. -/
theorem nonempty_deformedWeightModule : Nonempty (DeformedWeightModule.{w} 𝒱 ι0 τ π) := by
  let g : X → Submodule A PUnit.{w + 1} := fun _ => ⊥
  let hdec : DirectSum.Decomposition g :=
    { decompose' := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => DFinsupp.ext fun _ => Subsingleton.elim _ _ }
  exact ⟨{ carrier := PUnit.{w + 1}
           grading := g
           decomposition := hdec
           smul_mem := by intros; exact (Submodule.mem_bot _).2 (Subsingleton.elim _ _)
           weight := by intros; exact Subsingleton.elim _ _ }⟩

/-- Restriction along the identity is the identity functor (a helper isomorphism). -/
def restrictIdIso : restrict.{w} (𝒱' := 𝒱) (ι0' := ι0) (τ := τ) (π := π) (AlgHom.id k V)
    (fun h => h) (AlgHom.id_comp _) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun _ =>
    { hom := ⟨⟨⟨id, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ h => h⟩
      inv := ⟨⟨⟨id, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ h => h⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }) (fun _ => rfl)

/-- An induction functor along the identity is isomorphic to the identity functor.
Catalogue: rt-con-induction-functor-c-c. -/
theorem induction_id_iso (Φ : Induction.{w} (𝒱' := 𝒱) (ι0' := ι0) (τ := τ) (π := π)
    (AlgHom.id k V) (fun h => h) (AlgHom.id_comp _)) : Nonempty (Φ.functor ≅ 𝟭 _) :=
  ⟨Φ.adj.leftAdjointUniq (Adjunction.id.ofNatIsoRight restrictIdIso.symm)⟩

end Identity

section RankOne

namespace RankOne

open DirectSum

/-- `U⁰ = ℚ[H]`. -/
abbrev Torus := Polynomial ℚ

theorem shiftRankOne_apply (n : ℤ) (p : Torus) :
    shiftRankOne n p = p.comp (Polynomial.X + Polynomial.C (n : ℚ)) := rfl

theorem shiftRankOne_shiftRankOne (a b : ℤ) (p : Torus) :
    shiftRankOne a (shiftRankOne b p) = shiftRankOne (b + a) p := by
  simp only [shiftRankOne_apply, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
    Polynomial.C_comp, Int.cast_add, Polynomial.C_add]
  ring_nf

/-- The bimodule `U⁰E`: left action by multiplication, right action twisted. -/
def Twist : Type := Polynomial ℚ

instance : AddCommGroup Twist := inferInstanceAs (AddCommGroup (Polynomial ℚ))
instance : Module Torus Twist := inferInstanceAs (Module (Polynomial ℚ) (Polynomial ℚ))
instance : Module ℚ Twist := inferInstanceAs (Module ℚ (Polynomial ℚ))
instance : IsScalarTower ℚ Torus Twist := inferInstanceAs (IsScalarTower ℚ Torus Torus)

/-- `c ↦ c(H - 2)` on `ℚ[H]ᵐᵒᵖ`. -/
def twistHom : Torusᵐᵒᵖ →+* Torus :=
  (shiftRankOne (-2)).toRingHom.comp (RingEquiv.toOpposite Torus).symm.toRingHom

instance : Module Torusᵐᵒᵖ Twist := Module.compHom (Polynomial ℚ) twistHom

/-- As an element of `ℚ[H]`. -/
def Twist.val (x : Twist) : Torus := x

/-- As an element of `Twist`. -/
def Twist.mk (x : Torus) : Twist := x

theorem op_smul_twist (c : Torus) (x : Twist) :
    (MulOpposite.op c • x).val = x.val * shiftRankOne (-2) c := by
  show shiftRankOne (-2) c * x.val = _
  exact mul_comm _ _

theorem smul_twist (c : Torus) (x : Twist) : (c • x).val = c * x.val := rfl

instance : SMulCommClass Torus Torusᵐᵒᵖ Twist where
  smul_comm a c x := by
    show a * (shiftRankOne (-2) c.unop * x.val) = shiftRankOne (-2) c.unop * (a * x.val)
    ring

instance : IsScalarTower ℚ Torusᵐᵒᵖ Twist where
  smul_assoc q c x := by
    show shiftRankOne (-2) (q • c).unop * x.val = q • (shiftRankOne (-2) c.unop * x.val)
    simp [MulOpposite.unop_smul, map_smul]

/-- `U⁰U⁺ = U⁰ ⊕ U⁰E`: `(a, b) = a + bE`, `E c = c(H - 2) E`, `E² = 0`. -/
abbrev Borel := TrivSqZeroExt Torus Twist

/-- `U⁰ ⊂ U⁰U⁺`. -/
def borelIncl : Torus →ₐ[ℚ] Borel :=
  { TrivSqZeroExt.inlHom Torus Twist with commutes' := fun _ => rfl }

/-- The `X`-grading of `U⁰`: all of `U⁰` in degree `0`. -/
def torusGrading (μ : ℤ) : Submodule ℚ Torus := if μ = 0 then ⊤ else ⊥

/-- The `X`-grading of `U⁰U⁺`: `U⁰` in degree `0`, `U⁰E` in degree `α = 2`. -/
def borelGrading (μ : ℤ) : Submodule ℚ Borel where
  carrier := {x | (μ ≠ 0 → x.fst = 0) ∧ (μ ≠ 2 → x.snd = 0)}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    exact ⟨fun h => by simp [hx1 h, hy1 h], fun h => by simp [hx2 h, hy2 h]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' := by
    rintro q x ⟨hx1, hx2⟩
    exact ⟨fun h => by simp [hx1 h], fun h => by simp [hx2 h]⟩

theorem mem_borelGrading {μ : ℤ} {x : Borel} :
    x ∈ borelGrading μ ↔ (μ ≠ 0 → x.fst = 0) ∧ (μ ≠ 2 → x.snd = 0) := Iff.rfl

theorem borelIncl_mem {μ : ℤ} {u : Torus} (hu : u ∈ torusGrading μ) :
    borelIncl u ∈ borelGrading μ := by
  unfold torusGrading at hu
  split_ifs at hu with h
  · exact ⟨fun h' => absurd h h', fun _ => rfl⟩
  · rw [Submodule.mem_bot] at hu
    subst hu
    exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- The weight line `ℚ_n`: `H` acts by `n`. -/
def Line (_n : ℤ) : Type := ℚ

variable (n : ℤ)

instance : AddCommGroup (Line n) := inferInstanceAs (AddCommGroup ℚ)
instance : Module ℚ (Line n) := inferInstanceAs (Module ℚ ℚ)
instance : Module Torus (Line n) := Module.compHom (Line n) (Polynomial.aeval (n : ℚ)).toRingHom
instance : SMulCommClass Torus ℚ (Line n) where
  smul_comm s q x := mul_left_comm (Polynomial.aeval (n : ℚ) s) q (show ℚ from x)
instance : Module.Finite ℚ (Line n) := inferInstanceAs (Module.Finite ℚ ℚ)

/-- `ℚ_n` sits in degree `n`. -/
def lineGrading (ν : ℤ) : Submodule ℚ (Line n) := if ν = n then ⊤ else ⊥

theorem lineGrading_self : lineGrading n n = ⊤ := if_pos rfl

theorem eq_zero_of_mem_lineGrading {ν : ℤ} (h : ν ≠ n) {x : Line n}
    (hx : x ∈ lineGrading n ν) : x = 0 := by
  unfold lineGrading at hx
  rwa [if_neg h, Submodule.mem_bot] at hx

instance : DirectSum.Decomposition (lineGrading n) :=
  DirectSum.Decomposition.ofLinearMap _
    { toFun := fun x => DirectSum.lof ℚ ℤ (fun ν => lineGrading n ν) n
        ⟨x, by rw [lineGrading_self]; trivial⟩
      map_add' := fun x y => by rw [← map_add]; rfl
      map_smul' := fun q x => by rw [← map_smul]; rfl }
    (LinearMap.ext fun x => by simp [DirectSum.lof_eq_of])
    (by
      refine DirectSum.linearMap_ext _ fun i => LinearMap.ext fun x => ?_
      by_cases h : i = n
      · subst h
        simp [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
      · have hx : (x : Line n) = 0 := eq_zero_of_mem_lineGrading n h x.2
        have hx' : x = 0 := Subtype.ext hx
        subst hx'
        simp only [map_zero])

theorem torus_smul_line (s : Torus) (x : Line n) :
    s • x = (Polynomial.aeval (n : ℚ) s • x : Line n) := rfl

theorem aeval_zero_shift (s : Torus) :
    Polynomial.aeval (0 : ℚ) (shiftRankOne n s) = Polynomial.aeval (n : ℚ) s := by
  simp [shiftRankOne_apply, Polynomial.eval_comp]

/-- `ℚ_n` as an object of `C''_A` (rank one, `A = ℚ`, `π(H) = 0`).
Catalogue: rt-def-subsidiary-categories-c-c. -/
def line : DeformedWeightModule.{0} torusGrading (AlgHom.id ℚ Torus) shiftRankOne
    (Polynomial.aeval (0 : ℚ)) where
  carrier := Line n
  grading := lineGrading n
  smul_mem {μ ν u m} hu hm := by
    unfold torusGrading at hu
    split_ifs at hu with h
    · subst h
      rw [zero_add, torus_smul_line]
      exact Submodule.smul_mem _ _ hm
    · rw [Submodule.mem_bot] at hu
      subst hu
      rw [zero_smul]
      exact Submodule.zero_mem _
  weight {ν} s m hm := by
    by_cases h : ν = n
    · subst h
      show s • m = _
      rw [torus_smul_line, aeval_zero_shift]
    · rw [eq_zero_of_mem_lineGrading n h hm, smul_zero, smul_zero]

theorem shiftRankOne_zero (p : Torus) : shiftRankOne 0 p = p := by
  simp [shiftRankOne_apply]

theorem Twist.ext {x y : Twist} (h : x.val = y.val) : x = y := h

@[simp] theorem Twist.val_zero : (0 : Twist).val = 0 := rfl
@[simp] theorem Twist.val_add (x y : Twist) : (x + y).val = x.val + y.val := rfl
@[simp] theorem Twist.val_mk (x : Torus) : (Twist.mk x).val = x := rfl

/-- The generator `E = (0, 1)` of `U⁺`. -/
def borelE : Borel := TrivSqZeroExt.inr (Twist.mk 1)

theorem borelE_mem : borelE ∈ borelGrading 2 :=
  ⟨fun _ => rfl, fun h => absurd rfl h⟩

/-- `E c(H + 2) = c E`. -/
theorem borelE_mul_inl (c : Torus) :
    borelE * TrivSqZeroExt.inl (shiftRankOne 2 c) = TrivSqZeroExt.inr (Twist.mk c) := by
  rw [borelE, TrivSqZeroExt.inr_mul_inl]
  congr 1
  apply Twist.ext
  rw [op_smul_twist, shiftRankOne_shiftRankOne]
  simp [shiftRankOne_zero]

/-- `(a + bE) E = a E`. -/
theorem mul_borelE (x : Borel) : x * borelE = TrivSqZeroExt.inr (Twist.mk x.fst) := by
  refine TrivSqZeroExt.ext (by simp [borelE]) (Twist.ext ?_)
  rw [TrivSqZeroExt.snd_mul, Twist.val_add, op_smul_twist, smul_twist]
  simp [borelE]

abbrev TorusCat := DeformedWeightModule.{0} torusGrading (AlgHom.id ℚ Torus) shiftRankOne
  (Polynomial.aeval (0 : ℚ))

abbrev BorelCat := DeformedWeightModule.{0} borelGrading borelIncl shiftRankOne
  (Polynomial.aeval (0 : ℚ))

section Ind

variable (M : TorusCat)

theorem torus_smul_mem (s : Torus) {ν : ℤ} {m : M.carrier} (hm : m ∈ M.grading ν) :
    s • m ∈ M.grading ν := by
  have h : s • m = _ := M.weight s hm
  rw [h]
  exact Submodule.smul_mem _ _ hm

/-- The action of `U⁰U⁺` on `U⁰U⁺ ⊗_{U⁰} M = M ⊕ E ⊗ M`:
`(a + bE)(m₀, m₁) = (a m₀, a(H + 2) m₁ + b(H + 2) m₀)`. -/
def indAct : Borel →+* AddMonoid.End (M.carrier × M.carrier) where
  toFun x :=
    { toFun := fun p => (x.fst • p.1, shiftRankOne 2 x.fst • p.2 + shiftRankOne 2 x.snd.val • p.1)
      map_zero' := by simp
      map_add' := fun p q => by
        ext
        · simp
        · simp only [Prod.snd_add, Prod.fst_add, smul_add]
          abel }
  map_one' := by
    ext p
    · exact one_smul Torus p.1
    · show shiftRankOne 2 1 • p.2 + shiftRankOne 2 (0 : Twist).val • p.1 = p.2
      simp
  map_mul' x y := by
    ext p
    · show (x * y).fst • p.1 = x.fst • y.fst • p.1
      rw [TrivSqZeroExt.fst_mul, mul_smul]
    · show shiftRankOne 2 (x * y).fst • p.2 + shiftRankOne 2 (x * y).snd.val • p.1 =
        shiftRankOne 2 x.fst • (shiftRankOne 2 y.fst • p.2 + shiftRankOne 2 y.snd.val • p.1) +
          shiftRankOne 2 x.snd.val • y.fst • p.1
      rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, Twist.val_add, op_smul_twist,
        smul_twist]
      simp only [map_mul, map_add, shiftRankOne_shiftRankOne, add_smul, mul_smul, smul_add]
      norm_num [shiftRankOne_zero]
      abel
  map_zero' := by
    ext p
    · exact zero_smul Torus p.1
    · show shiftRankOne 2 0 • p.2 + shiftRankOne 2 (0 : Twist).val • p.1 = 0
      simp
  map_add' x y := by
    ext p
    · show (x + y).fst • p.1 = x.fst • p.1 + y.fst • p.1
      rw [TrivSqZeroExt.fst_add, add_smul]
    · show shiftRankOne 2 (x + y).fst • p.2 + shiftRankOne 2 (x + y).snd.val • p.1 =
        (shiftRankOne 2 x.fst • p.2 + shiftRankOne 2 x.snd.val • p.1) +
          (shiftRankOne 2 y.fst • p.2 + shiftRankOne 2 y.snd.val • p.1)
      rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, Twist.val_add]
      simp only [map_add, add_smul]
      abel

instance indModule : Module Borel (M.carrier × M.carrier) := Module.compHom _ (indAct M)

theorem ind_smul (x : Borel) (p : M.carrier × M.carrier) :
    x • p = (x.fst • p.1, shiftRankOne 2 x.fst • p.2 + shiftRankOne 2 x.snd.val • p.1) := rfl

/-- `Φ'_A(M)_λ = M_λ ⊕ E ⊗ M_{λ-α}`. -/
def indGrading (l : ℤ) : Submodule ℚ (M.carrier × M.carrier) :=
  (M.grading l).prod (M.grading (l - 2))

/-- `M_λ → Φ'_A(M)_λ`, `m ↦ 1 ⊗ m`. -/
def indIncl0 (l : ℤ) : M.grading l →ₗ[ℚ] indGrading M l :=
  LinearMap.codRestrict _ (LinearMap.inl ℚ _ _ ∘ₗ (M.grading l).subtype)
    fun x => Submodule.mem_prod.2 ⟨x.2, Submodule.zero_mem _⟩

/-- `M_μ → Φ'_A(M)_{μ+α}`, `m ↦ E ⊗ m`. -/
def indIncl1 (l : ℤ) : M.grading l →ₗ[ℚ] indGrading M (l + 2) :=
  LinearMap.codRestrict _ (LinearMap.inr ℚ _ _ ∘ₗ (M.grading l).subtype)
    fun x => Submodule.mem_prod.2 ⟨Submodule.zero_mem _, by simp [x.2]⟩

/-- The decomposition of `Φ'_A(M)`. -/
def indDecompose : (M.carrier × M.carrier) →ₗ[ℚ] ⨁ l, indGrading M l :=
  DirectSum.toModule ℚ ℤ _ (fun l => DirectSum.lof ℚ ℤ (fun l => indGrading M l) l ∘ₗ
      indIncl0 M l) ∘ₗ (DirectSum.decomposeLinearEquiv M.grading).toLinearMap ∘ₗ
      LinearMap.fst ℚ _ _ +
    DirectSum.toModule ℚ ℤ _ (fun l => DirectSum.lof ℚ ℤ (fun l => indGrading M l) (l + 2) ∘ₗ
      indIncl1 M l) ∘ₗ (DirectSum.decomposeLinearEquiv M.grading).toLinearMap ∘ₗ
      LinearMap.snd ℚ _ _

theorem lof_indGrading_congr {i j : ℤ} (h : i = j) (y : indGrading M i) (z : indGrading M j)
    (hyz : (y : M.carrier × M.carrier) = z) :
    DirectSum.lof ℚ ℤ (fun l => indGrading M l) i y =
      DirectSum.lof ℚ ℤ (fun l => indGrading M l) j z := by
  subst h
  rw [Subtype.ext hyz]

instance indDecomposition : DirectSum.Decomposition (indGrading M) :=
  DirectSum.Decomposition.ofLinearMap _ (indDecompose M)
    (by
      refine LinearMap.prod_ext ?_ ?_
      · refine DirectSum.decompose_lhom_ext M.grading fun i => LinearMap.ext fun x => ?_
        simp only [indDecompose, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.fst_apply,
          LinearMap.snd_apply, LinearMap.inl_apply, LinearEquiv.coe_coe,
          Submodule.subtype_apply, DirectSum.decomposeLinearEquiv_apply_coe, map_zero,
          add_zero, DirectSum.toModule_lof, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
        rfl
      · refine DirectSum.decompose_lhom_ext M.grading fun i => LinearMap.ext fun x => ?_
        simp only [indDecompose, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.fst_apply,
          LinearMap.snd_apply, LinearMap.inr_apply, LinearEquiv.coe_coe,
          Submodule.subtype_apply, DirectSum.decomposeLinearEquiv_apply_coe, map_zero,
          zero_add, DirectSum.toModule_lof, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
        rfl)
    (by
      refine DirectSum.linearMap_ext _ fun i => LinearMap.ext fun x => ?_
      obtain ⟨⟨a, b⟩, hab⟩ := x
      obtain ⟨ha, hb⟩ := Submodule.mem_prod.1 hab
      have e1 := DirectSum.decomposeLinearEquiv_apply_coe M.grading i ⟨a, ha⟩
      have e2 := DirectSum.decomposeLinearEquiv_apply_coe M.grading (i - 2) ⟨b, hb⟩
      simp only [LinearMap.coe_comp, Function.comp_apply, DirectSum.coeLinearMap_lof,
        LinearMap.id_apply, indDecompose, LinearMap.add_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, LinearEquiv.coe_coe] at e1 e2 ⊢
      rw [e1, e2, DirectSum.toModule_lof, DirectSum.toModule_lof, LinearMap.comp_apply,
        LinearMap.comp_apply,
        lof_indGrading_congr M (sub_add_cancel i 2) _ ⟨(0, b), Submodule.mem_prod.2
          ⟨Submodule.zero_mem _, hb⟩⟩ rfl, ← map_add]
      exact lof_indGrading_congr M rfl _ _
        (show ((a, 0) : M.carrier × M.carrier) + (0, b) = (a, b) by simp))

/-- `Φ'_A(M) = U⁰U⁺ ⊗_{U⁰} M`, an object of `C'_A`.
Catalogue: rt-con-induction-functor-c-c. -/
def indObj : BorelCat where
  carrier := M.carrier × M.carrier
  smulComm := ⟨fun x q p => by
    rw [ind_smul, ind_smul, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_add, smul_comm x.fst,
      smul_comm (shiftRankOne 2 x.fst), smul_comm (shiftRankOne 2 x.snd.val)]⟩
  grading := indGrading M
  smul_mem {μ ν u p} hu hp := by
    obtain ⟨h1, h2⟩ := Submodule.mem_prod.1 hp
    obtain ⟨hu1, hu2⟩ := (mem_borelGrading).1 hu
    rw [ind_smul]
    refine Submodule.mem_prod.2 ⟨?_, ?_⟩
    · by_cases h : μ = 0
      · subst h
        simp [torus_smul_mem M _ h1]
      · simp [hu1 h]
    · by_cases h : μ = 2
      · subst h
        simp only [hu1 (by decide), map_zero, zero_smul, zero_add]
        simpa using torus_smul_mem M _ h1
      · rw [hu2 h, Twist.val_zero, map_zero, zero_smul, add_zero]
        by_cases h' : μ = 0
        · subst h'
          simpa using torus_smul_mem M _ h2
        · simp [hu1 h']
  weight {l} s p hp := by
    obtain ⟨h1, h2⟩ := Submodule.mem_prod.1 hp
    rw [ind_smul, Prod.smul_mk]
    have e1 : s • p.1 = _ := M.weight s h1
    have e2 : shiftRankOne 2 s • p.2 = _ := M.weight (shiftRankOne 2 s) h2
    rw [shiftRankOne_shiftRankOne, add_sub_cancel] at e2
    show (s • p.1, shiftRankOne 2 s • p.2 + shiftRankOne 2 (0 : Twist).val • p.1) = _
    rw [e1, e2]
    simp

end Ind

theorem borelIncl_apply (s : Torus) : borelIncl s = TrivSqZeroExt.inl s := rfl

theorem Twist.mk_val (x : Twist) : Twist.mk x.val = x := rfl

/-- `Φ'_A` on morphisms: `u ⊗ m ↦ u ⊗ g m`. -/
def indMap {M N : TorusCat} (g : M ⟶ N) : indObj M ⟶ indObj N :=
  let g' : Hom M N := g
  (Hom.mk
    ({ toFun := fun p => (g'.hom p.1, g'.hom p.2)
       map_add' := fun p q => by simp
       map_smul' := fun x p => by
         simp only [ind_smul, map_add, LinearMap.map_smul, RingHom.id_apply] } :
      M.carrier × M.carrier →ₗ[Borel] N.carrier × N.carrier)
    (fun a p => by
      show (g'.hom (a • p.1), g'.hom (a • p.2)) = (a • g'.hom p.1, a • g'.hom p.2)
      rw [g'.map_smulA, g'.map_smulA])
    (fun ν p hp => by
      obtain ⟨h1, h2⟩ := Submodule.mem_prod.1 hp
      exact Submodule.mem_prod.2 ⟨g'.map_grading _ _ h1, g'.map_grading _ _ h2⟩) :
    Hom (indObj M) (indObj N))

/-- `Φ'_A : C''_A → C'_A`, `M ↦ U⁰U⁺ ⊗_{U⁰} M`.
Catalogue: rt-con-induction-functor-c-c. -/
def indFunctor : TorusCat ⥤ BorelCat where
  obj := indObj
  map := indMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Restriction `C'_A → C''_A` along `U⁰ ⊂ U⁰U⁺`. -/
abbrev resFunctor : BorelCat ⥤ TorusCat :=
  restrict borelIncl borelIncl_mem (AlgHom.comp_id borelIncl)

section Adjunction

variable {M : TorusCat} {N : BorelCat}

/-- The underlying map of `h : M → Res N`. -/
def resHom (h : M ⟶ resFunctor.obj N) : M.carrier →+ N.carrier :=
  ((h : Hom M (resFunctor.obj N)).hom.toAddMonoidHom : M.carrier →+ N.carrier)

theorem resHom_smul (h : M ⟶ resFunctor.obj N) (s : Torus) (m : M.carrier) :
    resHom h (s • m) = borelIncl s • resHom h m :=
  (h : Hom M (resFunctor.obj N)).hom.map_smul s m

theorem resHom_smulA (h : M ⟶ resFunctor.obj N) (a : ℚ) (m : M.carrier) :
    resHom h (a • m) = a • resHom h m :=
  (h : Hom M (resFunctor.obj N)).map_smulA a m

theorem resHom_mem (h : M ⟶ resFunctor.obj N) {ν : ℤ} {m : M.carrier} (hm : m ∈ M.grading ν) :
    resHom h m ∈ N.grading ν :=
  (h : Hom M (resFunctor.obj N)).map_grading ν m hm

/-- The underlying map of `g : Φ'_A M → N`. -/
def indHom (g : indObj M ⟶ N) : (M.carrier × M.carrier) →ₗ[Borel] N.carrier :=
  (g : Hom (indObj M) N).hom

theorem borelE_smul (m : M.carrier) : borelE • ((m, 0) : M.carrier × M.carrier) = (0, m) := by
  rw [ind_smul]
  simp [borelE]

/-- `g ↦ (m ↦ g(1 ⊗ m))`. -/
def adjTo (g : indObj M ⟶ N) : M ⟶ resFunctor.obj N :=
  (Hom.mk
    ({ toFun := fun m => indHom g (m, 0)
       map_add' := fun m m' => by
         rw [show ((m + m', 0) : M.carrier × M.carrier) = (m, 0) + (m', 0) by simp, map_add]
         rfl
       map_smul' := fun s m => by
         show indHom g (s • m, 0) = borelIncl s • indHom g (m, 0)
         rw [← LinearMap.map_smul, ind_smul]
         simp [borelIncl_apply] } : M.carrier →ₗ[Torus] (resFunctor.obj N).carrier)
    (fun a m => by
      show indHom g (a • m, 0) = a • indHom g (m, 0)
      refine Eq.trans ?_ ((g : Hom (indObj M) N).map_smulA a (m, 0))
      show indHom g (a • m, 0) = indHom g (a • ((m, 0) : M.carrier × M.carrier))
      rw [Prod.smul_mk, smul_zero])
    (fun ν m hm => (g : Hom (indObj M) N).map_grading ν (m, 0)
      (Submodule.mem_prod.2 ⟨hm, Submodule.zero_mem _⟩)) : Hom M (resFunctor.obj N))

/-- `h ↦ (u ⊗ m ↦ u h(m))`: `(m₀, m₁) ↦ h m₀ + E h m₁`. -/
def adjFrom (h : M ⟶ resFunctor.obj N) : indObj M ⟶ N :=
  (Hom.mk
    ({ toFun := fun (p : M.carrier × M.carrier) => resHom h p.1 + borelE • resHom h p.2
       map_add' := fun p q => by
         simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add]
         abel
       map_smul' := fun x p => by
         show resHom h (x.fst • p.1) + borelE • resHom h (shiftRankOne 2 x.fst • p.2 +
           shiftRankOne 2 x.snd.val • p.1) = x • (resHom h p.1 + borelE • resHom h p.2)
         rw [map_add, resHom_smul, resHom_smul, resHom_smul, smul_add, smul_add, ← mul_smul,
           ← mul_smul, borelIncl_apply, borelIncl_apply, borelIncl_apply, borelE_mul_inl,
           borelE_mul_inl, ← mul_smul, mul_borelE, Twist.mk_val]
         conv_rhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq x, add_smul]
         simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
         abel } : M.carrier × M.carrier →ₗ[Borel] N.carrier)
    (fun a p => by
      show resHom h (a • p.1) + borelE • resHom h (a • p.2) =
        a • (resHom h p.1 + borelE • resHom h p.2)
      rw [resHom_smulA, resHom_smulA, smul_add, smul_comm borelE a])
    (fun ν p hp => by
      obtain ⟨h1, h2⟩ := Submodule.mem_prod.1 hp
      refine Submodule.add_mem _ (resHom_mem h h1) ?_
      have := N.smul_mem borelE_mem (resHom_mem h h2)
      rwa [add_sub_cancel] at this) : Hom (indObj M) N)

/-- `Hom(Φ'_A M, N) = Hom(M, Res N)`. -/
def adjEquiv (M : TorusCat) (N : BorelCat) : (indObj M ⟶ N) ≃ (M ⟶ resFunctor.obj N) where
  toFun := adjTo
  invFun := adjFrom
  left_inv g := Hom.ext <| LinearMap.ext fun p => by
    show indHom g (p.1, 0) + borelE • indHom g (p.2, 0) = indHom g p
    rw [← LinearMap.map_smul, borelE_smul, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rfl
  right_inv h := Hom.ext <| LinearMap.ext fun m => by
    show resHom h m + borelE • resHom h 0 = resHom h m
    rw [map_zero, smul_zero, add_zero]

end Adjunction

/-- `Φ'_A ⊣ Res`. -/
def indAdjunction : indFunctor ⊣ resFunctor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := adjEquiv
      homEquiv_naturality_left_symm := fun _ _ => Hom.ext <| LinearMap.ext fun _ => rfl
      homEquiv_naturality_right := fun _ _ => Hom.ext <| LinearMap.ext fun _ => rfl }

/-- An example of a `DeformedWeightModule`: `Φ'_A(ℚ_1) = U⁰U⁺ ⊗_{U⁰} ℚ_1` in `C'_A` for rank one
(`A = ℚ`, `π(H) = 0`, `τ_n(H) = H + n`, `U⁰U⁺ = ℚ[H] ⊕ ℚ[H]E`): weights `1` and `3`, `E` raising
(Andersen–Jantzen–Soergel, Astérisque 220, §2.3 and §2.6, pdf pp. 24–25). -/
def inducedLine : DeformedWeightModule.{0} borelGrading borelIncl shiftRankOne
    (Polynomial.aeval (0 : ℚ)) :=
  indObj (line 1)

/-- `E (1 ⊗ m) = E ⊗ m` in `Φ'_A(ℚ_1)`: `E` acts nontrivially. -/
theorem borelE_smul_inducedLine (m : Line 1) :
    borelE • ((m, 0) : (line 1).carrier × (line 1).carrier) = (0, m) :=
  borelE_smul (M := line 1) m

/-- `U⁺` acts nontrivially in an object of `C'_A`: `E (1 ⊗ 1) = E ⊗ 1 ≠ 0` in `Φ'_A(ℚ_1)`.
Catalogue: rt-def-subsidiary-categories-c-c. -/
theorem exists_borelE_smul_ne_zero : ∃ m : inducedLine.carrier, borelE • m ≠ 0 :=
  ⟨((1 : ℚ), (0 : ℚ)), fun h => (one_ne_zero (α := ℚ))
    (congrArg Prod.snd ((borelE_smul_inducedLine (1 : ℚ)).symm.trans h))⟩

/-- An example of a `DeformedWeightModule.Hom`: the unit `ℚ_1 → Res Φ'_A(ℚ_1)`, `m ↦ 1 ⊗ m`, a
morphism of `C''_A` (Andersen–Jantzen–Soergel, Astérisque 220, §2.3 and §2.6, pdf pp. 24–25). -/
def lineUnit : DeformedWeightModule.Hom (line 1) (resFunctor.obj (indObj (line 1))) :=
  indAdjunction.unit.app (line 1)

/-- The unit is `m ↦ (m, 0)`, i.e. `m ↦ 1 ⊗ m`. -/
theorem lineUnit_apply (m : Line 1) : lineUnit.hom m = ((m, 0) : Line 1 × Line 1) := by
  simp [lineUnit, indAdjunction, Adjunction.mkOfHomEquiv, adjEquiv]
  rfl

/-- An example of a `DeformedWeightModule.Induction`: AJS's `Φ'_A : C''_A → C'_A`,
`M ↦ U⁰U⁺ ⊗_{U⁰} M = M ⊕ E ⊗ M`, left adjoint to restriction, in rank one (`U⁰ = ℚ[H]`,
`U⁰U⁺ = ℚ[H] ⊕ ℚ[H]E`, `HE = E(H + 2)`, `E² = 0`, `A = ℚ`, `π(H) = 0`)
(Andersen–Jantzen–Soergel, Astérisque 220, §2.6, pdf p. 25). -/
def borelInduction : DeformedWeightModule.Induction.{0} (𝒱 := borelGrading) (𝒱' := torusGrading)
    (ι0 := borelIncl) (ι0' := AlgHom.id ℚ Torus) (τ := shiftRankOne)
    (π := Polynomial.aeval (0 : ℚ)) borelIncl borelIncl_mem (AlgHom.comp_id borelIncl) :=
  ⟨indFunctor, indAdjunction⟩

end RankOne

end RankOne

end TriangularSanity
