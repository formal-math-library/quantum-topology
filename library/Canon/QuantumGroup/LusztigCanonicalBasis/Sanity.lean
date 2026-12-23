/-
Tests for almost orthonormal sets, canonical bases up to signs and the canonical basis of `f`.
-/
import Canon.QuantumGroup.LusztigCanonicalBasis
import Canon.Lemmas.QuantumGroup.LaurentExpansion
import Canon.Lemmas.QuantumGroup.LusztigAlgebra
import Canon.Lemmas.QuantumGroup.LusztigSerre
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.DividedPower
import Canon.Lemmas.Crystal.LusztigString
import Canon.Lemmas.QuantumGroup.IntegrableForm
import Canon.Lemmas.QuantumGroup.WeightGrading
import Canon.QuantumGroup.LusztigIntegralForm.Sanity
import Canon.QuantumGroup.LusztigAlgebra.Sanity
import Canon.Lemmas.QuantumGroup.RankOne
import Canon.Crystal.Witnesses.RankOne
import Canon.QuantumGroup.LusztigPBW
import Canon.RootSystem.ReducedWord
import Canon.Lemmas.QuantumGroup.LusztigCanonicalBasis.Existence
import Canon.Lemmas.QuantumGroup.LusztigCanonicalBasis.Uniqueness
import Canon.Lemmas.QuantumGroup.LusztigPBW.Integral
import Canon.Lemmas.Crystal.IntegralGlobalBasis
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.SignedBasis
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.QuiverAlgebras
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Subdatum

/-!
# Tests for `IsAlmostOrthonormal`, `IsCanonicalBasisUpToSign` and `canonicalBasis`

* Almost orthonormal sets: a singleton `{x}` is one exactly when `(x, x) ∈ 1 + q ℤ[[q]]`; the
  sets `{1}`, `{-1}`, `{θ_i}`, `{1, θ_i}` and `{(1 + q) • 1}` are, while `{1, -1}`, `{2 • 1}`,
  `{(1 + q / 2) • 1}` and every set containing `0` are not.
* Canonical bases up to signs: the defining properties are recovered; such a basis contains
  neither `0` nor both `b` and `-b`, and changing all signs gives another one; in rank zero
  `{1}` and `{-1}` are the only ones, and `{q • 1}`, a basis of `A_f` not fixed by the bar
  involution, is not one; in type `A₁` the set `{1}` is not one, since it does not span `A_f`.
* Rank one: the divided powers `θ^(n)`, `n ≥ 0`, form a canonical basis up to signs, since
  `θ^(m) θ^(n) = [m+n choose m] θ^(m+n)` and `(θ^(n), θ^(n)) = ∏ (1 - q_i^(2s))⁻¹`.
* The bar involution is needed: in type `A₁` the set `{1, θ + q, θ^(2), θ^(3), …}` is a basis of
  `A_f` over `ℤ[q, q⁻¹]` and is almost orthonormal, but it is not a canonical basis up to signs,
  since `θ + q` is not fixed by the bar involution.
* The canonical basis: it contains `1`, the generators `θ_i` and their divided powers `θ_i^(n)`,
  it lies in the signed basis (its elements are homogeneous, integral, fixed by the bar
  involution and of square length in `1 + q ℤ[[q]]`), and it contains neither `0` nor `-1`.
* Rank two: for `i ≠ j` the monomials `θ_i θ_j`, `θ_i^(n) θ_j` and `θ_j θ_i^(n)` lie in the
  canonical basis; in type `A₂` the sum `θ₁ θ₂ + θ₂ θ₁` does not, and in the weight `2 α₁ + α₂`
  the canonical basis contains `θ₁^(2) θ₂` and `θ₂ θ₁^(2)` but not their sum, the monomial
  `θ₁ θ₂ θ₁`, whose square length is `2 (1 - q²)⁻³`.
* Every Cartan datum: the canonical basis is a canonical basis up to signs, so it contains no
  two opposite elements; every canonical basis up to signs is the canonical basis with the signs
  of some elements changed; the signed basis is the union of the canonical basis and its
  negative; the canonical basis is Kashiwara's global crystal basis of `A_f`, the set of the
  lifts `G(b)`; in finite type every element of the canonical basis is congruent to a PBW
  monomial of any reduced word of the longest element modulo the `q ℤ[q]`-span of these
  monomials.
* Modules: for every Cartan datum on a finite ordered set the signed basis consists of the classes
  of the self-dual indecomposable projective modules, over the algebras of a quiver, that carry an
  automorphism lifting a rotation of the vertices; for a datum on any set it is the union of those
  of its finite parts.  For a symmetric datum the canonical basis consists of the classes of the
  self-dual indecomposable projective modules.
* Rank one: the canonical basis is exactly the set of the divided powers `θ^(n)`; it contains
  neither `-θ^(n)` nor the monomial `θ²`.
* Symmetrizers: in rank one with `d = 2` the canonical basis consists of the divided powers taken
  at `q²`; in type `B₂` it contains `θ₁² / (q + q⁻¹)` (short root) and `θ₂² / (q² + q⁻²)` (long
  root), and not `θ₂² / (q + q⁻¹)`.
-/

namespace QuantumGroup.LusztigCanonicalBasisSanity

open LusztigAlgebraB

open Classical RatFunc

variable {I : Type*} (C : CartanDatum I)

/-! ### Almost orthonormal sets -/

/-- A singleton `{x}` is almost orthonormal exactly when `(x, x) ∈ 1 + q ℤ[[q]]`. -/
theorem isAlmostOrthonormal_singleton_iff (x : LusztigAlgebraB C) :
    IsAlmostOrthonormal C {x} ↔ IsOnePlusExpansion (form C x x) := by
  simp [IsAlmostOrthonormal, IsOnePlusExpansion]

/-- A subset of an almost orthonormal set is almost orthonormal. -/
theorem isAlmostOrthonormal_subset {B B' : Set (LusztigAlgebraB C)} (h : B ⊆ B')
    (hB' : IsAlmostOrthonormal C B') : IsAlmostOrthonormal C B :=
  fun b hb b' hb' => hB' b (h hb) b' (h hb')

/-- In an almost orthonormal set, the constant term of the expansion of `(b, b')` is `δ_{b,b'}`. -/
theorem coeff_zero_form_of_isAlmostOrthonormal {B : Set (LusztigAlgebraB C)}
    (hB : IsAlmostOrthonormal C B) {b b' : LusztigAlgebraB C} (hb : b ∈ B) (hb' : b' ∈ B) :
    (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (form C b b')).coeff 0 =
      if b = b' then 1 else 0 := by
  obtain ⟨p, hp⟩ := hB b hb b' hb'
  rw [hp, HahnSeries.coeff_add, coeff_zero_ofPowerSeries_X_mul, add_zero]
  split_ifs <;> simp

/-- `{1}` is almost orthonormal: `(1, 1) = 1`. -/
theorem isAlmostOrthonormal_singleton_one : IsAlmostOrthonormal C {1} := by
  rw [isAlmostOrthonormal_singleton_iff, form_one_one]
  exact isOnePlusExpansion_one

/-- `{-1}` is almost orthonormal: the condition does not see signs. -/
theorem isAlmostOrthonormal_singleton_neg_one : IsAlmostOrthonormal C {-1} := by
  rw [isAlmostOrthonormal_singleton_iff]
  simp only [map_neg, LinearMap.neg_apply, neg_neg, form_one_one]
  exact isOnePlusExpansion_one

/-- `{θ_i}` is almost orthonormal: `(θ_i, θ_i) = (1 - q_i²)⁻¹ = 1 + q_i² + q_i⁴ + ⋯`. -/
theorem isAlmostOrthonormal_singleton_theta (i : I) : IsAlmostOrthonormal C {theta C i} := by
  rw [isAlmostOrthonormal_singleton_iff, form_theta_theta_self, ← pow_mul]
  exact isOnePlusExpansion_inv_one_sub_X_pow (Nat.mul_ne_zero (C.d_pos i).ne' two_ne_zero)

/-- `1 ≠ -1` in `f`. -/
theorem one_ne_neg_one : (1 : LusztigAlgebraB C) ≠ -1 := by
  intro e
  have h := congrArg (form C 1) e
  rw [form_one_one, map_neg, form_one_one] at h
  have h2 : (2 : RatFunc ℚ) = 0 := by linear_combination h
  exact two_ne_zero h2

/-- `{1, -1}` is not almost orthonormal: `(1, -1) = -1` does not lie in `q ℤ[[q]]`. -/
theorem not_isAlmostOrthonormal_pair_one_neg_one : ¬ IsAlmostOrthonormal C {1, -1} := by
  intro h
  have h1 := coeff_zero_form_of_isAlmostOrthonormal C h (b := 1) (b' := -1) (by simp) (by simp)
  rw [if_neg (one_ne_neg_one C), map_neg, form_one_one, map_neg, map_one] at h1
  simp at h1

/-- `{2 • 1}` is not almost orthonormal: `(2, 2) = 4` does not lie in `1 + q ℤ[[q]]`. -/
theorem not_isAlmostOrthonormal_singleton_two :
    ¬ IsAlmostOrthonormal C {(2 : RatFunc ℚ) • (1 : LusztigAlgebraB C)} := by
  rw [isAlmostOrthonormal_singleton_iff]
  intro h
  have h1 := h.coeff_zero
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, form_one_one, mul_one] at h1
  have e : (2 : RatFunc ℚ) * 2 = 4 := by norm_num
  rw [e, map_ofNat, ← HahnSeries.single_zero_ofNat, HahnSeries.coeff_single_same] at h1
  norm_num at h1

/-- `{(1 + q) • 1}` is almost orthonormal, `(1 + q)² = 1 + q (2 + q)`, although `(1 + q) • 1` is
not fixed by the bar involution. -/
theorem isAlmostOrthonormal_singleton_one_add_X :
    IsAlmostOrthonormal C {((1 : RatFunc ℚ) + RatFunc.X) • (1 : LusztigAlgebraB C)} := by
  rw [isAlmostOrthonormal_singleton_iff]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, form_one_one, mul_one]
  refine ⟨2 + PowerSeries.X, ?_⟩
  rw [map_mul, map_add, map_one, RatFunc.coe_X, map_add, PowerSeries.map_X, map_mul, map_add,
    PowerSeries.coe_X, map_ofNat (PowerSeries.map (Int.castRingHom ℚ)) 2,
    map_ofNat (HahnSeries.ofPowerSeries ℤ ℚ) 2]
  ring

/-- The coefficients are integers: `{(1 + q / 2) • 1}` is not almost orthonormal, since
`(1 + q / 2)² = 1 + q + q² / 4`. -/
theorem not_isAlmostOrthonormal_singleton_one_add_half_X :
    ¬ IsAlmostOrthonormal C {((1 : RatFunc ℚ) + RatFunc.X / 2) • (1 : LusztigAlgebraB C)} := by
  intro h
  obtain ⟨p, hp⟩ := h _ rfl _ rfl
  have e : (4 : RatFunc ℚ) * ((1 + RatFunc.X / 2) * (1 + RatFunc.X / 2)) =
      (2 + RatFunc.X) * (2 + RatFunc.X) := by ring
  simp only [if_pos, map_smul, LinearMap.smul_apply, smul_eq_mul, form_one_one, mul_one] at hp
  have h1 : (2 + PowerSeries.X) * (2 + PowerSeries.X) =
      4 * (1 + PowerSeries.X * PowerSeries.map (Int.castRingHom ℚ) p) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    have h2 := congrArg (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)) e
    rw [map_mul, hp] at h2
    simpa only [map_mul, map_add, map_one, map_ofNat, PowerSeries.coe_X, RatFunc.coe_X]
      using h2.symm
  have h2 := congrArg (PowerSeries.coeff 2) h1
  rw [show (2 + PowerSeries.X) * (2 + PowerSeries.X) =
      4 * (1 + PowerSeries.X) + (PowerSeries.X ^ 2 : PowerSeries ℚ) by ring,
    show (4 : PowerSeries ℚ) = PowerSeries.C 4 from (map_ofNat PowerSeries.C 4).symm] at h2
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_one, PowerSeries.coeff_X,
    PowerSeries.coeff_X_pow, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_map] at h2
  norm_num at h2
  have h3 : (1 : ℤ) = 4 * PowerSeries.coeff 1 p := by exact_mod_cast h2
  omega

/-- An almost orthonormal set does not contain `0`. -/
theorem zero_not_mem_of_isAlmostOrthonormal {B : Set (LusztigAlgebraB C)}
    (hB : IsAlmostOrthonormal C B) : (0 : LusztigAlgebraB C) ∉ B := by
  intro h0
  have h1 := coeff_zero_form_of_isAlmostOrthonormal C hB h0 h0
  simp at h1

/-- In type `A₁`, `{1}` is almost orthonormal. -/
theorem typeA_one_isAlmostOrthonormal_singleton_one :
    IsAlmostOrthonormal (CartanDatum.typeA 1) {1} :=
  isAlmostOrthonormal_singleton_one _

/-- In type `A₁`, `{θ}` is almost orthonormal: `(θ, θ) = (1 - q²)⁻¹ = 1 + q² + q⁴ + ⋯` is
expanded at `q = 0`; its expansion at `q = ∞` is `-q⁻² - q⁻⁴ - ⋯`. -/
theorem typeA_one_isAlmostOrthonormal_singleton_theta :
    IsAlmostOrthonormal (CartanDatum.typeA 1) {theta (CartanDatum.typeA 1) 0} :=
  isAlmostOrthonormal_singleton_theta _ 0

/-- In type `A₁`, `{1, -1}` is not almost orthonormal. -/
theorem typeA_one_not_isAlmostOrthonormal_pair :
    ¬ IsAlmostOrthonormal (CartanDatum.typeA 1) {1, -1} :=
  not_isAlmostOrthonormal_pair_one_neg_one _

/-- In type `A₁`, `{2 • 1}` is not almost orthonormal. -/
theorem typeA_one_not_isAlmostOrthonormal_singleton_two :
    ¬ IsAlmostOrthonormal (CartanDatum.typeA 1)
      {(2 : RatFunc ℚ) • (1 : LusztigAlgebraB (CartanDatum.typeA 1))} :=
  not_isAlmostOrthonormal_singleton_two _

/-! ### Canonical bases up to signs -/

/-- The elements of a canonical basis up to signs are fixed by the bar involution. -/
theorem bar_eq_of_isCanonicalBasisUpToSign {B : Set (LusztigAlgebraB C)}
    (h : IsCanonicalBasisUpToSign C B) {b : LusztigAlgebraB C} (hb : b ∈ B) : bar C b = b :=
  h.2.2.1 b hb

/-- The elements of a canonical basis up to signs lie in the integral form `A_f`. -/
theorem mem_integralForm_of_isCanonicalBasisUpToSign {B : Set (LusztigAlgebraB C)}
    (h : IsCanonicalBasisUpToSign C B) {b : LusztigAlgebraB C} (hb : b ∈ B) :
    b ∈ integralForm C := by
  have h1 := Submodule.subset_span (R := laurentSubalgebra ℤ ℚ) hb
  rw [h.2.1] at h1
  exact h1

/-- A canonical basis up to signs does not contain `0`. -/
theorem zero_not_mem_of_isCanonicalBasisUpToSign {B : Set (LusztigAlgebraB C)}
    (h : IsCanonicalBasisUpToSign C B) : (0 : LusztigAlgebraB C) ∉ B :=
  zero_not_mem_of_isAlmostOrthonormal C h.2.2.2

/-- A canonical basis up to signs does not contain both `b` and `-b`: the sign of each element
is chosen once. -/
theorem neg_not_mem_of_isCanonicalBasisUpToSign {B : Set (LusztigAlgebraB C)}
    (h : IsCanonicalBasisUpToSign C B) {b : LusztigAlgebraB C} (hb : b ∈ B) : -b ∉ B := by
  intro hnb
  have hb0 : b ≠ 0 := fun e => zero_not_mem_of_isCanonicalBasisUpToSign C h (e ▸ hb)
  have hne : b ≠ -b := by
    intro e
    apply hb0
    have h2 : (2 : RatFunc ℚ) • b = 0 := by
      rw [two_smul]
      nth_rewrite 2 [e]
      exact add_neg_cancel b
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have h1 := coeff_zero_form_of_isAlmostOrthonormal C h.2.2.2 hb hb
  have h2 := coeff_zero_form_of_isAlmostOrthonormal C h.2.2.2 hb hnb
  rw [if_pos rfl] at h1
  rw [if_neg hne, map_neg, map_neg, HahnSeries.coeff_neg, h1] at h2
  norm_num at h2

/-- A canonical basis up to signs is not empty: it spans `A_f`, which contains `1 ≠ 0`. -/
theorem not_isCanonicalBasisUpToSign_empty : ¬ IsCanonicalBasisUpToSign C ∅ := by
  intro h
  have h1 : (1 : LusztigAlgebraB C) ∈ Submodule.span (laurentSubalgebra ℤ ℚ)
      (∅ : Set (LusztigAlgebraB C)) := by
    rw [h.2.1]
    exact one_mem (integralForm C)
  rw [Submodule.span_empty] at h1
  exact one_ne_zero ((Submodule.mem_bot _).mp h1)

/-- Changing the sign of every element of a canonical basis up to signs gives another one: the
notion does not see signs. -/
theorem isCanonicalBasisUpToSign_neg {B : Set (LusztigAlgebraB C)}
    (h : IsCanonicalBasisUpToSign C B) : IsCanonicalBasisUpToSign C (-B) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : LinearIndependent (laurentSubalgebra ℤ ℚ)
        (fun b : B => -(b : LusztigAlgebraB C)) := by
      have h2 := h.1.units_smul (fun _ => (-1 : (laurentSubalgebra ℤ ℚ)ˣ))
      have e : ((fun _ : B => (-1 : (laurentSubalgebra ℤ ℚ)ˣ)) •
          fun b : B => (b : LusztigAlgebraB C)) = fun b : B => -(b : LusztigAlgebraB C) := by
        funext b
        simp [Units.smul_def]
      rwa [e] at h2
    have e : Set.range (fun b : B => -(b : LusztigAlgebraB C)) = -B := by
      ext x
      constructor
      · rintro ⟨b, rfl⟩
        exact Set.neg_mem_neg.mpr b.2
      · intro hx
        exact ⟨⟨-x, hx⟩, neg_neg x⟩
    exact h1.linearIndepOn_id' e
  · rw [← h.2.1]
    refine le_antisymm (Submodule.span_le.mpr fun x hx => ?_) (Submodule.span_le.mpr fun x hx => ?_)
    · have h1 := Submodule.neg_mem _ (Submodule.subset_span
        (R := laurentSubalgebra ℤ ℚ) (Set.mem_neg.mp hx))
      rwa [neg_neg] at h1
    · have h1 : -x ∈ -B := Set.neg_mem_neg.mpr hx
      have h2 := Submodule.neg_mem _ (Submodule.subset_span (R := laurentSubalgebra ℤ ℚ) h1)
      rwa [neg_neg] at h2
  · intro b hb
    have h1 := h.2.2.1 (-b) (Set.mem_neg.mp hb)
    rw [map_neg] at h1
    exact neg_injective h1
  · intro b hb b' hb'
    obtain ⟨p, hp⟩ := h.2.2.2 (-b) (Set.mem_neg.mp hb) (-b') (Set.mem_neg.mp hb')
    refine ⟨p, ?_⟩
    have e : form C (-b) (-b') = form C b b' := by simp
    rw [e] at hp
    rw [hp]
    simp only [neg_inj]

/-- A nonzero element of `f` is linearly independent over `ℤ[q, q⁻¹]`. -/
theorem linearIndependent_singleton {x : LusztigAlgebraB C} (hx : x ≠ 0) :
    LinearIndependent (laurentSubalgebra ℤ ℚ)
      (fun b : ({x} : Set (LusztigAlgebraB C)) => (b : LusztigAlgebraB C)) := by
  have hK : LinearIndependent (RatFunc ℚ)
      (fun b : ({x} : Set (LusztigAlgebraB C)) => (b : LusztigAlgebraB C)) :=
    linearIndependent_unique_iff.mpr hx
  refine hK.restrict_scalars ?_
  intro a b hab
  exact Subtype.ext (by simpa [Subalgebra.smul_def] using hab)

/-- In rank zero the integral form `A_f` consists of the scalars `ℤ[q, q⁻¹] • 1`. -/
theorem integralForm_rank_zero :
    Subalgebra.toSubmodule (integralForm (CartanDatum.typeA 0)) =
    Submodule.span (laurentSubalgebra ℤ ℚ) {(1 : LusztigAlgebraB (CartanDatum.typeA 0))} := by
  have hs : {x : LusztigAlgebraB (CartanDatum.typeA 0) | ∃ (i : Fin 0) (n : ℕ),
      x = dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^
        (CartanDatum.typeA 0).d i) (theta (CartanDatum.typeA 0) i) n} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨i, -⟩ := hx
    exact i.elim0
  rw [integralForm, dividedPowerSubalgebra, hs, Algebra.adjoin_empty, Algebra.toSubmodule_bot,
    Submodule.one_eq_span]

/-- In rank zero, where `f = ℚ(q)`, the set `{1}` is a canonical basis up to signs. -/
theorem isCanonicalBasisUpToSign_rank_zero : IsCanonicalBasisUpToSign (CartanDatum.typeA 0) {1} :=
  ⟨linearIndependent_singleton _ one_ne_zero, (integralForm_rank_zero).symm,
    fun b hb => by rw [Set.mem_singleton_iff.mp hb, map_one],
    isAlmostOrthonormal_singleton_one _⟩

/-- In rank zero `{-1}` is a canonical basis up to signs as well. -/
theorem isCanonicalBasisUpToSign_rank_zero_neg_one :
    IsCanonicalBasisUpToSign (CartanDatum.typeA 0) {-1} := by
  have h := isCanonicalBasisUpToSign_neg _ isCanonicalBasisUpToSign_rank_zero
  rwa [Set.neg_singleton] at h

/-- In rank zero `{q • 1}` is a basis of `A_f` over `ℤ[q, q⁻¹]`, but not a canonical basis up to
signs: `q • 1` is not fixed by the bar involution. -/
theorem not_isCanonicalBasisUpToSign_rank_zero_X :
    ¬ IsCanonicalBasisUpToSign (CartanDatum.typeA 0)
      {(RatFunc.X : RatFunc ℚ) • (1 : LusztigAlgebraB (CartanDatum.typeA 0))} := by
  intro h
  have h1 := h.2.2.1 _ (Set.mem_singleton _)
  rw [bar_smul, map_one, ratFuncBar_X] at h1
  have h2 : ((RatFunc.X : RatFunc ℚ)⁻¹ - RatFunc.X) •
      (1 : LusztigAlgebraB (CartanDatum.typeA 0)) = 0 := by
    rw [sub_smul, h1, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · have := ratFunc_X_zpow_injective (a₁ := -1) (a₂ := 1) (by simpa using sub_eq_zero.mp h3)
    exact absurd this (by decide)
  · exact one_ne_zero h3

/-- In type `A₁` the set `{1}` is not a canonical basis up to signs: it does not span `A_f`,
which contains `θ`. -/
theorem not_isCanonicalBasisUpToSign_typeA_one_singleton_one :
    ¬ IsCanonicalBasisUpToSign (CartanDatum.typeA 1) {1} := by
  intro h
  have hθ : theta (CartanDatum.typeA 1) 0 ∈ Submodule.span (laurentSubalgebra ℤ ℚ)
      {(1 : LusztigAlgebraB (CartanDatum.typeA 1))} := by
    rw [h.2.1]
    exact Algebra.subset_adjoin ⟨0, 1, (dividedPower_one _ _).symm⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hθ
  have h1 := congrArg (der (CartanDatum.typeA 1) 0) ha
  have e : a • (1 : LusztigAlgebraB (CartanDatum.typeA 1)) = (a : RatFunc ℚ) • 1 := rfl
  rw [e, map_smul, der_one, smul_zero, der_theta, if_pos rfl] at h1
  exact zero_ne_one h1

/-! ### Rank one: the divided powers form a canonical basis up to signs -/

section RankOne

variable [Unique I]

/-- In rank one distinct divided powers are orthogonal. -/
theorem form_dividedPower_dividedPower_of_ne {m n : ℕ} (h : m ≠ n) :
    form C (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (theta C default) m)
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (theta C default) n) = 0 :=
  form_eq_zero_of_mem_weightSpace C (fun e => h (Finsupp.single_injective _ e))
    (dividedPower_theta_mem_weightSpace C _ default m)
    (dividedPower_theta_mem_weightSpace C _ default n)

/-- In rank one the divided powers `θ^(n)`, `n ≥ 0`, form a canonical basis up to signs. -/
theorem isCanonicalBasisUpToSign_range_dividedPower :
    IsCanonicalBasisUpToSign C (Set.range fun n : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (theta C default) n) := by
  have hK := RankOne.linearIndependent_dividedPower C
  refine ⟨?_, (LusztigIntegralFormSanity.toSubmodule_integralForm_eq_span C).symm, ?_, ?_⟩
  · have hA : LinearIndependent (laurentSubalgebra ℤ ℚ) (fun n : ℕ =>
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
          (theta C default) n) := by
      refine hK.restrict_scalars ?_
      intro a b hab
      exact Subtype.ext (by simpa [Subalgebra.smul_def] using hab)
    exact hA.linearIndepOn_id' rfl
  · rintro _ ⟨n, rfl⟩
    exact bar_dividedPower_theta C default n
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    by_cases h : m = n
    · subst h
      simpa [IsOnePlusExpansion] using isOnePlusExpansion_form_dividedPower_theta C default m
    · refine ⟨0, ?_⟩
      beta_reduce
      rw [form_dividedPower_dividedPower_of_ne C h, if_neg (fun e => h (hK.injective e))]
      simp

end RankOne

/-- In type `A₁` the divided powers `θ^(n)`, `n ≥ 0`, form a canonical basis up to signs. -/
theorem typeA_one_isCanonicalBasisUpToSign_range_dividedPower :
    IsCanonicalBasisUpToSign (CartanDatum.typeA 1) (Set.range fun n : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 1).d 0)
        (theta (CartanDatum.typeA 1) 0) n) :=
  isCanonicalBasisUpToSign_range_dividedPower _

/-! ### Rank one: an almost orthonormal basis of `A_f` that is not fixed by the bar involution -/

section Shifted

/-- In type `A₁` distinct divided powers of `θ` are orthogonal. -/
theorem typeA_one_form_dividedPower_of_ne {m n : ℕ} (h : m ≠ n) :
    form (CartanDatum.typeA 1)
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^
        (CartanDatum.typeA 1).d 0) (theta (CartanDatum.typeA 1) 0) m)
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^
        (CartanDatum.typeA 1).d 0) (theta (CartanDatum.typeA 1) 0) n) = 0 :=
  form_eq_zero_of_mem_weightSpace _ (fun e => h (Finsupp.single_injective _ e))
    (dividedPower_theta_mem_weightSpace _ _ 0 m) (dividedPower_theta_mem_weightSpace _ _ 0 n)

/-- In type `A₁` the family `1, θ + q, θ^(2), θ^(3), …` is linearly independent over `ℚ(q)`: it
is the image of the divided powers under the injective map `x ↦ x + q (1 - q²) (x, θ)`. -/
theorem typeA_one_shifted_linearIndependent :
    LinearIndependent (RatFunc ℚ) (fun n : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 1).d 0)
          (theta (CartanDatum.typeA 1) 0) n +
        if n = 1 then (RatFunc.X : RatFunc ℚ) • (1 : LusztigAlgebraB (CartanDatum.typeA 1))
        else 0) := by
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  have hne : (1 - (RatFunc.X : RatFunc ℚ) ^ 2) ≠ 0 := fun h0 =>
    ratFunc_X_pow_ne_one two_ne_zero (sub_eq_zero.mp h0).symm
  have hθ1 : form (CartanDatum.typeA 1) 1 (theta (CartanDatum.typeA 1) 0) = 0 := by
    have h := typeA_one_form_dividedPower_of_ne (m := 0) (n := 1) (by decide)
    rwa [dividedPower_zero, dividedPower_one] at h
  let L : LusztigAlgebraB (CartanDatum.typeA 1) →ₗ[RatFunc ℚ] LusztigAlgebraB (CartanDatum.typeA 1) :=
    LinearMap.id + (((RatFunc.X : RatFunc ℚ) * (1 - RatFunc.X ^ 2)) •
      (form (CartanDatum.typeA 1)).flip (theta (CartanDatum.typeA 1) 0)).smulRight 1
  have hL : ∀ x, L x = x + ((RatFunc.X : RatFunc ℚ) * (1 - RatFunc.X ^ 2) *
      form (CartanDatum.typeA 1) x (theta (CartanDatum.typeA 1) 0)) • 1 := fun x => rfl
  have hker : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    rw [hL] at hx
    have h1 := congrArg (fun y => form (CartanDatum.typeA 1) y (theta (CartanDatum.typeA 1) 0)) hx
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hθ1, smul_eq_mul,
      mul_zero, add_zero, map_zero, LinearMap.zero_apply] at h1
    rwa [h1, mul_zero, zero_smul, add_zero] at hx
  have hK : LinearIndependent (RatFunc ℚ) (fun n : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^
        (CartanDatum.typeA 1).d 0) (theta (CartanDatum.typeA 1) 0) n) :=
    RankOne.linearIndependent_dividedPower (CartanDatum.typeA 1)
  have e : ∀ n : ℕ, (L ∘ fun n : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^
        (CartanDatum.typeA 1).d 0) (theta (CartanDatum.typeA 1) 0) n) n =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 1).d 0)
          (theta (CartanDatum.typeA 1) 0) n +
        if n = 1 then (RatFunc.X : RatFunc ℚ) • (1 : LusztigAlgebraB (CartanDatum.typeA 1))
        else 0 := by
    intro n
    rw [Function.comp_apply, hL]
    congr 1
    by_cases hn : n = 1
    · subst hn
      rw [if_pos rfl, dividedPower_one, form_theta_theta_self, hd, pow_one, mul_assoc,
        mul_inv_cancel₀ hne, mul_one]
    · have h2 := typeA_one_form_dividedPower_of_ne (m := n) (n := 1) hn
      rw [dividedPower_one] at h2
      rw [if_neg hn, h2, mul_zero, zero_smul]
  rw [← funext e]
  exact hK.map' L hker

/-- In type `A₁` the values of the form on the family `1, θ + q, θ^(2), θ^(3), …` lie in
`δ_{m,n} + q ℤ[[q]]`: `(θ + q, θ + q) = (1 - q²)⁻¹ + q²` and `(θ + q, 1) = q`. -/
theorem typeA_one_shifted_form (m n : ℕ) : ∃ p : PowerSeries ℤ,
    algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (form (CartanDatum.typeA 1)
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^
          (CartanDatum.typeA 1).d 0) (theta (CartanDatum.typeA 1) 0) m +
        if m = 1 then (RatFunc.X : RatFunc ℚ) • (1 : LusztigAlgebraB (CartanDatum.typeA 1)) else 0)
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^
          (CartanDatum.typeA 1).d 0) (theta (CartanDatum.typeA 1) 0) n +
        if n = 1 then (RatFunc.X : RatFunc ℚ) • (1 : LusztigAlgebraB (CartanDatum.typeA 1))
        else 0)) =
      (if m = n then 1 else 0) +
        HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.X * PowerSeries.map (Int.castRingHom ℚ) p) := by
  have h01 : ∀ k : ℕ, k ≠ 0 → form (CartanDatum.typeA 1)
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^
        (CartanDatum.typeA 1).d 0) (theta (CartanDatum.typeA 1) 0) k) 1 = 0 := by
    intro k hk
    have h := typeA_one_form_dividedPower_of_ne (m := k) (n := 0) hk
    rwa [dividedPower_zero] at h
  have h10 : ∀ k : ℕ, k ≠ 0 → form (CartanDatum.typeA 1) 1
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^
        (CartanDatum.typeA 1).d 0) (theta (CartanDatum.typeA 1) 0) k) = 0 := by
    intro k hk
    rw [form_symm]
    exact h01 k hk
  by_cases hm : m = 1 <;> by_cases hn : n = 1
  · rw [if_pos hm, if_pos hn, if_pos (hm.trans hn.symm)]
    subst hm hn
    obtain ⟨p, hp⟩ := isOnePlusExpansion_form_dividedPower_theta (CartanDatum.typeA 1) 0 1
    refine ⟨p + PowerSeries.X, ?_⟩
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, form_one_one, h01 1 one_ne_zero, h10 1 one_ne_zero, mul_zero, mul_one,
      add_zero]
    rw [hp, zero_add, map_mul (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)), RatFunc.coe_X,
      PowerSeries.map_X, mul_add, map_add (HahnSeries.ofPowerSeries ℤ ℚ),
      map_mul (HahnSeries.ofPowerSeries ℤ ℚ) PowerSeries.X PowerSeries.X, PowerSeries.coe_X]
    ring
  · rw [if_pos hm, if_neg hn, add_zero, if_neg (fun h => hn (h.symm.trans hm))]
    subst hm
    by_cases h0 : n = 0
    · subst h0
      refine ⟨1, ?_⟩
      rw [dividedPower_zero, map_add, LinearMap.add_apply, h01 1 one_ne_zero, map_smul,
        LinearMap.smul_apply, form_one_one, smul_eq_mul, mul_one, zero_add, zero_add,
        RatFunc.coe_X, map_one (PowerSeries.map (Int.castRingHom ℚ)), mul_one, PowerSeries.coe_X]
    · refine ⟨0, ?_⟩
      rw [map_add, LinearMap.add_apply, typeA_one_form_dividedPower_of_ne (Ne.symm hn), map_smul,
        LinearMap.smul_apply, h10 n h0]
      simp
  · rw [if_neg hm, if_pos hn, add_zero, if_neg (fun h => hm (h.trans hn))]
    subst hn
    by_cases h0 : m = 0
    · subst h0
      refine ⟨1, ?_⟩
      rw [dividedPower_zero, map_add, h10 1 one_ne_zero, map_smul, form_one_one, smul_eq_mul,
        mul_one, zero_add, zero_add, RatFunc.coe_X,
        map_one (PowerSeries.map (Int.castRingHom ℚ)), mul_one, PowerSeries.coe_X]
    · refine ⟨0, ?_⟩
      rw [map_add, typeA_one_form_dividedPower_of_ne hm, map_smul, h01 m h0]
      simp
  · rw [if_neg hm, if_neg hn, add_zero, add_zero]
    by_cases h : m = n
    · subst h
      rw [if_pos rfl]
      exact isOnePlusExpansion_form_dividedPower_theta (CartanDatum.typeA 1) 0 m
    · refine ⟨0, ?_⟩
      rw [typeA_one_form_dividedPower_of_ne h, if_neg h]
      simp

/-- In type `A₁` the set `{1, θ + q, θ^(2), θ^(3), …}` is almost orthonormal. -/
theorem typeA_one_shifted_isAlmostOrthonormal :
    IsAlmostOrthonormal (CartanDatum.typeA 1) (Set.range fun n : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 1).d 0)
          (theta (CartanDatum.typeA 1) 0) n +
        if n = 1 then (RatFunc.X : RatFunc ℚ) • (1 : LusztigAlgebraB (CartanDatum.typeA 1))
        else 0) := by
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  obtain ⟨p, hp⟩ := typeA_one_shifted_form m n
  refine ⟨p, ?_⟩
  beta_reduce
  rw [hp]
  by_cases h : m = n
  · subst h
    rw [if_pos rfl, if_pos rfl]
  · rw [if_neg h, if_neg fun e => h (typeA_one_shifted_linearIndependent.injective e)]

/-- In type `A₁` the set `{1, θ + q, θ^(2), θ^(3), …}` spans `A_f` over `ℤ[q, q⁻¹]`. -/
theorem typeA_one_shifted_span :
    Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range fun n : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 1).d 0)
          (theta (CartanDatum.typeA 1) 0) n +
        if n = 1 then (RatFunc.X : RatFunc ℚ) • (1 : LusztigAlgebraB (CartanDatum.typeA 1)) else 0) =
      Subalgebra.toSubmodule (integralForm (CartanDatum.typeA 1)) := by
  rw [LusztigIntegralFormSanity.toSubmodule_integralForm_eq_span (CartanDatum.typeA 1)]
  have hX : ∀ x : LusztigAlgebraB (CartanDatum.typeA 1),
      (RatFunc.X : RatFunc ℚ) • x =
        (⟨RatFunc.X, LusztigIntegralFormSanity.X_mem_laurentSubalgebra_int⟩ :
          laurentSubalgebra ℤ ℚ) • x := fun x => rfl
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨n, rfl⟩
    refine Submodule.add_mem _ (Submodule.subset_span ⟨n, rfl⟩) ?_
    split_ifs
    · rw [hX]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, dividedPower_zero _ _⟩)
    · exact Submodule.zero_mem _
  · rintro _ ⟨n, rfl⟩
    by_cases hn : n = 1
    · subst hn
      have h2 : ∀ S : Submodule (laurentSubalgebra ℤ ℚ) (LusztigAlgebraB (CartanDatum.typeA 1)),
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^
              (CartanDatum.typeA 1).d 0) (theta (CartanDatum.typeA 1) 0) 1 +
            (RatFunc.X : RatFunc ℚ) • (1 : LusztigAlgebraB (CartanDatum.typeA 1)) ∈ S →
          (1 : LusztigAlgebraB (CartanDatum.typeA 1)) ∈ S →
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^
            (CartanDatum.typeA 1).d 0) (theta (CartanDatum.typeA 1) 0) 1 ∈ S := by
        intro S ha hb
        have h3 := S.sub_mem ha (S.smul_mem
          (⟨RatFunc.X, LusztigIntegralFormSanity.X_mem_laurentSubalgebra_int⟩ :
            laurentSubalgebra ℤ ℚ) hb)
        rw [← hX] at h3
        simpa using h3
      exact SetLike.mem_coe.mpr
        (h2 _ (Submodule.subset_span ⟨1, by simp⟩) (Submodule.subset_span ⟨0, by simp⟩))
    · exact Submodule.subset_span ⟨n, by simp [hn]⟩

/-- In type `A₁` the family `1, θ + q, θ^(2), θ^(3), …` is linearly independent over
`ℤ[q, q⁻¹]`. -/
theorem typeA_one_shifted_linearIndependent_int :
    LinearIndependent (laurentSubalgebra ℤ ℚ) (fun b : Set.range (fun n : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 1).d 0)
          (theta (CartanDatum.typeA 1) 0) n +
        if n = 1 then (RatFunc.X : RatFunc ℚ) • (1 : LusztigAlgebraB (CartanDatum.typeA 1))
        else 0) =>
      (b : LusztigAlgebraB (CartanDatum.typeA 1))) := by
  refine LinearIndependent.linearIndepOn_id'
    (typeA_one_shifted_linearIndependent.restrict_scalars ?_) rfl
  intro a b hab
  exact Subtype.ext (by simpa [Subalgebra.smul_def] using hab)

/-- In type `A₁` the set `{1, θ + q, θ^(2), θ^(3), …}` is a basis of `A_f` over `ℤ[q, q⁻¹]` and
is almost orthonormal, but it is not a canonical basis up to signs: `θ + q` is not fixed by the
bar involution. -/
theorem not_isCanonicalBasisUpToSign_typeA_one_shifted :
    ¬ IsCanonicalBasisUpToSign (CartanDatum.typeA 1) (Set.range fun n : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 1).d 0)
          (theta (CartanDatum.typeA 1) 0) n +
        if n = 1 then (RatFunc.X : RatFunc ℚ) • (1 : LusztigAlgebraB (CartanDatum.typeA 1))
        else 0) := by
  intro h
  have h1 := h.2.2.1 _ ⟨1, rfl⟩
  simp only [if_pos] at h1
  rw [map_add, bar_dividedPower_theta, bar_smul, map_one, ratFuncBar_X] at h1
  have h2 : ((RatFunc.X : RatFunc ℚ)⁻¹ - RatFunc.X) •
      (1 : LusztigAlgebraB (CartanDatum.typeA 1)) = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact add_left_cancel h1
  rcases smul_eq_zero.mp h2 with h3 | h3
  · have := ratFunc_X_zpow_injective (a₁ := -1) (a₂ := 1) (by simpa using sub_eq_zero.mp h3)
    exact absurd this (by decide)
  · exact one_ne_zero h3

end Shifted

/-! ### The canonical basis -/

/-- `1` lies in the canonical basis. -/
theorem one_mem_canonicalBasis : (1 : LusztigAlgebraB C) ∈ canonicalBasis C :=
  fun _ hS => hS.1

/-- `1` lies in the signed basis. -/
theorem one_mem_signedBasis : (1 : LusztigAlgebraB C) ∈ signedBasis C :=
  ⟨⟨0, one_mem_weightSpace C⟩, one_mem _, map_one _, isAlmostOrthonormal_singleton_one C⟩

/-- The generators `θ_i` lie in the signed basis. -/
theorem theta_mem_signedBasis (i : I) : theta C i ∈ signedBasis C :=
  ⟨⟨_, theta_mem_weightSpace C i⟩, Algebra.subset_adjoin ⟨i, 1, (dividedPower_one _ _).symm⟩,
    bar_theta C i, isAlmostOrthonormal_singleton_theta C i⟩

/-- The canonical basis lies in the signed basis: its elements are homogeneous, lie in the
integral form `A_f`, are fixed by the bar involution and have square length in `1 + q ℤ[[q]]`. -/
theorem canonicalBasis_subset_signedBasis : canonicalBasis C ⊆ signedBasis C :=
  fun _ hb => hb (signedBasis C) ⟨one_mem_signedBasis C, fun _ _ _ _ _ _ hb _ => hb⟩

/-- The elements of the canonical basis are fixed by the bar involution. -/
theorem bar_eq_of_mem_canonicalBasis {b : LusztigAlgebraB C} (hb : b ∈ canonicalBasis C) :
    bar C b = b :=
  (canonicalBasis_subset_signedBasis C hb).2.2.1

/-- The elements of the canonical basis lie in the integral form `A_f`. -/
theorem mem_integralForm_of_mem_canonicalBasis {b : LusztigAlgebraB C}
    (hb : b ∈ canonicalBasis C) :
    b ∈ integralForm C :=
  (canonicalBasis_subset_signedBasis C hb).2.1

/-- The elements of the canonical basis have square length in `1 + q ℤ[[q]]`. -/
theorem isOnePlusExpansion_form_of_mem_canonicalBasis {b : LusztigAlgebraB C}
    (hb : b ∈ canonicalBasis C) : IsOnePlusExpansion (form C b b) :=
  (isAlmostOrthonormal_singleton_iff C b).mp (canonicalBasis_subset_signedBasis C hb).2.2.2

/-- `0` does not lie in the canonical basis. -/
theorem zero_not_mem_canonicalBasis : (0 : LusztigAlgebraB C) ∉ canonicalBasis C := fun h =>
  zero_not_mem_of_isAlmostOrthonormal C (canonicalBasis_subset_signedBasis C h).2.2.2
    (Set.mem_singleton 0)

/-- `1` is not a left multiple of `θ_i`. -/
theorem one_ne_theta_mul (i : I) : ¬ ∃ y, (1 : LusztigAlgebraB C) = theta C i * y := by
  rintro ⟨y, hy⟩
  have h := congrArg (form C 1) hy
  rw [form_one_one, form_one_theta_mul] at h
  exact one_ne_zero h

/-- The generators `θ_i` lie in the canonical basis, with the sign `+`. -/
theorem theta_mem_canonicalBasis (i : I) : theta C i ∈ canonicalBasis C := by
  intro S hS
  refine hS.2 i 1 (theta C i) 1 hS.1 (one_ne_theta_mul C i) (theta_mem_signedBasis C i) ⟨0, ?_⟩
  rw [dividedPower_one, mul_one, sub_self, mul_zero]

/-- The divided powers `θ_i^(n)` lie in the signed basis. -/
theorem dividedPower_theta_mem_signedBasis (i : I) (n : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n ∈
      signedBasis C :=
  ⟨⟨_, dividedPower_theta_mem_weightSpace C _ i n⟩, dividedPower_theta_mem_integralForm C _ i n,
    bar_dividedPower_theta C i n,
    (isAlmostOrthonormal_singleton_iff C _).mpr (isOnePlusExpansion_form_dividedPower_theta C i n)⟩

/-- The divided powers `θ_i^(n)` lie in the canonical basis, with the sign `+`. -/
theorem dividedPower_theta_mem_canonicalBasis (i : I) (n : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n ∈
      canonicalBasis C := by
  intro S hS
  refine hS.2 i n _ 1 hS.1 (one_ne_theta_mul C i) (dividedPower_theta_mem_signedBasis C i n)
    ⟨0, ?_⟩
  rw [mul_one, sub_self, mul_zero]

/-- The constant term `(1, b)` of an element of the canonical basis is not `-1`. -/
theorem form_one_ne_neg_one_of_mem_canonicalBasis {b : LusztigAlgebraB C}
    (hb : b ∈ canonicalBasis C) : form C 1 b ≠ -1 := by
  have h1 : (1 : RatFunc ℚ) ≠ -1 := by
    intro e
    have h2 : (2 : RatFunc ℚ) = 0 := by linear_combination e
    exact two_ne_zero h2
  have h0 : (0 : RatFunc ℚ) ≠ -1 := by
    intro e
    have h2 : (1 : RatFunc ℚ) = 0 := by linear_combination e
    exact one_ne_zero h2
  refine hb {x | form C 1 x ≠ -1} ⟨?_, ?_⟩
  · show form C 1 1 ≠ -1
    rw [form_one_one]
    exact h1
  · intro i n b b' hb' _ _ ⟨y, hy⟩
    show form C 1 b ≠ -1
    have hb : b = dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) n * b' + theta C i ^ (n + 1) * y := by
      rw [← hy]
      abel
    rw [hb, map_add, pow_succ', mul_assoc, form_one_theta_mul, add_zero]
    rcases n with _ | m
    · rw [dividedPower_zero, one_mul]
      exact hb'
    · rw [dividedPowerB, smul_mul_assoc, map_smul, pow_succ', mul_assoc, form_one_theta_mul,
        smul_zero]
      exact h0

/-- `-1` does not lie in the canonical basis: the sign of `1` is `+`. -/
theorem neg_one_not_mem_canonicalBasis : (-1 : LusztigAlgebraB C) ∉ canonicalBasis C := fun h =>
  form_one_ne_neg_one_of_mem_canonicalBasis C h (by rw [map_neg, form_one_one])

/-- In type `A₁`, `-1` does not lie in the canonical basis. -/
theorem typeA_one_neg_one_not_mem_canonicalBasis :
    (-1 : LusztigAlgebraB (CartanDatum.typeA 1)) ∉ canonicalBasis (CartanDatum.typeA 1) :=
  neg_one_not_mem_canonicalBasis _

/-! ### Rank two: the monomials `θ_i θ_j` -/

/-- For `i ≠ j` the generator `θ_j` is not a left multiple of `θ_i`. -/
theorem theta_ne_theta_mul {i j : I} (h : i ≠ j) : ¬ ∃ y, theta C j = theta C i * y := by
  rintro ⟨y, hy⟩
  have h1 := congrArg (fun x => form C x (theta C j)) hy
  beta_reduce at h1
  rw [form_theta_mul, der_theta, if_neg (Ne.symm h), map_zero, mul_zero, form_theta_theta_self,
    ← pow_mul] at h1
  exact (isOnePlusExpansion_inv_one_sub_X_pow
    (Nat.mul_ne_zero (C.d_pos j).ne' two_ne_zero)).ne_zero h1

/-- For `i ≠ j` the monomial `θ_i θ_j` lies in the signed basis:
`(θ_i θ_j, θ_i θ_j) = (1 - q_i²)⁻¹ (1 - q_j²)⁻¹`. -/
theorem theta_mul_theta_mem_signedBasis {i j : I} (h : i ≠ j) :
    theta C i * theta C j ∈ signedBasis C := by
  refine ⟨⟨_, mul_mem_weightSpace C (theta_mem_weightSpace C i) (theta_mem_weightSpace C j)⟩,
    mul_mem (LusztigIntegralFormSanity.theta_mem C i) (LusztigIntegralFormSanity.theta_mem C j),
    by rw [map_mul, bar_theta, bar_theta], ?_⟩
  rw [isAlmostOrthonormal_singleton_iff, form_theta_mul, der_theta_mul, if_pos rfl, der_theta,
    if_neg (Ne.symm h), mul_zero, smul_zero, add_zero, form_theta_theta_self, ← pow_mul, ← pow_mul]
  exact (isOnePlusExpansion_inv_one_sub_X_pow (Nat.mul_ne_zero (C.d_pos i).ne' two_ne_zero)).mul
    (isOnePlusExpansion_inv_one_sub_X_pow (Nat.mul_ne_zero (C.d_pos j).ne' two_ne_zero))

/-- For `i ≠ j` the monomial `θ_i θ_j` lies in the canonical basis. -/
theorem theta_mul_theta_mem_canonicalBasis {i j : I} (h : i ≠ j) :
    theta C i * theta C j ∈ canonicalBasis C := by
  intro S hS
  refine hS.2 i 1 _ (theta C j) (theta_mem_canonicalBasis C j S hS) (theta_ne_theta_mul C h)
    (theta_mul_theta_mem_signedBasis C h) ⟨0, ?_⟩
  rw [dividedPower_one, sub_self, mul_zero]

/-- In type `A₂` the monomial `θ₁ θ₂` lies in the canonical basis. -/
theorem typeA_two_theta_mul_theta_mem_canonicalBasis :
    theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 ∈
      canonicalBasis (CartanDatum.typeA 2) :=
  theta_mul_theta_mem_canonicalBasis _ (by decide)

/-- In type `A₂` the monomial `θ₂ θ₁` lies in the canonical basis. -/
theorem typeA_two_theta_mul_theta_mem_canonicalBasis' :
    theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0 ∈
      canonicalBasis (CartanDatum.typeA 2) :=
  theta_mul_theta_mem_canonicalBasis _ (by decide)

/-- In type `A₂` the sum `θ₁ θ₂ + θ₂ θ₁` of two elements of the canonical basis, a homogeneous
element of `A_f` fixed by the bar involution, does not lie in the canonical basis: its square
length is `2 (1 + q) (1 - q²)⁻²`. -/
theorem typeA_two_theta_mul_theta_add_not_mem_canonicalBasis :
    theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 +
      theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0 ∉
      canonicalBasis (CartanDatum.typeA 2) := by
  intro hx
  have h := isOnePlusExpansion_form_of_mem_canonicalBasis _ hx
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hd : ∀ i, (CartanDatum.typeA 2).d i = 1 := fun _ => rfl
  have hp : (CartanDatum.typeA 2).pairing 0 1 = -1 := typeA_two_pairing_zero_one
  have hp' : (CartanDatum.typeA 2).pairing 1 0 = -1 := by decide
  have e : form (CartanDatum.typeA 2)
      (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 +
        theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0)
      (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 +
        theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0) =
      2 * (1 + RatFunc.X) * ((1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹) ^ 2 := by
    simp only [map_add, LinearMap.add_apply, form_theta_mul, der_theta_mul, der_theta, if_pos,
      if_neg h01, if_neg h10, mul_zero, smul_zero, add_zero, zero_add, mul_one, map_smul,
      smul_eq_mul, form_theta_theta_self, hd, hp, hp', pow_one, neg_neg, zpow_one]
    ring
  rw [e] at h
  have h2 := (h.mul ((isOnePlusExpansion_one_sub_X_pow two_ne_zero).mul
    (isOnePlusExpansion_one_sub_X_pow two_ne_zero))).mul isOnePlusExpansion_one_add_X.inv
  have hne : (1 : RatFunc ℚ) - RatFunc.X ^ 2 ≠ 0 :=
    (isOnePlusExpansion_one_sub_X_pow two_ne_zero).ne_zero
  have hne' : (1 : RatFunc ℚ) + RatFunc.X ≠ 0 := isOnePlusExpansion_one_add_X.ne_zero
  have e2 : 2 * (1 + RatFunc.X) * ((1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹) ^ 2 *
      ((1 - RatFunc.X ^ 2) * (1 - RatFunc.X ^ 2)) * (1 + RatFunc.X)⁻¹ = 2 := by
    field_simp
  rw [e2] at h2
  exact not_isOnePlusExpansion_two h2

/-! ### Rank two: the monomials `θ_i^(n) θ_j` and `θ_j θ_i^(n)` -/

/-- `(θ_i^(n+1) u, θ_i^(n+1) u)` is a multiple of `(θ_i^(n) u, θ_i^(n) u)` by a scalar that does
not depend on `u`, when `e'_i (u) = 0`. -/
theorem form_dividedPower_succ_mul_self (i : I) (n : ℕ) {u : LusztigAlgebraB C}
    (hu : der C i u = 0) :
    form C (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) (n + 1) * u)
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) (n + 1) * u) =
      (qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ((n : ℤ) + 1))⁻¹ *
        ((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ *
          (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (-(n : ℤ)) :
            (RatFunc ℚ)ˣ) : RatFunc ℚ)) *
        form C (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (theta C i) n * u)
          (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (theta C i) n * u) := by
  have hQ := qInt_X_pow_ne_zero (C.d_pos i) n
  have h1 := mul_dividedPower (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
    (theta C i) (qFactorial_X_pow_ne_zero (C.d_pos i) (n + 1))
  have h2 : dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (theta C i) (n + 1) * u =
      (qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ((n : ℤ) + 1))⁻¹ •
        (theta C i * (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (theta C i) n * u)) := by
    rw [← mul_assoc, h1, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hQ, one_smul]
  have h3 := der_dividedPower_succ_mul C i n hu
  have h6 := LinearMap.congr_fun (congrArg (form C) h2)
    (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (theta C i) (n + 1) * u)
  rw [map_smul, LinearMap.smul_apply, form_theta_mul, h3, map_smul, smul_eq_mul,
    smul_eq_mul] at h6
  rw [h6]
  ring

/-- `(θ_i^(n) u, θ_i^(n) u) = (θ_i^(n), θ_i^(n)) (u, u)` when `e'_i (u) = 0`. -/
theorem form_dividedPower_mul_self (i : I) (n : ℕ) {u : LusztigAlgebraB C} (hu : der C i u = 0) :
    form C (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) n * u)
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) n * u) =
      form C (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (theta C i) n)
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (theta C i) n) * form C u u := by
  induction n with
  | zero => rw [dividedPower_zero, one_mul, form_one_one, one_mul]
  | succ n ih =>
    have h1 := form_dividedPower_succ_mul_self C i n (u := 1) (der_one C i)
    rw [mul_one, mul_one] at h1
    rw [form_dividedPower_succ_mul_self C i n hu, ih, h1]
    ring

/-- For `i ≠ j` the divided power `θ_i^(n)` is not a left multiple of `θ_j`. -/
theorem dividedPower_theta_ne_theta_mul {i j : I} (h : i ≠ j) (n : ℕ) :
    ¬ ∃ y, dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (theta C i) n = theta C j * y := by
  rintro ⟨y, hy⟩
  have h1 := congrArg (fun x => form C x
    (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (theta C i) n)) hy
  beta_reduce at h1
  rw [form_theta_mul, LusztigIntegralFormSanity.der_dividedPower_theta_of_ne C h n, map_zero,
    mul_zero] at h1
  exact (isOnePlusExpansion_form_dividedPower_theta C i n).ne_zero h1

/-- For `i ≠ j` the monomial `θ_i^(n) θ_j` lies in the signed basis:
`(θ_i^(n) θ_j, θ_i^(n) θ_j) = (θ_i^(n), θ_i^(n)) (1 - q_j²)⁻¹`. -/
theorem dividedPower_theta_mul_theta_mem_signedBasis {i j : I} (h : i ≠ j) (n : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n *
      theta C j ∈ signedBasis C := by
  refine ⟨⟨_, mul_mem_weightSpace C (dividedPower_theta_mem_weightSpace C _ i n)
      (theta_mem_weightSpace C j)⟩,
    mul_mem (dividedPower_theta_mem_integralForm C _ i n) (LusztigIntegralFormSanity.theta_mem C j),
    by rw [map_mul, bar_dividedPower_theta, bar_theta], ?_⟩
  rw [isAlmostOrthonormal_singleton_iff,
    form_dividedPower_mul_self C i n (by rw [der_theta, if_neg (Ne.symm h)]),
    form_theta_theta_self, ← pow_mul]
  exact (isOnePlusExpansion_form_dividedPower_theta C i n).mul
    (isOnePlusExpansion_inv_one_sub_X_pow (Nat.mul_ne_zero (C.d_pos j).ne' two_ne_zero))

/-- For `i ≠ j` and `n ≥ 0` the monomial `θ_i^(n) θ_j` lies in the canonical basis. -/
theorem dividedPower_theta_mul_theta_mem_canonicalBasis {i j : I} (h : i ≠ j) (n : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n *
      theta C j ∈ canonicalBasis C := by
  intro S hS
  refine hS.2 i n _ (theta C j) (theta_mem_canonicalBasis C j S hS) (theta_ne_theta_mul C h)
    (dividedPower_theta_mul_theta_mem_signedBasis C h n) ⟨0, ?_⟩
  rw [sub_self, mul_zero]

/-- For `i ≠ j` the monomial `θ_j θ_i^(n)` lies in the signed basis:
`(θ_j θ_i^(n), θ_j θ_i^(n)) = (1 - q_j²)⁻¹ (θ_i^(n), θ_i^(n))`. -/
theorem theta_mul_dividedPower_theta_mem_signedBasis {i j : I} (h : i ≠ j) (n : ℕ) :
    theta C j * dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (theta C i) n ∈ signedBasis C := by
  refine ⟨⟨_, mul_mem_weightSpace C (theta_mem_weightSpace C j)
      (dividedPower_theta_mem_weightSpace C _ i n)⟩,
    mul_mem (LusztigIntegralFormSanity.theta_mem C j) (dividedPower_theta_mem_integralForm C _ i n),
    by rw [map_mul, bar_dividedPower_theta, bar_theta], ?_⟩
  have h1 := form_dividedPower_mul_self C j 1
    (LusztigIntegralFormSanity.der_dividedPower_theta_of_ne C h n)
  rw [dividedPower_one] at h1
  rw [isAlmostOrthonormal_singleton_iff, h1, form_theta_theta_self, ← pow_mul]
  exact (isOnePlusExpansion_inv_one_sub_X_pow
    (Nat.mul_ne_zero (C.d_pos j).ne' two_ne_zero)).mul
    (isOnePlusExpansion_form_dividedPower_theta C i n)

/-- For `i ≠ j` and `n ≥ 0` the monomial `θ_j θ_i^(n)` lies in the canonical basis. -/
theorem theta_mul_dividedPower_theta_mem_canonicalBasis {i j : I} (h : i ≠ j) (n : ℕ) :
    theta C j * dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (theta C i) n ∈ canonicalBasis C := by
  intro S hS
  refine hS.2 j 1 _ _ (dividedPower_theta_mem_canonicalBasis C i n S hS)
    (dividedPower_theta_ne_theta_mul C h n) (theta_mul_dividedPower_theta_mem_signedBasis C h n)
    ⟨0, ?_⟩
  rw [dividedPower_one, sub_self, mul_zero]

/-! ### Type `A₂`: the weight `2 α₁ + α₂` -/

/-- In type `A₂` the monomial `θ₁^(2) θ₂` lies in the canonical basis. -/
theorem typeA_two_dividedPower_two_mul_theta_mem_canonicalBasis :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 2).d 0)
        (theta (CartanDatum.typeA 2) 0) 2 * theta (CartanDatum.typeA 2) 1 ∈
      canonicalBasis (CartanDatum.typeA 2) :=
  dividedPower_theta_mul_theta_mem_canonicalBasis _ (by decide) 2

/-- In type `A₂` the monomial `θ₂ θ₁^(2)` lies in the canonical basis. -/
theorem typeA_two_theta_mul_dividedPower_two_mem_canonicalBasis :
    theta (CartanDatum.typeA 2) 1 *
        dividedPowerB
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 2).d 0)
          (theta (CartanDatum.typeA 2) 0) 2 ∈
      canonicalBasis (CartanDatum.typeA 2) :=
  theta_mul_dividedPower_theta_mem_canonicalBasis _ (by decide) 2

/-- In type `A₂` the monomial `θ₁ θ₂ θ₁` is the sum `θ₁^(2) θ₂ + θ₂ θ₁^(2)` of two elements of the
canonical basis, by the quantum Serre relation. -/
theorem typeA_two_theta_mul_theta_mul_theta_eq :
    theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0 =
      dividedPowerB
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 2).d 0)
          (theta (CartanDatum.typeA 2) 0) 2 * theta (CartanDatum.typeA 2) 1 +
        theta (CartanDatum.typeA 2) 1 *
          dividedPowerB
            (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 2).d 0)
            (theta (CartanDatum.typeA 2) 0) 2 := by
  have hne : (RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹ ≠ 0 := by
    intro h
    have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    have h1 : (RatFunc.X : RatFunc ℚ) ^ 4 = 1 := by
      field_simp at h
      linear_combination ((RatFunc.X : RatFunc ℚ) ^ 2 - 1) * h
    exact ratFunc_X_pow_ne_one (by norm_num) h1
  have hs := LusztigAlgebraSanity.typeA_two_serre
  have hd : dividedPowerB
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 2).d 0)
      (theta (CartanDatum.typeA 2) 0) 2 =
      ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹)⁻¹ •
        (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 0) := by
    have hd0 : (CartanDatum.typeA 2).d 0 = 1 := rfl
    rw [hd0, pow_one, dividedPowerB, qFactorial_two, Ring.inverse_eq_inv', pow_two]
    simp
  have h3 : ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹) •
      (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 *
        theta (CartanDatum.typeA 2) 0) =
      theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 0 *
          theta (CartanDatum.typeA 2) 1 +
        theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0 *
          theta (CartanDatum.typeA 2) 0 := by
    rw [sub_add_eq_add_sub, sub_eq_zero] at hs
    exact hs.symm
  rw [hd, smul_mul_assoc, mul_smul_comm, ← smul_add, ← mul_assoc, ← h3, smul_smul,
    inv_mul_cancel₀ hne, one_smul]

/-- In type `A₂` the monomial `θ₁ θ₂ θ₁`, a homogeneous element of `A_f` fixed by the bar
involution, does not lie in the canonical basis: its square length is `2 (1 - q²)⁻³`. -/
theorem typeA_two_theta_mul_theta_mul_theta_not_mem_canonicalBasis :
    theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0 ∉
      canonicalBasis (CartanDatum.typeA 2) := by
  intro hx
  have h := isOnePlusExpansion_form_of_mem_canonicalBasis _ hx
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hd : ∀ i, (CartanDatum.typeA 2).d i = 1 := fun _ => rfl
  have hp : (CartanDatum.typeA 2).pairing 0 1 = -1 := typeA_two_pairing_zero_one
  have hp' : (CartanDatum.typeA 2).pairing 1 0 = -1 := by decide
  have hp0 : (CartanDatum.typeA 2).pairing 0 0 = 2 := by decide
  have e : form (CartanDatum.typeA 2)
      (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 *
        theta (CartanDatum.typeA 2) 0)
      (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 *
        theta (CartanDatum.typeA 2) 0) =
      2 * ((1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹) ^ 3 := by
    simp only [mul_assoc, map_add, form_theta_mul, der_theta_mul, der_theta,
      if_pos, if_neg h01, if_neg h10, mul_zero, smul_zero, add_zero, zero_add, mul_one, map_smul,
      smul_eq_mul, form_theta_theta_self, hd, hp, hp', hp0, pow_one, neg_neg, zpow_one,
      mul_smul_comm]
    have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    rw [zpow_neg]
    field_simp
    ring
  rw [e] at h
  have h2 := h.mul (((isOnePlusExpansion_one_sub_X_pow two_ne_zero).mul
    (isOnePlusExpansion_one_sub_X_pow two_ne_zero)).mul
    (isOnePlusExpansion_one_sub_X_pow two_ne_zero))
  have hne : (1 : RatFunc ℚ) - RatFunc.X ^ 2 ≠ 0 :=
    (isOnePlusExpansion_one_sub_X_pow two_ne_zero).ne_zero
  have e2 : 2 * ((1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹) ^ 3 *
      ((1 - RatFunc.X ^ 2) * (1 - RatFunc.X ^ 2) * (1 - RatFunc.X ^ 2)) = 2 := by
    field_simp
  rw [e2] at h2
  exact not_isOnePlusExpansion_two h2

/-! ### Every Cartan datum: existence, uniqueness up to signs, the signed basis -/

/-- For every Cartan datum the canonical basis is a canonical basis up to signs: a basis of the
integral form `A_f` over `ℤ[q, q⁻¹]`, fixed by the bar involution and almost orthonormal. -/
theorem isCanonicalBasisUpToSign_canonicalBasis :
    IsCanonicalBasisUpToSign C (canonicalBasis C) :=
  LusztigAlgebraB.isCanonicalBasisUpToSign_canonicalBasis C

/-- The sign of every element of the canonical basis is fixed: the negative of an element of the
canonical basis does not lie in it. -/
theorem neg_not_mem_canonicalBasis {b : LusztigAlgebraB C} (hb : b ∈ canonicalBasis C) :
    -b ∉ canonicalBasis C :=
  neg_not_mem_of_isCanonicalBasisUpToSign C (isCanonicalBasisUpToSign_canonicalBasis C) hb

/-- Uniqueness up to signs: every canonical basis up to signs is the canonical basis with the
signs of some of its elements changed. -/
theorem exists_equiv_canonicalBasis_of_isCanonicalBasisUpToSign {B : Set (LusztigAlgebraB C)}
    (hB : IsCanonicalBasisUpToSign C B) :
    ∃ e : B ≃ canonicalBasis C, ∀ b : B,
      (e b : LusztigAlgebraB C) = b ∨ (e b : LusztigAlgebraB C) = -b :=
  hB.exists_equiv_eq_or_eq_neg (isCanonicalBasisUpToSign_canonicalBasis C)

/-- The signed basis is the union `B ∪ -B` of the canonical basis and its negative. -/
theorem signedBasis_eq_union :
    signedBasis C = canonicalBasis C ∪ {x | -x ∈ canonicalBasis C} := by
  have hBG := canonicalBasis_eq_globalBasis (IntegrableModule.RootForm.loopOutput C) (globalInv C)
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨G, hG, h | h⟩ := exists_eq_or_eq_neg_of_mem_signedBasis
      (IntegrableModule.RootForm.loopOutput C) (globalInv C) hx
    · exact Or.inl (by rw [h, hBG]; exact hG)
    · exact Or.inr (show -x ∈ canonicalBasis C by rw [h, neg_neg, hBG]; exact hG)
  · rintro x (hx | hx)
    · exact canonicalBasis_subset_signedBasis C hx
    · obtain ⟨⟨ν, hν⟩, hA, hbar, hform⟩ := canonicalBasis_subset_signedBasis C hx
      refine ⟨⟨ν, by simpa using Submodule.neg_mem _ hν⟩, by simpa using neg_mem hA,
        by simpa using congrArg Neg.neg hbar, ?_⟩
      intro b hb b' hb'
      rw [Set.mem_singleton_iff] at hb hb'
      have h := hform (-x) rfl (-x) rfl
      rw [hb, hb']
      simpa using h

/-- Lusztig's canonical basis, generated from `1` inside the signed basis, is Kashiwara's global
crystal basis of `A_f`, the set of the lifts `G(b)` of the elements `b` of `B(∞)`
(Grojnowski–Lusztig). -/
theorem canonicalBasis_eq_integralGlobalBasis :
    canonicalBasis C = integralGlobalBasis C := by
  rw [integralGlobalBasis_eq_globalBasis]
  exact canonicalBasis_eq_globalBasis (IntegrableModule.RootForm.loopOutput C) (globalInv C)

/-- In finite type, for every reduced word `w` of the longest element of the Weyl group, every
element of the canonical basis is congruent to a PBW monomial of `w` modulo the `q ℤ[q]`-span of
the PBW monomials of `w`. -/
theorem exists_pbwMonomial_sub_mem_of_mem_canonicalBasis [Fintype I] (hC : C.IsFiniteType)
    {w : List I} (hw : C.IsLongestWord w) {b : LusztigAlgebraB C} (hb : b ∈ canonicalBasis C) :
    ∃ p ∈ pbwMonomials C w,
      b - p ∈ Submodule.span (Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)})
        ((fun x => (RatFunc.X : RatFunc ℚ) • x) '' pbwMonomials C w) := by
  rw [canonicalBasis_eq_globalBasis (IntegrableModule.RootForm.loopOutput C) (globalInv C)] at hb
  exact exists_pbwMonomial_sub_mem_of_mem_globalBasis hC hw hb

/-! ### Every Cartan datum: the elements are classes of modules -/

section Modules

open CategoryTheory KLRAlgebra FurtherTheorems.CanonicalBasis PositivityRoute

universe w

/-- Property: **the canonical basis of a symmetric datum consists of classes of modules**.  For a
quiver with `-i · j` arrows between different vertices `i` and `j`, all of them upwards in an order,
the integral form `A_f` is the Grothendieck ring of the graded projective modules over the algebras
of the quiver, and the canonical basis is the set of the classes of the self-dual indecomposable
modules.  The products of divided powers are the classes of the modules of divided powers. -/
theorem exists_ringEquiv_of_quiver {I : Type*} [DecidableEq I] {C : CartanDatum I}
    [Fact (∀ i, C.pairing i i = 2)] {O : Type*} [LinearOrder O] {k : Type*} [Field k] [CharZero k]
    (Γ : Quiver.{w} I) (r : I → O) (hr : ∀ i j, i ≠ j → Nat.card (Γ.Hom i j) ≠ 0 → r i < r j)
    (hΓ : ∀ i j, i ≠ j →
      C.pairing i j = -((Nat.card (Γ.Hom i j) + Nat.card (Γ.Hom j i) : ℕ) : ℤ))
    [Fact (IsHomogeneous C.pairing (orientedDatum (k := k) Γ))] :
    ∃ γ : integralForm C ≃+* grothendieckAlgebra C.pairing (orientedDatum (k := k) Γ),
      (∀ (s : laurentSubalgebra ℤ ℚ) (x), γ (s • x) = laurentEquiv.symm s • γ x) ∧
      (∀ p, γ (dividedPower C p) = K0.divClass C.pairing (orientedDatum Γ) [p]) ∧
      ∀ x : integralForm C, (x : LusztigAlgebraB C) ∈ canonicalBasis C ↔
        ∃ P : IndecomposableProjective C.pairing (orientedDatum (k := k) Γ),
          P.IsSelfDualShift 0 ∧ γ x = P.k0 :=
  FurtherTheorems.CanonicalBasis.exists_ringEquiv_of_quiver C Γ r hr hΓ

variable {I : Type} [LinearOrder I] [Fintype I] {C : CartanDatum I} {N : Multiset I}

/-- Property: **the signed basis consists of classes of modules with an automorphism**.  Every
Cartan datum is the quotient of the datum of a quiver by a rotation of the vertices, which acts on
the algebras of the quiver.  An element `x` of weight `N` belongs to the signed basis exactly when
a self-dual indecomposable projective module over the algebra of the weight has a semilinear
automorphism of finite order whose graded traces are the pairings of `x` with the words. -/
theorem mem_signedBasis_iff_exists_twistedModule {x : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.weightSpace C (Finsupp.equivFunOnFinite.symm fun i => N.count i)) :
    x ∈ signedBasis C ↔ ∃ M : TwistedModule (unfold C).pairing (foldAut C N),
      GradedModuleCatB.isFGProjective _ M.module ∧ Indecomposable M.module ∧
      IsSelfDual (unfold C).pairing _ _ M.module ∧
      ∀ (w : List I) s u (hu : IsReordering C s (permSeq (map_rotation_foldMultiset C N) s) u),
        List.ofFn s = foldList C w → ∀ n, M.partTrace hu.mem hu.idem_mul n =
          (realSeries (form C x (mk C (LusztigFree.word w)))).coeff n :=
  FurtherTheorems.CanonicalBasis.mem_signedBasis_iff_exists_twistedModule hx

/-- Property: the signed basis of a Cartan datum on any set is the union of the signed bases of the
data on its finite subsets. -/
theorem mem_signedBasis_iff_exists_subHom {I : Type*} {C : CartanDatum I} {x : LusztigAlgebraB C} :
    x ∈ signedBasis C ↔ ∃ s : Finset I, ∃ y ∈ signedBasis (C.comap (fun i : s => i.1)
      Subtype.val_injective), subHom C _ Subtype.val_injective y = x := by
  constructor
  · intro h
    obtain ⟨ν, hν⟩ := h.1
    obtain ⟨y, rfl⟩ := exists_subHom_eq C (ι := fun i : ν.support => i.1) Subtype.val_injective
      (fun i hi => ⟨⟨i, hi⟩, rfl⟩) hν
    exact ⟨ν.support, y, (subHom_mem_signedBasis_iff C _).1 h, rfl⟩
  · rintro ⟨s, y, hy, rfl⟩
    exact (subHom_mem_signedBasis_iff C _).2 hy

end Modules

/-! ### Rank one: the canonical basis is the set of the divided powers -/

section RankOne

variable [Unique I]

/-- In rank one the canonical basis is the set of the divided powers `θ^(n)`, `n ≥ 0`. -/
theorem canonicalBasis_eq_range_dividedPower :
    canonicalBasis C = Set.range fun n : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (theta C default) n := by
  apply Set.Subset.antisymm
  · intro b hb
    refine hb _ ⟨⟨0, dividedPower_zero _ _⟩, ?_⟩
    rintro i n b b' ⟨m, rfl⟩ hnot ⟨⟨ν, hν⟩, -⟩ ⟨y, hy⟩
    rw [Subsingleton.elim i default] at hnot hy
    -- the element `b'` is not a left multiple of `θ`, so it is `1`
    have hm : m = 0 := by
      by_contra hm
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      apply hnot
      refine ⟨(qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        ((m' : ℤ) + 1))⁻¹ • dividedPowerB
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
          (theta C default) m', ?_⟩
      beta_reduce
      rw [mul_smul_comm, mul_dividedPower _ _ (qFactorial_X_pow_ne_zero (C.d_pos default) (m' + 1)),
        smul_smul, inv_mul_cancel₀ (qInt_X_pow_ne_zero (C.d_pos default) m'), one_smul]
    subst hm
    beta_reduce at hy
    rw [dividedPower_zero, mul_one] at hy
    -- the coefficients of `b` of index at most `n` are those of `θ^(n)`
    have hcoef : ∀ k ≤ n, form C 1 ((kashiwaraE C default ^ k) b) = if n = k then 1 else 0 := by
      intro k hk
      have h1 := RankOne.form_one_kashiwaraE_pow_theta_pow_mul C hk y
      rw [← hy, map_sub, map_sub, RankOne.form_one_kashiwaraE_pow_dividedPower_eq,
        sub_eq_zero] at h1
      exact h1
    -- so `b` has the weight of `θ^(n)`
    have hν' : ν = Finsupp.single default n := by
      by_contra hne
      have h1 := hcoef n le_rfl
      rw [form_one_kashiwaraE_pow_eq_zero C default n hne hν, if_pos rfl] at h1
      exact zero_ne_one h1
    subst hν'
    refine ⟨n, ?_⟩
    symm
    rw [← sub_eq_zero]
    refine RankOne.eq_zero_of_form_one_kashiwaraE_pow_eq_zero C fun k => ?_
    rw [map_sub, map_sub, RankOne.form_one_kashiwaraE_pow_dividedPower_eq]
    by_cases hk : n = k
    · subst hk
      rw [hcoef n le_rfl, sub_self]
    · rw [if_neg hk, sub_zero]
      refine form_one_kashiwaraE_pow_eq_zero C default k ?_ hν
      intro h
      exact hk (Finsupp.single_injective default h)
  · rintro _ ⟨n, rfl⟩
    exact dividedPower_theta_mem_canonicalBasis C default n

/-- In rank one the negatives `-θ^(n)` of the divided powers do not lie in the canonical basis:
the sign of each element is fixed. -/
theorem neg_dividedPower_theta_not_mem_canonicalBasis (n : ℕ) :
    -dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
      (theta C default) n ∉ canonicalBasis C :=
  neg_not_mem_of_isCanonicalBasisUpToSign C (isCanonicalBasisUpToSign_canonicalBasis C)
    (dividedPower_theta_mem_canonicalBasis C default n)

/-- In rank one the monomial `θ² = (q_i + q_i⁻¹) θ^(2)` does not lie in the canonical basis. -/
theorem theta_sq_not_mem_canonicalBasis : theta C default ^ 2 ∉ canonicalBasis C := by
  rw [canonicalBasis_eq_range_dividedPower]
  rintro ⟨n, hn⟩
  have h := congrArg (fun x => form C 1 ((kashiwaraE C default ^ 2) x)) hn
  beta_reduce at h
  rw [theta_pow_eq_smul_dividedPower, map_smul, map_smul,
    RankOne.form_one_kashiwaraE_pow_dividedPower_eq,
    RankOne.form_one_kashiwaraE_pow_dividedPower_eq, if_pos rfl, smul_eq_mul, mul_one] at h
  split_ifs at h
  · refine qInt_two_X_pow_ne_one (C.d_pos default) ?_
    rw [h, qFactorial_two, qInt_two]
  · exact qFactorial_X_pow_ne_zero (C.d_pos default) 2 h.symm

end RankOne

/-- In type `A₁` the canonical basis is a canonical basis up to signs. -/
theorem typeA_one_isCanonicalBasisUpToSign_canonicalBasis :
    IsCanonicalBasisUpToSign (CartanDatum.typeA 1) (canonicalBasis (CartanDatum.typeA 1)) :=
  isCanonicalBasisUpToSign_canonicalBasis _

/-- In type `A₁` the element `-θ` does not lie in the canonical basis. -/
theorem typeA_one_neg_theta_not_mem_canonicalBasis :
    -theta (CartanDatum.typeA 1) 0 ∉ canonicalBasis (CartanDatum.typeA 1) := by
  have h := neg_dividedPower_theta_not_mem_canonicalBasis (CartanDatum.typeA 1) 1
  rwa [dividedPower_one] at h

/-- In type `A₁` the divided power `θ^(2) = θ² / (q + q⁻¹)` lies in the canonical basis. -/
theorem typeA_one_dividedPower_two_mem_canonicalBasis :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 1).d 0)
      (theta (CartanDatum.typeA 1) 0) 2 ∈ canonicalBasis (CartanDatum.typeA 1) :=
  dividedPower_theta_mem_canonicalBasis _ 0 2

/-- In type `A₁` the monomial `θ²` does not lie in the canonical basis. -/
theorem typeA_one_theta_sq_not_mem_canonicalBasis :
    theta (CartanDatum.typeA 1) 0 ^ 2 ∉ canonicalBasis (CartanDatum.typeA 1) :=
  theta_sq_not_mem_canonicalBasis _

/-! ### Symmetrizers: rank one with `d = 2` and type `B₂` -/

/-- In rank one with symmetrizer `d = 2` the canonical basis is the set of the divided powers
`θ^(n) = θ^n / [n]_{q²}!`, taken at `q²`. -/
theorem rankOneFin_one_canonicalBasis_eq :
    canonicalBasis (CartanDatum.rankOneFin 1) = Set.range fun n : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ 2)
        (theta (CartanDatum.rankOneFin 1) 0) n :=
  canonicalBasis_eq_range_dividedPower (CartanDatum.rankOneFin 1)

/-- In type `B₂` the element `θ₂² / (q² + q⁻²)`, the second divided power of the long root, lies
in the canonical basis. -/
theorem typeB2_theta_long_sq_div_mem_canonicalBasis :
    ((RatFunc.X : RatFunc ℚ) ^ 2 + RatFunc.X⁻¹ ^ 2)⁻¹ • theta CartanDatum.typeB2 1 ^ 2 ∈
      canonicalBasis CartanDatum.typeB2 := by
  rw [← LusztigIntegralFormSanity.typeB2_dividedPower_two_long]
  exact dividedPower_theta_mem_canonicalBasis _ 1 2

/-- In type `B₂` the element `θ₁² / (q + q⁻¹)`, the second divided power of the short root, lies
in the canonical basis. -/
theorem typeB2_theta_short_sq_div_mem_canonicalBasis :
    ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹)⁻¹ • theta CartanDatum.typeB2 0 ^ 2 ∈
      canonicalBasis CartanDatum.typeB2 := by
  rw [← LusztigIntegralFormSanity.typeB2_dividedPower_two_short]
  exact dividedPower_theta_mem_canonicalBasis _ 0 2

/-- In type `B₂` the element `θ₂² / (q + q⁻¹)`, the second divided power of the long root taken at
`q` instead of `q²`, does not lie in the canonical basis: it is not in `A_f`. -/
theorem typeB2_theta_long_sq_div_not_mem_canonicalBasis :
    ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹)⁻¹ • theta CartanDatum.typeB2 1 ^ 2 ∉
      canonicalBasis CartanDatum.typeB2 := fun h =>
  LusztigIntegralFormSanity.typeB2_theta_long_sq_div_not_mem
    (mem_integralForm_of_mem_canonicalBasis _ h)

end QuantumGroup.LusztigCanonicalBasisSanity
