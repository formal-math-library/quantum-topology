/-
Tests for the Taft Hopf algebras.
-/
import Canon.Lemmas.Checks.Hopf.TaftIntegral
import Canon.Lemmas.Hopf.IntegralField
import Canon.Lemmas.Hopf.Sweedler
import Canon.Published.Hopf.TaftAlgebra
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Tests for the Taft Hopf algebras

* The monomials `xⁱ gʲ` with `i, j < n` are a basis of the Taft algebra, so its dimension is `n²`.
* For `n ≥ 2` the antipode has order `2 n`, and the Taft Hopf algebra is neither commutative nor
  cocommutative nor unimodular.
* Its characters correspond to the `n`-th roots of unity, and its left and right integrals are the
  multiples of the two elements of the definition.
* For `n = 2` it is Sweedler's Hopf algebra of dimension four.
-/

namespace Published.TaftSanity

open Taft TensorProduct

universe u

variable {k : Type u} [Field k] {ζ : k} {n : ℕ}

/-! ### The monomial basis -/

section basis

/-- The operator that shifts a vector with `n` entries by one place. -/
noncomputable def shift (k : Type u) [Field k] (n : ℕ) : Module.End k (Fin n → k) where
  toFun v i := if h : 0 < (i : ℕ) then v ⟨i - 1, by omega⟩ else 0
  map_add' v w := by ext i; by_cases h : 0 < (i : ℕ) <;> simp [h]
  map_smul' c v := by ext i; by_cases h : 0 < (i : ℕ) <;> simp [h]

/-- The powers of the shift. -/
theorem shift_pow_apply (m : ℕ) (v : Fin n → k) (i : Fin n) :
    (shift k n ^ m) v i = if h : m ≤ i then v ⟨i - m, by omega⟩ else 0 := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (if h : 0 < (i : ℕ) then (shift k n ^ m) v ⟨i - 1, _⟩ else 0) = _
    by_cases h : 0 < (i : ℕ)
    · rw [dif_pos h, ih]
      by_cases h' : m + 1 ≤ i
      · rw [dif_pos h', dif_pos (by simp; omega)]
        congr 2
        simp; omega
      · rw [dif_neg h', dif_neg (by simp; omega)]
    · rw [dif_neg h, dif_neg (by omega)]

/-- The operator that multiplies the `i`-th entry by `c ζⁱ`. -/
noncomputable def scale (c ζ : k) (n : ℕ) : Module.End k (Fin n → k) :=
  LinearMap.pi fun i => (c * ζ ^ (i : ℕ)) • LinearMap.proj i

/-- The powers of the scaling operator. -/
theorem scale_pow_apply (c ζ : k) (m : ℕ) (v : Fin n → k) (i : Fin n) :
    (scale c ζ n ^ m) v i = (c * ζ ^ (i : ℕ)) ^ m * v i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (c * ζ ^ (i : ℕ)) * (scale c ζ n ^ m) v i = _
    rw [ih]; ring

/-- The representation of the Taft algebra on `kⁿ` in which `x` is the shift and the first basis
vector is an eigenvector of `g` with eigenvalue `c`. -/
noncomputable def rep (hζ : ζ ^ n = 1) (c : k) (hc : c ^ n = 1) :
    TaftAlgebra k ζ n →ₐ[k] Module.End k (Fin n → k) :=
  lift (scale c ζ n) (shift k n)
    (by
      ext v i
      rw [LinearMap.comp_apply, scale_pow_apply, mul_pow, hc, ← pow_mul, mul_comm _ n, pow_mul, hζ]
      simp)
    (by
      ext v i
      rw [LinearMap.comp_apply, shift_pow_apply, dif_neg (by omega)]
      simp)
    (by
      refine LinearMap.ext fun v => funext fun i => ?_
      change c * ζ ^ (i : ℕ) * (if h : 0 < (i : ℕ) then v ⟨i - 1, _⟩ else 0) =
        ζ * (if h : 0 < (i : ℕ) then c * ζ ^ ((i : ℕ) - 1) * v ⟨i - 1, _⟩ else 0)
      by_cases h : 0 < (i : ℕ)
      · rw [dif_pos h, dif_pos h]
        have e : ζ ^ (i : ℕ) = ζ * ζ ^ ((i : ℕ) - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel h]
        rw [e]
        ring
      · rw [dif_neg h, dif_neg h]; simp)

/-- On the first basis vector `xⁱ gʲ` takes the value `cʲ` times the `i`-th basis vector. -/
theorem rep_single [NeZero n] (hζ : ζ ^ n = 1) (c : k) (hc : c ^ n = 1) (i j : ℕ) (l : Fin n) :
    rep hζ c hc (x ζ n ^ i * g ζ n ^ j) (Pi.single 0 1) l = if (l : ℕ) = i then c ^ j else 0 := by
  have h : (scale c ζ n ^ j) (Pi.single 0 1) = c ^ j • Pi.single 0 1 := by
    ext m
    rw [scale_pow_apply]
    by_cases hm : m = 0
    · simp [hm]
    · simp [hm]
  rw [map_mul, map_pow, map_pow, rep, lift_g, lift_x, Module.End.mul_apply, h, map_smul,
    Pi.smul_apply, shift_pow_apply]
  by_cases hl : (l : ℕ) = i
  · have : (⟨l - i, by omega⟩ : Fin n) = 0 := Fin.ext (by simp [hl])
    rw [if_pos hl, dif_pos hl.ge, this, Pi.single_eq_same, smul_eq_mul, mul_one]
  · by_cases h' : i ≤ l
    · have : (⟨l - i, by omega⟩ : Fin n) ≠ 0 := by
        intro h0
        have := congrArg Fin.val h0
        simp at this
        omega
      simp [hl, h', this]
    · simp [hl, h']

/-- The monomials `xⁱ gʲ` with `i, j < n` are linearly independent. -/
theorem linearIndependent_monomial [NeZero n] (hζ : IsPrimitiveRoot ζ n) :
    LinearIndependent k fun p : Fin n × Fin n => x ζ n ^ (p.1 : ℕ) * g ζ n ^ (p.2 : ℕ) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha p
  have h1 (m : Fin n) : ((ζ ^ (m : ℕ)) ^ n : k) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have h2 (l m : Fin n) : ∑ j : Fin n, (ζ ^ (m : ℕ)) ^ (j : ℕ) * a (l, j) = 0 := by
    have := congrArg (fun b => rep hζ.pow_eq_one (ζ ^ (m : ℕ)) (h1 m) b (Pi.single 0 1) l) ha
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
      Pi.smul_apply, rep_single, Fintype.sum_prod_type, map_zero, LinearMap.zero_apply,
      Pi.zero_apply] at this
    rw [Finset.sum_eq_single l (fun i _ hi => by simp [Fin.val_inj, hi.symm]) (by simp)] at this
    simpa [mul_comm] using this
  have h3 : Function.Injective fun m : Fin n => ζ ^ (m : ℕ) := fun i j hij =>
    Fin.ext (hζ.pow_inj i.2 j.2 hij)
  exact congrFun (Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero h3 (h2 p.1)) p.2

/-- The monomials `xⁱ gʲ` with `i, j < n` span the Taft algebra. -/
theorem span_monomial [NeZero n] : ⊤ ≤ Submodule.span k
    (Set.range fun p : Fin n × Fin n => x ζ n ^ (p.1 : ℕ) * g ζ n ^ (p.2 : ℕ)) := by
  set S := Submodule.span k
    (Set.range fun p : Fin n × Fin n => x ζ n ^ (p.1 : ℕ) * g ζ n ^ (p.2 : ℕ))
  have h1 (i j : ℕ) : x ζ n ^ i * g ζ n ^ j ∈ S := by
    rw [pow_eq_pow_mod j (g_pow ζ n)]
    rcases Nat.lt_or_ge i n with hi | hi
    · exact Submodule.subset_span ⟨(⟨i, hi⟩, ⟨j % n, Nat.mod_lt _ (NeZero.pos n)⟩), rfl⟩
    · rw [pow_eq_zero_of_le hi (x_pow ζ n), zero_mul]
      exact zero_mem _
  have h2 (a : TaftAlgebra k ζ n) : ∀ b ∈ S, a * b ∈ S := by
    induction a using induction_on with
    | algebraMap c => exact fun b hb => by simpa [Algebra.smul_def] using S.smul_mem c hb
    | g =>
      intro b hb
      induction hb using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨p, rfl⟩ := hb
        rw [← mul_assoc, QOscillator.mul_pow_of_mul_eq_smul (g_mul_x ζ n), smul_mul_assoc, mul_assoc,
          ← pow_succ']
        exact S.smul_mem _ (h1 _ _)
      | zero => simp
      | add a b _ _ ha hb => rw [mul_add]; exact S.add_mem ha hb
      | smul c b _ hb => rw [mul_smul_comm]; exact S.smul_mem _ hb
    | x =>
      intro b hb
      induction hb using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨p, rfl⟩ := hb
        rw [← mul_assoc, ← pow_succ']
        exact h1 _ _
      | zero => simp
      | add a b _ _ ha hb => rw [mul_add]; exact S.add_mem ha hb
      | smul c b _ hb => rw [mul_smul_comm]; exact S.smul_mem _ hb
    | add a b ha hb => exact fun c hc => by rw [add_mul]; exact S.add_mem (ha c hc) (hb c hc)
    | mul a b ha hb => exact fun c hc => by rw [mul_assoc]; exact ha _ (hb c hc)
  intro a _
  simpa using h2 a 1 (by simpa using h1 0 0)

/-- The basis of the Taft algebra that consists of the monomials `xⁱ gʲ` with `i, j < n`. -/
noncomputable def monomialBasis [NeZero n] (hζ : IsPrimitiveRoot ζ n) :
    Module.Basis (Fin n × Fin n) k (TaftAlgebra k ζ n) :=
  .mk (linearIndependent_monomial hζ) span_monomial

/-- The Taft algebra has dimension `n²`. -/
theorem finrank_taftHopfAlgebra [NeZero n] (hζ : IsPrimitiveRoot ζ n) :
    Module.finrank k (taftHopfAlgebra hζ) = n ^ 2 := by
  refine (Module.finrank_eq_card_basis (monomialBasis hζ)).trans ?_
  simp [pow_two]

/-- The powers `x^i` with `i < n` are not zero. -/
theorem x_pow_ne_zero [NeZero n] (hζ : IsPrimitiveRoot ζ n) {i : ℕ} (hi : i < n) :
    x ζ n ^ i ≠ 0 := by
  simpa using (linearIndependent_monomial hζ).ne_zero (⟨i, hi⟩, 0)

end basis

/-! ### The Hopf structure -/

section structure_

variable [NeZero n] (hζ : IsPrimitiveRoot ζ n)

/-- The element `g` is group-like. -/
theorem comul_g_eq :
    Coalgebra.comul (R := k) (A := taftHopfAlgebra hζ) (g ζ n) = g ζ n ⊗ₜ g ζ n :=
  Taft.comul_g hζ

/-- The element `x` is skew-primitive. -/
theorem comul_x_eq : Coalgebra.comul (R := k) (A := taftHopfAlgebra hζ) (x ζ n) =
    (x ζ n ⊗ₜ 1 + g ζ n ⊗ₜ x ζ n : TaftAlgebra k ζ n ⊗[k] TaftAlgebra k ζ n) :=
  Taft.comul_x hζ

variable (ζ n) in
/-- The algebra map that fixes `g` and multiplies `x` by `ζ⁻¹`. -/
noncomputable def rotation : TaftAlgebra k ζ n →ₐ[k] TaftAlgebra k ζ n :=
  lift (g ζ n) (ζ⁻¹ • x ζ n) (g_pow ζ n) (by rw [smul_pow, x_pow, smul_zero])
    (by rw [mul_smul_comm, g_mul_x, smul_mul_assoc, smul_comm])

omit hζ in
/-- The inverse of `g` is its power `gⁿ⁻¹`, and conversely. -/
theorem g_pow_pow : (g ζ n ^ (n - 1)) ^ (n - 1) = g ζ n := by
  calc (g ζ n ^ (n - 1)) ^ (n - 1)
      = (g ζ n ^ (n - 1)) ^ (n - 1) * (g ζ n ^ (n - 1) * g ζ n) := by rw [g_pow_mul_g, mul_one]
    _ = g ζ n := by
        rw [← mul_assoc, ← pow_succ, Nat.sub_one_add_one (NeZero.ne n), ← pow_mul, mul_comm,
          pow_mul, g_pow, one_pow, one_mul]

/-- The square of the antipode fixes `g` and multiplies `x` by `ζ⁻¹`. -/
theorem antipode_antipode (a : TaftAlgebra k ζ n) :
    HopfAlgebra.antipode k (A := taftHopfAlgebra hζ)
      (HopfAlgebra.antipode k (A := taftHopfAlgebra hζ) a) = rotation ζ n a := by
  change (antipode (antipode a).unop).unop = rotation ζ n a
  induction a using induction_on with
  | algebraMap c => simp
  | g => simp [rotation, g_pow_pow]
  | x =>
    have h0 : ζ ≠ 0 := hζ.ne_zero (NeZero.ne n)
    have h1 : x ζ n * g ζ n = ζ⁻¹ • (g ζ n * x ζ n) := by
      rw [g_mul_x, smul_smul, inv_mul_cancel₀ h0, one_smul]
    have h2 : -(-(g ζ n ^ (n - 1) * x ζ n) * g ζ n) = ζ⁻¹ • x ζ n := by
      rw [neg_mul (g ζ n ^ (n - 1) * x ζ n), neg_neg, mul_assoc, h1, mul_smul_comm, ← mul_assoc,
        g_pow_mul_g, one_mul]
    simpa [rotation, g_pow_pow] using h2
  | add a b ha hb => simp [ha, hb]
  | mul a b ha hb => simp [ha, hb]

/-- The powers of the square of the antipode. -/
theorem antipode_sq_pow (m : ℕ) : ((HopfAlgebra.antipode k (A := taftHopfAlgebra hζ)) ^ (2 * m) :
    Module.End k (taftHopfAlgebra hζ)) = (rotation ζ n ^ m).toLinearMap := by
  induction m with
  | zero => rfl
  | succ m ih =>
    refine LinearMap.ext fun a => ?_
    rw [mul_add, mul_one, pow_add, ih, pow_two]
    exact congrArg (rotation ζ n ^ m) (antipode_antipode hζ a)

omit [NeZero n] hζ in
/-- The powers of the algebra map `rotation` on `x`. -/
theorem rotation_pow_x (m : ℕ) : (rotation ζ n ^ m) (x ζ n) = (ζ⁻¹) ^ m • x ζ n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have : rotation ζ n (x ζ n) = ζ⁻¹ • x ζ n := lift_x ..
    rw [pow_succ, AlgHom.mul_apply, this, map_smul, ih, smul_smul, pow_succ']

omit [NeZero n] hζ in
/-- The powers of the algebra map `rotation` on `g`. -/
theorem rotation_pow_g (m : ℕ) : (rotation ζ n ^ m) (g ζ n) = g ζ n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have : rotation ζ n (g ζ n) = g ζ n := lift_g ..
    rw [pow_succ, AlgHom.mul_apply, this, ih]

include hζ in
/-- For `n ≥ 2` the generators do not commute. -/
theorem g_mul_x_ne (hn : 1 < n) : g ζ n * x ζ n ≠ x ζ n * g ζ n := by
  intro h
  have h0 : x ζ n ≠ 0 := by simpa using x_pow_ne_zero hζ hn
  have h1 : x ζ n * g ζ n ≠ 0 := fun h1 => h0 <| by
    rw [← mul_one (x ζ n), ← g_mul_g_pow, ← mul_assoc, h1, zero_mul]
  exact hζ.ne_one hn (smul_left_injective k h1 (by simp [← g_mul_x, h]))

/-- Taft's theorem: for `n ≥ 2` the antipode has order `2 n`. -/
theorem antipode_pow_eq_one_iff (hn : 1 < n) (m : ℕ) :
    ((HopfAlgebra.antipode k (A := taftHopfAlgebra hζ)) ^ m :
      Module.End k (taftHopfAlgebra hζ)) = 1 ↔ 2 * n ∣ m := by
  have h0 : x ζ n ≠ 0 := by simpa using x_pow_ne_zero hζ hn
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [antipode_sq_pow, Nat.mul_dvd_mul_iff_left two_pos, ← hζ.inv.pow_eq_one_iff_dvd]
    constructor
    · intro h
      have h1 : ζ⁻¹ ^ t • x ζ n = x ζ n :=
        (rotation_pow_x t).symm.trans (LinearMap.congr_fun h (x ζ n))
      exact smul_left_injective k h0 (by simpa using h1)
    · intro h
      have h1 : rotation ζ n ^ t = 1 :=
        algHom_ext (rotation_pow_g t) (by rw [rotation_pow_x, h, one_smul]; rfl)
      rw [h1]
      rfl
  · refine iff_of_false (fun h => g_mul_x_ne hζ hn ?_) fun h => by
      have := (dvd_mul_right 2 n).trans h
      omega
    rw [pow_succ', antipode_sq_pow] at h
    have h1 (a : TaftAlgebra k ζ n) : (antipode ((rotation ζ n ^ t) a)).unop = a :=
      LinearMap.congr_fun h a
    rw [← h1 (g ζ n * x ζ n), map_mul, map_mul, MulOpposite.unop_mul, h1, h1]

/-- For `n ≥ 2` the Taft Hopf algebra is not cocommutative. -/
theorem not_isCocomm (hn : 1 < n) : ¬ Coalgebra.IsCocomm k (taftHopfAlgebra hζ) := by
  intro h
  have h1 := LinearMap.congr_fun h.comm_comp_comul (x ζ n)
  have h2 : TensorProduct.comm k _ _ (Taft.comul hζ (x ζ n)) = Taft.comul hζ (x ζ n) := h1
  have h3 := congrArg (fun t => LinearMap.mul' k k (TensorProduct.map
    ((monomialBasis hζ).coord (⟨1, hn⟩, 0)) (character ζ hζ.pow_eq_one).toLinearMap t)) h2
  have h4 : (monomialBasis hζ).coord (⟨1, hn⟩, 0) (x ζ n) = 1 := by
    have : monomialBasis hζ (⟨1, hn⟩, 0) = x ζ n := by simp [monomialBasis]
    rw [← this]
    simp
  have h5 : character ζ hζ.pow_eq_one (g ζ n) = ζ := lift_g ..
  have h6 : character ζ hζ.pow_eq_one (x ζ n) = 0 := lift_x ..
  simp [h4, h5, h6] at h3
  exact hζ.ne_one hn h3

end structure_

/-! ### Characters -/

section character

variable [NeZero n]

/-- The character on the generators. -/
theorem character_apply (c : k) (hc : c ^ n = 1) :
    character c hc (g ζ n) = c ∧ character c hc (x ζ n) = 0 :=
  ⟨lift_g .., lift_x ..⟩

/-- Every algebra map from the Taft algebra to the field is the character of a unique root of
unity. -/
theorem existsUnique_character (χ : TaftAlgebra k ζ n →ₐ[k] k) :
    ∃! c : k, ∃ hc : c ^ n = 1, χ = character c hc := by
  have h1 : χ (g ζ n) ^ n = 1 := by rw [← map_pow, g_pow, map_one]
  have h2 : χ (x ζ n) = 0 := eq_zero_of_pow_eq_zero (n := n) (by rw [← map_pow, x_pow, map_zero])
  refine ⟨χ (g ζ n), ⟨h1, algHom_ext ?_ ?_⟩, ?_⟩
  · rw [(character_apply _ h1).1]
  · rw [(character_apply _ h1).2, h2]
  · rintro c ⟨hc, rfl⟩
    rw [(character_apply _ hc).1]

/-- The character of the root of unity `1` is the counit. -/
theorem character_one (hζ : IsPrimitiveRoot ζ n) :
    character 1 (one_pow n) = Bialgebra.counitAlgHom k (taftHopfAlgebra hζ) :=
  rfl

end character

/-! ### Integrals -/

section integral

variable [NeZero n] (hζ : IsPrimitiveRoot ζ n)

omit [NeZero n] in
/-- The Taft algebra is generated by `g` and `x`. -/
theorem adjoin_eq_top : Algebra.adjoin k {g ζ n, x ζ n} = ⊤ := by
  refine eq_top_iff.2 fun a _ => ?_
  induction a using induction_on with
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | g => exact Algebra.subset_adjoin (by simp)
  | x => exact Algebra.subset_adjoin (by simp)
  | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
  | mul a b ha hb => exact mul_mem (ha trivial) (hb trivial)

/-- The element `leftIntegral` is a left integral. -/
theorem isLeftIntegral_leftIntegral :
    Hopf.IsLeftIntegral k (A := taftHopfAlgebra hζ) (leftIntegral ζ n) :=
  Checks.TaftIntegral.isLeftIntegral (ζ := Units.mk0 ζ (hζ.ne_zero (NeZero.ne n)))
    (A := taftHopfAlgebra hζ) adjoin_eq_top (NeZero.pos n) (g_pow ζ n) (x_pow ζ n) (g_mul_x ζ n)
    Taft.counit_g Taft.counit_x

/-- The element `rightIntegral` is a right integral. -/
theorem isRightIntegral_rightIntegral :
    Hopf.IsRightIntegral k (A := taftHopfAlgebra hζ) (rightIntegral ζ n) :=
  Checks.TaftIntegral.isRightIntegral (ζ := Units.mk0 ζ (hζ.ne_zero (NeZero.ne n)))
    (A := taftHopfAlgebra hζ) adjoin_eq_top (NeZero.pos n) (g_pow ζ n) (x_pow ζ n) (g_mul_x ζ n)
    Taft.counit_g Taft.counit_x

/-- The Taft Hopf algebra is finite-dimensional. -/
theorem finite_taftHopfAlgebra : Module.Finite k (taftHopfAlgebra hζ) :=
  Module.Finite.of_basis (monomialBasis hζ)

/-- The monomials `xⁿ⁻¹ gʲ` with `j < n` are linearly independent. -/
theorem linearIndependent_top (hζ : IsPrimitiveRoot ζ n) :
    LinearIndependent k fun i : Fin n => x ζ n ^ (n - 1) * g ζ n ^ (i : ℕ) :=
  (linearIndependent_monomial hζ).comp
    (fun i : Fin n => (⟨n - 1, Nat.sub_one_lt (NeZero.ne n)⟩, i)) fun _ _ h => (Prod.ext_iff.1 h).2

include hζ in
/-- For `n ≥ 2` the two integrals are not proportional. -/
theorem leftIntegral_ne_smul_rightIntegral (hn : 1 < n) (c : k) :
    leftIntegral ζ n ≠ c • rightIntegral ζ n := by
  refine Checks.TaftIntegral.ne_smul (ζ := Units.mk0 ζ (hζ.ne_zero (NeZero.ne n)))
    (A := taftHopfAlgebra hζ) hn (g_mul_x ζ n) ?_ (linearIndependent_top hζ) c
  rw [Ne, Units.ext_iff]
  exact hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)

include hζ in
/-- The right integral is not zero. -/
theorem rightIntegral_ne_zero : rightIntegral ζ n ≠ 0 := by
  intro h
  rw [rightIntegral, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
    (fun i => x ζ n ^ (n - 1) * g ζ n ^ i)] at h
  have h1 := Fintype.linearIndependent_iff.1 (linearIndependent_top hζ) (fun _ => (1 : k))
    (by simpa using h) 0
  exact one_ne_zero h1

/-- For `n ≥ 2` the left integrals are the multiples of `leftIntegral`. -/
theorem isLeftIntegral_iff (hn : 1 < n) (Λ : TaftAlgebra k ζ n) :
    Hopf.IsLeftIntegral k (A := taftHopfAlgebra hζ) Λ ↔ ∃ c : k, Λ = c • leftIntegral ζ n := by
  have := finite_taftHopfAlgebra hζ
  refine ⟨fun h => (isLeftIntegral_leftIntegral hζ).exists_eq_smul (fun h0 =>
    leftIntegral_ne_smul_rightIntegral hζ hn 0 (h0.trans (zero_smul k _).symm)) h, ?_⟩
  rintro ⟨c, rfl⟩
  exact (isLeftIntegral_leftIntegral hζ).smul c

/-- The right integrals are the multiples of `rightIntegral`. -/
theorem isRightIntegral_iff (Λ : TaftAlgebra k ζ n) :
    Hopf.IsRightIntegral k (A := taftHopfAlgebra hζ) Λ ↔ ∃ c : k, Λ = c • rightIntegral ζ n := by
  have := finite_taftHopfAlgebra hζ
  refine ⟨(isRightIntegral_rightIntegral hζ).exists_eq_smul (rightIntegral_ne_zero hζ), ?_⟩
  rintro ⟨c, rfl⟩
  exact (isRightIntegral_rightIntegral hζ).smul c

/-- For `n ≥ 2` the Taft Hopf algebra is not unimodular. -/
theorem not_isUnimodular (hn : 1 < n) : ¬ Hopf.IsUnimodular k (taftHopfAlgebra hζ) := by
  intro h
  obtain ⟨c, hc⟩ := (isRightIntegral_iff hζ _).1 ((h _).1 (isLeftIntegral_leftIntegral hζ))
  exact leftIntegral_ne_smul_rightIntegral hζ hn c hc

end integral

/-! ### The case `n = 2` -/

section sweedler

open Hopf

variable (hζ : IsPrimitiveRoot (-1 : k) 2)

variable (k) in
/-- The algebra map from the Taft algebra of `-1` to Sweedler's algebra that sends `x` to `g x`. -/
noncomputable def toSweedler : TaftAlgebra k (-1) 2 →ₐ[k] Sweedler k :=
  lift Sweedler.g Sweedler.gx (by ext <;> simp [pow_two]) (by ext <;> simp [pow_two])
    (by ext <;> simp)

/-- For `n = 2` the Taft Hopf algebra is Sweedler's Hopf algebra of dimension four. -/
theorem nonempty_sweedler : Nonempty (taftHopfAlgebra hζ ≃ₐc[k] Sweedler k) := by
  have hg : toSweedler k (g (-1) 2) = Sweedler.g := lift_g ..
  have hx : toSweedler k (x (-1) 2) = Sweedler.gx := lift_x ..
  let f : taftHopfAlgebra hζ →ₐc[k] Sweedler k :=
    BialgHom.ofAlgHom (A := taftHopfAlgebra hζ) (toSweedler k)
      (algHom_ext (by
        change Coalgebra.counit (R := k) (toSweedler k (g (-1) 2)) = Taft.counit (g (-1) 2)
        rw [hg, Taft.counit_g]; simp) (by
        change Coalgebra.counit (R := k) (toSweedler k (x (-1) 2)) = Taft.counit (x (-1) 2)
        rw [hx, Taft.counit_x]; simp))
      (algHom_ext (by
        change Algebra.TensorProduct.map (toSweedler k) (toSweedler k) (Taft.comul hζ (g (-1) 2)) =
          Coalgebra.comul (R := k) (toSweedler k (g (-1) 2))
        rw [hg, Taft.comul_g]; simp [hg]) (by
        change Algebra.TensorProduct.map (toSweedler k) (toSweedler k) (Taft.comul hζ (x (-1) 2)) =
          Coalgebra.comul (R := k) (toSweedler k (x (-1) 2))
        rw [hx, Taft.comul_x]; simp [hg, hx]))
  have hs : Function.Surjective (toSweedler k) := fun a =>
    ⟨a.coeffOne • 1 + a.coeffG • g (-1) 2 + a.coeffX • (g (-1) 2 * x (-1) 2) +
      a.coeffGX • x (-1) 2, by
        simp only [map_add, map_smul, map_mul, map_one, hg, hx]
        ext <;> simp⟩
  have hd : Module.finrank k (taftHopfAlgebra hζ) = Module.finrank k (Sweedler k) := by
    rw [finrank_taftHopfAlgebra, Module.finrank_eq_card_basis Sweedler.basis]
    simp
  have := finite_taftHopfAlgebra hζ
  exact ⟨.ofBijective f ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (f : taftHopfAlgebra hζ →ₗ[k] Sweedler k)) hd).2 hs, hs⟩⟩

end sweedler

end Published.TaftSanity
