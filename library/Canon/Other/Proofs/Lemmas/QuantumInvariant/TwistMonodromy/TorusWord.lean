import Canon.Other.Proofs.Lemmas.QuantumInvariant.TwistMonodromy.InfiniteOrder
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TwistMonodromy.TorusBlock
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Twist words of infinite order on pairs of the punctured torus

On the block of the colour five below the parameter the square of each twist is conjugation by a
matrix, and in one basis these matrices are, up to scalars, the monodromies of the first twist and
of the inverse of the second one at the parameter `-A²`. So a word in the squares of the twists
whose monodromy is not parabolic has no power that fixes both elements of a pair with such a
block, once the order of `A` is large.

## Main results

* `Canon.TwistMonodromy.exists_forall_turn_iterate_ne_of_block`: no power of the word
  `turnFirst^[2 * k] ∘ turnSecond^[2 * k]`, or of the one in the other order, fixes a pair with
  a block;
* `Canon.TwistMonodromy.exists_forall_turn_iterate_ne`: nor one that satisfies the relations of
  the punctured torus and has an eigenvector of the colour `(r - 5) / 2`.
-/

noncomputable section

open Matrix Function

namespace Canon.TwistMonodromy

section Equivariance

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {A : ℂˣ}

/-- Two pairs are intertwined by a linear map from the plane. -/
def Intertwines (f : (Fin 2 → ℂ) →ₗ[ℂ] V) (p : Module.End ℂ V × Module.End ℂ V)
    (P : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  p.1 ∘ₗ f = f ∘ₗ toLin' P.1 ∧ p.2 ∘ₗ f = f ∘ₗ toLin' P.2

theorem torusBracket_comp {f : (Fin 2 → ℂ) →ₗ[ℂ] V} {a b : Module.End ℂ V}
    {M N : Matrix (Fin 2) (Fin 2) ℂ} (ha : a ∘ₗ f = f ∘ₗ toLin' M) (hb : b ∘ₗ f = f ∘ₗ toLin' N) :
    torusBracket A a b ∘ₗ f = f ∘ₗ toLin' (torusBracket A M N) := by
  have ha' := LinearMap.congr_fun ha
  have hb' := LinearMap.congr_fun hb
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply] at ha' hb'
  simp only [torusBracket, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    Module.End.mul_apply, ha', hb', map_smul, map_sub, toLin'_mul]

theorem Intertwines.turnFirst {f : (Fin 2 → ℂ) →ₗ[ℂ] V} {p : Module.End ℂ V × Module.End ℂ V}
    {P : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ} (h : Intertwines f p P) :
    Intertwines f (turnFirst A p) (turnFirst A P) :=
  ⟨h.1, torusBracket_comp h.1 h.2⟩

theorem Intertwines.turnSecond {f : (Fin 2 → ℂ) →ₗ[ℂ] V} {p : Module.End ℂ V × Module.End ℂ V}
    {P : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ} (h : Intertwines f p P) :
    Intertwines f (turnSecond A p) (turnSecond A P) :=
  ⟨torusBracket_comp h.1 h.2, h.2⟩

variable {B : Type*} [Ring B] [Algebra ℂ B]

/-- A pair conjugated by a unit. -/
def conjPair (g : Bˣ) (p : B × B) : B × B := (↑g * p.1 * ↑g⁻¹, ↑g * p.2 * ↑g⁻¹)

omit [Algebra ℂ B] in
theorem conjPair_one (p : B × B) : conjPair 1 p = p := by simp [conjPair]

omit [Algebra ℂ B] in
theorem conjPair_mul (g h : Bˣ) (p : B × B) : conjPair (g * h) p = conjPair g (conjPair h p) := by
  simp [conjPair, mul_assoc]

theorem torusBracket_conj (g : Bˣ) (a b : B) :
    torusBracket A (↑g * a * ↑g⁻¹) (↑g * b * ↑g⁻¹) = ↑g * torusBracket A a b * ↑g⁻¹ := by
  simp only [torusBracket, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_assoc,
    Units.inv_mul_cancel_left]

theorem turnFirst_conjPair (g : Bˣ) (p : B × B) :
    TwistMonodromy.turnFirst A (conjPair g p) = conjPair g (TwistMonodromy.turnFirst A p) := by
  simp [TwistMonodromy.turnFirst, conjPair, torusBracket_conj]

theorem turnSecond_conjPair (g : Bˣ) (p : B × B) :
    TwistMonodromy.turnSecond A (conjPair g p) = conjPair g (TwistMonodromy.turnSecond A p) := by
  simp [TwistMonodromy.turnSecond, conjPair, torusBracket_conj]

omit [Algebra ℂ B] in
/-- A map that commutes with conjugation is iterated by powers of its value at a pair. -/
theorem iterate_eq_conjPair {F : B × B → B × B} (hF : ∀ g p, F (conjPair g p) = conjPair g (F p))
    {g : Bˣ} {P : B × B} (h : F P = conjPair g P) (n : ℕ) : F^[n] P = conjPair (g ^ n) P := by
  induction n with
  | zero => simp [conjPair_one]
  | succ n ih => rw [iterate_succ_apply', ih, hF, h, ← conjPair_mul, ← pow_succ]

omit [Algebra ℂ B] in
theorem iterate_conjPair {F : B × B → B × B} (hF : ∀ g p, F (conjPair g p) = conjPair g (F p))
    (n : ℕ) (g : Bˣ) (p : B × B) : F^[n] (conjPair g p) = conjPair g (F^[n] p) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, hF, iterate_succ_apply']

end Equivariance

variable {A : ℂˣ} {ε : ℂ}

/-- The pair on the block. -/
def blockPair (A : ℂˣ) (ε : ℂ) : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ :=
  (blockFirst A, blockSecond A ε)

/-- The basis in which the squares of the twists are the monodromies at `-A²`. -/
def blockBasis (A : ℂˣ) (ε : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(ε * ((A : ℂ) ^ 3 + (↑A⁻¹ : ℂ) ^ 3)), 1; 0, 1 - (A : ℂ) ^ 4]

theorem det_blockBasis_ne_zero (hε : ε = 1 ∨ ε = -1) (h4 : (A : ℂ) ^ 4 ≠ 1)
    (h12 : (A : ℂ) ^ 12 ≠ 1) : (blockBasis A ε).det ≠ 0 := by
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have h3 : (A : ℂ) ^ 3 + (↑A⁻¹ : ℂ) ^ 3 ≠ 0 := fun h => h12 <| by
    rw [Units.val_inv_eq_inv_val] at h
    field_simp at h
    linear_combination ((A : ℂ) ^ 6 - 1) * h
  simp [blockBasis, det_fin_two, hε0, h3, sub_eq_zero, h4.symm, -Units.val_inv_eq_inv_val]

theorem sub_inv_sq_ne_zero (h4 : (A : ℂ) ^ 4 ≠ 1) : (A : ℂ) ^ 2 - (↑A⁻¹ : ℂ) ^ 2 ≠ 0 :=
  fun h => h4 <| by
    rw [Units.val_inv_eq_inv_val] at h
    field_simp at h
    linear_combination h

/-- The bracket on the block. -/
theorem torusBracket_block (h4 : (A : ℂ) ^ 4 ≠ 1) :
    torusBracket A (blockFirst A) (blockSecond A ε) =
      !![0, (A : ℂ) ^ 2;
        blockSecond A ε 1 0 * (↑A⁻¹ : ℂ) ^ 2, blockSecond A ε 1 1] := by
  have hd := sub_inv_sq_ne_zero h4
  rw [torusBracket, inv_smul_eq_iff₀ hd]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockFirst, blockSecond, -Units.val_inv_eq_inv_val] <;>
    simp only [Units.val_inv_eq_inv_val] <;> field_simp <;> ring

/-- Twice the first turn is conjugation by the diagonal of the monodromy of the first twist. -/
theorem torusBracket_block_first (h4 : (A : ℂ) ^ 4 ≠ 1) :
    torusBracket A (blockFirst A) (torusBracket A (blockFirst A) (blockSecond A ε)) *
        !![(A : ℂ) ^ 4, 0; 0, 1] = !![(A : ℂ) ^ 4, 0; 0, 1] * blockSecond A ε := by
  have hd := sub_inv_sq_ne_zero h4
  rw [torusBracket_block h4, torusBracket, smul_mul_assoc, inv_smul_eq_iff₀ hd]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockFirst, blockSecond, mul_apply, Fin.sum_univ_two,
      -Units.val_inv_eq_inv_val] <;>
    simp only [Units.val_inv_eq_inv_val] <;> field_simp <;> ring

/-- A multiple of the monodromy of the second twist, in the basis of the block. -/
def blockTwistSecond (A : ℂˣ) (ε : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(1 + (A : ℂ) ^ 4), ε * (A : ℂ) ^ 3;
    ε * (A : ℂ) ^ 3 * blockSecond A ε 1 0,
    ε * (A : ℂ) ^ 3 * blockSecond A ε 1 1 - (1 + (A : ℂ) ^ 4)]

/-- Twice the second turn is conjugation by the inverse of that matrix. -/
theorem torusBracket_block_second (hε : ε = 1 ∨ ε = -1) (h4 : (A : ℂ) ^ 4 ≠ 1) :
    blockTwistSecond A ε *
        torusBracket A (torusBracket A (blockFirst A) (blockSecond A ε)) (blockSecond A ε) =
      blockFirst A * blockTwistSecond A ε := by
  have hd := sub_inv_sq_ne_zero h4
  rw [torusBracket_block h4, torusBracket, mul_smul_comm, inv_smul_eq_iff₀ hd]
  rcases hε with rfl | rfl <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [blockTwistSecond, blockFirst, blockSecond, mul_apply, Fin.sum_univ_two,
      -Units.val_inv_eq_inv_val] <;>
    simp only [Units.val_inv_eq_inv_val] <;> field_simp <;> ring

theorem horizontal_mul_blockBasis {p : ℂˣ} (hp : (p : ℂ) = -(A : ℂ) ^ 2) :
    (horizontal p : Matrix (Fin 2) (Fin 2) ℂ) * blockBasis A ε =
      blockBasis A ε * !![(A : ℂ) ^ 4, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [horizontal, blockBasis, hp, mul_apply, Fin.sum_univ_two,
      -Units.val_inv_eq_inv_val] <;> ring

theorem vertical_mul_blockBasis {p : ℂˣ} (hp : (p : ℂ) = -(A : ℂ) ^ 2) (hε : ε = 1 ∨ ε = -1) :
    ((A : ℂ) ^ 2 - 1) • ((vertical p : Matrix (Fin 2) (Fin 2) ℂ) * blockBasis A ε) =
      blockBasis A ε * blockTwistSecond A ε := by
  rcases hε with rfl | rfl <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [vertical, blockTwistSecond, blockBasis, blockSecond, hp, mul_apply, Fin.sum_univ_two,
      -Units.val_inv_eq_inv_val] <;>
    simp only [Units.val_inv_eq_inv_val] <;> field_simp <;> ring

/-- The powers of the first twist times inverse powers of the second are not parabolic. -/
theorem not_isParabolic_pow_mul_inv_pow {k : ℕ} (hk : k ≠ 0) :
    ¬ IsParabolic ((FreeGroup.of false) ^ k * ((FreeGroup.of true) ^ k)⁻¹) := fun h => by
  have := abs_trace_eq_two h
  rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_neg, map_mul, map_zpow, map_zpow,
    show integral (FreeGroup.of false) = horizontal (-1) from monodromy_of_false _,
    show integral (FreeGroup.of true) = vertical (-1) from monodromy_of_true _,
    Units.val_mul, coe_horizontal_zpow, coe_vertical_zpow] at this
  simp [trace_fin_two] at this
  have h1 : (1 : ℤ) ≤ k := by omega
  rw [abs_of_nonneg (by positivity)] at this
  nlinarith

/-- A matrix commuting with both matrices of the block is scalar. -/
theorem exists_smul_one_of_commute (hne : (A : ℂ) ^ 3 + (↑A⁻¹ : ℂ) ^ 3 ≠ (A : ℂ) + ↑A⁻¹)
    {M : Matrix (Fin 2) (Fin 2) ℂ} (ha : M * blockFirst A = blockFirst A * M)
    (hb : M * blockSecond A ε = blockSecond A ε * M) : ∃ c : ℂ, M = c • 1 := by
  have h01 := congrFun (congrFun ha 0) 1
  have h10 := congrFun (congrFun ha 1) 0
  have hb01 := congrFun (congrFun hb 0) 1
  simp [blockFirst, blockSecond, mul_apply, Fin.sum_univ_two, -Units.val_inv_eq_inv_val]
    at h01 h10 hb01
  have e01 : M 0 1 = 0 := (mul_eq_zero.1 (show
    M 0 1 * ((A : ℂ) ^ 3 + (↑A⁻¹ : ℂ) ^ 3 - ((A : ℂ) + ↑A⁻¹)) = 0 by
      linear_combination -h01)).resolve_right (sub_ne_zero.2 hne)
  have e10 : M 1 0 = 0 := (mul_eq_zero.1 (show
    M 1 0 * ((A : ℂ) ^ 3 + (↑A⁻¹ : ℂ) ^ 3 - ((A : ℂ) + ↑A⁻¹)) = 0 by
      linear_combination h10)).resolve_right (sub_ne_zero.2 hne)
  refine ⟨M 1 1, ?_⟩
  rw [e01, zero_mul, add_zero] at hb01
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e01, e10]
  linear_combination hb01

/-- The monodromy at `-A²` in the basis of the block. -/
def blockMonodromy (G : GL (Fin 2) ℂ) (p : ℂˣ) : FreeGroup Bool →* GL (Fin 2) ℂ :=
  (MulAut.conj G⁻¹).toMonoidHom.comp (monodromy p)

/-- The squares of the turns on the block. -/
theorem turn_sq_blockPair (hε : ε = 1 ∨ ε = -1) (h4 : (A : ℂ) ^ 4 ≠ 1) {p : ℂˣ}
    (hp : (p : ℂ) = -(A : ℂ) ^ 2) {G : GL (Fin 2) ℂ}
    (hG : (G : Matrix (Fin 2) (Fin 2) ℂ) = blockBasis A ε) :
    (turnFirst A)^[2] (blockPair A ε) =
        conjPair (blockMonodromy G p (.of false)) (blockPair A ε) ∧
      (turnSecond A)^[2] (blockPair A ε) =
        conjPair (blockMonodromy G p (.of true))⁻¹ (blockPair A ε) := by
  have hA2 : (A : ℂ) ^ 2 - 1 ≠ 0 := fun h => h4 (by linear_combination ((A : ℂ) ^ 2 + 1) * h)
  set g := blockMonodromy G p (.of false)
  set h := blockMonodromy G p (.of true)
  have hg : (g : Matrix (Fin 2) (Fin 2) ℂ) = !![(A : ℂ) ^ 4, 0; 0, 1] := by
    simp only [g, blockMonodromy, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, inv_inv, monodromy_of_false, Units.val_mul, mul_assoc]
    rw [hG, horizontal_mul_blockBasis hp, ← hG, Units.inv_mul_cancel_left]
  have hh : ((A : ℂ) ^ 2 - 1) • (h : Matrix (Fin 2) (Fin 2) ℂ) = blockTwistSecond A ε := by
    simp only [h, blockMonodromy, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, inv_inv, monodromy_of_true, Units.val_mul, mul_assoc]
    rw [← mul_smul_comm, hG, vertical_mul_blockBasis hp hε, ← hG, Units.inv_mul_cancel_left]
  constructor
  · refine Prod.ext ?_ ?_
    · show blockFirst A = g * blockFirst A * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)
      rw [Units.eq_mul_inv_iff_mul_eq, hg, blockFirst]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_comm]
    · show torusBracket A (blockFirst A) (torusBracket A (blockFirst A) (blockSecond A ε)) =
        g * blockSecond A ε * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)
      rw [Units.eq_mul_inv_iff_mul_eq, hg, torusBracket_block_first h4]
  · refine Prod.ext ?_ ?_
    · show torusBracket A (torusBracket A (blockFirst A) (blockSecond A ε)) (blockSecond A ε) =
        ((h⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * blockFirst A *
          ((h⁻¹⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
      rw [inv_inv, mul_assoc, Units.eq_inv_mul_iff_mul_eq]
      refine smul_right_injective _ hA2 ?_
      show ((A : ℂ) ^ 2 - 1) • _ = ((A : ℂ) ^ 2 - 1) • _
      rw [← smul_mul_assoc, ← mul_smul_comm, hh, torusBracket_block_second hε h4]
    · show blockSecond A ε = ((h⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
        blockSecond A ε * ((h⁻¹⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
      rw [inv_inv, mul_assoc, Units.eq_inv_mul_iff_mul_eq]
      refine smul_right_injective _ hA2 ?_
      show ((A : ℂ) ^ 2 - 1) • _ = ((A : ℂ) ^ 2 - 1) • _
      rw [← smul_mul_assoc, ← mul_smul_comm, hh]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [blockTwistSecond, blockSecond, -Units.val_inv_eq_inv_val] <;> ring

/-- For large odd `r` no power of the word `turnFirst^[2 * k] ∘ turnSecond^[2 * k]`, or of the one
in the other order, fixes a pair that acts on an embedded plane as the block. -/
theorem exists_forall_turn_iterate_ne_of_block (k : ℕ) (hk : k ≠ 0) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, Odd r → ∀ A : ℂˣ, IsPrimitiveRoot A (2 * r) →
      ∀ (V : Type*) [AddCommGroup V] [Module ℂ V] (a b : Module.End ℂ V) (ε : ℂ)
        (f : (Fin 2 → ℂ) →ₗ[ℂ] V), (ε = 1 ∨ ε = -1) → Injective f →
        a ∘ₗ f = f ∘ₗ toLin' (blockFirst A) → b ∘ₗ f = f ∘ₗ toLin' (blockSecond A ε) →
        ∀ N : ℕ, 0 < N →
          ((turnFirst A)^[2 * k] ∘ (turnSecond A)^[2 * k])^[N] (a, b) ≠ (a, b) ∧
          ((turnSecond A)^[2 * k] ∘ (turnFirst A)^[2 * k])^[N] (a, b) ≠ (a, b) := by
  set x : FreeGroup Bool := .of false ^ k with hx
  set y : FreeGroup Bool := .of true ^ k with hy
  have hw : ¬ IsParabolic (x * y⁻¹) := not_isParabolic_pow_mul_inv_pow hk
  have hw' : ¬ IsParabolic (y⁻¹ * x) := fun h => hw <| by simpa [mul_assoc] using h.conj y
  obtain ⟨r₁, h₁⟩ := exists_forall_pow_ne_smul hw
  obtain ⟨r₂, h₂⟩ := exists_forall_pow_ne_smul hw'
  refine ⟨max (max r₁ r₂) 9, fun r hr hodd A hA V _ _ a b ε f hε hf ha hb N hN => ?_⟩
  have hpow : ∀ n, (A : ℂ) ^ n = 1 → 2 * r ∣ n := fun n hn =>
    hA.dvd_of_pow_eq_one n (Units.ext (by simpa using hn))
  have hr9 : 9 ≤ r := le_of_max_le_right hr
  have h4 : (A : ℂ) ^ 4 ≠ 1 := fun h => absurd (Nat.le_of_dvd (by omega) (hpow 4 h)) (by omega)
  have h12 : (A : ℂ) ^ 12 ≠ 1 := fun h =>
    absurd (Nat.le_of_dvd (by omega) (hpow 12 h)) (by omega)
  set p : ℂˣ := -A ^ 2
  have hp : (p : ℂ) = -(A : ℂ) ^ 2 := by simp [p]
  have hroot : IsPrimitiveRoot p (2 * r) := by
    have h2 : orderOf (A ^ 2) = r := by
      rw [orderOf_pow' _ two_ne_zero, ← hA.eq_orderOf, Nat.gcd_eq_right ⟨r, rfl⟩]
      omega
    have hm : orderOf (-1 : ℂˣ) = 2 :=
      orderOf_eq_prime (p := 2) (by simp) fun h => by
        norm_num [Units.ext_iff] at h
    have := (Commute.all (-1 : ℂˣ) (A ^ 2)).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [h2, hm]; exact hodd.coprime_two_left)
    rw [h2, hm, neg_one_mul] at this
    exact this ▸ IsPrimitiveRoot.orderOf _
  have hne : (A : ℂ) ^ 3 + (↑A⁻¹ : ℂ) ^ 3 ≠ (A : ℂ) + ↑A⁻¹ := fun h => h4 <| by
    rw [Units.val_inv_eq_inv_val] at h
    field_simp at h
    have : ((A : ℂ) ^ 2 - 1) * ((A : ℂ) ^ 4 - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · linear_combination ((A : ℂ) ^ 2 + 1) * h'
    · linear_combination h'
  set G : GL (Fin 2) ℂ :=
    .mkOfDetNeZero (blockBasis A ε) (det_blockBasis_ne_zero hε h4 h12)
  set ρ := blockMonodromy G p
  obtain ⟨hfirst, hsecond⟩ := turn_sq_blockPair hε h4 hp (G := G) rfl
  set T := fun g => conjPair (B := Matrix (Fin 2) (Fin 2) ℂ) g (blockPair A ε)
  have hF : ∀ n g q, (turnFirst A)^[n] (conjPair (B := Matrix (Fin 2) (Fin 2) ℂ) g q) =
      conjPair g ((turnFirst A)^[n] q) := iterate_conjPair turnFirst_conjPair
  have hS : ∀ n g q, (turnSecond A)^[n] (conjPair (B := Matrix (Fin 2) (Fin 2) ℂ) g q) =
      conjPair g ((turnSecond A)^[n] q) := iterate_conjPair turnSecond_conjPair
  have hF2 : (turnFirst A)^[2 * k] (blockPair A ε) = T (ρ x) := by
    rw [iterate_mul, iterate_eq_conjPair (hF 2) hfirst, hx, map_pow]
  have hS2 : (turnSecond A)^[2 * k] (blockPair A ε) = T (ρ y⁻¹) := by
    rw [iterate_mul, iterate_eq_conjPair (hS 2) hsecond, hy, map_inv, map_pow, inv_pow]
  have hI : Intertwines f (a, b) (blockPair A ε) := ⟨ha, hb⟩
  have key : ∀ (F : Module.End ℂ V × Module.End ℂ V → Module.End ℂ V × Module.End ℂ V)
      (F₀ : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ →
        Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) (w : FreeGroup Bool),
      (∀ q Q, Intertwines f q Q → Intertwines f (F q) (F₀ Q)) →
      (∀ g q, F₀ (conjPair g q) = conjPair g (F₀ q)) → F₀ (blockPair A ε) = T (ρ w) →
      (∀ c : ℂ, (monodromy p w : Matrix (Fin 2) (Fin 2) ℂ) ^ N ≠ c • 1) →
      F^[N] (a, b) ≠ (a, b) := by
    intro F F₀ w hFI hF₀ hval hscal hfix
    have hit : ∀ n, Intertwines f (F^[n] (a, b)) (F₀^[n] (blockPair A ε)) := fun n => by
      induction n with
      | zero => exact hI
      | succ n ih =>
        rw [iterate_succ_apply', iterate_succ_apply']
        exact hFI _ _ ih
    have := hit N
    rw [hfix, iterate_eq_conjPair hF₀ hval, ← map_pow] at this
    have hcancel : ∀ {P Q : Matrix (Fin 2) (Fin 2) ℂ}, f ∘ₗ toLin' P = f ∘ₗ toLin' Q → P = Q :=
      fun h => toLin'.injective (LinearMap.ext fun v => hf (LinearMap.congr_fun h v))
    have e₁ := hcancel (this.1.symm.trans ha)
    have e₂ := hcancel (this.2.symm.trans hb)
    set g := ρ (w ^ N) with hg
    simp only [conjPair, blockPair] at e₁ e₂
    rw [Units.mul_inv_eq_iff_eq_mul] at e₁ e₂
    obtain ⟨c, hc⟩ := exists_smul_one_of_commute hne e₁ e₂
    refine hscal c ?_
    have hgm : (g : Matrix (Fin 2) (Fin 2) ℂ) =
        (↑G⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * (monodromy p w : Matrix (Fin 2) (Fin 2) ℂ) ^ N *
          G := by
      simp [hg, ρ, blockMonodromy]
    rw [hgm, ← Units.eq_mul_inv_iff_mul_eq] at hc
    rw [Units.inv_mul_eq_iff_eq_mul] at hc
    simpa [mul_smul_comm, smul_mul_assoc] using hc
  have hIF : ∀ n q Q, Intertwines f q Q →
      Intertwines f ((turnFirst A)^[n] q) ((turnFirst A)^[n] Q) := fun n => by
    induction n with
    | zero => exact fun q Q h => h
    | succ n ih => exact fun q Q h => ih _ _ h.turnFirst
  have hIS : ∀ n q Q, Intertwines f q Q →
      Intertwines f ((turnSecond A)^[n] q) ((turnSecond A)^[n] Q) := fun n => by
    induction n with
    | zero => exact fun q Q h => h
    | succ n ih => exact fun q Q h => ih _ _ h.turnSecond
  constructor
  · refine key _ ((turnFirst A)^[2 * k] ∘ (turnSecond A)^[2 * k]) (y⁻¹ * x)
      (fun q Q h => hIF _ _ _ (hIS _ _ _ h)) (fun g q => by simp [hF, hS]) ?_
      (h₂ _ (by omega) _ hroot N hN.ne')
    simp only [Function.comp_apply, hS2, T, hF, hF2, map_mul, conjPair_mul]
  · refine key _ ((turnSecond A)^[2 * k] ∘ (turnFirst A)^[2 * k]) (x * y⁻¹)
      (fun q Q h => hIS _ _ _ (hIF _ _ _ h)) (fun g q => by simp [hF, hS]) ?_
      (h₁ _ (by omega) _ hroot N hN.ne')
    simp only [Function.comp_apply, hS2, T, hS, hF2, map_mul, conjPair_mul]

/-- For large odd `r` no power of the word `turnFirst^[2 * k] ∘ turnSecond^[2 * k]`, or of the one
in the other order, fixes a pair of the punctured torus at the colour `r - 5` in which one of the
elements has no eigenvalue `-2` and an eigenvector of the colour `(r - 5) / 2`. -/
theorem exists_forall_turn_iterate_ne (k : ℕ) (hk : k ≠ 0) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, Odd r → ∀ A : ℂˣ, IsPrimitiveRoot A (2 * r) →
      ∀ (V : Type*) [AddCommGroup V] [Module ℂ V] (a b : Module.End ℂ V),
        IsTorusPair A (-(((A : ℂ) ^ 2) ^ 4 + (((A : ℂ) ^ 2) ^ 4)⁻¹)) a b →
        (∃ x, (x = a ∨ x = b) ∧ (∀ u, x u = (-2 : ℂ) • u → u = 0) ∧
          ∃ v, v ≠ 0 ∧ x v = ((A : ℂ) ^ 3 + (↑A⁻¹ : ℂ) ^ 3) • v) →
        ∀ N : ℕ, 0 < N →
          ((turnFirst A)^[2 * k] ∘ (turnSecond A)^[2 * k])^[N] (a, b) ≠ (a, b) ∧
          ((turnSecond A)^[2 * k] ∘ (turnFirst A)^[2 * k])^[N] (a, b) ≠ (a, b) := by
  obtain ⟨r₀, h₀⟩ := exists_forall_turn_iterate_ne_of_block k hk
  refine ⟨max r₀ 9, fun r hr hodd A hA V _ _ a b hab ⟨x, hx, hx2, v, hv0, hv⟩ N hN => ?_⟩
  have hr₀ : r₀ ≤ r := le_of_max_le_left hr
  have hr9 : 9 ≤ r := le_of_max_le_right hr
  rcases hx with rfl | rfl
  · obtain ⟨ε, hε, f, hf, ha, hb⟩ := exists_torusBlock hr9 hodd hA hab hx2 hv0 hv
    exact h₀ r hr₀ hodd A hA V _ _ ε f hε hf ha hb N hN
  · have hD : labelBracket A 1 ≠ 0 := by
      rw [labelBracket_one, ← inv_pow, ← Units.val_inv_eq_inv_val]
      refine sub_inv_sq_ne_zero fun h4 => ?_
      have := Nat.le_of_dvd (by norm_num)
        (hA.dvd_of_pow_eq_one 4 (Units.ext (by simpa using h4)))
      omega
    have hab' : IsTorusPair A⁻¹ (-((((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 4 +
        ((((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 4)⁻¹)) x a := by
      convert hab.symm hD using 1
      simp only [Units.val_inv_eq_inv_val, inv_pow, inv_inv]
      ring
    obtain ⟨ε, hε, f, hf, hb, ha⟩ := exists_torusBlock hr9 hodd hA.inv hab' hx2 hv0
      (by rw [inv_inv, hv, add_comm])
    obtain ⟨h₁, h₂⟩ := h₀ r hr₀ hodd A⁻¹ hA.inv V x a ε f hε hf hb ha N hN
    have hword : ∀ F G F' G' : Module.End ℂ V × Module.End ℂ V → Module.End ℂ V × Module.End ℂ V,
        Semiconj Prod.swap F F' → Semiconj Prod.swap G G' →
        (F' ∘ G')^[N] (x, a) ≠ (x, a) → (F ∘ G)^[N] (a, x) ≠ (a, x) :=
      fun F G F' G' hF hG h e => h <| by
        rw [show (x, a) = Prod.swap (a, x) from rfl, ← ((hF.comp_right hG).iterate_right N).eq, e]
    have hF : Semiconj Prod.swap (turnFirst (B := Module.End ℂ V) A) (turnSecond A⁻¹) :=
      fun q => (turn_inv_swap A q).2.symm
    have hS : Semiconj Prod.swap (turnSecond (B := Module.End ℂ V) A) (turnFirst A⁻¹) :=
      fun q => (turn_inv_swap A q).1.symm
    exact ⟨hword _ _ _ _ (hF.iterate_right _) (hS.iterate_right _) h₂,
      hword _ _ _ _ (hS.iterate_right _) (hF.iterate_right _) h₁⟩

end Canon.TwistMonodromy

end
