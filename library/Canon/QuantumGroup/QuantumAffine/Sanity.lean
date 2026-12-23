/-
Tests for the quantum affine algebra in Drinfeld's new realisation.
-/
import Canon.QuantumGroup.QuantumAffine
import Canon.Lemmas.ComparisonTheorems.QuantumAffine.Beck
import Canon.Lemmas.QuantumGroup.QuantumAffine.CartanCommutator
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalSlTwo
import Canon.Lemmas.QuantumGroup.QuantumAffine.Presentation
import Mathlib.Tactic.NormNum
import Canon.Lemmas.QuantumGroup.CartanExamples

/-!
# Tests for `QuantumGroup.QuantumAffine`

* The relations read in the algebra, with the values of `φ^±_{i,0}`, `φ^±_{i,±1}` and the
  vanishing of `φ^±_{i,n}` on the other side.
* The Serre relation for orthogonal indices is the vanishing of a commutator.
* The two-dimensional evaluation module of quantum affine `sl(2)`, with the values of every
  `φ^±_n`: the algebra is not trivial, its generators are distinct and do not commute.
* A one-dimensional module on which `c^{1/2}` is `i`: the central generator is neither `1` nor
  its own inverse.
* A two-dimensional module with `c^{1/2} = i`, a twist of the evaluation module, at every `q`: there
  the two powers of `c^{1/2}` in the bracket of the currents differ.
* The spectral shifts `τ_a`, and the finite quantum group relations of the generators of mode `0`.
* Two modules of type `B₂`, at `q = i` and at `q = 1`: the base `q_i` and the entry `a_ij` of the
  relations between the two nodes.
* At `q = 1` two evaluation points of `sl(3)`: the Drinfeld–Serre relation at sequences that are
  not constant.
* At `q = 1` a two-dimensional module with `c^{1/2}` equal to `i` and currents that are not zero:
  there `h_1` takes the value `-i diag (1, -1)`.
* The algebra of Drinfeld and Jimbo: it embeds, and `1` and `c^{1/2}` are a basis over it.
* The relation of the `h_{i,r}` with each other follows from the other relations.
-/

namespace QuantumGroup

namespace QuantumAffineSanity

open QuantumGroup.QuantumAffine

/-- Property. The Drinfeld–Serre sum is symmetric in the sequence `r`. -/
theorem freeSerre_comp_perm {I : Type} (C : CartanDatum I) (q : ℂˣ) (s : ℤˣ) (i j : I) {m : ℕ}
    (r : Fin m → ℤ) (π : Equiv.Perm (Fin m)) (l : ℤ) :
    freeSerre C q s i j (r ∘ π) l = freeSerre C q s i j r l :=
  Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun _ => rfl

section relations

variable {I : Type*} (C : CartanDatum I) (q : ℂˣ)

/-- Property. `c^{1/2}` and `c^{-1/2}` are mutually inverse. -/
theorem cHalf_mul_neg (s : ℤˣ) : cHalf C q s * cHalf C q (-s) = 1 := by
  have := mk_eq_of_rel (C := C) (q := q) (u := freeC s * freeC (-s)) (v := 1)
    (.inl ⟨s, rfl, rfl⟩)
  rwa [map_mul, map_one] at this

/-- Property. `c^{1/2}` commutes with every element. -/
theorem cHalf_central (z : QuantumAffine C q) : cHalf C q 1 * z = z * cHalf C q 1 := by
  obtain ⟨u, rfl⟩ := mk_surjective z
  induction u using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, Algebra.commutes]
  | grade1 g =>
    have := mk_eq_of_rel (C := C) (q := q) (u := freeC 1 * FreeAlgebra.ι ℂ g)
      (v := FreeAlgebra.ι ℂ g * freeC 1) (.inr <| .inl ⟨g, rfl, rfl⟩)
    rwa [map_mul, map_mul] at this
  | add a b ha hb => rw [map_add, mul_add, add_mul, ha, hb]
  | mul a b ha hb => rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]

/-- Property. `k_i` and `k_i⁻¹` are inverse, in both orders. -/
theorem k_inverse (i : I) : k C q 1 i * k C q (-1) i = 1 ∧ k C q (-1) i * k C q 1 i = 1 :=
  ⟨k_mul_k_neg 1 i, by simpa using k_mul_k_neg (C := C) (q := q) (-1) i⟩

/-- Property. The `k_i` commute with each other and with all `h_{j,r}`. -/
theorem k_commute (i j : I) (r : {r : ℤ // r ≠ 0}) :
    k C q 1 i * k C q 1 j = k C q 1 j * k C q 1 i ∧
      k C q 1 i * h C q j r = h C q j r * k C q 1 i := by
  refine ⟨k_mul_k_comm i j, ?_⟩
  have := mk_eq_of_rel (C := C) (q := q) (u := freeK 1 i * freeH j r)
    (v := freeH j r * freeK 1 i) (.inr <| .inr <| .inr <| .inr <| .inl ⟨i, j, r, rfl, rfl⟩)
  rwa [map_mul, map_mul] at this

/-- Property. `k_i x^±_{j,r} k_i⁻¹ = q^{± d_i a_ij} x^±_{j,r}`. -/
theorem k_conj_x (s : ℤˣ) (i j : I) (r : ℤ) :
    k C q 1 i * x C q s j r * k C q (-1) i =
      ((q ^ ((C.d i : ℤ) * ((s : ℤ) * C.cartan i j)) : ℂˣ) : ℂ) • x C q s j r := by
  rw [k_mul_x, smul_mul_assoc, mul_assoc, (k_inverse C q i).1, mul_one, qPow,
    ← zpow_natCast q (C.d i), ← zpow_mul]

/-- Value. `φ^±_{i,0} = k_i^{±1}`. -/
theorem phi_zero_eq (s : ℤˣ) (i : I) : phi C q s i 0 = k C q s i := phi_zero s i

/-- Value. `φ^+_{i,n} = 0` for `n < 0` and `φ^-_{i,n} = 0` for `n > 0`. -/
theorem phi_vanishing (i : I) (n : ℤ) :
    (n < 0 → phi C q 1 i n = 0) ∧ (0 < n → phi C q (-1) i n = 0) := by
  constructor <;> intro hn
  · simp [phi, freePhi, not_le.2 hn]
  · simp [phi, freePhi, not_le.2 hn]

/-- Value. `φ^±_{i,±1} = ± (q_i - q_i⁻¹) k_i^{±1} h_{i,±1}`. -/
theorem phi_one_eq (s : ℤˣ) (i : I) :
    phi C q s i (s : ℤ) =
      (((s : ℤ) : ℂ) * (((q ^ C.d i : ℂˣ) : ℂ) - ((q ^ C.d i)⁻¹ : ℂˣ))) •
        (k C q s i * h C q i ⟨(s : ℤ), s.ne_zero⟩) := by
  have h1 : (s : ℤ) * s = 1 := by rcases Int.units_eq_one_or s with rfl | rfl <;> rfl
  simp [phi, k, h, freePhi, h1, expCoeff, Finset.sum_range_succ, qPow, map_mul]

/-- Value. The coefficient of `u ^ 2` in `exp (a u + b u ^ 2)` is `b + a ^ 2 / 2`. -/
theorem expCoeff_two (a : ℕ → ℂ) : expCoeff a 2 = a 2 + a 1 ^ 2 / 2 := by
  simp [expCoeff, Finset.sum_range_succ, pow_two, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  ring

/-- Property. The commutator of `x^+_{i,r}` and `x^-_{i,l}`. -/
theorem x_commutator (i : I) (r l : ℤ) :
    x C q 1 i r * x C q (-1) i l - x C q (-1) i l * x C q 1 i r =
      (((q ^ C.d i : ℂˣ) : ℂ) - ((q ^ C.d i)⁻¹ : ℂˣ))⁻¹ •
        (cHalfPow C q (r - l) * phi C q 1 i (r + l) -
          cHalfPow C q (l - r) * phi C q (-1) i (r + l)) := by
  have := mk_eq_of_rel (C := C) (q := q)
    (u := freeX 1 i r * freeX (-1) i l - freeX (-1) i l * freeX 1 i r)
    (v := ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
      (freeCPow (r - l) * freePhi C q 1 i (r + l) -
        freeCPow (l - r) * freePhi C q (-1) i (r + l)))
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨i, r, l, rfl, rfl⟩)
  simpa [x, cHalfPow, phi, qPow] using this

/-- Property. `x^+_{i,r}` and `x^-_{j,l}` commute for `i ≠ j`. -/
theorem x_commute_of_ne {i j : I} (hij : i ≠ j) (r l : ℤ) :
    x C q 1 i r * x C q (-1) j l = x C q (-1) j l * x C q 1 i r :=
  x_mul_x_of_ne hij r l

/-- Property. For orthogonal indices the Drinfeld–Serre relation says that the currents of one
sign commute. -/
theorem serre_orthogonal {i j : I} (hij : i ≠ j) (h0 : C.cartan i j = 0) (s : ℤˣ) (r l : ℤ) :
    x C q s i r * x C q s j l = x C q s j l * x C q s i r := by
  have h := mk_eq_of_rel (C := C) (q := q)
    (u := freeSerre C q s i j (m := C.serreExp i j) (fun _ => r) l) (v := 0)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr
      ⟨s, i, j, fun _ => r, l, hij, rfl, rfl⟩)
  have hm : C.serreExp i j = 1 := by simp [CartanDatum.serreExp, h0]
  rw [hm] at h
  simp only [freeSerre, Finset.univ_unique, Finset.sum_singleton, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, map_add, map_smul, map_mul, map_zero] at h
  simp [qBinomial, x] at h ⊢
  rw [← sub_eq_add_neg, sub_eq_zero] at h
  exact h.symm

/-- Property. The quadratic relation. -/
theorem x_quadratic (s : ℤˣ) (i j : I) (r l : ℤ) :
    x C q s i (r + 1) * x C q s j l -
        ((q ^ ((C.d i : ℤ) * ((s : ℤ) * C.cartan i j)) : ℂˣ) : ℂ) •
          (x C q s j l * x C q s i (r + 1)) =
      ((q ^ ((C.d i : ℤ) * ((s : ℤ) * C.cartan i j)) : ℂˣ) : ℂ) •
          (x C q s i r * x C q s j (l + 1)) - x C q s j (l + 1) * x C q s i r := by
  have := mk_eq_of_rel (C := C) (q := q)
    (u := freeX s i (r + 1) * freeX s j l -
      ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (freeX s j l * freeX s i (r + 1)))
    (v := ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) •
      (freeX s i r * freeX s j (l + 1)) - freeX s j (l + 1) * freeX s i r)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨s, i, j, r, l, rfl, rfl⟩)
  simp only [map_sub, map_smul, map_mul] at this
  simpa only [x, qPow, ← zpow_natCast q (C.d i), ← zpow_mul] using this

/-- Property. `[h_{i,r}, h_{j,t}] = δ_{r,-t} r⁻¹ [r a_ij]_i (c^r - c^{-r}) / (q_j - q_j⁻¹)`. -/
theorem h_commutator (i j : I) (r t : {r : ℤ // r ≠ 0}) :
    h C q i r * h C q j t - h C q j t * h C q i r =
      if (r : ℤ) + t = 0 then
        (((r : ℤ) : ℂ)⁻¹ * qInt (q ^ C.d i) ((r : ℤ) * C.cartan i j) *
            (((q ^ C.d j : ℂˣ) : ℂ) - ((q ^ C.d j)⁻¹ : ℂˣ))⁻¹) •
          (cHalfPow C q (2 * (r : ℤ)) - cHalfPow C q (-(2 * (r : ℤ))))
      else 0 := by
  have := mk_eq_of_rel (C := C) (q := q) (u := freeH i r * freeH j t - freeH j t * freeH i r)
    (v := if (r : ℤ) + t = 0 then
      (((r : ℤ) : ℂ)⁻¹ * qInt (qPow C q i) ((r : ℤ) * C.cartan i j) *
          ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ))⁻¹) •
        (freeCPow (2 * (r : ℤ)) - freeCPow (-(2 * (r : ℤ))))
      else 0)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨i, j, r, t, rfl, rfl⟩)
  rw [map_sub, map_mul, map_mul, apply_ite (mk C q), map_smul, map_sub, map_zero] at this
  exact this

/-- Property. `[h_{i,r}, x^±_{j,l}] = ± r⁻¹ [r a_ij]_i c^{∓|r|/2} x^±_{j,r+l}`. -/
theorem h_x_commutator (s : ℤˣ) (i j : I) (r : {r : ℤ // r ≠ 0}) (l : ℤ) :
    h C q i r * x C q s j l - x C q s j l * h C q i r =
      (((s : ℤ) : ℂ) * ((r : ℤ) : ℂ)⁻¹ * qInt (q ^ C.d i) ((r : ℤ) * C.cartan i j)) •
        (cHalfPow C q (-((s : ℤ) * |(r : ℤ)|)) * x C q s j (r + l)) := by
  have := mk_eq_of_rel (C := C) (q := q) (u := freeH i r * freeX s j l - freeX s j l * freeH i r)
    (v := (((s : ℤ) : ℂ) * ((r : ℤ) : ℂ)⁻¹ * qInt (qPow C q i) ((r : ℤ) * C.cartan i j)) •
      (freeCPow (-((s : ℤ) * |(r : ℤ)|)) * freeX s j (r + l)))
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨s, i, j, r, l, rfl, rfl⟩)
  rw [map_sub, map_mul, map_mul, map_smul, map_mul] at this
  exact this

/-- Value. The half powers of `c`. -/
theorem cHalfPow_values (n : ℕ) :
    cHalfPow C q n = cHalf C q 1 ^ n ∧ cHalfPow C q (-(n : ℤ)) = cHalf C q (-1) ^ n := by
  refine ⟨by simp [cHalfPow, cHalf, freeCPow], ?_⟩
  rcases n with _ | n
  · simp [cHalfPow, freeCPow]
  · have : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by omega
    rw [cHalfPow, freeCPow, if_neg this, neg_neg, Int.toNat_natCast, map_pow]
    rfl

/-- Example. The one-dimensional module on which all currents vanish, `k_i = 1` and
`c^{1/2}` is the imaginary unit. -/
theorem exists_rep_cHalf_I : ∃ f : QuantumAffine C q →ₐ[ℂ] ℂ,
    f (cHalf C q 1) = Complex.I ∧ f (cHalf C q (-1)) = -Complex.I ∧ ∀ i, f (k C q 1 i) = 1 := by
  set g : Gen I → ℂ := fun a => match a with
    | .inl _ => 0 | .inr (.inl _) => 0 | .inr (.inr (.inl _)) => 1
    | .inr (.inr (.inr s)) => ((s : ℤ) : ℂ) * Complex.I
    with hg
  have hc : ∀ n : ℤ, FreeAlgebra.lift ℂ g (freeCPow n) = Complex.I ^ n := by
    intro n
    unfold freeCPow freeC
    split
    · next h =>
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
      simp [hg]
    · next h =>
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨n.natAbs, by omega⟩
      simp [hg, zpow_neg, ← inv_pow, Complex.inv_I]
  have hsq : ∀ n : ℤ, Complex.I ^ (2 * n) = Complex.I ^ (-(2 * n)) := fun n => by
    rw [zpow_neg, ← inv_zpow, zpow_mul, zpow_mul]
    simp [Complex.inv_I]
  have he : ∀ (a : ℕ → FreeAlgebra ℂ (Gen I)) (n : ℕ), n ≠ 0 →
      (∀ m, FreeAlgebra.lift ℂ g (a m) = 0) → FreeAlgebra.lift ℂ g (expCoeff a n) = 0 := by
    intro a n hn ha
    rw [map_expCoeff]
    refine Finset.sum_eq_zero fun l _ => ?_
    have : (PowerSeries.mk fun m => if m = 0 then 0 else FreeAlgebra.lift ℂ g (a m)) = 0 := by
      ext m; simp [ha]
    rw [this]
    rcases l with _ | l <;> simp [hn]
  refine ⟨QuantumAffine.lift g ?_, by simp [cHalf, freeC, hg], by simp [cHalf, freeC, hg],
    fun i => by simp [k, freeK, hg]⟩
  rintro u w (⟨s, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
    ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
    ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
    ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩)
  · rcases Int.units_eq_one_or s with rfl | rfl <;> simp [freeC, hg, Complex.I_mul_I]
  · simp [mul_comm]
  · simp [freeK, hg]
  · simp [mul_comm]
  · simp [mul_comm]
  · simp [freeX, hg]
  · split <;> simp only [map_sub, map_smul, map_mul, map_zero, hc, ← hsq, sub_self, smul_zero] <;>
      simp [freeH, hg]
  · simp [freeH, freeX, hg]
  · simp [freeX, hg]
  · rcases eq_or_ne (r + l) 0 with h0 | h0
    · simp only [map_sub, map_smul, map_mul, hc, show r - l = 2 * r by omega,
        show l - r = -(2 * r) by omega, ← hsq]
      simp [freeX, freePhi, h0, expCoeff_zero, freeK, hg]
    · have hz : ∀ s : ℤˣ, FreeAlgebra.lift ℂ g (freePhi C q s i (r + l)) = 0 := by
        intro s
        rw [freePhi]
        split
        · rw [map_mul, he _ _
            (by rcases Int.units_eq_one_or s with rfl | rfl <;> simp at * <;> omega)
            (fun m => by split <;> simp [freeH, hg]), mul_zero]
        · simp
      simp only [map_sub, map_smul, map_mul, hz]
      simp [freeX, hg]
  · simp [freeX, hg]
  · simp [freeSerre, freeX, hg]

/-- Non-example. The central generator is not `1`. -/
theorem cHalf_ne_one : cHalf C q 1 ≠ 1 := by
  obtain ⟨f, hf, -⟩ := exists_rep_cHalf_I C q
  intro he
  rw [he, map_one] at hf
  simpa using congrArg Complex.re hf

/-- Non-example. `c^{1/2}` and `c^{-1/2}` are different. -/
theorem cHalfPow_neg_one_ne : cHalfPow C q (-1) ≠ cHalf C q 1 := by
  obtain ⟨f, hf, hf', -⟩ := exists_rep_cHalf_I C q
  intro he
  have h := (cHalfPow_values C q 1).2
  rw [Nat.cast_one, he, pow_one] at h
  rw [h, hf'] at hf
  have := congrArg Complex.im hf
  norm_num at this

/-- Property. The Drinfeld–Serre relation for `a_ij = -1`, at a constant sequence, is the cubic
relation `x² y - [2] x y x + y x² = 0`. -/
theorem serre_adjacent {i j : I} (hij : i ≠ j) (h1 : C.cartan i j = -1) (s : ℤˣ) (r l : ℤ) :
    x C q s i r * x C q s i r * x C q s j l -
        qInt (q ^ C.d i) 2 • (x C q s i r * x C q s j l * x C q s i r) +
        x C q s j l * (x C q s i r * x C q s i r) = 0 := by
  have h := mk_eq_of_rel (C := C) (q := q)
    (u := freeSerre C q s i j (m := C.serreExp i j) (fun _ => r) l) (v := 0)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr
      ⟨s, i, j, fun _ => r, l, hij, rfl, rfl⟩)
  have hm : C.serreExp i j = 2 := by simp [CartanDatum.serreExp, h1]
  rw [hm] at h
  have hb : qBinomial (qPow C q i) 2 1 = qInt (q ^ C.d i) 2 := by
    simp [qBinomial, qInt, Finset.sum_range_succ, qPow, show Int.sign 2 = 1 from rfl]
    ring
  simp only [freeSerre, List.ofFn_const, List.take_replicate, List.drop_replicate,
    List.prod_replicate, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, map_smul, map_zero, smul_eq_zero] at h
  have h2 := h.resolve_left (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add, map_smul, map_mul,
    map_pow, hb] at h2
  simp [qBinomial, x, pow_two, neg_smul] at h2 ⊢
  rw [← h2]
  abel

/-- Property. Scaling the `m`th term by `t ^ m` scales the `n`th coefficient of the exponential by
`t ^ n`. -/
theorem expCoeff_scale {A : Type*} [Ring A] [Algebra ℂ A] (t : ℂ) (a : ℕ → A) (n : ℕ) :
    expCoeff (fun m => t ^ m • a m) n = t ^ n • expCoeff a n := by
  have key : ∀ l n, PowerSeries.coeff n
      ((PowerSeries.mk fun m => if m = 0 then 0 else t ^ m • a m) ^ l) =
      t ^ n • PowerSeries.coeff n ((PowerSeries.mk fun m => if m = 0 then 0 else a m) ^ l) := by
    intro l
    induction l with
    | zero => intro n; rcases n with _ | n <;> simp
    | succ l ih =>
      intro n
      simp only [pow_succ, PowerSeries.coeff_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [ih, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, pow_add, mul_smul,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      split <;> simp [smul_comm (t ^ p.2)]
  simp only [expCoeff, key, Finset.smul_sum]
  exact Finset.sum_congr rfl fun l _ => smul_comm _ _ _

/-- Property. The spectral shifts: the maps `τ_a` that multiply every generator of mode `r` by
`a ^ r` and fix `k_i` and `c^{1/2}` are endomorphisms, with `τ_a τ_b = τ_{ab}`. -/
theorem exists_spectralShift : ∃ τ : ℂˣ → (QuantumAffine C q →ₐ[ℂ] QuantumAffine C q),
    (∀ a s i r, τ a (x C q s i r) = ((a ^ r : ℂˣ) : ℂ) • x C q s i r) ∧
      (∀ a i (r : {r : ℤ // r ≠ 0}), τ a (h C q i r) = ((a ^ (r : ℤ) : ℂˣ) : ℂ) • h C q i r) ∧
      (∀ a s i, τ a (k C q s i) = k C q s i) ∧
      (∀ a s, τ a (cHalf C q s) = cHalf C q s) ∧ τ 1 = AlgHom.id ℂ _ ∧
      ∀ a b, (τ a).comp (τ b) = τ (a * b) := by
  let g : ℂˣ → Gen I → QuantumAffine C q := fun a z => match z with
    | .inl (s, i, r) => ((a ^ r : ℂˣ) : ℂ) • x C q s i r
    | .inr (.inl (i, r)) => ((a ^ (r : ℤ) : ℂˣ) : ℂ) • h C q i r
    | .inr (.inr (.inl (s, i))) => k C q s i
    | .inr (.inr (.inr s)) => cHalf C q s
  have hX : ∀ a s i r, FreeAlgebra.lift ℂ (g a) (freeX s i r) =
      ((a ^ r : ℂˣ) : ℂ) • mk C q (freeX s i r) := fun a s i r => by simp [freeX, g, x]
  have hH : ∀ a i r, FreeAlgebra.lift ℂ (g a) (freeH i r) =
      ((a ^ (r : ℤ) : ℂˣ) : ℂ) • mk C q (freeH i r) := fun a i r => by simp [freeH, g, h]
  have hK : ∀ a s i, FreeAlgebra.lift ℂ (g a) (freeK s i) = mk C q (freeK s i) :=
    fun a s i => by simp [freeK, g, k]
  have hC : ∀ a n, FreeAlgebra.lift ℂ (g a) (freeCPow (I := I) n) = mk C q (freeCPow n) :=
    fun a n => by
      unfold freeCPow freeC
      split <;> simp [g, cHalf, freeC]
  have hP : ∀ a s i n, FreeAlgebra.lift ℂ (g a) (freePhi C q s i n) =
      ((a ^ n : ℂˣ) : ℂ) • mk C q (freePhi C q s i n) := by
    intro a s i n
    rw [freePhi]
    split
    · next hn =>
      obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le hn
      have hn' : n = (s : ℤ) * N := by
        rcases Int.units_eq_one_or s with rfl | rfl <;> simp at hN ⊢ <;> omega
      have ha : ∀ m : ℕ, ((a ^ ((s : ℤ) * m) : ℂˣ) : ℂ) = ((a ^ (s : ℤ) : ℂˣ) : ℂ) ^ m :=
        fun m => by rw [zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
      rw [map_mul, map_mul, map_expCoeff, map_expCoeff, hK, ← mul_smul_comm, hN,
        Int.toNat_natCast, hn', ha, ← expCoeff_scale]
      congr 1
      congr 1
      funext m
      split
      · simp
      · rw [map_smul, map_smul, hH, smul_comm, ha]
    · simp
  have key : ∀ a u w, QuantumAffine.Rel C q u w →
      FreeAlgebra.lift ℂ (g a) u = FreeAlgebra.lift ℂ (g a) w := ?_
  · refine ⟨fun a => QuantumAffine.lift (g a) (key a), fun a s i r => by simp [x, freeX, g],
      fun a i r => by simp [h, freeH, g], fun a s i => by simp [k, freeK, g],
      fun a s => by simp [cHalf, freeC, g], ?_, fun a b => ?_⟩
    · refine algHom_ext fun z => ?_
      rcases z with ⟨s, i, r⟩ | ⟨i, r⟩ | ⟨s, i⟩ | s <;>
        simp [g, x, h, k, cHalf, freeX, freeH, freeK, freeC]
    · refine algHom_ext fun z => ?_
      rcases z with ⟨s, i, r⟩ | ⟨i, r⟩ | ⟨s, i⟩ | s <;>
        simp [g, x, h, k, cHalf, freeX, freeH, freeK, freeC, mul_zpow, smul_smul, mul_comm]
  intro a u w hrel
  have hm := mk_eq_of_rel hrel
  rcases hrel with ⟨s, rfl, rfl⟩ | ⟨z, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
    ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
    ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
    ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩
  · simpa [freeC, g, cHalf] using hm
  · have h1 : FreeAlgebra.lift ℂ (g a) (freeC 1) = cHalf C q 1 := by simp [freeC, g]
    rw [map_mul, map_mul, h1]
    exact cHalf_central C q _
  · simpa [freeK, g, k] using hm
  · simpa [freeK, g, k] using hm
  · simp only [map_mul, hK, hH, mul_smul_comm, smul_mul_assoc] at hm ⊢
    rw [hm]
  · simp only [map_mul, map_smul, hK, hX, mul_smul_comm, smul_mul_assoc] at hm ⊢
    rw [hm, smul_comm]
  · simp only [map_sub, map_mul, hH, apply_ite (mk C q), apply_ite (FreeAlgebra.lift ℂ (g a)),
      map_smul, map_zero, hC, mul_smul_comm, smul_mul_assoc, smul_smul] at hm ⊢
    rw [mul_comm ((a ^ (t : ℤ) : ℂˣ) : ℂ), ← smul_sub, hm, smul_ite, smul_zero]
    split
    · next h0 =>
      rw [← Units.val_mul, ← zpow_add, h0, zpow_zero, Units.val_one, one_smul]
    · rfl
  · simp only [map_sub, map_mul, map_smul, hC, hH, hX, mul_smul_comm, smul_mul_assoc,
      smul_smul] at hm ⊢
    rw [mul_comm ((a ^ l : ℂˣ) : ℂ), ← smul_sub, hm, smul_smul, mul_comm, ← Units.val_mul,
      ← zpow_add]
  · simp only [map_sub, map_mul, map_smul, hX, mul_smul_comm, smul_mul_assoc, smul_smul] at hm ⊢
    rw [sub_eq_iff_eq_add] at hm
    rw [hm]
    simp only [zpow_add, zpow_one, Units.val_mul, smul_add, smul_sub, smul_smul]
    module
  · simp only [map_sub, map_mul, map_smul, hX, hC, hP, mul_smul_comm, smul_mul_assoc, smul_smul,
      ← smul_sub, ← Units.val_mul, ← zpow_add, add_comm l r] at hm ⊢
    rw [hm, smul_smul, mul_comm]
  · simp only [map_sub, map_mul, map_zero, hX, mul_smul_comm, smul_mul_assoc, smul_smul] at hm ⊢
    rw [mul_comm ((a ^ l : ℂˣ) : ℂ), ← smul_sub, hm, smul_zero]
  · have hscale : ∀ (m : ℕ) (r : Fin m → ℤ), FreeAlgebra.lift ℂ (g a) (freeSerre C q s i j r l) =
        ((a ^ (∑ p, r p + l) : ℂˣ) : ℂ) • mk C q (freeSerre C q s i j r l) := by
      intro m r
      have hL : ∀ L : List ℤ, FreeAlgebra.lift ℂ (g a) (L.map (freeX s i)).prod =
          ((a ^ L.sum : ℂˣ) : ℂ) • mk C q (L.map (freeX s i)).prod := fun L => by
        induction L with
        | nil => simp
        | cons b L ih =>
          simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, hX, ih,
            mul_smul_comm, smul_mul_assoc, smul_smul, ← Units.val_mul, ← zpow_add, add_comm b]
      simp only [freeSerre, map_sum, map_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun t _ => ?_
      have hsum : ∑ p, r p = ((List.ofFn fun p => r (π p)).take t).sum +
          ((List.ofFn fun p => r (π p)).drop t).sum := by
        rw [← List.sum_append, List.take_append_drop, List.sum_ofFn, Equiv.sum_comp π r]
      rw [hsum]
      rw [show (List.ofFn fun p => freeX s i (r (π p))) =
        (List.ofFn fun p => r (π p)).map (freeX s i) by rw [List.map_ofFn]; rfl]
      simp only [← List.map_take, ← List.map_drop, map_mul, hL, hX, mul_smul_comm, smul_mul_assoc,
        smul_smul, ← Units.val_mul, ← zpow_add]
      congr 1
      rw [mul_comm]
      congr 3
      ring
    rw [hscale, hm, map_zero, smul_zero, map_zero]

/-- Property. The generators of mode `0` satisfy the relations of the finite quantum group: the
commutator is `(k_i - k_i⁻¹) / (q_i - q_i⁻¹)` and the quantum Serre relations hold, so
`E_i ↦ x^+_{i,0}`, `F_i ↦ x^-_{i,0}`, `K_i ↦ k_i` is a map of algebras. -/
theorem finite_relations (i : I) :
    x C q 1 i 0 * x C q (-1) i 0 - x C q (-1) i 0 * x C q 1 i 0 =
        ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ • (k C q 1 i - k C q (-1) i) ∧
      ∀ (s : ℤˣ) (j : I), i ≠ j →
        qSerre ℂ (qPow C q i) (C.serreExp i j) (x C q s i 0) (x C q s j 0) = 0 :=
  ⟨x_zero_commutator i, fun s _ hij => qSerre_x_zero s hij⟩

end relations

open ComparisonTheorems.DrinfeldJimbo in
/-- Property. **Beck's theorem.** Let `q` be no root of unity and `C` the datum of a simple Lie
algebra `𝔤`.  The algebra `U_q(ĝ)` of Drinfeld and Jimbo, on the nodes of the extended Cartan
matrix, embeds, with the generators of the nodes of `𝔤` going to `x^±_{i,0}` and `k_i` and the
central element `k_δ` to `c`.  Every element is in exactly one way `a + b c^{1/2}` with `a` and `b`
in `U_q(ĝ)`. -/
theorem exists_embedding_affine {I : Type} [Fintype I] {C : CartanDatum I} (hC : C.IsSimple)
    {q : ℂˣ} (hq : ¬ IsOfFinOrder q) : ∃ f : Affine hC q →ₐ[ℂ] QuantumAffine C q,
      Function.Injective f ∧
        (∀ i, f (Uq.E ℂ q _ (some i)) = x C q 1 i 0 ∧ f (Uq.F ℂ q _ (some i)) = x C q (-1) i 0 ∧
          f (Uq.K ℂ q _ (Finsupp.single (some i) 1)) = k C q 1 i) ∧
        f (Uq.K ℂ q _ (nullRoot C)) = cHalf C q 1 ^ 2 ∧
        ∀ z, ∃! p : Affine hC q × Affine hC q, z = f p.1 + f p.2 * cHalf C q 1 :=
  exists_affine_embedding hC hq

/-- Property. The relation of the `h_{i,r}` with each other is redundant when `q` is no root of
unity: a map from the free algebra that respects all the other relations respects it too. -/
theorem h_commutator_redundant {I : Type} {C : CartanDatum I} {q : ℂˣ} (hq : ¬ IsOfFinOrder q)
    {A : Type} [Ring A] [Algebra ℂ A] (f : FreeAlgebra ℂ (Gen I) →ₐ[ℂ] A)
    (hf : ∀ u v, Rel C q u v →
      (∀ i j r t, u ≠ freeH i r * freeH j t - freeH j t * freeH i r) → f u = f v)
    (i j : I) (r t : {r : ℤ // r ≠ 0}) :
    f (freeH i r * freeH j t - freeH j t * freeH i r) = f (if (r : ℤ) + t = 0 then
      (((r : ℤ) : ℂ)⁻¹ * qInt (qPow C q i) ((r : ℤ) * C.cartan i j) *
          ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ))⁻¹) •
        (freeCPow (2 * (r : ℤ)) - freeCPow (-(2 * (r : ℤ))))
      else 0) :=
  map_h_commutator hq f hf i j r t

/-- Example. At `q = 1` the currents `x^+_r` of `sl(2)` may all be the raising matrix while
`c^{1/2}` is the imaginary unit, and then `h_1` is `-i diag (1, -1)`: the half power of `c` in
the bracket with the raising currents is `c^{-|r|/2}`. -/
theorem exists_rep_level : ∃ f : QuantumAffine (CartanDatum.typeA 1) 1 →ₐ[ℂ]
      Matrix (Fin 2) (Fin 2) ℂ,
    f (cHalf (CartanDatum.typeA 1) 1 1) = Complex.I • 1 ∧
      (∀ r, f (x (CartanDatum.typeA 1) 1 1 0 r) = !![0, 1; 0, 0]) ∧
      f (h (CartanDatum.typeA 1) 1 0 ⟨1, one_ne_zero⟩) =
        (-Complex.I) • Matrix.diagonal ![1, -1] := by
  set C : CartanDatum (Fin 1) := CartanDatum.typeA 1
  let g : Gen (Fin 1) → Matrix (Fin 2) (Fin 2) ℂ := fun a => match a with
    | .inl (s, _, _) => if s = 1 then !![0, 1; 0, 0] else 0
    | .inr (.inl (_, r)) => (-Complex.I) ^ (r : ℤ).natAbs • Matrix.diagonal ![1, -1]
    | .inr (.inr (.inl _)) => 1
    | .inr (.inr (.inr s)) => (((s : ℤ) : ℂ) * Complex.I) • 1
  have key : ∀ u w, QuantumAffine.Rel C 1 u w →
      FreeAlgebra.lift ℂ g u = FreeAlgebra.lift ℂ g w := ?_
  · exact ⟨QuantumAffine.lift g key, by simp [cHalf, freeC, g],
      fun r => by simp [x, freeX, g], by simp [h, freeH, g]⟩
  have hq : ∀ i, qPow C (1 : ℂˣ) i = 1 := fun i => by simp [qPow]
  have hd : C.cartan 0 0 = 2 := C.cartan_diag 0
  have he : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 0, 0] = 0 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hH : ∀ c : ℂ, c • (Matrix.diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 0, 0] -
      !![0, 1; 0, 0] * (c • Matrix.diagonal ![1, -1]) =
        (2 * c) • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) := fun c => by
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_mul_assoc, mul_smul_comm,
      Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul]
    fin_cases a <;> fin_cases b <;> simp; ring
  rintro u w (⟨s, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
    ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
    ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
    ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩)
  · rcases Int.units_eq_one_or s with rfl | rfl <;>
      simp [freeC, g, smul_smul, Complex.I_mul_I]
  · simp [freeC, g]
  · simp [freeK, g]
  · simp [freeK, g]
  · simp [freeK, g]
  · simp [freeK, freeX, g, hq]
  · split <;> simp [freeH, g, hq, smul_smul, mul_comm]
  · obtain ⟨r, hr⟩ := r
    rw [Fin.eq_zero i, Fin.eq_zero j, hd, hq]
    have hn : (((r : ℂ))⁻¹ * qInt (1 : ℂˣ) (r * 2)) = 2 := by
      rw [qInt_one_unit]; push_cast
      field_simp [Int.cast_ne_zero.2 hr]
    rcases Int.units_eq_one_or s with rfl | rfl
    · have hc : FreeAlgebra.lift ℂ g (freeCPow (-(1 * |r|))) =
          ((-Complex.I) ^ r.natAbs) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        have h0 : ¬ (0 : ℤ) ≤ -(1 * |r|) := by simp [hr]
        have hnat : (-(-(1 * |r|))).toNat = r.natAbs := by
          rw [neg_neg, one_mul, Int.abs_eq_natAbs, Int.toNat_natCast]
        rw [freeCPow, if_neg h0, hnat]
        simp [freeC, g, smul_pow, -neg_smul]
      simp only [map_sub, map_mul, map_smul, Units.val_one, Int.cast_one, one_mul] at hc ⊢
      rw [hn, hc]
      simp only [freeH, freeX, FreeAlgebra.lift_ι_apply, g, if_true, smul_mul_assoc, one_mul,
        smul_smul]
      simpa only [smul_mul_assoc] using hH ((-Complex.I) ^ r.natAbs)
    · simp [freeH, freeX, g]
  · simp [freeX, g, hq, he]
  · simp [freeX, g, hq]
  · exact absurd (Subsingleton.elim i j) hij
  · exact absurd (Subsingleton.elim i j) hij

/-- Example. At `q = 1` two evaluation points `1`, `-1` of the vector representation of `sl(3)`,
on 3 by 3 matrices of 3 by 3 matrices: `x^+_{i,r}` is `E_i ⊗ 1 + (-1)^r (1 ⊗ E_i)`.  Only the
relation summed over the orderings of a sequence holds here. -/
theorem exists_rep_two_points : ∃ f : QuantumAffine (CartanDatum.typeA 2) 1 →ₐ[ℂ]
      Matrix (Fin 3) (Fin 3) (Matrix (Fin 3) (Fin 3) ℂ),
    ∀ (i : Fin 2) (r : ℤ), f (x (CartanDatum.typeA 2) 1 1 i r) =
      Matrix.single i.castSucc i.succ 1 +
        ((-1 : ℂ) ^ r) • Matrix.diagonal fun _ => Matrix.single i.castSucc i.succ 1 := by
  set C : CartanDatum (Fin 2) := CartanDatum.typeA 2
  let L : (Matrix (Fin 3) (Fin 3) ℂ) →ₐ[ℂ] (Matrix (Fin 3) (Fin 3) (Matrix (Fin 3) (Fin 3) ℂ)) :=
    (Algebra.ofId ℂ (Matrix (Fin 3) (Fin 3) ℂ)).mapMatrix
  let R : (Matrix (Fin 3) (Fin 3) ℂ) →+* (Matrix (Fin 3) (Fin 3) (Matrix (Fin 3) (Fin 3) ℂ)) :=
    Matrix.scalar (Fin 3)
  let e : Fin 2 → (Matrix (Fin 3) (Fin 3) ℂ) := fun i => Matrix.single i.castSucc i.succ 1
  let H : Fin 2 → (Matrix (Fin 3) (Fin 3) ℂ) := fun i =>
    Matrix.diagonal (Pi.single i.castSucc 1 - Pi.single i.succ 1)
  have hR : ∀ (c : ℂ) (A : (Matrix (Fin 3) (Fin 3) ℂ)), R (c • A) = c • R A := fun c A => by
    simp [R, Matrix.scalar, ← Matrix.diagonal_smul, Pi.smul_def]
  have hcomm : ∀ A B : (Matrix (Fin 3) (Fin 3) ℂ), R B * L A = L A * R B := fun A B => by
    ext1 a b
    simp [L, R, Matrix.scalar, Algebra.ofId_apply, Algebra.commutes]
  let pt : (Matrix (Fin 3) (Fin 3) ℂ) → ℤ → (Matrix (Fin 3) (Fin 3) (Matrix (Fin 3) (Fin 3) ℂ)) :=
    fun A r => L A + ((-1 : ℂ) ^ r) • R A
  have hsmul : ∀ (c : ℂ) (A : (Matrix (Fin 3) (Fin 3) ℂ)) (r : ℤ), pt (c • A) r = c • pt A r :=
      fun c A r => by
    simp only [pt, map_smul, hR, smul_add, smul_comm c]
  have hbr : ∀ (A B : (Matrix (Fin 3) (Fin 3) ℂ)) (r l : ℤ),
      pt A r * pt B l - pt B l * pt A r = pt (A * B - B * A) (r + l) := fun A B r l => by
    simp only [pt, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hcomm, map_sub, map_mul,
      zpow_add₀ (show (-1 : ℂ) ≠ 0 by norm_num), smul_sub]
    module
  let g : Gen (Fin 2) → (Matrix (Fin 3) (Fin 3) (Matrix (Fin 3) (Fin 3) ℂ)) := fun a => match a with
    | .inl (s, i, r) => if s = 1 then pt (e i) r else 0
    | .inr (.inl (i, r)) => pt (H i) r
    | .inr (.inr _) => 1
  have key : ∀ u w, QuantumAffine.Rel C 1 u w →
      FreeAlgebra.lift ℂ g u = FreeAlgebra.lift ℂ g w := ?_
  · refine ⟨QuantumAffine.lift g key, fun i r => ?_⟩
    simp [x, freeX, g, pt, e, L, R, Matrix.scalar, Algebra.ofId_apply, Matrix.map_single]
    rfl
  have hq : ∀ i, qPow C (1 : ℂˣ) i = 1 := fun i => by simp [qPow]
  have hc : ∀ n : ℤ, FreeAlgebra.lift ℂ g (freeCPow n) = 1 := fun n => by
    unfold freeCPow freeC
    split <;> simp [g]
  have hHH : ∀ i j, H i * H j = H j * H i := fun i j => by
    simp only [H, Matrix.diagonal_mul_diagonal]
    exact congrArg _ (funext fun p => mul_comm _ _)
  have hHe : ∀ i j, H i * e j - e j * H i = (C.cartan i j : ℂ) • e j := fun i j => by
    ext a b
    simp only [H, e, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [C, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A] <;> norm_num
  have hee : ∀ i j, e i * (e i * e j - e j * e i) - (e i * e j - e j * e i) * e i = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [e, Matrix.single_mul_single_of_ne]
  rintro u w (⟨s, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
    ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
    ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
    ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩)
  · simp [freeC, g]
  · simp [freeC, g]
  · simp [freeK, g]
  · simp [freeK, g]
  · simp [freeK, g]
  · simp [freeK, freeX, g, hq]
  · rw [map_sub, map_mul, map_mul, apply_ite (FreeAlgebra.lift ℂ g), map_zero, map_smul, map_sub,
      hc, hc, sub_self, smul_zero, ite_self]
    simp only [freeH, FreeAlgebra.lift_ι_apply, g, hbr, hHH, sub_self]
    simp [pt]
  · have hr : ((r : ℤ) : ℂ) ≠ 0 := by exact_mod_cast r.2
    simp only [map_sub, map_mul, map_smul, hc, one_mul, hq, qInt_one_unit]
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp only [freeH, freeX, FreeAlgebra.lift_ι_apply, g, if_true, hbr, hHe, hsmul]
      congr 1
      push_cast
      field_simp
    · simp [freeH, freeX, g]
  · simp only [map_sub, map_mul, hq, one_zpow, Units.val_one, one_smul]
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp only [freeX, FreeAlgebra.lift_ι_apply, g, if_true, hbr,
        show r + 1 + l = r + (l + 1) by ring]
    · simp [freeX, g]
  · simp [freeX, g, hq]
  · simp [freeX, g]
  · rcases Int.units_eq_one_or s with rfl | rfl
    swap; · simp [freeSerre, freeX, g]
    have hm : C.serreExp i j = 2 := by
      fin_cases i <;> fin_cases j <;>
        simp_all [C, CartanDatum.serreExp, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A]
    have hser : ∀ p p' : ℤ,
        pt (e i) p * (pt (e i) p' * pt (e j) l - pt (e j) l * pt (e i) p') -
          (pt (e i) p' * pt (e j) l - pt (e j) l * pt (e i) p') * pt (e i) p = 0 := fun p p' => by
      rw [hbr, hbr, hee]
      simp [pt]
    generalize C.serreExp i j = m at r hm
    subst hm
    rw [freeSerre, show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
      Finset.sum_pair (by decide), map_zero]
    simp [Finset.sum_range_succ, List.ofFn_succ, qBinomial, freeX, g, hq]
    have h01 := hser (r 0) (r 1)
    have h10 := hser (r 1) (r 0)
    have h := congrArg₂ (· + ·) h01 h10
    simp only [add_zero] at h
    refine Eq.trans ?_ h
    simp only [mul_sub, sub_mul, mul_assoc]
    module

/-- Value. The quantum integers at `-1`. -/
theorem qInt_neg_one_unit (n : ℤ) : qInt (-1 : ℂˣ) n = -((-1) ^ n * (n : ℂ)) := by
  induction n using Int.induction_on with
  | zero => simp [qInt]
  | succ n ih =>
    rw [qInt_add_one, ih]
    simp [zpow_add₀, zpow_neg, ← inv_pow]
    ring
  | pred n ih =>
    rw [qInt_sub_one, ih]
    simp [zpow_sub₀, ← inv_pow]
    ring

/-- At `q = i` the datum of type `B₂` has `q_0 = i` and `q_1 = -1`: a pair of anticommuting
matrices `X`, `Y` with `X ² = 0`, graded by `K₀`, `K₁` and `H`, gives a module with `x^+_{0,r} = X`
and `x^+_{1,r} = (-1)^r Y`, whatever the order of `Y`. -/
theorem exists_algHom_typeB2_I {A : Type} [Ring A] [Algebra ℂ A] (X Y K₀ K₁ H : A)
    (hXX : X * X = 0) (hXY : X * Y = -(Y * X)) (hK₀ : K₀ * K₀ = 1) (hK₁ : K₁ * K₁ = 1)
    (hK : K₀ * K₁ = K₁ * K₀) (h₀H : K₀ * H = H * K₀) (h₁H : K₁ * H = H * K₁)
    (h₀X : K₀ * X = -(X * K₀)) (h₀Y : K₀ * Y = -(Y * K₀)) (h₁X : K₁ * X = -(X * K₁))
    (h₁Y : K₁ * Y = Y * K₁) (hHX : H * X - X * H = X) (hHY : H * Y - Y * H = (-2 : ℂ) • Y) :
    ∃ f : QuantumAffine CartanDatum.typeB2 (Units.mk0 Complex.I Complex.I_ne_zero) →ₐ[ℂ] A,
      (∀ r, f (x CartanDatum.typeB2 _ 1 0 r) = X) ∧
        (∀ r : ℤ, f (x CartanDatum.typeB2 _ 1 1 r) = ((-1 : ℂ) ^ r) • Y) ∧
        (∀ r, f (h CartanDatum.typeB2 _ 0 r) = 0) ∧ f (k CartanDatum.typeB2 _ 1 0) = K₀ := by
  set C : CartanDatum (Fin 2) := CartanDatum.typeB2
  set q : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  let g : Gen (Fin 2) → A := fun a => match a with
    | .inl (s, i, r) => if s = 1 then (if i = 0 then X else ((-1 : ℂ) ^ r) • Y) else 0
    | .inr (.inl (i, r)) => if i = 0 then 0 else ((-1 : ℂ) ^ (r : ℤ)) • H
    | .inr (.inr (.inl (_, i))) => if i = 0 then K₀ else K₁
    | .inr (.inr (.inr _)) => 1
  have key : ∀ u w, QuantumAffine.Rel C q u w →
      FreeAlgebra.lift ℂ g u = FreeAlgebra.lift ℂ g w := ?_
  · exact ⟨QuantumAffine.lift g key, fun r => by simp [x, freeX, g],
      fun r => by simp [x, freeX, g], fun r => by simp [h, freeH, g],
      by simp [k, freeK, g]⟩
  have hq₀ : (qPow C q 0 : ℂ) = Complex.I := by simp [qPow, C, q, CartanDatum.typeB2]
  have hq₁ : qPow C q 1 = -1 := by
    ext; simp [qPow, C, q, CartanDatum.typeB2]
  have hc : ∀ n : ℤ, FreeAlgebra.lift ℂ g (freeCPow n) = 1 := fun n => by
    unfold freeCPow freeC
    split <;> simp [g]
  have he : ∀ n : ℤ, ∀ s : ℤˣ, 0 ≤ (s : ℤ) * n →
      FreeAlgebra.lift ℂ g (freePhi C q s 0 n) = if n = 0 then K₀ else 0 := by
    intro n s hn
    rw [freePhi, if_pos hn]
    rcases eq_or_ne n 0 with rfl | h0
    · simp [expCoeff_zero, freeK, g]
    rw [map_mul, map_expCoeff, if_neg h0]
    have hz : (fun m : ℕ => FreeAlgebra.lift ℂ g (if hm : m = 0 then 0 else
        (((s : ℤ) : ℂ) * ((qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ))) •
          freeH 0 ⟨(s : ℤ) * m, mul_ne_zero s.ne_zero (Nat.cast_ne_zero.2 hm)⟩)) =
        fun _ => 0 := by
      funext m; split <;> simp [freeH, g]
    have h1 : ((s : ℤ) * n).toNat ≠ 0 := by
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp at hn ⊢ <;> omega
    have h2 : (PowerSeries.mk fun m : ℕ => if m = 0 then (0 : A) else 0) = 0 := by
      ext m; simp
    rw [hz, expCoeff, Finset.sum_eq_zero fun l _ => ?_, mul_zero]
    rw [h2]
    rcases l with _ | l <;> simp [h1]
  have he' : ∀ n : ℤ, ∀ s : ℤˣ,
      FreeAlgebra.lift ℂ g (freePhi C q s 0 n) = if n = 0 then K₀ else 0 := fun n s => by
    by_cases hn : 0 ≤ (s : ℤ) * n
    · exact he n s hn
    · rw [freePhi, if_neg hn, map_zero, if_neg fun h0 => hn (by simp [h0])]
  have hpow : ∀ n : ℤ, ((qPow C q 0 ^ (2 * n) : ℂˣ) : ℂ) = (-1) ^ n := fun n => by
    simp [hq₀, zpow_mul, Complex.I_sq]
  have hsign : ∀ n : ℤ, ((-1 : ℂ) ^ n) ^ 2 = 1 := fun n => by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; simp
  have heven : ∀ m : ℤ, qInt (qPow C q 0) (2 * m) = 0 := fun m => by
    refine (mul_eq_zero.1 ((sub_inv_mul_qInt (qPow C q 0) (2 * m)).trans ?_)).resolve_left ?_
    · rw [neg_mul_eq_mul_neg, hpow, hpow, zpow_neg, ← inv_zpow, inv_neg, inv_one, sub_self]
    · simp [Units.val_inv_eq_inv_val, hq₀, Complex.inv_I]
  have hC : C.cartan 0 0 = 2 * 1 ∧ C.cartan 0 1 = 2 * -1 ∧ C.cartan 1 0 = -1 ∧
      C.cartan 1 1 = 2 := by decide
  rintro u w (⟨s, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
    ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
    ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
    ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩)
  · simp [freeC, g]
  · simp [freeC, g]
  · fin_cases i <;> simp [freeK, g, hK₀, hK₁]
  · fin_cases i <;> fin_cases j <;> simp [freeK, g, hK]
  · fin_cases i <;> fin_cases j <;> simp [freeK, freeH, g, h₀H, h₁H]
  · rcases Int.units_eq_one_or s with rfl | rfl
    swap; · simp [freeX, g]
    simp only [map_mul, map_smul, Units.val_one, one_mul]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, hC, hpow, hq₁] <;>
      simp [freeK, freeX, g, h₀X, h₀Y, h₁X, h₁Y]
  · rw [map_sub, map_mul, map_mul, apply_ite (FreeAlgebra.lift ℂ g), map_zero, map_smul, map_sub,
      hc, hc, sub_self, smul_zero, ite_self]
    fin_cases i <;> fin_cases j <;> simp [freeH, g]
    simp [smul_smul, mul_comm]
  · have hr : ((r : ℤ) : ℂ) ≠ 0 := by exact_mod_cast r.2
    simp only [map_sub, map_mul, map_smul, hc, one_mul]
    rcases Int.units_eq_one_or s with rfl | rfl
    swap; · simp [freeH, freeX, g]
    fin_cases i
    · fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, hC, mul_left_comm _ (2 : ℤ), heven] <;>
        simp [freeH, g]
    · fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, hC, hq₁, qInt_neg_one_unit] <;>
        simp [freeH, freeX, g, smul_smul, ← smul_sub, hHX]
      · congr 1
        field_simp
        simp [hsign]
      · simp only [zpow_add₀ (show (-1 : ℂ) ≠ 0 by norm_num), zpow_mul]
        rw [mul_comm ((-1 : ℂ) ^ l), ← smul_sub, hHY, smul_smul, ← neg_smul,
          show ((-1 : ℂ) ^ (r : ℤ)) ^ (2 : ℤ) = 1 by simp [zpow_ofNat, hsign]]
        congr 1
        field_simp
  · rcases Int.units_eq_one_or s with rfl | rfl
    swap; · simp [freeX, g]
    simp only [map_sub, map_mul, map_smul, Units.val_one, one_mul]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, hC, hpow, hq₁] <;>
      simp [freeX, g, hXX, hXY, smul_smul, zpow_add₀]
  · fin_cases i
    · simp [freeX, g, hc, he']
    · simp [freeX, g, hq₁]
  · simp [freeX, g]
  · rcases Int.units_eq_one_or s with rfl | rfl
    swap; · simp [freeSerre, freeX, g]
    have hXXM : ∀ M, X * (X * M) = 0 := fun M => by rw [← mul_assoc, hXX, zero_mul]
    have hYXY : Y * (X * Y) = -(Y * (Y * X)) := by rw [hXY, mul_neg]
    have hXYY : X * (Y * Y) = Y * (Y * X) := by
      rw [← mul_assoc, hXY, neg_mul, mul_assoc, hXY, mul_neg, neg_neg]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    · have hm : C.serreExp 0 1 = 3 := by decide
      simp only [Fin.zero_eta, Fin.mk_one] at r ⊢
      generalize C.serreExp 0 1 = m at r hm
      subst hm
      simp [freeSerre, Finset.sum_range_succ, List.ofFn_succ, freeX, g, mul_assoc, hXX, hXXM]
    · have hm : C.serreExp 1 0 = 2 := by decide
      simp only [Fin.zero_eta, Fin.mk_one] at r ⊢
      generalize C.serreExp 1 0 = m at r hm
      subst hm
      rw [freeSerre, map_sum, map_zero]
      refine Finset.sum_eq_zero fun π _ => ?_
      simp [Finset.sum_range_succ, List.ofFn_succ, qBinomial, freeX, g, hq₁, mul_assoc, smul_smul,
        hYXY, hXYY]
      module

/-- Example. A module of type `B₂` at `q = i` (`q_0 = i`, `q_1 = -1`): the currents of the short
node are one nilpotent matrix, those of the long node a matrix of order three with signs, and
the two anticommute.  The relations between the nodes hold with the base `q_i` only. -/
theorem exists_rep_typeB2_I : ∃ f : QuantumAffine CartanDatum.typeB2
      (Units.mk0 Complex.I Complex.I_ne_zero) →ₐ[ℂ]
        Matrix (Fin 2) (Fin 2) (Matrix (Fin 3) (Fin 3) ℂ),
    (∀ r, f (x CartanDatum.typeB2 _ 1 0 r) = Matrix.single 0 1 1) ∧
      (∀ r : ℤ, f (x CartanDatum.typeB2 _ 1 1 r) = ((-1 : ℂ) ^ r) •
        Matrix.diagonal ![!![0, 1, 0; 0, 0, 1; 0, 0, 0], -!![0, 1, 0; 0, 0, 1; 0, 0, 0]]) ∧
      (∀ r, f (h CartanDatum.typeB2 _ 0 r) = 0) ∧
      f (k CartanDatum.typeB2 _ 1 0) =
        Matrix.diagonal ![Matrix.diagonal ![1, -1, 1], -Matrix.diagonal ![1, -1, 1]] := by
  let N : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 1; 0, 0, 0]
  let P : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, -1, 1]
  let D : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![0, 2, 4]
  have hDN : D * N - N * D = (-2 : ℂ) • N := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [D, N, Matrix.vecMul_diagonal]; norm_num
  have hPN : P * N = -(N * P) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [P, N, Matrix.vecMul_diagonal]
  have hPP : P * P = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [P]
  have hPD : P * D = D * P := by
    simp only [P, D, Matrix.diagonal_mul_diagonal]
    exact congrArg _ (funext fun p => mul_comm _ _)
  refine exists_algHom_typeB2_I (Matrix.single 0 1 1) (Matrix.diagonal ![N, -N])
    (Matrix.diagonal ![P, -P]) (Matrix.diagonal ![1, -1])
    (Matrix.diagonal ![D + (1 / 2 : ℂ) • 1, D - (1 / 2 : ℂ) • 1])
    (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals ext1 a b; fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_diagonal, hPP, hPN, add_mul, mul_add, sub_mul,
      mul_sub, hPD, ← hDN]
  all_goals module

/-- Example. At `q = 1` the raising part of the vector representation of `sp(4)`: a module of type
`B₂` in which the bracket of `h_{0,r}` with the current of the node `1` is `a_01 = -2` times it,
and in which the Serre relation for `(0, 1)` has length `1 - a_01 = 3` and no less. -/
theorem exists_rep_typeB2_one : ∃ f : QuantumAffine CartanDatum.typeB2 1 →ₐ[ℂ]
      Matrix (Fin 4) (Fin 4) ℂ,
    (∀ r, f (x CartanDatum.typeB2 1 1 0 r) = !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 0, 0]) ∧
      (∀ r, f (x CartanDatum.typeB2 1 1 1 r) = !![0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0]) ∧
      (∀ r, f (h CartanDatum.typeB2 1 0 r) = Matrix.diagonal ![1, -1, 1, -1]) ∧
      ∀ s, f (cHalf CartanDatum.typeB2 1 s) = 1 := by
  set C : CartanDatum (Fin 2) := CartanDatum.typeB2
  let E : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ := ![!![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 0, 0],
    !![0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0]]
  let H : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ :=
    ![Matrix.diagonal ![1, -1, 1, -1], Matrix.diagonal ![0, 1, -1, 0]]
  let g : Gen (Fin 2) → Matrix (Fin 4) (Fin 4) ℂ := fun a => match a with
    | .inl (s, i, _) => if s = 1 then E i else 0
    | .inr (.inl (i, _)) => H i
    | .inr (.inr _) => 1
  have key : ∀ u w, QuantumAffine.Rel C 1 u w →
      FreeAlgebra.lift ℂ g u = FreeAlgebra.lift ℂ g w := ?_
  · exact ⟨QuantumAffine.lift g key, fun r => by simp [x, freeX, g, E],
      fun r => by simp [x, freeX, g, E], fun r => by simp [h, freeH, g, H],
      fun s => by simp [cHalf, freeC, g]⟩
  have hq : ∀ i, qPow C (1 : ℂˣ) i = 1 := fun i => by simp [qPow]
  have hc : ∀ n : ℤ, FreeAlgebra.lift ℂ g (freeCPow n) = 1 := fun n => by
    unfold freeCPow freeC
    split <;> simp [g]
  have hHH : ∀ i j, H i * H j = H j * H i := fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp [H, mul_comm]
  have hHE : ∀ i j, H i * E j - E j * H i = (C.cartan i j : ℂ) • E j := fun i j => by
    ext a b
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [H, E, C, CartanDatum.typeB2, CartanMatrix.B, Matrix.vecMul_diagonal] <;> norm_num
  have hEE : ∀ i, E i * E i = 0 := fun i => by
    ext a b; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [E]
  have hYXY : E 1 * (E 0 * E 1) = 0 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [E]
  rintro u w (⟨s, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
    ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
    ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
    ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩)
  · simp [freeC, g]
  · simp [freeC, g]
  · simp [freeK, g]
  · simp [freeK, g]
  · simp [freeK, g]
  · simp [freeK, freeX, g, hq]
  · rw [map_sub, map_mul, map_mul, apply_ite (FreeAlgebra.lift ℂ g), map_zero, map_smul, map_sub,
      hc, hc, sub_self, smul_zero, ite_self]
    simp [freeH, g, hHH i j]
  · have hr : ((r : ℤ) : ℂ) ≠ 0 := by exact_mod_cast r.2
    simp only [map_sub, map_mul, map_smul, hc, one_mul, hq, qInt_one_unit]
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp only [freeH, freeX, FreeAlgebra.lift_ι_apply, g, if_true, hHE]
      congr 1
      push_cast
      field_simp
    · simp [freeH, freeX, g]
  · simp only [map_sub, map_mul, hq, one_zpow, Units.val_one, one_smul]
    simp [freeX, g]
  · simp [freeX, g, hq]
  · simp [freeX, g]
  · rcases Int.units_eq_one_or s with rfl | rfl
    swap; · simp [freeSerre, freeX, g]
    have hsq : ∀ (i : Fin 2) M, E i * (E i * M) = 0 := fun i M => by
      rw [← mul_assoc, hEE, zero_mul]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    · have hm : C.serreExp 0 1 = 3 := by decide
      simp only [Fin.zero_eta, Fin.mk_one] at r ⊢
      generalize C.serreExp 0 1 = m at r hm
      subst hm
      simp [freeSerre, Finset.sum_range_succ, List.ofFn_succ, freeX, g, mul_assoc, hEE, hsq]
    · have hm : C.serreExp 1 0 = 2 := by decide
      simp only [Fin.zero_eta, Fin.mk_one] at r ⊢
      generalize C.serreExp 1 0 = m at r hm
      subst hm
      simp [freeSerre, Finset.sum_range_succ, List.ofFn_succ, freeX, g, mul_assoc, hEE, hsq, hYXY]

section slTwo

variable (C : CartanDatum (Fin 1)) (q a : ℂˣ)
  (hv : (qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ) ≠ 0)

/-- Example. The evaluation module: the values of the generators. -/
theorem evalRep_values (r : ℤ) :
    evalRep C q a hv (x C q 1 0 r) = ((a ^ r : ℂˣ) : ℂ) • !![0, 1; 0, 0] ∧
      evalRep C q a hv (x C q (-1) 0 r) = ((a ^ r : ℂˣ) : ℂ) • !![0, 0; 1, 0] ∧
      evalRep C q a hv (k C q 1 0) =
        Matrix.diagonal ![(qPow C q 0 : ℂ), ((qPow C q 0)⁻¹ : ℂˣ)] ∧
      evalRep C q a hv (cHalf C q 1) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [evalRep, x, k, cHalf, freeX, freeK, freeC, evalGen]

/-- Value. On the evaluation module `φ^+_n` is `(v - v⁻¹) a^n diag (1, -1)` and `φ^-_{-n}` its
negative with `a^{-n}`, for `n ≥ 1`: the expansions of `v^{±1} (1 - v^{∓2} a u) / (1 - a u)`. -/
theorem evalRep_phi (n : ℕ) (hn : n ≠ 0) :
    evalRep C q a hv (phi C q 1 0 n) =
        (((qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ)) * ((a ^ (n : ℤ) : ℂˣ) : ℂ)) •
          Matrix.diagonal ![1, -1] ∧
      evalRep C q a hv (phi C q (-1) 0 (-(n : ℤ))) =
        (-((qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ)) * ((a ^ (-(n : ℤ)) : ℂˣ) : ℂ)) •
          Matrix.diagonal ![1, -1] := by
  constructor <;> rw [evalRep, phi, lift_mk, eval_freePhi] <;>
    rw [if_neg (by simp), if_neg (by simpa using hn)] <;> simp

include a hv in
/-- Example. The algebra of `sl(2)` is not trivial: `x^+_0` is not zero and does not commute with
`k` or with `x^-_0`. -/
theorem x_nontrivial :
    x C q 1 0 0 ≠ 0 ∧ k C q 1 0 * x C q 1 0 0 ≠ x C q 1 0 0 * k C q 1 0 ∧
      x C q 1 0 0 * x C q (-1) 0 0 ≠ x C q (-1) 0 0 * x C q 1 0 0 := by
  obtain ⟨h1, h2, h3, -⟩ := evalRep_values C q a hv 0
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · rw [e, map_zero] at h1
    have := congrFun (congrFun h1 0) 1
    simp at this
  · have := congrFun (congrFun (congrArg (evalRep C q a hv) e) 0) 1
    rw [map_mul, map_mul, h1, h3] at this
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    exact hv (by rw [Units.val_inv_eq_inv_val, ← this, sub_self])
  · have := congrFun (congrFun (congrArg (evalRep C q a hv) e) 0) 0
    rw [map_mul, map_mul, h1, h2] at this
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this

include hv in
/-- Example. The currents `x^+_r` are pairwise distinct when `a` is not a root of unity. -/
theorem x_injective (ha : ∀ n : ℤ, n ≠ 0 → a ^ n ≠ 1) :
    Function.Injective (x C q 1 0) := by
  intro r t e
  have h1 := (evalRep_values C q a hv r).1
  rw [e, (evalRep_values C q a hv t).1] at h1
  have := congrFun (congrFun h1 0) 1
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
    Matrix.cons_val_zero, mul_one] at this
  by_contra hne
  exact ha (t - r) (sub_ne_zero.2 (Ne.symm hne))
    (by rw [zpow_sub, Units.ext this, mul_inv_cancel])

include hv in
/-- Example. The two-dimensional module with `c^{1/2} = i`, a twist of the evaluation module: there
`x^+_r` is `i^r` times the raising matrix and `x^-_r` is `i^{-r}` times the lowering matrix. -/
theorem exists_rep_twisted : ∃ f : QuantumAffine C q →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
    f (cHalf C q 1) = Complex.I • 1 ∧
      f (k C q 1 0) = Matrix.diagonal ![(qPow C q 0 : ℂ), ((qPow C q 0)⁻¹ : ℂˣ)] ∧
      (∀ r : ℤ, f (x C q 1 0 r) = (Complex.I ^ r) • !![0, 1; 0, 0]) ∧
      ∀ r : ℤ, f (x C q (-1) 0 r) = (Complex.I ^ (-r)) • !![0, 0; 1, 0] := by
  let p : ℤ → ℂˣ := fun r => if 0 < r then 1 else -1
  let g : Gen (Fin 1) → Matrix (Fin 2) (Fin 2) ℂ := fun z => match z with
    | .inl (s, _, r) =>
      (Complex.I ^ ((s : ℤ) * r)) • (if s = 1 then !![0, 1; 0, 0] else !![0, 0; 1, 0])
    | .inr (.inl (i, r)) => evalGen C q (p r) (.inr (.inl (i, r)))
    | .inr (.inr (.inl z)) => evalGen C q 1 (.inr (.inr (.inl z)))
    | .inr (.inr (.inr s)) => (((s : ℤ) : ℂ) * Complex.I) • 1
  have key : ∀ u w, QuantumAffine.Rel C q u w →
      FreeAlgebra.lift ℂ g u = FreeAlgebra.lift ℂ g w := ?_
  · refine ⟨QuantumAffine.lift g key, by simp [cHalf, freeC, g], by simp [k, freeK, g, evalGen],
      fun r => by simp [x, freeX, g], fun r => by simp [x, freeX, g]⟩
  have hc : ∀ n : ℤ, FreeAlgebra.lift ℂ g (freeCPow n) = (Complex.I ^ n) • 1 := by
    intro n
    unfold freeCPow freeC
    split
    · next h =>
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
      simp [g, smul_pow]
    · next h =>
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨n.natAbs, by omega⟩
      simp [g, zpow_neg, ← inv_pow, Complex.inv_I, smul_pow, -neg_smul]
  have hP : ∀ (s : ℤˣ) (n : ℤ), FreeAlgebra.lift ℂ g (freePhi C q s 0 n) =
      FreeAlgebra.lift ℂ (evalGen C q (if s = 1 then 1 else -1)) (freePhi C q s 0 n) := by
    intro s n
    rw [freePhi]
    split
    · rw [map_mul, map_mul, map_expCoeff, map_expCoeff]
      congr 1
      · simp [freeK, g, evalGen]
      · congr 1
        funext m
        split
        · simp
        · next hm =>
          rw [map_smul, map_smul]
          congr 1
          have : p ((s : ℤ) * m) = if s = 1 then 1 else -1 := by
            rcases Int.units_eq_one_or s with rfl | rfl <;> simp [p, hm, Nat.pos_of_ne_zero]
          simp only [freeH, FreeAlgebra.lift_ι_apply, g, this]
    · simp
  have hd : C.cartan 0 0 = 2 := C.cartan_diag 0
  have he := fun b => evalGen_rel (C := C) (q := q) b hv
  have h4 : ∀ m n k : ℤ, m = n + 4 * k → Complex.I ^ m = Complex.I ^ n := by
    rintro _ n k rfl
    rw [zpow_add₀ Complex.I_ne_zero, zpow_mul]
    simp [zpow_ofNat, Complex.I_pow_four]
  have h2 : ∀ n : ℤ, (-1 : ℂ) ^ n = Complex.I ^ (2 * n) := fun n => by
    rw [zpow_mul]
    simp [zpow_ofNat]
  set v := qPow C q 0 with hvdef
  rintro u w (⟨s, rfl, rfl⟩ | ⟨z, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
    ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
    ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
    ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩)
  · rcases Int.units_eq_one_or s with rfl | rfl <;>
      simp [freeC, g, smul_smul, Complex.I_mul_I]
  · simp [freeC, g]
  · have := he 1 (freeK s i * freeK (-s) i) 1 (.inr <| .inr <| .inl ⟨s, i, rfl, rfl⟩)
    simpa [freeK, g] using this
  · rw [Fin.eq_zero i, Fin.eq_zero j]
  · simp only [Fin.eq_zero i, Fin.eq_zero j, freeK, freeH, map_mul, FreeAlgebra.lift_ι_apply, g,
      evalGen, mul_smul_comm, smul_mul_assoc, Matrix.diagonal_mul_diagonal]
    congr 2
    funext p
    exact mul_comm _ _
  · have := he 1 (freeK 1 i * freeX s j 0) _
      (.inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨s, i, j, 0, rfl, rfl⟩)
    simp only [freeK, freeX, map_mul, map_smul, FreeAlgebra.lift_ι_apply, g, evalGen, zpow_zero,
      Units.val_one, one_smul, mul_smul_comm, smul_mul_assoc] at this ⊢
    rw [this, smul_comm]
  · have h0 : Complex.I ^ (2 * (r : ℤ)) = Complex.I ^ (-(2 * (r : ℤ))) := h4 _ _ r (by ring)
    simp only [apply_ite (FreeAlgebra.lift ℂ g), map_sub, map_mul, map_smul, map_zero, hc, h0,
      sub_self, smul_zero, ite_self]
    simp [freeH, g, evalGen, Fin.eq_zero i, Fin.eq_zero j, smul_smul, mul_comm]
  · have := he (p r) (freeH i r * freeX s j 0 - freeX s j 0 * freeH i r) _
      (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨s, i, j, r, 0, rfl, rfl⟩)
    simp only [map_sub, map_mul, map_smul, eval_freeCPow, hc] at this ⊢
    set E : Matrix (Fin 2) (Fin 2) ℂ := if s = 1 then !![0, 1; 0, 0] else !![0, 0; 1, 0] with hE
    have hg : ∀ m, FreeAlgebra.lift ℂ g (freeX s j m) = (Complex.I ^ ((s : ℤ) * m)) • E :=
      fun m => by simp [freeX, g, hE]
    have hg' : ∀ m, FreeAlgebra.lift ℂ (evalGen C q (p r)) (freeX s j m) =
        (((p r) ^ m : ℂˣ) : ℂ) • E := fun m => by simp [freeX, evalGen, hE]
    have hh : FreeAlgebra.lift ℂ g (freeH i r) =
        FreeAlgebra.lift ℂ (evalGen C q (p r)) (freeH i r) := by simp [freeH, g]
    have hp : ((p r ^ ((r : ℤ) + 0) : ℂˣ) : ℂ) * Complex.I ^ ((s : ℤ) * l) =
        Complex.I ^ (-((s : ℤ) * |(r : ℤ)|)) * Complex.I ^ ((s : ℤ) * (r + l)) := by
      rw [add_zero, ← zpow_add₀ Complex.I_ne_zero]
      rcases lt_or_gt_of_ne r.2 with hr | hr
      · have h1 : ((p r ^ (r : ℤ) : ℂˣ) : ℂ) = Complex.I ^ (2 * (r : ℤ)) := by
          rw [show p r = -1 from if_neg hr.not_gt, ← h2]
          simp
        rw [h1, abs_of_neg hr, ← zpow_add₀ Complex.I_ne_zero]
        rcases Int.units_eq_one_or s with rfl | rfl
        · exact h4 _ _ 0 (by push_cast; ring)
        · exact h4 _ _ r (by push_cast; ring)
      · rw [show p r = 1 from if_pos hr, abs_of_pos hr, one_zpow, Units.val_one, one_mul]
        congr 1
        ring
    rw [hg', hg', zpow_zero, Units.val_one, one_smul, one_mul] at this
    rw [hg, hg, hh, mul_smul_comm, smul_mul_assoc, ← smul_sub, this, smul_mul_assoc, one_mul,
      smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    linear_combination (((s : ℤ) : ℂ) * ((r : ℤ) : ℂ)⁻¹ *
      qInt (qPow C q i) ((r : ℤ) * C.cartan i j)) * hp
  · rcases Int.units_eq_one_or s with rfl | rfl <;> simp [freeX, g]
  · have hx : FreeAlgebra.lift ℂ g (freeX 1 i r * freeX (-1) i l - freeX (-1) i l * freeX 1 i r) =
        (Complex.I ^ (r - l)) • Matrix.diagonal ![1, -1] := by
      rw [sub_eq_add_neg r, zpow_add₀ Complex.I_ne_zero]
      ext b c
      fin_cases b <;> fin_cases c <;> simp [freeX, g, mul_comm]
    have hplus := (hP 1 (r + l)).trans (eval_freePhi _ 1 (r + l))
    have hminus := (hP (-1) (r + l)).trans (eval_freePhi _ (-1) (r + l))
    rw [← hvdef] at hplus hminus
    rw [hx, map_smul, map_sub, map_mul, map_mul, hc, hc, Fin.eq_zero i, hplus, hminus, ← hvdef]
    rcases lt_trichotomy (r + l) 0 with h0 | h0 | h0
    · have h1 : Complex.I ^ (r - l) = Complex.I ^ (l - r) * (-1 : ℂ) ^ (r + l) := by
        rw [h2, ← zpow_add₀ Complex.I_ne_zero]
        exact h4 _ _ (-l) (by ring)
      generalize (v : ℂ) - (v⁻¹ : ℂˣ) = c at hv
      simp [h0, h0.ne, if_neg (by omega : ¬-l < r), smul_smul, hv, h1, mul_comm, mul_left_comm]
    · have h1 : Complex.I ^ (l - r) = Complex.I ^ (r - l) := h4 _ _ l (by omega)
      have h3 : evalGen C q 1 (.inr (.inr (.inl (1, 0)))) -
          evalGen C q (-1) (.inr (.inr (.inl (-1, 0)))) =
            ((v : ℂ) - (v⁻¹ : ℂˣ)) • Matrix.diagonal ![1, -1] := by
        ext b c
        fin_cases b <;> fin_cases c <;> simp [evalGen, hvdef]
      simp only [h0, h1, mul_zero, lt_self_iff_false, if_false, if_true, smul_mul_assoc, one_mul,
        ← smul_sub]
      rw [if_neg (by decide), h3, smul_smul, smul_smul, mul_right_comm, inv_mul_cancel₀ hv, one_mul]
    · generalize (v : ℂ) - (v⁻¹ : ℂˣ) = c at hv
      simp [h0.ne', h0.not_gt, (by omega : -l < r), smul_smul, hv, mul_comm]
  · exact absurd (Subsingleton.elim i j) hij
  · exact absurd (Subsingleton.elim i j) hij

end slTwo

end QuantumAffineSanity

end QuantumGroup
