import Canon.Published.Hecke.LimitStar
import Canon.Hecke.Star.Sanity

/-!
# Tests for the star structure on the inductive limit of the complex Hecke algebras

* Examples: for every `q ≠ -1` that is real or of modulus one the limit has exactly one star
  structure.
* A map on the limit is a star structure exactly when it is a conjugate-linear involutive
  anti-automorphism that fixes every idempotent generator `e_i`.
* Values: a star structure fixes the generators `g_i` for real `q`, and inverts them for `q` of
  modulus one.
* Non-examples: the identity, and every map for the parameter `q = 2 i`.
-/

namespace Published.Hecke.LimitStarSanity

open HeckeAlgebraB HeckeAlgebraB.Sanity.Star

open scoped ComplexConjugate

variable {q : ℂ} {s : Limit ℂ (q - 1) q → Limit ℂ (q - 1) q}

/-! ### Examples -/

/-- Example. For `q ≠ -1` real or of modulus one, the limit has exactly one star structure. -/
theorem existsUnique_isLimitStarStructure (hq : 1 + q ≠ 0)
    (hβ : conj q = q ∨ q * conj q = 1) :
    ∃! s : Limit ℂ (q - 1) q → Limit ℂ (q - 1) q, IsLimitStarStructure q s := by
  obtain ⟨S, hS, huniq⟩ := existsUnique_limit q hq hβ
  refine ⟨S, fun n => ⟨_, isStarStructure_starAnti q hq hβ n,
    hS n _ (isStarStructure_starAnti q hq hβ n)⟩, fun S' hS' => huniq S' fun n t ht x => ?_⟩
  obtain ⟨t', ht', h⟩ := hS' n
  rw [h x, isStarStructure_unique hq ht' ht]

/-- Example. There is a star structure on the limit at the fourth root of unity `q = i`. -/
theorem exists_isLimitStarStructure_I :
    ∃ s : Limit ℂ (Complex.I - 1) Complex.I → Limit ℂ (Complex.I - 1) Complex.I,
      IsLimitStarStructure Complex.I s := by
  refine (existsUnique_isLimitStarStructure ?_ (Or.inr (by simp))).exists
  intro h
  simpa using congrArg Complex.re h

/-! ### Properties -/

/-- Property. A star structure on the limit is additive. -/
theorem map_add (h : IsLimitStarStructure q s) (u v : Limit ℂ (q - 1) q) :
    s (u + v) = s u + s v := by
  obtain ⟨n, x, y, rfl, rfl⟩ := exists_toLimit_eq₂ (q - 1) q u v
  obtain ⟨t, ht, hs⟩ := h n
  rw [← _root_.map_add, hs, hs, hs, ht.1, _root_.map_add]

/-- Property. A star structure on the limit is conjugate-linear. -/
theorem map_smul (h : IsLimitStarStructure q s) (c : ℂ) (u : Limit ℂ (q - 1) q) :
    s (c • u) = conj c • s u := by
  obtain ⟨n, x, rfl⟩ := exists_toLimit_eq (q - 1) q u
  obtain ⟨t, ht, hs⟩ := h n
  rw [← _root_.map_smul, hs, hs, ht.2.1, _root_.map_smul]

/-- Property. A star structure on the limit reverses products. -/
theorem map_mul (h : IsLimitStarStructure q s) (u v : Limit ℂ (q - 1) q) :
    s (u * v) = s v * s u := by
  obtain ⟨n, x, y, rfl, rfl⟩ := exists_toLimit_eq₂ (q - 1) q u v
  obtain ⟨t, ht, hs⟩ := h n
  rw [← _root_.map_mul, hs, hs, hs, ht.2.2.1, _root_.map_mul]

/-- Property. A star structure on the limit is an involution. -/
theorem involutive (h : IsLimitStarStructure q s) : Function.Involutive s := by
  intro u
  obtain ⟨n, x, rfl⟩ := exists_toLimit_eq (q - 1) q u
  obtain ⟨t, ht, hs⟩ := h n
  rw [hs, hs, ht.2.2.2.1 x]

/-- Property. A star structure on the limit fixes the idempotent generators. -/
theorem map_idem (h : IsLimitStarStructure q s) (n : ℕ) (i : Fin (n - 1)) :
    s (toLimit (q - 1) q n (idem q i)) = toLimit (q - 1) q n (idem q i) := by
  obtain ⟨t, ht, hs⟩ := h n
  rw [hs, ht.2.2.2.2]

/-- Property. For `q ≠ -1`, a map on the limit is a star structure exactly when it is a
conjugate-linear involutive anti-automorphism that fixes every idempotent generator. -/
theorem isLimitStarStructure_iff (hq : 1 + q ≠ 0) :
    IsLimitStarStructure q s ↔
      (∀ u v, s (u + v) = s u + s v) ∧ (∀ (c : ℂ) (u), s (c • u) = conj c • s u) ∧
        (∀ u v, s (u * v) = s v * s u) ∧ Function.Involutive s ∧
        ∀ (n : ℕ) (i : Fin (n - 1)),
          s (toLimit (q - 1) q n (idem q i)) = toLimit (q - 1) q n (idem q i) := by
  refine ⟨fun h => ⟨map_add h, map_smul h, map_mul h, involutive h, map_idem h⟩, ?_⟩
  rintro ⟨hadd, hsmul, hmul, hinv, hfix⟩ n
  have h1 : s 1 = 1 := by
    have h := hmul (s 1) 1
    rw [mul_one, hinv 1, mul_one] at h
    exact h.symm
  have hsub (u v : Limit ℂ (q - 1) q) : s (u - v) = s u - s v := by
    have h := hadd (u - v) v
    rw [sub_add_cancel] at h
    rw [h, add_sub_cancel_right]
  have hT (i : Fin (n - 1)) : ∃ y, s (toLimit (q - 1) q n (T (q - 1) q i)) =
      toLimit (q - 1) q n y := by
    refine ⟨conj q • 1 - conj (1 + q) • idem q i, ?_⟩
    rw [Quadratic.eq_sub_smul_idemOf hq (T (q - 1) q i)]
    change s (toLimit (q - 1) q n (q • 1 - (1 + q) • idem q i)) = _
    rw [_root_.map_sub, _root_.map_smul, _root_.map_smul, hsub, hsmul, hsmul, hfix,
      _root_.map_one, h1, _root_.map_sub, _root_.map_smul, _root_.map_smul, _root_.map_one]
  have hex (x : HeckeAlgebraB ℂ (q - 1) q n) :
      ∃ y, s (toLimit (q - 1) q n x) = toLimit (q - 1) q n y := by
    induction x using Induced.induction_left with
    | h1 => exact ⟨1, by rw [_root_.map_one, h1]⟩
    | hadd x y hx hy =>
      obtain ⟨x', hx⟩ := hx
      obtain ⟨y', hy⟩ := hy
      exact ⟨x' + y', by rw [_root_.map_add, hadd, hx, hy, _root_.map_add]⟩
    | hsmul r x hx =>
      obtain ⟨x', hx⟩ := hx
      exact ⟨conj r • x', by rw [_root_.map_smul, hsmul, hx, _root_.map_smul]⟩
    | hmul i x hx =>
      obtain ⟨x', hx⟩ := hx
      obtain ⟨y, hy⟩ := hT i
      exact ⟨x' * y, by rw [_root_.map_mul, hmul, hx, hy, _root_.map_mul]⟩
  choose t ht using hex
  have inj := toLimit_injective (q - 1) q n
  refine ⟨t, ⟨fun x y => inj ?_, fun c x => inj ?_, fun x y => inj ?_, fun x => inj ?_,
    fun i => inj ?_⟩, ht⟩
  · rw [← ht, _root_.map_add, hadd, ht, ht, _root_.map_add]
  · rw [← ht, _root_.map_smul, hsmul, ht, _root_.map_smul]
  · rw [← ht, _root_.map_mul, hmul, ht, ht, _root_.map_mul]
  · rw [← ht, ← ht, hinv]
  · rw [← ht, hfix]

/-- Value. For a real parameter `q ≠ -1`, a star structure on the limit fixes the generators. -/
theorem map_T_of_real (hq : 1 + q ≠ 0) (hr : conj q = q) (h : IsLimitStarStructure q s) (n : ℕ)
    (i : Fin (n - 1)) :
    s (toLimit (q - 1) q n (T (q - 1) q i)) = toLimit (q - 1) q n (T (q - 1) q i) := by
  obtain ⟨t, ht, hs⟩ := h n
  rw [hs, map_T hq ht, hr]
  exact congrArg _ (Quadratic.eq_sub_smul_idemOf hq (T (q - 1) q i)).symm

/-- Value. For `q ≠ -1` of modulus one, a star structure on the limit sends every generator to its
inverse. -/
theorem map_T_mul_of_unitary (hq : 1 + q ≠ 0) (h1 : q * conj q = 1)
    (h : IsLimitStarStructure q s) (n : ℕ) (i : Fin (n - 1)) :
    s (toLimit (q - 1) q n (T (q - 1) q i)) * toLimit (q - 1) q n (T (q - 1) q i) = 1 := by
  obtain ⟨t, ht, hs⟩ := h n
  rw [hs, ← _root_.map_mul, Sanity.Star.map_T_mul_of_unitary hq h1 ht, _root_.map_one]

/-! ### Non-examples -/

/-- Non-example. The identity of the limit is not a star structure: it is not
conjugate-linear. -/
theorem not_isLimitStarStructure_id : ¬ IsLimitStarStructure q id := by
  intro h
  obtain ⟨t, ht, hs⟩ := h 0
  have : t = id := funext fun x => (toLimit_injective (q - 1) q 0 (hs x)).symm
  exact not_isStarStructure_id q 0 (this ▸ ht)

/-- Non-example. At `q = 2 i`, neither real nor of modulus one, no map on the limit is a star
structure. -/
theorem not_isLimitStarStructure_two_mul_I
    (s : Limit ℂ (2 * Complex.I - 1) (2 * Complex.I) →
      Limit ℂ (2 * Complex.I - 1) (2 * Complex.I)) :
    ¬ IsLimitStarStructure (2 * Complex.I) s := by
  intro h
  obtain ⟨t, ht, -⟩ := h 3
  exact not_isStarStructure_two_mul_I t ht

end Published.Hecke.LimitStarSanity
