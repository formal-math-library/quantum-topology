import Canon.Published.Garside.GreedyProduct
import Canon.Published.Garside.Monoid.Sanity

/-!
# Tests for the greedy multiplication of simple elements

* In a Garside monoid the greedy step can be carried out, its outcome is unique, and it turns a pair
  of simple elements into the pair with the same product whose first entry is as large as possible.
  It changes nothing exactly when the pair is in normal form.
* The domino rule: passing a simple element through a list in normal form gives the normal form of
  the product.
* Passing `1` through `2 + 1` in the natural numbers with the Garside element `2` gives `2 + 2 + 0`.
* Passing a generator `σ i` of the positive braid monoid through `σ j, σ j` changes nothing for
  `i = j` and gives `σ i σ j, σ j, 1` for `i ≠ j`.
-/

namespace Published.Garside.GreedyProductSanity

open Braid MonoidSanity Multiplicative
open Published3 (IsGarsideElement IsGarsideMonoid)

variable {M : Type*} [Monoid M] {Δ a b a' b' : M}

/-- The greedy step does not change the product. -/
theorem mul_eq (h : IsGreedyStep Δ a b a' b') : a' * b' = a * b := by
  obtain ⟨s, rfl, rfl, -, -⟩ := h
  exact mul_assoc _ _ _

/-- In a right LCM monoid a left factor can be cancelled in a divisibility. -/
theorem dvd_of_mul_dvd_mul_left (hM : IsRightLCMMonoid M) {a x y : M} (h : a * x ∣ a * y) :
    x ∣ y := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, hM.left_cancel a _ _ (by rw [hd, mul_assoc])⟩

/-- In a Garside monoid the greedy step can be carried out for every simple element `a`. -/
theorem exists_isGreedyStep (hM : IsGarsideMonoid M) (ha : a ∣ Δ) (b : M) :
    ∃ a' b' : M, IsGreedyStep Δ a b a' b' := by
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨L, hL⟩ := hM.left_lattice
  obtain ⟨b', hb'⟩ := (hL _ _).1 (L.inf_le_right c b)
  exact ⟨a * L.inf c b, b', L.inf c b, rfl, hb',
    mul_dvd_mul_left a ((hL _ _).1 (L.inf_le_left c b)), fun t htb ht =>
      (hL _ _).1 (L.le_inf t c b ((hL _ _).2
        (dvd_of_mul_dvd_mul_left (isRightLCMMonoid_of_isGarsideMonoid hM) ht)) ((hL _ _).2 htb))⟩

/-- In a right LCM monoid, such as a Garside monoid, the greedy step turns `(a, b)` into the pair
`(a', b')` with the same product in which `a'` is the greatest common left divisor of `Δ` and this
product. -/
theorem isGreedyStep_iff (hM : IsRightLCMMonoid M) (ha : a ∣ Δ) :
    IsGreedyStep Δ a b a' b' ↔
      a' * b' = a * b ∧ a' ∣ Δ ∧ ∀ x : M, x ∣ Δ → x ∣ a * b → x ∣ a' := by
  constructor
  · intro h
    refine ⟨mul_eq h, ?_⟩
    obtain ⟨s, rfl, rfl, hs, hmax⟩ := h
    refine ⟨hs, fun x hx hxab => ?_⟩
    obtain ⟨m, ⟨t, rfl⟩, hxm, hm⟩ := hM.exists_lcm a x Δ ha hx
    exact hxm.trans (mul_dvd_mul_left a (hmax t
      (dvd_of_mul_dvd_mul_left hM (hm _ (Dvd.intro _ rfl) hxab)) (hm Δ ha hx)))
  · rintro ⟨h, ha', hmax⟩
    obtain ⟨s, rfl⟩ := hmax a ha (Dvd.intro b rfl)
    refine ⟨s, rfl, hM.left_cancel a _ _ (by rw [← h, mul_assoc]), ha', fun t ht hat => ?_⟩
    exact dvd_of_mul_dvd_mul_left hM (hmax _ hat (mul_dvd_mul_left a ht))

/-- In a Garside monoid the outcome of a greedy step is unique. -/
theorem isGreedyStep_unique (hM : IsGarsideMonoid M) {a'' b'' : M} (h : IsGreedyStep Δ a b a' b')
    (h' : IsGreedyStep Δ a b a'' b'') : a' = a'' ∧ b' = b'' := by
  obtain ⟨s, rfl, rfl, hs, hmax⟩ := h
  obtain ⟨t, rfl, ht, hat, hmax'⟩ := h'
  obtain rfl := dvd_antisymm_of_isAtomicMonoid hM.atomic (hmax' s (Dvd.intro _ rfl) hs)
    (hmax t (Dvd.intro _ ht.symm) hat)
  exact ⟨rfl, (isRightLCMMonoid_of_isGarsideMonoid hM).left_cancel s _ _ ht⟩

/-- If the product `a * b` is simple, then the greedy step moves the whole factor `b`. -/
theorem isGreedyStep_of_mul_dvd (h : a * b ∣ Δ) : IsGreedyStep Δ a b (a * b) 1 :=
  ⟨b, rfl, (mul_one b).symm, h, fun _ ht _ => ht⟩

/-- The greedy step moves nothing exactly when the list `[a, b]` is in normal form. -/
theorem isGreedyStep_self_iff (hM : IsGarsideMonoid M) (hΔ : IsGarsideElement Δ) (ha : a ∣ Δ)
    (hb : b ∣ Δ) : IsGreedyStep Δ a b a b ↔ IsNormalForm Δ [a, b] := by
  rw [isGreedyStep_iff (isRightLCMMonoid_of_isGarsideMonoid hM) ha, isNormalForm_cons_iff,
    isNormalForm_cons_iff]
  simp only [List.prod_cons, List.prod_nil, mul_one, isNormalForm_nil hM hΔ, and_true, true_and]
  exact ⟨fun h => ⟨h, hb, fun _ _ hx => hx⟩, fun h => h.1⟩

/-- Passing an element through a list does not change the product. -/
theorem prod_eq {l l' : List M} (h : IsGreedyProduct Δ a l l') : l'.prod = a * l.prod := by
  induction h with
  | nil a => rw [List.prod_singleton, List.prod_nil, mul_one]
  | cons hs _ ih => rw [List.prod_cons, List.prod_cons, ih, ← mul_assoc, ← mul_assoc, mul_eq hs]

/-- Passing an element through a list makes the list longer by one entry. -/
theorem length_eq {l l' : List M} (h : IsGreedyProduct Δ a l l') : l'.length = l.length + 1 := by
  induction h with
  | nil a => rfl
  | cons _ _ ih => rw [List.length_cons, List.length_cons, ih]

/-- In a Garside monoid a factor of a simple element is simple. -/
theorem dvd_of_mul_dvd (hΔ : IsGarsideElement Δ) {x y : M} (h : x * y ∣ Δ) : y ∣ Δ := by
  obtain ⟨c, hc⟩ := (hΔ.dvd_iff _).1 h
  exact (hΔ.dvd_iff y).2 ⟨c * x, by rw [mul_assoc, ← hc]⟩

/-- In a Garside monoid a simple element can be passed through every list of simple elements. -/
theorem exists_isGreedyProduct (hM : IsGarsideMonoid M) (hΔ : IsGarsideElement Δ) (ha : a ∣ Δ)
    {l : List M} (hl : ∀ b ∈ l, b ∣ Δ) : ∃ l' : List M, IsGreedyProduct Δ a l l' := by
  induction l generalizing a with
  | nil => exact ⟨[a], .nil a⟩
  | cons b l ih =>
    obtain ⟨a', b', h⟩ := exists_isGreedyStep hM ha b
    have hb' : b' ∣ Δ := by
      obtain ⟨s, -, hs, -⟩ := h
      exact dvd_of_mul_dvd hΔ (hs ▸ hl b List.mem_cons_self)
    obtain ⟨l', hl'⟩ := ih hb' fun c hc => hl c (List.mem_cons_of_mem b hc)
    exact ⟨a' :: l', .cons h hl'⟩

/-- In a Garside monoid the outcome of passing an element through a list is unique. -/
theorem isGreedyProduct_unique (hM : IsGarsideMonoid M) {l l' l'' : List M}
    (h : IsGreedyProduct Δ a l l') (h' : IsGreedyProduct Δ a l l'') : l' = l'' := by
  induction h generalizing l'' with
  | nil a =>
    cases h'
    rfl
  | cons hs _ ih =>
    cases h' with
    | cons hs' hl' =>
      obtain ⟨rfl, rfl⟩ := isGreedyStep_unique hM hs hs'
      rw [ih hl']

/-- **The domino rule.** Passing a simple element `a` through a list in normal form gives the
normal form of the product. -/
theorem isNormalForm (ha : a ∣ Δ) {l l' : List M} (hl : IsNormalForm Δ l)
    (h : IsGreedyProduct Δ a l l') : IsNormalForm Δ l' := by
  have hM := hl.isGarsideMonoid
  have hΔ := hl.isGarsideElement
  induction h with
  | nil a => exact isNormalForm_cons_iff.2 ⟨⟨ha, fun x _ hx => by simpa using hx⟩, hl⟩
  | @cons a b a' b' l l' hs hl' ih =>
    rw [isNormalForm_cons_iff] at hl ⊢
    obtain ⟨s, rfl, rfl, has, hmax⟩ := hs
    refine ⟨⟨has, fun x hx hx' => ?_⟩, ih (dvd_of_mul_dvd hΔ hl.1.1) hl.2⟩
    have hM' := isRightLCMMonoid_of_isGarsideMonoid hM
    obtain ⟨m, ⟨t, rfl⟩, hxm, hm⟩ := hM'.exists_lcm a x Δ ha hx
    have hat : a * t ∣ Δ := hm Δ ha hx
    refine hxm.trans (mul_dvd_mul_left a (hmax t (hl.1.2 t (dvd_of_mul_dvd hΔ hat) ?_) hat))
    refine dvd_of_mul_dvd_mul_left hM' (hm _ (Dvd.intro _ rfl) ?_)
    rwa [prod_eq hl', mul_assoc a s, ← mul_assoc s] at hx'

/-- Passing `1` through the normal form `2 + 1` of the natural number `3` with respect to the
Garside element `2` gives the normal form `2 + 2` of `4`, followed by `0`. -/
theorem isGreedyProduct_nat :
    IsGreedyProduct (ofAdd 2) (ofAdd 1) [ofAdd 2, ofAdd 1] [ofAdd 2, ofAdd 2, ofAdd 0] := by
  refine .cons ⟨ofAdd 1, rfl, rfl, dvd_rfl, fun t _ ht => ?_⟩
    (.cons (isGreedyStep_of_mul_dvd (a := ofAdd 1) (b := ofAdd 1) dvd_rfl) (.nil _))
  rw [dvd_nat_iff, toAdd_mul] at ht
  rw [dvd_nat_iff]
  simp only [toAdd_ofAdd] at ht ⊢
  omega

/-- Passing a generator of the positive braid monoid through two copies of it changes nothing. -/
theorem isGreedyProduct_σ_self {n : ℕ} {Δ : PositiveBraidMonoid n}
    (hΔ : PositiveBraidMonoid.toBraidGroup n Δ = garside n) (i : Fin (n - 1)) :
    IsGreedyProduct Δ (.σ i) [.σ i, .σ i] [.σ i, .σ i, .σ i] := by
  have hi : PositiveBraidMonoid.σ i ∣ Δ := (isNormalForm_cons_iff.1 (isNormalForm_σ_σ hΔ i)).1.1
  have h := isNormalForm_σ_σ hΔ i
  have h := (isGreedyStep_self_iff h.isGarsideMonoid h.isGarsideElement hi hi).2 h
  exact .cons h (.cons h (.nil _))

/-- Passing a generator of the positive braid monoid through two copies of another one moves one of
these to the left. -/
theorem isGreedyProduct_σ {n : ℕ} {Δ : PositiveBraidMonoid n}
    (hΔ : PositiveBraidMonoid.toBraidGroup n Δ = garside n) {i j : Fin (n - 1)} (hij : i ≠ j) :
    IsGreedyProduct Δ (.σ i) [.σ j, .σ j] [.σ i * .σ j, .σ j, 1] := by
  have h : PositiveBraidMonoid.σ i * PositiveBraidMonoid.σ j ∣ Δ := by
    rw [PositiveBraidMonoid.dvd_iff_inv_mul_mem, map_mul, PositiveBraidMonoid.toBraidGroup_σ,
      PositiveBraidMonoid.toBraidGroup_σ, hΔ]
    exact (σ_mul_σ_mem_simples hij).2
  have hj : PositiveBraidMonoid.σ j ∣ Δ := (isNormalForm_cons_iff.1 (isNormalForm_σ_σ hΔ j)).1.1
  refine .cons (isGreedyStep_of_mul_dvd h) (.cons ?_ (.nil _))
  simpa using isGreedyStep_of_mul_dvd (a := 1) (b := PositiveBraidMonoid.σ j) (by simpa using hj)

end Published.Garside.GreedyProductSanity
