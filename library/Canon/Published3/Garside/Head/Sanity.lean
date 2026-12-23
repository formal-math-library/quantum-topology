import Canon.Garside.Basic
import Canon.Published3.Garside.GarsideMonoid
import Canon.Published3.Garside.Head
import Mathlib.Algebra.FreeMonoid.Basic

/-!
# Tests for heads and tails

* In a Garside monoid with the divisors of a Garside element `Δ` as simple elements, every element
  has exactly one head, the greatest common left divisor with `Δ`, and exactly one tail.
* In the monoid of natural numbers with simple elements up to `n` the head of `k` is the smaller of
  `k` and `n`.
* In a free monoid with the letters as simple elements the head is the first letter and the right
  head is the last letter; the empty word has none.
* A pair of simple elements of a group is left-weighted when the first is the head of the product.
* The right head is the head in the opposite monoid.
-/

namespace Published3.HeadSanity

open Multiplicative

variable {M : Type*} [Monoid M]

/-- Where left divisibility is antisymmetric, the head is unique. -/
theorem isHead_unique {S : Set M} (h : ∀ a b : M, a ∣ b → b ∣ a → a = b) {s s' x : M}
    (hs : IsHead S s x) (hs' : IsHead S s' x) : s = s' :=
  h s s' (hs'.dvd_of_dvd s hs.mem hs.dvd) (hs.dvd_of_dvd s' hs'.mem hs'.dvd)

/-- In a Garside monoid the head is the greatest common left divisor with the Garside element. -/
theorem isHead_iff_eq_inf {Δ : M} (L : Lattice M) (hL : ∀ a b : M, a ≤ b ↔ a ∣ b) (s x : M) :
    IsHead {a | a ∣ Δ} s x ↔ s = x ⊓ Δ := by
  constructor
  · intro h
    refine le_antisymm (le_inf ((hL _ _).2 h.dvd) ((hL _ _).2 h.mem)) ((hL _ _).2 ?_)
    exact h.dvd_of_dvd _ ((hL _ _).1 inf_le_right) ((hL _ _).1 inf_le_left)
  · rintro rfl
    exact ⟨(hL _ _).1 inf_le_right, (hL _ _).1 inf_le_left, fun t ht h =>
      (hL _ _).1 (le_inf ((hL _ _).2 h) ((hL _ _).2 ht))⟩

/-- In a Garside monoid every element has exactly one head and exactly one tail. -/
theorem existsUnique_isHead_isTail (hM : IsGarsideMonoid M) (Δ x : M) :
    (∃! s, IsHead {a | a ∣ Δ} s x) ∧ ∃! y, IsTail {a | a ∣ Δ} y x := by
  obtain ⟨L, hL⟩ := hM.left_lattice
  have h := isHead_iff_eq_inf (Δ := Δ) L hL
  obtain ⟨y, hy⟩ := (hL (x ⊓ Δ) x).1 inf_le_left
  refine ⟨⟨x ⊓ Δ, (h _ x).2 rfl, fun s hs => (h s x).1 hs⟩, y, ⟨_, (h _ x).2 rfl, hy⟩, ?_⟩
  rintro z ⟨s, hs, hz⟩
  rw [(h s x).1 hs] at hz
  exact hM.cancel (x ⊓ Δ) z y 1 (by rw [← hz, ← hy])

/-- A Garside element is the head of each of its multiples. -/
theorem isHead_mul (Δ x : M) : IsHead {a | a ∣ Δ} Δ (Δ * x) ∧ IsTail {a | a ∣ Δ} x (Δ * x) := by
  have h : IsHead {a | a ∣ Δ} Δ (Δ * x) := ⟨dvd_rfl, dvd_mul_right Δ x, fun t ht _ => ht⟩
  exact ⟨h, Δ, h, rfl⟩

/-- In the monoid of natural numbers with the numbers up to `n` as simple elements the head of `k`
is the smaller of `k` and `n`, and the tail is the rest. -/
theorem isHead_nat (n k : ℕ) :
    IsHead {a : Multiplicative ℕ | a.toAdd ≤ n} (ofAdd (min k n)) (ofAdd k) ∧
      IsTail {a : Multiplicative ℕ | a.toAdd ≤ n} (ofAdd (k - n)) (ofAdd k) := by
  have hd : ∀ a b : Multiplicative ℕ, a ∣ b ↔ a.toAdd ≤ b.toAdd := fun a b =>
    ⟨fun ⟨c, hc⟩ => by rw [hc, toAdd_mul]; omega, fun h =>
      ⟨ofAdd (b.toAdd - a.toAdd), toAdd.injective (by rw [toAdd_mul, toAdd_ofAdd]; omega)⟩⟩
  have h : IsHead {a : Multiplicative ℕ | a.toAdd ≤ n} (ofAdd (min k n)) (ofAdd k) :=
    ⟨min_le_right k n, (hd _ _).2 (min_le_left k n),
      fun t ht h => (hd _ _).2 (le_min ((hd _ _).1 h) ht)⟩
  refine ⟨h, _, h, toAdd.injective ?_⟩
  simp only [toAdd_ofAdd, toAdd_mul]
  omega

/-- In a free monoid with the letters as simple elements the head of a word is its first letter and
the tail is the rest of the word. -/
theorem isHead_freeMonoid {α : Type*} (a : α) (w : FreeMonoid α) :
    IsHead (Set.range FreeMonoid.of) (FreeMonoid.of a) (FreeMonoid.of a * w) ∧
      IsTail (Set.range FreeMonoid.of) w (FreeMonoid.of a * w) := by
  have h : IsHead (Set.range FreeMonoid.of) (FreeMonoid.of a) (FreeMonoid.of a * w) := by
    refine ⟨⟨a, rfl⟩, dvd_mul_right _ _, ?_⟩
    rintro _ ⟨b, rfl⟩ ⟨v, hv⟩
    have : a = b := by simpa using congrArg (fun x => (FreeMonoid.toList x).head?) hv
    rw [this]
  exact ⟨h, _, h, rfl⟩

/-- The right head of a word is its last letter. -/
theorem isRightHead_freeMonoid {α : Type*} (a : α) (w : FreeMonoid α) :
    IsRightHead (Set.range FreeMonoid.of) (FreeMonoid.of a) (w * FreeMonoid.of a) := by
  refine ⟨⟨a, rfl⟩, ⟨w, rfl⟩, ?_⟩
  rintro _ ⟨b, rfl⟩ v hv
  have : a = b := by simpa using congrArg (fun x => (FreeMonoid.toList x).getLast?) hv
  exact ⟨1, by rw [this, one_mul]⟩

/-- The empty word has no head among the letters, and so no tail, and no right head. -/
theorem not_isHead_one {α : Type*} (s y : FreeMonoid α) :
    ¬ IsHead (Set.range FreeMonoid.of) s 1 ∧ ¬ IsTail (Set.range FreeMonoid.of) y 1 ∧
      ¬ IsRightHead (Set.range FreeMonoid.of) s 1 := by
  have h : ∀ s : FreeMonoid α, ¬ IsHead (Set.range FreeMonoid.of) s 1 := by
    rintro _ ⟨⟨a, rfl⟩, ⟨v, hv⟩, -⟩
    have := congrArg FreeMonoid.length hv
    rw [FreeMonoid.length_one, FreeMonoid.length_mul, FreeMonoid.length_of] at this
    omega
  refine ⟨h s, fun ⟨s, hs, _⟩ => h s hs, ?_⟩
  rintro ⟨⟨a, rfl⟩, ⟨v, hv⟩, -⟩
  have := congrArg FreeMonoid.length hv
  rw [FreeMonoid.length_one, FreeMonoid.length_mul, FreeMonoid.length_of] at this
  omega

/-- The right head is the head in the opposite monoid. -/
theorem isRightHead_iff_isHead_op (S : Set M) (s x : M) :
    IsRightHead S s x ↔ IsHead (MulOpposite.unop ⁻¹' S) (MulOpposite.op s) (MulOpposite.op x) := by
  have hd : ∀ a b : M, MulOpposite.op a ∣ MulOpposite.op b ↔ ∃ c, b = c * a := fun a b =>
    ⟨fun ⟨c, hc⟩ => ⟨c.unop, congrArg MulOpposite.unop hc⟩,
      fun ⟨c, hc⟩ => ⟨MulOpposite.op c, congrArg MulOpposite.op hc⟩⟩
  constructor
  · rintro ⟨hs, hx, h⟩
    exact ⟨hs, (hd s x).2 hx, fun t ht ht' =>
      (hd t.unop s).2 (((hd t.unop x).1 ht').elim (h t.unop ht))⟩
  · rintro ⟨hs, hx, h⟩
    exact ⟨hs, (hd s x).1 hx, fun t ht y hy =>
      (hd t s).1 (h (MulOpposite.op t) ht ((hd t x).2 ⟨y, hy⟩))⟩

/-- A pair of simple elements of a group with a positive monoid is left-weighted exactly when the
first is the head of the product in that monoid. -/
theorem isLeftWeighted_iff {G : Type*} [Group G] (S : Set G) (Δ : G) (A B : Submonoid.closure S) :
    Garside.IsLeftWeighted S Δ A B ↔ (B : G) ∈ Garside.simples S Δ ∧
      IsHead {a : Submonoid.closure S | (a : G) ∈ Garside.simples S Δ} A (A * B) := by
  have hd : ∀ a b : Submonoid.closure S, a ∣ b ↔ (a : G)⁻¹ * b ∈ Submonoid.closure S := fun a b =>
    ⟨fun ⟨c, hc⟩ => by rw [hc]; simp, fun h => ⟨⟨_, h⟩, Subtype.ext (by simp)⟩⟩
  constructor
  · rintro ⟨hA, hB, h⟩
    exact ⟨hB, hA, dvd_mul_right A B, fun t ht h' => (hd _ _).2 (h t ht ((hd _ _).1 h'))⟩
  · rintro ⟨hB, hA, -, h⟩
    exact ⟨hA, hB, fun t ht h' => (hd ⟨t, ht.1⟩ A).1 (h ⟨t, ht.1⟩ ht ((hd _ _).2 h'))⟩

end Published3.HeadSanity
