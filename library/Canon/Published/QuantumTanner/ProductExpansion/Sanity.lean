/-
Tests for product expansion of a pair of linear codes.
-/
import Canon.Published.QuantumTanner.ProductExpansion
import Mathlib

/-!
# Tests for product expansion

* The two codes of arrays in terms of columns and rows, and as spans of products of words.
* Product expansion is symmetric in the two codes, and it gets weaker with a smaller constant.
* The pair of binary repetition codes of length two is product-expanding exactly for the constants
  up to `1 / 2`.
* If the first code consists of all words on `A` and the second one is zero, then the largest
  constant is `1 / |A|`, so these pairs have no common positive constant.
-/

namespace Published.QuantumTanner

namespace ProductExpansionSanity

section General

variable {A B F : Type*} [Field F]

/-- Property. An array is in the tensor product of `P` with all words if and only if its columns are
in `P`. -/
theorem mem_columnCode_iff {P : Submodule F (A → F)} {x : A × B → F} :
    x ∈ columnCode P B ↔ ∀ b, (fun a => x (a, b)) ∈ P :=
  Submodule.mem_iInf _

/-- Property. An array is in the tensor product of all words with `Q` if and only if its rows are in
`Q`. -/
theorem mem_rowCode_iff {Q : Submodule F (B → F)} {x : A × B → F} :
    x ∈ rowCode A Q ↔ ∀ a, (fun b => x (a, b)) ∈ Q :=
  Submodule.mem_iInf _

/-- Property. The arrays whose columns are in `P` are the sums of products of a word of `P` and a
word on `B`, so they form the tensor product. -/
theorem columnCode_eq_span [Finite B] (P : Submodule F (A → F)) :
    columnCode P B = Submodule.span F {x | ∃ p ∈ P, ∃ y : B → F, x = fun e => p e.1 * y e.2} := by
  classical
  have := Fintype.ofFinite B
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
  · have h : x = ∑ b, fun e : A × B => x (e.1, b) * (Pi.single b 1 : B → F) e.2 := by
      funext e
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h]
    exact Submodule.sum_mem _ fun b _ =>
      Submodule.subset_span ⟨_, mem_columnCode_iff.1 hx b, _, rfl⟩
  · rintro _ ⟨p, hp, y, rfl⟩
    refine mem_columnCode_iff.2 fun b => ?_
    have : (fun a => p a * y b) = y b • p := funext fun a => mul_comm _ _
    exact this ▸ P.smul_mem _ hp

variable [Fintype A] [Fintype B] [DecidableEq F]

/-- Property. A pair of codes is product-expanding for each smaller constant. -/
theorem IsProductExpanding.mono {P : Submodule F (A → F)} {Q : Submodule F (B → F)} {ρ σ : ℝ}
    (h : IsProductExpanding P Q ρ) (hσ : σ ≤ ρ) : IsProductExpanding P Q σ := by
  intro x hx
  obtain ⟨c, hc, r, hr, hx', h⟩ := h x hx
  exact ⟨c, hc, r, hr, hx', (mul_le_mul_of_nonneg_right hσ (by positivity)).trans h⟩

/-- Property. Product expansion is symmetric in the two codes. -/
theorem IsProductExpanding.swap {P : Submodule F (A → F)} {Q : Submodule F (B → F)} {ρ : ℝ}
    (h : IsProductExpanding P Q ρ) : IsProductExpanding Q P ρ := by
  intro x hx
  obtain ⟨r, hr, c, hc, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨c', hc', r', hr', h', h⟩ := h ((c + r) ∘ Prod.swap) (Submodule.add_mem_sup
    (mem_columnCode_iff.2 (mem_rowCode_iff.1 hc)) (mem_rowCode_iff.2 (mem_columnCode_iff.1 hr)))
  refine ⟨r' ∘ Prod.swap, mem_columnCode_iff.2 (mem_rowCode_iff.1 hr'), c' ∘ Prod.swap,
    mem_rowCode_iff.2 (mem_columnCode_iff.1 hc'), ?_, ?_⟩
  · funext e
    simpa [add_comm] using congrFun h' e.swap
  · have e : hammingNorm ((c + r) ∘ Prod.swap) = hammingNorm (r + c) := by
      rw [add_comm]
      simp only [hammingNorm]
      exact Finset.card_equiv (Equiv.prodComm A B) (by simp)
    rw [e] at h
    simpa [add_comm] using h

/-- Value. For the code of all words on `A` and the zero code on `B` the constants are those up to
`1 / |A|`: an array with one nonzero entry has a nonzero column. -/
theorem isProductExpanding_top_bot_iff [Nonempty A] [Nonempty B] (ρ : ℝ) :
    IsProductExpanding (⊤ : Submodule F (A → F)) (⊥ : Submodule F (B → F)) ρ ↔
      ρ * Fintype.card A ≤ 1 := by
  classical
  have hr (r : A × B → F) (hr : r ∈ rowCode A (⊥ : Submodule F (B → F))) : r = 0 :=
    funext fun e => congrFun (mem_rowCode_iff.1 hr e.1) e.2
  refine ⟨fun h => ?_, fun h x _ => ⟨x, mem_columnCode_iff.2 fun _ => trivial, 0, zero_mem _,
    add_zero x, ?_⟩⟩
  · obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨b⟩ := ‹Nonempty B›
    obtain ⟨c, -, r, hr', hx, h⟩ := h (Pi.single (a, b) 1)
      (Submodule.mem_sup_left (mem_columnCode_iff.2 fun _ => trivial))
    obtain rfl := hr r hr'
    obtain rfl : c = _ := (add_zero c).symm.trans hx
    have h₁ : hammingNorm (Pi.single (a, b) 1 : A × B → F) = 1 := by
      simp [hammingNorm, Pi.single_apply, Finset.filter_eq']
    have h₂ : hammingNorm (fun b' a' => (Pi.single (a, b) 1 : A × B → F) (a', b')) = 1 := by
      rw [hammingNorm, Finset.card_eq_one]
      refine ⟨b, Finset.ext fun b' => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun h => by_contra fun hb => h (funext fun a' => ?_), ?_⟩
      · exact Pi.single_eq_of_ne (fun h => hb (congrArg Prod.snd h)) _
      · rintro rfl h
        simpa using congrFun h a
    have h₃ : hammingNorm (fun (a : A) (b : B) => (0 : A × B → F) (a, b)) = 0 :=
      hammingNorm_eq_zero.2 rfl
    rw [h₁, h₂, h₃] at h
    simpa using h
  · have h₃ : hammingNorm (fun (a : A) (b : B) => (0 : A × B → F) (a, b)) = 0 :=
      hammingNorm_eq_zero.2 rfl
    have h₄ : hammingNorm (fun b a => x (a, b)) ≤ hammingNorm x := by
      refine (Finset.card_le_card fun b hb => ?_).trans
        (Finset.card_image_le (f := Prod.snd) (s := {e : A × B | x e ≠ 0}))
      obtain ⟨a, ha⟩ := Function.ne_iff.1 (Finset.mem_filter.1 hb).2
      exact Finset.mem_image.2 ⟨(a, b), by simpa using ha, rfl⟩
    rw [h₃, Nat.cast_zero, mul_zero, add_zero, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h (by positivity)).trans
      ((one_mul _).trans_le (Nat.cast_le.2 h₄))

end General

/-- Example. Only the zero array has all its columns in the zero code. -/
theorem columnCode_bot_two :
    columnCode (⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) (Fin 2) = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hx =>
    funext fun e => congrFun (mem_columnCode_iff.1 hx e.2) e.1

/-- Example. Only the zero array has all its rows in the zero code. -/
theorem rowCode_bot_two : rowCode (Fin 2) (⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hx =>
    funext fun e => congrFun (mem_rowCode_iff.1 hx e.1) e.2

/-- Example. For columns of length two and rows of length three, the code of all words and the zero
code are product-expanding with the constant `1 / 2`. -/
theorem isProductExpanding_top_bot_half :
    IsProductExpanding (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2))
      (⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) (1 / 2) := by
  rw [isProductExpanding_top_bot_iff]
  norm_num

/-- Non-example. The same two codes are not product-expanding with the constant `1`. -/
theorem not_isProductExpanding_top_bot_one :
    ¬ IsProductExpanding (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2))
      (⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) 1 := by
  rw [isProductExpanding_top_bot_iff]
  norm_num

/-- The binary repetition code of length two. -/
def repetition : Submodule (ZMod 2) (Fin 2 → ZMod 2) where
  carrier := {x | x 0 = x 1}
  add_mem' := fun h h' => congrArg₂ (· + ·) h h'
  zero_mem' := rfl
  smul_mem' := fun t _ h => congrArg (t * ·) h

/-- The arrays with constant columns are those of the first repetition code. -/
theorem mem_columnCode_repetition (x : Fin 2 × Fin 2 → ZMod 2) :
    x ∈ columnCode repetition (Fin 2) ↔ ∀ b, x (0, b) = x (1, b) :=
  mem_columnCode_iff

/-- The arrays with constant rows are those of the second repetition code. -/
theorem mem_rowCode_repetition (x : Fin 2 × Fin 2 → ZMod 2) :
    x ∈ rowCode (Fin 2) repetition ↔ ∀ a, x (a, 0) = x (a, 1) :=
  mem_rowCode_iff

/-- Value. The pair of binary repetition codes of length two is product-expanding exactly for the
constants up to `1 / 2`. An array with two nonzero entries on a diagonal needs a column and a row.
-/
theorem isProductExpanding_repetition_iff (ρ : ℝ) :
    IsProductExpanding repetition repetition ρ ↔ ρ ≤ 1 / 2 := by
  have hc (c : Fin 2 × Fin 2 → ZMod 2) (h : c ∈ columnCode repetition (Fin 2)) (a b : Fin 2) :
      c (a, b) = c (0, b) := by
    have := (mem_columnCode_repetition c).1 h b
    fin_cases a <;> simp [this]
  have hr (r : Fin 2 × Fin 2 → ZMod 2) (h : r ∈ rowCode (Fin 2) repetition) (a b : Fin 2) :
      r (a, b) = r (a, 0) := by
    have := (mem_rowCode_repetition r).1 h a
    fin_cases b <;> simp [this]
  constructor
  · intro h
    have key : ∀ f g : Fin 2 → ZMod 2, (∀ a b, f b + g a = if a = b then 1 else 0) →
        hammingNorm (fun b (_ : Fin 2) => f b) = 1 ∧
          hammingNorm (fun a (_ : Fin 2) => g a) = 1 := by
      decide
    obtain ⟨c, hc', r, hr', hx, h⟩ := h (fun e => if e.1 = e.2 then 1 else 0)
      (Submodule.mem_sup.2 ⟨fun e => if e.2 = 0 then 1 else 0,
        (mem_columnCode_repetition _).2 (by decide), fun e => if e.1 = 0 then 0 else 1,
        (mem_rowCode_repetition _).2 (by decide), by decide⟩)
    obtain ⟨h₁, h₂⟩ := key (fun b => c (0, b)) (fun a => r (a, 0)) fun a b => by
      rw [← hc c hc' a b, ← hr r hr' a b]
      exact congrFun hx (a, b)
    have h₃ : hammingNorm (fun e : Fin 2 × Fin 2 => if e.1 = e.2 then (1 : ZMod 2) else 0) = 2 := by
      decide
    simp_rw [hc c hc', hr r hr', h₁, h₂, h₃, Fintype.card_fin] at h
    norm_num at h
    linarith
  · intro h x hx
    have key : ∀ f g : Fin 2 → ZMod 2, ∃ f' g' : Fin 2 → ZMod 2,
        (∀ a b, f' b + g' a = f b + g a) ∧
          hammingNorm (fun b (_ : Fin 2) => f' b) + hammingNorm (fun a (_ : Fin 2) => g' a) ≤
            hammingNorm fun e : Fin 2 × Fin 2 => f e.2 + g e.1 := by
      decide
    obtain ⟨c, hc', r, hr', rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨f, g, hfg, hle⟩ := key (fun b => c (0, b)) fun a => r (a, 0)
    have hx : (fun e : Fin 2 × Fin 2 => c (0, e.2) + r (e.1, 0)) = c + r :=
      funext fun e => congrArg₂ (· + ·) (hc c hc' e.1 e.2).symm (hr r hr' e.1 e.2).symm
    refine ⟨fun e => f e.2, (mem_columnCode_repetition _).2 fun _ => rfl, fun e => g e.1,
      (mem_rowCode_repetition _).2 fun _ => rfl,
      (funext fun e : Fin 2 × Fin 2 => hfg e.1 e.2).trans hx, ?_⟩
    rw [hx] at hle
    rw [Fintype.card_fin, ← mul_add, ← mul_assoc, ← Nat.cast_add]
    refine (mul_le_mul_of_nonneg_right (?_ : ρ * (2 : ℕ) ≤ 1) (Nat.cast_nonneg _)).trans ?_
    · push_cast
      linarith
    · rw [one_mul]
      exact Nat.cast_le.2 hle

end ProductExpansionSanity

end Published.QuantumTanner
