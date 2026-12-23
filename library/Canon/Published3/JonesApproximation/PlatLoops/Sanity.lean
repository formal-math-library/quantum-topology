/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Published3.JonesApproximation.PlatLoops
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

/-!
# Tests for the loops of the plat closure of a word of capcups

* Vertical strands alone close to `n` loops (`numLoops_nil`).
* With the capcups as matrices on colourings, the product of the matrices of a word between the
  vectors of the caps and of the cups is the number of colours to the number of loops
  (`capVec_dotProduct`).
* So the number of loops obeys the relations of the Temperley–Lieb algebra: a capcup below itself
  gives one more loop (`numLoops_mul_self`), and a zigzag is pulled straight (`numLoops_zigzag`).
* A capcup next to a cap or a cup of the closure gives one more loop (`numLoops_cons`,
  `numLoops_append`), and one between two caps joins two loops (`numLoops_singleton_odd`).
-/

namespace Published3

namespace PlatLoopsSanity

open PlatLoops Function Matrix

variable {n : ℕ}

/-- The classes of a relation are counted by a labelling that is constant along the relation and
onto, if a map that moves every point along the relation brings points with equal labels together.
-/
theorem card_quot {X : Type*} {r : X → X → Prop} {k : ℕ} (c : X → Fin k) (s : X → X) (N : ℕ)
    (hr : ∀ x y, r x y → c x = c y) (hs : ∀ x, s x = x ∨ r x (s x) ∨ r (s x) x)
    (hc : ∀ x y, c x = c y → s^[N] x = s^[N] y) (ho : ∀ j, ∃ x, c x = j) :
    Nat.card (Quot r) = k := by
  have hiter : ∀ m x, Quot.mk r (s^[m] x) = Quot.mk r x := by
    intro m
    induction m with
    | zero => exact fun x => rfl
    | succ m ih =>
      intro x
      rw [iterate_succ_apply, ih]
      rcases hs x with h | h | h
      · rw [h]
      · exact (Quot.sound h).symm
      · exact Quot.sound h
  have hb : Bijective (Quot.lift c hr) := by
    refine ⟨?_, fun j => ?_⟩
    · rintro ⟨x⟩ ⟨y⟩ h
      rw [← hiter N x, ← hiter N y, hc x y h]
    · obtain ⟨x, hx⟩ := ho j
      exact ⟨Quot.mk r x, hx⟩
  rw [Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_fin]

/-- The plat closure of `2n` vertical strands consists of `n` loops. -/
theorem numLoops_nil : numLoops (n := n) [] = n :=
  card_quot (fun x => ⟨x.2 / 2, by omega⟩) (fun x => (x.1, ⟨2 * (x.2 / 2), by omega⟩)) 1
    (fun x y h => by
      rcases h with ⟨-, -, h1, h2⟩ | ⟨l, -⟩
      · exact Fin.ext (by simp only; omega)
      · exact l.elim0)
    (fun x => by
      rcases Nat.mod_two_eq_zero_or_one (x.2 : ℕ) with e | e
      · exact Or.inl (Prod.ext rfl (Fin.ext (by simp only; omega)))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (Subsingleton.elim (α := Fin 1) _ _),
          by simp only; omega, by simp only; omega⟩)))
    (fun x y h => by
      have h' := congrArg Fin.val h
      simp only at h'
      exact Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (Fin.ext (by simp [h'])))
    fun j => ⟨(0, ⟨2 * j, by omega⟩), Fin.ext (by simp)⟩

variable (C : Type) [Fintype C] [DecidableEq C]

/-- The colourings of the `2n` points of a horizontal line that give equal colours to the points
`2j` and `2j + 1`, which a cap or a cup joins, as a vector of zeros and ones. -/
def capVec (x : Fin (2 * n) → C) : ℕ :=
  if ∀ p q : Fin (2 * n), (p : ℕ) % 2 = 0 → (q : ℕ) = p + 1 → x p = x q then 1 else 0

/-- Two colourings, of the points above and below the capcup `i`, are constant along its pieces of
curve. -/
def Joined (i : Fin (2 * n - 1)) (x y : Fin (2 * n) → C) : Prop :=
  (∀ p q : Fin (2 * n), (p : ℕ) = i → (q : ℕ) = p + 1 → x p = x q ∧ y p = y q) ∧
    ∀ p : Fin (2 * n), (p : ℕ) ≠ i → (p : ℕ) ≠ i + 1 → x p = y p

/-- It can be decided whether two colourings are constant along the pieces of a capcup. -/
instance instDecidableJoined (i : Fin (2 * n - 1)) (x y : Fin (2 * n) → C) :
    Decidable (Joined C i x y) := by
  unfold Joined
  infer_instance

/-- The capcup `i` as a matrix of zeros and ones, indexed by the colourings above and below it. -/
def capcup (i : Fin (2 * n - 1)) : Matrix (Fin (2 * n) → C) (Fin (2 * n) → C) ℕ := fun x y =>
  if Joined C i x y then 1 else 0

variable {C}

/-- A product of matrices between two vectors, as a sum over the sequences of indices. -/
theorem dotProduct_prod {ι S : Type*} [Fintype S] [DecidableEq S] (E : ι → Matrix S S ℕ) (b : S → ℕ)
    (w : List ι) (a : S → ℕ) :
    a ⬝ᵥ ((w.map E).prod *ᵥ b) = ∑ f : Fin (w.length + 1) → S,
      a (f 0) * (∏ l : Fin w.length, E w[l] (f l.castSucc) (f l.succ)) *
        b (f (Fin.last w.length)) := by
  induction w generalizing a with
  | nil =>
    rw [List.map_nil, List.prod_nil, one_mulVec]
    refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) S) _ _ fun f => ?_).symm
    simp
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, dotProduct_mulVec, ih]
    refine Eq.trans ?_ (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (w.length + 2) => S)
      (fun q : S × (Fin (w.length + 1) → S) => a q.1 * (E i q.1 (q.2 0) *
        ∏ l : Fin w.length, E w[l] (q.2 l.castSucc) (q.2 l.succ)) * b (q.2 (Fin.last w.length)))
      _ fun q => ?_)
    · rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [vecMul, dotProduct, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by rw [mul_assoc (a x)]
    · show _ = a q.1 * (∏ l : Fin (w.length + 1), _) * b (q.2 (Fin.last w.length))
      rw [Fin.prod_univ_succ]
      rfl

omit [DecidableEq C] in
/-- **Colourings.**  For every finite set of colours, the number of colourings of the points that
are constant along the pieces of curve is the number of colours to the number of loops. -/
theorem card_colourings (w : List (Fin (2 * n - 1))) :
    Nat.card {f : Fin (w.length + 1) × Fin (2 * n) → C // ∀ x y, Piece w x y → f x = f y} =
      Fintype.card C ^ numLoops w := by
  let e : {f : Fin (w.length + 1) × Fin (2 * n) → C // ∀ x y, Piece w x y → f x = f y} ≃
      (Quot (Piece w) → C) :=
    { toFun f := Quot.lift f.1 f.2
      invFun g := ⟨fun x => g (Quot.mk _ x), fun x y h => congrArg g (Quot.sound h)⟩
      left_inv f := rfl
      right_inv g := funext fun q => Quot.inductionOn q fun x => rfl }
  rw [Nat.card_congr e, Nat.card_fun, numLoops, Nat.card_eq_fintype_card (α := C)]

/-- **The state sum.**  The product of the matrices of the letters of a word, between the vectors of
the caps and of the cups that close it, is the number of colours to the number of loops. -/
theorem capVec_dotProduct (w : List (Fin (2 * n - 1))) :
    capVec C ⬝ᵥ ((w.map (capcup C)).prod *ᵥ capVec C) = Fintype.card C ^ numLoops w := by
  classical
  rw [← card_colourings, dotProduct_prod, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter]
  refine Fintype.sum_equiv (Equiv.curry _ _ _).symm _ _ fun f => ?_
  unfold capVec capcup Joined
  rw [Finset.prod_ite_zero, Finset.prod_const_one, ite_zero_mul_ite_zero, ite_zero_mul_ite_zero,
    mul_one, mul_one]
  refine (fun {P Q : Prop} {_ : Decidable P} {_ : Decidable Q} (h : P ↔ Q) =>
    show (if P then 1 else 0) = if Q then 1 else 0 by simp only [h])
      ⟨fun ⟨⟨h0, hl⟩, h1⟩ => ?_, fun h => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rintro ⟨a, p⟩ ⟨b, q⟩ (⟨hab, e, hp, hq⟩ | ⟨l, ⟨hab, e, hp, hq⟩ | ⟨ha, hb, hpq, h2, h3⟩⟩)
    · obtain rfl : a = b := hab
      rcases e with e | e
      · obtain rfl : a = 0 := e
        exact h0 p q hp hq
      · obtain rfl : a = Fin.last w.length := e
        exact h1 p q hp hq
    · obtain rfl : a = b := hab
      rcases e with e | e
      · obtain rfl : a = l.castSucc := e
        exact ((hl l (Finset.mem_univ l)).1 p q hp hq).1
      · obtain rfl : a = l.succ := e
        exact ((hl l (Finset.mem_univ l)).1 p q hp hq).2
    · obtain rfl : p = q := hpq
      obtain rfl : a = l.castSucc := ha
      obtain rfl : b = l.succ := hb
      exact (hl l (Finset.mem_univ l)).2 p h2 h3
  · exact fun p q hp hq => h (0, p) (0, q) (Or.inl ⟨rfl, Or.inl rfl, hp, hq⟩)
  · exact fun l _ => ⟨fun p q hp hq =>
      ⟨h (l.castSucc, p) (l.castSucc, q) (Or.inr ⟨l, Or.inl ⟨rfl, Or.inl rfl, hp, hq⟩⟩),
        h (l.succ, p) (l.succ, q) (Or.inr ⟨l, Or.inl ⟨rfl, Or.inr rfl, hp, hq⟩⟩)⟩,
      fun p h2 h3 => h (l.castSucc, p) (l.succ, p) (Or.inr ⟨l, Or.inr ⟨rfl, rfl, rfl, h2, h3⟩⟩)⟩
  · exact fun p q hp hq => h (Fin.last _, p) (Fin.last _, q) (Or.inl ⟨rfl, Or.inr rfl, hp, hq⟩)

section Relations

omit [Fintype C] [DecidableEq C]

/-- The colouring `x`, changed to the colour `c` at the points `i` and `i + 1`. -/
def fill (i : Fin (2 * n - 1)) (c : C) (x : Fin (2 * n) → C) (p : Fin (2 * n)) : C :=
  if (p : ℕ) = i ∨ (p : ℕ) = i + 1 then c else x p

/-- Along a capcup each of the two colourings has one colour at the points `i` and `i + 1`. -/
theorem Joined.eq {i : Fin (2 * n - 1)} {x y : Fin (2 * n) → C} (h : Joined C i x y)
    {p q : Fin (2 * n)} (hp : (p : ℕ) = i ∨ (p : ℕ) = i + 1) (hq : (q : ℕ) = i ∨ (q : ℕ) = i + 1) :
    x p = x q ∧ y p = y q := by
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · rw [Fin.ext (hp.trans hq.symm)]; exact ⟨rfl, rfl⟩
  · exact h.1 p q hp (by omega)
  · exact ⟨(h.1 q p hq (by omega)).1.symm, (h.1 q p hq (by omega)).2.symm⟩
  · rw [Fin.ext (hp.trans hq.symm)]; exact ⟨rfl, rfl⟩

/-- A colouring that has one colour at `i` and `i + 1` and is `x` elsewhere. -/
theorem eq_fill {i : Fin (2 * n - 1)} {x y : Fin (2 * n) → C} {c : C}
    (h1 : ∀ p : Fin (2 * n), (p : ℕ) = i ∨ (p : ℕ) = i + 1 → y p = c)
    (h2 : ∀ p : Fin (2 * n), (p : ℕ) ≠ i → (p : ℕ) ≠ i + 1 → x p = y p) : y = fill i c x := by
  funext p
  unfold fill
  split_ifs with h
  · exact h1 p h
  · exact (h2 p (by omega) (by omega)).symm

/-- A fitting pair stays one when one side is recoloured at the capcup. -/
theorem Joined.fill {i : Fin (2 * n - 1)} {x z : Fin (2 * n) → C} (h : Joined C i x z) (c : C) :
    Joined C i x (fill i c x) ∧ Joined C i (PlatLoopsSanity.fill i c x) z := by
  unfold PlatLoopsSanity.fill
  refine ⟨⟨fun p q hp hq => ⟨(h.1 p q hp hq).1, ?_⟩, fun p h1 h2 => ?_⟩,
    fun p q hp hq => ⟨?_, (h.1 p q hp hq).2⟩, fun p h1 h2 => ?_⟩
  · simp only [hp, hq, true_or, or_true, if_true]
  · simp only [h1, h2, or_self, if_false]
  · simp only [hp, hq, true_or, or_true, if_true]
  · simp only [h1, h2, or_self, if_false]
    exact h.2 p h1 h2

/-- Two fitting pairs in a row make a fitting pair. -/
theorem Joined.trans {i : Fin (2 * n - 1)} {x y z : Fin (2 * n) → C} (h : Joined C i x y)
    (h' : Joined C i y z) : Joined C i x z :=
  ⟨fun p q hp hq => ⟨(h.1 p q hp hq).1, (h'.1 p q hp hq).2⟩,
    fun p h1 h2 => (h.2 p h1 h2).trans (h'.2 p h1 h2)⟩

end Relations

/-- A capcup above itself encloses a loop: `E_i² = d E_i`, with `d` the number of colours. -/
theorem capcup_mul_self (i : Fin (2 * n - 1)) :
    capcup C i * capcup C i = Fintype.card C • capcup C i := by
  ext x z
  have hi := i.isLt
  rw [mul_apply, Matrix.smul_apply]
  unfold capcup
  simp only [ite_zero_mul_ite_zero, mul_one]
  rw [Finset.sum_boole, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [← Finset.card_univ]
    refine congrArg _ (Finset.card_nbij' (fun y => y ⟨i, by omega⟩) (fun c => fill i c x)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun c _ => ?_) (fun y hy => ?_)
      fun c _ => by simp [fill])
    · exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h.fill c⟩)
    · have hy := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2.1
      exact (eq_fill (fun p hp => (hy.eq hp (Or.inl rfl)).2) hy.2).symm
  · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun y _ hy => h (hy.1.trans hy.2)),
      Nat.cast_zero]

/-- Three capcups in a zigzag are one: `E_i E_j E_i = E_i` for neighbours `i` and `j`. -/
theorem capcup_mul_mul_self {i j : Fin (2 * n - 1)} (h : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) :
    capcup C i * capcup C j * capcup C i = capcup C i := by
  ext x z
  have hi := i.isLt
  have hj := j.isLt
  obtain ⟨k, m, m', hk, hm, hm', hmj, hmj', hkj⟩ : ∃ k m m' : Fin (2 * n),
      ((k : ℕ) ≠ i ∧ (k : ℕ) ≠ i + 1) ∧ ((m : ℕ) = i ∨ (m : ℕ) = i + 1) ∧
      ((m' : ℕ) = i ∨ (m' : ℕ) = i + 1) ∧ ((m : ℕ) = j ∨ (m : ℕ) = j + 1) ∧
      ((m' : ℕ) ≠ j ∧ (m' : ℕ) ≠ j + 1) ∧ ((k : ℕ) = j ∨ (k : ℕ) = j + 1) := by
    rcases h with h | h
    · exact ⟨⟨i + 2, by omega⟩, ⟨i + 1, by omega⟩, ⟨i, by omega⟩, by simp, by simp, by simp,
        by simp [h], by simp [h]; omega, by simp [h]⟩
    · exact ⟨⟨j, by omega⟩, ⟨i, by omega⟩, ⟨i + 1, by omega⟩, by simp [h]; omega, by simp, by simp,
        by simp [h], by simp [h]; omega, by simp⟩
  have key : ∀ y y', Joined C i x y → Joined C j y y' → Joined C i y' z →
      y = fill i (x k) x ∧ y' = fill i (x k) x := by
    intro y y' h1 h2 h3
    have e1 : y m = x k := ((h2.eq hmj hkj).1).trans (h1.2 k hk.1 hk.2).symm
    have e2 : y' m = x k := by
      rw [(h3.eq hm hm').1, ← h2.2 m' hmj'.1 hmj'.2, (h1.eq hm' hm).2, e1]
    refine ⟨eq_fill (fun p hp => (h1.eq hp hm).2.trans e1) h1.2,
      eq_fill (fun p hp => (h3.eq hp hm).1.trans e2) fun p hp hp' => ?_⟩
    by_cases hpk : p = k
    · rw [hpk, ← (h2.eq hmj hkj).2, e2]
    · rw [h1.2 p hp hp']
      refine h2.2 p (fun e => ?_) fun e => ?_ <;>
        · have := Fin.val_ne_of_ne hpk
          omega
  have hself : Joined C j (fill i (x k) x) (fill i (x k) x) := by
    have e : ∀ p : Fin (2 * n), (p : ℕ) = j ∨ (p : ℕ) = j + 1 → fill i (x k) x p = x k := by
      intro p hp
      unfold fill
      split_ifs with h'
      · rfl
      · refine congrArg x (Fin.ext ?_)
        have : (p : ℕ) ≠ m := fun e => h' (by rw [e]; exact hm)
        have : (k : ℕ) ≠ m := fun e => by rw [e] at hk; exact hm.elim hk.1 hk.2
        omega
    exact ⟨fun p q hp hq => by simp only [e p (Or.inl hp), e q (Or.inr (by omega)), and_self],
      fun _ _ _ => rfl⟩
  simp only [mul_apply, Finset.sum_mul]
  unfold capcup
  by_cases h0 : Joined C i x z
  · rw [Finset.sum_eq_single (fill i (x k) x), Finset.sum_eq_single (fill i (x k) x),
      if_pos (h0.fill _).1, if_pos hself, if_pos (h0.fill _).2, if_pos h0]
    · rfl
    · intro y _ hy
      by_contra hne
      refine hy (key y (fill i (x k) x) ?_ ?_ (h0.fill (x k)).2).1 <;> by_contra hh <;> simp [hh] at hne
    · exact fun hh => absurd (Finset.mem_univ _) hh
    · intro y' _ hy'
      refine Finset.sum_eq_zero fun y _ => ?_
      by_contra hne
      refine hy' (key y y' ?_ ?_ ?_).2 <;> by_contra hh <;> simp [hh] at hne
    · exact fun hh => absurd (Finset.mem_univ _) hh
  · rw [if_neg h0]
    refine Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun y _ => ?_
    by_contra hne
    have h1 : Joined C i x y := by by_contra hh; simp [hh] at hne
    have h2 : Joined C j y y' := by by_contra hh; simp [hh] at hne
    have h3 : Joined C i y' z := by by_contra hh; simp [hh] at hne
    obtain ⟨-, e⟩ := key y y' h1 h2 h3
    refine h0 ⟨fun p q hp hq => ⟨(h1.1 p q hp hq).1, (h3.1 p q hp hq).2⟩, fun p hp hp' => ?_⟩
    rw [← h3.2 p hp hp', e, fill, if_neg (by omega)]

/-- A capcup below a cap of the closure encloses a loop: `E_{2j}` multiplies the vector of the cups
by the number of colours. -/
theorem capcup_mulVec_capVec {i : Fin (2 * n - 1)} (h : (i : ℕ) % 2 = 0) :
    capcup C i *ᵥ capVec C = Fintype.card C • capVec C := by
  ext x
  have hi := i.isLt
  rw [mulVec, dotProduct, Pi.smul_apply]
  unfold capcup capVec
  simp only [ite_zero_mul_ite_zero, mul_one]
  rw [Finset.sum_boole, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hne : ∀ p q : Fin (2 * n), (p : ℕ) % 2 = 0 → (q : ℕ) = p + 1 → (p : ℕ) ≠ i →
      ((p : ℕ) ≠ i + 1 ∧ (q : ℕ) ≠ i ∧ (q : ℕ) ≠ i + 1) := fun p q hp hq hpi => by omega
  split_ifs with hx
  · have hx0 : Joined C i x x := ⟨fun p q hp hq => ⟨hx p q (by omega) hq, hx p q (by omega) hq⟩,
      fun _ _ _ => rfl⟩
    rw [← Finset.card_univ]
    refine congrArg _ (Finset.card_nbij' (fun y => y ⟨i, by omega⟩) (fun c => fill i c x)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun c _ => ?_) (fun y hy => ?_)
      fun c _ => by simp [fill])
    · refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hx0.fill c).1,
        fun p q hp hq => ?_⟩)
      by_cases hpi : (p : ℕ) = i
      · exact ((hx0.fill c).1.1 p q hpi hq).2
      · obtain ⟨h1, h2, h3⟩ := hne p q hp hq hpi
        exact ((hx0.fill c).1.2 p hpi h1).symm.trans
          ((hx p q hp hq).trans ((hx0.fill c).1.2 q h2 h3))
    · have hy := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2.1
      exact (eq_fill (fun p hp => (hy.eq hp (Or.inl rfl)).2) hy.2).symm
  · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun y _ hy => hx fun p q hp hq => ?_),
      Nat.cast_zero]
    by_cases hpi : (p : ℕ) = i
    · exact (hy.1.1 p q hpi hq).1
    · obtain ⟨h1, h2, h3⟩ := hne p q hp hq hpi
      rw [hy.1.2 p hpi h1, hy.1.2 q h2 h3]
      exact hy.2 p q hp hq

/-- With two colours the state sum determines the number of loops. -/
theorem numLoops_eq_add {w w' : List (Fin (2 * n - 1))} {k : ℕ}
    (h : capVec Bool ⬝ᵥ ((w.map (capcup Bool)).prod *ᵥ capVec Bool) =
      2 ^ k * (capVec Bool ⬝ᵥ ((w'.map (capcup Bool)).prod *ᵥ capVec Bool))) :
    numLoops w = numLoops w' + k := by
  rw [capVec_dotProduct, capVec_dotProduct, Fintype.card_bool, ← pow_add] at h
  rw [Nat.pow_right_injective le_rfl h, add_comm]

/-- **A loop between two capcups.** -/
theorem numLoops_mul_self (u v : List (Fin (2 * n - 1))) (i : Fin (2 * n - 1)) :
    numLoops (u ++ i :: i :: v) = numLoops (u ++ i :: v) + 1 := by
  refine numLoops_eq_add ?_
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  rw [← mul_assoc (capcup Bool i), capcup_mul_self, smul_mul_assoc, mul_smul_comm, smul_mulVec,
    dotProduct_smul, Fintype.card_bool, smul_eq_mul, pow_one]

/-- **A zigzag is pulled straight.** -/
theorem numLoops_zigzag (u v : List (Fin (2 * n - 1))) {i j : Fin (2 * n - 1)}
    (h : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) :
    numLoops (u ++ i :: j :: i :: v) = numLoops (u ++ i :: v) := by
  refine numLoops_eq_add (k := 0) ?_
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  rw [← mul_assoc (capcup Bool j), ← mul_assoc (capcup Bool i), ← mul_assoc (capcup Bool i),
    capcup_mul_mul_self h, pow_zero, one_mul]

/-- **A loop between a capcup and a cup of the closure.** -/
theorem numLoops_append (u : List (Fin (2 * n - 1))) {i : Fin (2 * n - 1)} (h : (i : ℕ) % 2 = 0) :
    numLoops (u ++ [i]) = numLoops u + 1 := by
  refine numLoops_eq_add ?_
  rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton, ← mulVec_mulVec,
    capcup_mulVec_capVec h, mulVec_smul, dotProduct_smul, Fintype.card_bool, smul_eq_mul, pow_one]

omit [Fintype C] in
/-- The matrix of a capcup is symmetric. -/
theorem capcup_transpose (i : Fin (2 * n - 1)) : (capcup C i)ᵀ = capcup C i := by
  ext x y
  rw [transpose_apply]
  unfold capcup
  refine (fun {P Q : Prop} {_ : Decidable P} {_ : Decidable Q} (h : P ↔ Q) =>
    show (if P then 1 else 0) = if Q then 1 else 0 by simp only [h])
      ⟨fun h => ?_, fun h => ?_⟩ <;>
    exact ⟨fun p q hp hq => ⟨(h.1 p q hp hq).2, (h.1 p q hp hq).1⟩,
      fun p h1 h2 => (h.2 p h1 h2).symm⟩

/-- **A loop between a cap of the closure and a capcup.** -/
theorem numLoops_cons (u : List (Fin (2 * n - 1))) {i : Fin (2 * n - 1)} (h : (i : ℕ) % 2 = 0) :
    numLoops (i :: u) = numLoops u + 1 := by
  refine numLoops_eq_add ?_
  rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    capcup_transpose, capcup_mulVec_capVec h, smul_dotProduct, Fintype.card_bool, smul_eq_mul,
    pow_one]

/-- A single capcup between two neighbouring caps of the closure joins their loops. -/
theorem numLoops_singleton_odd {i : Fin (2 * n - 1)} (h : (i : ℕ) % 2 = 1) :
    numLoops [i] + 1 = n := by
  have hj : (i : ℕ) - 1 < 2 * n - 1 := by omega
  have h1 := numLoops_cons (n := n) [i, ⟨i - 1, hj⟩] (i := ⟨i - 1, hj⟩) (by simp only; omega)
  have h2 := numLoops_zigzag (n := n) [] [] (i := ⟨i - 1, hj⟩) (j := i)
    (Or.inl (by simp only; omega))
  have h3 := numLoops_append (n := n) [i] (i := ⟨i - 1, hj⟩) (by simp only; omega)
  have h4 := numLoops_cons (n := n) [] (i := ⟨i - 1, hj⟩) (by simp only; omega)
  rw [numLoops_nil] at h4
  simp only [List.nil_append, List.cons_append] at h2 h3
  omega

end PlatLoopsSanity

end Published3
