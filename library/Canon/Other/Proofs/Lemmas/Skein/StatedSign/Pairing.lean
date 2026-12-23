import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Option
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The signed value of a pairing of ranked signed points

Let `u` square to `-1`. A pair of opposite signs weighs `u⁻¹` if the lower point is `-` and
`-u⁻¹` otherwise, a pair of equal signs weighs zero, and a pairing has the product of these
weights times `-1` to the number of interlaced pairs: a Pfaffian term. Contracting two points of
neighbouring rank with the same form joins their pairs, and closes one pair to the factor `-2`.
-/

noncomputable section

namespace Canon.Skein.StatedSign

variable {R : Type*} [CommRing R] {ι κ : Type*}

/-- The sign of the order of two reals, zero if they are equal. -/
def orderSign (R : Type*) [CommRing R] (x y : ℝ) : R :=
  if x < y then 1 else if y < x then -1 else 0

lemma orderSign_swap (x y : ℝ) : orderSign R y x = -orderSign R x y := by
  rcases lt_trichotomy x y with h | rfl | h <;> simp_all [orderSign, not_lt_of_gt]

lemma orderSign_sq {x y : ℝ} (h : x ≠ y) : orderSign R x y * orderSign R x y = 1 := by
  rcases lt_or_gt_of_ne h with h | h <;> simp [orderSign, h, not_lt_of_gt h]

lemma orderSign_congr {x y x' y' : ℝ} (h : x < y ↔ x' < y') (h' : y < x ↔ y' < x') :
    orderSign R x y = orderSign R x' y' := by
  simp [orderSign, h, h']

/-- The form on signs: `u` on `(+,-)`, `-u` on `(-,+)`. -/
def signForm (u : R) (a b : ℤˣ) : R := if a = b then 0 else if a = 1 then u else -u

lemma signForm_swap (u : R) (a b : ℤˣ) : signForm u b a = -signForm u a b := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp +decide [signForm]

/-- The sum over two signs weighted by the form. -/
def contract (u : R) (f : ℤˣ → ℤˣ → R) : R := u * f 1 (-1) - u * f (-1) 1

/-- The weight of a pair. -/
def pairWeight (u : R) (r : ι × Bool → ℝ) (s : ι × Bool → ℤˣ) (i : ι) : R :=
  orderSign R (r (i, false)) (r (i, true)) * signForm u (s (i, false)) (s (i, true))

open scoped Classical in
/-- The sign of a pair of pairs: `-1` if they are interlaced. -/
def crossSign (R : Type*) [CommRing R] (r : ι × Bool → ℝ) (i j : ι) : R :=
  if i = j then 1 else
    orderSign R (r (i, false)) (r (j, false)) * orderSign R (r (i, false)) (r (j, true)) *
      (orderSign R (r (i, true)) (r (j, false)) * orderSign R (r (i, true)) (r (j, true)))

lemma crossSign_comm (r : ι × Bool → ℝ) (i j : ι) : crossSign R r i j = crossSign R r j i := by
  rcases eq_or_ne i j with rfl | h
  · rfl
  rw [crossSign, crossSign, if_neg h, if_neg h.symm, orderSign_swap (r (i, false)) (r (j, false)),
    orderSign_swap (r (i, false)) (r (j, true)), orderSign_swap (r (i, true)) (r (j, false)),
    orderSign_swap (r (i, true)) (r (j, true))]
  ring

/-- The value of a pairing of ranked signed points. -/
def pairingValue [Fintype ι] (u : R) (r : ι × Bool → ℝ) (s : ι × Bool → ℤˣ) : R :=
  (∏ i, pairWeight u r s i) *
    ∏ z : Sym2 ι, Sym2.lift ⟨crossSign R r, crossSign_comm r⟩ z

lemma pairWeight_congr {r : ι × Bool → ℝ} {r' : κ × Bool → ℝ} {s : ι × Bool → ℤˣ}
    {s' : κ × Bool → ℤˣ} (u : R) {i : ι} {j : κ} (f : Bool)
    (hr : ∀ b c, r (i, b) < r (i, c) ↔ r' (j, xor f b) < r' (j, xor f c))
    (hs : ∀ b, s (i, b) = s' (j, xor f b)) : pairWeight u r s i = pairWeight u r' s' j := by
  rw [pairWeight, pairWeight, orderSign_congr (hr false true) (hr true false), hs, hs]
  cases f
  · rfl
  · simp only [Bool.xor_false, Bool.xor_true, Bool.not_true]
    rw [orderSign_swap, signForm_swap]
    ring

/-- The value depends only on the pairs, the order of the ranks and the signs. -/
theorem pairingValue_congr [Fintype ι] [Fintype κ] (u : R) {r : ι × Bool → ℝ}
    {r' : κ × Bool → ℝ} {s : ι × Bool → ℤˣ} {s' : κ × Bool → ℤˣ} (e : ι ≃ κ) (f : ι → Bool)
    (hr : ∀ i b j c, r (i, b) < r (j, c) ↔ r' (e i, xor (f i) b) < r' (e j, xor (f j) c))
    (hs : ∀ i b, s (i, b) = s' (e i, xor (f i) b)) :
    pairingValue u r s = pairingValue u r' s' := by
  refine congrArg₂ (· * ·)
    (Fintype.prod_equiv e _ _ fun i => pairWeight_congr u (f i) (fun b c => hr i b i c) (hs i)) ?_
  refine Fintype.prod_bijective (Sym2.map e) ⟨Sym2.map.injective e.injective,
    fun z => ⟨Sym2.map e.symm z, by simp [Sym2.map_map]⟩⟩ _ _ fun z => ?_
  induction z using Sym2.ind with
  | h i j =>
    show crossSign R r i j = crossSign R r' (e i) (e j)
    rcases eq_or_ne i j with rfl | hij
    · simp [crossSign]
    have key : ∀ b c, orderSign R (r (i, b)) (r (j, c)) =
        orderSign R (r' (e i, xor (f i) b)) (r' (e j, xor (f j) c)) := fun b c =>
      orderSign_congr (hr i b j c) (hr j c i b)
    rw [crossSign, crossSign, if_neg hij, if_neg (e.injective.ne hij), key, key, key, key]
    cases f i <;> cases f j <;> simp <;> ring

/-- One pair set aside. -/
theorem pairingValue_option [Fintype κ] (u : R) (r : Option κ × Bool → ℝ)
    (s : Option κ × Bool → ℤˣ) :
    pairingValue u r s = pairWeight u r s none * (∏ j, crossSign R r none (some j)) *
      pairingValue u (fun p => r (some p.1, p.2)) fun p => s (some p.1, p.2) := by
  classical
  let φ : Option κ ⊕ Sym2 κ → Sym2 (Option κ) := Sum.elim (fun x => s(none, x)) (Sym2.map some)
  have hφ : Function.Bijective φ := by
    constructor
    · rintro (x | z) (y | w) h
      · obtain rfl : x = y := by
          rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h, h'⟩
          exacts [h, h'.trans h]
        rfl
      · induction w using Sym2.ind with
        | h a b => simp [φ] at h
      · induction z using Sym2.ind with
        | h a b => simp [φ] at h
      · exact congrArg Sum.inr (Sym2.map.injective (Option.some_injective κ) h)
    · intro z
      induction z using Sym2.ind with
      | h a b =>
        cases a with
        | none => exact ⟨.inl b, rfl⟩
        | some a =>
          cases b with
          | none => exact ⟨.inl (some a), Sym2.eq_swap⟩
          | some b => exact ⟨.inr s(a, b), rfl⟩
  have hrest : ∀ z : Sym2 κ, Sym2.lift ⟨crossSign R r, crossSign_comm r⟩ (Sym2.map some z) =
      Sym2.lift ⟨crossSign R fun p => r (some p.1, p.2), crossSign_comm _⟩ z := fun z => by
    induction z using Sym2.ind with
    | h a b => simp [crossSign]
  have hnone : ∀ x : Option κ,
      Sym2.lift ⟨crossSign R r, crossSign_comm r⟩ (φ (.inl x)) = crossSign R r none x :=
    fun _ => rfl
  rw [pairingValue, Fintype.prod_option,
    ← Fintype.prod_bijective φ hφ (fun x => Sym2.lift ⟨crossSign R r, crossSign_comm r⟩ (φ x))
      (Sym2.lift ⟨crossSign R r, crossSign_comm r⟩) fun _ => rfl,
    Fintype.prod_sum_type, Fintype.prod_option]
  simp only [hnone]
  rw [show crossSign R r none none = 1 from if_pos rfl]
  simp only [φ, Sum.elim_inr, hrest, pairingValue]
  have hw : ∀ j, pairWeight u r s (some j) =
      pairWeight u (fun p => r (some p.1, p.2)) (fun p => s (some p.1, p.2)) j := fun _ => rfl
  simp only [hw]
  ring

variable {u : R} (hu : u * u = -1)

include hu in
/-- Contracting the two points of one pair gives `-2`. -/
theorem contract_self [Fintype κ] {r : Option κ × Bool → ℝ} (hr : Function.Injective r)
    (s : κ × Bool → ℤˣ) (hlt : r (none, false) < r (none, true))
    (hadj : ∀ q : κ × Bool,
      r (some q.1, q.2) < r (none, false) ↔ r (some q.1, q.2) < r (none, true)) :
    contract u (fun a b => pairingValue u r fun p : Option κ × Bool =>
        p.1.elim (cond p.2 b a) fun j => s (j, p.2)) =
      -2 * pairingValue u (fun p => r (some p.1, p.2)) s := by
  have hne : ∀ (j : κ) (b c : Bool), r (none, b) ≠ r (some j, c) := fun j b c h => by
    simpa using hr h
  have hsame : ∀ (j : κ) (c : Bool),
      orderSign R (r (none, true)) (r (some j, c)) =
        orderSign R (r (none, false)) (r (some j, c)) := fun j c => by
    have h := hadj (j, c)
    refine orderSign_congr ⟨fun e => ?_, fun e => ?_⟩ h.symm
    · exact lt_trans hlt e
    · rcases lt_or_gt_of_ne (hne j true c) with e' | e'
      · exact e'
      · exact absurd (h.2 e') (not_lt_of_gt e)
  have hc : ∀ j, crossSign R r none (some j) = 1 := fun j => by
    rw [crossSign, if_neg (Option.some_ne_none j).symm, hsame, hsame, mul_mul_mul_comm,
      orderSign_sq (hne j false false), orderSign_sq (hne j false true), one_mul]
  simp only [contract, pairingValue_option, hc, Finset.prod_const_one, mul_one, pairWeight,
    Option.elim_none, Option.elim_some, cond_true, cond_false]
  rw [show orderSign R (r (none, false)) (r (none, true)) = 1 from if_pos hlt]
  simp +decide only [signForm, ↓reduceIte]
  linear_combination (2 * pairingValue u (fun p => r (some p.1, p.2)) s) * hu

include hu in
/-- Contracting points of two pairs joins the two pairs. -/
theorem contract_join [Fintype κ] {r : Option (Option κ) × Bool → ℝ} (hr : Function.Injective r)
    (x y : ℤˣ) (s : κ × Bool → ℤˣ) (hlt : r (none, true) < r (some none, true))
    (hadj : ∀ q, q ≠ (none, true) → q ≠ (some none, true) →
      (r q < r (none, true) ↔ r q < r (some none, true))) :
    contract u (fun a b => pairingValue u r fun p : Option (Option κ) × Bool =>
        p.1.elim (cond p.2 a x) fun i => i.elim (cond p.2 b y) fun j => s (j, p.2)) =
      pairingValue u
        (fun p : Option κ × Bool =>
          p.1.elim (cond p.2 (r (some none, false)) (r (none, false))) fun j =>
            r (some (some j), p.2))
        fun p : Option κ × Bool => p.1.elim (cond p.2 y x) fun j => s (j, p.2) := by
  set ra := r (none, true) with hra
  set rb := r (some none, true) with hrb
  set rx := r (none, false) with hrx
  set ry := r (some none, false) with hry
  have hne : ∀ {p q : Option (Option κ) × Bool}, p ≠ q → r p ≠ r q := fun h e => h (hr e)
  have hsame : ∀ q, q ≠ (none, true) → q ≠ (some none, true) →
      orderSign R (r q) rb = orderSign R (r q) ra := fun q h1 h2 => by
    refine orderSign_congr (hadj q h1 h2).symm ⟨fun e => lt_trans hlt e, fun e => ?_⟩
    rcases lt_or_gt_of_ne (hne h2) with e' | e'
    · exact absurd ((hadj q h1 h2).2 e') (not_lt_of_gt e)
    · exact e'
  have hsame' : ∀ q, q ≠ (none, true) → q ≠ (some none, true) →
      orderSign R rb (r q) = orderSign R ra (r q) := fun q h1 h2 => by
    rw [orderSign_swap (r q) rb, hsame q h1 h2, ← orderSign_swap]
  have hab : orderSign R ra rb = 1 := if_pos hlt
  have hxa := orderSign_sq (R := R) (hne (p := (none, false)) (q := (none, true)) (by simp))
  have hya := orderSign_sq (R := R) (hne (p := (some none, false)) (q := (none, true)) (by simp))
  rw [← hra, ← hrx] at hxa
  rw [← hra, ← hry] at hya
  have hW : ∀ j : κ,
      crossSign R r none (some (some j)) * crossSign R r (some none) (some (some j)) =
      crossSign R (fun p : Option κ × Bool => p.1.elim (cond p.2 ry rx) fun j =>
        r (some (some j), p.2)) none (some j) := fun j => by
    have e : ∀ c, orderSign R ra (r (some (some j), c)) * orderSign R rb (r (some (some j), c)) =
        1 := fun c => by
      rw [hsame' _ (by simp) (by simp), hra]
      exact orderSign_sq (hne (by simp))
    simp only [crossSign, Option.some_inj, reduceCtorEq, ↓reduceIte, Option.elim_none,
      Option.elim_some, cond_true, cond_false]
    rw [← hra, ← hrb, ← hrx, ← hry]
    linear_combination orderSign R rx (r (some (some j), false)) *
      orderSign R rx (r (some (some j), true)) * orderSign R ry (r (some (some j), false)) *
      orderSign R ry (r (some (some j), true)) * (orderSign R ra (r (some (some j), true)) *
        orderSign R rb (r (some (some j), true)) * e false + e true)
  have hsplit : ∀ t : Option (Option κ) × Bool → ℤˣ, pairingValue u r t =
      pairWeight u r t none * pairWeight u r t (some none) * crossSign R r none (some none) *
        (∏ j, crossSign R r none (some (some j)) * crossSign R r (some none) (some (some j))) *
        pairingValue u (fun p => r (some (some p.1), p.2)) fun p => t (some (some p.1), p.2) := by
    intro t
    rw [pairingValue_option, Fintype.prod_option, pairingValue_option, Finset.prod_mul_distrib]
    have h1 : pairWeight u (fun p : Option κ × Bool => r (some p.1, p.2))
        (fun p => t (some p.1, p.2)) none = pairWeight u r t (some none) := rfl
    have h2 : ∀ j, crossSign R (fun p : Option κ × Bool => r (some p.1, p.2)) none (some j) =
        crossSign R r (some none) (some (some j)) := fun j => by simp [crossSign]
    simp only [h1, h2]
    ring
  have hX : crossSign R r none (some none) = orderSign R rx ry * orderSign R rx rb *
      (orderSign R ra ry * orderSign R ra rb) := by
    simp [crossSign, ra, rb, rx, ry]
  simp only [contract, hsplit]
  rw [pairingValue_option]
  simp only [hW, hX, pairWeight, Option.elim_none, Option.elim_some, cond_true, cond_false]
  rw [← hra, ← hrb, ← hrx, ← hry]
  rw [hsame (none, false) (by simp) (by simp), hab]
  have hxy : orderSign R ry rb = orderSign R ry ra := hsame (some none, false) (by simp) (by simp)
  rw [hxy, orderSign_swap ry ra]
  generalize orderSign R rx ra = S at hxa
  generalize orderSign R ry ra = T at hya
  generalize orderSign R rx ry = X
  generalize (∏ j, crossSign R (fun p : Option κ × Bool => p.1.elim (cond p.2 ry rx) fun j =>
    r (some (some j), p.2)) none (some j)) = P
  generalize pairingValue u (fun p => r (some (some p.1), p.2)) s = V
  rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl <;>
    simp +decide only [signForm, ↓reduceIte]
  · ring
  · linear_combination -(X * P * V * u * T * T * S * S) * hu + (u * X * P * V * T * T) * hxa +
      (u * X * P * V) * hya
  · linear_combination (X * P * V * u * T * T * S * S) * hu - (u * X * P * V * T * T) * hxa -
      (u * X * P * V) * hya
  · ring

/-- Exchanging the ranks of two neighbours changes the sign. -/
theorem pairingValue_swap [Fintype ι] [DecidableEq ι] {r : ι × Bool → ℝ}
    (hr : Function.Injective r) (s : ι × Bool → ℤˣ) {p q : ι × Bool} (hlt : r p < r q)
    (hadj : ∀ z, z ≠ p → z ≠ q → (r z < r p ↔ r z < r q)) :
    pairingValue u (r ∘ Equiv.swap p q) s = -pairingValue u r s := by
  classical
  set r' := r ∘ Equiv.swap p q with hr'
  have hne : ∀ {x y : ι × Bool}, x ≠ y → r x ≠ r y := fun h e => h (hr e)
  have hadj' : ∀ z, z ≠ p → z ≠ q → (r p < r z ↔ r q < r z) := fun z hzp hzq => by
    have h := hadj z hzp hzq
    refine ⟨fun e => ?_, hlt.trans⟩
    rcases lt_or_gt_of_ne (hne hzq) with e' | e'
    exacts [absurd (h.2 e') (not_lt_of_gt e), e']
  have hswap : ∀ z, z ≠ p → z ≠ q → r' z = r z := fun z hzp hzq => by
    simp [hr', Equiv.swap_apply_of_ne_of_ne hzp hzq]
  have hp' : r' p = r q := by simp [hr']
  have hq' : r' q = r p := by simp [hr']
  have hord : ∀ x y, ¬(x = p ∧ y = q) → ¬(x = q ∧ y = p) →
      (r' x < r' y ↔ r x < r y) := by
    intro x y h1 h2
    rcases eq_or_ne x p with rfl | hxp
    · rcases eq_or_ne y x with rfl | hyp
      · simp
      · have hyq : y ≠ q := fun e => h1 ⟨rfl, e⟩
        rw [hp', hswap y hyp hyq, hadj' y hyp hyq]
    rcases eq_or_ne x q with rfl | hxq
    · rcases eq_or_ne y x with rfl | hyq
      · simp
      · have hyp : y ≠ p := fun e => h2 ⟨rfl, e⟩
        rw [hq', hswap y hyp hyq, hadj' y hyp hyq]
    rw [hswap x hxp hxq]
    rcases eq_or_ne y p with rfl | hyp
    · rw [hp', hadj x hxp hxq]
    rcases eq_or_ne y q with rfl | hyq
    · rw [hq', hadj x hxp hxq]
    rw [hswap y hyp hyq]
  have hpq : orderSign R (r' p) (r' q) = -orderSign R (r p) (r q) := by
    simp [hr', orderSign_swap (r p) (r q)]
  have hqp : orderSign R (r' q) (r' p) = -orderSign R (r q) (r p) := by
    simp [hr', orderSign_swap (r q) (r p)]
  have hO : ∀ x y, ¬(x = p ∧ y = q) → ¬(x = q ∧ y = p) →
      orderSign R (r' x) (r' y) = orderSign R (r x) (r y) := fun x y h1 h2 =>
    orderSign_congr (hord x y h1 h2) (hord y x (fun h => h2 ⟨h.2, h.1⟩) fun h => h1 ⟨h.2, h.1⟩)
  obtain ⟨i, b⟩ := p
  obtain ⟨j, c⟩ := q
  by_cases hij : i = j
  · subst hij
    have hbc : b ≠ c := fun e => hlt.ne (by rw [e])
    have hw : pairWeight u r' s i = -pairWeight u r s i := by
      rw [pairWeight, pairWeight]
      cases b <;> cases c
      exacts [absurd rfl hbc, by rw [hpq]; ring, by rw [hqp]; ring, absurd rfl hbc]
    have hw' : ∀ k, k ≠ i → pairWeight u r' s k = pairWeight u r s k := fun k hk => by
      rw [pairWeight, pairWeight, hO _ _ (by simp [hk]) (by simp [hk])]
    have hc : ∀ k l, crossSign R r' k l = crossSign R r k l := fun k l => by
      unfold crossSign
      split_ifs with hkl
      · rfl
      rw [hO, hO, hO, hO] <;> rintro ⟨e₁, e₂⟩ <;>
        exact hkl ((congrArg Prod.fst e₁).trans (congrArg Prod.fst e₂).symm)
    rw [pairingValue, pairingValue, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hw,
      Finset.prod_congr rfl fun k hk => hw' k (Finset.ne_of_mem_erase hk)]
    rw [← Finset.mul_prod_erase _ (pairWeight u r s) (Finset.mem_univ i),
      show (fun z => Sym2.lift ⟨crossSign R r', crossSign_comm r'⟩ z) =
        fun z => Sym2.lift ⟨crossSign R r, crossSign_comm r⟩ z from funext fun z =>
          Sym2.ind hc z]
    ring
  · have hw : ∀ k, pairWeight u r' s k = pairWeight u r s k := fun k => by
      rw [pairWeight, pairWeight, hO] <;> rintro ⟨e₁, e₂⟩ <;> first
        | exact hij ((congrArg Prod.fst e₁).symm.trans (congrArg Prod.fst e₂))
        | exact hij ((congrArg Prod.fst e₂).symm.trans (congrArg Prod.fst e₁))
    have hc : crossSign R r' i j = -crossSign R r i j := by
      unfold crossSign
      rw [if_neg hij, if_neg hij]
      cases b <;> cases c <;>
      · simp only [hpq]
        rw [hO _ _ (by simp) (by simp [hij]),
          hO _ _ (by simp) (by simp [hij]),
          hO _ _ (by simp) (by simp [hij])]
        ring
    have hc' : ∀ z : Sym2 ι, z ≠ s(i, j) →
        Sym2.lift ⟨crossSign R r', crossSign_comm r'⟩ z =
          Sym2.lift ⟨crossSign R r, crossSign_comm r⟩ z := fun z => by
      induction z using Sym2.ind with
      | h k l =>
        intro h
        show crossSign R r' k l = crossSign R r k l
        unfold crossSign
        split_ifs with hkl
        · rfl
        rw [hO, hO, hO, hO] <;> rintro ⟨e₁, e₂⟩ <;> first
          | exact h (Sym2.eq_iff.2 (.inl ⟨congrArg Prod.fst e₁, congrArg Prod.fst e₂⟩))
          | exact h (Sym2.eq_iff.2 (.inr ⟨congrArg Prod.fst e₁, congrArg Prod.fst e₂⟩))
    rw [pairingValue, pairingValue, funext hw,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ s(i, j)),
      Finset.prod_congr rfl fun z hz => hc' z (Finset.ne_of_mem_erase hz)]
    rw [← Finset.mul_prod_erase _ (fun z => Sym2.lift ⟨crossSign R r, crossSign_comm r⟩ z)
      (Finset.mem_univ s(i, j))]
    simp only [Sym2.lift_mk, hc]
    ring

end Canon.Skein.StatedSign

end
