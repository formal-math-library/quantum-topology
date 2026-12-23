import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.LoopCrossings
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationSum
import Mathlib.Algebra.Ring.NegOnePow

/-!
# The parity of crossings and turns of one component

Give the ends of a colour in a closed diagram one of two states, one of them odd: a crossing of
two odd ends and an odd extremum that runs to the right count `-1`. The signed sum over all
choices carried along the diagram is invariant under the change of one state, hence it vanishes
when the colour occurs. If only the two constant choices are carried along, as for one component,
it is `1 + (-1)^n`, where `n` counts the crossings and the turns to the right, so `n` is odd.

## Main results

* `Canon.UnrolledWeightModule.odd_sum_underTerm_add_turnTerm`
-/

noncomputable section

namespace Canon.UnrolledWeightModule

open SlicedTangle ColourSplit
open scoped Classical

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {c₀ : κ}

/-- The sign of a state. -/
private def bitSign (x : Bool) : ℤ := if x then 1 else -1

variable (c₀) in
/-- The sign of a step between two choices: `-1` at a crossing of two odd ends and at an odd
extremum that runs to the right. -/
private def stepSign (x : Slice κ Coupon) (S U : List Bool) : ℤ :=
  match x.gen with
  | .crossing _ _ _ => if (S.drop x.left.length).take 2 = [false, false] then -1 else 1
  | .cup a => if a = (c₀, false) ∧ (U.drop x.left.length).headI = false then -1 else 1
  | .cap a => if a = (c₀, true) ∧ (S.drop x.left.length).headI = false then -1 else 1
  | .coupon _ => 1

variable (c₀) in
/-- A function of the choices above a slice, pulled back to the choices below it. -/
private def transfer (x : Slice κ Coupon) (φ : List Bool → ℤ) (S : List Bool) : ℤ :=
  ∑ U ∈ patterns c₀ x.tgt, if IsStep x S U then stepSign c₀ x S U * φ U else 0

variable (c₀) in
/-- The signed sum of a function at the choices with the state of one end changed. -/
private def flipSum : List (TangleEnd κ) → (List Bool → ℤ) → List Bool → ℤ
  | a :: L, φ, x :: S => (if a.1 = c₀ ∧ x = a.2 then φ ((!x) :: S) else 0) +
      bitSign x * flipSum L (fun U => φ (x :: U)) S
  | _, _, _ => 0

variable (c₀) in
/-- The signed sum over the choices carried along a word. -/
private def chainSum : List (Slice κ Coupon) → List Bool → ℤ
  | [], _ => 1
  | x :: w, S => transfer c₀ x (chainSum w) S

variable (c₀) in
/-- The sign of choices along a word. -/
private def chainWeight : List Bool → List (Slice κ Coupon) → List (List Bool) → ℤ
  | S, x :: w, U :: Us => stepSign c₀ x S U * chainWeight U w Us
  | _, _, _ => 1

private lemma mem_patterns_cons {a : TangleEnd κ} {s : List (TangleEnd κ)} {x : Bool}
    {S : List Bool} :
    x :: S ∈ patterns c₀ (a :: s) ↔ x ∈ bits c₀ a ∧ S ∈ patterns c₀ s := by
  simp [patterns]

private lemma exists_of_mem_patterns_cons {a : TangleEnd κ} {s : List (TangleEnd κ)}
    {S : List Bool} (h : S ∈ patterns c₀ (a :: s)) :
    ∃ x T, S = x :: T ∧ x ∈ bits c₀ a ∧ T ∈ patterns c₀ s := by
  obtain ⟨⟨x, T⟩, hT, rfl⟩ := Finset.mem_image.1 h
  exact ⟨x, T, rfl, Finset.mem_product.1 hT⟩

private lemma sum_patterns_cons (a : TangleEnd κ) (s : List (TangleEnd κ))
    (f : List Bool → ℤ) :
    ∑ U ∈ patterns c₀ (a :: s), f U = ∑ x ∈ bits c₀ a, ∑ U ∈ patterns c₀ s, f (x :: U) := by
  rw [patterns, Finset.sum_image (fun p _ q _ e => by simpa [Prod.ext_iff] using e),
    Finset.sum_product]

private lemma isStep_cons {c : TangleEnd κ} {l R : List (TangleEnd κ)} {g : Generator κ Coupon}
    {x y : Bool} {S U : List Bool} :
    IsStep (⟨c :: l, g, R⟩ : Slice κ Coupon) (x :: S) (y :: U) ↔
      x = y ∧ IsStep (⟨l, g, R⟩ : Slice κ Coupon) S U := by
  constructor
  · rintro ⟨_ | ⟨z, A⟩, M, N, B, hS, hU, hA, hM, hN, hc⟩
    · simp at hA
    · simp only [List.cons_append, List.cons.injEq] at hS hU
      exact ⟨hS.1.trans hU.1.symm, A, M, N, B, hS.2, hU.2, by simpa using hA, hM, hN, hc⟩
  · rintro ⟨rfl, A, M, N, B, hS, hU, hA, hM, hN, hc⟩
    exact ⟨x :: A, M, N, B, by simp [hS], by simp [hU], by simp [hA], hM, hN, hc⟩

private lemma transfer_cons {c : TangleEnd κ} {l R : List (TangleEnd κ)} {g : Generator κ Coupon}
    (φ : List Bool → ℤ) {x : Bool} (hx : x ∈ bits c₀ c) (S : List Bool) :
    transfer c₀ (⟨c :: l, g, R⟩ : Slice κ Coupon) φ (x :: S) =
      transfer c₀ (⟨l, g, R⟩ : Slice κ Coupon) (fun U => φ (x :: U)) S := by
  refine (sum_patterns_cons (c₀ := c₀) c (l ++ (g.tgt ++ R)) _).trans ?_
  rw [Finset.sum_eq_single_of_mem x hx fun y _ hy => Finset.sum_eq_zero fun U _ =>
    if_neg fun h => hy (isStep_cons.1 h).1.symm]
  refine Finset.sum_congr rfl fun U _ => ?_
  simp only [isStep_cons, true_and]
  cases g <;> rfl

/-- The choices above an elementary tangle with nothing to the left. -/
private lemma transfer_crossing {a b : TangleEnd κ} {o : Bool} {R : List (TangleEnd κ)}
    (φ : List Bool → ℤ) {p q : Bool} (hp : p ∈ bits c₀ a) (hq : q ∈ bits c₀ b) {B : List Bool}
    (hB : B ∈ patterns c₀ R) :
    transfer c₀ (⟨[], .crossing a b o, R⟩ : Slice κ Coupon) φ (p :: q :: B) =
      (if p = false ∧ q = false then -1 else 1) * φ (q :: p :: B) := by
  have h : ∀ U, IsStep (⟨[], .crossing a b o, R⟩ : Slice κ Coupon) (p :: q :: B) U ↔
      U = q :: p :: B := fun U => by
    constructor
    · rintro ⟨A, M, N, B', hS, hU, hA, -, -, p', q', rfl, rfl⟩
      obtain rfl := List.length_eq_zero_iff.1 hA
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hS hU
      rw [hU, hS.1, hS.2.1, hS.2.2]
    · rintro rfl
      exact ⟨[], [p, q], [q, p], B, rfl, rfl, rfl, rfl, rfl, p, q, rfl, rfl⟩
  simp only [transfer, h, Slice.tgt, Generator.tgt, List.nil_append, List.cons_append]
  rw [Finset.sum_ite_eq', if_pos (mem_patterns_cons.2 ⟨hq, mem_patterns_cons.2 ⟨hp, hB⟩⟩)]
  simp [stepSign]

private lemma transfer_cup {a : TangleEnd κ} {R : List (TangleEnd κ)} (φ : List Bool → ℤ)
    {B : List Bool} (hB : B ∈ patterns c₀ R) :
    transfer c₀ (⟨[], .cup a, R⟩ : Slice κ Coupon) φ B =
      ∑ p ∈ bits c₀ a, (if a = (c₀, false) ∧ p = false then -1 else 1) * φ (p :: p :: B) := by
  refine (sum_patterns_cons (c₀ := c₀) a (a.flip :: R) _).trans
    (Finset.sum_congr rfl fun p hp => ?_)
  have h : ∀ U, IsStep (⟨[], .cup a, R⟩ : Slice κ Coupon) B (p :: U) ↔ U = p :: B := fun U => by
    constructor
    · rintro ⟨A, M, N, B', hS, hU, hA, hM, -, p', rfl⟩
      obtain rfl := List.length_eq_zero_iff.1 hA
      obtain rfl := List.length_eq_zero_iff.1 hM
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hS hU
      rw [hU.2, hU.1, hS]
    · rintro rfl
      exact ⟨[], [], [p, p], B, rfl, rfl, rfl, rfl, rfl, p, rfl⟩
  simp only [h]
  rw [Finset.sum_ite_eq',
    if_pos (mem_patterns_cons.2 ⟨(show bits c₀ a.flip = bits c₀ a from rfl) ▸ hp, hB⟩)]
  simp [stepSign]

private lemma transfer_cap {a : TangleEnd κ} {R : List (TangleEnd κ)} (φ : List Bool → ℤ)
    (p q : Bool) {B : List Bool} (hB : B ∈ patterns c₀ R) :
    transfer c₀ (⟨[], .cap a, R⟩ : Slice κ Coupon) φ (p :: q :: B) =
      if p = q then (if a = (c₀, true) ∧ p = false then -1 else 1) * φ B else 0 := by
  have h : ∀ U, IsStep (⟨[], .cap a, R⟩ : Slice κ Coupon) (p :: q :: B) U ↔
      p = q ∧ U = B := fun U => by
    constructor
    · rintro ⟨A, M, N, B', hS, hU, hA, -, hN, p', rfl⟩
      obtain rfl := List.length_eq_zero_iff.1 hA
      obtain rfl := List.length_eq_zero_iff.1 hN
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hS hU
      exact ⟨hS.1.trans hS.2.1.symm, hU.trans hS.2.2.symm⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨[], [p, p], [], U, rfl, rfl, rfl, rfl, rfl, p, rfl⟩
  simp only [transfer, h, Slice.tgt, Generator.tgt, List.nil_append]
  by_cases hpq : p = q
  · subst hpq
    simp only [true_and]
    rw [Finset.sum_ite_eq', if_pos hB]
    simp [stepSign]
  · simp [hpq]

/-- Ends of other colours have only the even state. -/
private lemma sum_patterns_append : ∀ {t : List (TangleEnd κ)}, (∀ a ∈ t, a.1 ≠ c₀) →
    ∀ (R : List (TangleEnd κ)) (f : List Bool → ℤ),
    ∑ U ∈ patterns c₀ (t ++ R), f U = ∑ V ∈ patterns c₀ R, f (List.replicate t.length true ++ V)
  | [], _, R, f => rfl
  | a :: t, h, R, f => by
    obtain ⟨ha, ht⟩ := List.forall_mem_cons.1 h
    rw [List.cons_append, sum_patterns_cons, show bits c₀ a = {true} from if_neg ha,
      Finset.sum_singleton, sum_patterns_append ht]
    rfl

private lemma eq_replicate : ∀ {t : List (TangleEnd κ)}, (∀ a ∈ t, a.1 ≠ c₀) →
    ∀ {M : List Bool}, M ∈ patterns c₀ t → M = List.replicate t.length true
  | [], _, M, h => by simpa [patterns] using h
  | a :: t, h, M, hM => by
    obtain ⟨b, T, rfl, hb, hT⟩ := exists_of_mem_patterns_cons hM
    obtain ⟨ha, ht⟩ := List.forall_mem_cons.1 h
    rw [bits, if_neg ha, Finset.mem_singleton] at hb
    rw [hb, eq_replicate ht hT]
    rfl

private lemma transfer_coupon {s t R : List (TangleEnd κ)} (box : Coupon s t)
    (ht : ∀ a ∈ t, a.1 ≠ c₀) (φ : List Bool → ℤ) {M B : List Bool} (hM : M.length = s.length)
    (hB : B ∈ patterns c₀ R) :
    transfer c₀ (⟨[], .coupon box, R⟩ : Slice κ Coupon) φ (M ++ B) =
      φ (List.replicate t.length true ++ B) := by
  have h : ∀ V, IsStep (⟨[], .coupon box, R⟩ : Slice κ Coupon) (M ++ B)
      (List.replicate t.length true ++ V) ↔ V = B := fun V => by
    constructor
    · rintro ⟨A, M', N, B', hS, hU, hA, hM', hN, -⟩
      obtain rfl := List.length_eq_zero_iff.1 hA
      rw [List.nil_append] at hS hU
      exact ((List.append_inj hU (by rw [hN]; simp [Generator.tgt])).2).trans
        (List.append_inj hS (by rw [hM', hM]; rfl)).2.symm
    · rintro rfl
      exact ⟨[], M, List.replicate t.length true, V, rfl, rfl, rfl, hM,
        by simp [Generator.tgt], trivial⟩
  refine (sum_patterns_append (c₀ := c₀) ht R _).trans ?_
  simp only [h]
  rw [Finset.sum_ite_eq', if_pos hB]
  simp [stepSign]

/-- Behind ends of other colours the change of one state is that of the rest. -/
private lemma flipSum_append : ∀ {t : List (TangleEnd κ)}, (∀ a ∈ t, a.1 ≠ c₀) →
    ∀ (R : List (TangleEnd κ)) (φ : List Bool → ℤ) (B : List Bool),
    flipSum c₀ (t ++ R) φ (List.replicate t.length true ++ B) =
      flipSum c₀ R (fun V => φ (List.replicate t.length true ++ V)) B
  | [], _, R, φ, B => rfl
  | a :: t, h, R, φ, B => by
    obtain ⟨ha, ht⟩ := List.forall_mem_cons.1 h
    simp only [List.length_cons, List.replicate_succ, List.cons_append, flipSum, ha, false_and,
      if_false, zero_add, bitSign, if_true, one_mul]
    exact flipSum_append ht R _ B

/-- The change of one state is linear and only sees allowed choices. -/
private lemma flipSum_congr : ∀ {L : List (TangleEnd κ)} {S : List Bool},
    S ∈ patterns c₀ L → ∀ {ι : Type} (t : Finset ι) (k : ι → ℤ) (ψ : ι → List Bool → ℤ)
    {φ : List Bool → ℤ}, (∀ U ∈ patterns c₀ L, φ U = ∑ i ∈ t, k i * ψ i U) →
    flipSum c₀ L φ S = ∑ i ∈ t, k i * flipSum c₀ L (ψ i) S
  | [], S, _, _, t, k, ψ, φ, _ => by simp [flipSum]
  | a :: L, S, hS, _, t, k, ψ, φ, h => by
    obtain ⟨x, S, rfl, hx, hS⟩ := exists_of_mem_patterns_cons hS
    simp only [flipSum]
    rw [flipSum_congr hS t k (fun i U => ψ i (x :: U)) fun U hU =>
      h _ (mem_patterns_cons.2 ⟨hx, hU⟩)]
    split_ifs with hc
    · rw [h _ (mem_patterns_cons.2 ⟨by simp [bits, hc.1], hS⟩), Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    · rw [zero_add, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring

/-- The change of one state is linear, for one term. -/
private lemma flipSum_congr_mul {L : List (TangleEnd κ)} {S : List Bool}
    (hS : S ∈ patterns c₀ L) {k : ℤ} {φ ψ : List Bool → ℤ}
    (h : ∀ U ∈ patterns c₀ L, φ U = k * ψ U) :
    flipSum c₀ L φ S = k * flipSum c₀ L ψ S := by
  simpa using flipSum_congr hS {()} (fun _ => k) (fun _ => ψ) fun U hU => by simp [h U hU]

/-- The change of one state commutes with an elementary tangle. -/
private lemma flipSum_transfer : ∀ (l : List (TangleEnd κ)) {R : List (TangleEnd κ)}
    (g : Generator κ Coupon)
    (_ : ∀ ⦃s t : List (TangleEnd κ)⦄ (box : Coupon s t), g = .coupon box →
      ∀ a ∈ s ++ t, a.1 ≠ c₀)
    (φ : List Bool → ℤ) {S : List Bool} (_ : S ∈ patterns c₀ (l ++ (g.src ++ R))),
    flipSum c₀ (l ++ (g.src ++ R)) (transfer c₀ (⟨l, g, R⟩ : Slice κ Coupon) φ) S =
      transfer c₀ (⟨l, g, R⟩ : Slice κ Coupon) (flipSum c₀ (l ++ (g.tgt ++ R)) φ) S
  | c :: l, R, g, hg, φ, S, hS => by
    obtain ⟨x, S, rfl, hx, hS⟩ := exists_of_mem_patterns_cons hS
    have e : transfer c₀ (⟨c :: l, g, R⟩ : Slice κ Coupon)
        (flipSum c₀ (c :: l ++ (g.tgt ++ R)) φ) (x :: S) =
        (if c.1 = c₀ ∧ x = c.2 then
          transfer c₀ (⟨l, g, R⟩ : Slice κ Coupon) (fun U => φ ((!x) :: U)) S else 0) +
        bitSign x * transfer c₀ (⟨l, g, R⟩ : Slice κ Coupon)
          (flipSum c₀ (l ++ (g.tgt ++ R)) fun U => φ (x :: U)) S := by
      rw [transfer_cons _ hx]
      unfold transfer
      simp only [List.cons_append, flipSum]
      split_ifs with hc
      · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun U _ => by split_ifs <;> ring
      · rw [Finset.mul_sum, zero_add]
        exact Finset.sum_congr rfl fun U _ => by split_ifs <;> ring
    rw [e, ← flipSum_transfer l g hg _ hS]
    simp only [List.cons_append, flipSum, transfer_cons φ hx]
    congr 1
    split_ifs with hc
    · exact transfer_cons φ (by simp [bits, hc.1]) S
    · rfl
  | [], R, .crossing a b o, _, φ, S, hS => by
    simp only [List.nil_append, Generator.src, List.cons_append] at hS
    obtain ⟨p, S, rfl, hp, hS⟩ := exists_of_mem_patterns_cons hS
    obtain ⟨q, B, rfl, hq, hB⟩ := exists_of_mem_patterns_cons hS
    simp only [List.nil_append, Generator.src, Generator.tgt, List.cons_append, flipSum]
    rw [transfer_crossing _ hp hq hB]
    simp only [flipSum]
    have e1 : a.1 = c₀ → transfer c₀ (⟨[], .crossing a b o, R⟩ : Slice κ Coupon) φ
        ((!p) :: q :: B) = (if (!p) = false ∧ q = false then -1 else 1) * φ (q :: (!p) :: B) :=
      fun ha => transfer_crossing φ (by simp [bits, ha]) hq hB
    have e2 : b.1 = c₀ → transfer c₀ (⟨[], .crossing a b o, R⟩ : Slice κ Coupon) φ
        (p :: (!q) :: B) = (if p = false ∧ (!q) = false then -1 else 1) * φ ((!q) :: p :: B) :=
      fun hb => transfer_crossing φ hp (by simp [bits, hb]) hB
    have e3 : flipSum c₀ R (fun U => transfer c₀ (⟨[], .crossing a b o, R⟩ : Slice κ Coupon) φ
        (p :: q :: U)) B = (if p = false ∧ q = false then -1 else 1) *
          flipSum c₀ R (fun U => φ (q :: p :: U)) B :=
      flipSum_congr_mul hB fun U hU => transfer_crossing φ hp hq hU
    rw [e3]
    by_cases ha : a.1 = c₀ <;> by_cases hb : b.1 = c₀ <;> obtain ⟨_, _ | _⟩ := a <;>
      obtain ⟨_, _ | _⟩ := b <;> cases p <;> cases q <;>
      simp_all [bitSign, bits] <;> ring
  | [], R, .cup a, _, φ, B, hB => by
    simp only [List.nil_append, Generator.src] at hB
    simp only [List.nil_append, Generator.src, Generator.tgt, List.cons_append]
    rw [transfer_cup _ hB, flipSum_congr hB (bits c₀ a)
      (fun p => if a = (c₀, false) ∧ p = false then -1 else 1) (fun p U => φ (p :: p :: U))
      fun U hU => transfer_cup φ hU]
    simp only [flipSum, TangleEnd.flip]
    obtain ⟨c, _ | _⟩ := a <;> by_cases hc : c = c₀ <;>
      simp [hc, bits, bitSign] <;> ring
  | [], R, .cap a, _, φ, S, hS => by
    simp only [List.nil_append, Generator.src, List.cons_append] at hS
    obtain ⟨p, S, rfl, hp, hS⟩ := exists_of_mem_patterns_cons hS
    obtain ⟨q, B, rfl, hq, hB⟩ := exists_of_mem_patterns_cons hS
    simp only [List.nil_append, Generator.src, Generator.tgt, List.cons_append, flipSum]
    have e3 : flipSum c₀ R (fun U => transfer c₀ (⟨[], .cap a, R⟩ : Slice κ Coupon) φ
        (p :: q :: U)) B =
        (if p = q then (if a = (c₀, true) ∧ p = false then -1 else 1) else 0) *
          flipSum c₀ R φ B :=
      flipSum_congr_mul hB fun U hU => by
        rw [transfer_cap φ p q hU]; split_ifs <;> simp
    rw [e3, transfer_cap _ p q hB, transfer_cap _ (!p) q hB, transfer_cap _ p (!q) hB]
    obtain ⟨c, _ | _⟩ := a <;> by_cases hc : c = c₀ <;> cases p <;> cases q <;>
      simp_all [bitSign, bits, TangleEnd.flip]
  | [], R, @Generator.coupon _ _ s t box, hg, φ, S, hS => by
    simp only [List.nil_append, Generator.src, Generator.tgt] at hS ⊢
    obtain ⟨M, hM, B, hB, rfl⟩ := mem_patterns_append hS
    have hs : ∀ a ∈ s, a.1 ≠ c₀ := fun a ha => hg box rfl a (List.mem_append_left _ ha)
    have ht : ∀ a ∈ t, a.1 ≠ c₀ := fun a ha => hg box rfl a (List.mem_append_right _ ha)
    have hl := length_of_mem_patterns hM
    rw [transfer_coupon box ht _ hl hB, flipSum_append ht]
    obtain rfl := eq_replicate hs hM
    refine (flipSum_append hs R _ B).trans ?_
    exact (flipSum_congr_mul hB (k := 1) fun U hU => by
      rw [transfer_coupon box ht φ hl hU, one_mul]).trans (one_mul _)

/-- The signed sum over the chains is that of the definition. -/
private lemma chainSum_eq_sum : ∀ (w : List (Slice κ Coupon)) (S : List Bool),
    chainSum c₀ w S =
      ∑ Us ∈ chains c₀ w, if ColourSplit.IsChain S w Us then chainWeight c₀ S w Us else 0
  | [], S => by
    rw [chains, Finset.sum_singleton, if_pos (show ColourSplit.IsChain S
      ([] : List (Slice κ Coupon)) [] from trivial)]
    rfl
  | x :: w, S => by
    rw [chains, Finset.sum_image (fun p _ q _ e => by simpa [Prod.ext_iff] using e),
      Finset.sum_product, chainSum, transfer]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [chainSum_eq_sum w U]
    simp only [ColourSplit.IsChain, chainWeight]
    split_ifs with hU
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun Us _ => by simp [hU]
    · simp [hU]

/-- The signed sum is invariant under the change of one state. -/
private lemma flipSum_chainSum : ∀ {s : List (TangleEnd κ)} {w : List (Slice κ Coupon)},
    IsPath s w [] →
    (∀ x ∈ w, ∀ ⦃u t : List (TangleEnd κ)⦄ (box : Coupon u t), x.gen = .coupon box →
      ∀ a ∈ u ++ t, a.1 ≠ c₀) →
    ∀ {S : List Bool}, S ∈ patterns c₀ s → flipSum c₀ s (chainSum c₀ w) S = 0
  | s, [], h, _, S, _ => by
    obtain rfl : s = [] := h
    rfl
  | s, ⟨l, g, R⟩ :: w, h, hbox, S, hS => by
    obtain ⟨rfl, h'⟩ := h
    obtain ⟨hg, hw⟩ := List.forall_mem_cons.1 hbox
    refine (flipSum_transfer l g hg (chainSum c₀ w) hS).trans (Finset.sum_eq_zero fun U hU => ?_)
    simp [show flipSum c₀ (l ++ (g.tgt ++ R)) (chainSum c₀ w) U = 0 from
      flipSum_chainSum h' hw hU]

/-- A minimum that creates the colour kills an invariant function. -/
private lemma transfer_cup_eq_zero : ∀ (l : List (TangleEnd κ)) {a : TangleEnd κ}
    {R : List (TangleEnd κ)} (_ : ∀ c ∈ l, c.1 ≠ c₀) (_ : ∀ c ∈ R, c.1 ≠ c₀) (_ : a.1 = c₀)
    {φ : List Bool → ℤ}
    (_ : ∀ U ∈ patterns c₀ (l ++ ([a, a.flip] ++ R)), flipSum c₀ (l ++ ([a, a.flip] ++ R)) φ U = 0)
    {S : List Bool} (_ : S ∈ patterns c₀ (l ++ R)),
    transfer c₀ (⟨l, .cup a, R⟩ : Slice κ Coupon) φ S = 0
  | c :: l, a, R, hl, hR, ha, φ, hQ, S, hS => by
    obtain ⟨hc, hl⟩ := List.forall_mem_cons.1 hl
    obtain ⟨x, T, rfl, hx, hT⟩ := exists_of_mem_patterns_cons hS
    rw [transfer_cons φ hx]
    refine transfer_cup_eq_zero l hl hR ha (fun U hU => ?_) hT
    rw [bits, if_neg hc, Finset.mem_singleton] at hx
    subst hx
    simpa [flipSum, hc, bitSign] using hQ (true :: U) (mem_patterns_cons.2 ⟨by simp [bits, hc], hU⟩)
  | [], a, R, _, hR, ha, φ, hQ, B, hB => by
    have hB' : B ∈ patterns c₀ R := hB
    obtain rfl := eq_replicate hR hB'
    have hR0 : ∀ ψ, flipSum c₀ R ψ (List.replicate R.length true) = 0 := fun ψ => by
      simpa [flipSum] using flipSum_append hR [] ψ []
    have h := hQ (a.2 :: (!a.2) :: List.replicate R.length true)
      (mem_patterns_cons.2 ⟨by simp [bits, ha], mem_patterns_cons.2
        ⟨by simp [bits, TangleEnd.flip, ha], hB'⟩⟩)
    obtain ⟨c, _ | _⟩ := a <;> obtain rfl : c = c₀ := ha <;>
      simp [flipSum, hR0, bitSign, TangleEnd.flip, transfer_cup _ hB', bits] at h ⊢ <;> omega

/-- If the colour occurs, the signed sum over the chains vanishes. -/
private lemma chainSum_eq_zero : ∀ {s : List (TangleEnd κ)} {w : List (Slice κ Coupon)},
    IsPath s w [] →
    (∀ x ∈ w, ∀ ⦃u t : List (TangleEnd κ)⦄ (box : Coupon u t), x.gen = .coupon box →
      ∀ a ∈ u ++ t, a.1 ≠ c₀) →
    (∀ a ∈ s, a.1 ≠ c₀) → (∃ x ∈ w, ∃ a ∈ x.tgt, a.1 = c₀) →
    ∀ {S : List Bool}, S ∈ patterns c₀ s → chainSum c₀ w S = 0
  | s, [], _, _, _, hocc, S, _ => by simp at hocc
  | s, ⟨l, g, R⟩ :: w, h, hbox, hs, hocc, S, hS => by
    obtain ⟨rfl, h'⟩ := h
    obtain ⟨hg, hw⟩ := List.forall_mem_cons.1 hbox
    by_cases hx : ∀ a ∈ l ++ (g.tgt ++ R), a.1 ≠ c₀
    · refine Finset.sum_eq_zero fun U hU => ?_
      obtain ⟨y, hy, a, ha, hac⟩ := hocc
      rcases List.mem_cons.1 hy with rfl | hy
      · exact absurd hac (hx a ha)
      · simp [chainSum_eq_zero h' hw hx ⟨y, hy, a, ha, hac⟩ hU]
    · push Not at hx
      obtain ⟨a, ha, hac⟩ := hx
      have hs' : ∀ b ∈ l ++ (g.src ++ R), b.1 ≠ c₀ := hs
      cases g with
      | crossing b b' o =>
        exact absurd hac (hs' a (by simp [Generator.src, Generator.tgt] at ha ⊢; tauto))
      | cap b =>
        exact absurd hac (hs' a (by simp [Generator.src, Generator.tgt] at ha ⊢; tauto))
      | @coupon u t box =>
        rcases List.mem_append.1 ha with ha | ha
        · exact absurd hac (hs' a (List.mem_append_left _ ha))
        rcases List.mem_append.1 ha with ha | ha
        · exact absurd hac (hg box rfl a (List.mem_append_right _ ha))
        · exact absurd hac (hs' a (List.mem_append_right _ (List.mem_append_right _ ha)))
      | cup b =>
        have hl : ∀ c ∈ l, c.1 ≠ c₀ := fun c hc => hs' c (List.mem_append_left _ hc)
        have hR : ∀ c ∈ R, c.1 ≠ c₀ := fun c hc =>
          hs' c (List.mem_append_right _ (List.mem_append_right _ hc))
        have hb : b.1 = c₀ := by
          simp [Generator.tgt] at ha
          rcases ha with ha | rfl | rfl | ha
          · exact absurd hac (hl a ha)
          · exact hac
          · exact hac
          · exact absurd hac (hR a ha)
        exact transfer_cup_eq_zero l hl hR hb (fun U hU => flipSum_chainSum h' hw hU) hS

/-- A constant choice is carried along. -/
private lemma isStep_constPattern (b : Bool) (x : Slice κ Coupon) :
    IsStep x (constPattern c₀ b x.src) (constPattern c₀ b x.tgt) := by
  obtain ⟨l, g, R⟩ := x
  refine ⟨constPattern c₀ b l, constPattern c₀ b g.src, constPattern c₀ b g.tgt,
    constPattern c₀ b R, by simp [constPattern, Slice.src], by simp [constPattern, Slice.tgt],
    by simp [constPattern], by simp [constPattern], by simp [constPattern], ?_⟩
  cases g
  · exact ⟨_, _, rfl, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · trivial

variable {δ : κ → ℤ} (h₀ : δ c₀ = 1) (hne : ∀ c, c ≠ c₀ → δ c = 0)
include h₀ hne

/-- The sign of a constant step. -/
private lemma stepSign_constPattern (b : Bool) (x : Slice κ Coupon) :
    stepSign c₀ x (constPattern c₀ b x.src) (constPattern c₀ b x.tgt) =
      if b then 1 else ((underTerm δ δ x.gen + turnTerm δ x.gen).negOnePow : ℤ) := by
  obtain ⟨l, g, R⟩ := x
  have hd : ∀ M : List (TangleEnd κ),
      (constPattern c₀ b (l ++ M)).drop l.length = constPattern c₀ b M := fun M => by
    simp [constPattern]
  simp only [stepSign, Slice.src, Slice.tgt, hd]
  rcases g with ⟨⟨c, o₁⟩, ⟨c', o₂⟩, o⟩ | ⟨c, o₁⟩ | ⟨c, o₁⟩ | box
  · by_cases hc : c = c₀ <;> by_cases hc' : c' = c₀ <;> cases b <;> cases o <;> cases o₁ <;>
      cases o₂ <;> simp [constPattern, Generator.src, underTerm, turnTerm, endWinding, hc, hc', h₀,
        hne]
  · by_cases hc : c = c₀ <;> cases b <;> cases o₁ <;>
      simp [constPattern, Generator.tgt, underTerm, turnTerm, hc, h₀, hne]
  · by_cases hc : c = c₀ <;> cases b <;> cases o₁ <;>
      simp [constPattern, Generator.src, underTerm, turnTerm, hc, h₀, hne]
  · cases b <;> simp [underTerm, turnTerm]

/-- A constant chain and its sign. -/
private lemma chainWeight_constChain (b : Bool) : ∀ {s : List (TangleEnd κ)}
    {w : List (Slice κ Coupon)}, IsPath s w [] →
    ColourSplit.IsChain (constPattern c₀ b s) w (constChain c₀ b w) ∧
      chainWeight c₀ (constPattern c₀ b s) w (constChain c₀ b w) =
        if b then 1 else
          (((w.map fun x => underTerm δ δ x.gen + turnTerm δ x.gen).sum).negOnePow : ℤ)
  | s, [], _ => ⟨trivial, by cases b <;> simp [chainWeight]⟩
  | s, x :: w, h => by
    obtain ⟨rfl, h'⟩ := h
    obtain ⟨hchain, hweight⟩ := chainWeight_constChain b h'
    refine ⟨⟨isStep_constPattern b x, hchain⟩, ?_⟩
    show stepSign c₀ x _ (constPattern c₀ b x.tgt) * chainWeight c₀ _ w (constChain c₀ b w) = _
    rw [stepSign_constPattern h₀ hne, hweight]
    cases b <;> simp [Int.negOnePow_add]

/-- **The crossings and the turns to the right of one component are odd in number.** -/
theorem odd_sum_underTerm_add_turnTerm (d : SlicedTangle κ Coupon [] [])
    (hbox : ∀ x ∈ d.slices, ∀ ⦃s t : List (TangleEnd κ)⦄ (box : Coupon s t),
      x.gen = .coupon box → ∀ a ∈ s ++ t, a.1 ≠ c₀)
    (hconn : ∀ Us ∈ chains c₀ d.slices, ColourSplit.IsChain [] d.slices Us →
      ∃ b, Us = constChain c₀ b d.slices)
    (hocc : ∃ x ∈ d.slices, ∃ a ∈ x.tgt, a.1 = c₀) :
    Odd ((d.slices.map fun x => underTerm δ δ x.gen + turnTerm δ x.gen).sum) := by
  have h := chainSum_eq_zero d.isPath hbox (by simp) hocc (S := []) (by simp [patterns])
  obtain ⟨x, hx, a, ha, hac⟩ := hocc
  have hne' : constChain c₀ true d.slices ≠ constChain c₀ false d.slices := fun e => by
    simpa [hac] using List.map_inj_left.1 (List.map_inj_left.1 e x hx) a ha
  obtain ⟨ht, htw⟩ := chainWeight_constChain h₀ hne true d.isPath
  obtain ⟨hf, hfw⟩ := chainWeight_constChain h₀ hne false d.isPath
  simp only [constPattern, List.map_nil] at ht htw hf hfw
  rw [chainSum_eq_sum, Finset.sum_eq_add (constChain c₀ true d.slices)
    (constChain c₀ false d.slices) hne'
    (fun Us hUs hUs' => if_neg fun hc => by
      obtain ⟨_ | _, rfl⟩ := hconn Us hUs hc <;> simp at hUs')
    (fun h => absurd (constChain_mem true _) h) (fun h => absurd (constChain_mem false _) h),
    if_pos ht, if_pos hf, htw, hfw] at h
  refine Int.negOnePow_eq_neg_one_iff _ |>.1 (Units.ext ?_)
  simp only [if_true, if_false, Bool.false_eq_true] at h
  simp only [Units.val_neg, Units.val_one]
  omega

end Canon.UnrolledWeightModule

end
