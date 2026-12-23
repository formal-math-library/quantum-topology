import Canon.Other.Proofs.Lemmas.Skein.QuarterTwist.Offset
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Sort

/-!
# Offsets exist for ports that meet every loop evenly

An offset is a solution of one linear equation modulo two for each band. It exists when the right
hand side vanishes on every cycle of discs and bands; a cycle is the band count of a crossingless
diagram with one strand in each of its bands, and there the right hand side is the parity of the
crossings of this diagram with any diagram on the given ports.
-/

namespace Canon.ChordCalculus

variable {β : Type*} {pos disc : β × Bool → ℕ}

/-- Ports in increasing order with an even number in each disc are joined in pairs by chords that
do not cross. -/
theorem exists_crossingless_pairs (hmono : ∀ s t, pos s ≤ pos t → disc s ≤ disc t) :
    ∀ L : List (Port β), L.Pairwise (fun a b => key pos a < key pos b) →
      (∀ v, Even (L.countP fun a => disc (side a) = v)) →
      ∃ k : List (Port β × Port β), ends k = L ∧ (∀ x ∈ k, disc (side x.1) = disc (side x.2)) ∧
        IsCrossingless pos k
  | [], _, _ => ⟨[], rfl, by simp, by simp [IsCrossingless]⟩
  | [a], _, he => by simpa using he (disc (side a))
  | a :: b :: rest, hs, he => by
    rw [List.pairwise_cons, List.pairwise_cons] at hs
    have hd : ∀ u w : Port β, key pos u < key pos w → disc (side u) ≤ disc (side w) := fun u w h =>
      hmono _ _ (by simp only [key, Prod.Lex.toLex_lt_toLex] at h; omega)
    have hab : disc (side a) = disc (side b) := by
      by_contra hne
      have hlt := (hd a b (hs.1 b (by simp))).lt_of_ne hne
      have h0 : rest.countP (fun x => disc (side x) = disc (side a)) = 0 := by
        refine List.countP_eq_zero.2 fun x hx => ?_
        simpa using (hlt.trans_le (hd b x (hs.2.1 x hx))).ne'
      simpa [List.countP_cons, h0, Ne.symm hne] using he (disc (side a))
    obtain ⟨k, hk, hkd, hkc⟩ := exists_crossingless_pairs hmono rest hs.2.2 fun v => by
      have := he v
      by_cases h : disc (side b) = v <;>
        simpa [List.countP_cons, hab, h, Nat.even_add_one] using this
    refine ⟨(a, b) :: k, by simp [hk], fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      exacts [hab, hkd x hx]
    · have hout : ∀ y ∈ k, (key pos a < key pos y.1 ∧ key pos b < key pos y.1) ∧
          key pos a < key pos y.2 ∧ key pos b < key pos y.2 := fun y hy => by
        have h1 : y.1 ∈ rest := hk ▸ List.mem_flatMap.2 ⟨y, hy, by simp⟩
        have h2 : y.2 ∈ rest := hk ▸ List.mem_flatMap.2 ⟨y, hy, by simp⟩
        exact ⟨⟨hs.1 _ (by simp [h1]), hs.2.1 _ h1⟩, hs.1 _ (by simp [h2]), hs.2.1 _ h2⟩
      intro x hx y hy
      rcases List.mem_cons.1 hx with rfl | hx <;> rcases List.mem_cons.1 hy with rfl | hy
      · exact not_crosses_self _
      · obtain ⟨⟨a₁, a₂⟩, a₃, a₄⟩ := hout y hy
        refine fun h => h (iff_of_false ?_ ?_) <;> rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;>
          simp only [Prod.map_fst, Prod.map_snd] at * <;>
          first | exact lt_asymm h₂ a₂ | exact lt_asymm h₂ a₁ | exact lt_asymm h₂ a₄ |
            exact lt_asymm h₂ a₃
      · obtain ⟨⟨a₁, a₂⟩, a₃, a₄⟩ := hout x hx
        refine fun h => h (iff_of_false ?_ ?_) <;> rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;>
          simp only [Prod.map_fst, Prod.map_snd] at * <;>
          first | exact lt_asymm h₁ a₁ | exact lt_asymm h₁ a₂ | exact lt_asymm h₁ a₃ |
            exact lt_asymm h₁ a₄
      · exact hkc x hx y hy

/-- A chord outside some chords crosses as many of them as have ends between its ends, modulo
two. -/
lemma sum_cross_eq (hpos : Function.Injective pos) {x : Port β × Port β}
    {l : List (Port β × Port β)} (h₁ : x.1 ∉ ends l) (h₂ : x.2 ∉ ends l)
    [DecidablePred fun y => Cross pos x y] :
    ((l.countP fun y => Cross pos x y : ℕ) : ZMod 2) =
      numBelow ((ends l).map (key pos)) (key pos x.1) +
        numBelow ((ends l).map (key pos)) (key pos x.2) := by
  induction l with
  | nil => simp [numBelow]
  | cons y r ih =>
    simp only [ends_cons, List.mem_cons, not_or] at h₁ h₂
    have n₁ := (key_injective hpos).ne h₁.1
    have n₂ := (key_injective hpos).ne h₁.2.1
    have n₃ := (key_injective hpos).ne h₂.1
    have n₄ := (key_injective hpos).ne h₂.2.1
    simp only [List.countP_cons, ends_cons, List.map_cons, numBelow, decide_eq_true_eq,
      Nat.cast_add, ih h₁.2.2 h₂.2.2]
    have : ((if Cross pos x y then 1 else 0 : ℕ) : ZMod 2) =
        ((if key pos y.1 < key pos x.1 then 1 else 0 : ℕ) : ZMod 2) +
          ((if key pos y.2 < key pos x.1 then 1 else 0 : ℕ) : ZMod 2) +
          (((if key pos y.1 < key pos x.2 then 1 else 0 : ℕ) : ZMod 2) +
          ((if key pos y.2 < key pos x.2 then 1 else 0 : ℕ) : ZMod 2)) := by
      rcases lt_or_gt_of_ne n₁ with a₁ | a₁ <;> rcases lt_or_gt_of_ne n₂ with a₂ | a₂ <;>
        rcases lt_or_gt_of_ne n₃ with a₃ | a₃ <;> rcases lt_or_gt_of_ne n₄ with a₄ | a₄ <;>
        simp [Cross, Crosses, Between, a₁, a₁.not_gt, a₂, a₂.not_gt, a₃, a₃.not_gt, a₄,
          a₄.not_gt] <;> decide
    rw [this]
    ring

open Classical in
/-- The ports below the two ends of a place of a band, counted with the port at the place, are as
many modulo two as below the two ends of a place beyond all strands. -/
lemma numBelow_place (hpos : Function.Injective pos) {S : List (Port β)} (hS : S.Nodup)
    (hp : ∀ p ∈ S, partner p ∈ S) {N : ℕ} (hN : ∀ p ∈ S, p.1.2 < N) (b : β) (j : ℕ) :
    (numBelow (S.map (key pos)) (key pos ((b, j), false)) : ZMod 2) +
        numBelow (S.map (key pos)) (key pos ((b, j), true)) +
        (if ((b, j), false) ∈ S then 1 else 0) =
      (numBelow (S.map (key pos)) (key pos ((b, N), false)) : ZMod 2) +
        numBelow (S.map (key pos)) (key pos ((b, N), true)) := by
  simp only [numBelow, List.countP_map]
  have key' : ∀ T : List (Port β),
      ((T.countP fun s => decide (key pos s < key pos ((b, j), false)) : ℕ) : ZMod 2) +
        (T.countP fun s => decide (key pos s < key pos ((b, j), true)) : ℕ) +
        (T.countP fun s => s = ((b, j), false) : ℕ) +
        (((T.countP fun s => decide (key pos s < key pos ((b, N), false)) : ℕ) : ZMod 2) +
        (T.countP fun s => decide (key pos s < key pos ((b, N), true)) : ℕ)) =
      (T.map fun s => if side s = (b, false) then
          ((if s.1.2 < j then 1 else 0) + (if s.1.2 = j then 1 else 0) +
            (if s.1.2 < N then 1 else 0) : ZMod 2)
        else if side s = (b, true) then
          (if j < s.1.2 then 1 else 0) + (if N < s.1.2 then 1 else 0) else 0).sum := by
    intro T
    induction T with
    | nil => simp
    | cons s T ih =>
      rw [List.map_cons, List.sum_cons, ← ih]
      simp only [List.countP_cons, decide_eq_true_eq, Nat.cast_add]
      obtain ⟨⟨b', i⟩, e⟩ := s
      simp only [key, side, Prod.Lex.toLex_lt_toLex, Prod.mk.injEq]
      by_cases hb : b' = b
      · subst hb
        have hne := hpos.ne (show ((b', false) : β × Bool) ≠ (b', true) by simp)
        cases e <;> simp [hne, hne.symm] <;> ring_nf <;>
          simp [CharTwo.two_eq_zero (R := ZMod 2)]
      · have h1 := hpos.ne (show ((b', e) : β × Bool) ≠ (b, false) by simp [hb])
        have h2 := hpos.ne (show ((b', e) : β × Bool) ≠ (b, true) by simp [hb])
        simp [hb, h1, h2]
        ring_nf
        simp [CharTwo.two_eq_zero (R := ZMod 2)]
  have hz : (S.map fun s => if side s = (b, false) then
          ((if s.1.2 < j then 1 else 0) + (if s.1.2 = j then 1 else 0) +
            (if s.1.2 < N then 1 else 0) : ZMod 2)
        else if side s = (b, true) then
          (if j < s.1.2 then 1 else 0) + (if N < s.1.2 then 1 else 0) else 0).sum = 0 := by
    rw [← List.sum_toFinset _ hS]
    refine Finset.sum_involution (fun s _ => partner s) (fun s hs => ?_) (fun s _ _ => ?_)
      (fun s hs => List.mem_toFinset.2 (hp s (List.mem_toFinset.1 hs)))
      (fun s _ => partner_partner s)
    · have hsN := hN s (List.mem_toFinset.1 hs)
      obtain ⟨⟨b', i⟩, e⟩ := s
      cases e <;> by_cases hb : b' = b <;>
        simp only [side, partner, Prod.mk.injEq, hb, Bool.not_false, Bool.not_true, and_true,
          and_false, and_self, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false,
          add_zero] <;>
        simp only [if_pos hsN, if_neg hsN.not_gt] <;>
        (repeat' split_ifs) <;> first | decide | omega
    · simp [partner, Prod.ext_iff]
  have hc := key' S
  rw [hz] at hc
  have hcount : ((S.countP fun s => s = ((b, j), false) : ℕ) : ZMod 2) =
      if ((b, j), false) ∈ S then 1 else 0 := by
    split_ifs with hm
    · rw [show (S.countP fun s => s = ((b, j), false)) = 1 from by
        simpa [List.count, beq_eq_decide] using List.count_eq_one_of_mem hS hm, Nat.cast_one]
    · rw [List.countP_eq_zero.2 fun s hs =>
          by simpa using fun e : s = ((b, j), false) => hm (e ▸ hs),
        Nat.cast_zero]
  rw [hcount, CharTwo.add_eq_zero] at hc
  exact hc

variable [Fintype β]

open Classical in
/-- An offset exists when every crossingless diagram beside the ports meets them evenly, counted by
the ports below its ends. -/
theorem exists_isOffset (hpos : Function.Injective pos)
    (hmono : ∀ s t, pos s ≤ pos t → disc s ≤ disc t) {S : List (Port β)} (hS : S.Nodup)
    (hp : ∀ p ∈ S, partner p ∈ S)
    (h : ∀ k, IsState disc k → IsCrossingless pos k → (∀ p ∈ ends k, p ∉ S) →
      ((ends k).map fun t => (numBelow (S.map (key pos)) (key pos t) : ZMod 2)).sum = 0) :
    ∃ c, IsOffset pos disc c S := by
  set nb : Port β → ZMod 2 := fun t => (numBelow (S.map (key pos)) (key pos t) : ZMod 2) with hnb
  set N := (S.map fun p => p.1.2).sum + 1
  have hN : ∀ p ∈ S, p.1.2 < N := fun p hp' =>
    Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_map_of_mem hp'))
  set y : β → ZMod 2 := fun b => nb ((b, N), false) + nb ((b, N), true) with hy
  have hplace : ∀ (b : β) (j : ℕ), nb ((b, j), false) + nb ((b, j), true) +
      (if ((b, j), false) ∈ S then 1 else 0) = y b := fun b j => numBelow_place hpos hS hp hN b j
  -- the boundary map of the graph of discs and bands
  set V := (Finset.univ : Finset (β × Bool)).image disc
  have hV : ∀ s, disc s ∈ V := fun s => Finset.mem_image_of_mem _ (Finset.mem_univ s)
  let d : (β → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) := Fintype.linearCombination (ZMod 2) fun b =>
    Pi.single ⟨_, hV (b, false)⟩ 1 + Pi.single ⟨_, hV (b, true)⟩ 1
  let φ : Module.Dual (ZMod 2) (β → ZMod 2) := Fintype.linearCombination (ZMod 2) y
  have hφ : φ ∈ d.ker.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro z hz
    rw [LinearMap.mem_ker] at hz
    set B := Finset.univ.filter fun b => z b = 1
    set L₀ : List (Port β) := B.toList.flatMap fun b => [((b, N), false), ((b, N), true)]
    set L := L₀.mergeSort fun a b => decide (key pos a ≤ key pos b)
    have hperm : L.Perm L₀ := List.mergeSort_perm _ _
    have hmem : ∀ t, t ∈ L₀ ↔ z t.1.1 = 1 ∧ t.1.2 = N := by
      rintro ⟨⟨b, j⟩, e⟩
      cases e <;> simp [L₀, B, eq_comm]
    have hnd₀ : L₀.Nodup := by
      refine List.nodup_flatMap.2 ⟨fun b _ => by simp, (Finset.nodup_toList B).imp fun hne => ?_⟩
      simp [Function.onFun, Ne.symm hne]
    have hsorted : L.Pairwise fun a b => key pos a < key pos b := by
      have h1 : L.Pairwise fun a b => decide (key pos a ≤ key pos b) = true :=
        List.pairwise_mergeSort (fun a b c => by simpa using le_trans)
          (fun a b => by simpa using le_total _ _) L₀
      exact (h1.and (hperm.nodup_iff.2 hnd₀)).imp fun ⟨hle, hne⟩ =>
        (of_decide_eq_true hle).lt_of_ne ((key_injective hpos).ne hne)
    have hsum : ∀ f : Port β → ZMod 2, (L₀.map f).sum =
        ∑ b, z b * (f ((b, N), false) + f ((b, N), true)) := fun f => by
      rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map,
        ← List.sum_toFinset _ (Finset.nodup_toList B), Finset.toList_toFinset, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hbit : ∀ u : ZMod 2, u = 1 ∨ u = 0 := by decide
      rcases hbit (z b) with e | e <;> simp [e]
    obtain ⟨k, hk, hkd, hkc⟩ := exists_crossingless_pairs hmono L hsorted fun v => by
      rw [← ZMod.natCast_eq_zero_iff_even, hperm.countP_eq]
      have hc : ((L₀.countP fun a => disc (side a) = v : ℕ) : ZMod 2) =
          (L₀.map fun a => if disc (side a) = v then 1 else 0).sum := by
        induction L₀ with
        | nil => simp
        | cons a T ih => simp [List.countP_cons, ih, add_comm]
      rw [hc, hsum]
      by_cases hv : v ∈ V
      · have := congrFun hz ⟨v, hv⟩
        simp only [d, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
          Pi.add_apply, Pi.single_apply, Subtype.mk.injEq, smul_eq_mul, Pi.zero_apply] at this
        refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) this
        simp [side, eq_comm]
      · refine Finset.sum_eq_zero fun b _ => ?_
        simp [side, show disc (b, false) ≠ v from fun e => hv (e ▸ hV _),
          show disc (b, true) ≠ v from fun e => hv (e ▸ hV _)]
    have hkS : IsState disc k := by
      refine ⟨hk ▸ hperm.nodup_iff.2 hnd₀, fun p hp' => ?_, hkd⟩
      rw [hk, hperm.mem_iff, hmem] at hp' ⊢
      exact hp'
    have h0 := h k hkS hkc fun p hp' hpS => by
      rw [hk, hperm.mem_iff, hmem] at hp'
      exact (hN p hpS).ne hp'.2
    rw [hk, (hperm.map _).sum_eq, hsum] at h0
    simpa [φ, Fintype.linearCombination_apply, smul_eq_mul] using h0
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hφ
  obtain ⟨ψ, hψ⟩ := hφ
  let cc : ℕ → ZMod 2 := fun v => ψ fun w : V => if (w : ℕ) = v then 1 else 0
  have hc : ∀ s, cc (disc s) = ψ (Pi.single ⟨disc s, hV s⟩ 1) := fun s =>
    congrArg ψ <| funext fun w => by simp [Pi.single_apply, Subtype.ext_iff]
  refine ⟨cc, ?_, ?_⟩
  all_goals
    intro a ha
    obtain ⟨⟨b, j⟩, e⟩ := a
    have hmemf : (((b, j), false) ∈ S) ↔ ((b, j), e) ∈ S := by
      cases e
      · rfl
      · exact ⟨fun h' => hp _ h', fun h' => hp _ h'⟩
    have hd : ψ (Pi.single ⟨_, hV (b, false)⟩ 1) + ψ (Pi.single ⟨_, hV (b, true)⟩ 1) = y b := by
      have := LinearMap.congr_fun hψ (Pi.single b 1)
      simpa [d, φ, Fintype.linearCombination_apply_single] using this
    have hb := hplace b j
    rw [← hd] at hb
    simp only [hnb] at hb
    cases e <;> simp only [portParity, partner, side, Bool.not_false, Bool.not_true, hc,
      hmemf, ha, if_true, if_false, add_zero] at hb ⊢ <;>
      linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero (R := ZMod 2)])) hb

end Canon.ChordCalculus
