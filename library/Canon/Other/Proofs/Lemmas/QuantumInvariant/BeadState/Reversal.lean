import Canon.Other.Proofs.Knot.Tangle.UnorientedSliced
import Canon.Other.Proofs.Lemmas.HopfAlgebra.Ribbon
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadState.Trace

/-!
# Reversing circles in the bead calculus

Two closed diagrams that differ only in the directions of their strands differ in the orientation
of some circles. An arc whose direction is reversed carries `S(w) G` in place of its product `w`,
so for a functional on the products that is unchanged by the antipode the two evaluations agree.
-/

noncomputable section

open scoped TensorProduct
open Function

namespace Canon.BeadCalculus

open SlicedTangle BeadState HopfAlgebra

universe u u'

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {κ : Type u}

/-- The state `st'` on `L'` is the state `st` on `L` with some arcs reversed: the points have the
same names, and an arc with the product `w` has `w` again, or `S(w) g` when it is reversed. -/
structure IsReversal (g : H) (L L' : NamedLine) (st st' : BeadState k H) : Prop where
  names : ∀ x, x ∈ L'.map Prod.fst ↔ x ∈ L.map Prod.fst
  scalar : st'.scalar = st.scalar
  partner : ∀ p ∈ L, st'.partner p.1 = st.partner p.1
  word_same : ∀ x, (x, false) ∈ L → (x, false) ∈ L' → st'.word x = st.word x
  word_reversed : ∀ x, (x, false) ∈ L → (x, true) ∈ L' →
    st'.word (st.partner x) = antipode k (st.word x) * g

namespace IsReversal

variable {g : H} {L L' : NamedLine} {st st' : BeadState k H}

/-- A reversal seen on rearranged lines. -/
theorem of_perm (h : IsReversal g L L' st st') {M M' : NamedLine} (e : L.Perm M)
    (e' : L'.Perm M') : IsReversal g M M' st st' where
  names x := by rw [← (e'.map Prod.fst).mem_iff, ← (e.map Prod.fst).mem_iff]; exact h.names x
  scalar := h.scalar
  partner p hp := h.partner p (e.mem_iff.2 hp)
  word_same x hx hx' := h.word_same x (e.mem_iff.2 hx) (e'.mem_iff.2 hx')
  word_reversed x hx hx' := h.word_reversed x (e.mem_iff.2 hx) (e'.mem_iff.2 hx')

/-- Legs put on one point in both states. -/
theorem bead (h : IsReversal g L L' st st') (hw : IsWellFormed L st) (hw' : IsWellFormed L' st')
    (hg : ∀ a : H, g * a = antipode k (antipode k a) * g) {x : ℕ} {b b' : Bool}
    (hx : (x, b) ∈ L) (hx' : (x, b') ∈ L') (a : H) :
    IsReversal g L L' (st.bead (x, b) (leg (k := k) b a))
      (st'.bead (x, b') (leg (k := k) b' a)) := by
  have hs := hw.start_mem hx
  have hs' := hw'.start_mem hx'
  have hP : st'.partner x = st.partner x := h.partner _ hx
  have hPP : st.partner (st.partner x) = x := hw.partner_partner _ hx
  have hM : (st.partner x, !b) ∈ L := hw.mem _ hx
  have hM' : (st.partner x, !b') ∈ L' := by rw [← hP]; exact hw'.mem _ hx'
  have uniq : ∀ {z : ℕ} {c d : Bool}, (z, c) ∈ L → (z, d) ∈ L → c = d := fun h₁ h₂ =>
    congrArg Prod.snd (hw.eq_of_fst h₁ h₂ rfl)
  have uniq' : ∀ {z : ℕ} {c d : Bool}, (z, c) ∈ L' → (z, d) ∈ L' → c = d := fun h₁ h₂ =>
    congrArg Prod.snd (hw'.eq_of_fst h₁ h₂ rfl)
  refine ⟨h.names, h.scalar, h.partner, fun z hz hz' => ?_, fun z hz hz' => ?_⟩
  · simp only [BeadState.bead, BeadState.setWord, BeadState.start, hP]
    cases b <;> cases b' <;> simp only [if_true, if_false, Bool.false_eq_true]
    · by_cases e : z = x
      · subst e
        simp [h.word_same z hz hz']
      · simp [e, h.word_same z hz hz']
    · have e₁ : z ≠ x := fun e => Bool.false_ne_true (uniq' (e ▸ hz') hx')
      have e₂ : z ≠ st.partner x := fun e => Bool.false_ne_true (uniq (e ▸ hz) hM)
      simp [e₁, e₂, h.word_same z hz hz']
    · have e₁ : z ≠ x := fun e => Bool.false_ne_true (uniq (e ▸ hz) hx)
      have e₂ : z ≠ st.partner x := fun e => Bool.false_ne_true (uniq' (e ▸ hz') hM')
      simp [e₁, e₂, h.word_same z hz hz']
    · by_cases e : z = st.partner x
      · subst e
        simp [h.word_same _ hz hz']
      · simp [e, h.word_same z hz hz']
  · simp only [BeadState.bead, BeadState.setWord, BeadState.start, hP]
    have hzz : st.partner (st.partner z) = z := hw.partner_partner _ hz
    cases b <;> cases b' <;> simp only [if_true, if_false, Bool.false_eq_true]
    · have e₁ : z ≠ x := fun e => Bool.false_ne_true (uniq' (e ▸ hx') hz')
      have e₂ : st.partner z ≠ x := fun e => by
        have : z = st.partner x := by rw [← e, hzz]
        exact Bool.false_ne_true (uniq (this ▸ hz) hM)
      simp [e₁, e₂, h.word_reversed z hz hz']
    · by_cases e : z = x
      · subst e
        simp [h.word_reversed z hz hz', antipode_mul_antidistrib, mul_assoc]
      · have e₂ : st.partner z ≠ st.partner x := fun e' => e (by rw [← hzz, e', hPP])
        simp [e, e₂, h.word_reversed z hz hz']
    · by_cases e : z = st.partner x
      · subst e
        have := h.word_reversed _ hz hz'
        rw [hPP] at this
        simp only [leg_true, leg_false, LinearMap.id_apply, hPP, Function.update_self, this,
          antipode_mul_antidistrib]
        rw [mul_assoc, hg, mul_assoc]
      · have e₂ : st.partner z ≠ x := fun e' => e (by rw [← hzz, e'])
        simp [e, e₂, h.word_reversed z hz hz']
    · have e₁ : z ≠ st.partner x := fun e => Bool.false_ne_true (uniq' hM' (e ▸ hz'))
      have e₂ : st.partner z ≠ st.partner x := fun e => by
        have : z = x := by rw [← hzz, e, hPP]
        exact Bool.false_ne_true (uniq (this ▸ hz) hx)
      simp [e₁, e₂, h.word_reversed z hz hz']

/-- The legs of a crossing put on the same points in both states. -/
theorem crossState (h : IsReversal g L L' st st') (hw : IsWellFormed L st)
    (hw' : IsWellFormed L' st') (hg : ∀ a : H, g * a = antipode k (antipode k a) * g) (o : Bool)
    {x y x' y' : ℕ × Bool} (hx : x ∈ L) (hy : y ∈ L) (hx' : x' ∈ L') (hy' : y' ∈ L')
    (ex : x'.1 = x.1) (ey : y'.1 = y.1) (e : H × H) :
    IsReversal g L L' (BeadCalculus.crossState o x y e st)
      (BeadCalculus.crossState o x' y' e st') := by
  obtain ⟨x, bx⟩ := x
  obtain ⟨y, by'⟩ := y
  obtain ⟨x', bx'⟩ := x'
  obtain ⟨y', byy⟩ := y'
  simp only at ex ey
  subst ex ey
  unfold BeadCalculus.crossState
  cases o
  · exact (h.bead hw hw' hg hy hy' _).bead (hw.bead _ _) (hw'.bead _ _) hg hx hx' _
  · exact (h.bead hw hw' hg hx hx' _).bead (hw.bead _ _) (hw'.bead _ _) hg hy hy' _

/-- A new arc with the same direction in both states. -/
theorem cup_same (h : IsReversal g L L' st st') (hw : IsWellFormed L st) {x y : ℕ}
    (hx : x ∉ L.map Prod.fst) (hy : y ∉ L.map Prod.fst) (hxy : x ≠ y) (c : H) :
    IsReversal g ((x, true) :: (y, false) :: L) ((x, true) :: (y, false) :: L') (st.cup x y c)
      (st'.cup x y c) := by
  have hne : ∀ p ∈ L, p.1 ≠ x ∧ p.1 ≠ y := fun p hp =>
    ⟨fun e => hx (e ▸ List.mem_map_of_mem hp), fun e => hy (e ▸ List.mem_map_of_mem hp)⟩
  have hne' : ∀ p ∈ L', p.1 ≠ x ∧ p.1 ≠ y := fun p hp =>
    ⟨fun e => hx ((h.names x).1 (e ▸ List.mem_map_of_mem hp)),
      fun e => hy ((h.names y).1 (e ▸ List.mem_map_of_mem hp))⟩
  refine ⟨fun z => ?_, h.scalar, fun p hp => ?_, fun z hz hz' => ?_, fun z hz hz' => ?_⟩
  · simp only [List.map_cons, List.mem_cons, h.names]
  · simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · simp [BeadState.cup, hxy]
    · simp [BeadState.cup]
    · simp [BeadState.cup, hne p hp, h.partner p hp]
  · simp only [List.mem_cons, Prod.mk.injEq] at hz hz'
    rcases hz with ⟨-, e⟩ | ⟨rfl, -⟩ | hz
    · simp at e
    · simp [BeadState.cup]
    · rcases hz' with ⟨-, e⟩ | ⟨rfl, -⟩ | hz'
      · simp at e
      · simp [BeadState.cup]
      · simp [BeadState.cup, (hne _ hz).2, h.word_same z hz hz']
  · simp only [List.mem_cons, Prod.mk.injEq] at hz hz'
    rcases hz with ⟨-, e⟩ | ⟨rfl, -⟩ | hz
    · simp at e
    · rcases hz' with ⟨e, -⟩ | ⟨-, e⟩ | hz'
      · exact absurd e.symm hxy
      · simp at e
      · exact absurd rfl (hne' _ hz').2
    · rcases hz' with ⟨e, -⟩ | ⟨-, e⟩ | hz'
      · exact absurd e (hne _ hz).1
      · simp at e
      · have := hne _ (hw.mem _ hz)
        simp only at this
        simp [BeadState.cup, hne _ hz, this, h.word_reversed z hz hz']

/-- A new arc with opposite directions in the two states. -/
theorem cup_reversed (h : IsReversal g L L' st st') (hw : IsWellFormed L st) {x y : ℕ}
    (hx : x ∉ L.map Prod.fst) (hy : y ∉ L.map Prod.fst) (hxy : x ≠ y) {c c' : H}
    (hc : c' = antipode k c * g) :
    IsReversal g ((x, true) :: (y, false) :: L) ((y, true) :: (x, false) :: L') (st.cup x y c)
      (st'.cup y x c') := by
  have hne : ∀ p ∈ L, p.1 ≠ x ∧ p.1 ≠ y := fun p hp =>
    ⟨fun e => hx (e ▸ List.mem_map_of_mem hp), fun e => hy (e ▸ List.mem_map_of_mem hp)⟩
  have hne' : ∀ p ∈ L', p.1 ≠ x ∧ p.1 ≠ y := fun p hp =>
    ⟨fun e => hx ((h.names x).1 (e ▸ List.mem_map_of_mem hp)),
      fun e => hy ((h.names y).1 (e ▸ List.mem_map_of_mem hp))⟩
  refine ⟨fun z => ?_, h.scalar, fun p hp => ?_, fun z hz hz' => ?_, fun z hz hz' => ?_⟩
  · simp only [List.map_cons, List.mem_cons, h.names]
    exact or_left_comm
  · simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · simp [BeadState.cup, hxy]
    · simp [BeadState.cup, hxy.symm]
    · simp [BeadState.cup, hne p hp, h.partner p hp]
  · simp only [List.mem_cons, Prod.mk.injEq] at hz hz'
    rcases hz with ⟨-, e⟩ | ⟨rfl, -⟩ | hz
    · simp at e
    · rcases hz' with ⟨-, e⟩ | ⟨e, -⟩ | hz'
      · simp at e
      · exact absurd e.symm hxy
      · exact absurd rfl (hne' _ hz').2
    · rcases hz' with ⟨-, e⟩ | ⟨e, -⟩ | hz'
      · simp at e
      · exact absurd e (hne _ hz).1
      · simp [BeadState.cup, hne _ hz, h.word_same z hz hz']
  · simp only [List.mem_cons, Prod.mk.injEq] at hz hz'
    rcases hz with ⟨-, e⟩ | ⟨rfl, -⟩ | hz
    · simp at e
    · simp [BeadState.cup, hc]
    · rcases hz' with ⟨e, -⟩ | ⟨-, e⟩ | hz'
      · exact absurd e (hne _ hz).2
      · simp at e
      · have := hne _ (hw.mem _ hz)
        simp only at this
        simp [BeadState.cup, hne _ hz, this, h.word_reversed z hz hz']

variable {μ : H →ₗ[k] k} {x y : ℕ}

/-- A maximum with the same direction in both states. -/
theorem join_same
    (h : IsReversal g ((x, true) :: (y, false) :: L) ((x, true) :: (y, false) :: L') st st')
    (hw : IsWellFormed ((x, true) :: (y, false) :: L) st)
    (hw' : IsWellFormed ((x, true) :: (y, false) :: L') st') (c : H) :
    IsReversal g L L' (st.join μ x y c) (st'.join μ x y c) := by
  have hn := hw.nodup
  rw [List.map_cons, List.map_cons, List.nodup_cons, List.nodup_cons] at hn
  have hn' := hw'.nodup
  rw [List.map_cons, List.map_cons, List.nodup_cons, List.nodup_cons] at hn'
  have hx : st'.partner x = st.partner x := h.partner (x, true) (by simp)
  have hy : st'.partner y = st.partner y := h.partner (y, false) (by simp)
  have hwy : st'.word y = st.word y := h.word_same y (by simp) (by simp)
  have hne : ∀ p ∈ L, p.1 ≠ x ∧ p.1 ≠ y := fun p hp =>
    ⟨fun e => hn.1 (List.mem_cons_of_mem _ (e ▸ fst_mem (b := p.2) hp)),
      fun e => hn.2.1 (e ▸ fst_mem (b := p.2) hp)⟩
  have names : ∀ z, z ∈ L'.map Prod.fst ↔ z ∈ L.map Prod.fst := fun z => by
    have := h.names z
    simp only [List.map_cons, List.mem_cons] at this
    constructor <;> intro hz
    · have n₁ : z ≠ x := fun e => hn'.1 (List.mem_cons_of_mem _ (e ▸ hz))
      have n₂ : z ≠ y := fun e => hn'.2.1 (e ▸ hz)
      simpa [n₁, n₂] using this.1 (Or.inr (Or.inr hz))
    · have n₁ : z ≠ x := fun e => hn.1 (List.mem_cons_of_mem _ (e ▸ hz))
      have n₂ : z ≠ y := fun e => hn.2.1 (e ▸ hz)
      simpa [n₁, n₂] using this.2 (Or.inr (Or.inr hz))
  unfold BeadState.join
  by_cases e : st.partner x = y
  · rw [if_pos e, if_pos (hx.trans e)]
    exact ⟨names, by simp [h.scalar, hwy], fun p hp => h.partner p (by simp [hp]),
      fun z hz hz' => h.word_same z (by simp [hz]) (by simp [hz']),
      fun z hz hz' => h.word_reversed z (by simp [hz]) (by simp [hz'])⟩
  rw [if_neg e, if_neg (fun e' => e (hx ▸ e'))]
  have hA : (st.partner x, false) ∈ (x, true) :: (y, false) :: L := hw.mem (x, true) (by simp)
  have hA' : (st.partner x, false) ∈ (x, true) :: (y, false) :: L' := by
    rw [← hx]; exact hw'.mem (x, true) (by simp)
  have hB : (st.partner y, true) ∈ (x, true) :: (y, false) :: L := hw.mem (y, false) (by simp)
  have hwA : st'.word (st.partner x) = st.word (st.partner x) := h.word_same _ hA hA'
  refine ⟨names, h.scalar, fun p hp => ?_, fun z hz hz' => ?_, fun z hz hz' => ?_⟩
  · simp only [hx, hy, update_apply]
    rw [h.partner p (by simp [hp])]
  · simp only [hx, hwy, hwA, update_apply]
    rw [h.word_same z (by simp [hz]) (by simp [hz'])]
  · have hzA : z ≠ st.partner x := fun e' => by
      have := congrArg Prod.snd (hw'.eq_of_fst hA' (q := (z, true)) (by simp [hz']) e'.symm)
      simp at this
    have hzB : z ≠ st.partner y := fun e' => by
      have := congrArg Prod.snd (hw.eq_of_fst hB (q := (z, false)) (by simp [hz]) e'.symm)
      simp at this
    have hPz : st.partner z ≠ st.partner x := fun e' => by
      have h₁ : st.partner (st.partner z) = z := hw.partner_partner (z, false) (by simp [hz])
      rw [e', hw.partner_partner (x, true) (by simp)] at h₁
      exact (hne _ hz).1 h₁.symm
    simp [hx, hzA, hzB, hPz, h.word_reversed z (by simp [hz]) (by simp [hz'])]

/-- A maximum with opposite directions in the two states, `μ` being cyclic and unchanged by the
antipode. -/
theorem join_reversed
    (h : IsReversal g ((x, true) :: (y, false) :: L) ((y, true) :: (x, false) :: L') st st')
    (hw : IsWellFormed ((x, true) :: (y, false) :: L) st)
    (hw' : IsWellFormed ((y, true) :: (x, false) :: L') st')
    (hμ : ∀ a b : H, μ (a * b) = μ (b * a)) (hμS : ∀ a, μ (antipode k a) = μ a) {c c' : H}
    (hc : g * c' = antipode k c) :
    IsReversal g L L' (st.join μ x y c) (st'.join μ y x c') := by
  have hn := hw.nodup
  rw [List.map_cons, List.map_cons, List.nodup_cons, List.nodup_cons] at hn
  have hn' := hw'.nodup
  rw [List.map_cons, List.map_cons, List.nodup_cons, List.nodup_cons] at hn'
  have hx : st'.partner x = st.partner x := h.partner (x, true) (by simp)
  have hy : st'.partner y = st.partner y := h.partner (y, false) (by simp)
  have hxx : st.partner (st.partner x) = x := hw.partner_partner (x, true) (by simp)
  have hyy : st.partner (st.partner y) = y := hw.partner_partner (y, false) (by simp)
  have hwy : st'.word (st.partner y) = antipode k (st.word y) * g :=
    h.word_reversed y (by simp) (by simp)
  have hne : ∀ p ∈ L, p.1 ≠ x ∧ p.1 ≠ y := fun p hp =>
    ⟨fun e => hn.1 (List.mem_cons_of_mem _ (e ▸ fst_mem (b := p.2) hp)),
      fun e => hn.2.1 (e ▸ fst_mem (b := p.2) hp)⟩
  have names : ∀ z, z ∈ L'.map Prod.fst ↔ z ∈ L.map Prod.fst := fun z => by
    have := h.names z
    simp only [List.map_cons, List.mem_cons] at this
    constructor <;> intro hz
    · have n₁ : z ≠ y := fun e => hn'.1 (List.mem_cons_of_mem _ (e ▸ hz))
      have n₂ : z ≠ x := fun e => hn'.2.1 (e ▸ hz)
      simpa [n₁, n₂] using this.1 (Or.inr (Or.inr hz))
    · have n₁ : z ≠ x := fun e => hn.1 (List.mem_cons_of_mem _ (e ▸ hz))
      have n₂ : z ≠ y := fun e => hn.2.1 (e ▸ hz)
      simpa [n₁, n₂] using this.2 (Or.inr (Or.inr hz))
  unfold BeadState.join
  by_cases e : st.partner x = y
  · have e' : st.partner y = x := by rw [← e, hxx]
    rw [if_pos e, if_pos (hy.trans e')]
    refine ⟨names, ?_, fun p hp => h.partner p (by simp [hp]),
      fun z hz hz' => h.word_same z (by simp [hz]) (by simp [hz']),
      fun z hz hz' => h.word_reversed z (by simp [hz]) (by simp [hz'])⟩
    rw [e'] at hwy
    simp only [h.scalar, hwy, mul_assoc, hc]
    rw [← antipode_mul_antidistrib, hμS, hμ]
  have e' : st.partner y ≠ x := fun e' => e (by rw [← e', hyy])
  rw [if_neg e, if_neg (fun e'' => e' (hy ▸ e''))]
  have hA : (st.partner x, false) ∈ (x, true) :: (y, false) :: L := hw.mem (x, true) (by simp)
  have hA' : (st.partner x, true) ∈ (y, true) :: (x, false) :: L' := by
    rw [← hx]; exact hw'.mem (x, false) (by simp)
  have hB : (st.partner y, true) ∈ (x, true) :: (y, false) :: L := hw.mem (y, false) (by simp)
  have hwA : st'.word x = antipode k (st.word (st.partner x)) * g := by
    have := h.word_reversed _ hA hA'
    rwa [hxx] at this
  have hAB : st.partner x ≠ st.partner y := fun e'' => by
    have := congrArg Prod.snd (hw.eq_of_fst hA hB e'')
    simp at this
  refine ⟨names, h.scalar, fun p hp => ?_, fun z hz hz' => ?_, fun z hz hz' => ?_⟩
  · simp only [hx, hy, update_apply]
    rw [h.partner p (by simp [hp])]
    split_ifs <;> simp_all
  · have hzA : z ≠ st.partner x := fun e'' => by
      have := congrArg Prod.snd (hw'.eq_of_fst hA' (q := (z, false)) (by simp [hz']) e''.symm)
      simp at this
    have hzB : z ≠ st.partner y := fun e'' => by
      have := congrArg Prod.snd (hw.eq_of_fst hB (q := (z, false)) (by simp [hz]) e''.symm)
      simp at this
    simp [hy, hzA, hzB, h.word_same z (by simp [hz]) (by simp [hz'])]
  · have hzB : z ≠ st.partner y := fun e'' => by
      have := congrArg Prod.snd (hw.eq_of_fst hB (q := (z, false)) (by simp [hz]) e''.symm)
      simp at this
    by_cases hzA : z = st.partner x
    · subst hzA
      simp only [hy, hwy, hwA, update_of_ne hAB, update_self, antipode_mul_antidistrib]
      rw [mul_assoc (antipode k (st.word (st.partner x))) g c', hc]
      simp only [mul_assoc]
    have hPz : st.partner z ≠ st.partner y := fun e'' => by
      have h₁ : st.partner (st.partner z) = z := hw.partner_partner (z, false) (by simp [hz])
      rw [e'', hyy] at h₁
      exact (hne _ hz).2 h₁.symm
    simp [hy, hzA, hzB, hPz, h.word_reversed z (by simp [hz]) (by simp [hz'])]

end IsReversal

/-- On a line above which a generator has two ends at the given place, the two named points of
that place with their directions. -/
lemma exists_two_points {L : NamedLine} {l r : List (TangleEnd κ)} {a b : TangleEnd κ}
    (h : L.map Prod.snd = (l ++ ([a, b] ++ r)).map Prod.snd) :
    ∃ A x y B, L.take l.length = A ∧ L.drop l.length = x :: y :: B ∧ L = A ++ x :: y :: B ∧
      A.map Prod.snd = l.map Prod.snd ∧ x.2 = a.2 ∧ y.2 = b.2 ∧
      B.map Prod.snd = r.map Prod.snd := by
  have e₁ := congrArg (List.drop l.length) h
  have e₂ := congrArg (List.take l.length) h
  rw [← List.map_drop] at e₁
  rw [← List.map_take] at e₂
  rcases e : L.drop l.length with _ | ⟨x, _ | ⟨y, B⟩⟩ <;> rw [e] at e₁ <;> simp at e₁ e₂
  refine ⟨_, x, y, B, rfl, rfl, ?_, ?_, e₁.1, e₁.2.1, e₁.2.2⟩
  · rw [← e, List.take_append_drop]
  · simpa [List.map_take] using e₂

variable {R : H ⊗[k] H} {v : H} (hv : IsRibbonElement R v)

/-- Reversing circles keeps the value of a state, for a cyclic functional that the antipode
fixes. -/
theorem value_eq_of_forgetDirections {μ : H →ₗ[k] k} (hμ : ∀ a b : H, μ (a * b) = μ (b * a))
    (hμS : ∀ a, μ (antipode k a) = μ a) {κ : Type u} {κ' : Type u'} :
    ∀ (w : List (Slice κ (NoCoupon κ))) (w' : List (Slice κ' (NoCoupon κ'))),
      w'.map (·.forgetDirections) = w.map (·.forgetDirections) →
    ∀ {t : List (TangleEnd κ)} {t' : List (TangleEnd κ')}, IsPath t w [] → IsPath t' w' [] →
    ∀ {L L' : NamedLine} {st st' : BeadState k H}, L'.map Prod.fst = L.map Prod.fst →
      L.map Prod.snd = t.map Prod.snd → L'.map Prod.snd = t'.map Prod.snd →
      IsWellFormed L st → IsWellFormed L' st' →
      IsReversal (balancedElement hv) L L' st st' →
      value hv μ w' L' st' = value hv μ w L st := by
  have hp := isPivotalElement_balancedElement hv
  intro w
  induction w with
  | nil =>
    intro w' hf t t' _ _ L L' st st' _ _ _ _ _ h
    obtain rfl : w' = [] := by simpa using hf
    exact h.scalar
  | cons z w ih =>
    intro w' hf t t' hP hP' L L' st st' hn hL hL' hw hw' h
    rcases w' with _ | ⟨z', w'⟩
    · simp at hf
    obtain ⟨l, g, r⟩ := z
    obtain ⟨l', g', r'⟩ := z'
    simp only [List.map_cons, List.cons.injEq, Slice.forgetDirections, UnorientedSlice.mk.injEq]
      at hf
    obtain ⟨⟨hll, hgg, -⟩, hf⟩ := hf
    obtain ⟨h₁, hP⟩ := hP
    obtain ⟨h₁', hP'⟩ := hP'
    subst h₁ h₁'
    have hnA : (L'.take l'.length).map Prod.fst = (L.take l.length).map Prod.fst := by
      rw [List.map_take, List.map_take, hn, hll]
    have hnB : (L'.drop l'.length).map Prod.fst = (L.drop l.length).map Prod.fst := by
      rw [List.map_drop, List.map_drop, hn, hll]
    cases g with
    | coupon box => exact nomatch box
    | crossing a b o =>
      cases g' <;> simp [Generator.forgetDirections] at hgg
      case coupon box => exact nomatch box
      case crossing a' b' o' =>
        subst hgg
        simp only [Slice.src, Generator.src] at hL hL'
        obtain ⟨A, x, y, B, eA, eB, eL, hA, hx, hy, hB⟩ := exists_two_points hL
        obtain ⟨A', x', y', B', eA', eB', eL', hA', hx', hy', hB'⟩ := exists_two_points hL'
        rw [eA, eA'] at hnA
        rw [eB, eB'] at hnB
        simp only [List.map_cons, List.cons.injEq] at hnB
        obtain ⟨ex, ey, hnB⟩ := hnB
        simp only [value, eA, eA', eB, eB']
        subst eL eL'
        refine Finset.sum_congr rfl fun e _ => ?_
        have e₁ : (A ++ x :: y :: B).Perm (A ++ y :: x :: B) :=
          (List.Perm.swap _ _ _).append_left _
        have e₂ : (A' ++ x' :: y' :: B').Perm (A' ++ y' :: x' :: B') :=
          (List.Perm.swap _ _ _).append_left _
        refine ih w' hf hP hP' (by simp [hnA, ex, ey, hnB])
          (by simp [Slice.tgt, Generator.tgt, hA, hx, hy, hB])
          (by simp [Slice.tgt, Generator.tgt, hA', hx', hy', hB'])
          ((hw.crossState _ x y e).of_perm e₁) ((hw'.crossState _ x' y' e).of_perm e₂) ?_
        exact (h.crossState hw hw' hp.mul_eq _ (by simp) (by simp) (by simp) (by simp) ex ey
          e).of_perm e₁ e₂
    | cup a =>
      cases g' <;> simp [Generator.forgetDirections] at hgg
      case coupon box => exact nomatch box
      case cup a' =>
        simp only [Slice.src, Generator.src, List.nil_append] at hL hL'
        have efresh : freshName L' = freshName L := by simp [freshName, hn]
        obtain ⟨n₁, n₂⟩ := freshName_notMem L
        obtain ⟨m₁, m₂⟩ := freshName_notMem L'
        simp only [value, efresh]
        rw [efresh] at m₁ m₂
        have hdA : (L.take l.length).map Prod.snd = l.map Prod.snd := by
          rw [List.map_take, hL, ← List.map_take, List.take_left]
        have hdB : (L.drop l.length).map Prod.snd = r.map Prod.snd := by
          rw [List.map_drop, hL, ← List.map_drop, List.drop_left]
        have hdA' : (L'.take l'.length).map Prod.snd = l'.map Prod.snd := by
          rw [List.map_take, hL', ← List.map_take, List.take_left]
        have hdB' : (L'.drop l'.length).map Prod.snd = r'.map Prod.snd := by
          rw [List.map_drop, hL', ← List.map_drop, List.drop_left]
        generalize freshName L = p at n₁ n₂ m₁ m₂ ⊢
        have hAB := List.take_append_drop l.length L
        have hAB' := List.take_append_drop l'.length L'
        generalize L.take l.length = A at hnA hAB hdA ⊢
        generalize L'.take l'.length = A' at hnA hAB' hdA' ⊢
        generalize L.drop l.length = B at hnB hAB hdB ⊢
        generalize L'.drop l'.length = B' at hnB hAB' hdB' ⊢
        subst hAB hAB'
        have hd : ∀ (A B : NamedLine) (q₁ q₂ : ℕ × Bool),
            (q₁ :: q₂ :: (A ++ B)).Perm (A ++ q₁ :: q₂ :: B) :=
          fun _ _ _ _ => (List.perm_middle.trans (List.perm_middle.cons _)).symm
        refine ih w' hf hP hP' (by simp [hnA, hnB])
          (by simp [Slice.tgt, Generator.tgt, TangleEnd.flip, hdA, hdB])
          (by simp [Slice.tgt, Generator.tgt, TangleEnd.flip, hdA', hdB'])
          (hw.cupState hv n₁ n₂ (by omega) a.2) (hw'.cupState hv m₁ m₂ (by omega) a'.2) ?_
        rcases a with ⟨c, _ | _⟩ <;> rcases a' with ⟨c', _ | _⟩
        · exact (h.cup_same hw n₂ n₁ (by omega) _).of_perm
            ((List.Perm.swap _ _ _).trans (hd _ _ _ _)) ((List.Perm.swap _ _ _).trans (hd _ _ _ _))
        · refine (h.cup_reversed hw n₂ n₁ (by omega) ?_).of_perm
            ((List.Perm.swap _ _ _).trans (hd _ _ _ _)) (hd _ _ _ _)
          simp [cupValue, hp.isGroupLikeElem]
        · refine (h.cup_reversed hw n₁ n₂ (by omega) ?_).of_perm (hd _ _ _ _)
            ((List.Perm.swap _ _ _).trans (hd _ _ _ _))
          simp [cupValue]
        · exact (h.cup_same hw n₁ n₂ (by omega) _).of_perm (hd _ _ _ _) (hd _ _ _ _)
    | cap a =>
      cases g' <;> simp [Generator.forgetDirections] at hgg
      case coupon box => exact nomatch box
      case cap a' =>
        simp only [Slice.src, Generator.src] at hL hL'
        obtain ⟨A, ⟨x, bx⟩, ⟨y, by₀⟩, B, eA, eB, eL, hA, hx, hy, hB⟩ := exists_two_points hL
        obtain ⟨A', ⟨x', bx'⟩, ⟨y', by'⟩, B', eA', eB', eL', hA', hx', hy', hB'⟩ :=
          exists_two_points hL'
        rw [eA, eA'] at hnA
        rw [eB, eB'] at hnB
        simp only [List.map_cons, List.cons.injEq] at hnB
        obtain ⟨rfl, rfl, hnB⟩ := hnB
        simp only [TangleEnd.flip] at hx hy hx' hy'
        subst hx hy hx' hy'
        simp only [value, eA, eA', eB, eB', if_true]
        subst eL eL'
        refine ih w' hf hP hP' (by simp [hnA, hnB])
          (by simp [Slice.tgt, Generator.tgt, hA, hB])
              (by simp [Slice.tgt, Generator.tgt, hA', hB'])
          (IsWellFormed.capState hv hw rfl) (IsWellFormed.capState hv hw' rfl) ?_
        have q : ∀ (A B : NamedLine) (q₁ q₂ : ℕ × Bool),
            (A ++ q₁ :: q₂ :: B).Perm (q₁ :: q₂ :: (A ++ B)) :=
          fun _ _ _ _ => List.perm_middle.trans (List.perm_middle.cons _)
        rcases a with ⟨c, _ | _⟩ <;> rcases a' with ⟨c', _ | _⟩
        · have e₁ := (q A B (x', false) (y', true)).trans (List.Perm.swap _ _ _)
          have e₂ := (q A' B' (x', false) (y', true)).trans (List.Perm.swap _ _ _)
          exact (h.of_perm e₁ e₂).join_same (hw.of_perm e₁) (hw'.of_perm e₂) _
        · have e₁ := (q A B (x', false) (y', true)).trans (List.Perm.swap _ _ _)
          have e₂ := q A' B' (x', true) (y', false)
          refine (h.of_perm e₁ e₂).join_reversed (hw.of_perm e₁) (hw'.of_perm e₂) hμ hμS ?_
          simp [capValue, hp.isGroupLikeElem]
        · have e₁ := q A B (x', true) (y', false)
          have e₂ := (q A' B' (x', false) (y', true)).trans (List.Perm.swap _ _ _)
          refine (h.of_perm e₁ e₂).join_reversed (hw.of_perm e₁) (hw'.of_perm e₂) hμ hμS ?_
          simp [capValue, hp.isGroupLikeElem]
        · have e₁ := q A B (x', true) (y', false)
          have e₂ := q A' B' (x', true) (y', false)
          exact (h.of_perm e₁ e₂).join_same (hw.of_perm e₁) (hw'.of_perm e₂) _

/-- The evaluation of a closed diagram by an ad-invariant functional does not depend on the
directions of its circles if the functional, divided by the balanced element, is unchanged by the
antipode. -/
theorem adInvariantEvaluation_eq_of_forgetDirections {χ : H →ₗ[k] k} (hχ : IsAdInvariant χ)
    (hχS : ∀ a, χ (antipode k (balancedElement hv) * antipode k a) =
      χ (antipode k (balancedElement hv) * a))
    {κ : Type u} {κ' : Type u'} (d : SlicedTangle κ (NoCoupon κ) [] [])
    (d' : SlicedTangle κ' (NoCoupon κ') [] [])
    (hd : d'.slices.map (·.forgetDirections) = d.slices.map (·.forgetDirections)) :
    adInvariantEvaluation hv χ hχ d' = adInvariantEvaluation hv χ hχ d := by
  rw [← value_eq_adInvariantEvaluation hv hχ d', ← value_eq_adInvariantEvaluation hv hχ d]
  exact value_eq_of_forgetDirections hv (circleFunctional_cyclic hv hχ)
    (fun a => by simpa using hχS a) _ _ hd
    d.isPath d'.isPath rfl rfl rfl ⟨by simp, by simp, by simp⟩ ⟨by simp, by simp, by simp⟩
    ⟨fun _ => Iff.rfl, rfl, by simp, by simp, by simp⟩

end Canon.BeadCalculus
