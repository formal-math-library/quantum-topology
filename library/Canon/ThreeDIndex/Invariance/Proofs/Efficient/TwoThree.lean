/-
1-efficiency after a 2–3 move to one possibly flat tetrahedron and two solid ones.
-/
import Canon.Lemmas.ThreeDIndex.Moves.TwoThree.Invariance
import Canon.ThreeDIndex.Invariance.Proofs.Efficient.Criterion

/-!
# 1-efficiency after a 2–3 move

Let non-negative angles, with sum `1` in every tetrahedron and `2` around every edge, be positive
at all types of two of the three tetrahedra after a 2–3 move.  An obstruction after the move is
balanced at all three, hence restricts to an obstruction before it: so 1-efficiency is passed on.
Such angles come from the angles before the move when those of the two old tetrahedra are
positive: every edge keeps a positive angle.

## Main results

* `SpineCalculus.isOneEfficient_of_twoThree`: the move keeps 1-efficiency.
* `SpineCalculus.exists_pos_angle_of_twoThree`: every edge after the move has a positive angle.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra ThreeDIndex.Moves

namespace SpineCalculus

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'} (m : TwoThreeMove T T') {E : Option T.Edge ≃ T'.Edge}
  (hE : ∀ t a c, a ≠ c → E.symm (T'.joinEdge t a c) = m.edgeOrigin t a c)

include hE

omit hE in
/-- The values at a tetrahedron after the move in the weights of the old edges and the new one. -/
theorem edgeSum_eq_sum_option (E : Option T.Edge ≃ T'.Edge) (w : T'.Edge → ℤ) (t : T'.Tet) (j : Fin
    3) :
    ThreeDIndex.edgeSum T'.incidence w t j =
      w (E none) * T'.edgeCount (E none) t j +
        ∑ e, w (E (some e)) * T'.edgeCount (E (some e)) t j := by
  show ∑ x, w x * (T'.edgeCount x t j : ℤ) = _
  rw [← E.sum_comp, Fintype.sum_option]

/-- The sum around the new edge: one angle in each new tetrahedron. -/
theorem sum_edgeCount_none_mul (α : T'.Tet → Fin 3 → ℝ) :
    ∑ t, ∑ j, (T'.edgeCount (E none) t j : ℝ) * α t j =
      ∑ k, α (m.newTet k) (m.newCoord k 1) := by
  classical
  rw [← m.newTetEquiv.sum_comp, Fintype.sum_sum_type]
  have h1 : ∀ t : {t : T.Tet // t ∉ Set.range m.oldTet}, ∀ j,
      (T'.edgeCount (E none) (m.keep t).1 j : ℝ) = 0 := fun t j => by
    have := m.edgeCount_keep hE t j none
    simp only [Option.elim_none] at this
    exact_mod_cast this
  have h2 : ∀ k c, (T'.edgeCount (E none) (m.newTet k) (m.newCoord k c) : ℝ) =
      if c = 1 then 1 else 0 := fun k c => by
    have := m.edgeCount_none hE k c
    split_ifs at this ⊢ <;> exact_mod_cast this
  simp only [show ∀ t, m.newTetEquiv (.inl t) = (m.keep t).1 from fun _ => rfl,
    show ∀ k, m.newTetEquiv (.inr k) = m.newTet k from fun _ => rfl, h1,
    zero_mul, sum_const_zero, zero_add]
  refine sum_congr rfl fun k _ => ?_
  rw [← Equiv.sum_comp (m.newCoord k)]
  simp [h2]

omit hE

/-- An angle at one of three types with sum `1`, all positive, is less than `1`. -/
theorem lt_one_of_sum_eq_one {a : Fin 3 → ℝ} (hsum : ∑ j, a j = 1) (hpos : ∀ j, 0 < a j)
    (j : Fin 3) : a j < 1 := by
  rw [Fin.sum_univ_three] at hsum
  fin_cases j <;> simp <;> linarith [hpos 0, hpos 1, hpos 2]

variable {α : T.Tet → Fin 3 → ℝ} {α' : T'.Tet → Fin 3 → ℝ} {k₀ : Fin 3}

/-- **1-efficiency is passed on by a 2–3 move** after which angles are positive at all types of two
of the new tetrahedra. -/
theorem isOneEfficient_of_twoThree (m : TwoThreeMove T T') (hT : T.IsTorusCusped)
    (hT' : T'.IsTorusCusped) (hEff : T.IsOneEfficient) (h0 : ∀ t j, 0 ≤ α' t j)
    (htet : ∀ t, ∑ j, α' t j = 1)
    (hedge : ∀ e, ∑ t, ∑ j, (T'.edgeCount e t j : ℝ) * α' t j = 2)
    (hnew : ∀ k, k ≠ k₀ → ∀ j, 0 < α' (m.newTet k) j) : T'.IsOneEfficient := by
  classical
  refine hT'.isOneEfficient_iff.2 ?_
  rintro ⟨w, Q, ω, hω, hQ, ⟨t₀, ht₀⟩, hsum⟩
  refine hT.isOneEfficient_iff.1 hEff ?_
  obtain ⟨E, -, hE⟩ := m.exists_edgeEquiv
  have hzero : ∀ t, ω t < ThreeDIndex.edgeSum T'.incidence w t (Q t) → α' t (Q t) = 0 :=
    fun t => angle_eq_zero_of_lt h0 htet hedge hω hQ hsum
  set v : T.Edge → ℤ := fun e => w (E (some e)) with hv
  set z := w (E none) with hz
  have hkeep : ∀ (t : {t : T.Tet // t ∉ Set.range m.oldTet}) j,
      ThreeDIndex.edgeSum T'.incidence w (m.keep t).1 j =
        ThreeDIndex.edgeSum T.incidence v t.1 j := fun t j => by
    rw [edgeSum_eq_sum_option E]
    simp [m.edgeCount_keep hE, ThreeDIndex.edgeSum, incidence, hv]
  set N : Fin 3 → Fin 3 → ℤ := fun k c =>
    ∑ e, v e * T'.edgeCount (E (some e)) (m.newTet k) (m.newCoord k c) with hN
  have hnewSum : ∀ k c, ThreeDIndex.edgeSum T'.incidence w (m.newTet k) (m.newCoord k c) =
      N k c + if c = 1 then z else 0 := fun k c => by
    rw [edgeSum_eq_sum_option E, m.edgeCount_none hE, add_comm]
    split_ifs <;> simp [hN, hv, hz]
  have hrel : BipyramidRelation
      (fun i c => 0 + ∑ e, v e * (T.edgeCount e (m.oldTet i.rev) (m.oldCoord i c) : ℤ))
      (fun k c => 0 + N k c) :=
    BipyramidRelation.linearCombination univ v (ωold := fun _ _ => 0) (ωnew := fun _ _ => 0)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ fun e _ => m.bipyramidRelation_edgeCount hE e
  simp only [zero_add] at hrel
  obtain ⟨htot, hno, hno', hso, hso', hpow⟩ := hrel
  -- the three new tetrahedra are balanced
  have hpos : ∀ t, 0 < α' t (Q t) → ∀ j, ThreeDIndex.edgeSum T'.incidence w t j = ω t := by
    intro t ht j
    rcases eq_or_ne j (Q t) with rfl | hj
    · exact le_antisymm (not_lt.1 fun hlt => ht.ne' (hzero t hlt)) (hQ t)
    · exact hω t j hj
  have hother : ∀ k, k ≠ k₀ → ∀ c, N k c + (if c = 1 then z else 0) = ω (m.newTet k) :=
    fun k hk c => (hnewSum k c).symm.trans (hpos _ (hnew k hk _) _)
  have hmid : 0 < α' (m.newTet k₀) (m.newCoord k₀ 1) := by
    have h2 := (sum_edgeCount_none_mul m hE α').symm.trans (hedge (E none))
    have hlt : ∀ k, k ≠ k₀ → α' (m.newTet k) (m.newCoord k 1) < 1 := fun k hk =>
      lt_one_of_sum_eq_one (htet _) (hnew k hk) _
    rw [Fin.sum_univ_three] at h2
    rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) k₀ with rfl | rfl | rfl
    · linarith [hlt 1 (by decide), hlt 2 (by decide)]
    · linarith [hlt 0 (by decide), hlt 2 (by decide)]
    · linarith [hlt 0 (by decide), hlt 1 (by decide)]
  have hk₀ : ∀ c, N k₀ c + (if c = 1 then z else 0) = ω (m.newTet k₀) := by
    obtain ⟨c₀, hc₀⟩ := (m.newCoord k₀).surjective (Q (m.newTet k₀))
    have hne : ∀ c, c ≠ c₀ → N k₀ c + (if c = 1 then z else 0) = ω (m.newTet k₀) := fun c hc =>
      (hnewSum k₀ c).symm.trans (hω _ _ fun e => hc ((m.newCoord k₀).injective (e.trans hc₀.symm)))
    have hs : ∀ k, k ≠ k₀ → N k 2 = N k 0 := fun k hk => by
      simpa using (hother k hk 2).trans (hother k hk 0).symm
    have h02 : N k₀ 2 = N k₀ 0 := by
      rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) k₀ with rfl | rfl | rfl
      · linarith [hs 1 (by decide), hs 2 (by decide)]
      · linarith [hs 0 (by decide), hs 2 (by decide)]
      · linarith [hs 0 (by decide), hs 1 (by decide)]
    intro c
    by_cases hc₁ : c₀ = 1
    · exact (hnewSum k₀ c).symm.trans (hpos _ (by rw [← hc₀, hc₁]; exact hmid) _)
    by_cases hc : c = c₀
    · subst hc
      rcases (by decide : ∀ c : Fin 3, c ≠ 1 → c = 0 ∨ c = 2) c hc₁ with rfl | rfl
      · simpa [h02] using hne 2 (by decide)
      · simpa [h02] using hne 0 (by decide)
    · exact hne c hc
  have hbal : ∀ k c, N k c + (if c = 1 then z else 0) = ω (m.newTet k) := fun k c => by
    rcases eq_or_ne k k₀ with rfl | hk
    exacts [hk₀ c, hother k hk c]
  -- the two old tetrahedra are balanced
  set O : Fin 2 → Fin 3 → ℤ := fun i c =>
    ∑ e, v e * (T.edgeCount e (m.oldTet i.rev) (m.oldCoord i c) : ℤ) with hO
  obtain ⟨b00, b01, b02⟩ := And.intro (hbal 0 0) (And.intro (hbal 0 1) (hbal 0 2))
  obtain ⟨b10, b11, b12⟩ := And.intro (hbal 1 0) (And.intro (hbal 1 1) (hbal 1 2))
  obtain ⟨b20, b21, b22⟩ := And.intro (hbal 2 0) (And.intro (hbal 2 1) (hbal 2 2))
  simp only [show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide, if_true, if_false,
    add_zero] at b00 b01 b02 b10 b11 b12 b20 b21 b22
  have hold : ∀ i c, O i c = O i 1 := fun i c => by
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl <;>
      rcases (by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) c with rfl | rfl | rfl <;>
      simp only [hO] <;> linarith
  set ω₀ : T.Tet → ℤ := fun t =>
    Sum.elim (fun t => ω (m.keep t).1) (fun i => O i 1) (m.oldTetEquiv.symm t) with hω₀
  set Q₀ : T.Tet → Fin 3 := fun t =>
    Sum.elim (fun t => Q (m.keep t).1) (fun _ => 0) (m.oldTetEquiv.symm t) with hQ₀
  have hsum₀ : ∀ i j, ThreeDIndex.edgeSum T.incidence v (m.oldTetEquiv (.inr i)) j = O i 1 :=
    fun i j => by
      obtain ⟨c, rfl⟩ := (m.oldCoord i).surjective j
      exact hold i c
  refine ⟨v, Q₀, ω₀, fun t j hj => ?_, fun t => ?_, ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := m.oldTetEquiv.surjective t
    rcases x with t | i <;> simp only [hω₀, hQ₀, Equiv.symm_apply_apply, Sum.elim_inl,
      Sum.elim_inr] at hj ⊢
    · exact (hkeep t j).symm.trans (hω _ j hj)
    · exact hsum₀ i j
  · obtain ⟨x, rfl⟩ := m.oldTetEquiv.surjective t
    rcases x with t | i <;> simp only [hω₀, hQ₀, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    · exact (hQ _).trans_eq (hkeep t _)
    · exact (hsum₀ i _).ge
  · obtain ⟨x, rfl⟩ := m.newTetEquiv.surjective t₀
    rcases x with t | k
    · refine ⟨m.oldTetEquiv (.inl t), ?_⟩
      simp only [hω₀, hQ₀, Equiv.symm_apply_apply, Sum.elim_inl]
      exact ht₀.trans_eq (hkeep t _)
    · refine absurd ?_ ht₀.ne'
      obtain ⟨c, hc⟩ := (m.newCoord k).surjective (Q (m.newTetEquiv (.inr k)))
      rw [← hc]
      exact (hnewSum k c).trans (hbal k c)
  · have h1 : ∑ x, w x = z + ∑ e, v e := by rw [← E.sum_comp, Fintype.sum_option]
    have h2 : ∑ t, ω t = (∑ t : {t : T.Tet // t ∉ Set.range m.oldTet}, ω (m.keep t).1) +
        (ω (m.newTet 0) + ω (m.newTet 1) + ω (m.newTet 2)) := by
      rw [← m.newTetEquiv.sum_comp, Fintype.sum_sum_type, Fin.sum_univ_three]
      rfl
    have h3 : ∑ t, ω₀ t = (∑ t : {t : T.Tet // t ∉ Set.range m.oldTet}, ω (m.keep t).1) +
        (O 0 1 + O 1 1) := by
      rw [← m.oldTetEquiv.sum_comp, Fintype.sum_sum_type, Fin.sum_univ_two]
      simp [hω₀]
    have h4 := hold 1 2
    simp only [hO] at h3 h4
    linarith

include hE in
/-- The count of an old edge at two new tetrahedra bounds it at the third. -/
theorem edgeCount_newTet_le (e : T.Edge)
    (hnone : ∀ k, k ≠ k₀ → ∀ c, T'.edgeCount (E (some e)) (m.newTet k) (m.newCoord k c) = 0) :
    T'.edgeCount (E (some e)) (m.newTet k₀) (m.newCoord k₀ 0) = 0 ∧
      T'.edgeCount (E (some e)) (m.newTet k₀) (m.newCoord k₀ 1) ≤ 1 := by
  have hcover : ∀ k₀ : Fin 3, ∀ s : Fin 2, ∃ k c, ∃ s' : Fin 2, k ≠ k₀ ∧
      (![![newNames k₀ 0 0, newNames k₀ 0 1], ![newNames k₀ 0 2, newNames k₀ 0 3]] s =
          ![![newNames k c 0, newNames k c 1], ![newNames k c 2, newNames k c 3]] s' ∨
        ![![newNames k₀ 0 0, newNames k₀ 0 1], ![newNames k₀ 0 2, newNames k₀ 0 3]] s =
          ![![newNames k c 1, newNames k c 0], ![newNames k c 3, newNames k c 2]] s') := by
    decide +kernel
  have hpole : ∀ k, IsPole (newNames k 1 0) ∧ IsPole (newNames k 1 1) := by
    unfold IsPole
    decide +kernel
  set ind := fun u w => m.nameIndicator (some e) u w with hind
  have hnn : ∀ u w, 0 ≤ ind u w ∧ ind u w ≤ 1 := fun u w => by
    simp only [hind, TwoThreeMove.nameIndicator]
    split_ifs <;> simp
  have hz : ∀ k, k ≠ k₀ → ∀ c, ind (newNames k c 0) (newNames k c 1) = 0 ∧
      ind (newNames k c 2) (newNames k c 3) = 0 := fun k hk c => by
    have h := m.edgeCount_newTet hE (some e) k c
    rw [hnone k hk c] at h
    have h1 := hnn (newNames k c 0) (newNames k c 1)
    have h2 := hnn (newNames k c 2) (newNames k c 3)
    simp only [hind] at h1 h2 ⊢
    omega
  have hside : ∀ s : Fin 2, ind
      (![![newNames k₀ 0 0, newNames k₀ 0 1], ![newNames k₀ 0 2, newNames k₀ 0 3]] s 0)
      (![![newNames k₀ 0 0, newNames k₀ 0 1], ![newNames k₀ 0 2, newNames k₀ 0 3]] s 1) = 0 := by
    intro s
    obtain ⟨k, c, s', hk, hs | hs⟩ := hcover k₀ s <;> rw [hs] <;> fin_cases s'
    · exact (hz k hk c).1
    · exact (hz k hk c).2
    all_goals
      simp only [hind, TwoThreeMove.nameIndicator]
      rw [m.nameEdge_comm]
    · exact (hz k hk c).1
    · exact (hz k hk c).2
  have h0 := m.edgeCount_newTet hE (some e) k₀ 0
  have h1 := m.edgeCount_newTet hE (some e) k₀ 1
  have hp : ind (newNames k₀ 1 0) (newNames k₀ 1 1) = 0 := by
    simp [hind, TwoThreeMove.nameIndicator, TwoThreeMove.nameEdge, hpole k₀]
  have e1 : ind (newNames k₀ 0 0) (newNames k₀ 0 1) = 0 := hside 0
  have e2 : ind (newNames k₀ 0 2) (newNames k₀ 0 3) = 0 := hside 1
  have h3 := hnn (newNames k₀ 1 2) (newNames k₀ 1 3)
  simp only [hind] at hp e1 e2 h3
  omega

/-- **Every edge after the move has a positive angle**, if around every edge before it the angles
sum to `2`, they are positive at the two old tetrahedra and at two new ones, and the others are
kept. -/
theorem exists_pos_angle_of_twoThree (m : TwoThreeMove T T') (htet : ∀ t, ∑ j, α t j = 1)
    (hedge : ∀ e, ∑ t, ∑ j, (T.edgeCount e t j : ℝ) * α t j = 2)
    (hold : ∀ i j, 0 < α (m.oldTet i) j)
    (hkeep : ∀ t j, α' (m.keep t).1 j = α t.1 j) (h0 : ∀ t j, 0 ≤ α' t j)
    (hnew : ∀ k, k ≠ k₀ → ∀ j, 0 < α' (m.newTet k) j) (e' : T'.Edge) :
    ∃ t j, 0 < T'.edgeCount e' t j ∧ 0 < α' t j := by
  classical
  obtain ⟨E, -, hE⟩ := m.exists_edgeEquiv
  obtain ⟨o, rfl⟩ := E.surjective e'
  cases o with
  | none =>
    obtain ⟨k, hk⟩ := exists_ne k₀
    refine ⟨m.newTet k, m.newCoord k 1, ?_, hnew k hk _⟩
    have := m.edgeCount_none hE k 1
    simp at this
    omega
  | some e =>
    by_contra! hnone
    have hN : ∀ k, k ≠ k₀ → ∀ c,
        T'.edgeCount (E (some e)) (m.newTet k) (m.newCoord k c) = 0 := fun k hk c =>
      Nat.eq_zero_of_not_pos fun hp => (hnone _ _ hp).not_gt (hnew k hk _)
    obtain ⟨hk0, hk1⟩ := edgeCount_newTet_le m hE e hN
    have hkept : ∀ (t : {t : T.Tet // t ∉ Set.range m.oldTet}) j,
        (T.edgeCount e t.1 j : ℝ) * α t.1 j = 0 := fun t j => by
      rcases Nat.eq_zero_or_pos (T.edgeCount e t.1 j) with hp | hp
      · simp [hp]
      · have hc := m.edgeCount_keep hE t j (some e)
        simp only [Option.elim_some, Nat.cast_inj] at hc
        have := le_antisymm (hnone _ _ (hc ▸ hp)) (h0 _ _)
        rw [← hkeep t j, this, mul_zero]
    obtain ⟨htot, hno, hno', hso, hso', hpow⟩ := m.bipyramidRelation_edgeCount hE e
    set O : Fin 2 → Fin 3 → ℤ := fun i c =>
      (T.edgeCount e (m.oldTet i.rev) (m.oldCoord i c) : ℤ) with hO
    have hz : ∀ k, k ≠ k₀ → ∀ c,
        (T'.edgeCount (E (some e)) (m.newTet k) (m.newCoord k c) : ℤ) = 0 := fun k hk c => by
      exact_mod_cast hN k hk c
    have hle : ∀ i, O i 0 + O i 1 + O i 2 ≤ 1 := fun i => by
      rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) k₀ with rfl | rfl | rfl
      · have := hz 1 (by decide) 0; have := hz 1 (by decide) 1; have := hz 1 (by decide) 2
        have := hz 2 (by decide) 0; have := hz 2 (by decide) 1; have := hz 2 (by decide) 2
        rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl <;> simp only [hO] <;>
          omega
      · have := hz 0 (by decide) 0; have := hz 0 (by decide) 1; have := hz 0 (by decide) 2
        have := hz 2 (by decide) 0; have := hz 2 (by decide) 1; have := hz 2 (by decide) 2
        rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl <;> simp only [hO] <;>
          omega
      · have := hz 0 (by decide) 0; have := hz 0 (by decide) 1; have := hz 0 (by decide) 2
        have := hz 1 (by decide) 0; have := hz 1 (by decide) 1; have := hz 1 (by decide) 2
        rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl <;> simp only [hO] <;>
          omega
    have hbound : ∀ i, ∑ c, (O i c : ℝ) * α (m.oldTet i.rev) (m.oldCoord i c) < 1 := fun i => by
      have hlt := fun c => lt_one_of_sum_eq_one (htet _) (hold i.rev) (m.oldCoord i c)
      have hnn : ∀ c, 0 ≤ O i c := fun c => Int.natCast_nonneg _
      obtain ⟨a, b, c⟩ := And.intro (hnn 0) (And.intro (hnn 1) (hnn 2))
      have := hle i
      obtain ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ :
          (O i 0 = 0 ∧ O i 1 = 0 ∧ O i 2 = 0) ∨ (O i 0 = 1 ∧ O i 1 = 0 ∧ O i 2 = 0) ∨
          (O i 0 = 0 ∧ O i 1 = 1 ∧ O i 2 = 0) ∨ (O i 0 = 0 ∧ O i 1 = 0 ∧ O i 2 = 1) := by omega
      all_goals simp only [Fin.sum_univ_three, e0, e1, e2]; simp [hlt]
    have h2 := hedge e
    rw [← m.oldTetEquiv.sum_comp, Fintype.sum_sum_type] at h2
    have hre : ∀ i, ∑ j, (T.edgeCount e (m.oldTet i.rev) j : ℝ) * α (m.oldTet i.rev) j =
        ∑ c, (O i c : ℝ) * α (m.oldTet i.rev) (m.oldCoord i c) := fun i => by
      rw [← Equiv.sum_comp (m.oldCoord i)]
      simp [hO]
    simp only [show ∀ t, m.oldTetEquiv (.inl t) = t.1 from fun _ => rfl,
      show ∀ i, m.oldTetEquiv (.inr i) = m.oldTet i.rev from fun _ => rfl,
      hkept, sum_const_zero, zero_add, hre, Fin.sum_univ_two] at h2
    linarith [hbound 0, hbound 1]

end SpineCalculus

end
