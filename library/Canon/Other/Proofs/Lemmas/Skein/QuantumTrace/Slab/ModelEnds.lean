import Canon.Other.Proofs.Lemmas.DiagramAlgebra.MatchingWeight
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.ModelValue
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.LayeredMap

/-!
# Two new neighbouring ends over the model triangle

When a stated tangle has the signed ends of another and two more, next to each other in height on
one edge, a numbering of the ends of the other gives one of its own, in which the new ends are
neighbours at the bottom or at the top with one flag and the others keep their order.

## Main results

* `Canon.IsEndNumbering.exists_insert`: two new neighbours in a numbering.
* `Canon.QuantumTrace.exists_numbering_insert`: the numbering and the signs for stated tangles.
-/

noncomputable section

open Set Sum
open scoped Manifold

namespace Canon

variable {n m : ℕ} {ι κ : Type*} {top : ι → Bool} {X : ι → ℝ} {e : ι ≃ Fin n ⊕ Fin m}
  {top' : κ → Bool} {X' : κ → ℝ}

namespace IsEndNumbering

open PlanarMatching

/-- The two faces may be exchanged. -/
theorem swap (h : IsEndNumbering top X e) :
    IsEndNumbering (fun p => !top p) X (e.trans (Equiv.sumComm _ _)) :=
  ⟨fun p => by rw [← h.isRight_eq]; rcases hp : e p with j | j <;> simp [hp],
    h.top_strictMono, h.bottom_strictMono⟩

/-- A numbering with two new ends, the lower `f (inl 0)` and the higher `f (inl 1)`, that are
neighbours at the bottom. -/
theorem exists_insert (h : IsEndNumbering top X e) (f : Fin 2 ⊕ ι ≃ κ)
    (ht : ∀ p, top' (f (inr p)) = top p) (hX : ∀ p, X' (f (inr p)) = X p)
    (hb : ∀ s, top' (f (inl s)) = false) (hlt : X' (f (inl 0)) < X' (f (inl 1)))
    (hgap : ∀ p, top p = false → X p < X' (f (inl 0)) ∨ X' (f (inl 1)) < X p) :
    ∃ (i : Fin (n + 1)) (e' : κ ≃ Fin (n + 2) ⊕ Fin m), IsEndNumbering top' X' e' ∧
      (∀ z, e'.symm (inl (skipEquiv i z)) = f (z.map id fun j => e.symm (inl j))) ∧
        ∀ j, e'.symm (inr j) = f (inr (e.symm (inr j))) := by
  classical
  set P : Fin n → Prop := fun j => X (e.symm (inl j)) < X' (f (inl 0)) with hP
  have hanti : ∀ ⦃j k⦄, j ≤ k → P k → P j := fun j k hjk hk =>
    (h.bottom_strictMono.monotone hjk).trans_lt hk
  have hcard : ∀ j : Fin n, (j : ℕ) < (Finset.univ.filter P).card ↔ P j := fun j => by
    constructor
    · intro hj
      by_contra hne
      have hsub : Finset.univ.filter P ⊆ Finset.Iio j := fun k hk => by
        rw [Finset.mem_filter] at hk
        exact Finset.mem_Iio.2 (lt_of_not_ge fun hle => hne (hanti hle hk.2))
      have := Finset.card_le_card hsub
      rw [Fin.card_Iio] at this
      omega
    · intro hj
      have hsub : Finset.Iic j ⊆ Finset.univ.filter P := fun k hk =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hanti (Finset.mem_Iic.1 hk) hj⟩
      have := Finset.card_le_card hsub
      rw [Fin.card_Iic] at this
      omega
  let i : Fin (n + 1) := ⟨(Finset.univ.filter P).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩
  let g : Fin (n + 2) ⊕ Fin m ≃ κ :=
    (((skipEquiv i).symm.sumCongr (Equiv.refl (Fin m))).trans (Equiv.sumAssoc _ _ _)).trans
      (((Equiv.refl (Fin 2)).sumCongr e.symm).trans f)
  have hgl : ∀ z, g (inl (skipEquiv i z)) = f (z.map id fun j => e.symm (inl j)) := fun z => by
    rcases z with s | j <;> simp [g]
  have hgr : ∀ j, g (inr j) = f (inr (e.symm (inr j))) := fun j => by simp [g]
  refine ⟨i, g.symm, ⟨fun p => ?_, ?_, ?_⟩, fun z => by simpa using hgl z,
    fun j => by simpa using hgr j⟩
  · obtain ⟨x, rfl⟩ := g.surjective p
    rw [g.symm_apply_apply]
    rcases x with z | j
    · obtain ⟨z, rfl⟩ := (skipEquiv i).surjective z
      rw [hgl]
      rcases z with s | j
      · simp [hb]
      · simp [ht, ← h.isRight_eq]
    · simp [hgr, ht, ← h.isRight_eq]
  · intro x y hxy
    obtain ⟨x, rfl⟩ := (skipEquiv i).surjective x
    obtain ⟨y, rfl⟩ := (skipEquiv i).surjective y
    rw [Fin.lt_def] at hxy
    simp only [Equiv.symm_symm, hgl]
    rcases x with s | j <;> rcases y with s' | k <;>
      simp only [skipEquiv_inl, skipEquiv_inr] at hxy <;>
      simp only [Sum.map_inl, Sum.map_inr, id_eq, hX]
    · fin_cases s <;> fin_cases s' <;> simp at hxy ⊢
      exact hlt
    · have hk : ¬(k : ℕ) < i := fun hk => by
        rw [if_pos hk] at hxy
        omega
      have := (hgap (e.symm (inl k)) (by rw [← h.isRight_eq]; simp)).resolve_left
        fun hh => hk ((hcard k).2 hh)
      fin_cases s
      exacts [hlt.trans this, this]
    · have hj : (j : ℕ) < i := by
        by_contra hj
        rw [if_neg hj] at hxy
        have := s'.isLt
        omega
      have : X (e.symm (inl j)) < X' (f (inl 0)) := (hcard j).1 hj
      fin_cases s'
      exacts [this, this.trans hlt]
    · refine h.bottom_strictMono (Fin.lt_def.2 ?_)
      split_ifs at hxy <;> omega
  · intro j k hjk
    simp only [Equiv.symm_symm, hgr, hX]
    exact h.top_strictMono hjk

/-- A numbering with two new ends, the lower `f (inl 0)` and the higher `f (inl 1)`, that are
neighbours at the top. -/
theorem exists_insert_top (h : IsEndNumbering top X e) (f : Fin 2 ⊕ ι ≃ κ)
    (ht : ∀ p, top' (f (inr p)) = top p) (hX : ∀ p, X' (f (inr p)) = X p)
    (hb : ∀ s, top' (f (inl s)) = true) (hlt : X' (f (inl 0)) < X' (f (inl 1)))
    (hgap : ∀ p, top p = true → X p < X' (f (inl 0)) ∨ X' (f (inl 1)) < X p) :
    ∃ (i : Fin (m + 1)) (e' : κ ≃ Fin n ⊕ Fin (m + 2)), IsEndNumbering top' X' e' ∧
      (∀ z, e'.symm (inr (skipEquiv i z)) = f (z.map id fun j => e.symm (inr j))) ∧
        ∀ j, e'.symm (inl j) = f (inr (e.symm (inl j))) := by
  obtain ⟨i, e', he', hl, hr⟩ := h.swap.exists_insert (top' := fun p => !top' p) f
    (fun p => by simp [ht]) hX (fun s => by simp [hb]) hlt fun p hp => hgap p (by simpa using hp)
  refine ⟨i, e'.trans (Equiv.sumComm _ _), ?_, fun z => ?_, fun j => ?_⟩
  · simpa using he'.swap
  · simpa using hl z
  · simpa using hr j

end IsEndNumbering

namespace QuantumTrace

open Skein StripModel PlanarMatching

variable {α β : StatedTangle (surface false).punctured}

/-- The signed ends of a stated tangle and two further ones, away from them, are the signed ends
of another: the ends of the other are the two and those of the first. -/
theorem exists_endEquiv_insert {x : Fin 2 → (surface false).punctured × ℝ} {s : Fin 2 → ℤˣ}
    (hα : α.statedEnds = β.statedEnds ∪ range fun k => (x k, s k))
    (hx : x 0 ≠ x 1) (hnew : ∀ k (p : β.End), (β.endPoint p).proj ≠ x k) :
    ∃ f : Fin 2 ⊕ Fin β.numArcs × Fin 2 ≃ Fin α.numArcs × Fin 2,
      (∀ p, endCoord α.toTangle (f (inr p)) = endCoord β.toTangle p ∧
        endSigns α (f (inr p)) = endSigns β p) ∧
      ∀ k, endCoord α.toTangle (f (inl k)) = coordAt false (x k) ∧
        endSigns α (f (inl k)) = s k := by
  classical
  let pos : Fin 2 ⊕ Fin β.numArcs × Fin 2 → ((surface false).punctured × ℝ) × ℤˣ :=
    Sum.elim (fun k => (x k, s k))
      fun p => ((β.endPoint (p.1, finTwoEquiv p.2)).proj, endSigns β p)
  let pt : Fin α.numArcs × Fin 2 → ((surface false).punctured × ℝ) × ℤˣ :=
    fun q => ((α.endPoint (q.1, finTwoEquiv q.2)).proj, endSigns α q)
  have hmem : ∀ z, pos z ∈ α.statedEnds := by
    rintro (k | p) <;> rw [hα]
    exacts [.inr ⟨k, rfl⟩, .inl ⟨(p.1, finTwoEquiv p.2), rfl⟩]
  have hex : ∀ z, ∃ q, pt q = pos z := fun z => by
    obtain ⟨q, hq⟩ := hmem z
    refine ⟨(q.1, finTwoEquiv.symm q.2), Eq.trans ?_ hq⟩
    simp only [pt, endSigns, Equiv.apply_symm_apply, Prod.mk.eta]
  choose f hf using hex
  have hinj : ∀ z z', f z = f z' → z = z' := by
    intro z z' hzz
    have he : pos z = pos z' := (hf z).symm.trans ((congrArg pt hzz).trans (hf z'))
    rcases z with k | p <;> rcases z' with k' | p'
    · fin_cases k <;> fin_cases k'
      exacts [rfl, absurd (congrArg Prod.fst he) hx, absurd (congrArg Prod.fst he).symm hx, rfl]
    · exact absurd (congrArg Prod.fst he).symm (hnew k _)
    · exact absurd (congrArg Prod.fst he) (hnew k' _)
    · have hp := β.toTangle.endPoint_injective (congrArg Prod.fst he)
      exact congrArg inr
        (Prod.ext (congrArg (·.1) hp) (finTwoEquiv.injective (congrArg (·.2) hp)))
  have hsurj : Function.Surjective f := fun q => by
    obtain h | ⟨k, hk⟩ : pt q ∈ β.statedEnds ∪ range fun k => (x k, s k) :=
      hα ▸ mem_range_self (q.1, finTwoEquiv q.2)
    all_goals
      suffices ∃ z, pos z = pt q by
        obtain ⟨z, hz⟩ := this
        have hp := α.toTangle.endPoint_injective (congrArg Prod.fst ((hf z).trans hz))
        exact ⟨z, Prod.ext (congrArg (·.1) hp) (finTwoEquiv.injective (congrArg (·.2) hp))⟩
    · obtain ⟨p, hp⟩ := h
      refine ⟨inr (p.1, finTwoEquiv.symm p.2), Eq.trans ?_ hp⟩
      simp only [pos, Sum.elim_inr, endSigns, Equiv.apply_symm_apply, Prod.mk.eta]
    · exact ⟨inl k, hk⟩
  have hpos : ∀ z, endCoord α.toTangle (f z) = coordAt false (pos z).1 ∧
      endSigns α (f z) = (pos z).2 := fun z => by
    rw [← hf z]
    exact ⟨rfl, rfl⟩
  have hbij : Function.Bijective f := ⟨fun z z' h => hinj z z' h, hsurj⟩
  exact ⟨Equiv.ofBijective f hbij, fun p => hpos (inr p), fun k => hpos (inl k)⟩

/-- The first coordinate of an end, from its coordinates. -/
theorem slabKey_eq_ite (T : Skein.Tangle (surface false).punctured) (p : Fin T.numArcs × Fin 2) :
    (slabTop (bandOf T) p = decide ((endCoord T p).1 = 1)) ∧
      slabFlag (bandOf T) p = decide ((endCoord T p).2.1 < 0) ∧
        (endCoord T p).2.2 = (T.endPoint (p.1, finTwoEquiv p.2)).proj.2 ∧
          slabKey (bandOf T) p = if (endCoord T p).1 = 1 then
            ((endCoord T p).2.2 + if (endCoord T p).2.1 < 0 then 0 else 1) / 2
          else (endCoord T p).2.2 / 2 := by
  have hflag : slabFlag (bandOf T) p = decide ((endCoord T p).2.1 < 0) := by
    simp only [slabFlag, bandOf_inr_fst]
  refine ⟨?_, hflag, rfl, ?_⟩ <;>
    rcases slabKey_cases (isBand_bandOf T) p with ⟨h0, hx, hk⟩ | ⟨h0, hx, -, hk⟩ <;>
    rw [bandOf_inr_fst] at hx <;>
    simp only [bandOf_inr_fst, hflag, decide_eq_true_eq] at hk <;>
    simp [h0, hx, hk]

/-- Shifted heights are apart unless the shifts agree. -/
theorem shifted_lt_or_lt {a b w : ℝ} {P Q : Prop} [Decidable P] [Decidable Q]
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1)
    (h : (P ↔ Q) → w < a ∨ b < w) :
    (w + if Q then 0 else 1) / 2 < (a + if P then 0 else 1) / 2 ∨
      (b + if P then 0 else 1) / 2 < (w + if Q then 0 else 1) / 2 := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  obtain ⟨hw0, hw1⟩ := hw
  by_cases hP : P <;> by_cases hQ : Q <;>
    simp only [hP, hQ, if_true, if_false, iff_self, iff_false, iff_true, true_imp_iff,
      not_true_eq_false, false_imp_iff] at h ⊢
  · rcases h with h | h
    exacts [.inl (by linarith), .inr (by linarith)]
  · exact .inr (by linarith)
  · exact .inl (by linarith)
  · rcases h with h | h
    exacts [.inl (by linarith), .inr (by linarith)]

/-- An end of a stated tangle over the model triangle has its height in the unit interval. -/
theorem endCoord_height_mem (γ : StatedTangle (surface false).punctured)
    (q : Fin γ.numArcs × Fin 2) : (endCoord γ.toTangle q).2.2 ∈ Ioo (0 : ℝ) 1 :=
  γ.height_mem_of_mem_support (γ.toTangle.endPoint_mem_support (q.1, finTwoEquiv q.2))

/-- An end is at level zero or one. -/
theorem endCoord_level (γ : StatedTangle (surface false).punctured)
    (q : Fin γ.numArcs × Fin 2) :
    (endCoord γ.toTangle q).1 = 0 ∨ (endCoord γ.toTangle q).1 = 1 := by
  rcases slabKey_cases (isBand_bandOf γ.toTangle) q with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;>
    rw [bandOf_inr_fst] at h
  exacts [.inl h, .inr h]

/-- Ends on one face are apart from two ends that are neighbours in height on their edge. -/
theorem slabKey_lt_or_lt {γ : StatedTangle (surface false).punctured} {P₀ P₁ : Bigon.Spot}
    (h₀ : P₀.2.2 ∈ Ioo (0 : ℝ) 1) (h₁ : P₁.2.2 ∈ Ioo (0 : ℝ) 1) (h01 : P₀.1 = P₁.1)
    (hx : P₀.1 = 0 ∨ P₀.1 = 1) (hy : P₀.1 = 1 → P₀.2.1 ≠ 0)
    (hflag : P₀.1 = 1 → (P₁.2.1 < 0 ↔ P₀.2.1 < 0)) (p : Fin γ.numArcs × Fin 2)
    (hsame : SameEdge false P₀ (endCoord γ.toTangle p) →
      (endCoord γ.toTangle p).2.2 < P₀.2.2 ∨ P₁.2.2 < (endCoord γ.toTangle p).2.2)
    (hp : slabTop (bandOf γ.toTangle) p = decide (P₀.1 = 1)) :
    slabKey (bandOf γ.toTangle) p <
        (if P₀.1 = 1 then (P₀.2.2 + if P₀.2.1 < 0 then 0 else 1) / 2 else P₀.2.2 / 2) ∨
      (if P₁.1 = 1 then (P₁.2.2 + if P₁.2.1 < 0 then 0 else 1) / 2 else P₁.2.2 / 2) <
        slabKey (bandOf γ.toTangle) p := by
  obtain ⟨htop, -, -, hk⟩ := slabKey_eq_ite γ.toTangle p
  rw [htop, decide_eq_decide] at hp
  rw [hk, ← h01]
  by_cases h : P₀.1 = 1
  · simp only [if_pos h, if_pos (hp.2 h), hflag h]
    have hy' := (coordAt_mem (b := false)
      (γ.endPoint (p.1, finTwoEquiv p.2)).proj).2.1 (hp.2 h)
    refine shifted_lt_or_lt h₀ h₁ (endCoord_height_mem γ p) fun hiff => hsame
      ⟨h.trans (hp.2 h).symm, fun _ => ?_⟩
    rcases lt_or_gt_of_ne (hy h) with hn | hn
    · exact mul_pos_of_neg_of_neg hn (hiff.1 hn)
    · exact mul_pos hn (lt_of_le_of_ne (not_lt.1 fun h' => absurd (hiff.2 h') (not_lt.2 hn.le))
        hy'.symm)
  · have h' : ¬(endCoord γ.toTangle p).1 = 1 := fun h' => h (hp.1 h')
    simp only [if_neg h, if_neg h']
    have hx0 := hx.resolve_right h
    have hx' := (endCoord_level γ p).resolve_right h'
    rcases hsame ⟨hx0.trans hx'.symm, fun hu => absurd hu (by simp [IsPuncturedLevel, hx0])⟩
      with o | o
    exacts [.inl (by linarith), .inr (by linarith)]

/-- Two further ends that are neighbours in height on one edge are neighbours in the numbering. -/
theorem exists_numbering_insert {x : Fin 2 → (surface false).punctured × ℝ} {s : Fin 2 → ℤˣ}
    (hα : α.statedEnds = β.statedEnds ∪ range fun k => (x k, s k))
    (hnew : ∀ k (p : β.End), (β.endPoint p).proj ≠ x k) (hlt : (x 0).2 < (x 1).2)
    (hedge : SameBoundaryEdge (x 0).1 (x 1).1)
    (hgap : ∀ p : β.End, SameBoundaryEdge (x 0).1 (β.endPoint p).proj.1 →
      (β.endPoint p).proj.2 < (x 0).2 ∨ (x 1).2 < (β.endPoint p).proj.2)
    {n m : ℕ} {e : Fin β.numArcs × Fin 2 ≃ Fin n ⊕ Fin m}
    (he : IsTangleNumbering β.toTangle e) :
    ((coordAt false (x 0)).1 = 0 ∧
      ∃ (i : Fin (n + 1)) (e' : Fin α.numArcs × Fin 2 ≃ Fin (n + 2) ⊕ Fin m),
        IsTangleNumbering α.toTangle e' ∧
        (∀ k, endCoord α.toTangle (e'.symm (inl (skipEquiv i (inl k)))) = coordAt false (x k)) ∧
        bottomSigns e' (endSigns α) = insertColours i (s 0) (s 1) (bottomSigns e (endSigns β)) ∧
        rowEnds e' (slabFlag (bandOf α.toTangle)) (endSigns α) =
          rowEnds e (slabFlag (bandOf β.toTangle)) (endSigns β)) ∨
    ((coordAt false (x 0)).1 = 1 ∧
      ∃ (i : Fin (m + 1)) (e' : Fin α.numArcs × Fin 2 ≃ Fin n ⊕ Fin (m + 2)),
        IsTangleNumbering α.toTangle e' ∧
        (∀ k, endCoord α.toTangle (e'.symm (inr (skipEquiv i (inl k)))) = coordAt false (x k)) ∧
        bottomSigns e' (endSigns α) = bottomSigns e (endSigns β) ∧
        rowEnds e' (slabFlag (bandOf α.toTangle)) (endSigns α) =
          insertColours i (decide ((coordAt false (x 0)).2.1 < 0), s 0)
            (decide ((coordAt false (x 0)).2.1 < 0), s 1)
            (rowEnds e (slabFlag (bandOf β.toTangle)) (endSigns β))) := by
  obtain ⟨f, hfr, hfl⟩ := exists_endEquiv_insert hα (fun h => hlt.ne (congrArg Prod.snd h)) hnew
  have hc := fun p => slabTop_slabKey_slabFlag_congr (hfr p).1
  have hA := fun q => slabKey_eq_ite α.toTangle q
  have hA0 := hA (f (inl 0))
  have hA1 := hA (f (inl 1))
  rw [(hfl 0).1] at hA0
  rw [(hfl 1).1] at hA1
  obtain ⟨hedge1, hedge2⟩ := sameEdge_of_sameBoundaryEdge (b := false) hedge
  have hh : (coordAt false (x 0)).2.2 = (x 0).2 ∧ (coordAt false (x 1)).2.2 = (x 1).2 := ⟨rfl, rfl⟩
  have hends : (coordAt false (x 0)).1 = 0 ∨ (coordAt false (x 0)).1 = 1 :=
    (hfl 0).1 ▸ endCoord_level α (f (inl 0))
  have hflag : (coordAt false (x 0)).1 = 1 →
      ((coordAt false (x 1)).2.1 < 0 ↔ (coordAt false (x 0)).2.1 < 0) := fun h => by
    have := hedge2 (.inl h)
    constructor <;> intro h' <;> nlinarith
  have hkey : slabKey (bandOf α.toTangle) (f (inl 0)) <
      slabKey (bandOf α.toTangle) (f (inl 1)) := by
    rw [hA0.2.2.2, hA1.2.2.2, ← hedge1, hh.1, hh.2]
    by_cases h : (coordAt false (x 0)).1 = 1
    · simp only [if_pos h, hflag h]
      linarith
    · simp only [if_neg h]
      linarith
  have hout : ∀ p, slabTop (bandOf β.toTangle) p = decide ((coordAt false (x 0)).1 = 1) →
      slabKey (bandOf β.toTangle) p < slabKey (bandOf α.toTangle) (f (inl 0)) ∨
        slabKey (bandOf α.toTangle) (f (inl 1)) < slabKey (bandOf β.toTangle) p := fun p hp => by
    rw [hA0.2.2.2, hA1.2.2.2]
    exact slabKey_lt_or_lt (γ := β) ((hfl 0).1 ▸ endCoord_height_mem α (f (inl 0)))
      ((hfl 1).1 ▸ endCoord_height_mem α (f (inl 1))) hedge1 hends
      (coordAt_mem (b := false) (x 0)).2.1 hflag p
      (fun h => hgap (p.1, finTwoEquiv p.2) (sameBoundaryEdge_of_sameEdge hends h)) hp
  have htop : ∀ k, slabTop (bandOf α.toTangle) (f (inl k)) =
      decide ((coordAt false (x 0)).1 = 1) := fun k => by
    rw [(hA _).1, (hfl k).1]
    fin_cases k
    exacts [rfl, by simp [hedge1]]
  have hfl' : (coordAt false (x 0)).1 = 1 → ∀ k, slabFlag (bandOf α.toTangle) (f (inl k)) =
      decide ((coordAt false (x 0)).2.1 < 0) := fun h k => by
    rw [(hA _).2.1, (hfl k).1]
    fin_cases k
    exacts [rfl, decide_eq_decide.2 (hflag h)]
  rcases hends with h | h <;> rw [h] at htop hout <;>
    norm_num [-Fin.forall_fin_two, -Prod.forall] at htop hout
  · obtain ⟨i, e', he', hl, hr⟩ := he.exists_insert f (fun p => (hc p).1) (fun p => (hc p).2.1)
      htop hkey hout
    refine .inl ⟨h, i, e', he', fun k => by rw [hl]; exact (hfl k).1, funext fun z => ?_,
      funext fun j => ?_⟩
    · obtain ⟨z, rfl⟩ := (skipEquiv i).surjective z
      rw [insertColours_skip]
      simp only [bottomSigns, hl]
      rcases z with k | j
      · fin_cases k <;> simp [(hfl _).2]
      · exact (hfr _).2
    · simp only [rowEnds, hr, (hc _).2.2, (hfr _).2]
  · obtain ⟨i, e', he', hl, hr⟩ := he.exists_insert_top f (fun p => (hc p).1)
      (fun p => (hc p).2.1) htop hkey hout
    refine .inr ⟨h, i, e', he', fun k => by rw [hl]; exact (hfl k).1, funext fun j => ?_,
      funext fun z => ?_⟩
    · simp only [bottomSigns, hr, (hfr _).2]
    · obtain ⟨z, rfl⟩ := (skipEquiv i).surjective z
      rw [insertColours_skip]
      simp only [rowEnds, hl]
      rcases z with k | j
      · fin_cases k <;> simp [(hfl _).2, hfl' h]
      · exact Prod.ext (hc _).2.2 (hfr _).2

end QuantumTrace

end Canon
