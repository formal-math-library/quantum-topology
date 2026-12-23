import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.LevelPath

/-!
# Levels that are framed as in a drawing

When every framing points to the side of a drawing, the word of a path of levels only records how
the order from left to right changes: two neighbours that change places with one of them nearer
the viewer whenever they are over one point give one crossing, or none if they end as they began.

## Main definitions

* `Canon.Skein.RibbonLevel.IsLeft`: every framing points to the side of a drawing.

## Main statements

* `Canon.Skein.RibbonLevel.IsLevelWord.wordIsotopic_crossing`
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {ι : Type w}
  (e : ι → TangleEnd κ)

/-- Every framing points to the side to which that of a drawing points. -/
def IsLeft (c : Level ι) : Prop := ∀ i, bif (e i).2 then (c i).2.1 < 0 else 0 < (c i).2.1

variable {e}

/-- Between levels framed as in a drawing no framing passes the cut. -/
theorem turns_eq_zero_of_isLeft {a c : Level ι} (ha : IsLeft e a) (hc : IsLeft e c) :
    turns e a c = fun _ => 0 := by
  have key : ∀ {v : ℝ × ℝ} {b : TangleEnd κ}, (bif b.2 then v.1 < 0 else 0 < v.1) →
      |frameArg b v| < Real.pi / 2 := fun {v b} h => by
    cases hb : b.2 <;> rw [hb] at h <;> simp only [frameArg, hb, cond_true, cond_false] at h ⊢ <;>
      refine Complex.abs_arg_lt_pi_div_two_iff.2 (.inl ?_)
    · exact h
    · exact neg_pos.2 h
  funext i
  have h₁ := abs_lt.1 (key (ha i))
  have h₂ := abs_lt.1 (key (hc i))
  have hπ := Real.pi_pos
  refine round_eq_zero_iff.2 ⟨?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith

variable [Fintype ι]

/-- A small move between levels framed as in a drawing has crossings only. -/
theorem stepWord_of_isLeft [DecidableEq ι] {a c : Level ι} (ha : IsLeft e a) (hc : IsLeft e c) :
    stepWord (Coupon := Coupon) e a c =
      layeredWord e (fun i j => decide ((a j).1.2 < (a i).1.2)) (listing a) (listing c) := by
  classical
  rw [stepWord, turns_eq_zero_of_isLeft ha hc, curlsWord_eq_nil e fun _ _ => rfl, List.append_nil]
  congr!

/-- Two neighbours that change places, possibly several times, with one of them nearer the viewer
whenever they are over one point, give one crossing or none. -/
theorem IsLevelWord.wordIsotopic_crossing {γ : ℝ → Level ι} {p q : ℝ}
    {w : List (Slice κ Coupon)} (hw : IsLevelWord e γ p q w) {A B : List ι} {i j : ι} {o : Bool}
    (hi : ContinuousOn (fun t => (γ t i).1.1) (Icc p q))
    (hj : ContinuousOn (fun t => (γ t j).1.1) (Icc p q))
    (hleft : ∀ t ∈ Icc p q, IsLeft e (γ t))
    (hlist : ∀ t ∈ Icc p q,
      listing (γ t) = A ++ i :: j :: B ∨ listing (γ t) = A ++ j :: i :: B)
    (ho : ∀ t ∈ Icc p q, (γ t i).1.1 = (γ t j).1.1 → decide ((γ t j).1.2 < (γ t i).1.2) = o)
    (hp : listing (γ p) = A ++ i :: j :: B) :
    (listing (γ q) = A ++ i :: j :: B →
      WordIsotopic ((A ++ i :: j :: B).map e) ((A ++ i :: j :: B).map e) w []) ∧
    (listing (γ q) = A ++ j :: i :: B →
      WordIsotopic ((A ++ i :: j :: B).map e) ((A ++ j :: i :: B).map e) w
        [⟨A.map e, .crossing (e i) (e j) o, B.map e⟩]) := by
  classical
  obtain ⟨n, t, ht₀, htn, ht, rfl⟩ := hw
  have hmem := mem_Icc_of_monotone_below ht₀ htn fun k hk => (ht k hk).1
  have hn : (A ++ i :: j :: B).Nodup := hp ▸ nodup_listing _
  have hij : i ≠ j := fun h => by simp [h, List.nodup_append] at hn
  set l₁ := A ++ i :: j :: B
  set l₂ := A ++ j :: i :: B
  have hne : l₁ ≠ l₂ := fun h => hij (List.cons.inj (List.append_cancel_left h)).1
  have hgen : ∀ o : Bool, IsPath (Coupon := Coupon) (l₁.map e)
      [⟨A.map e, .crossing (e i) (e j) o, B.map e⟩] (l₂.map e) := fun o => by
    simp [l₁, l₂, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  -- the points over one x keep their order in z during a small move in which they change places
  have hover : ∀ k < n, listing (γ (t k)) ≠ listing (γ (t (k + 1))) →
      decide ((γ (t k) j).1.2 < (γ (t k) i).1.2) = o ∧
      decide ((γ (t k) i).1.2 < (γ (t k) j).1.2) = !o := by
    intro k hk hne'
    obtain ⟨hle, c, hc, hclose⟩ := ht k hk
    have hsub : Icc (t k) (t (k + 1)) ⊆ Icc p q := fun s hs =>
      ⟨(hmem k hk.le).1.trans hs.1, hs.2.trans (hmem (k + 1) hk).2⟩
    obtain ⟨u, hu, v, hv, hu', hv'⟩ : ∃ u ∈ Icc (t k) (t (k + 1)), ∃ v ∈ Icc (t k) (t (k + 1)),
        leftOf (γ u) i j = true ∧ leftOf (γ v) j i = true := by
      have h₁ : ∀ s, listing (γ s) = l₁ → leftOf (γ s) i j = true := fun s h => by
        have h' := h ▸ pairwise_listing (γ s)
        simp only [l₁, List.pairwise_append, List.pairwise_cons] at h'
        exact h'.2.1.1 _ List.mem_cons_self
      have h₂ : ∀ s, listing (γ s) = l₂ → leftOf (γ s) j i = true := fun s h => by
        have h' := h ▸ pairwise_listing (γ s)
        simp only [l₂, List.pairwise_append, List.pairwise_cons] at h'
        exact h'.2.1.1 _ List.mem_cons_self
      have hl := left_mem_Icc.2 hle
      have hr := right_mem_Icc.2 hle
      rcases hlist _ (hmem k hk.le) with ha | ha <;>
        rcases hlist _ (hmem (k + 1) hk) with hb | hb
      · exact absurd (ha.trans hb.symm) hne'
      · exact ⟨_, hl, _, hr, h₁ _ ha, h₂ _ hb⟩
      · exact ⟨_, hr, _, hl, h₁ _ hb, h₂ _ ha⟩
      · exact absurd (ha.trans hb.symm) hne'
    obtain ⟨s, hs, hs0⟩ : ∃ s ∈ Icc (t k) (t (k + 1)), (γ s i).1.1 = (γ s j).1.1 := by
      obtain ⟨s, hs, h⟩ := isPreconnected_Icc.intermediate_value₂ hu hv (hi.mono hsub)
        (hj.mono hsub) (by rcases of_decide_eq_true hu' with h | h; exacts [h.le, h.1.le])
        (by rcases of_decide_eq_true hv' with h | h; exacts [h.le, h.1.le])
      exact ⟨s, hs, h⟩
    have key := fun w (hw : w ∈ Icc (t k) (t (k + 1))) =>
      (hclose u hu).lt_iff_lt (hclose v hv) (hclose w hw) hij hu' hv'
    obtain ⟨hz, h₁⟩ := key _ (left_mem_Icc.2 hle)
    have h₂ := (key s hs).2
    have hos := ho s (hsub hs) hs0
    rcases lt_or_gt_of_ne hz with h | h
    · have h' : (γ (t k) i).1.2 < (γ (t k) j).1.2 :=
        ((hclose v hv).lt_iff_lt (hclose u hu) (hclose _ (left_mem_Icc.2 hle)) hij.symm hv'
          hu').2.2 h
      rw [← hos]
      simp [h₁, h₂, h.not_gt, h']
    · rw [← hos]
      simp [h₁, h₂, h, (h₁.2 h).not_gt]
  -- the composite
  suffices key : ∀ k ≤ n, WordIsotopic (l₁.map e) ((listing (γ (t k))).map e) (chainWord e γ t k)
      (if listing (γ (t k)) = l₁ then [] else [⟨A.map e, .crossing (e i) (e j) o, B.map e⟩]) by
    have := key n le_rfl
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · rwa [htn, hq, if_pos rfl] at this
    · rwa [htn, hq, if_neg hne.symm] at this
  intro k hk
  induction k with
  | zero =>
    rw [ht₀, hp, if_pos rfl]
    exact WordIsotopic.refl rfl
  | succ k ih =>
    have ih := ih (by omega)
    rw [chainWord, stepWord_of_isLeft (hleft _ (hmem k (by omega))) (hleft _ (hmem (k + 1) hk))]
    rcases hlist _ (hmem k (by omega)) with ha | ha <;>
      rcases hlist _ (hmem (k + 1) hk) with hb | hb
    · rw [ha, if_pos rfl] at ih
      rw [ha, hb, if_pos rfl, layeredWord_self, List.append_nil]
      exact ih
    · rw [ha, if_pos rfl] at ih
      obtain ⟨ho₁, -⟩ := hover k (by omega) (by rw [ha, hb]; exact hne)
      rw [ha, hb, if_neg hne.symm, layeredWord_swap e _ hij, ho₁]
      simpa using ih.appendRight (hgen o)
    · rw [ha, if_neg hne.symm] at ih
      obtain ⟨-, ho₂⟩ := hover k (by omega) (by rw [ha, hb]; exact hne.symm)
      rw [ha, hb, if_pos rfl, layeredWord_swap e _ hij.symm, ho₂]
      have hback : IsPath (Coupon := Coupon) (l₂.map e)
          [⟨A.map e, .crossing (e j) (e i) !o, B.map e⟩] (l₁.map e) := by
        simp [l₁, l₂, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
      refine (ih.appendRight hback).trans ?_
      have h := (WordIsotopic.of_move (s := [e i, e j]) (t := [e i, e j])
        (Or.inl (Move.crossingPair (Coupon := Coupon) (e i) (e j) o))
        (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) rfl).whisker
        (A.map e) (B.map e)
      simpa [l₁, Slice.whisker] using h
    · rw [ha, if_neg hne.symm] at ih
      rw [ha, hb, if_neg hne.symm, layeredWord_self, List.append_nil]
      exact ih

end Canon.Skein.RibbonLevel
