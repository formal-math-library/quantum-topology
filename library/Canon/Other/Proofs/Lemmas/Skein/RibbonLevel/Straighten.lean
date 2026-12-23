import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.StraightSlab

/-!
# The ends of one segment passing in height

When in a family of layouts the two ends of a segment pass each other in height, where the
segment and its neighbours run almost in one direction, the two slabs in either order slide into
one another: at a flat model both are one straight strand among the others, with an extremum if
it turns back and a zigzag that cancels otherwise.

## Main results

* `Canon.Skein.RibbonLevel.Layout.IsFamily.eventually_isPairSlide_straighten`: near a meeting of
  the ends of a segment the two events slide in short windows.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

namespace Layout

variable {L₀ : Layout S} {u v : Fin S.numVertices} {h w x₀ μ : ℝ}
  {o : Level (L₀.Crossing h)} {G : ℝ → Layout S} {N : ℝ → ℝ → PairModel (L₀.Crossing h)}
  (H : S.IsMiddle u v) (hG : IsFamily G)
  (hT : ∀ s, IsStraightWindow L₀ (G s) u v h w (N s))
include H hG hT

/-- On an edge of a moving window the levels slide from the layouts to the flat model, where they
stand still. -/
theorem IsFamily.wordIsotopic_edgeWord_pairEdge (hN : Continuous fun x : ℝ × ℝ => N x.1 x.2)
    (F : ∀ s, IsFlatEnd L₀ u v h w (N s 1) x₀ μ o) {y : ℝ} (hy : y = h - w ∨ y = h + w) :
    WordIsotopic ((G 0).endsAt y) (levelEnds ((G 1).acrossEnd y) fun k => pairPlan u v h (N 1 1)
        ((G 1).height (.inl u)) ((G 1).height (.inl v)) k.1 y y)
      (edgeWord G (fun _ => y) ++ pairEdge (G 1) u v (N 1) y)
      (pairEdge (G 0) u v (N 0) y) := by
  classical
  have hmem : y ∈ Icc (h - w) (h + w) := by
    rcases hy with rfl | rfl <;> constructor <;> linarith [(hT 0).first_mem.1, (hT 0).first_mem.2]
  have hset := fun k s => (hT 0).across_iff (hT s) hy k
  let e : ∀ s, (G 0).Across y ≃ (G s).Across y := fun s =>
    Equiv.subtypeEquivRight fun k => hset k s
  have hk : ∀ (k : (G 0).Across y) s, (G s).dir k.1 1 ≠ 0 := fun k s =>
    dir_ne_zero_across (L := G s) (e s k)
  have ends : ∀ s (k : (G 0).Across y), (G s).segmentEnd k.1 = (G 0).segmentEnd k.1 := fun s k =>
    hG.segmentEnd_eq (hk k) s
  set P : ℝ × ℝ → Fin S.numSegments → (ℝ × ℝ) × (ℝ × ℝ) := fun x k =>
    pairPlan u v h (N x.1 x.2) ((G x.1).height (.inl u)) ((G x.1).height (.inl v)) k y y with hP
  have cases : ∀ i : (G 0).Across y, i.1 = S.segmentAt u true ∨ i.1 = S.segmentAt v false ∨
      ∃ j : L₀.Crossing h, i.1 = j.1 := fun i => by
    rcases (hT 0).across_cases H hmem i with e' | e' | e' | e'
    exacts [.inl e', absurd e' ((hT 0).ne_middle_of_edge H hy i), .inr (.inl e'),
      .inr (.inr ⟨⟨i.1, e'⟩, rfl⟩)]
  have cont : Continuous fun x (i : (G 0).Across y) => P x i.1 := continuous_pi fun i => by
    have ca : ∀ a, Continuous fun x : ℝ × ℝ => (G x.1).height a := fun a =>
      (hG.continuous_height a).comp continuous_fst
    rcases cases i with e' | e' | ⟨j, e'⟩ <;> rw [hP] <;> simp only [e']
    · simp only [pairPlan_first, Arm.line]
      exact continuous_iff_continuousAt.2 fun x => ContinuousAt.linePoint hN.fst.fst.continuousAt
        (ca _).continuousAt hN.fst.snd.fst.continuousAt
        (right_ne_zero_of_mul ((hT x.1).tight x.2).sign_armA.ne')
        hN.fst.snd.snd.fst.continuousAt hN.fst.snd.snd.snd.continuousAt continuousAt_const
        continuousAt_const
    · simp only [pairPlan_last H, Arm.line]
      exact continuous_iff_continuousAt.2 fun x => ContinuousAt.linePoint
        hN.snd.fst.fst.continuousAt (ca _).continuousAt hN.snd.fst.snd.fst.continuousAt
        (right_ne_zero_of_mul ((hT x.1).tight x.2).sign_armB.ne')
        hN.snd.fst.snd.snd.fst.continuousAt hN.snd.fst.snd.snd.snd.continuousAt
        continuousAt_const continuousAt_const
    · obtain ⟨h₁, h₂, h₃⟩ := (hT 0).crossing_ne j
      simp only [pairPlan_rest h₁ h₂ h₃, otherLine]
      have cj := (continuous_apply j).comp hN.snd.snd
      exact (cj.fst.fst.add (cj.snd.fst.const_smul (y - h))).prodMk
        (cj.fst.snd.add (cj.snd.snd.const_smul (y - h)))
  have lev : ∀ x : ℝ × ℝ, IsLevel fun i : (G 0).Across y => P x i.1 := fun x => by
    have hl := (hT x.1).isLevel_pairPlan H hy x.2
    exact ⟨fun i j hij => (e x.1).injective (hl.1 hij), fun i => hl.2 (e x.1 i)⟩
  -- at the flat model nothing turns or changes its order
  have left : ∀ s, IsLeft ((G 0).acrossEnd y) fun i => P (s, 1) i.1 := fun s i => by
    show bif ((G 0).segmentEnd i.1).2 then (P (s, 1) i.1).2.1 < 0 else 0 < (P (s, 1) i.1).2.1
    rw [← ends s i]
    rcases cases i with e' | e' | ⟨j, e'⟩ <;> simp only [hP, e']
    · have hz := (hT s).first_sign
      rw [mul_comm] at hz
      convert left_of_course (L := G s) hz (F s).pos using 2 <;>
        simp [pairPlan_first, (F s).eq, Arm.line, flatModel, linePoint_vertical,
          inv_mul_eq_div]
    · have hz := (hT s).last_sign
      rw [mul_comm] at hz
      convert left_of_course (L := G s) hz (F s).pos using 2 <;>
        simp [pairPlan_last H, (F s).eq, Arm.line, flatModel, linePoint_vertical,
          inv_mul_eq_div]
    · obtain ⟨h₁, h₂, h₃⟩ := (hT s).crossing_ne j
      rw [(hT s).segmentEnd_rest j, pairPlan_rest h₁ h₂ h₃]
      cases hb : (L₀.segmentEnd j.1).2 <;>
        simp [(F s).eq, flatModel, otherLine, (F s).frame_eq, drawnFrame, hb]
  have order : ∀ s s' (i j : (G 0).Across y), i ≠ j →
      (P (s, 1) i.1).1.1 ≠ (P (s, 1) j.1).1.1 ∧
        ((P (s, 1) i.1).1.1 < (P (s, 1) j.1).1.1 →
          (P (s', 1) i.1).1.1 < (P (s', 1) j.1).1.1) := by
    intro s s' i j hij
    obtain ⟨a₁, a₂, a₃⟩ := (hT s).flat_places H (F s) (x := y) hmem
    obtain ⟨b₁, b₂, b₃⟩ := (hT s').flat_places H (F s') (x := y) hmem
    rw [abs_lt] at a₁ a₂ b₁ b₂
    have hμ := (F s).pos
    have hij' : i.1 ≠ j.1 := Subtype.coe_ne_coe.2 hij
    rcases cases i with ei | ei | ⟨p, ei⟩ <;> rcases cases j with ej | ej | ⟨q, ej⟩ <;>
      simp only [hP, ei, ej] at *
    · exact absurd rfl hij'
    · exact ⟨fun h' => by linarith, fun _ => by linarith⟩
    · rcases lt_abs.1 ((F s).far q) with k | k <;> rw [a₃, b₃] <;>
        exact ⟨fun h' => by linarith, fun h' => by linarith⟩
    · exact ⟨fun h' => by linarith, fun h' => by linarith⟩
    · exact absurd rfl hij'
    · rcases lt_abs.1 ((F s).far q) with k | k <;> rw [a₃, b₃] <;>
        exact ⟨fun h' => by linarith, fun h' => by linarith⟩
    · rcases lt_abs.1 ((F s).far p) with k | k <;> rw [a₃, b₃] <;>
        exact ⟨fun h' => by linarith, fun h' => by linarith⟩
    · rcases lt_abs.1 ((F s).far p) with k | k <;> rw [a₃, b₃] <;>
        exact ⟨fun h' => by linarith, fun h' => by linarith⟩
    · rw [a₃, a₃, b₃, b₃]
      exact ⟨(F s).x_injective.ne fun h' => hij' (congrArg Subtype.val h'), id⟩
  have still := Cluster.wordIsotopic_nil_of_x (Coupon := Coupon) (e := (G 0).acrossEnd y)
    (γ := fun s i => P (s, 1) i.1) (r := 0) zero_le_one
    (cont.comp (continuous_id.prodMk (continuous_const (y := (1 : ℝ))))).continuousOn
    (fun s _ => lev (s, 1)) (fun s _ => left s)
    (fun s _ i j hij => (order 0 s i j fun e' => hij.ne (by rw [e'])).2 hij)
    fun i j hij => by_contra fun hne => (order 0 0 i j hne).1 hij
  have i₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have at₀ : ∀ s (i : (G 0).Across y), P (s, 0) i.1 = (G s).levelPoint i.1 y y := fun s i => by
    simp only [hP]
    rw [show i.1 = (e s i).1 from rfl, (hT s).pairPlan_zero H hmem (e s i)]
  have bottom : (fun s (i : (G 0).Across y) => P (s, 0) i.1) =
      fun s i => (G s).levelPoint i.1 y y := funext fun s => funext (at₀ s)
  have c : ∀ s, Continuous fun r (i : (G 0).Across y) => P (s, r) i.1 := fun s =>
    cont.comp (continuous_const.prodMk continuous_id)
  have sq := wordIsotopic_square (Coupon := Coupon) (e := (G 0).acrossEnd y)
    (H := fun x (i : (G 0).Across y) => P x i.1) zero_le_one zero_le_one cont.continuousOn
    (fun x _ => lev x)
    (isLevelWord_levelWord zero_le_one
      (cont.comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))).continuousOn
      fun s _ => lev (s, 0))
    (isLevelWord_levelWord zero_le_one (c 1).continuousOn fun r _ => lev (1, r))
    (isLevelWord_levelWord zero_le_one (c 0).continuousOn fun r _ => lev (0, r))
    (isLevelWord_levelWord zero_le_one
      (cont.comp (continuous_id.prodMk (continuous_const (y := (1 : ℝ))))).continuousOn
      fun s _ => lev (s, 1))
  -- the side at the second time with its own names
  have c' : Continuous fun r (i : (G 1).Across y) => P (1, r) i.1 := by
    refine continuous_pi fun i => ?_
    obtain ⟨j, rfl⟩ := (e 1).surjective i
    exact (continuous_apply j).comp (c 1)
  have top := wordIsotopic_levelWord_relabel (Coupon := Coupon) ((G 1).acrossEnd y) (e 1)
    (γ := fun r (i : (G 1).Across y) => P (1, r) i.1) zero_le_one c'.continuousOn
    fun r _ => (hT 1).isLevel_pairPlan H hy r
  have he : (fun i => (G 1).acrossEnd y (e 1 i)) = (G 0).acrossEnd y := funext (ends 1)
  rw [he] at top
  have E₀ : levelEnds ((G 0).acrossEnd y) (fun i : (G 0).Across y => P (0, 0) i.1) =
      (G 0).endsAt y := congrArg (levelEnds _) (funext (at₀ 0))
  have E₁ : ∀ r, levelEnds ((G 0).acrossEnd y) (fun i : (G 0).Across y => P (1, r) i.1) =
      levelEnds ((G 1).acrossEnd y) fun i : (G 1).Across y => P (1, r) i.1 := fun r => by
    rw [← levelEnds_comp ((G 1).acrossEnd y) (e 1) ((hT 1).isLevel_pairPlan H hy r), he]
    rfl
  simp only [bottom] at sq
  have hpath : IsPath ((G 0).endsAt y) (edgeWord G fun _ => y)
      (levelEnds ((G 0).acrossEnd y) fun i : (G 0).Across y => P (1, 0) i.1) := by
    have := isPath_levelWord (Coupon := Coupon) (e := (G 0).acrossEnd y)
      (γ := fun s (i : (G 0).Across y) => P (s, 0) i.1) zero_le_one
      (cont.comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))).continuousOn
      fun s _ => lev (s, 0)
    rw [E₀, bottom] at this
    exact this
  have h₁ : WordIsotopic ((G 0).endsAt y)
      (levelEnds ((G 1).acrossEnd y) fun i : (G 1).Across y => P (1, 1) i.1)
      (edgeWord G (fun _ => y) ++ pairEdge (G 1) u v (N 1) y)
      (edgeWord G (fun _ => y) ++
        levelWord ((G 0).acrossEnd y) (fun r i => P (1, r) i.1) 0 1) := by
    refine WordIsotopic.appendLeft hpath ?_
    rw [E₁ 0]
    exact top.symm
  have hside := isPath_levelWord (Coupon := Coupon) (e := (G 0).acrossEnd y)
    (γ := fun r (i : (G 0).Across y) => P (0, r) i.1) zero_le_one (c 0).continuousOn
    fun r _ => lev (0, r)
  rw [E₀] at sq hside
  have h₂ := still.appendLeft hside
  rw [E₁ 1] at sq h₂
  simp only [List.append_nil] at h₂
  exact h₁.trans (sq.trans h₂)

/-- In a moving window the two vertices slide to the other order. -/
theorem IsFamily.wordIsotopic_pairWord_straighten (hN : Continuous fun x : ℝ × ℝ => N x.1 x.2)
    (F : ∀ s, IsFlatEnd L₀ u v h w (N s 1) x₀ μ o) {a b : Fin S.numVertices}
    (hab : (a = u ∧ b = v) ∨ (a = v ∧ b = u))
    (h₀ : (G 0).height (.inl a) < (G 0).height (.inl b))
    (h₁ : (G 1).height (.inl b) < (G 1).height (.inl a)) :
    WordIsotopic ((G 0).endsAt (h - w)) ((G 1).endsAt (h + w))
      ((G 0).pairWord (.inl a) (.inl b) (h - w) (h + w) ++ edgeWord G fun _ => h + w)
      (edgeWord G (fun _ => h - w) ++ (G 1).pairWord (.inl b) (.inl a) (h - w) (h + w)) := by
  have W₀ := (hT 0).wordIsotopic_pairWord H (F 0) hab h₀
  have W₁ := (hT 1).wordIsotopic_pairWord H (F 1) (by tauto) h₁
  have Eq := hG.wordIsotopic_edgeWord_pairEdge H hT hN F (y := h + w) (.inr rfl)
  have Ep := hG.wordIsotopic_edgeWord_pairEdge H hT hN F (y := h - w) (.inl rfl)
  obtain ⟨x, hU₀, hx⟩ := isPath_append_iff.1 W₀.isPath_left
  obtain ⟨x', hE, hE'⟩ := isPath_append_iff.1 Eq.isPath_left
  obtain ⟨z, hB, hW⟩ := isPath_append_iff.1 W₁.isPath_right
  obtain ⟨z', hF, hF'⟩ := isPath_append_iff.1 Ep.isPath_left
  have mid : x = (G 0).endsAt (h + w) := by
    have m₀ : ((G 0).height (.inl a) + (G 0).height (.inl b)) / 2 < 1 := by
      linarith [((hT 0).admissible.height_mem (.inl a)).2,
        ((hT 0).admissible.height_mem (.inl b)).2]
    have e : ((G 0).height (.inl u) + (G 0).height (.inl v)) / 2 =
        ((G 0).height (.inl a) + (G 0).height (.inl b)) / 2 := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
    have sa := ((hT 0).isSlab hab).1 h₀
    have sb := ((hT 0).isSlab (a := b) (b := a) (by tauto)).2 h₀
    rw [e] at sa sb
    exact hU₀.tgt_unique (((hT 0).admissible.isPath_slabWord sa m₀).append
      ((hT 0).admissible.isPath_slabWord sb (hT 0).lt_one))
  subst mid
  have mid₁ : x' = (G 1).endsAt (h + w) := by
    have hp := hG.isPath_edgeWord (fun s => (hT s).admissible) (p := fun _ => h + w)
      continuous_const (fun k s => (hT 0).across_iff (hT s) (.inr rfl) k)
      fun s => (hT s).height_ne_edge (.inr rfl)
    exact hE.tgt_unique hp
  have mid₂ : z' = (G 1).endsAt (h - w) := by
    have hp := hG.isPath_edgeWord (fun s => (hT s).admissible) (p := fun _ => h - w)
      continuous_const (fun k s => (hT 0).across_iff (hT s) (.inl rfl) k)
      fun s => (hT s).height_ne_edge (.inl rfl)
    exact hF.tgt_unique hp
  subst mid₁ mid₂
  have hne₁ : (G 1).height (.inl u) ≠ (G 1).height (.inl v) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h₁.ne', h₁.ne]
  obtain ⟨m, hU₁, hT₁⟩ := isPath_append_iff.1 W₁.isPath_left
  have hm : m = (G 1).endsAt (h + w) := by
    have hl := isPath_levelWord (Coupon := Coupon) (e := (G 1).acrossEnd (h + w))
      (γ := fun r (k : (G 1).Across (h + w)) => pairPlan u v h (N 1 r)
        ((G 1).height (.inl u)) ((G 1).height (.inl v)) k.1 (h + w) (h + w)) zero_le_one
      (continuous_pi fun k : (G 1).Across (h + w) =>
        ((hT 1).continuous_pairPlan H hne₁ k.1).comp
        (continuous_id.prodMk (continuous_const (y := (h + w, h + w))))).continuousOn
      fun r _ => (hT 1).isLevel_pairPlan H (.inr rfl) r
    have e : (fun k : (G 1).Across (h + w) => pairPlan u v h (N 1 0) ((G 1).height (.inl u))
        ((G 1).height (.inl v)) k.1 (h + w) (h + w)) = (G 1).acrossLevel (h + w) :=
      funext fun k => congrFun (congrFun ((hT 1).pairPlan_zero H
        ⟨by linarith [(hT 1).first_mem.1, (hT 1).first_mem.2], le_rfl⟩ k) (h + w)) (h + w)
    rw [e] at hl
    have m₁ : ((G 1).height (.inl b) + (G 1).height (.inl a)) / 2 < 1 := by
      linarith [((hT 1).admissible.height_mem (.inl a)).2,
        ((hT 1).admissible.height_mem (.inl b)).2]
    have e' : ((G 1).height (.inl u) + (G 1).height (.inl v)) / 2 =
        ((G 1).height (.inl b) + (G 1).height (.inl a)) / 2 := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
    have sb := ((hT 1).isSlab (a := b) (b := a) (by tauto)).1 h₁
    have sa := ((hT 1).isSlab hab).2 h₁
    rw [e'] at sa sb
    exact hU₁.tgt_unique (((hT 1).admissible.isPath_slabWord sb m₁).append
      ((hT 1).admissible.isPath_slabWord sa (hT 1).lt_one))
  subst hm
  -- both sides followed by the levels at the top
  rw [hx.tgt_unique Eq.isPath_right] at W₀
  rw [hB.tgt_unique hF'] at hW
  have k₁ := (Eq.appendLeft hU₀).trans W₀
  have k₂ := Ep.appendRight hW
  have k₃ := W₁.appendLeft hF
  simp only [List.append_assoc] at k₁ k₂ k₃
  have key := k₁.trans (k₂.symm.trans k₃.symm)
  -- the levels at the top are taken back
  have hcT : Continuous fun r (k : (G 1).Across (h + w)) => pairPlan u v h (N 1 r)
      ((G 1).height (.inl u)) ((G 1).height (.inl v)) k.1 (h + w) (h + w) :=
    continuous_pi fun k => ((hT 1).continuous_pairPlan H hne₁ k.1).comp
      (continuous_id.prodMk (continuous_const (y := (h + w, h + w))))
  have hlT := fun r (_ : r ∈ Icc (0 : ℝ) 1) => (hT 1).isLevel_pairPlan H (.inr rfl) r
  set γ := fun r (k : (G 1).Across (h + w)) => pairPlan u v h (N 1 r)
      ((G 1).height (.inl u)) ((G 1).height (.inl v)) k.1 (h + w) (h + w) with hγ
  have hr : Continuous fun s => γ (1 - s) := hcT.comp (continuous_const.sub continuous_id)
  have back := wordIsotopic_levelWord_reverse_append (Coupon := Coupon)
    ((G 1).acrossEnd (h + w)) (γ := fun s => γ (1 - s)) zero_le_one hr.continuousOn
    fun s hs => hlT (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  simp only [zero_add, sub_self, show ∀ s : ℝ, 1 - (1 - s) = s from
    fun s => sub_sub_cancel 1 s] at back
  have e0 : levelEnds ((G 1).acrossEnd (h + w)) (γ 0) = (G 1).endsAt (h + w) := by
    rw [endsAt]
    exact congrArg _ (funext fun k => congrFun (congrFun ((hT 1).pairPlan_zero H
      ⟨by linarith [(hT 1).first_mem.1, (hT 1).first_mem.2], le_rfl⟩ k) (h + w)) (h + w))
  rw [e0] at back
  have back' : WordIsotopic ((G 1).endsAt (h + w)) ((G 1).endsAt (h + w))
      (pairEdge (G 1) u v (N 1) (h + w) ++
        levelWord ((G 1).acrossEnd (h + w)) (fun s => γ (1 - s)) 0 1) [] := back
  have pT : IsPath (levelEnds ((G 1).acrossEnd (h + w)) (γ 1))
      (levelWord (Coupon := Coupon) ((G 1).acrossEnd (h + w)) (fun s => γ (1 - s)) 0 1)
      ((G 1).endsAt (h + w)) := by
    have := isPath_levelWord (Coupon := Coupon) (e := (G 1).acrossEnd (h + w))
      (γ := fun s => γ (1 - s)) zero_le_one hr.continuousOn
      fun s hs => hlT (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simpa [e0] using this
  have l := back'.appendLeft (hU₀.append hE)
  have r := back'.appendLeft (hF.append hU₁)
  have km := key.appendRight pT
  simp only [List.append_assoc, List.append_nil] at l r km
  exact l.symm.trans (km.trans r)

omit H hG hT in
/-- When in a family the ends of a segment pass in height with the segment and its neighbours
almost aligned, the two slide in short windows. -/
theorem IsFamily.eventually_isPairSlide_straighten {L : ℝ → Layout S} (hF : IsFamily L)
    (hL : ∀ t, (L t).IsAdmissible) {u v : Fin S.numVertices} {k : Fin S.numSegments} {b : Bool}
    (hu : S.node k b = .inl u) (hv : S.node k (!b) = .inl v) {τ : ℝ} (hfine : (L τ).IsFine)
    (hm : (L τ).IsMeeting (.inl u) (.inl v)) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ᶠ x in 𝓝 (τ, τ),
      (L x.1).height (.inl u) < (L x.1).height (.inl v) →
      (L x.2).height (.inl v) < (L x.2).height (.inl u) →
        IsPairSlide L (.inl u) (.inl v) x.1 x.2 ((L τ).height (.inl u) - w)
          ((L τ).height (.inl u) + w) := by
  suffices main : ∀ {a c : Fin S.numVertices}, S.segmentAt c true = S.segmentAt a false →
      (L τ).IsMeeting (.inl a) (.inl c) →
      ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ᶠ x in 𝓝 (τ, τ), ∀ {p q : Fin S.numVertices},
        (p = a ∧ q = c) ∨ (p = c ∧ q = a) →
        (L x.1).height (.inl p) < (L x.1).height (.inl q) →
        (L x.2).height (.inl q) < (L x.2).height (.inl p) →
          IsPairSlide L (.inl p) (.inl q) x.1 x.2 ((L τ).height (.inl a) - w)
            ((L τ).height (.inl a) + w) by
    cases b
    · have hk : S.segmentAt v true = S.segmentAt u false := by
        rw [S.node_eq_inl_iff] at hu hv
        exact hv.trans hu.symm
      filter_upwards [main hk hm] with w hw
      filter_upwards [hw] with x hx using hx (.inl ⟨rfl, rfl⟩)
    · have hk : S.segmentAt u true = S.segmentAt v false := by
        rw [S.node_eq_inl_iff] at hu hv
        exact hu.trans hv.symm
      have hm' : (L τ).IsMeeting (.inl v) (.inl u) :=
        ⟨hm.ne.symm, hm.height_eq.symm, fun c d e => (hm.eq_or_mem c d e).imp_right fun h' =>
          ⟨h'.1.symm, h'.2.symm⟩⟩
      filter_upwards [main hk hm'] with w hw
      filter_upwards [hw] with x hx h₀ h₁
      rw [hm.height_eq]
      exact hx (.inr ⟨rfl, rfl⟩) h₀ h₁
  intro a c hk hm
  obtain ⟨H, M, x₀, μ, o, hμ, hinj, ho, hflat, hw⟩ := hF.exists_straightWindow hL hfine hk hm
  filter_upwards [hw] with w ⟨w₁, w₂, hnear⟩
  obtain ⟨ε, hε, near⟩ := Metric.eventually_nhds_iff.1 hnear
  filter_upwards [Metric.ball_mem_nhds (τ, τ) hε] with x hx p q hpq h₀ h₁
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hx
  let θ : ℝ → ℝ := fun s => x.1 + max 0 (min s 1) * (x.2 - x.1)
  have hθ : ∀ s, dist (θ s) τ < ε := fun s => by
    have l₀ : 0 ≤ max 0 (min s 1) := le_max_left _ _
    have l₁ : max 0 (min s 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
    rw [Real.dist_eq, abs_lt]
    simp only [θ]
    constructor <;> rcases le_total x.1 x.2 with e | e <;> nlinarith [hx.1.1, hx.1.2]
  have hθc : Continuous θ := by fun_prop
  have hN : Continuous fun z : ℝ × ℝ => M (θ z.1) z.2 := continuous_iff_continuousAt.2 fun z =>
    ((near (hθ z.1)).2 z.2).comp (f := fun z : ℝ × ℝ => (θ z.1, z.2))
      ((hθc.comp continuous_fst).prodMk continuous_snd).continuousAt
  have F : ∀ s, IsFlatEnd (L τ) a c ((L τ).height (.inl a)) w (M (θ s) 1) x₀ μ o := fun s =>
    ⟨hμ, hinj, fun i => (ho i).2.1, fun i => (ho i).2.2, hflat _, w₁, w₂⟩
  have slide := (hF.between (t₀ := x.1) (t₁ := x.2)).wordIsotopic_pairWord_straighten
    (N := fun s => M (θ s)) H (fun s => (near (hθ s)).1) hN F hpq (by simpa using h₀)
    (by simpa using h₁)
  simpa [IsPairSlide] using slide

end Layout

end Canon.Skein.RibbonLevel

end
