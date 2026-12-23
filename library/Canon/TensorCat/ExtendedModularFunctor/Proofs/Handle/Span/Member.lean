/-
A reversed handle followed by a handle on the space of both halves.
-/
import Canon.DGGPR.Proofs.Spanning.Neck.SeamFigure
import Canon.Lemmas.Bordism.CarriedLagrangian
import Canon.Lemmas.DGGPR.LawsHold
import Canon.Lemmas.DGGPR.Universal.Category
import Canon.Lemmas.LinearAlgebra.MaslovCocycle
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.CohandleSquare
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Decorate
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.MemberFigures
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Square

/-!
# A reversed handle followed by a handle is the loop with two coupons

On a handle space read backwards a reversed handle and on the space a handle: their composite is
carried by the gluing of the two spaces, with weight zero, and its graph is the lines of the
circles which stay and the loop with the two coupons one above the other in the long column.

## Main results

* `BordismPresentation.ModularFunctor.IsHandleMap.exists_loopMember`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter Function Manifold

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- Three unions of three sets, sorted by their places. -/
private theorem union_nine {α : Type*} (a b c d e f g h i : Set α) :
    a ∪ (b ∪ c) ∪ (d ∪ (e ∪ f)) ∪ (g ∪ (h ∪ i)) = a ∪ d ∪ g ∪ (b ∪ e ∪ h ∪ (c ∪ f ∪ i)) := by
  ext z
  simp only [mem_union]
  tauto

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T} {X : SmoothModel S}
  {Y : SmoothModel T} {B : BordismB X.surface Y.surface} {Z : BordismB Y.surface Y.surface}
  {j₁ : (BordismB.reverse B).carrier → Z.carrier} {j₂ : B.carrier → Z.carrier}
  {q : X.surface.carrier × ℝ → B.carrier}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The seam is differentiable in the coordinates of the circles. -/
theorem mdifferentiableAt_seamCoord (hg : IsGluing (BordismB.reverse B) B Z j₁ j₂) (i : S.index) :
    MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1))
      (fun p => bicollar (BordismB.reverse B) B j₁ j₂ (p.2, X.disc i p.1)) (0, 0) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2))
      (fun p : ℂ × ℝ => (p.2, X.disc i p.1)) ((0 : ℂ), (0 : ℝ)) :=
    differentiableAt_snd.mdifferentiableAt.prodMk
      (MDifferentiableAt.comp (g := X.disc i) (f := Prod.fst) ((0 : ℂ), (0 : ℝ))
        ((X.isLocalDiffeomorphAt_disc i
          (mem_ball_self (by norm_num) : (0 : ℂ) ∈ _)).mdifferentiableAt (by simp))
        differentiableAt_fst.mdifferentiableAt)
  exact ((hg.contMDiff_bicollar _).mdifferentiableAt (by simp)).comp ((0 : ℂ), (0 : ℝ)) h1

variable (hg : IsGluing (BordismB.reverse B) B Z j₁ j₂) (hq : IsHandleMap G X Y B q (1 / 4))

include hg hq

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The seam in the coordinates of the lines and of the loop. -/
theorem IsHandleMap.rod_seam (V : C) :
    (∀ j, rod (fun p => bicollar (BordismB.reverse B) B j₁ j₂ (p.2, X.disc (G.keep j) p.1)) {0} V =
        rod (keepLine X G q j₁ j₂ j) {0} V) ∧
      rod (fun p => bicollar (BordismB.reverse B) B j₁ j₂ (p.2, X.disc a p.1)) {0} V =
        rod (loopLine X a b q j₁ j₂) {0} V ∧
      rod (fun p => bicollar (BordismB.reverse B) B j₁ j₂ (p.2, X.disc b p.1)) {0} V =
        rod (fun p => loopLine X a b q j₁ j₂ (seamReflection p.1, 2 - p.2)) {0} V := by
  have hd := mdifferentiableAt_seamCoord (X := X) hg
  have hk : ∀ t ∈ ({0} : Set ℝ), ∃ k > (0 : ℝ), HasDerivAt id k t := fun t _ =>
    ⟨1, one_pos, hasDerivAt_id t⟩
  have hnhd : ∀ {δ : ℝ}, 0 < δ →
      ball (0 : ℂ) (1 / 4) ×ˢ Ioo (-δ) δ ∈ 𝓝 ((0 : ℂ), (0 : ℝ)) := fun hδ =>
    (isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨mem_ball_self (by norm_num), neg_lt_zero.2 hδ, hδ⟩
  refine ⟨fun j => ?_, ?_, ?_⟩
  · obtain ⟨δ, hδ, hin⟩ := hq.eq_inCollar
    refine (rod_comp (I := ({0} : Set ℝ)) (Γ' := keepLine X G q j₁ j₂ j) (φ := id)
      (fun t ht => (show t = 0 from ht) ▸ hd _)
      (fun t ht => (hq.regular_keepLine hg j ⟨mem_ball_self (by norm_num),
        show t ∈ Ioo (-1 : ℝ) 1 from (show t = 0 from ht) ▸
          ⟨by norm_num, by norm_num⟩⟩).mdifferentiableAt (n := ∞) (by simp))
      hk (fun t ht => ?_)).trans (by rw [image_id])
    obtain rfl : t = 0 := ht
    filter_upwards [hnhd hδ] with p hp
    rcases lt_or_ge p.2 0 with hn | hn
    · rw [IsGluing.bicollar_of_nonpos hn.le]
      show j₁ (B.inCollar (halfLineMk (-p.2), X.disc (G.keep j) p.1)) =
        keepLine X G q j₁ j₂ j (p.1, p.2)
      rw [keepLine_of_nonpos j p.1 hn.le,
        hin _ p.1 hp.1 (-p.2) ⟨by linarith, by linarith [hp.2.1]⟩]
    · rw [hg.bicollar_of_nonneg hn]
      show j₂ (B.inCollar (halfLineMk p.2, X.disc (G.keep j) p.1)) =
        keepLine X G q j₁ j₂ j (p.1, p.2)
      rw [hq.keepLine_of_nonneg hg j p.1 hn, hin _ p.1 hp.1 p.2 ⟨hn, hp.2.2⟩]
  · obtain ⟨δ, hδ, e⟩ := hq.loopLine_near_zero hg
    refine (rod_comp (I := ({0} : Set ℝ)) (Γ' := loopLine X a b q j₁ j₂) (φ := id)
      (fun t ht => (show t = 0 from ht) ▸ hd _)
      (fun t _ => (hq.mdifferentiableAt_lines hg 0 t).1) hk (fun t ht => ?_)).trans
      (by rw [image_id])
    obtain rfl : t = 0 := ht
    filter_upwards [hnhd hδ] with p hp
    exact (e p.1 hp.1 p.2 hp.2).symm
  · obtain ⟨δ, hδ, e⟩ := hq.loopLine_near_two hg
    refine (rod_comp (I := ({0} : Set ℝ))
      (Γ' := fun p => loopLine X a b q j₁ j₂ (seamReflection p.1, 2 - p.2))
      (φ := id) (fun t ht => (show t = 0 from ht) ▸ hd _)
      (fun t _ => (hq.mdifferentiableAt_lines hg 2 t).2) hk (fun t ht => ?_)).trans
      (by rw [image_id])
    obtain rfl : t = 0 := ht
    filter_upwards [hnhd hδ] with p hp
    show _ = loopLine X a b q j₁ j₂ (seamReflection p.1, 2 - id p.2)
    rw [id, e _ (by simpa [norm_seamReflection] using hp.1) _
        ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩, sub_sub_cancel,
      show seamReflection (seamReflection p.1) = p.1 by simp [seamReflection]]

/-- **A reversed handle followed by a handle**: the loop with the two coupons on it. -/
theorem IsHandleMap.exists_loopMember [Limits.HasZeroMorphisms C] (lS : S.index → C)
    (l : T.index → C) (hl : ∀ j, lS (G.keep j) = l j) (f : lS a ⟶ (lS b)ᘁ)
    (g : (lS b)ᘁ ⟶ lS a) :
    ∃ (W : DecoratedCobordism (X.decorate lS) (Y.decorate l))
      (W' : DecoratedCobordism (Y.decorate l) (X.decorate lS))
      (hW : W.IsAdmissible) (hW' : W'.IsAdmissible)
      (K : CobordismGraph (S := Y.decorate l) (S' := Y.decorate l) Z)
      (hM : (⟨Z, K, 0⟩ : DecoratedCobordism (Y.decorate l) (Y.decorate l)).IsAdmissible),
      IsHandle G X Y (RibbonDiagramB.coupon (.of (lS a, true)) (.of (lS b, false)) f) W ∧
      IsCohandle G X Y (RibbonDiagramB.coupon (.of (lS b, false)) (.of (lS a, true)) g) W' ∧
      Cob.homMk (S := (⟨Y.decorate l⟩ : Cob (cobordismLaws C))) (T := ⟨X.decorate lS⟩) W' hW' ≫
          Cob.homMk (S := (⟨X.decorate lS⟩ : Cob (cobordismLaws C))) (T := ⟨Y.decorate l⟩) W hW =
        Cob.homMk (S := (⟨Y.decorate l⟩ : Cob (cobordismLaws C))) (T := ⟨Y.decorate l⟩)
          ⟨Z, K, 0⟩ hM ∧
      K.figure = keepFigure X G q j₁ j₂ l ⊔
        (rod (loopLine X a b q j₁ j₂) (outsideHeights 0) (lS a), ∅) ⊔
        Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ longPlace)
          (columnFigure ((RibbonDiagramB.coupon (.of (lS a, true)) (.of (lS b, false)) f).comp
            (RibbonDiagramB.coupon (.of (lS b, false)) (.of (lS a, true)) g))) := by
  obtain ⟨P, hP⟩ := hq.exists_handleGraph lS l hl f
  obtain ⟨P', hP'⟩ := hq.exists_cohandleGraph lS l hl g
  let W : DecoratedCobordism (X.decorate lS) (Y.decorate l) := ⟨B, P, 0⟩
  let W' : DecoratedCobordism (Y.decorate l) (X.decorate lS) := ⟨BordismB.reverse B, P', 0⟩
  have hWh : IsHandle G X Y (RibbonDiagramB.coupon (.of (lS a, true)) (.of (lS b, false)) f) W :=
    ⟨rfl, rfl, hl, rfl, q, hq, hP⟩
  have hWc : IsCohandle G X Y
      (RibbonDiagramB.coupon (.of (lS b, false)) (.of (lS a, true)) g) W' :=
    ⟨rfl, rfl, hl, rfl, q,
      ⟨hq.radius_pos, hq.radius_le, hq.continuousOn, hq.surjOn, hq.eq_iff, hq.bottom, hq.top_body,
        hq.top_disc, hq.eq_inCollar, hq.eq_outCollar, hq.regular_keep, hq.regular_arc⟩, hP'⟩
  have hW := hWh.isAdmissible
  have hW' : W'.IsAdmissible := hWc.isAdmissible
  obtain ⟨A⟩ := Gluing.exists_seams hg W'.graph W.graph
  -- the weight
  obtain ⟨β, hβ, hLX⟩ := (X.decorate lS).isLagrangian
  obtain ⟨βY, hβY, hLY⟩ := (Y.decorate l).isLagrangian
  have hA := B.isLagrangianB_pullLagrangian hβ hβY hLY
  have : FiniteDimensional ℝ
      (AlgebraicTopology.singularCohomologyB ℝ (X.decorate lS).surface.carrier ℝ 1) :=
    AlgebraicTopology.singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  have hμ : β.maslovIndexB (B.pullLagrangian (Y.decorate l).lagrangian)
      (X.decorate lS).lagrangian (B.pullLagrangian (Y.decorate l).lagrangian) = 0 :=
    (LinearMap.BilinForm.maslovIndexB_rotate hβ.isAlt hA hLX hA).symm.trans
      (LinearMap.BilinForm.maslovIndexB_self_right_of_isotropic _ _ hA.1)
  have hglue : W'.IsGluing W ⟨Z, A.graph hg, 0⟩ := by
    refine ⟨j₁, j₂, hg, A.support_graph hg, A.figure_graph_fst hg, A.figure_graph_snd hg,
      β, hβ, ?_⟩
    exact ((congrArg (fun m : ℤ => 0 + 0 - m) hμ).trans (by ring)).symm
  refine ⟨W, W', hW, hW', A.graph hg, hglue.isAdmissible hW' hW, hWh, hWc,
    Cob.homMk_comp hW' hW _ hglue, ?_⟩
  -- the figure
  have hr : (BordismFigure.map j₂ W.graph.figure : BordismFigure C Z.carrier) = _ :=
    (congrArg (BordismFigure.map j₂) hP).trans (hq.map_handleFigure_right hg lS f)
  have hl' : (BordismFigure.map (X := B.carrier) j₁ W'.graph.figure :
      BordismFigure C Z.carrier) = _ :=
    (congrArg (BordismFigure.map (X := B.carrier) j₁) hP').trans
      (hq.map_cohandleFigure_left hg lS g)
  have hseam : {z ∈ (A.graph hg).figure.1 | z.1 ∈ range (j₁ ∘ W'.toBordismB.outEnd)} =
      (⋃ j, rod (keepLine X G q j₁ j₂ j) {0} (lS (G.keep j))) ∪
        (rod (loopLine X a b q j₁ j₂) {0} (lS a) ∪
          pushPoint (loopLine X a b q j₁ j₂ ∘ strandPlace) '' axisPoints (lS b, false) {2}) := by
    refine (DecoratedCobordism.figure_seam hg _ (A.support_graph hg)
      (A.figure_graph_fst hg)).trans ((ribbonsOver_marks X _ lS 0
      (mdifferentiableAt_seamCoord hg)).trans ?_)
    have h : range G.keep ∪ {a, b} = univ := by rw [G.range_keep, compl_union_self]
    rw [← biUnion_univ, ← h, biUnion_union, biUnion_range, biUnion_insert, biUnion_singleton]
    refine congrArg₂ (· ∪ ·) (iUnion_congr fun j => (hq.rod_seam hg _).1 j) ?_
    refine congrArg₂ (· ∪ ·) (hq.rod_seam hg _).2.1 ?_
    refine (hq.rod_seam hg _).2.2.trans ((hq.rod_turned_eq_strand hg 2 {0} _).trans ?_)
    rw [image_singleton, sub_zero]
  erw [columnFigure_comp_coupons]
  refine Prod.ext ?_ ?_
  · have hsep : (A.graph hg).figure.1 =
        {z ∈ (A.graph hg).figure.1 | z.1 ∉ range (j₁ ∘ W'.toBordismB.outEnd)} ∪
          {z ∈ (A.graph hg).figure.1 | z.1 ∈ range (j₁ ∘ W'.toBordismB.outEnd)} := by
      ext z
      simp only [mem_union, mem_ofPred_eq]
      tauto
    refine (hsep.trans (congrArg₂ (· ∪ ·) (A.figure_graph_fst hg) hseam)).trans ?_
    erw [hr, hl']
    show _ = (⋃ j, rod (keepLine X G q j₁ j₂ j) (Ioo (-1) 1) (l j)) ∪
      rod (loopLine X a b q j₁ j₂) (outsideHeights 0) (lS a) ∪
      pushPoint _ '' (axisPoints _ _ ∪ axisPoints _ _)
    simp only [← hl]
    rw [image_union]
    have hlong : longPlace = loopCoord ∘ columnShape 0 (1 / 16) (1 / 16) (1 / 2) longHeight := rfl
    have hV : pushPoint (loopLine X a b q j₁ j₂ ∘ longPlace) ''
        axisPoints (lS a, true) (Ioc (-1) (1 / 6) ∪ Ico (5 / 6) 2) =
        rod (loopLine X a b q j₁ j₂)
          (longHeight '' (Ioc (-1) (1 / 6) ∪ Ico (5 / 6) 2)) (lS a) := by
      rw [← shiftedPlace_zero, hq.image_axisPoints_shiftedPlace hg]
      simp
    have hV' : pushPoint (loopLine X a b q j₁ j₂ ∘ longPlace) ''
        axisPoints (lS b, false) (Icc (1 / 3) (2 / 3)) =
        pushPoint (loopLine X a b q j₁ j₂ ∘ strandPlace) ''
          axisPoints (lS b, false) (longHeight '' Icc (1 / 3) (2 / 3)) := by
      rw [hlong]
      exact hq.image_axisPoints_loop hg (contDiff_longHeight.differentiable (by simp))
        (fun t _ => exists_hasDerivAt_longHeight t) _
    obtain ⟨v1, v2, v3, v4⟩ := longHeight_values
    have mono := strictMono_longHeight
    have hmid : longHeight '' Icc (1 / 3) (2 / 3) =
        Ioc 2 (35 / 12) ∪ Ico (13 / 12) 2 ∪ {2} := by
      ext t
      constructor
      · rintro ⟨z, hz, rfl⟩
        have h1 := mono.monotone hz.1
        have h2 := mono.monotone hz.2
        rcases lt_trichotomy (longHeight z) 2 with h | h | h
        exacts [Or.inl (Or.inr ⟨by linarith, h⟩), Or.inr h, Or.inl (Or.inl ⟨h, by linarith⟩)]
      · intro ht
        have ht' : t ∈ Icc (13 / 12 : ℝ) (35 / 12) := by
          rcases ht with (ht | ht) | rfl
          exacts [⟨by linarith [ht.1], ht.2⟩, ⟨ht.1, by linarith [ht.2]⟩,
            ⟨by norm_num, by norm_num⟩]
        obtain ⟨z, hz, e⟩ := exists_longHeight_eq (p := 1 / 3) (q := 2 / 3) (by norm_num)
          (t := t) ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
        exact ⟨z, hz, e⟩
    have hout : rod (loopLine X a b q j₁ j₂) (outsideHeights 0) (lS a) ∪
        rod (loopLine X a b q j₁ j₂) (longHeight '' (Ioc (-1) (1 / 6) ∪ Ico (5 / 6) 2)) (lS a) =
        rod (loopLine X a b q j₁ j₂) (Ico (37 / 12) 4 ∪ Ioc 0 (11 / 12) ∪ {0}) (lS a) := by
      rw [← rod_union]
      have m0 := longHeight_neg_one
      have m1 := longHeight_two
      have m2 : longHeight (-1) < longHeight (1 / 6) := mono (by norm_num)
      have m3 : longHeight (5 / 6) < longHeight 2 := mono (by norm_num)
      refine hq.rod_loop_congr hg _ ?_ ?_
      · rintro t (⟨h1, h2⟩ | ⟨z, hz | hz, rfl⟩)
        · rcases lt_trichotomy t 4 with h | h | h
          · exact ⟨0, Or.inl (Or.inl ⟨by push_cast; linarith, by push_cast; linarith⟩)⟩
          · exact ⟨-1, Or.inr (show t + ((-1 : ℤ) : ℝ) * 4 = 0 by push_cast; linarith)⟩
          · exact ⟨-1, Or.inl (Or.inr ⟨by push_cast; linarith, by push_cast; linarith⟩)⟩
        · have h1 := mono hz.1
          have h2 := mono.monotone hz.2
          exact ⟨0, Or.inl (Or.inr ⟨by push_cast; linarith, by push_cast; linarith⟩)⟩
        · have h1 := mono.monotone hz.1
          have h2 := mono hz.2
          exact ⟨0, Or.inl (Or.inl ⟨by push_cast; linarith, by push_cast; linarith⟩)⟩
      · rintro t ((⟨h1, h2⟩ | ⟨h1, h2⟩) | rfl)
        · rcases lt_or_ge t (longHeight 2) with h | h
          · obtain ⟨z, hz, e⟩ := exists_longHeight_eq (p := 5 / 6) (q := 2) (by norm_num)
              (t := t) ⟨by linarith, h.le⟩
            refine ⟨0, Or.inr ⟨z, Or.inr ⟨hz.1, hz.2.lt_of_ne fun e' => ?_⟩, ?_⟩⟩
            · subst e'; linarith
            · push_cast; linarith
          · exact ⟨0, Or.inl ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
        · rcases le_or_gt t (longHeight (-1)) with h | h
          · exact ⟨1, Or.inl ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
          · obtain ⟨z, hz, e⟩ := exists_longHeight_eq (p := -1) (q := 1 / 6) (by norm_num)
              (t := t) ⟨h.le, by linarith⟩
            refine ⟨0, Or.inr ⟨z, Or.inl ⟨hz.1.lt_of_ne fun e' => ?_, hz.2⟩, ?_⟩⟩
            · subst e'; linarith
            · push_cast; linarith
        · exact ⟨1, Or.inl ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
    have hkeep : ∀ j, rod (keepLine X G q j₁ j₂ j) (Ioo (-1) 1) (lS (G.keep j)) =
        rod (keepLine X G q j₁ j₂ j) (Ioo (-1) 0) (lS (G.keep j)) ∪
          rod (keepLine X G q j₁ j₂ j) (Ioo 0 1) (lS (G.keep j)) ∪
          rod (keepLine X G q j₁ j₂ j) {0} (lS (G.keep j)) := fun j => by
      rw [← rod_union, ← rod_union]
      refine congrArg (fun I => rod (keepLine X G q j₁ j₂ j) I (lS (G.keep j)))
        (Set.ext fun t => ?_)
      simp only [mem_union, mem_Ioo, mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        rcases lt_trichotomy t 0 with h | h | h
        exacts [Or.inl (Or.inl ⟨h1, h⟩), Or.inr h, Or.inl (Or.inr ⟨h, h2⟩)]
      · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | rfl) <;> constructor <;> linarith
    rw [hV, hV', hmid]
    conv_rhs => rw [union_assoc, ← union_assoc (rod _ _ _), hout]
    rw [rod_union, rod_union, axisPoints_union, axisPoints_union, image_union, image_union,
      iUnion_congr hkeep, iUnion_union_distrib, iUnion_union_distrib]
    exact union_nine _ _ _ _ _ _ _ _ _
  · show (A.graph hg).figure.2 = ∅ ∪ ∅ ∪ _
    rw [A.figure_graph_snd hg, empty_union, empty_union]
    erw [hr, hl']
    ext w
    simp only [Figure.image, couponPair, mem_union, mem_ofPred_eq, mem_insert_iff,
      mem_singleton_iff, or_and_right, exists_or, exists_eq_left]
    exact or_comm

end BordismPresentation.ModularFunctor

end
