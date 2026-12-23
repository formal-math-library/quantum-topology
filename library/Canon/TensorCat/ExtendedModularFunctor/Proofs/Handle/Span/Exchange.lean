/-
Surgery along the loop of a handle space read backwards and followed by the handle space.
-/
import Canon.Lemmas.DGGPR.LawsHold
import Canon.Lemmas.DGGPR.Universal.Category
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.CylinderLine
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Shift
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.Exchanged
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Square
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Surface.ExtendedDiscs

/-!
# Surgery along the loop gives the identity

A handle space read backwards and followed by the handle space becomes, after surgery along the
loop through its two arcs, the identity cylinder of the glued surface: the ribbons of the circles
which stay become the straight ribbons.

## Main results

* `BordismPresentation.ModularFunctor.homMk_eq_id_of_loopSurgery`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR
open RibbonGraphB Metric Set Filter Function Manifold

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- An increasing change of height from `[-1, 1]` to `[0, 1]` which is a translation near both
ends. -/
theorem exists_squeeze : ∃ κ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ, StrictMono κ ∧
    (∀ t, ∃ k > (0 : ℝ), HasDerivAt κ k t) ∧ (∀ t ≤ -(3 / 4 : ℝ), κ t = t + 1) ∧
    ∀ t ≥ (3 / 4 : ℝ), κ t = t := by
  have hw : (0 : ℝ) < 1 / 2 := by norm_num
  set e := shiftIso (1 / 4) hw with he
  have happ : ∀ t, e t = shiftUp (1 / 4) (1 / 2) t := fun _ => rfl
  let κ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
    { toFun := fun t => e.symm (t + 1)
      invFun := fun s => shiftUp (1 / 4) (1 / 2) s - 1
      left_inv := fun t => by
        show shiftUp (1 / 4) (1 / 2) (e.symm (t + 1)) - 1 = t
        rw [← happ, e.apply_symm_apply, add_sub_cancel_right]
      right_inv := fun s => by
        show e.symm (shiftUp (1 / 4) (1 / 2) s - 1 + 1) = s
        rw [sub_add_cancel, ← happ, e.symm_apply_apply]
      contMDiff_toFun := by
        rw [contMDiff_iff_contDiff]
        exact (contDiff_shiftIso_symm hw).comp (contDiff_id.add contDiff_const)
      contMDiff_invFun := by
        rw [contMDiff_iff_contDiff]
        exact contDiff_shiftUp.sub contDiff_const }
  refine ⟨κ, fun s t h => e.symm.strictMono (by linarith), fun t => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_shiftUp (l := 1 / 4) hw (κ t)
    exact ⟨d⁻¹, inv_pos.2 hd, HasDerivAt.of_local_left_inverse κ.continuous.continuousAt
      (hd'.sub_const 1) hd.ne' (Eventually.of_forall κ.left_inv)⟩
  · refine (e.symm_apply_eq).2 ?_
    rw [happ, shiftUp_of_le hw (by linarith)]
  · refine (e.symm_apply_eq).2 ?_
    rw [happ, shiftUp_of_ge hw (by linarith)]

variable {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T} {X : SmoothModel S}
  {Y : SmoothModel T} {B : BordismB X.surface Y.surface} {Z : BordismB Y.surface Y.surface}
  {j₁ : (BordismB.reverse B).carrier → Z.carrier} {j₂ : B.carrier → Z.carrier}
  {q : X.surface.carrier × ℝ → B.carrier}

/-- Points off the open glued caps are off the axes. -/
theorem mem_offAxes_of_mem_pairBody {x : S.surface.carrier} (hx : x ∈ pairBody S a b) {t : ℝ}
    (ht : |t| ≤ 1) : (x, t) ∈ offAxes S a b :=
  ⟨fun h => hx (Or.inl ⟨0, mem_ball_self one_pos, h.symm⟩),
    fun h => hx (Or.inr ⟨0, mem_ball_self one_pos, h.symm⟩), ht⟩

section Pushed

variable {D : S.index → ℂ → S.surface.carrier} (hD : ∀ i, Topology.IsOpenEmbedding (D i))
  (hDe : ∀ i, EqOn (D i) (S.disc i) (closedBall 0 1))
  (hDd : Pairwise fun i j => Disjoint (range (D i)) (range (D j)))

include hD hDe hDd

/-- At the two ends the surface off the open caps is only glued. -/
theorem pushed_of_abs_eq_one {x : S.surface.carrier} (hx : x ∈ pairBody S a b) {t : ℝ}
    (ht : |t| = 1) : pushed G D (x, t) = (cappedMap G x, t) := by
  have key : ∀ i, i = a ∨ i = b → x ∈ range (D i) → foldDouble D a b (x, t) = (x, t) := by
    rintro i hi ⟨z, rfl⟩
    have hz : 1 ≤ ‖z‖ := le_of_not_gt fun h => hx (by
      have hm : D i z ∈ S.disc i '' ball 0 1 :=
        ⟨z, mem_ball_zero_iff.2 h, (hDe i (mem_closedBall_zero_iff.2 h.le)).symm⟩
      rcases hi with rfl | rfl
      exacts [Or.inl hm, Or.inr hm])
    rw [foldDouble_apply hD hDd G.ne hi, foldTube_of_abs_eq_one (p := (z, t)) hz ht]
    rfl
  have e : foldDouble D a b (x, t) = (x, t) := by
    by_cases ha : x ∈ range (D a)
    · exact key a (Or.inl rfl) ha
    by_cases hb : x ∈ range (D b)
    · exact key b (Or.inr rfl) hb
    exact foldDouble_of_notMem (p := (x, t)) ha hb
  rw [pushed, e]
  rfl

omit hD in
/-- Over the caps which stay nothing moves. -/
theorem pushed_keep_disc (j : T.index) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (t : ℝ) :
    pushed G D (S.disc (G.keep j) z, t) = (T.disc j z, t) := by
  obtain ⟨ha, hb⟩ := keep_disc_notMem hDe hDd G j hz
  rw [pushed, foldDouble_of_notMem (p := (S.disc (G.keep j) z, t)) ha hb]
  exact Prod.ext (cappedMap_disc G j hz) rfl

end Pushed

/-- The top of the handle space is the glued surface. -/
theorem IsHandleMap.top_keepMap (hq : IsHandleMap G X Y B q (1 / 4)) {x : S.surface.carrier}
    (hx : x ∈ pairBody S a b) : q (X.homeo x, 1) = B.outEnd (Y.homeo (cappedMap G x)) := by
  rcases mem_body_or_disc G hx with h | ⟨j, z, hz, rfl⟩
  · rw [cappedMap_of_mem_body G h]
    exact hq.top_body x h
  · rw [cappedMap_disc G j (ball_subset_closedBall hz)]
    exact hq.top_disc j z (ball_subset_closedBall hz)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {l : T.index → C} {τ : Circle × ℂ → Z.carrier}

/-- **Surgery along the loop gives the identity.** -/
theorem homMk_eq_id_of_loopSurgery (hg : IsGluing (BordismB.reverse B) B Z j₁ j₂)
    (hq : IsHandleMap G X Y B q (1 / 4))
    (hτ : τ = loopTube X a b q j₁ j₂ ∨ τ = loopTube X a b q j₁ j₂ ∘ Canon.discConj)
    {W₀ : DecoratedCobordism (Y.decorate l) (Y.decorate l)}
    {σ : Fin 1 → Circle × ℂ → W₀.toBordismB.carrier} {ψ : Z.carrier → W₀.toBordismB.carrier}
    (ht : IsTubeSurgery Z W₀.toBordismB τ σ ψ)
    (hfig : W₀.graph.figure = (keepFigure X G q j₁ j₂ l).map ψ) (hW : W₀.IsAdmissible)
    (hw : W₀.weight = 0) :
    Cob.homMk (S := (⟨Y.decorate l⟩ : Cob (cobordismLaws C))) (T := ⟨Y.decorate l⟩) W₀ hW =
      𝟙 _ := by
  obtain ⟨D, hD, hDe, hDd⟩ := exists_extendedDiscs S
  obtain ⟨F₀, hF₀c, hF₀i, hF₀b, hF₀s, hF₀⟩ := hq.exists_exchanged hg hτ ht hD hDe hDd
  -- the cylinder
  set Nc := Cob.cylinder (cobordismLaws C) (SurfaceIso.refl (Y.decorate l)) with hNc
  set N := Nc.1 with hNdef
  have hN := Cob.isMappingCylinder_cylinder (L := cobordismLaws C)
    (SurfaceIso.refl (Y.decorate l))
  obtain ⟨c, hc, hcfig⟩ := exists_isCylinderLine Y hN
  have hNw : N.weight = 0 := hN.choose_spec.2.2
  obtain ⟨κ, hκm, hκd, hκb, hκt⟩ := exists_squeeze
  have hκ0 : κ (-1) = 0 := by rw [hκb _ (by norm_num)]; norm_num
  have hκ1 : κ 1 = 1 := hκt 1 (by norm_num)
  have hκI : ∀ t, |t| ≤ 1 ↔ κ t ∈ Icc (0 : ℝ) 1 := fun t => by
    rw [abs_le, mem_Icc]
    conv_rhs => rw [← hκ1, ← hκ0, hκm.le_iff_le, hκm.le_iff_le]
  have hκo : ∀ t, t ∈ Ioo (-1 : ℝ) 1 ↔ κ t ∈ Ioo (0 : ℝ) 1 := fun t => by
    rw [mem_Ioo, mem_Ioo]
    conv_rhs => rw [← hκ1, ← hκ0, hκm.lt_iff_lt, hκm.lt_iff_lt]
  -- the homeomorphism
  set f : W₀.toBordismB.carrier → N.toBordismB.carrier :=
    fun w => c (Y.homeo (F₀ w).1, κ (F₀ w).2) with hfdef
  have hfc : Continuous f := hc.continuous.comp
    ((Y.homeo.continuous.comp (continuous_fst.comp hF₀c)).prodMk
      (κ.continuous.comp (continuous_snd.comp hF₀c)))
  have hfi : Injective f := fun w w' e => by
    have e' := hc.injOn (x₁ := (Y.homeo (F₀ w).1, κ (F₀ w).2))
      ⟨trivial, (hκI _).1 (hF₀b w)⟩ (x₂ := (Y.homeo (F₀ w').1, κ (F₀ w').2))
      ⟨trivial, (hκI _).1 (hF₀b w')⟩ e
    exact hF₀i (Prod.ext (Y.homeo.injective (Prod.ext_iff.1 e').1)
      (κ.injective (Prod.ext_iff.1 e').2))
  have hfs : Surjective f := fun w => by
    obtain ⟨⟨y, s⟩, ⟨-, hs⟩, rfl⟩ := hc.surjOn (mem_univ w)
    have hs' : |κ.symm s| ≤ 1 := (hκI _).2 (by rwa [κ.apply_symm_apply])
    obtain ⟨v, hv⟩ := hF₀s (Y.homeo.symm y) _ hs'
    refine ⟨v, ?_⟩
    show c (Y.homeo (F₀ v).1, κ (F₀ v).2) = c (y, s)
    rw [hv, Y.homeo.apply_symm_apply, κ.apply_symm_apply]
  set F := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfi, hfs⟩) hfc
  have hF : ∀ u ∈ offAxes S a b, F (ψ (doublePoint X q j₁ j₂ u)) =
      c (Y.homeo (pushed G D u).1, κ (pushed G D u).2) := fun u hu => by
    show c (Y.homeo (F₀ _).1, κ (F₀ _).2) = _
    rw [hF₀ u hu]
  have hcaps : ∀ x ∈ pairBody S a b, ∀ t : ℝ, |t| = 1 →
      F (ψ (doublePoint X q j₁ j₂ (x, t))) = c (Y.homeo (cappedMap G x), κ t) := fun x hx t ht => by
    rw [hF _ (mem_offAxes_of_mem_pairBody hx ht.le), pushed_of_abs_eq_one hD hDe hDd hx ht]
  have hkeep : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, ∀ t : ℝ, |t| ≤ 1 →
      F (ψ (keepLine X G q j₁ j₂ j (z, t))) = discCoord Y j c (z, κ t) := fun j z hz t ht => by
    rw [keepLine_eq_doublePoint,
      hF _ (mem_offAxes_of_mem_pairBody (keep_disc_mem_pairBody G j hz) ht),
      pushed_keep_disc hDe hDd j hz]
    rfl
  -- in the coordinates about the lines
  let d : (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ) :=
    { toFun := fun p => (p.1, κ p.2)
      invFun := fun p => (p.1, κ.symm p.2)
      left_inv := fun p => Prod.ext rfl (κ.symm_apply_apply p.2)
      right_inv := fun p => Prod.ext rfl (κ.apply_symm_apply p.2)
      contMDiff_toFun := by
        rw [contMDiff_iff_contDiff]
        exact contDiff_fst.prodMk (κ.contMDiff_toFun.contDiff.comp contDiff_snd)
      contMDiff_invFun := by
        rw [contMDiff_iff_contDiff]
        exact contDiff_fst.prodMk (κ.symm.contMDiff_toFun.contDiff.comp contDiff_snd) }
  have hoff : ∀ j, ∀ t ∈ Ioo (-1 : ℝ) 1,
      keepLine X G q j₁ j₂ j (0, t) ∉ Canon.coreCircle τ := fun j t ht hm => by
    rw [coreCircle_eq_of_eq hτ, coreCircle_loopTube] at hm
    obtain ⟨s, hs⟩ := hm
    exact hq.keepLine_ne_loopLine hg j (mem_ball_self one_pos) (mem_ball_self one_pos)
      (Ioo_subset_Icc_self ht) s hs.symm
  have hline : ∀ j, ∀ t ∈ Ioo (-1 : ℝ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞
      (ψ ∘ keepLine X G q j₁ j₂ j) (0, t) := fun j t ht' =>
    IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) W₀.toBordismB.carrier
      (hq.regular_keepLine hg j ⟨mem_ball_self (by norm_num), ht'⟩)
      (ht.isLocalDiffeomorphAt (hoff j t ht'))
  have hline' : ∀ j, ∀ t ∈ Ioo (-1 : ℝ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞
      (fun p => discCoord Y j c (p.1, κ p.2)) (0, t) := fun j t ht' =>
    IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) N.toBordismB.carrier (d.isLocalDiffeomorph (0, t))
      (hc.regular j (0, κ t) ⟨mem_ball_self (by norm_num), (hκo t).1 ht'⟩)
  have heq : ∀ j, ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ᶠ p in 𝓝 ((0 : ℂ), t),
      F ((ψ ∘ keepLine X G q j₁ j₂ j) p) = discCoord Y j c (p.1, κ p.2) := fun j t ht' => by
    filter_upwards [(isOpen_ball.prod isOpen_Ioo).mem_nhds
      (show ((0 : ℂ), t) ∈ ball (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1 from
        ⟨mem_ball_self one_pos, ht'⟩)] with p hp
    exact hkeep j p.1 (ball_subset_closedBall hp.1) p.2 (abs_le.2 ⟨hp.2.1.le, hp.2.2.le⟩)
  have hregF : ∀ j, ∀ t ∈ Ioo (-1 : ℝ) 1,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F (ψ (keepLine X G q j₁ j₂ j (0, t))) :=
    fun j t ht' => isLocalDiffeomorphAt_of_eventually_comp_eq
      (j := ψ ∘ keepLine X G q j₁ j₂ j) (j' := fun p => discCoord Y j c (p.1, κ p.2))
      (ψ := F) (w := ((0 : ℂ), t)) (hline j t ht') (hline' j t ht') (heq j t ht')
  -- the figure
  have hfig' : W₀.graph.figure =
      (⋃ j, rod (ψ ∘ keepLine X G q j₁ j₂ j) (Ioo (-1) 1) (l j), ∅) := by
    rw [hfig, keepFigure]
    refine Prod.ext ?_ (image_empty _)
    show _ '' (⋃ _, _) = _
    rw [image_iUnion]
    refine iUnion_congr fun j => ?_
    rw [image_rod (Γ' := ψ ∘ keepLine X G q j₁ j₂ j) (φ := id)
      (fun t ht' => (ht.isLocalDiffeomorphAt (hoff j t ht')).mdifferentiableAt (by simp))
      (fun t ht' => (hq.regular_keepLine hg j
        ⟨mem_ball_self (by norm_num), ht'⟩).mdifferentiableAt (by simp))
      (fun t ht' => (hline j t ht').mdifferentiableAt (by simp))
      (fun t _ => ⟨1, one_pos, hasDerivAt_id t⟩)
      (fun t _ => Eventually.of_forall fun _ => rfl), image_id]
  have hmap : W₀.graph.figure.map F = N.graph.figure := by
    rw [hfig', hcfig]
    refine Prod.ext ?_ (image_empty _)
    show _ '' (⋃ _, _) = _
    rw [image_iUnion]
    refine iUnion_congr fun j => ?_
    have himg : κ '' Ioo (-1 : ℝ) 1 = Ioo 0 1 := by
      ext s
      exact ⟨fun ⟨t, ht', e⟩ => e ▸ (hκo t).1 ht', fun hs =>
        ⟨κ.symm s, (hκo _).2 (by rwa [κ.apply_symm_apply]), κ.apply_symm_apply s⟩⟩
    rw [image_rod (Γ' := discCoord Y j c) (φ := κ)
      (fun t ht' => (hregF j t ht').mdifferentiableAt (by simp))
      (fun t ht' => (hline j t ht').mdifferentiableAt (by simp))
      (fun t ht' => (hc.regular j (0, κ t)
        ⟨mem_ball_self (by norm_num), (hκo t).1 ht'⟩).mdifferentiableAt (by simp))
      (fun t _ => hκd t) (heq j), himg]
  -- regularity at the graph
  have hreg : ∀ x ∈ W₀.graph.support, (𝓡∂ (2 + 1)).IsInteriorPoint x →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F x := by
    intro x hx hi
    have hne : x ∉ range W₀.toBordismB.inEnd ∪ range W₀.toBordismB.outEnd := fun hx' => by
      refine ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 ?_) hi
      show x ∈ (𝓡∂ (2 + 1)).boundary W₀.toBordismB.carrier
      rw [← W₀.toBordismB.range_boundaryMap]
      simpa [BordismB.boundaryMap, BordismB.inEnd, BordismB.outEnd] using hx'
    obtain (hx' | ⟨y, -, hy⟩) | ⟨y, -, hy⟩ := hx
    rotate_left
    · exact absurd (Or.inl ⟨y, hy⟩) hne
    · exact absurd (Or.inr ⟨y, hy⟩) hne
    rw [W₀.graph.iUnion_chart_image_support_eq, hfig'] at hx'
    rcases hx' with ⟨z, hz, rfl⟩ | hxw
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
      obtain ⟨t, ht', e⟩ := exists_fst_of_mem_rod hj
      exact e ▸ hregF j t ht'
    · obtain ⟨w, hw', -⟩ := mem_iUnion₂.1 hxw
      exact absurd hw' (notMem_empty _)
  -- the ends
  obtain ⟨ε₁, hε₁, hgl⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Y.surface.carrier,
      p.1.1 0 < ε → j₁ ((BordismB.reverse B).inCollar p) = Z.inCollar p := hg.2.2.2.2.2.2.1
  obtain ⟨ε₂, hε₂, hgr⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Y.surface.carrier,
      p.1.1 0 < ε → j₂ (B.outCollar p) = Z.outCollar p := hg.2.2.2.2.2.2.2
  have hc0 : ∀ {ε : ℝ}, 0 < ε → (halfLineMk 0).1 0 < ε := fun hε =>
    (halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε
  have hin₀ : ∀ y, F (W₀.toBordismB.inEnd y) = N.toBordismB.inEnd y := fun y => by
    obtain ⟨y₀, rfl⟩ := Y.homeo.surjective y
    obtain ⟨x, hx, rfl⟩ := surjOn_cappedMap G (mem_univ y₀)
    have e : doublePoint X q j₁ j₂ (x, -1) =
        Z.inCollar (halfLineMk 0, Y.homeo (cappedMap G x)) := by
      rw [doublePoint_of_nonpos x (by norm_num), neg_neg,
        ← hgl (halfLineMk 0, Y.homeo (cappedMap G x)) (hc0 hε₁)]
      exact congrArg j₁ (hq.top_keepMap hx)
    have e' := (ht.eventually_inCollar (Y.homeo (cappedMap G x))).self_of_nhds
    rw [← e] at e'
    refine (congrArg F e').symm.trans ((hcaps x hx (-1) (by norm_num)).trans ?_)
    rw [hκ0]
    exact hc.bottom _
  have hout₀ : ∀ y, F (W₀.toBordismB.outEnd y) = N.toBordismB.outEnd y := fun y => by
    obtain ⟨y₀, rfl⟩ := Y.homeo.surjective y
    obtain ⟨x, hx, rfl⟩ := surjOn_cappedMap G (mem_univ y₀)
    have e : doublePoint X q j₁ j₂ (x, 1) =
        Z.outCollar (halfLineMk 0, Y.homeo (cappedMap G x)) := by
      rw [hq.doublePoint_of_nonneg hg x zero_le_one,
        ← hgr (halfLineMk 0, Y.homeo (cappedMap G x)) (hc0 hε₂)]
      exact congrArg j₂ (hq.top_keepMap hx)
    have e' := (ht.eventually_outCollar (Y.homeo (cappedMap G x))).self_of_nhds
    rw [← e] at e'
    refine (congrArg F e').symm.trans ((hcaps x hx 1 (by norm_num)).trans ?_)
    rw [hκ1]
    exact hc.top _
  have huni : ∀ {cl : EuclideanHalfSpace 1 × Y.surface.carrier → Z.carrier}
      {cl' : EuclideanHalfSpace 1 × Y.surface.carrier → W₀.toBordismB.carrier},
      (∀ y, ∀ᶠ p in 𝓝 (halfLineMk 0, y), ψ (cl p) = cl' p) →
      ∃ δ > (0 : ℝ), ∀ t ∈ Ico 0 δ, ∀ y, ψ (cl (halfLineMk t, y)) = cl' (halfLineMk t, y) := by
    intro cl cl' hcl
    have h1 := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := halfLineMk 0)
      (P := fun r y => ψ (cl (r, y)) = cl' (r, y)) fun y _ => hcl y
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1
      ((continuous_halfLineMk.tendsto (0 : ℝ)).eventually h1)
    exact ⟨δ, hδ, fun t ht' y =>
      hδ' (by rw [Real.dist_0_eq_abs, abs_of_nonneg ht'.1]; exact ht'.2) y trivial⟩
  have hread : ∀ x, readHomeo Y Y (σ := _root_.Equiv.refl T.index)
      ⟨Homeomorph.refl _, isDiscHomeo_refl⟩ x = x := fun x => Y.homeo.apply_symm_apply x
  obtain ⟨δ₀, hδ₀, hq₁⟩ := hq.eq_outCollar
  have hin : IsEndMatched W₀.toBordismB.inCollar N.toBordismB.inCollar F
      (Diffeomorph.refl (𝓡 2) (Y.decorate l).surface.carrier ∞)
      (MarkedPoint.pt '' (Y.decorate l).marks) := by
    obtain ⟨δ₁, hδ₁, h₁⟩ := huni ht.eventually_inCollar
    obtain ⟨δ₂, hδ₂, h₂⟩ := hc.eq_inCollar
    rw [SmoothModel.image_pt_marks]
    refine (SmoothModel.Represents.refl Y).isEndMatched
      (fun x => (hin₀ x).trans (congrArg _ (hread x).symm)) (r := 1 / 4) (by norm_num)
      (by norm_num) (δ := min (min δ₀ δ₁) (min (min δ₂ ε₁) (1 / 4)))
      (by positivity) fun j z hz t ht' => ?_
    obtain ⟨⟨ht₀, ht₁⟩, ⟨ht₂, ht₃⟩, ht₄⟩ : (t < δ₀ ∧ t < δ₁) ∧ (t < δ₂ ∧ t < ε₁) ∧ t < 1 / 4 := by
      simpa [lt_min_iff] using ht'.2
    have hz' : z ∈ closedBall (0 : ℂ) 1 :=
      ball_subset_closedBall (ball_subset_ball (by norm_num) hz)
    have e : keepLine X G q j₁ j₂ j (z, t - 1) = Z.inCollar (halfLineMk t, Y.disc j z) := by
      rw [keepLine_of_nonpos j z (by linarith), neg_sub,
        ← hgl (halfLineMk t, Y.disc j z) ((halfLineCoord_mk_of_nonneg ht'.1).trans_lt ht₃)]
      exact congrArg j₁ (hq₁ j z hz t ⟨ht'.1, ht₀⟩)
    refine ((congrArg F ((h₁ t ⟨ht'.1, ht₁⟩ (Y.disc j z)).symm.trans
      (congrArg ψ e.symm))).trans
        (hkeep j z hz' _ (abs_le.2 ⟨by linarith [ht'.1], by linarith⟩))).trans ?_
    show c (Y.disc j z, κ (t - 1)) = _
    rw [hκb _ (by linarith), sub_add_cancel]
    exact h₂ _ t ⟨ht'.1, ht₂⟩
  have hout : IsEndMatched W₀.toBordismB.outCollar N.toBordismB.outCollar F
      (Diffeomorph.refl (𝓡 2) (Y.decorate l).surface.carrier ∞)
      (MarkedPoint.pt '' (Y.decorate l).marks) := by
    obtain ⟨δ₁, hδ₁, h₁⟩ := huni ht.eventually_outCollar
    obtain ⟨δ₂, hδ₂, h₂⟩ := hc.eq_outCollar
    rw [SmoothModel.image_pt_marks]
    refine (SmoothModel.Represents.refl Y).isEndMatched
      (fun x => (hout₀ x).trans (congrArg _ (hread x).symm)) (r := 1 / 4) (by norm_num)
      (by norm_num) (δ := min (min δ₀ δ₁) (min (min δ₂ ε₂) (1 / 4)))
      (by positivity) fun j z hz t ht' => ?_
    obtain ⟨⟨ht₀, ht₁⟩, ⟨ht₂, ht₃⟩, ht₄⟩ : (t < δ₀ ∧ t < δ₁) ∧ (t < δ₂ ∧ t < ε₂) ∧ t < 1 / 4 := by
      simpa [lt_min_iff] using ht'.2
    have hz' : z ∈ closedBall (0 : ℂ) 1 :=
      ball_subset_closedBall (ball_subset_ball (by norm_num) hz)
    have e : keepLine X G q j₁ j₂ j (z, 1 - t) = Z.outCollar (halfLineMk t, Y.disc j z) := by
      rw [hq.keepLine_of_nonneg hg j z (by linarith),
        ← hgr (halfLineMk t, Y.disc j z) ((halfLineCoord_mk_of_nonneg ht'.1).trans_lt ht₃)]
      exact congrArg j₂ (hq₁ j z hz t ⟨ht'.1, ht₀⟩)
    refine ((congrArg F ((h₁ t ⟨ht'.1, ht₁⟩ (Y.disc j z)).symm.trans
      (congrArg ψ e.symm))).trans
        (hkeep j z hz' _ (abs_le.2 ⟨by linarith, by linarith [ht'.1]⟩))).trans ?_
    show c (Y.disc j z, κ (1 - t)) = _
    rw [hκt _ (by linarith)]
    exact h₂ _ t ⟨ht'.1, ht₂⟩
  -- every component meets the bottom
  have hcomp : ∀ x : W₀.toBordismB.carrier, ¬ Disjoint (connectedComponent x)
      (range W₀.toBordismB.inEnd ∪ range W₀.toBordismB.outEnd) := fun w => by
    obtain ⟨⟨y, s⟩, ⟨-, hs⟩, e⟩ := hc.surjOn (mem_univ (F w))
    have hpre : IsPreconnected ((fun r => F.symm (c (y, r))) '' Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image _ (F.symm.continuous.comp (hc.continuous.comp
        (continuous_const.prodMk continuous_id))).continuousOn
    refine not_disjoint_iff.2 ⟨W₀.toBordismB.inEnd y,
      hpre.subset_connectedComponent ⟨s, hs, ?_⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩, Or.inl ⟨y, rfl⟩⟩
    · show F.symm (c (y, s)) = w
      rw [e, F.symm_apply_apply]
    · show F.symm (c (y, 0)) = _
      exact (congrArg F.symm ((hc.bottom y).trans (hin₀ y).symm)).trans (F.symm_apply_apply _)
  obtain ⟨φ, hφ, hi, ho, hfigφ⟩ := exists_diffeomorph_over_ends W₀ N F
    (Orientation.preserves_diffeomorph_refl _) (Orientation.preserves_diffeomorph_refl _)
    hin hout hreg hmap hcomp
  exact Cob.homMk_congr hW Nc.2 ⟨φ, ⟨hφ, hi, ho⟩, hfigφ, hw.trans hNw.symm⟩

end BordismPresentation.ModularFunctor

end
