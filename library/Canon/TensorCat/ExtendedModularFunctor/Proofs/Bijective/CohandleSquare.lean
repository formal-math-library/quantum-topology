/-
Squares of reversed handle cobordisms and cylinders of compatible morphisms.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Turned
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Decorate
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Decorate.Verticals
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Lagrangian
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Square

/-!
# Reversed handle cobordisms commute with compatible morphisms

A reversed handle cobordism is admissible and carries the Lagrangian subspaces.  The homeomorphism
of two handle spaces carries the reversed figures to one another, so the reversed handles with one
expression on the arc make commutative squares with the cobordisms of compatible morphisms of one
weight.

## Main results

* `BordismPresentation.ModularFunctor.IsCohandle.isAdmissible`,
  `IsCohandle.carriesLagrangians`.
* `BordismPresentation.ModularFunctor.IsHandleMap.map_cohandleFigure`.
* `BordismPresentation.ModularFunctor.IsCohandle.cylinderMor_square`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter Function Manifold

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {S S' T T' : ParametrizedSurface} {a b : S.index} {a' b' : S'.index}
  {G : Gluing S a b T} {G' : Gluing S' a' b' T'} {X : SmoothModel S} {X' : SmoothModel S'}
  {Y : SmoothModel T} {Y' : SmoothModel T'} {B : BordismB X.surface Y.surface}
  {B' : BordismB X'.surface Y'.surface} {q : X.surface.carrier × ℝ → B.carrier}
  {q' : X'.surface.carrier × ℝ → B'.carrier} {r : ℝ}

/-- Every component of a handle space meets the outgoing end: every component of the surface
meets its part outside the open discs. -/
theorem IsHandleMap.exists_outEnd_mem_connectedComponent (hq : IsHandleMap G X Y B q r)
    (w : B.carrier) : ∃ y, B.outEnd y ∈ connectedComponent w := by
  obtain ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩ := hq.surjOn (mem_univ w)
  obtain ⟨s, hs, hxs, y, hy, hys⟩ : ∃ s : Set X.surface.carrier, IsPreconnected s ∧ x ∈ s ∧
      ∃ y ∈ S.body, X.homeo y ∈ s := by
    by_cases hx : X.homeo.symm x ∈ S.body
    · exact ⟨{x}, isPreconnected_singleton, rfl, _, hx, X.homeo.apply_symm_apply x⟩
    obtain ⟨i, z, hz, he⟩ := mem_iUnion.1 (not_not.1 hx)
    have hone : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    refine ⟨X.disc i '' closedBall 0 1, (convex_closedBall _ _).isPreconnected.image _
      (X.homeo.continuous.comp_continuousOn (S.continuousOn_disc i)),
      ⟨z, ball_subset_closedBall hz, (congrArg X.homeo he).trans (X.homeo.apply_symm_apply x)⟩,
      S.disc i 1, fun hmem => ?_, ⟨1, hone, rfl⟩⟩
    obtain ⟨j, v, hv, hjv⟩ := mem_iUnion.1 hmem
    obtain ⟨-, rfl⟩ := X.disc_inj (ball_subset_closedBall hv) hone (congrArg X.homeo hjv)
    exact absurd (mem_ball_zero_iff.1 hv) (by simp)
  refine ⟨Y.homeo (G.toFun y), ?_⟩
  have hpre : IsPreconnected (q '' (s ×ˢ Icc (0 : ℝ) 1)) :=
    (hs.prod isPreconnected_Icc).image _
      (hq.continuousOn.mono (prod_mono_left (subset_univ s)))
  exact hpre.subset_connectedComponent ⟨(x, t), ⟨hxs, ht⟩, rfl⟩
    ⟨(X.homeo y, 1), ⟨hys, zero_le_one, le_rfl⟩, hq.top_body y hy⟩

variable {C : Type u} [Category.{v} C]

/-- A differential commutes with the negation of the velocities. -/
theorem map_image_negTangent (F : B.carrier → B'.carrier) (A : BordismFigure C B.carrier) :
    BordismFigure.map F (negTangent '' A.1, ∅) =
      (negTangent '' (BordismFigure.map F A).1, ∅) := by
  refine Prod.ext ?_ (image_empty _)
  show _ '' (negTangent '' A.1) = negTangent '' (_ '' A.1)
  rw [image_image, image_image]
  refine image_congr fun z _ => figurePoint_ext rfl ?_ rfl _
  exact map_neg (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) F z.1) z.2.1

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The reflection of the height keeps the column. -/
theorem flipHeight_mem_column {p : ℝ × ℝ × ℝ} (h : p ∈ column) :
    CGP.UnitBall.flipHeight p ∈ column :=
  ⟨h.1, show (1 - p.2.2) ∈ Icc (-1 : ℝ) 2 from ⟨by linarith [h.2.2], by linarith [h.2.1]⟩⟩

/-- The coupons of an expression from below to above lie in the column. -/
theorem mem_column_of_mem_cocoupon {V V' : C}
    {E : RibbonDiagramB C (.of (V', false)) (.of (V, true))}
    {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C} (hw : w ∈ (columnFigure E).2) (s : unitSquare) :
    w.1 s ∈ column := by
  obtain ⟨D, hD⟩ := RibbonDiagramB.isDrawn E
  have hw' : w ∈ E.figure.2 := hw
  rw [← hD] at hw'
  obtain ⟨c, rfl⟩ := hw'
  have h := D.plaque_mem_openCube c s s.2
  refine ⟨⟨Ioo_subset_Icc_self h.1.1, Ioo_subset_Icc_self h.1.2⟩, ?_, ?_⟩
  · show -1 ≤ (D.plaque c s).2.2
    linarith [h.2.1]
  · show (D.plaque c s).2.2 ≤ 2
    linarith [h.2.2]

variable {σ : S.index ≃ S'.index} {h : DiscHomeo σ} {F : B.carrier → B'.carrier}
  (hF : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, F (q (x, t)) = q' (readHomeo X X' h x, t))

include hF

/-- The homeomorphism is regular along a reversed figure. -/
theorem IsHandleMap.isLocalDiffeomorphAt_of_mem_cohandleFigure (hq : IsHandleMap G X Y B q r)
    (hq' : IsHandleMap G' X' Y' B' q' r) (ha : σ a = a') (hb : σ b = b') (K : Set S.index)
    (l : S.index → C) {V V' : C} (E : RibbonDiagramB C (.of (V', false)) (.of (V, true)))
    {x : B.carrier}
    (hx : x ∈ Sigma.fst '' (cohandleFigure X a b q K l r E).1 ∪
      ⋃ w ∈ (cohandleFigure X a b q K l r E).2, range w.1) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F x := by
  have hv : ∀ i : S.index, ∀ t ∈ Ioo (0 : ℝ) 1,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F (q (X.disc i 0, 1 - t)) := fun i t ht =>
    hq.isLocalDiffeomorphAt_vertical hF hq' i (p := ((0 : ℂ), 1 - t))
      ⟨mem_ball_self hq.radius_pos, by linarith [ht.2], by linarith [ht.1]⟩
  rcases hx with ⟨z, (hz | hz) | hz, rfl⟩ | hx
  · obtain ⟨_, ⟨i, -, rfl⟩, t, ht, _, -, _, -, _, rfl⟩ := hz
    exact hv i t ht
  · obtain ⟨p, hp, t, ht, _, -, _, -, _, rfl⟩ := hz
    rcases hp with rfl | rfl <;> exact hv _ t ⟨by linarith [ht.1], ht.2⟩
  · obtain ⟨z, hz, rfl⟩ := hz
    exact hq.isLocalDiffeomorphAt_arcChart hF hq' ha hb
      (flipHeight_mem_column (columnSlab_subset_column hz.2))
  · obtain ⟨w, hw, s, rfl⟩ := mem_iUnion₂.1 hx
    rcases hw with (hw | hw) | hw
    · exact absurd hw (notMem_empty w)
    · exact absurd hw (notMem_empty w)
    · obtain ⟨w₀, hw₀, -, hs⟩ := hw
      obtain ⟨s', hs'⟩ :
          w.1 s ∈ range ((arcChart X a b q r ∘ CGP.UnitBall.flipHeight) ∘ w₀.1) :=
        hs.range_eq ▸ mem_range_self s
      rw [← hs']
      exact hq.isLocalDiffeomorphAt_arcChart hF hq' ha hb
        (flipHeight_mem_column (mem_column_of_mem_cocoupon hw₀ s'))

/-- **The figures of reversed handle cobordisms are natural.** -/
theorem IsHandleMap.map_cohandleFigure (hq : IsHandleMap G X Y B q (1 / 4))
    (hq' : IsHandleMap G' X' Y' B' q' (1 / 4)) (ha : σ a = a') (hb : σ b = b') {K : Set S.index}
    {K' : Set S'.index} (hK : σ '' K = K') {l : S.index → C} {l' : S'.index → C}
    (hl : ∀ i, l i = l' (σ i)) {V V' : C} (hV : l a = V) (hV' : l b = V')
    (E : RibbonDiagramB C (.of (V', false)) (.of (V, true))) :
    BordismFigure.map F (cohandleFigure X a b q K l (1 / 4) E) =
      cohandleFigure X' a' b' q' K' l' (1 / 4) E := by
  have hfeet : ({X.mark a V, X.mark b V'} : Set _) = (fun i => X.mark i (l i)) '' {a, b} := by
    rw [image_pair, hV, hV']
  have hfeet' : ({X'.mark a' V, X'.mark b' V'} : Set _) =
      (fun j => X'.mark j (l' j)) '' (σ '' {a, b}) := by
    rw [image_pair, image_pair, ← hl, ← hl, hV, hV', ha, hb]
  have hmap : ∀ A A' : BordismFigure C B.carrier,
      BordismFigure.map F (A ⊔ A') = BordismFigure.map F A ⊔ BordismFigure.map F A' :=
    fun A A' => Prod.ext (image_union _ _ _) (image_union _ _ _)
  have hv : ∀ (M : Set S.index) {I J : Set ℝ}, I ⊆ Ioo 0 1 → (∀ t, t ∈ I ↔ 1 - t ∈ J) →
      BordismFigure.map F
          (verticalPart ((fun i => X.mark i (l i)) '' M) J fun t x => q (x, 1 - t)) =
        verticalPart ((fun j => X'.mark j (l' j)) '' (σ '' M)) J fun t x => q' (x, 1 - t) := by
    intro M I J hI hIJ
    have e : ∀ {S₀ T₀ : ParametrizedSurface} {a₀ b₀ : S₀.index} {G₀ : Gluing S₀ a₀ b₀ T₀}
        {X₀ : SmoothModel S₀} {Y₀ : SmoothModel T₀} {B₀ : BordismB X₀.surface Y₀.surface}
        {q₀ : X₀.surface.carrier × ℝ → B₀.carrier}, IsHandleMap G₀ X₀ Y₀ B₀ q₀ (1 / 4) →
        ∀ (M₀ : Set S₀.index) (l₀ : S₀.index → C),
        verticalPart ((fun i => X₀.mark i (l₀ i)) '' M₀) J (fun t x => q₀ (x, 1 - t)) =
          (negTangent '' (verticalPart ((fun i => X₀.mark i (l₀ i)) '' M₀) I
            fun t x => q₀ (x, t)).1, ∅) := fun h₀ M₀ l₀ =>
      Prod.ext (h₀.image_negTangent_verticalPart
        (fun p hp => by obtain ⟨i, -, rfl⟩ := hp; exact ⟨i, _, rfl⟩) hI hIJ).symm rfl
    rw [e hq, e hq', map_image_negTangent,
      hq.map_verticalPart hF hq' M (fun i _ => hl i) hI]
  have hcomp : ∀ p ∈ column, F ∘ arcChart X a b q (1 / 4) ∘ CGP.UnitBall.flipHeight =ᶠ[𝓝 p]
      arcChart X' a' b' q' (1 / 4) ∘ CGP.UnitBall.flipHeight :=
    fun p hp => (((contDiff_arcPlace _).continuous.comp
      CGP.UnitBall.contDiff_flipHeight.continuous).tendsto p).eventually
      (eventually_apply_arc hF ha hb
        ⟨ball_subset_ball (by norm_num)
          (arcPlace_mem hq.radius_pos (flipHeight_mem_column hp)).1,
          (arcPlace_mem hq.radius_pos (flipHeight_mem_column hp)).2⟩)
  have hchart : ∀ p ∈ column, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
      (arcChart X a b q (1 / 4) ∘ CGP.UnitBall.flipHeight) p := fun p hp =>
    (((hq.regular_arc _ (arcPlace_mem hq.radius_pos (flipHeight_mem_column hp))).mdifferentiableAt
      (n := ∞) (by simp)).comp (CGP.UnitBall.flipHeight p)
      ((contDiff_arcPlace _).differentiable (by simp) _).mdifferentiableAt).comp p
      (hasFDerivAt_flipHeight p).differentiableAt.mdifferentiableAt
  unfold cohandleFigure
  rw [hmap, hmap, hfeet, hfeet',
    hv K (I := Ioo 0 1) (J := Ioo 0 1) Subset.rfl
      (fun t => ⟨fun ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      fun ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩),
    hv {a, b} (I := Ioc 0 (1 / 4)) (J := Ico (3 / 4) 1) (fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
      (fun t => ⟨fun ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        fun ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩), hK,
    map_figureImage (arcChart X a b q (1 / 4) ∘ CGP.UnitBall.flipHeight) F (columnFigure E)
      (fun z hz => hchart _ (columnSlab_subset_column hz.2))
      (fun z hz => (hq.isLocalDiffeomorphAt_arcChart hF hq' ha hb
        (flipHeight_mem_column (columnSlab_subset_column hz.2))).mdifferentiableAt (n := ∞)
          (by simp))]
  congr 1
  refine Prod.ext (image_congr fun z hz => ?_) (Set.ext fun w => ?_)
  · have e := hcomp _ (columnSlab_subset_column hz.2)
    refine figurePoint_ext e.self_of_nhds ?_ ?_ _ <;> (rw [e.mfderiv_eq]; rfl)
  · refine exists_congr fun w₀ => and_congr_right fun hw₀ => and_congr_right fun _ => ?_
    rw [show (F ∘ arcChart X a b q (1 / 4) ∘ CGP.UnitBall.flipHeight) ∘ w₀.1 =
        (arcChart X' a' b' q' (1 / 4) ∘ CGP.UnitBall.flipHeight) ∘ w₀.1 from
      funext fun s => (hcomp _ (mem_column_of_mem_cocoupon hw₀ s)).self_of_nhds]

omit hF

variable {lS : S.index → C} {l : T.index → C} {V V' : C}
  {E : RibbonDiagramB C (.of (V', false)) (.of (V, true))}
  {W : DecoratedCobordism (Y.decorate l) (X.decorate lS)}

/-- Reversed handle cobordisms are admissible, every component meeting the incoming end. -/
theorem IsCohandle.isAdmissible (hW : IsCohandle G X Y E W) : W.IsAdmissible := fun w hw => by
  obtain ⟨-, -, -, -, q, hq, -⟩ := hW
  obtain ⟨y, hy⟩ := hq.exists_outEnd_mem_connectedComponent w
  exact absurd hw (not_disjoint_iff.2 ⟨_, hy, y, rfl⟩)

/-- A reversed handle cobordism carries the Lagrangian subspaces. -/
theorem IsCohandle.carriesLagrangians (hW : IsCohandle G X Y E W) : CarriesLagrangians W := by
  obtain ⟨-, -, -, -, q, hq, -⟩ := hW
  exact ⟨hq.carried_lagrangian_eq.2, hq.carried_lagrangian_eq.1⟩

omit lS l W in
/-- **Reversed handle cobordisms commute with compatible morphisms.** -/
theorem IsCohandle.cylinderMor_square {f : Morphism S S'} {g : Morphism T T'}
    {hf : S.surface.carrier ≃ₜ S'.surface.carrier} {hg : T.surface.carrier ≃ₜ T'.surface.carrier}
    (hfr : f.IsRepresentedBy hf) (hgr : g.IsRepresentedBy hg)
    (hbody : ∀ x ∈ S.body, hg (G.toFun x) = G'.toFun (hf x)) (ha : f.perm a = a')
    (hb : f.perm b = b') (hkeep : ∀ j, f.perm (G.keep j) = G'.keep (g.perm j))
    (hweight : g.weight = f.weight) {lS' : S'.index → C} {l' : T'.index → C}
    {W : DecoratedCobordism (Y.decorate fun j => l' (g.perm j))
      (X.decorate fun i => lS' (f.perm i))}
    {W' : DecoratedCobordism (Y'.decorate l') (X'.decorate lS')} (hW : IsCohandle G X Y E W)
    (hW' : IsCohandle G' X' Y' E W') :
    cylinderMor Y Y' g l' ≫
        Cob.homMk (S := (⟨Y'.decorate l'⟩ : Cob (cobordismLaws C))) (T := ⟨X'.decorate lS'⟩) W'
          hW'.isAdmissible =
      Cob.homMk (S := (⟨Y.decorate fun j => l' (g.perm j)⟩ : Cob (cobordismLaws C)))
          (T := ⟨X.decorate fun i => lS' (f.perm i)⟩) W hW.isAdmissible ≫
        cylinderMor X X' f lS' := by
  obtain ⟨hh, hhf⟩ := hfr
  obtain ⟨kh, khg⟩ := hgr
  obtain ⟨d, A, hd, hA⟩ := exists_cylinder_represents X X' ⟨hf, hh⟩ f.weight lS'
  obtain ⟨e, A₁, he, hA₁⟩ := exists_cylinder_represents Y Y' ⟨hg, kh⟩ g.weight l'
  rw [cylinderMor_eq_homMk f lS' hhf hd hA, cylinderMor_eq_homMk g l' khg he hA₁]
  have had := hW.isAdmissible
  have had' := hW'.isAdmissible
  have hL := hW.carriesLagrangians
  have hL' := hW'.carriesLagrangians
  obtain ⟨hV, hV', -, hw, q, hq, hfig⟩ := hW
  obtain ⟨-, -, -, hw', q', hq', hfig'⟩ := hW'
  obtain ⟨F, hF⟩ := hq.exists_homeomorph hq' ⟨hf, hh⟩ ha hb
  have hK : f.perm '' range G.keep = range G'.keep := by
    rw [← range_comp, show f.perm ∘ G.keep = G'.keep ∘ g.perm from funext hkeep,
      g.perm.surjective.range_comp]
  obtain ⟨δ, hδ, hin⟩ := hq.eq_inCollar
  obtain ⟨δ', hδ', hin'⟩ := hq'.eq_inCollar
  obtain ⟨η, hη, hout⟩ := hq.eq_outCollar
  obtain ⟨η', hη', hout'⟩ := hq'.eq_outCollar
  have hm : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) (1 / 4) → z ∈ closedBall (0 : ℂ) 1 := fun hz =>
    ball_subset_closedBall (ball_subset_ball (by norm_num) hz)
  refine homMk_square_of_homeomorph had had' hL hL' he.preserves (he.image_marks l')
    hd.preserves (hd.image_marks lS') F ?_ ?_ ?_ ?_ ?_ hA₁ hA ?_
  · rw [SmoothModel.image_pt_marks]
    refine he.isEndMatched (hq.apply_outEnd hq' (k := ⟨hg, kh⟩) hbody hkeep hF) hq.radius_pos
      hq.radius_le (lt_min (lt_min hη hη') one_pos) fun j z hz t ht => ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ : (t < η ∧ t < η') ∧ t < 1 := by simpa [lt_min_iff] using ht.2
    refine (congrArg F (hout j z hz t ⟨ht.1, h1⟩).symm).trans
      ((hF _ (1 - t) ⟨by linarith, by linarith [ht.1]⟩).trans ?_)
    rw [readHomeo_disc _ _ (hm hz)]
    show q' (X'.disc (f.perm (G.keep j)) z, 1 - t) = _
    rw [hkeep]
    exact hout' _ z hz t ⟨ht.1, h2⟩
  · rw [SmoothModel.image_pt_marks]
    refine hd.isEndMatched (hq.apply_inEnd hq' hF) hq.radius_pos hq.radius_le
      (lt_min (lt_min hδ hδ') one_pos) fun i z hz t ht => ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ : (t < δ ∧ t < δ') ∧ t < 1 := by simpa [lt_min_iff] using ht.2
    refine (congrArg F (hin i z hz t ⟨ht.1, h1⟩).symm).trans ((hF _ t ⟨ht.1, h3.le⟩).trans ?_)
    rw [readHomeo_disc _ i (hm hz)]
    exact hin' _ z hz t ⟨ht.1, h2⟩
  · intro x hx hi
    rcases hx with (hx | ⟨y, -, rfl⟩) | ⟨y, -, rfl⟩
    · rw [CobordismGraph.iUnion_chart_image_support_eq, hfig] at hx
      exact hq.isLocalDiffeomorphAt_of_mem_cohandleFigure hF hq' ha hb _ _ E hx
    all_goals
      refine absurd hi ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 ?_)
      show _ ∈ (𝓡∂ (2 + 1)).boundary W.toBordismB.carrier
      rw [← W.toBordismB.range_boundaryMap]
      simp [BordismB.boundaryMap, BordismB.inEnd, BordismB.outEnd]
  · rw [hfig, hfig']
    exact hq.map_cohandleFigure hF hq' ha hb hK (fun _ => rfl) hV hV' E
  · intro w hw
    obtain ⟨y, hy⟩ := hq.exists_outEnd_mem_connectedComponent w
    exact disjoint_left.1 hw hy (Or.inl ⟨y, rfl⟩)
  · rw [hw, hw', hweight]; ring

end BordismPresentation.ModularFunctor

end
