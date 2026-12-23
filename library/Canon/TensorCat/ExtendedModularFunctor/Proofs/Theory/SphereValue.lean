/-
The value of a graph drawn in a slab of the 3-sphere.
-/
import Canon.DGGPR.Proofs.StateSpace.Pairing.RowCut
import Canon.Lemmas.CGP.SphereGraphMap
import Canon.Lemmas.CGP.SpherePresentation
import Canon.Lemmas.RibbonDiagram.RowDuality
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Value
import Canon.Lyubashenko.Proofs.Bichrome.CutPresentation
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory.RespectsEval
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory.SlabStraighten

/-!
# The value of a graph in the 3-sphere

A closed cobordism on the 3-sphere that shows a diagram in an embedded slab has the value `D⁻¹`
times the value of the diagram in the ribbon category; for the drawing of a composite through a
row this is the trace at the row of the reversed composite.

## Main results

* `BordismPresentation.ModularFunctor.HasInvariantValue.value_sphere_smul_id`,
  `BordismPresentation.ModularFunctor.HasInvariantValue.value_sphere_of_presentedVal_eq`: any
  diagram.
* `BordismPresentation.ModularFunctor.HasInvariantValue.value_sphere_of_isPresentedBy`: the
  graph need only be deformable to the drawing.
* `BordismPresentation.ModularFunctor.HasInvariantValue.value_sphere`.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set Filter Metric
open TensorCat

noncomputable section

namespace BordismPresentation.ModularFunctor

section Image

variable {C : Type 1} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M]

/-- The image of a figure depends only on the map near its points. -/
theorem image_congr_of_eventuallyEq [Category.{0} C] {f g : ℝ × ℝ × ℝ → M} (F : Figure C)
    (h₁ : ∀ z ∈ F.1, f =ᶠ[𝓝 z.1] g) (h₂ : ∀ w ∈ F.2, ∀ q, f (w.1 q) = g (w.1 q)) :
    Figure.image J f F = Figure.image J g F := by
  refine Prod.ext (image_congr fun z hz => ?_) (Set.ext fun w => ?_)
  · rw [(h₁ z hz).mfderiv_eq, (h₁ z hz).eq_of_nhds]
  · exact exists_congr fun w₀ => and_congr_right fun hw₀ => by
      rw [show f ∘ w₀.1 = g ∘ w₀.1 from funext (h₂ w₀ hw₀)]

end Image

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)]

omit [Fintype (TensorCat.SimpleClass C)] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [RigidCategory C] in
/-- A row with an end is admissible when all objects are projective. -/
theorem adm_of_ends_ne_nil (hP : AllProjective C) :
    ∀ {R : FreeMonoidalCategory (C × Bool)}, RibbonDiagramB.ends R ≠ [] →
      RibbonDiagramB.Adm (isProjective C) R
  | FreeMonoidalCategory.of p, _ => hP p.1
  | FreeMonoidalCategory.unit, h => absurd rfl h
  | FreeMonoidalCategory.tensor X Y, h => by
    by_cases hX : RibbonDiagramB.ends X = []
    · exact Or.inr (adm_of_ends_ne_nil hP fun hY => h (by simp [RibbonDiagramB.ends, hX, hY]))
    · exact Or.inl (adm_of_ends_ne_nil hP hX)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- A closed cobordism on the 3-sphere whose graph lies in an embedded slab has the value `D⁻¹`
times a cut value of the diagram there. -/
theorem HasInvariantValue.exists_isCutValueAt_value_sphere (h : IsModular ℂ θ)
    {I : InvariantData θ} {D : ℂ}
    {T : GraphTheory C} (hT : HasInvariantValue I D T)
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (hX : X.IsAdmissible) (hw : X.weight = 0)
    (e : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (he : X.toBordismB.orientation.Preserves (Manifold.sphereOrientation 3) e)
    {χ : ℝ × ℝ × ℝ → X.toBordismB.carrier}
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ coneSlab) (hinj : InjOn χ coneSlab)
    (hpos : ∀ p ∈ coneSlab, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
      spaceOrientation).PreservesAt X.toBordismB.orientation χ p)
    {G : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hG : X.graph.figure = Figure.image (𝓡∂ (2 + 1)) χ G.figure)
 :
    ∃ (V : C) (x : ℂ), Lyubashenko.IsCutValueAt ℂ θ I.isCoend
      (regularElement ℂ θ I.leg) I.modTrace G
        (fun i : Fin 0 => i.elim0) V x ∧
      T.value (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (T := 𝟙_ _) X hX) = D⁻¹ * x := by
  obtain ⟨Z, hZ, hval⟩ := hT.exists_value_homMk
  have hsupp : G.support ⊆ coneSlab := fun p hp =>
    (support_subset_openCube_of_pts_eq_empty G rfl rfl hp).2
  obtain ⟨g, hgo, hg⟩ := exists_diffeomorph_eq_stereo (χ := e ∘ χ)
    (e.contMDiff.comp_contMDiffOn hχ) (e.injective.comp_injOn hinj)
    (fun p hp => (he _).comp (hpos p hp) ((e.contMDiff _).mdifferentiableAt (by simp))
      ((hχ.contMDiffAt (isOpen_coneSlab.mem_nhds hp)).mdifferentiableAt (by simp)))
    G.isCompact_support hsupp
  set F := e.trans g
  have hF : X.toBordismB.orientation.Preserves (Manifold.sphereOrientation 3) F :=
    Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun x =>
      (hgo (e x)).comp (he x) (g.contMDiff.mdifferentiable (by simp) _)
        (e.contMDiff.mdifferentiable (by simp) _)
  have hFs : (Manifold.sphereOrientation 3).Preserves X.toBordismB.orientation F.symm :=
    Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun y =>
      (hF (F.symm y)).of_comp_left
        (((Manifold.sphereOrientation 3).preservesAt_id y).congr_of_eventuallyEq
          (Eventually.of_forall fun x => (F.apply_symm_apply x).symm))
        (F.contMDiff.mdifferentiable (by simp) _)
        (F.symm.contMDiff.mdifferentiable (by simp) _)
  have hfig : ((sphereGraph G).mapDiffeomorph F.symm hFs).figure = X.graph.figure := by
    rw [hG]
    refine (Figure.image_diffeomorph_comp (fun p : ℝ × ℝ × ℝ =>
      Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) F.symm G.figure).symm.trans ?_
    have key : ∀ p ∈ G.support, (⇑F.symm ∘ fun p : ℝ × ℝ × ℝ =>
        Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) =ᶠ[𝓝 p] χ := fun p hp => by
      filter_upwards [hg p hp] with q hq
      exact (congrArg F.symm hq.symm).trans (F.symm_apply_apply (χ q))
    refine image_congr_of_eventuallyEq G.figure
      (fun z hz => key _ (G.fst_mem_support_of_mem_figure hz)) ?_
    rintro _ ⟨c, rfl⟩ q
    exact (key _ (G.plaque_mem_support c q.2)).eq_of_nhds
  have : Nonempty X.toBordismB.carrier :=
    ⟨e.symm (Knot.stereoInv (0 : EuclideanSpace ℝ (Fin 3)))⟩
  have hc : ConnectedSpace X.toBordismB.carrier := by
    have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      isConnected_iff_connectedSpace.1 (isConnected_sphere (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
    exact e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨T', hT', hex, hval'⟩ := hZ.closed X hX hc
  obtain ⟨s, hs, hsP⟩ := Spanning.exists_projective_strand hX hT'
  obtain ⟨_, hpair, -⟩ := hex s hs hsP
  obtain rfl : T' = (sphereGraph G).mapDiffeomorph F.symm hFs :=
    InManifold.ext_figure (Eq.trans hT' hfig.symm)
  obtain ⟨ρ⟩ : Nonempty (Fin G.graph.ribbons) := by
    have : IsEmpty (DecoratedSurface.empty : DecoratedSurface C).surface.carrier :=
      inferInstanceAs (IsEmpty (BordismB.ClosedOrientedManifold.empty 2).carrier)
    obtain ⟨z, hz, -, -⟩ := (DecoratedCobordism.isAdmissible_iff X).1 hX
      (Classical.arbitrary _) (by rw [range_eq_empty]; exact disjoint_empty _)
    rw [hG] at hz
    obtain ⟨_, ⟨ρ, -⟩, -⟩ := hz
    exact ⟨ρ⟩
  have hρ : isProjective C (G.colouring.ribbon ρ) := allProjective h _
  obtain ⟨x, hx⟩ := Lyubashenko.Bichrome.exists_isCutValueAt ℂ h.1.2 I.isCoend
    (regularElement ℂ θ I.leg) I.modTrace (G := G) (κ := fun i : Fin 0 => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (r := ρ) (fun ⟨i, _⟩ => i.elim0) hρ I.isNonzeroIntegral
    I.isTrace
  refine ⟨_, x, hx, ?_⟩
  rw [hval X hX, hval' _ (D ^ (-1 : ℤ) * x) ⟨hpair, 0, CGP.emptyLink, CGP.emptyTube, _, G, _, x,
      (CGP.isSurgeryPresentation_sphereGraph G _).comp_diffeomorph F.symm hFs, hx, by
        simp [Matrix.signature, Matrix.posInertia_of_isEmpty, Matrix.negInertia_of_isEmpty]⟩,
    hw]
  simp

omit [MonoidalLinear ℂ C] in
/-- **The value of a graph in the 3-sphere, in the ribbon category.**  A closed cobordism on the
3-sphere whose graph lies in an embedded slab has the value `D⁻¹` times the value of the diagram
there. -/
theorem HasInvariantValue.value_sphere_smul_id (h : IsModular ℂ θ) {I : InvariantData θ} {D : ℂ}
    {T : GraphTheory C} (hT : HasInvariantValue I D T)
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (hX : X.IsAdmissible) (hw : X.weight = 0)
    (e : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (he : X.toBordismB.orientation.Preserves (Manifold.sphereOrientation 3) e)
    {χ : ℝ × ℝ × ℝ → X.toBordismB.carrier}
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ coneSlab) (hinj : InjOn χ coneSlab)
    (hpos : ∀ p ∈ coneSlab, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
      spaceOrientation).PreservesAt X.toBordismB.orientation χ p)
    {G : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hG : X.graph.figure = Figure.image (𝓡∂ (2 + 1)) χ G.figure)

    (hA : (Boundary.empty : Boundary C).IsCentred) :
    T.value (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (T := 𝟙_ _) X hX) •
        𝟙 (Boundary.empty : Boundary C).evalObj = D⁻¹ • G.presentedVal h.1.2 hA hA := by
  obtain ⟨V, x, hx, hval⟩ := hT.exists_isCutValueAt_value_sphere h X hX hw e he hχ hinj hpos hG
  obtain ⟨-, -, hV, T₀, f, hS, hf, rfl⟩ := hx
  obtain ⟨G', hrec, D₀, hD₀, hdef⟩ := hS Fin.elim0
  have hGG : G.IsDeformableTo G' :=
    Diagram.isDeformableTo_of_figure_eq ((Diagram.isRecolouring_zero_iff G G' _ _).1 hrec).symm
  rw [hval, mul_smul, (hdef.trans hGG.symm).symm.presentedVal_eq h.1.2 hA hA]
  refine congrArg (D⁻¹ • ·) ?_
  refine Eq.trans ?_ (RibbonDiagramB.hasValue_presentedVal h.1.2
    (X := FreeMonoidalCategory.unit) (Y := FreeMonoidalCategory.unit) _ D₀ hD₀).symm
  rw [RibbonDiagramB.eval_closure_row h.1.2]
  have hv : ((λ_ V).inv ≫ (Lyubashenko.powPoint (regularElement ℂ θ I.leg) 0 ▷ V) ≫ f : V ⟶ V) =
      RibbonDiagramB.eval θ ((Lyubashenko.bottomArcs 0 Fin.elim0 V).comp (T₀ Fin.elim0)) := by
    change (λ_ V).inv ≫ (𝟙 (𝟙_ C) ▷ V) ≫ f = 𝟙 V ≫ RibbonDiagramB.eval θ (T₀ Fin.elim0)
    rw [← hf Fin.elim0, MonoidalCategory.id_whiskerRight]
    exact (congrArg ((λ_ V).inv ≫ ·) (Category.id_comp f)).trans (Category.id_comp _).symm
  erw [← hv, ← I.trace_smul_id ⟨V, hV⟩, Linear.smul_comp, Linear.comp_smul]
  exact congrArg _ ((congrArg _ (Category.id_comp _)).trans (Iso.hom_inv_id _)).symm

omit [MonoidalLinear ℂ C] in
/-- A closed cobordism on the 3-sphere whose graph lies in an embedded slab, where its value is
`z` times the identity, has the value `D⁻¹ * z`. -/
theorem HasInvariantValue.value_sphere_of_presentedVal_eq (h : IsModular ℂ θ)
    {I : InvariantData θ} {D : ℂ}
    {T : GraphTheory C} (hT : HasInvariantValue I D T)
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (hX : X.IsAdmissible) (hw : X.weight = 0)
    (e : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (he : X.toBordismB.orientation.Preserves (Manifold.sphereOrientation 3) e)
    {χ : ℝ × ℝ × ℝ → X.toBordismB.carrier}
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ coneSlab) (hinj : InjOn χ coneSlab)
    (hpos : ∀ p ∈ coneSlab, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
      spaceOrientation).PreservesAt X.toBordismB.orientation χ p)
    {G : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hG : X.graph.figure = Figure.image (𝓡∂ (2 + 1)) χ G.figure)

    (hA : (Boundary.empty : Boundary C).IsCentred) {z : ℂ}
    (hz : G.presentedVal h.1.2 hA hA = z • 𝟙 _) :
    T.value (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (T := 𝟙_ _) X hX) = D⁻¹ * z := by
  have := h.1.1
  have h1 : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  have hne : (𝟙 (Boundary.empty : Boundary C).evalObj : _) ≠ 0 := fun h0 => id_nonzero (𝟙_ C) <| by
    let e := RibbonDiagramB.rowEval (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))
    refine (e.inv_hom_id.symm.trans (congrArg (e.inv ≫ ·) (Category.id_comp e.hom).symm)).trans ?_
    erw [h0, Limits.zero_comp, Limits.comp_zero]
    rfl
  refine smul_left_injective ℂ hne ?_
  change _ • _ = _ • _
  rw [hT.value_sphere_smul_id h X hX hw e he hχ hinj hpos hG hA, hz, smul_smul]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **The value of a graph in the 3-sphere.**  A closed cobordism on the 3-sphere whose graph
lies in an embedded slab and is deformable there to the drawing of `a` followed by `b` has the
value `D⁻¹` times the trace of `b` followed by `a`. -/
theorem HasInvariantValue.value_sphere_of_isPresentedBy (h : IsModular ℂ θ)
    {I : InvariantData θ} {D : ℂ}
    {T : GraphTheory C} (hT : HasInvariantValue I D T)
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (hX : X.IsAdmissible) (hw : X.weight = 0)
    (e : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (he : X.toBordismB.orientation.Preserves (Manifold.sphereOrientation 3) e)
    {χ : ℝ × ℝ × ℝ → X.toBordismB.carrier}
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ coneSlab) (hinj : InjOn χ coneSlab)
    (hpos : ∀ p ∈ coneSlab, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
      spaceOrientation).PreservesAt X.toBordismB.orientation χ p)
    {G : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hG : X.graph.figure = Figure.image (𝓡∂ (2 + 1)) χ G.figure)
    {R : FreeMonoidalCategory (C × Bool)} (hR : RibbonDiagramB.ends R ≠ [])
    (a : RibbonDiagramB C FreeMonoidalCategory.unit R)
    (b : RibbonDiagramB C R FreeMonoidalCategory.unit) (hab : G.IsPresentedBy (a.comp b)) :
    T.value (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (T := 𝟙_ _) X hX) =
      D⁻¹ * I.modTrace ⟨RibbonDiagramB.obj R, allProjective h _⟩
        (RibbonDiagramB.eval θ b ≫ RibbonDiagramB.eval θ a) := by
  obtain ⟨V, x, hx, hval⟩ := hT.exists_isCutValueAt_value_sphere h X hX hw e he hχ hinj hpos hG
  rw [hval, Lyubashenko.cutValue_eq_trace_row ℂ I.isTrace
    (adm_of_ends_ne_nil (allProjective h) hR) a b hab hx]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **The value of a graph in the 3-sphere.**  A closed cobordism on the 3-sphere whose graph is
the drawing of `a` followed by `b` in an embedded slab has the value `D⁻¹` times the trace of `b`
followed by `a`. -/
theorem HasInvariantValue.value_sphere (h : IsModular ℂ θ) {I : InvariantData θ} {D : ℂ}
    {T : GraphTheory C} (hT : HasInvariantValue I D T)
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (hX : X.IsAdmissible) (hw : X.weight = 0)
    (e : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (he : X.toBordismB.orientation.Preserves (Manifold.sphereOrientation 3) e)
    {χ : ℝ × ℝ × ℝ → X.toBordismB.carrier}
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ coneSlab) (hinj : InjOn χ coneSlab)
    (hpos : ∀ p ∈ coneSlab, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
      spaceOrientation).PreservesAt X.toBordismB.orientation χ p)
    {G : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hG : X.graph.figure = Figure.image (𝓡∂ (2 + 1)) χ G.figure)
    {R : FreeMonoidalCategory (C × Bool)} (hR : RibbonDiagramB.ends R ≠ [])
    (a : RibbonDiagramB C FreeMonoidalCategory.unit R)
    (b : RibbonDiagramB C R FreeMonoidalCategory.unit) (hab : G.figure = (a.comp b).figure) :
    T.value (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (T := 𝟙_ _) X hX) =
      D⁻¹ * I.modTrace ⟨RibbonDiagramB.obj R, allProjective h _⟩
        (RibbonDiagramB.eval θ b ≫ RibbonDiagramB.eval θ a) :=
  hT.value_sphere_of_isPresentedBy h X hX hw e he hχ hinj hpos hG hR a b
    ⟨G, hab, Diagram.IsDeformableTo.refl G⟩

end BordismPresentation.ModularFunctor

end
