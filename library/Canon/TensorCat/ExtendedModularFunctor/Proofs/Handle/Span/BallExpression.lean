/-
A closed expression in a cube multiplies the map of a cobordism by its evaluation.
-/
import Canon.DGGPR.Proofs.Local.FamilyParts
import Canon.DGGPR.Proofs.Local.StrandCube
import Canon.Lemmas.RibbonGraph.StackIsotopy
import Canon.Lemmas.Skein.RibbonSkein.Local
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.ColumnRods
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.FreeBall
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.RowSpan

/-!
# A closed expression in a cube

When two cobordisms are one cobordism but for a closed expression in a cube, the map of the one
with the expression is the evaluation times the map of the other.  For closed connected
cobordisms the cube is moved beside a strand of the graph, where the strand with the expression is
a member of a cube family with ends; the general case is reduced to this one.

## Main results

* `BordismPresentation.ModularFunctor.RespectsEval.map_eq_smul_of_closed`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB DGGPR DGGPR.Spanning Set Filter

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The map of space given by a block that only squeezes the second coordinate. -/
theorem sideTube_apply (b h : ℝ) (p : ℝ × ℝ × ℝ) :
    Block.tube (fun _ => Block.rect 0 1 b h) p = (p.1, b + h * p.2.1, p.2.2) := by
  simp [Block.tube, Block.app_rect]

/-- Its differential. -/
theorem fderiv_sideTube (b h : ℝ) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (Block.tube fun _ => Block.rect 0 1 b h) p v = (v.1, h * v.2.1, v.2.2) := by
  simp [(Block.hasFDerivAt_tube_const _ p).fderiv, Block.linTube_apply, Block.lin_rect]

/-- The points of a closed expression lie in the open cube. -/
theorem mem_openCube_of_closed
    (u : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    (∀ z ∈ u.figure.1, z.1 ∈ openCube) ∧ ∀ w ∈ u.figure.2, ∀ q, w.1 q ∈ openCube := by
  obtain ⟨D, hD⟩ := RibbonDiagramB.isDrawn u
  rw [← hD]
  refine ⟨fun z hz => ?_, fun w hw q => ?_⟩
  · rcases mem_openCube_or_face D (D.fst_mem_support_of_mem_figure hz) with h | ⟨top, b, hb, -⟩
    · exact h
    · cases top <;> exact absurd hb (notMem_empty b)
  · rcases mem_openCube_or_face D (D.apply_mem_support_of_mem_figure hw q) with
      h | ⟨top, b, hb, -⟩
    · exact h
    · cases top <;> exact absurd hb (notMem_empty b)

/-- The column of a closed expression is its figure. -/
theorem columnFigure_closed
    (u : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    columnFigure u = u.figure := by
  refine Prod.ext ?_ rfl
  simp only [columnFigure, RibbonDiagramB.boundary]
  ext z
  constructor
  · rintro ⟨(⟨_, ⟨b, hb, -⟩, -⟩ | h) | ⟨_, ⟨b, hb, -⟩, -⟩, -⟩
    exacts [absurd hb (notMem_empty b), h, absurd hb (notMem_empty b)]
  · exact fun h => ⟨Or.inl (Or.inr h), closedCube_subset_columnSlab
      (Replace.openCube_subset_closedCube ((mem_openCube_of_closed u).1 z h))⟩

/-- The column of the empty row is empty. -/
theorem columnFigure_id_unit :
    columnFigure (RibbonDiagramB.id
      (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))) = ⊥ := by
  rw [columnFigure_closed]
  refine Prod.ext (eq_empty_of_forall_notMem ?_) rfl
  rintro z ⟨b, hb, -⟩
  exact notMem_empty b hb

variable [Preadditive C] [Linear ℂ C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {θ : 𝟭 C ≅ 𝟭 C} {Th : GraphTheory C}
  {u : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit} {c : ℂ}

/-- **A closed expression in a closed connected cobordism.** -/
theorem RespectsEval.value_eq_mul_of_connected (h : RespectsEval θ Th)
    (hu : RibbonDiagramB.eval θ u = c • 𝟙 _)
    {P : Bool → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty}
    (hP : IsCubeFamily P fun b => bif b then u else RibbonDiagramB.id FreeMonoidalCategory.unit)
    (hA : ∀ b, (P b).IsAdmissible) (hconn : ConnectedSpace (P false).toBordismB.carrier) :
    Th.value (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (T := 𝟙_ _) (P true) (hA true)) =
      c * Th.value
        (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (T := 𝟙_ _) (P false) (hA false)) := by
  obtain ⟨B, χ, U, rest₀, n, hfam₀⟩ := hP
  obtain ⟨ψt, hψt, hnt, hmt⟩ := hfam₀.member true
  obtain ⟨ψf, hψf, hnf, hmf⟩ := hfam₀.member false
  simp only [cond_true, columnFigure_closed u] at hmt
  simp only [cond_false, columnFigure_id_unit] at hmf
  set p₀ : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, 1 / 2)
  -- a strand
  obtain ⟨hne, ρ, s, hs, -, -⟩ := hA false (ψf.symm (χ p₀))
    (disjoint_right.2 fun _ ⟨p, _⟩ => isEmptyElim p)
  obtain ⟨χ₁, U₁, rest, hcube, -⟩ := exists_isCubeFamilyIn_strand (P false) hne ρ hs
  obtain ⟨ψ₁, hψ₁, hn₁, hm⟩ := hcube.member ()
  set a : C × Bool := ((P false).graph.diagram.colouring.ribbon ρ, true)
  set G := (P false).graph.map ψ₁ hψ₁
  have hG : G.figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ₁
      (columnFigure (RibbonDiagramB.id (FreeMonoidalCategory.of a))) :=
    ((P false).graph.figure_map ψ₁ hψ₁).trans hm
  have hoffG : ∀ x, (∀ z ∈ G.figure.1, z.1 ≠ x) → (∀ w ∈ G.figure.2, ∀ q, w.1 q ≠ x) →
      x ∉ G.support := by
    intro x h1 h2 hx
    rcases hx with (hx | ⟨s', -, -⟩) | ⟨s', -, -⟩
    · rw [G.iUnion_chart_image_support_eq] at hx
      rcases hx with ⟨z, hz, e⟩ | hx
      · exact h1 z hz e
      · obtain ⟨w, hw, q, e⟩ := mem_iUnion₂.1 hx
        exact h2 w hw q e
    · exact isEmptyElim s'
    · exact isEmptyElim s'
  -- the other bordism on the first one
  set φ := ψf.symm.trans ψ₁
  have hφ : CGP.IsBordismEquiv B (P false).toBordismB φ := hψf.symm.trans hψ₁
  have hdφ : ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) φ x := fun x =>
    φ.mdifferentiable (by simp) x
  have hrestφ : rest₀.map φ = G.figure := by
    have e : ((P false).graph.figure.map ψf).map φ = (P false).graph.figure.map ψ₁ := by
      rw [BordismFigure.map_map_of_mem _ _ _ (fun _ _ => ψf.mdifferentiable (by simp) _)
        (fun _ _ => hdφ _),
        show φ ∘ ψf = ψ₁ from funext fun x => congrArg ψ₁ (ψf.symm_apply_apply x)]
    rw [hmf, ← (P false).graph.figure_map ψ₁ hψ₁, show Figure.image (𝓡∂ (2 + 1)) χ
      (⊥ : Figure C) = ⊥ from Prod.ext (image_empty _)
        (eq_empty_of_forall_notMem fun w ⟨_, h0, _⟩ => h0), sup_bot_eq] at e
    exact e
  have hU₀ := hfam₀.isOpen
  have hd₀ : ∀ q ∈ U, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ q := fun q hq =>
    (hfam₀.contMDiffOn.contMDiffAt (hU₀.mem_nhds hq)).mdifferentiableAt (by simp)
  have hcU : closedCube ⊆ U := fun p hp =>
    hfam₀.column_subset (columnSlab_subset_column (closedCube_subset_columnSlab hp))
  have hfree : ∀ p ∈ closedCube, (φ ∘ χ) p ∉ G.support := by
    intro p hp
    refine hoffG _ (fun z hz e => ?_) fun w hw q e => ?_
    · rw [← hrestφ] at hz
      obtain ⟨z', hz', rfl⟩ := hz
      exact hfam₀.rest_ribbons z' hz'
        ⟨p, closedCube_subset_columnSlab hp, (φ.injective e).symm⟩
    · rw [← hrestφ] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      exact hfam₀.rest_coupons w' hw' q
        ⟨p, columnSlab_subset_column (closedCube_subset_columnSlab hp), (φ.injective e).symm⟩
  -- the place beside the strand
  set L := Block.tube fun _ => Block.lHalf
  set R := Block.tube fun _ => Block.rHalf
  set Q := Block.tube fun _ => Block.rect 0 1 (1 / 3) (2 / 3) with hQ
  set Pl := Block.tube fun _ => Block.rect 0 1 (2 / 3) (1 / 3) with hPl
  have hside : ∀ b h : ℝ, 0 ≤ b → 0 < h → b + h ≤ 1 →
      let f := Block.tube fun _ => Block.rect 0 1 b h
      ContDiff ℝ ∞ f ∧ Function.Injective f ∧ (∀ p,
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) f p) ∧
      MapsTo f column column ∧ MapsTo f columnSlab columnSlab := by
    intro b h hb hh hbh
    have hy : ∀ p : ℝ × ℝ × ℝ, (p.1, p.2.1) ∈ unitSquare →
        ((p.1, b + h * p.2.1) : ℝ × ℝ) ∈ unitSquare := fun p ⟨h1, h2, h3⟩ =>
      ⟨h1, show 0 ≤ b + h * p.2.1 by nlinarith, show b + h * p.2.1 ≤ 1 by nlinarith⟩
    refine ⟨Block.contDiff_tube_const _, fun p q e => ?_, fun p => ?_, fun p hp => ?_,
      fun p hp => ?_⟩
    · simp only [sideTube_apply, Prod.mk.injEq, add_right_inj, mul_right_inj' hh.ne'] at e
      exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)
    · exact preservesAt_space_of_det3_pos (by simp [fderiv_sideTube, det3, hh])
    all_goals
      rw [sideTube_apply]
      exact ⟨hy p hp.1, hp.2⟩
  obtain ⟨hQs, hQi, hQo, hQc, hQl⟩ :=
    hside (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hPs, hPi, hPo, -, hPlm⟩ :=
    hside (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num)
  have hU₁ := hcube.isOpen
  have hd₁ : ∀ q ∈ U₁, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ₁ q := fun q hq =>
    (hcube.contMDiffOn.contMDiffAt (hU₁.mem_nhds hq)).mdifferentiableAt (by simp)
  have hslab : columnSlab ⊆ U₁ := columnSlab_subset_column.trans hcube.column_subset
  have hcP : ∀ p ∈ closedCube, Pl p ∈ columnSlab := fun p hp =>
    hPlm (closedCube_subset_columnSlab hp)
  have hfree' : ∀ p ∈ closedCube, (χ₁ ∘ Pl) p ∉ G.support := by
    intro p hp
    have hPp := hcP p hp
    refine hoffG _ (fun z hz e => ?_) fun w hw q e => ?_
    · rw [hG] at hz
      rcases hz with hr | ⟨v, hv, rfl⟩
      · exact hcube.rest_ribbons _ hr ⟨Pl p, hPp, e.symm⟩
      · rw [columnFigure_id_point] at hv
        obtain ⟨t, ht, x, -, y', -, w', rfl⟩ := hv
        have e' := hcube.injOn (hslab (axis_mem_columnSlab ht)) (hslab hPp) e
        rw [hPl, sideTube_apply, Prod.mk.injEq, Prod.mk.injEq] at e'
        linarith [hp.1.2.1, e'.2.1]
    · rw [hG] at hw
      rcases hw with hr | ⟨v, hv, -⟩
      · exact hcube.rest_coupons _ hr q ⟨Pl p, columnSlab_subset_column hPp, e.symm⟩
      · rw [columnFigure_id_point] at hv
        exact notMem_empty v hv
  have hneG : G.nhd.Nonempty := hne
  obtain ⟨g, hg, hgfig, hgeq⟩ := exists_moveCube G hneG hU₀ hcU
    (φ.contMDiff.comp_contMDiffOn hfam₀.contMDiffOn) (φ.injective.comp_injOn hfam₀.injOn)
    (fun p hp => (hφ.1 _).comp (hfam₀.preservesAt p hp) (hdφ _) (hd₀ p hp)) hfree
    (hU₁.preimage hPs.continuous) (fun p hp => hslab (hcP p hp))
    (hcube.contMDiffOn.comp hPs.contMDiff.contMDiffOn fun p hp => hp)
    (fun p hp q hq e => hPi (hcube.injOn hp hq e))
    (fun p hp => (hcube.preservesAt _ hp).comp (hPo p) (hd₁ _ hp)
      (hPs.differentiable (by simp) p).mdifferentiableAt)
    hfree' (PreconnectedSpace.connectedComponent_eq_univ (φ (χ p₀)) ▸ mem_univ _)
  obtain ⟨hu1, hu2⟩ := mem_openCube_of_closed u
  have hucube : ∀ z ∈ u.figure.1, z.1 ∈ closedCube := fun z hz =>
    Replace.openCube_subset_closedCube (hu1 z hz)
  -- the two members
  set Xa : FreeMonoidalCategory (C × Bool) :=
    (FreeMonoidalCategory.of a).tensor FreeMonoidalCategory.unit
  set E : Bool → RibbonDiagramB C Xa Xa := fun b =>
    (RibbonDiagramB.id (FreeMonoidalCategory.of a)).tensor
      (bif b then u else RibbonDiagramB.id FreeMonoidalCategory.unit)
  have hQL : (columnFigure (RibbonDiagramB.id (FreeMonoidalCategory.of a))).map (Q ∘ L) =
      columnFigure (RibbonDiagramB.id (FreeMonoidalCategory.of a)) := by
    have hc : Q ∘ L = Block.tube fun _ => Block.rect 0 1 (1 / 3) (1 / 3) := funext fun p => by
      simp only [L, Function.comp_apply, hQ, Block.lHalf, sideTube_apply]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      show 1 / 3 + 2 / 3 * (0 + 1 / 2 * p.2.1) = 1 / 3 + 1 / 3 * p.2.1
      ring
    rw [hc, columnFigure_id_point]
    refine Prod.ext ((image_congr fun z hz => ?_).trans (image_id' _)) (image_empty _)
    obtain ⟨t, -, x, -, y', -, w, rfl⟩ := hz
    simp only [sideTube_apply, fderiv_sideTube]
    norm_num
  have hLs : Differentiable ℝ L := (Block.contDiff_tube_const _).differentiable (by simp)
  have hRs : Differentiable ℝ R := (Block.contDiff_tube_const _).differentiable (by simp)
  set χf := χ₁ ∘ Q with hχf
  have hdf : ∀ z ∈ columnSlab, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χf z := fun z hz =>
    (hd₁ _ (hslab (hQl hz))).comp z (hQs.differentiable (by simp) z).mdifferentiableAt
  have hX : Figure.image (𝓡∂ (2 + 1)) χf
      ((columnFigure (RibbonDiagramB.id (FreeMonoidalCategory.of a))).map L) =
      Figure.image (𝓡∂ (2 + 1)) χ₁
        (columnFigure (RibbonDiagramB.id (FreeMonoidalCategory.of a))) := by
    have hL : ∀ z ∈ (columnFigure (RibbonDiagramB.id (FreeMonoidalCategory.of a))).1,
        L z.1 ∈ columnSlab := fun z hz => by
      obtain ⟨⟨h1, h2⟩, h3⟩ := hz.2
      show Block.tube (fun _ => Block.lHalf) z.1 ∈ columnSlab
      rw [Block.lHalf, sideTube_apply]
      exact ⟨⟨h1, by linarith [h2.1], by linarith [h2.2]⟩, h3⟩
    rw [figureImage_map (fun z hz => hdf _ (hL z hz)) hLs, hχf, Function.comp_assoc,
      ← figureImage_map (f := Q ∘ L) (fun z hz => hd₁ _ (hslab (hQl (hL z hz))))
        ((hQs.differentiable (by simp)).comp hLs), hQL]
  have hRu : Figure.image (𝓡∂ (2 + 1)) χf (u.figure.map R) =
      Figure.image (𝓡∂ (2 + 1)) (χ₁ ∘ Pl) u.figure := by
    have hQR : Q ∘ R = Pl := funext fun p => by
      simp only [R, Function.comp_apply, hQ, hPl, Block.rHalf, sideTube_apply]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      show 1 / 3 + 2 / 3 * (1 / 2 + 1 / 2 * p.2.1) = 2 / 3 + 1 / 3 * p.2.1
      ring
    have hRslab : ∀ z ∈ u.figure.1, R z.1 ∈ columnSlab := fun z hz => by
      obtain ⟨⟨h1, h2⟩, h3⟩ := closedCube_subset_columnSlab (hucube z hz)
      show Block.tube (fun _ => Block.rHalf) z.1 ∈ columnSlab
      rw [Block.rHalf, sideTube_apply]
      exact ⟨⟨h1, by linarith [h2.1], by linarith [h2.2]⟩, h3⟩
    rw [figureImage_map (fun z hz => hdf _ (hRslab z hz)) hRs, hχf, Function.comp_assoc, hQR]
  have hcube' : IsCubeFamily P E := by
    refine ⟨(P false).toBordismB, χf, Q ⁻¹' U₁, rest, (P false).weight, hU₁.preimage hQs.continuous,
      fun p hp => hcube.column_subset (hQc hp),
      hcube.contMDiffOn.comp hQs.contMDiff.contMDiffOn fun p hp => hp,
      fun p hp q hq e => hQi (hcube.injOn hp hq e),
      fun p hp => (hcube.preservesAt _ hp).comp (hQo p) (hd₁ _ hp)
        (hQs.differentiable (by simp) p).mdifferentiableAt,
      fun z hz ⟨p, hp, e⟩ => hcube.rest_ribbons z hz ⟨Q p, hQl hp, e⟩,
      fun w hw q ⟨p, hp, e⟩ => hcube.rest_coupons w hw q ⟨Q p, hQc hp, e⟩, fun b => ?_⟩
    cases b
    · refine ⟨ψ₁, hψ₁, hn₁, ?_⟩
      simp only [E, cond_false]
      rw [columnFigure_tensor, columnFigure_id_unit,
        show (⊥ : Figure C).map (Block.tube fun _ => Block.rHalf) = ⊥ from
          Prod.ext (image_empty _) (image_empty _), sup_bot_eq, hX]
      exact hm
    · refine ⟨(ψt.trans φ).trans g, (hψt.trans hφ).trans hg, hnt.trans (hnf.symm), ?_⟩
      simp only [E, cond_true]
      show (P true).graph.figure.map (g ∘ (φ ∘ ψt)) = _
      rw [← BordismFigure.map_map_of_mem _ _ _
          (fun _ _ => (hdφ _).comp _ (ψt.mdifferentiable (by simp) _))
          (fun _ _ => g.mdifferentiable (by simp) _),
        ← BordismFigure.map_map_of_mem _ _ _ (fun _ _ => ψt.mdifferentiable (by simp) _)
          (fun _ _ => hdφ _),
        hmt, map_sup_image (fun z hz => hd₀ _ (hcU (hucube z hz))) (fun _ _ => hdφ _), hrestφ,
        map_sup_image (fun z hz => (hdφ _).comp _ (hd₀ _ (hcU (hucube z hz))))
          (fun _ _ => g.mdifferentiable (by simp) _),
        hgfig, figureImage_congr (φ' := χ₁ ∘ Pl) (fun z hz => hgeq _ (hucube z hz))
          (fun w hw q => (hgeq _ (Replace.openCube_subset_closedCube (hu2 w hw q))).self_of_nhds),
        hG, columnFigure_tensor, columnFigure_closed u, RibbonGraphB.Figure.image_sup, hX, hRu,
        sup_assoc]
  have hends : RibbonDiagramB.ends Xa ++ RibbonDiagramB.ends Xa ≠ [] := by
    simp [Xa, RibbonDiagramB.ends]
  have key := h E (fun b => bif b then (1 : ℂ) else -c) hends ?_ P hA hcube'
  · simp only [Fintype.sum_bool, cond_true, cond_false, one_mul, neg_mul, ← sub_eq_add_neg,
      sub_eq_zero] at key
    exact key
  · have e : RibbonDiagramB.eval θ (E true) = c • RibbonDiagramB.eval θ (E false) := by
      show 𝟙 (RibbonDiagramB.obj (FreeMonoidalCategory.of a)) ⊗ₘ RibbonDiagramB.eval θ u =
        c • (𝟙 (RibbonDiagramB.obj (FreeMonoidalCategory.of a)) ⊗ₘ
          𝟙 (RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))))
      rw [hu, id_tensorHom, id_tensorHom, MonoidalLinear.whiskerLeft_smul]
    rw [Fintype.sum_bool]
    show (1 : ℂ) • RibbonDiagramB.eval θ (E true) + -c • RibbonDiagramB.eval θ (E false) = 0
    rw [one_smul, neg_smul, ← sub_eq_add_neg, sub_eq_zero]
    exact e

/-- **A closed expression in a cube multiplies by its evaluation.** -/
theorem RespectsEval.map_eq_smul_of_closed (h : RespectsEval θ Th)
    (hu : RibbonDiagramB.eval θ u = c • 𝟙 _) {S T : Cob (cobordismLaws C)}
    {W : Bool → DecoratedCobordism S.surface T.surface}
    (hW : IsCubeFamily W fun b => bif b then u else RibbonDiagramB.id FreeMonoidalCategory.unit)
    (hA : ∀ b, (W b).IsAdmissible) (x : Th.functor.obj S) :
    Th.functor.map (Cob.homMk (W true) (hA true)) x =
      c • Th.functor.map (Cob.homMk (W false) (hA false)) x := by
  classical
  -- closed families
  let Zv : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty → ℂ := fun X =>
    if hX : X.IsAdmissible then
      Th.value (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (T := 𝟙_ _) X hX) else 0
  have hclosed : ∀ V : Bool → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty,
      IsCubeFamily V (fun b => bif b then u else RibbonDiagramB.id FreeMonoidalCategory.unit) →
      ∀ hV : ∀ b, (V b).IsAdmissible,
      Th.value (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (T := 𝟙_ _) (V true) (hV true)) =
        c * Th.value
          (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (T := 𝟙_ _) (V false) (hV false)) := by
    intro V hVf hV
    have key : ∑ b, (bif b then (1 : ℂ) else -c) * Zv (V b) = 0 := by
      refine hVf.sum_mul_eq_zero_of_connected (fun M N X hM hN hX => ?_) _
        (fun P hP hPA hPc => ?_) hV
      · simp only [Zv, dif_pos hM, dif_pos hN, dif_pos (hX.isAdmissible hM hN)]
        rw [← Th.value_comp]
        exact congrArg Th.value (Cob.homMk_comp (S := 𝟙_ (Cob (cobordismLaws C)))
          (T := 𝟙_ _) (U := 𝟙_ _) hM hN (hX.isAdmissible hM hN) hX).symm
      · simp only [Zv, Fintype.sum_bool, cond_true, cond_false, one_mul, neg_mul,
          ← sub_eq_add_neg, sub_eq_zero, dif_pos (hPA _)]
        exact h.value_eq_mul_of_connected hu hP hPA (hPc false)
    simpa only [Zv, Fintype.sum_bool, cond_true, cond_false, one_mul, neg_mul, ← sub_eq_add_neg,
      sub_eq_zero, dif_pos (hV _)] using key
  -- fillings and cobordisms to the empty surface
  have hx := (Th.span S).ge (Submodule.mem_top (x := x))
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f, rfl⟩ := hy
    obtain ⟨M, hM, rfl⟩ := Cob.exists_homMk f
    refine sub_eq_zero.1 (Th.separates T _ fun k => ?_)
    obtain ⟨N, hN, rfl⟩ := Cob.exists_homMk k
    let V := fun b => Cob.glue ⟨M, hM⟩ ⟨W b, hA b⟩
    let X := fun b => Cob.glue (V b) ⟨N, hN⟩
    have hV : ∀ b, M.IsGluing (W b) (V b).1 := fun b => Cob.isGluing_glue ⟨M, hM⟩ ⟨W b, hA b⟩
    have hX : ∀ b, (V b).1.IsGluing N (X b).1 := fun b => Cob.isGluing_glue (V b) ⟨N, hN⟩
    have e : ∀ b, Th.functor.map (Cob.homMk N hN) (Th.functor.map (Cob.homMk (W b) (hA b))
        (Th.vector (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) M hM))) =
        Th.value (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (T := 𝟙_ _) (X b).1 (X b).2) •
          (Th.monoidal.εIso.hom : _ ⟶ _) (1 : ℂ) := fun b => by
      rw [Th.map_vector, Th.map_vector, Cob.homMk_comp hM (hA b) (V b).2 (hV b),
        Cob.homMk_comp (V b).2 hN (X b).2 (hX b), Th.vector_closed]
    show Th.functor.map (Cob.homMk N hN) (Th.functor.map (Cob.homMk (W true) (hA true))
        (Th.vector (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) M hM)) -
      c • Th.functor.map (Cob.homMk (W false) (hA false))
        (Th.vector (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) M hM))) = 0
    rw [map_sub, map_smul, e, e, smul_smul,
      hclosed _ ((hW.glued_right hV).glued_left hX) (fun b => (X b).2), sub_self]
  | zero => simp
  | add y z _ _ hy hz => simp [smul_add, hy, hz]
  | smul r y _ hy => simp only [map_smul, hy, smul_comm r c]

end BordismPresentation.ModularFunctor

end
