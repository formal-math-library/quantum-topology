/-
Tests for extended surgered ribbon graphs: a closed ribbon linked with a surgery ribbon.
-/
import Canon.Lemmas.SurgeredRibbon.BracketDirections
import Canon.Lemmas.SurgeredRibbon.Encircled
import Canon.Lemmas.SurgeredRibbon.LabelledIsotopic

/-!
# A closed ribbon linked with a surgery ribbon

The closed ribbon of the open Hopf link is taken as surgery ribbon, and the closure of its strand,
on the left half of the cube, as graph. A translation to the right half of the cube moves the graph
through the surgery ribbon and unlinks the two.

With a label on the surgery ribbon the first ribbon diagram is a Hopf link and the second one
consists of two unknots beside each other. The functor of Reshetikhin and Turaev has the values
`s_{V,V}` and `dim V ∘ dim V` on them, and the labelled ribbon graphs are invariant under isotopy.
So the two are not isotopic when these values are different
(`RibbonGraphB.SurgeredSanity.exists_not_isotopic_of_linked`).
-/

open CategoryTheory MonoidalCategory Set

universe v u

namespace RibbonGraphB.SurgeredSanity

open RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-! ### Closed ribbons moved by a translation -/

/-- Closed ribbons moved by a translation inside the open cube. -/
noncomputable def shift (D : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (h0 : D.graph.coupons = 0) (v : ℝ × ℝ × ℝ) (hv : ∀ p ∈ D.support, p + v ∈ openCube) :
    Diagram (Boundary.empty : Boundary C) Boundary.empty where
  graph := D.graph
  colouring := D.colouring
  strand r s := D.strand r s + v
  framing := D.framing
  plaque := D.plaque
  boundary_covered top a ha := by cases top <;> exact absurd ha (notMem_empty a)
  plaque_upward := D.plaque_upward
  strand_contDiff r := (D.strand_contDiff r).add contDiff_const
  framing_contDiff := D.framing_contDiff
  plaque_contDiff := D.plaque_contDiff
  framing_independent r s hs := by
    simp only [deriv_add_const]
    exact D.framing_independent r s hs
  plaque_immersion := D.plaque_immersion
  annular_periodic r hr := by
    obtain ⟨h1, h2⟩ := D.annular_periodic r hr
    exact ⟨fun s => congrArg (· + v) (h1 s), h2⟩
  strand_injective r r' s s' hs hs' e := D.strand_injective r r' s s' hs hs' (add_right_cancel e)
  plaque_injective := D.plaque_injective
  strand_plaque _ c := (Fin.cast h0 c).elim0
  legs_attached c := (Fin.cast h0 c).elim0
  strand_mem_openCube r s hs _ := hv _ (D.strand_mem_support r hs)
  plaque_mem_openCube := D.plaque_mem_openCube
  free_end b hb := absurd hb (D.not_isFree_of_empty b)

/-- The figure of translated closed ribbons is the translate of their figure. -/
theorem figure_shift (D : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (h0 : D.graph.coupons = 0) (v : ℝ × ℝ × ℝ) (hv : ∀ p ∈ D.support, p + v ∈ openCube) :
    (shift D h0 v hv).figure = D.figure.map (· + v) := by
  have hf (p : ℝ × ℝ × ℝ) : fderiv ℝ (· + v) p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
    rw [fderiv_add_const]
    exact fderiv_fun_id
  have hd (r : Fin D.graph.ribbons) (s a b c : ℝ) :
      (D.strand r s + v, (a * outward (D.graph.dir r)) • deriv (fun s => D.strand r s + v) s,
        b • D.framing r s + c • deriv (fun s => D.strand r s + v) s, D.colouring.ribbon r) =
      (D.strand r s + v, fderiv ℝ (· + v) (D.strand r s)
          ((a * outward (D.graph.dir r)) • deriv (D.strand r) s),
        fderiv ℝ (· + v) (D.strand r s) (b • D.framing r s + c • deriv (D.strand r) s),
        D.colouring.ribbon r) := by
    simp only [hf, deriv_add_const]
    rfl
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩)
    ((Diagram.figure_snd_eq_empty (D := shift D h0 v hv) h0).trans
      ((congrArg _ (Diagram.figure_snd_eq_empty h0)).trans (image_empty _)).symm)
  · rintro ⟨(r : Fin D.graph.ribbons), s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, (hd r s a b c).symm⟩
  · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨r, s, hs, a, ha, b, hb, c, (hd r s a b c).symm⟩

/-- A translation inside the open cube is a deformation through ribbon diagrams. -/
theorem isDeformationWithin_univ_shift
    (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) (h0 : D.graph.coupons = 0)
    (v : ℝ × ℝ × ℝ) (hv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ D.support, p + t • v ∈ openCube)
    (hv' : ∀ p ∈ D.support, p + v ∈ openCube) : D.IsDeformationWithin univ (shift D h0 v hv') := by
  refine ⟨fun r z => D.strand r z.2 + z.1 • v, fun r z => D.framing r z.2,
    fun c z => D.plaque c z.2, fun r => (((D.strand_contDiff r).comp contDiff_snd).add
      (contDiff_fst.smul contDiff_const)).contDiffOn,
    fun r => ((D.framing_contDiff r).comp contDiff_snd).contDiffOn,
    fun c => ((D.plaque_contDiff c).comp contDiff_snd).contDiffOn,
    fun t ht => ⟨shift D h0 (t • v) (hv t ht), subset_univ _, rfl⟩, ?_, ?_⟩
  · simp only [zero_smul, add_zero]
    rfl
  · simp only [one_smul]
    rfl

/-! ### Closed expressions beside each other -/

/-- Two closed expressions in elementary graphs, the first one on the left of the second. -/
def beside (S T : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  (struct (λ_ FreeMonoidalCategory.unit).inv).comp
    ((S.tensor T).comp (struct (λ_ FreeMonoidalCategory.unit).hom))

/-- The figure of two closed expressions beside each other. -/
theorem figure_beside
    (S T : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    (beside S T).figure = ((S.figure.map (Block.tube fun _ => Block.lHalf) ⊔
      T.figure.map (Block.tube fun _ => Block.rHalf)).map (squeeze false)).map (squeeze true) := by
  simp only [beside, figure, ← FreeMonoidalCategory.tensor_eq_tensor,
    ← FreeMonoidalCategory.unit_eq_unit, places, ends, List.map_nil, List.append_nil,
    List.zip_nil_left, List.not_mem_nil, iSup_false, iSup_bot, Figure.map_bot, bot_sup_eq,
    sup_bot_eq]

/-- The figure of a closed expression on the left of the empty one. -/
theorem figure_beside_id
    (S : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    (beside S (RibbonDiagramB.id _)).figure = ((S.figure.map (Block.tube fun _ => Block.lHalf)).map
      (squeeze false)).map (squeeze true) := by
  rw [figure_beside]
  simp only [figure, boundary, Boundary.cylinder_empty, Figure.map_bot, sup_bot_eq]

/-- Closed expressions beside each other are drawn when the two expressions are. -/
theorem exists_figure_eq_beside
    {S T : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit} (hS : S.IsDrawn)
    (hT : T.IsDrawn) : ∃ D : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      D.figure = (beside S T).figure :=
  have h : (beside S T).IsDrawn := (isDrawn_struct _).comp ((hS.tensor hT).comp (isDrawn_struct _))
  h

/-- The place of the left one of two closed expressions. -/
theorem squeeze_tube_lHalf (q : ℝ × ℝ × ℝ) :
    squeeze true (squeeze false (Block.tube (fun _ => Block.lHalf) q)) =
      (q.1, q.2.1 / 2, (1 + q.2.2 / 2) / 2) := by
  simp [squeeze, level, Block.tube, Block.lHalf, Block.rect, Block.app]
  ring_nf

/-- The place of the right one of two closed expressions is a translate of the place of the left
one. -/
theorem squeeze_tube_rHalf (q : ℝ × ℝ × ℝ) :
    squeeze true (squeeze false (Block.tube (fun _ => Block.rHalf) q)) =
      squeeze true (squeeze false (Block.tube (fun _ => Block.lHalf) q)) + (0, 1 / 2, 0) := by
  simp [squeeze, level, Block.tube, Block.lHalf, Block.rHalf, Block.rect, Block.app]
  ring_nf

/-- The points of a closed expression without coupons on the left of the empty one. -/
theorem exists_of_mem_support_beside
    {S : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit} (hS : S.IsDrawn)
    (hS2 : S.figure.2 = ∅) {D : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hD : D.figure = (beside S (RibbonDiagramB.id _)).figure) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ D.support) : ∃ q ∈ openCube, p = (q.1, q.2.1 / 2, (1 + q.2.2 / 2) / 2) := by
  obtain ⟨E, hE⟩ : ∃ E : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      E.figure = S.figure := hS
  rw [D.support_eq_image_figure, hD, figure_beside_id] at hp
  have h2 : (((S.figure.map (Block.tube fun _ => Block.lHalf)).map (squeeze false)).map
      (squeeze true)).2 = ∅ := by simp [Figure.map, hS2]
  rw [h2] at hp
  simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty, union_empty] at hp
  obtain ⟨_, ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hp
  rw [← hE] at hz
  obtain ⟨r, s, hs, a, ha, b, hb, c, rfl⟩ := hz
  exact ⟨_, E.strand_mem_openCube_of_empty r hs, squeeze_tube_lHalf _⟩

/-! ### The Hopf link and its two parts -/

/-- The figure of the Hopf link is the union of the figures of its two parts. -/
theorem figure_closure_encircledStrand (V W : C) :
    (encircledStrand V W).closure.figure =
      (encircledAxis V).closure.figure ⊔ (encirclingLoop W).closure.figure := by
  rw [figure_closure, figure_closure, figure_encircledStrand]
  simp only [RibbonDiagramB.closure, nestedCup, nestedCap, dualRow, figure, boundary,
    ← FreeMonoidalCategory.tensor_eq_tensor, ← FreeMonoidalCategory.unit_eq_unit, places, ends,
    List.map_nil, List.append_nil, List.zip_nil_left, List.not_mem_nil, iSup_false, iSup_bot,
    Boundary.braidFigure, Boundary.cylinder_empty,
    (Boundary.tubeFigure_eq_bot_iff (Boundary.empty : Boundary C) _).2 Boundary.empty_pts,
    Figure.map_bot, bot_sup_eq, sup_bot_eq, Figure.map_sup]
  ac_rfl

/-- The place of the closed ribbon of the open Hopf link in the Hopf link. -/
theorem figure_closure_encirclingLoop (W : C) :
    (encirclingLoop W).closure.figure = ((((encirclingLoop W).figure.map (squeeze false)).map
      (Block.tube fun _ => Block.lHalf)).map (squeeze false)).map (squeeze true) := by
  simp only [RibbonDiagramB.closure, nestedCup, nestedCap, dualRow, figure, boundary,
    ← FreeMonoidalCategory.tensor_eq_tensor, ← FreeMonoidalCategory.unit_eq_unit, places, ends,
    List.map_nil, List.append_nil, List.zip_nil_left, List.not_mem_nil, iSup_false, iSup_bot,
    Boundary.braidFigure, Boundary.cylinder_empty,
    (Boundary.tubeFigure_eq_bot_iff (Boundary.empty : Boundary C) _).2 Boundary.empty_pts,
    Figure.map_bot, bot_sup_eq, sup_bot_eq]

/-- Diagrams with different colours that are parts of one diagram do not meet. -/
theorem disjoint_support_of_colours {A B A' B' : Boundary C} {V W : C} (hVW : W ≠ V)
    {E G : Diagram A B} {Λ : Diagram A' B'} (hE : E.figure = G.figure ⊔ Λ.figure)
    (hG2 : G.figure.2 = ∅) (hΛ2 : Λ.figure.2 = ∅) (hG : ∀ z ∈ G.figure.1, z.2.2.2 = V)
    (hΛ : ∀ z ∈ Λ.figure.1, z.2.2.2 = W) : Disjoint G.support Λ.support := by
  refine disjoint_left.2 fun p hp hp' => ?_
  rw [G.support_eq_image_figure, hG2] at hp
  rw [Λ.support_eq_image_figure, hΛ2] at hp'
  simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty, union_empty] at hp hp'
  obtain ⟨z, hz, rfl⟩ := hp
  obtain ⟨z', hz', e⟩ := hp'
  obtain ⟨r, s, hs, e1, k1⟩ := E.exists_strand_colour_of_mem_figure (z := z) (hE ▸ Or.inl hz)
  obtain ⟨r', s', hs', e2, k2⟩ := E.exists_strand_colour_of_mem_figure (z := z') (hE ▸ Or.inr hz')
  have hr := (E.strand_injective r r' s s' hs hs' (by rw [← e1, ← e2]; exact e.symm)).1
  exact hVW (by rw [← hΛ z' hz', k2, ← hr, ← k1, hG z hz])

/-! ### Values -/

section Values

variable [BraidedCategory C]

/-- The value of two closed expressions beside each other is the composite of their values. -/
theorem eval_beside (θ : 𝟭 C ≅ 𝟭 C)
    (S T : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    eval θ (beside S T) = (eval θ S : 𝟙_ C ⟶ 𝟙_ C) ≫ (eval θ T : 𝟙_ C ⟶ 𝟙_ C) := by
  have key (f g : 𝟙_ C ⟶ 𝟙_ C) : (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom = f ≫ g := by
    rw [TensorCat.tensorHom_comp_leftUnitor_unit, Iso.inv_hom_id_assoc]
  exact key _ _

/-- The closure of a closed expression has the value of the expression. -/
theorem eval_closure_unit {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θ)
    (T : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    eval θ T.closure = eval θ T := by
  have key (f : 𝟙_ C ⟶ 𝟙_ C) : (λ_ (𝟙_ C)).inv ≫ ((f ≫ θ.hom.app (𝟙_ C)) ⊗ₘ 𝟙 (𝟙_ C)) ≫
      (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom = f := by
    rw [hθ.app_unit, Category.comp_id, braiding_tensorUnit_left, unitors_equal, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, ← unitors_equal, TensorCat.tensorHom_comp_leftUnitor_unit,
      Iso.inv_hom_id_assoc, Category.comp_id]
  exact key _

/-- The value of the strand of the open Hopf link alone is the identity. -/
theorem eval_encircledAxis (θ : 𝟭 C ≅ 𝟭 C) (V : C) : eval θ (encircledAxis V) = 𝟙 V := by
  have key : (ρ_ V).inv ≫ (𝟙 V ⊗ₘ (λ_ (𝟙_ C)).inv) ≫ (α_ V (𝟙_ C) (𝟙_ C)).inv ≫
      ((β_ V (𝟙_ C)).hom ≫ (β_ (𝟙_ C) V).hom ⊗ₘ 𝟙 (𝟙_ C)) ≫ (α_ V (𝟙_ C) (𝟙_ C)).hom ≫
        (𝟙 V ⊗ₘ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C)) ≫ (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom) ≫
          (ρ_ V).hom = 𝟙 V := by
    simp [unitors_equal]
  exact key

/-- The value of the closed ribbon of the open Hopf link alone is the dimension of its colour. -/
theorem eval_encirclingLoop (θ : 𝟭 C ≅ 𝟭 C) (W : C) :
    eval θ (encirclingLoop W) = TensorCat.ribbonDim θ W := by
  have h : eval θ (encirclingLoop W) = ModifiedTrace.rightPartialTrace θ W
      ((β_ (𝟙_ C) W).hom ≫ (β_ W (𝟙_ C)).hom) := by
    simp only [encirclingLoop, encircled, eval_comp, eval_tensor, eval_struct, eval_id, eval_cup,
      eval_cap, eval_crossing, eval_twist, ModifiedTrace.rightPartialTrace,
      ModifiedTrace.twistedEvaluation, project_map_associator_hom, project_map_associator_inv,
      project_map_rightUnitor_hom, project_map_rightUnitor_inv, id_tensorHom, tensorHom_id]
    erw [id_tensorHom]
    rfl
  have hβ : (β_ (𝟙_ C) W).hom ≫ (β_ W (𝟙_ C)).hom = 𝟙 _ := by simp
  have key (f : 𝟙_ C ⟶ W ⊗ Wᘁ) (g : W ⊗ Wᘁ ⟶ 𝟙_ C) :
      (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ f ≫ 𝟙_ C ◁ g ≫ (ρ_ (𝟙_ C)).hom = f ≫ g := by
    rw [← unitors_equal, ← unitors_inv_equal, leftUnitor_naturality, leftUnitor_naturality_assoc,
      Iso.inv_hom_id_assoc]
  rw [h, hβ, TensorCat.ribbonDim, TensorCat.ribbonTrace_eq_braiding_comp_evaluation,
    ModifiedTrace.rightPartialTrace, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc, key,
    ModifiedTrace.twistedEvaluation, Category.id_comp]

/-- Closed expressions that draw isomorphic ribbon diagrams have the same value. -/
theorem eval_eq_of_mk_eq [Preadditive C] [MonoidalPreadditive C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsRibbon θ)
    {D D' : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    {E E' : Diagram (Boundary.empty : Boundary C) Boundary.empty} (hE : E.figure = D.figure)
    (hE' : E'.figure = D'.figure) (h : Quot.mk Diagram.Isomorphic E = Quot.mk _ E') :
    eval θ D = eval θ D' := by
  have hc : (Boundary.empty : Boundary C).IsCentred := Boundary.isCentred_empty
  have hiso : E.Isomorphic E' := (Relation.EqvGen.is_equivalence _).eqvGen_iff.1
    (Quot.eqvGen_exact h)
  exact (cancel_mono _).1 ((cancel_epi _).1 ((hasValue_presentedVal hθ D E hE).symm.trans
    (((hiso.isDeformableTo hc hc).presentedVal_eq hθ hc hc).trans
      (hasValue_presentedVal hθ D' E' hE'))))

end Values

/-! ### The two ribbon diagrams with surgery ribbons -/

/-- A surgery ribbon linked with the graph is not the surgery ribbon beside the graph. Let `V` be a
self-dual object of a ribbon category with `s_{V,V} ≠ dim V ∘ dim V`. There are two ribbon diagrams
with the same surgery ribbons whose graphs are closed ribbons coloured `V`, one of them the
translate of the other, that are not isotopic. The translation moves the graph through the surgery
ribbon. The second colour `W` serves to see that the two parts of the Hopf link do not meet. -/
theorem exists_not_isotopic_of_linked [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C]
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {V W : C} (hW : W ≠ V) (hd : Nonempty (V ≅ Vᘁ))
    (hS : TensorCat.sPairing θ V V ≠ TensorCat.ribbonDim θ V ≫ TensorCat.ribbonDim θ V) :
    ∃ R R' : ESRG.Rep (univ : Set C) (Boundary.empty : Boundary C) Boundary.empty,
      R'.ribbons = R.ribbons ∧ R.graph.IsDeformationWithin univ R'.graph ∧ ¬ R.Isotopic R' := by
  -- the expressions
  have hA2 : (encircledAxis V).closure.figure.2 = ∅ :=
    figure_closure_snd _ (figure_encircledAxis_snd V)
  have hL2 (U : C) : (encirclingLoop U).closure.figure.2 = ∅ := by
    rw [figure_closure_encirclingLoop]
    simp [Figure.map, figure_encirclingLoop_snd]
  have hLd (U : C) : (encirclingLoop U).closure.IsDrawn := isDrawn_of_couponsDrawn _ (by
    simp only [RibbonDiagramB.closure, nestedCup, nestedCap, dualRow, encirclingLoop, encircled,
      CouponsDrawn, and_self])
  obtain ⟨G, hG⟩ := exists_figure_eq_beside (isDrawn_encircledAxis V).closure (isDrawn_id _)
  choose Λ hΛ using fun U => exists_figure_eq_beside (hLd U) (isDrawn_id _)
  choose E hE using fun U =>
    exists_figure_eq_beside (isDrawn_encircledStrand V U).closure (isDrawn_id _)
  have hE' (U : C) : (E U).figure = G.figure ⊔ (Λ U).figure := by
    rw [hE, hG, hΛ, figure_beside_id, figure_beside_id, figure_beside_id,
      figure_closure_encircledStrand]
    simp only [Figure.map_sup]
  -- colours
  have hGV (z) (hz : z ∈ G.figure.1) : z.2.2.2 = V := by
    have h : G.figure = Figure.paint V G.figure := by
      rw [hG, figure_beside_id]
      simp only [Figure.paint_map]
      rw [← paint_figure_closure (encircledAxis V) (encircledAxis V)
        (paint_figure_encircledAxis V).symm]
    rw [h] at hz
    obtain ⟨X, -, e⟩ := hz
    exact e
  have hΛp (U U' : C) : (Λ U).figure = Figure.paint U (Λ U').figure := by
    rw [hΛ, hΛ, figure_beside_id, figure_beside_id, figure_closure_encirclingLoop,
      figure_closure_encirclingLoop, paint_figure_encirclingLoop U U']
    simp only [Figure.paint_map]
  have hΛU (U : C) (z) (hz : z ∈ (Λ U).figure.1) : z.2.2.2 = U := by
    rw [hΛp U U] at hz
    obtain ⟨X, -, e⟩ := hz
    exact e
  have hG2 : G.figure.2 = ∅ := by
    rw [hG, figure_beside_id]
    simp [Figure.map, hA2]
  have hΛ2 (U : C) : (Λ U).figure.2 = ∅ := by
    rw [hΛ, figure_beside_id]
    simp [Figure.map, hL2]
  have hG0 := G.coupons_eq_zero_of_figure_snd hG2
  have hΛ0 (U : C) := (Λ U).coupons_eq_zero_of_figure_snd (hΛ2 U)
  have hdisj : Disjoint G.support (Λ V).support := by
    rw [(Λ W).support_eq_of_figure_eq_paint (Λ V) V (hΛp V W)]
    exact disjoint_support_of_colours hW (hE' W) hG2 (hΛ2 W) hGV (hΛU W)
  -- the translation
  have hGp {p} (hp : p ∈ G.support) :=
    exists_of_mem_support_beside (isDrawn_encircledAxis V).closure hA2 hG hp
  have hΛp' {p} (hp : p ∈ (Λ V).support) := exists_of_mem_support_beside (hLd V) (hL2 V) (hΛ V) hp
  have hv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (p) (hp : p ∈ G.support) :
      p + t • ((0, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈ openCube := by
    obtain ⟨q, ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩, rfl⟩ := hGp hp
    obtain ⟨h7, h8⟩ := ht
    simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo, Prod.mk_add_mk, Prod.smul_mk,
      smul_eq_mul] at *
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hv' (p) (hp : p ∈ G.support) : p + ((0, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈ openCube := by
    simpa using hv 1 ⟨zero_le_one, le_rfl⟩ p hp
  let G' := shift G hG0 (0, 1 / 2, 0) hv'
  have hG' : G'.figure = (((encircledAxis V).closure.figure.map
      (Block.tube fun _ => Block.rHalf)).map (squeeze false)).map (squeeze true) := by
    have hs (top : Bool) : Differentiable ℝ (squeeze top) := by
      unfold squeeze
      fun_prop
    have ht (m : Block) : Differentiable ℝ (Block.tube fun _ => m) :=
      (Block.contDiff_tube_const m).differentiable (by simp)
    have h1 : Differentiable ℝ (fun p : ℝ × ℝ × ℝ => p + (0, 1 / 2, 0)) := by fun_prop
    rw [figure_shift, hG, figure_beside_id, Figure.map_map (ht _) (hs _),
      Figure.map_map ((hs _).comp (ht _)) (hs _),
      Figure.map_map ((hs _).comp ((hs _).comp (ht _))) h1, Figure.map_map (ht _) (hs _),
      Figure.map_map ((hs _).comp (ht _)) (hs _)]
    exact congrArg (fun f => Figure.map f _) (funext fun q => (squeeze_tube_rHalf q).symm)
  have hdisj' : Disjoint G'.support (Λ V).support := by
    refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨q, ⟨⟨-, -, h1⟩, -⟩, rfl⟩ := hΛp' hp'
    have hm : ∃ p' ∈ G.support, p' + ((0, 1 / 2, 0) : ℝ × ℝ × ℝ) =
        (q.1, q.2.1 / 2, (1 + q.2.2 / 2) / 2) := by
      have h2 : G'.figure.2 = ∅ := Diagram.figure_snd_eq_empty (D := G') hG0
      rw [G'.support_eq_image_figure, h2] at hp
      simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty, union_empty] at hp
      obtain ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, e⟩ := hp
      exact ⟨_, G.strand_mem_support r hs, e⟩
    obtain ⟨p', hp', e⟩ := hm
    obtain ⟨q', ⟨⟨-, h2, -⟩, -⟩, rfl⟩ := hGp hp'
    have e1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
    simp only [Prod.mk_add_mk] at e1 h1 h2
    linarith
  -- the two ribbon diagrams with surgery ribbons
  let R : ESRG.Rep (univ : Set C) (Boundary.empty : Boundary C) Boundary.empty :=
    ⟨(G, (Λ V).figure.bands), fun _ => mem_univ _, Λ V, hΛ0 V, hdisj, rfl⟩
  let R' : ESRG.Rep (univ : Set C) (Boundary.empty : Boundary C) Boundary.empty :=
    ⟨(G', (Λ V).figure.bands), fun _ => mem_univ _, Λ V, hΛ0 V, hdisj', rfl⟩
  refine ⟨R, R', rfl, isDeformationWithin_univ_shift G hG0 _ hv hv', fun hiso => ?_⟩
  have hcol (r) : (Λ V).colouring.ribbon r = V := by
    have hm : (Λ V).colouring.ribbon r ∈ range (Λ V).colouring.ribbon := mem_range_self r
    rw [(Λ V).range_colouring_ribbon] at hm
    obtain ⟨z, hz, e⟩ := hm
    exact e.symm.trans (hΛU V z hz)
  let l : R.Labelling {V} := ⟨Λ V, ⟨hΛ0 V, hdisj, rfl⟩, hcol⟩
  let l₀ : R'.Labelling {V} := ⟨Λ V, ⟨hΛ0 V, hdisj', rfl⟩, hcol⟩
  obtain ⟨l', hl'⟩ : R.labelled l ∈ range (R'.labelled (L := {V})) := by
    rw [(hiso.range_labelled_eq {V}).2 hG0]
    exact mem_range_self l
  -- the value of the unlinked surgery ribbon
  obtain ⟨K, hK⟩ := exists_figure_eq_beside (hLd V) (isDrawn_encircledAxis V).closure
  have hK' : K.figure = R'.graph.figure ⊔ l₀.link.figure := by
    change K.figure = G'.figure ⊔ (Λ V).figure
    rw [hK, hG', hΛ, figure_beside_id, figure_beside, Figure.map_sup, Figure.map_sup, sup_comm]
  have hval : ESRG.Rep.IsBracket.IsValue (S := FreeMonoidalCategory.unit)
      (T := FreeMonoidalCategory.unit) θ (R'.labelled l₀)
        (eval θ (beside (encirclingLoop V).closure (encircledAxis V).closure)) :=
    ⟨_, K, hK, (ESRG.Rep.labelled_eq_mk R' l₀ K hK').symm, rfl⟩
  have hself {T : Diagram (Boundary.empty : Boundary C) Boundary.empty} (h0 : T.graph.coupons = 0)
      (c : Fin T.graph.ribbons → C) (hc : ∀ r, T.colouring.ribbon r = c r) :
      T.figure.1 = {z | ∃ (Y : C) (r : Fin T.graph.ribbons), ∃ s ∈ Icc (0 : ℝ) 1,
        (z.1, z.2.1, z.2.2.1, Y) ∈ T.figure.1 ∧ z.1 = T.strand r s ∧ z.2.2.2 = c r} := by
    obtain rfl : T.colouring.ribbon = c := funext hc
    exact Turned.figure_withColours_fst h0 T.colouring.ribbon
  obtain ⟨e, b, he⟩ := Diagram.exists_equiv_of_bands_eq (W := Λ V) (X := l'.link) (hΛ0 V) l'.2.1.1
    l'.2.1.2.2.symm
  obtain ⟨l'', hl'', D, F, hF, hq, hD⟩ := ESRG.Rep.exists_isLabelling_isValue hθ (L := {V})
    (t := fun _ a => a) (fun _ => rfl) (fun _ _ h => h) (fun _ _ _ => rfl)
    (by rintro a rfl; exact hd) (R := R') hG0 (Λ := Λ V) (Λ' := l'.link) ⟨hΛ0 V, hdisj', rfl⟩
    l'.2.1 (c := l'.link.colouring.ribbon) l'.2.2 (he _) (l := l₀)
    (hself (hΛ0 V) _ fun r => (hcol r).trans (l'.2.2 (e r)).symm) hval
  have hfig : l''.link.figure = l'.link.figure := Prod.ext
    (Eq.trans hl'' (hself l'.2.1.1 _ fun _ => rfl).symm)
    ((Diagram.figure_snd_eq_empty l''.2.1.1).trans (Diagram.figure_snd_eq_empty l'.2.1.1).symm)
  have hval' := eval_eq_of_mk_eq hθ hF (hE V) (hq.trans
    ((ESRG.Rep.labelled_eq_of_figure_eq R' l'' l' hfig).trans
      (hl'.trans (ESRG.Rep.labelled_eq_mk R l (E V) (hE' V)))))
  rw [hD, eval_beside, eval_beside, eval_closure_unit hθ.1, eval_closure_eq_ribbonTrace,
    eval_closure_eq_ribbonTrace, eval_encircledAxis, eval_encirclingLoop,
    eval_encircledStrand] at hval'
  have h1 : TensorCat.sPairing θ V V = TensorCat.ribbonTrace θ
      (ModifiedTrace.rightPartialTrace θ V ((β_ V V).hom ≫ (β_ V V).hom)) :=
    TensorCat.ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ.1 _
  exact hS (h1.trans ((Category.comp_id _).symm.trans hval'.symm))

end RibbonGraphB.SurgeredSanity
