import Canon.TangleGeneral.DimensionOne.Proofs.Halves.LowerReading
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Overlap
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.ReadingOverTurns

/-!
# The lower part of the shifted halves read from capped configurations

The faces of the source of the halves times the edge, with the minimum at the start, are the
minimum attached to these faces along the boundary of its cell.  The boundary of an extremum is
two ends in two colours.  So when the faces move in configurations with two colours, extending
both boundaries, the part is read from capped configurations: the faces from the configurations,
the minimum by the cap, and the boundary of the maximum by the ends of maxima.

## Main definitions

* `TangleGeneral.DimensionOne.endsShape k up`: the ends of an extremum in two colours.
* `TangleGeneral.DimensionOne.facesBoundary k up`: the boundary of an extremum at the start,
  among the faces times the edge.

## Main results

* `TangleGeneral.DimensionOne.isPushout_lowerFaces`: the minimum attached to the shifted faces.
* `TangleGeneral.DimensionOne.exists_lowerReading`: its reading from capped configurations.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherBord HigherTangle
open CartesianMonoidalCategory (fst snd lift)
open Canon (mapSpace)
open TangleGeneral.Glued (sectionSpaceι SimplexFamily simplexOfParams prismMap member_app)
open TangleGeneral.Local (Diagram Sub toPairs graph graphApp prism tensorFst)
open TangleGeneral.Generation (regularCurves forgetSign minimaCurves regularCurves_le_minimaCurves
  isAttached_minimumFamily)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ}

/-- The colour of an end of an extremum on the side `up`: whether it is on that side. -/
abbrev endColour (up : Bool) (P : Type) [TopologicalSpace P] : C(P × Bool, Bool) :=
  ⟨fun x ↦ x.2 == up, (continuous_of_discreteTopology (f := (· == up))).comp continuous_snd⟩

variable (k) in
/-- **The ends of an extremum on the boundary of its cell, in two colours**: the side `b` has the
colour `b == up`. -/
def endsShape (up : Bool) :
    cellBoundary k ⋙ tensorRight (turns k) ⟶ timedLabelled (basePlanes k Bool) where
  app K :=
    { app := fun L ↦ ↾fun z ↦
        (endsFace up z.1.1.down (turnDirections z.2)
            (endColour up (ExtSimplex L.unop.len)),
          (standardIntervals 1 L.unop.len).reindex (select z.1.1.down (Fin.last (k + 0))))
      naturality := fun L L' φ ↦ by
        refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
        refine Prod.ext ?_ rfl
        exact (endsFace_spatial (P := Bool) up z.1.1.down (turnDirections z.2)
          (endColour up _) φ.unop.toOrderHom).symm }
  naturality K K' g := by
    refine NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
    refine Prod.ext ?_ rfl
    exact (endsFace_reindex (P := Bool) up z.1.1.down
      ((HigherCat.mem_representableBoundaryPresheaf_iff _).1 z.1.2) g.unop _ _).symm

variable {Z : Diagram (k + (0 + 1))}

/-- Configurations pulled along a family which colours a shape in two colours are read on it. -/
theorem pull_eq_valueAt_twoColoured {T : SSet.{0}} {A : Diagram (k + (0 + 1))}
    (Φ : SimplexFamily T (prism A) (configFamily k))
    (y : A ⋙ tensorRight T ⟶ timedLabelled (basePlanes k Bool))
    (h : ∀ m (s : T.obj (op m)), Φ.app m s =
      graphApp (simplexOfParams A s) ≫ (prismMap y).app m ≫ (configBase k).app m) :
    Φ.graph.pull Z = T ◁ twoColoured k Z ≫ valueAt y := by
  rw [valueAt, Local.tensorEquiv_eq_member, ← MonoidalCategory.whiskerLeft_comp_assoc]
  refine NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine Eq.trans ?_ (member_app l (x.1, (twoColoured k Z ≫ mapSpace.precomp y Z).app l x.2)).symm
  have e : Φ.graph.app l.unop x.1 =
      graphApp (simplexOfParams A (m := l.unop) x.1) ≫ (prismMap y).app l.unop ≫
        (graph (configBase k)).app l.unop :=
    diagram_hom_ext fun K L z ↦ by
      refine Prod.ext ?_ rfl
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (NatTrans.congr_app (h l.unop x.1) K) L) z
  have e' := congrArg (· ≫ (x.2 : (Local.prismed (configFamily k)).obj l.unop ⟶ Z)) e
  exact (by simpa only [Category.assoc] using e' :)

/-- **The ends of extrema on configurations** are read on their shape. -/
theorem extremumEnds_eq_valueAt (up : Bool) :
    extremumEnds k Z up = turns k ◁ twoColoured k Z ≫ valueAt (endsShape k up) := by
  refine pull_eq_valueAt_twoColoured _ _ fun m s ↦ diagram_hom_ext fun K L z ↦ ?_
  induction m using SimplexCategory.rec with | _ n => ?_
  refine Prod.ext ?_ rfl
  refine Labels.LabelledSimplex.ext_label (PBordSimplex.ext ?_ ?_) fun q hq hq' ↦ ?_
  · exact (endsFace_I _ _ _ _).trans (endsFace_I _ _ _ _).symm
  · refine Set.ext fun x ↦ (mem_endsFace_M _ _ _ _ _).trans
      (Iff.trans ?_ (mem_endsFace_M _ _ _ _ _).symm)
    exact Iff.rfl
  · obtain ⟨-, -, b, e⟩ := (mem_endsFace_M _ _ _ _ _).1 hq
    refine (endsFace_label _ _ _ _ ⟨q, hq⟩ (b := b) e).trans (Prod.ext rfl ?_)
    exact (endsFace_label _ _ _ _ ⟨q, hq'⟩ (b := b) e).symm

variable {S : SSet.{0}} (f : S ⟶ turns k)

/-- Values of configurations at the turns of parameters, from capped configurations over them. -/
theorem lift_whiskerRight_cappedTurn {M W : SSet.{0}} (c : configurations k Z ⟶ M)
    (w : turns k ⊗ M ⟶ W) :
    lift (pullback.fst f (cappedTurn k Z)) (pullback.snd _ _ ≫
        pullback.fst (extremumEnds k Z true) (cellCaps k Z) ≫ snd _ _ ≫ c) ≫ f ▷ M ≫ w =
      pullback.snd f (cappedTurn k Z) ≫ pullback.fst (extremumEnds k Z true) (cellCaps k Z) ≫
        turns k ◁ c ≫ w := by
  simp only [← Category.assoc]
  refine eq_whisker (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) w
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.whiskerLeft_fst]
    exact pullback.condition
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
      CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.whiskerLeft_snd]

/-- **The ends over the parameters are read on their shape.** -/
theorem shapeReading_endsShape (up : Bool) :
    shapeReading f Z (Functor.whiskerLeft (cellBoundary k) ((tensoringRight SSet.{0}).map f) ≫
        endsShape k up) =
      pullback.snd f (cappedTurn k Z) ≫
        pullback.fst (extremumEnds k Z true) (cellCaps k Z) ≫ extremumEnds k Z up := by
  rw [shapeReading, ← whiskerRight_valueAt, extremumEnds_eq_valueAt up]
  exact lift_whiskerRight_cappedTurn f (twoColoured k Z) _

variable (k)

/-- The boundary of an extremum at the start, among the faces times the edge. -/
abbrev facesBoundary (up : Bool) : HigherCat.representableBoundary.{0} (timedCellIndex k) ⟶
    (halfFaces k).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) :=
  halfBoundary k up ≫ shiftStart _

/-- **The minimum at the start is attached to the faces times the edge.** -/
theorem isPushout_lowerFaces :
    IsPushout (facesBoundary k true) (HigherCat.representableBoundaryι.{0} (timedCellIndex k))
      (facesShifted (halfLower k).ι) (lowerMinimum k) := by
  let φ := halfCell k true ≫ shiftStart (halfSource k)
  let W : Sub (halfSource k ⋙ tensorRight (Δ[1] : SSet.{0})) :=
    Sub.preimage (tensorFst (halfSource k) _) (halfFaces k)
  let i := HigherCat.representableBoundaryι.{0} (timedCellIndex k)
  have sq := Sub.isPushout_attach φ (V := W) (W := lowerFaces k) (Sub.le_union_left _ _)
    (fun x ↦ Or.inr ⟨⟨_, mem_halfLower_halfCell k x⟩, rfl⟩)
    (fun z hz ↦ by
      rcases hz with hz | ⟨⟨p, hp | ⟨q, rfl⟩⟩, rfl⟩
      exacts [Or.inl hz, Or.inl hp, Or.inr ⟨q, rfl⟩])
    fun x _ hx _ h ↦ (halfCell_injective
      (fun hb ↦ hx ((mem_halfFaces_halfCell_iff true x).2 hb)) (congrArg Prod.fst h :)).1
  let g := Sub.lift (Functor.whiskerRight (halfFaces k).ι (tensorRight (Δ[1] : SSet.{0}))) W
    fun z ↦ z.1.2
  have : IsIso g := Sub.isIso_lift (Functor.whiskerRight (halfFaces k).ι
      (tensorRight (Δ[1] : SSet.{0}))) W (fun z ↦ z.1.2)
    (fun h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h :)) (congrArg Prod.snd h :))
    fun z hz ↦ ⟨(⟨z.1, hz⟩, z.2), rfl⟩
  let b := Sub.lift i (Sub.preimage φ W) fun x ↦ mem_halfFaces_boundary k true x
  have : IsIso b := Sub.isIso_lift i (Sub.preimage φ W) (fun x ↦ mem_halfFaces_boundary k true x)
    (fun {_ _} _ _ e ↦ Subtype.ext e) fun x h ↦ ⟨⟨x, (mem_halfFaces_halfCell_iff true x).1 h⟩, rfl⟩
  refine sq.of_iso (asIso b).symm (asIso g).symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.symm_hom, asIso_inv, IsIso.eq_inv_comp]
    rw [← Category.assoc, IsIso.comp_inv_eq]
    rfl
  · simp only [Iso.symm_hom, asIso_inv, Iso.refl_hom, Category.comp_id, IsIso.eq_inv_comp]
    rfl
  · simp only [Iso.symm_hom, asIso_inv, Iso.refl_hom, Category.comp_id, IsIso.eq_inv_comp]
    rfl
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl

variable {k}

/-- **The faces with the minimum are read from capped configurations**, when `y` moves the faces
in configurations with two colours as the ends on the boundaries of the extrema and these are the
drawing of the faces: by the configurations on the faces, by the cap on the minimum.  On the
boundary of the maximum the reading is the ends of maxima. -/
theorem exists_lowerReading
    (y : ((halfFaces k).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0})) ⋙
      tensorRight (signedTurns k) ⟶ timedLabelled (basePlanes k Bool))
    (hy : ∀ up, Functor.whiskerRight (facesBoundary k up) (tensorRight (signedTurns k)) ≫ y =
      Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map (forgetSign 0 k)) ≫ endsShape k up)
    (hg : Functor.whiskerRight (facesShifted (halfLower k).ι) (tensorRight (signedTurns k)) ≫
        lowerReading k =
      overParameter y ≫ Functor.whiskerLeft (timedLabelled (basePlanes k Bool))
        ((tensoringRight SSet.{0}).map (forgetSign 0 k)) ≫ endsLabelled k ≫ markedSlices k ≫
          Sub.homOfLE (regularCurves_le_minimaCurves k)) :
    ∃ γ : pullback (forgetSign 0 k) (cappedTurn k Z) ⟶ mapSpace (lowerFaces k).toDiagram Z,
      γ ≫ mapSpace.precomp (facesShifted (halfLower k).ι) Z =
        shapeReading (forgetSign 0 k) Z y ∧
      γ ≫ mapSpace.precomp (lowerFacesBoundary k) Z = signedEnds k Z ∧
      γ ≫ mapSpace.precomp (lowerMinimum k) Z = pullback.snd _ _ ≫ pullback.snd _ _ ∧
      signedFamily (forgetSign 0 k) (minimaSection (configSection_minimumFamily k Z))
          (toPairs Z (isAttached_minimumFamily k).comm) ≫ γ =
        mapSpace.tensorEquiv _ Z (signedTurns k) _ (mapSpace.precomp (lowerReading k) Z) := by
  have key : ∀ up, shapeReading (forgetSign 0 k) Z y ≫ mapSpace.precomp (facesBoundary k up) Z =
      pullback.snd _ _ ≫ pullback.fst _ _ ≫ extremumEnds k Z up := fun up ↦ by
    rw [← shapeReading_endsShape (forgetSign 0 k) up, shapeReading, Category.assoc,
      valueAt_precomp, hy, shapeReading]
  obtain ⟨γ, h₁, h₂, h₃⟩ := exists_reading_of_isPushout (isPushout_lowerFaces k)
    (e := signedFamily (forgetSign 0 k) (minimaSection (configSection_minimumFamily k Z))
      (toPairs Z (isAttached_minimumFamily k).comm)) (lowerReading k)
    (γ₁ := shapeReading (forgetSign 0 k) Z y)
    (γ₂ := pullback.snd _ _ ≫ pullback.snd _ (cellCaps k Z))
    (by rw [key true, Category.assoc]; exact congrArg (pullback.snd _ _ ≫ ·) pullback.condition)
    ((signedFamily_shapeReading _ _ _ y).trans (congrArg valueAt hg.symm))
    ((signedFamily_minimaSection_cap _ _ _).trans
      (congrArg valueAt (lowerReading_minimum k).symm))
  refine ⟨γ, h₁, ?_, h₂, h₃⟩
  rw [show lowerFacesBoundary k = facesBoundary k false ≫ facesShifted (halfLower k).ι from rfl,
    Canon.mapSpace.precomp_comp, ← Category.assoc, h₁, key false]

end TangleGeneral.DimensionOne
