import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Classes
import Canon.TangleGeneral.Generation.Proofs.BirthPath.EdgeTime
import Canon.TangleGeneral.Higher.Proofs.Meets.ImageMember
import Canon.TangleGeneral.Higher.Proofs.Meets.LinearImage

/-!
# Families joined to their linear images inside a class

A natural path of invertible linear maps of the horizontal coordinates, starting at the identity,
moves a family over the parameters times an edge, with its marks carried and the weights shifted
in proportion to the stage, as classes of data do not read weights.  Where a family with moving
marks meets a class of scale invariant data and the horizontal points of the moved members in the
boxes come from points in the boxes, the moved family meets the class at every stage.  So two maps
into the class, of the family and of its image, are in one component, also when the marks move
along the edge inside the class: this joins the old data of the pairs of a meet to the flat ones.

## Main definitions

* `TangleGeneral.Higher.pushedMarks`: marks carried by natural stages of the paths, with weights.
* `TangleGeneral.Higher.MemberFamily.linearPath`, `MemberFamily.linearEnd`: the moved families.

## Main results

* `TangleGeneral.Higher.MemberFamily.mem_classCondition_linearImage`: they stay in a class.
* `TangleGeneral.Higher.MemberFamily.π₀_mk_eq_of_linearPath`: **a family and its image lie in one
  component of the maps into the class.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set
open HigherBord HigherTangle
open HigherCat (extSimplexTop)
open TangleGeneral.Continuous (markedSub markedTangles movingMark movingValue)
open TangleGeneral.Generation (edgeTime edgeTime_const edgeTime_comp contDiff_edgeTime)
open TangleGeneral.Labels (baseMap ofTang)
open TangleGeneral.Local (Diagram Sub)
open Canon (mapSpace)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

/-- Invertible maps of the times are invertible on the vectors. -/
theorem isUnit_timesEuclid {d : ℕ} {A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} (h : IsUnit A) :
    IsUnit (timesEuclid A) :=
  h.map ({ toFun := timesEuclid, map_one' := timesEuclid_one,
           map_mul' := fun A B ↦ (timesEuclid_mul A B).symm } : _ →* _)

variable {k n : ℕ} {S : SSet.{0}}
  (A : ∀ {L : SimplexCategoryᵒᵖ}, S.obj L → (Fin (L.unop.len + 1) → ℝ) × ℝ →
    (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
  (hA : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L), ContDiff ℝ ∞ (A z))
  (hu : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L) w, IsUnit (A z w))
  (hAmap : ∀ {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (z : S.obj L)
    (s : ExtSimplex L'.unop.len) (t : ℝ),
    A (S.map φ z) (s.1, t) = A z ((ExtSimplex.map φ.unop.toOrderHom s).1, t))

section Marks

variable (u : ∀ {L : SimplexCategoryᵒᵖ}, S.obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
  (hc : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L), ContDiff ℝ ∞ (u z))
  (humap : ∀ {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (z : S.obj L)
    (s : ExtSimplex L'.unop.len), u (S.map φ z) s.1 = u z (ExtSimplex.map φ.unop.toOrderHom s).1)

/-- **Natural marks carried by natural stages of the paths**, the weights shifted by a natural
vector in proportion to the stage. -/
def pushedMarks (η : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Fin (k + (n + 1)) → ℝ))
    (w : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k n)) :
    S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k n) where
  app L := ↾fun z ↦ (⟨fun s ↦
      let m := (markTwistAction k n).act (timesEuclid (horizontalLift (A z (s.1, u z s.1))))
        ((show C(ExtSimplex L.unop.len, Mark k n) from w.app L z) s)
      (m.1, m.2.1, m.2.2 + u z s.1 • (show C(ExtSimplex L.unop.len, Fin (k + (n + 1)) → ℝ) from
        η.app L z) s), by
    have hm := (markTwistAction k n).continuous_act
      (continuous_const.clm_comp (((continuous_const.clm_comp
        (((hA z).continuous.comp (continuous_subtype_val.prodMk
          ((hc z).continuous.comp continuous_subtype_val))).clm_comp continuous_const)).add
            continuous_const).clm_comp continuous_const))
      (fun s ↦ isUnit_timesEuclid (isUnit_horizontalLift (hu z (s.1, u z s.1))))
      (map_continuous (show C(ExtSimplex L.unop.len, Mark k n) from w.app L z))
    exact hm.fst.prodMk (hm.snd.fst.prodMk (hm.snd.snd.add
      (((hc z).continuous.comp continuous_subtype_val).smul (map_continuous _))))⟩ :
    C(ExtSimplex L.unop.len, Mark k n))
  naturality L L' φ := by
    ext z
    refine ContinuousMap.ext fun s ↦ ?_
    have hM := congrArg₂ (fun M (v : Mark k n) ↦
        (markTwistAction k n).act (timesEuclid (horizontalLift M)) v)
      ((congrArg (fun t ↦ A (S.map φ z) (s.1, t)) (humap φ z s)).trans (hAmap φ z s _))
      (congrArg (fun g : C(ExtSimplex L'.unop.len, Mark k n) ↦ g s)
        (NatTrans.naturality_apply w φ z))
    refine congrArg₂ (fun (m : Mark k n) (x : Fin (k + (n + 1)) → ℝ) ↦
      ((m.1, m.2.1, m.2.2 + x) : Mark k n)) hM (congrArg₂ (· • ·) (humap φ z s) ?_)
    exact congrArg (fun g : C(ExtSimplex L'.unop.len, Fin (k + (n + 1)) → ℝ) ↦ g s)
      (NatTrans.naturality_apply η φ z)

end Marks

/-- The time of a point of the parameters times an edge. -/
def cylinderTime {L : SimplexCategoryᵒᵖ} (z : (S ⊗ Δ[1] : SSet.{0}).obj L) :
    (Fin (L.unop.len + 1) → ℝ) → ℝ :=
  edgeTime L.unop (SSet.stdSimplex.objEquiv z.2)

/-- It lies between zero and one. -/
theorem cylinderTime_mem {L : SimplexCategoryᵒᵖ} (z : (S ⊗ Δ[1] : SSet.{0}).obj L)
    (y : Fin (L.unop.len + 1) → ℝ) : cylinderTime z y ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- At an end it is that end. -/
theorem cylinderTime_of_const {L : SimplexCategoryᵒᵖ} {z : (S ⊗ Δ[1] : SSet.{0}).obj L}
    {b : Fin 2} (h : SSet.stdSimplex.objEquiv z.2 = SimplexCategory.const L.unop ⦋1⦌ b)
    (s : ExtSimplex L.unop.len) : cylinderTime z s.1 = (b : ℝ) := by
  rw [cylinderTime, h, edgeTime_const]

/-- Marks carried along the path. -/
abbrev pathMarks (η : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Fin (k + (n + 1)) → ℝ))
    (W : (S ⊗ Δ[1] : SSet.{0}) ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k n)) :
    (S ⊗ Δ[1] : SSet.{0}) ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k n) :=
  pushedMarks (fun {L} (z : (S ⊗ Δ[1] : SSet.{0}).obj L) ↦ A z.1) (fun z ↦ hA z.1)
    (fun z w ↦ hu z.1 w) (fun φ z s t ↦ hAmap φ z.1 s t) (fun z ↦ cylinderTime z)
    (fun _ ↦ contDiff_edgeTime _ _) (fun φ _ s ↦ edgeTime_comp φ.unop _ s) (fst S Δ[1] ≫ η) W

namespace MemberFamily

/-- The family read along a map of parameters. -/
def restrict (E : MemberFamily k n S) {S' : SSet.{0}} (σ : S' ⟶ S) : MemberFamily k n S' where
  member {L} z := E.member (σ.app L z)
  member_map φ z := by
    rw [NatTrans.naturality_apply σ φ z]
    exact E.member_map φ _

variable (E : MemberFamily k n S)
  (h₀ : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L) y, A z (y, 0) = 1)

/-- **The image of a family**: its members moved to the last stage. -/
abbrev linearEnd : MemberFamily k n S :=
  E.linearImage A hA hu h₀ hAmap (fun _ _ ↦ 1) (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)
    (fun _ ↦ contDiff_const) fun _ _ _ ↦ rfl

/-- **The moved family** over the parameters times an edge. -/
abbrev linearPath : MemberFamily k n (S ⊗ Δ[1] : SSet.{0}) :=
  (E.restrict (fst S Δ[1])).linearImage
    (fun {L} (z : (S ⊗ Δ[1] : SSet.{0}).obj L) ↦ A z.1) (fun z ↦ hA z.1) (fun z w ↦ hu z.1 w)
    (fun z y ↦ h₀ z.1 y) (fun φ z s t ↦ hAmap φ z.1 s t) (fun z ↦ cylinderTime z) cylinderTime_mem
    (fun _ ↦ contDiff_edgeTime _ _) fun φ _ s ↦ edgeTime_comp φ.unop _ s

variable {A hA hu hAmap h₀} {a : Fin (k + (n + 1)) → SimplexCategory}
  {J : ∀ l i, IntSimplex (a i).len l}
  (hJ : ∀ {l m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) i, (J l i).spatial f = J m i)
  {X : Diagram (k + (n + 1))} {ρ : X ⟶ HigherCat.representable.{0} a}
  (hρ : E.IsPlacedOver J ρ) (hP : (E.linearPath A hA hu hAmap h₀).IsPlacedOver J ρ)
  (η : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Fin (k + (n + 1)) → ℝ))
  {Q : CobordismGeneral.CriticalData (n + 1) → Prop} {hQ : IsScaleInvariant Q}

/-- **A family moved to natural stages stays in the class**, with the marks carried, when its
horizontal points in the boxes come from points in the boxes. -/
theorem mem_classCondition_linearImage
    (w : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k n))
    (hmem : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
      (z : ((X ⋙ tensorRight S).obj K).obj L),
      (markedSub (classCondition k Q hQ) (baseMap 0 k (n + 1))).Mem
        (((movingMark (E.toTang hJ hρ) w).app K).app L z))
    (u : ∀ {L : SimplexCategoryᵒᵖ}, S.obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
    (hI : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L) y, u z y ∈ Icc (0 : ℝ) 1)
    (hc : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L), ContDiff ℝ ∞ (u z))
    (humap : ∀ {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (z : S.obj L)
      (s : ExtSimplex L'.unop.len),
      u (S.map φ z) s.1 = u z (ExtSimplex.map φ.unop.toOrderHom s).1)
    (hP' : (E.linearImage A hA hu h₀ hAmap u hI hc humap).IsPlacedOver J ρ)
    (hbox' : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
      (x : (X.obj K).obj L) (z : S.obj L) τ (s : ExtSimplex L.unop.len),
      (E.member z).slope (τ, s.1) = 0 →
      (((E.linearImage A hA hu h₀ hAmap u hI hc humap).member z).sheet.path (τ, s.1), s) ∈
        boxFamily (faceInterval J ((ρ.app K).app L x).down L.unop.len) →
      ((E.member z).sheet.path (τ, s.1), s) ∈
        boxFamily (faceInterval J ((ρ.app K).app L x).down L.unop.len))
    {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((X ⋙ tensorRight S).obj K).obj L) :
    (markedSub (classCondition k Q hQ) (baseMap 0 k (n + 1))).Mem
      (((movingMark ((E.linearImage A hA hu h₀ hAmap u hI hc humap).toTang hJ hP')
        (pushedMarks A hA hu hAmap u hc humap η w)).app K).app L z) := by
  refine Member.tangle_movingMark_mem_of_linearImage (M := E.member z.2)
    (M' := (E.linearImage A hA hu h₀ hAmap u hI hc humap).member z.2)
    (hρ z.1 z.2) (hP' z.1 z.2)
    (B := fun s ↦ horizontalLift (A z.2 (s.1, u z.2 s.1)))
    (fun _ ↦ isUnit_horizontalLift (hu _ _))
    ?_
    (fun τ s h ↦ (em ((E.member z.2).slope (τ, s.1) = 0)).imp (hbox' z.1 z.2 τ s · h) id)
    (w.app L z.2)
    ((pushedMarks A hA hu hAmap u hc humap η w).app L z.2) (fun s U e h ↦ ?_) (hmem z)
  swap
  · exact good_classCondition_linearPointTime (isUnit_horizontalLift (hu _ _))
      (fun y ↦ by rw [Fin.natAdd_last, horizontalLift_last]) U e
      ((show C(ExtSimplex L.unop.len, Mark k n) from w.app L z.2) s) h
  exact fun τ s ↦ Member.path_linearImage (E.member z.2) (A z.2) (hI z.2)
    (hA z.2) (hu z.2) (h₀ z.2) (hc z.2) τ s.1

variable (W : (S ⊗ Δ[1] : SSet.{0}) ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k n))
  (hmem : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((X ⋙ tensorRight (S ⊗ Δ[1] : SSet.{0})).obj K).obj L),
    (markedSub (classCondition k Q hQ) (baseMap 0 k (n + 1))).Mem
      (((movingMark ((E.restrict (fst S Δ[1])).toTang hJ fun x z ↦ hρ x z.1) W).app K).app L z))
  (hbox : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (x : (X.obj K).obj L) (z : (S ⊗ Δ[1] : SSet.{0}).obj L) τ (s : ExtSimplex L.unop.len),
    (E.member z.1).slope (τ, s.1) = 0 →
    (((E.linearPath A hA hu hAmap h₀).member z).sheet.path (τ, s.1), s) ∈
      boxFamily (faceInterval J ((ρ.app K).app L x).down L.unop.len) →
    ((E.member z.1).sheet.path (τ, s.1), s) ∈
      boxFamily (faceInterval J ((ρ.app K).app L x).down L.unop.len))

include hP hmem hbox

/-- **A family and its image are in one component** of the maps into the class, with marks moving
along the edge. -/
theorem π₀_mk_eq_of_linearPath (hend : (E.linearEnd A hA hu hAmap h₀).IsPlacedOver J ρ)
    {w₀ w₁ : X ⋙ tensorRight S ⟶
      (markedSub (classCondition k Q hQ) (baseMap 0 k (n + 1))).toDiagram}
    (hw₀ : w₀ ≫ Sub.ι _ = movingMark (E.toTang hJ hρ) (SSet.ι₀ ≫ W))
    (hw₁ : w₁ ≫ Sub.ι _ = movingMark ((E.linearEnd A hA hu hAmap h₀).toTang hJ hend)
      (pushedMarks A hA hu hAmap (fun _ _ ↦ 1) (fun _ ↦ contDiff_const) (fun _ _ _ ↦ rfl) η
        (SSet.ι₁ ≫ W))) :
    SSet.π₀.mk (mapSpace.ofHom w₁) = SSet.π₀.mk (mapSpace.ofHom w₀) := by
  let H : X ⋙ tensorRight (S ⊗ Δ[1] : SSet.{0}) ⟶
      (markedSub (classCondition k Q hQ) (baseMap 0 k (n + 1))).toDiagram :=
    Sub.lift (movingMark ((E.linearPath A hA hu hAmap h₀).toTang hJ hP)
      (pathMarks A hA hu hAmap η W)) _ (mem_classCondition_linearImage (E.restrict (fst S Δ[1]))
        (A := fun {L} (z : (S ⊗ Δ[1] : SSet.{0}).obj L) ↦ A z.1) (hA := fun z ↦ hA z.1)
        (hu := fun z w ↦ hu z.1 w) (h₀ := fun z y ↦ h₀ z.1 y)
        (hAmap := fun φ z s t ↦ hAmap φ z.1 s t) hJ (fun x z ↦ hρ x z.1) (fst S Δ[1] ≫ η) W
        hmem cylinderTime
        cylinderTime_mem (fun _ ↦ contDiff_edgeTime _ _) (fun φ _ s ↦ edgeTime_comp φ.unop _ s) hP
        hbox)
  refine (Canon.mapSpace.π₀_mk_ofHom_of_homotopy
    ((Canon.mapSpace.assocEquiv X _ S Δ[1]).symm H) (fun K ↦ ?_) fun K ↦ ?_).symm
  all_goals
    refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, z⟩ ↦ Subtype.ext ?_
  · let y : (S ⊗ Δ[1] : SSet.{0}).obj L := (SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app L z
    have hy : ∀ s : ExtSimplex L.unop.len, cylinderTime y s.1 = 0 := fun s ↦ by
      simpa using cylinderTime_of_const (z := y) (b := 0)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (SSet.ι₀_app_snd_apply z)))) s
    refine Eq.trans ?_ (ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app hw₀ K) L)
        ((x, z) : ((X ⋙ tensorRight S).obj K).obj L)).symm
    show movingValue ((pathMarks A hA hu hAmap η W).app L y)
        (((ofTang 0 k (n + 1)).app K).app L
          (((E.linearPath A hA hu hAmap h₀).member y).sheet.tangle (hP x y))) =
      movingValue ((SSet.ι₀ ≫ W : S ⟶ _).app L z)
        (((ofTang 0 k (n + 1)).app K).app L ((E.member z).sheet.tangle (hρ x z)))
    refine congrArg₂ movingValue (ContinuousMap.ext fun s ↦ ?_) (congrArg _
      ((Member.linearImage_sameOn (E.member z) (A z) (cylinderTime_mem y) (hA z) (hu z) (h₀ z)
        (contDiff_edgeTime _ _) hy).tangle_eq rfl (hP x y) (hρ x z)))
    let V : C(ExtSimplex L.unop.len, Fin (k + (n + 1)) → ℝ) := η.app L z
    let v : C(ExtSimplex L.unop.len, Mark k n) := W.app L y
    let f : ℝ → Mark k n := fun t ↦
      let m := (markTwistAction k n).act (timesEuclid (horizontalLift (A z (s.1, t)))) (v s)
      (m.1, m.2.1, m.2.2 + t • V s)
    show f (cylinderTime y s.1) = v s
    refine (congrArg f (hy s)).trans ?_
    simp only [f, h₀, horizontalLift_one, timesEuclid_one, (markTwistAction k n).act_one,
      zero_smul, add_zero]
  · let y : (S ⊗ Δ[1] : SSet.{0}).obj L := (SSet.ι₁ : S ⟶ S ⊗ Δ[1]).app L z
    have hy : ∀ s : ExtSimplex L.unop.len, cylinderTime y s.1 = 1 := fun s ↦ by
      simpa using cylinderTime_of_const (z := y) (b := 1)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (SSet.ι₁_app_snd_apply z)))) s
    refine Eq.trans ?_ (ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app hw₁ K) L)
        ((x, z) : ((X ⋙ tensorRight S).obj K).obj L)).symm
    show movingValue ((pathMarks A hA hu hAmap η W).app L y)
        (((ofTang 0 k (n + 1)).app K).app L
          (((E.linearPath A hA hu hAmap h₀).member y).sheet.tangle (hP x y))) =
      movingValue ((pushedMarks A hA hu hAmap (fun _ _ ↦ 1) (fun _ ↦ contDiff_const)
          (fun _ _ _ ↦ rfl) η (SSet.ι₁ ≫ W)).app L z)
        (((ofTang 0 k (n + 1)).app K).app L
          (((E.linearEnd A hA hu hAmap h₀).member z).sheet.tangle (hend x z)))
    refine congrArg₂ movingValue (ContinuousMap.ext fun s ↦ ?_) (congrArg _
      ((Member.linearImage_congr (E.member z) (A z) (cylinderTime_mem y) (hA z) (hu z) (h₀ z)
      (contDiff_edgeTime _ _) (hI' := fun _ ↦ ⟨zero_le_one, le_rfl⟩) (hA' := hA z) (hu' := hu z)
        (h₀' := h₀ z) (hc' := contDiff_const) (Member.SameOn.refl _) (fun _ _ ↦ rfl) hy).tangle_eq
          rfl (hP x y) (hend x z)))
    let V : C(ExtSimplex L.unop.len, Fin (k + (n + 1)) → ℝ) := η.app L z
    let v : C(ExtSimplex L.unop.len, Mark k n) := W.app L y
    let f : ℝ → Mark k n := fun t ↦
      let m := (markTwistAction k n).act (timesEuclid (horizontalLift (A z (s.1, t)))) (v s)
      (m.1, m.2.1, m.2.2 + t • V s)
    exact congrArg f (hy s)

end MemberFamily

end TangleGeneral.Higher
