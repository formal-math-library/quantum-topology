import Canon.CobordismGeneral.Values.Proofs.CapHalves.HomotopyClasses
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.TangleGeneral.Values.Proofs.BaseStep.CapValues
import Canon.TangleGeneral.Values.Proofs.BaseStep.Halves
import Canon.TangleGeneral.Values.Proofs.Pointed.SquareCell

/-!
# Fillers of the cell over a boundary of a cap

A family of boundaries of caps of a based plane which are constant at the object on the bottom and
the outer sides has the boundary of the square as a map out of the boundary of the cell.  Fillers
of the cell over it are the caps on these boundaries.  So, through an equivalence of configurations
with the family, a value is a weak equivalence on configurations with chosen fillers as soon as it
is one on the pairs of a boundary and a chosen cap.

## Main definitions

* `TangleGeneral.Values.cellBoundary g hg`: the boundaries, as maps out of the boundary of the cell.
* `TangleGeneral.Values.cellCorner g hg`: fillers of the cell over them, as maps out of the corner.

## Main results

* `TangleGeneral.Values.isPullback_cellCorner`: **fillers of the cell are caps on the boundaries.**
* `TangleGeneral.Values.isWeakEquivalence_components_cellFillers`: the transport of values.
* `TangleGeneral.Values.rlp_capValues_of_capPairs`: **values of universal caps on a band.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CobordismLow.Local (pairCorner cornerBoundary cornerBoundary_le capPairs)
open Canon (mapSpace componentsSubcomplex componentsLift)
open TangleGeneral.DimensionOne (capped universalFamily familyLabel cappedAt)
open CobordismGeneral.Values (homotopyClasses exists_isWeakEquivalence_homotopyClasses)

noncomputable section

namespace TangleGeneral.Values

open MonoidalCategory CartesianMonoidalCategory in
/-- **Values along a homotopy.**  A value which is a weak equivalence on chosen components of the
fillers at the end of a homotopy is one on the components carried to its start. -/
theorem isWeakEquivalence_homotopyClasses {W B E K : SSet.{0}} [SSet.KanComplex W]
    [SSet.KanComplex B] {κ : E ⟶ B} [Fibration κ] {w₀ w₁ : W ⟶ B} {H : W ⊗ Δ[1] ⟶ B}
    (h₀ : SSet.ι₀ ≫ H = w₀) (h₁ : SSet.ι₁ ≫ H = w₁)
    {U : Set (SSet.π₀ (pullback w₁ κ : SSet.{0}))} {ev : W ⟶ K}
    (h : Canon.IsWeakEquivalence ((componentsSubcomplex _ U).ι ≫ pullback.fst w₁ κ ≫ ev)) :
    Canon.IsWeakEquivalence
      ((componentsSubcomplex _ (homotopyClasses H κ U)).ι ≫ pullback.fst w₀ κ ≫ ev) := by
  let s : (componentsSubcomplex (pullback w₁ κ) U).toSSet ⟶ W :=
    (componentsSubcomplex _ U).ι ≫ pullback.fst w₁ κ
  let r : (componentsSubcomplex (pullback w₁ κ) U).toSSet ⟶ E :=
    (componentsSubcomplex _ U).ι ≫ pullback.snd w₁ κ
  have e₁ : s ≫ w₁ = r ≫ κ := by simp only [s, r, Category.assoc, pullback.condition]
  let bot : (componentsSubcomplex (pullback w₁ κ) U).toSSet.Subcomplex := ⊥
  let top : bot.toSSet ⊗ Δ[1] ⟶ E :=
    { app := fun _ ↦ ↾fun z ↦ False.elim z.1.2
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ False.elim z.1.2 }
  obtain ⟨G, hG, -, hG₁⟩ := HigherCat.exists_lift_cylinder_of_mono bot.ι (p := κ) (s ▷ _ ≫ H) top
    1 r (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ False.elim z.1.2)
    (e₁.symm.trans ((congrArg (s ≫ ·) h₁.symm).trans (SSet.ι₁_comp_assoc s H).symm))
    (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ False.elim z.2)
  have e₀ : s ≫ w₀ = (SSet.ι₀ ≫ G) ≫ κ := by
    rw [← h₀]
    exact (SSet.ι₀_comp_assoc s H).symm.trans
      ((congrArg (SSet.ι₀ ≫ ·) hG.symm).trans (Category.assoc _ _ _).symm)
  have hmem : ∀ z, SSet.π₀.mk ((pullback.lift s r e₁).app (op ⦋0⦌) z) ∈ U := fun z ↦ by
    rw [show pullback.lift s r e₁ = (componentsSubcomplex _ U).ι from
      pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)]
    exact Canon.π₀_mk_mem_of_componentsSubcomplex U z
  have hid : componentsLift U (pullback.lift s r e₁) hmem = 𝟙 _ :=
    (cancel_mono (componentsSubcomplex _ U).ι).1 ((Canon.componentsLift_ι _ _ _).trans
      ((pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) :
        pullback.lift s r e₁ = (componentsSubcomplex _ U).ι).trans (Category.id_comp _).symm))
  obtain ⟨hm, hk⟩ := exists_isWeakEquivalence_homotopyClasses (p := κ) h₀ h₁ G hG rfl
    (hG₁ : SSet.ι₁ ≫ G = r) e₀ e₁ U ⟨hmem, hid ▸ .of_isIso _⟩
  refine (Canon.IsWeakEquivalence.comp_iff_right hk).1 ?_
  rw [Canon.componentsLift_ι_assoc, pullback.lift_fst_assoc]
  simpa [s] using h

/-- The square of the corner meets the base only in the bottom and the outer sides. -/
theorem baseTrace_le_outer :
    faceTrace cornerBase squareFace squareFace_mem ≤
      faceTrace outerBase squareFace squareFace_mem := by
  intro J l z hz
  have h₂ : (2 : Fin 4) ∉ (labelledFace (squareFace ≫ z)).1 0 := fun h ↦ by
    obtain ⟨q, hq⟩ := (mem_labelledFace_iff _ 0 _).1 h
    exact (by decide : ∀ v : Fin 2,
      (SimplexCategory.mkOfLe (n := 3) 1 3 (Fin.le_last 1)).toOrderHom v ≠ 2) _ hq
  exact ⟨hz, fun h ↦ h₂ (h.2.1 (Finset.mem_singleton_self _))⟩

/-- Restricting the part of a face to a smaller part and into a larger shape. -/
theorem homOfLE_faceTraceMap {M : ℕ} {K : Fin M → SimplexCategory}
    {J : (Fin M → SimplexCategory)ᵒᵖ} {b₀ b₁ b₂ t : Faces K} (f : op K ⟶ J)
    (h : labelledFace f ∈ t) (h₁₂ : b₁ ≤ b₂) (h₀₂ : faceTrace b₀ f h ≤ faceTrace b₂ f h)
    (h₀₁ : faceTrace b₀ f h ≤ faceTrace b₁ f h) :
    Local.Sub.homOfLE h₀₂ ≫ faceTraceMap b₂ f h =
      (Local.Sub.homOfLE h₀₁ ≫ faceTraceMap b₁ f h) ≫ shapeMap h₁₂ :=
  rfl

/-- Boundaries constant on the bottom and the outer sides are constant on the base of the
square. -/
theorem precomp_baseTrace {Y : Local.Diagram 2} {y : NUpleSimplicialSpace.Obj Y} {N : SSet.{0}}
    (g : N ⟶ mapSpace (shape cornerBoundary).toDiagram Y)
    (hg : g ≫ mapSpace.precomp (shapeMap (outerBase_le_left.trans
        (CobordismLow.Local.cornerLeft_le.trans CobordismLow.Local.cornerSides_le))) Y =
      SSet.const (constVertex (shape outerBase).toDiagram y)) :
    (g ≫ mapSpace.precomp (faceTraceMap cornerBoundary squareFace squareFace_mem) Y) ≫
        mapSpace.precomp
          (Local.Sub.homOfLE (faceTrace_mono cornerBase_le_boundary squareFace squareFace_mem)) Y =
      SSet.stdSimplex.isTerminalObj₀.from N ≫
        (SSet.const (constVertex (faceTrace cornerBase squareFace squareFace_mem).toDiagram y) :
          Δ[0] ⟶ _) := by
  let u := outerBase_le_left.trans
    (CobordismLow.Local.cornerLeft_le.trans CobordismLow.Local.cornerSides_le)
  have e : Local.Sub.homOfLE (faceTrace_mono cornerBase_le_boundary squareFace squareFace_mem) ≫
      faceTraceMap cornerBoundary squareFace squareFace_mem =
      (Local.Sub.homOfLE baseTrace_le_outer ≫ faceTraceMap outerBase squareFace squareFace_mem) ≫
        shapeMap u := homOfLE_faceTraceMap _ _ _ _ _
  rw [Category.assoc, ← Canon.mapSpace.precomp_comp, e, Canon.mapSpace.precomp_comp,
    ← Category.assoc, hg, SSet.const_comp, precomp_constVertex, SSet.comp_const]

variable {j : ℕ} {X : Local.Diagram (j + 2)} {x : NUpleSimplicialSpace.Obj X} {N : SSet.{0}}
  (g : N ⟶ mapSpace (shape cornerBoundary).toDiagram (basedPlane j X x))
  (hg : g ≫ mapSpace.precomp (shapeMap (outerBase_le_left.trans
      (CobordismLow.Local.cornerLeft_le.trans CobordismLow.Local.cornerSides_le)))
        (basedPlane j X x) =
    SSet.const (constVertex (shape outerBase).toDiagram (basedPoint j X x)))

/-- The boundaries, restricted to the part of the square, are based there. -/
def boundarySquare : N ⟶ basedTrace (basedPlane j X x) (basedPoint j X x) cornerBase_le_boundary
    squareFace squareFace_mem :=
  pullback.lift (g ≫ mapSpace.precomp (faceTraceMap cornerBoundary squareFace squareFace_mem) _)
    (SSet.stdSimplex.isTerminalObj₀.from _) (precomp_baseTrace g hg)

/-- **The boundaries, as maps out of the boundary of the cell.** -/
def cellBoundary : N ⟶
    mapSpace (HigherCat.representableBoundary.{0} (HigherCat.cellIndex (j + 2) (j + 2))) X :=
  boundarySquare g hg ≫ traceToBoundary X x

/-- Fillers of the cell over the boundaries, as based squares. -/
def cellSquare :
    pullback (cellBoundary g hg)
        (mapSpace.precomp (HigherCat.representableBoundaryι _) X) ⟶
      basedFace (basedPlane j X x) (basedPoint j X x) cornerBase squareFace squareFace_mem :=
  (isPullback_squareToCell X x).lift (pullback.fst _ _ ≫ boundarySquare g hg) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans pullback.condition)

/-- Maps out of the corner are pairs of a boundary and a square on the part in it. -/
theorem isPullback_cornerSquare (Y : Local.Diagram 2) :
    IsPullback (mapSpace.precomp (shapeMap cornerBoundary_le) Y)
      (mapSpace.precomp (faceMap squareFace squareFace_mem) Y)
      (mapSpace.precomp (faceTraceMap cornerBoundary squareFace squareFace_mem) Y)
      (mapSpace.precomp (faceTrace cornerBoundary squareFace squareFace_mem).ι Y) :=
  Canon.mapSpace.isPullback_precomp
    (Local.Sub.isPushout_attach (faceMap squareFace squareFace_mem ≫ (shape pairCorner).ι)
      (shape_mono cornerBoundary_le)
      (fun z ↦ pairCorner.lower (labelledFace_comp_le squareFace z) squareFace_mem)
      (fun z hz ↦ (mem_cornerBoundary_or_of_corner z hz).imp id fun ⟨a, ha⟩ ↦ ⟨a, ha⟩)
      fun a a' _ _ e ↦ squareFace_comp_injective a a' e) Y

/-- **Fillers of the cell over the boundaries, as maps out of the corner.** -/
def cellCorner :
    pullback (cellBoundary g hg)
        (mapSpace.precomp (HigherCat.representableBoundaryι _) X) ⟶
      mapSpace (shape pairCorner).toDiagram (basedPlane j X x) :=
  (isPullback_cornerSquare _).lift (pullback.fst _ _ ≫ g) (cellSquare g hg ≫ pullback.fst _ _) (by
    have h := (isPullback_basedFaceBoundary (basedPlane j X x) (basedPoint j X x)
      cornerBase_le_boundary squareFace squareFace_mem).w
    rw [Category.assoc, Category.assoc, ← h, cellSquare,
      (isPullback_squareToCell X x).lift_fst_assoc, Category.assoc, boundarySquare,
      pullback.lift_fst])

/-- **Fillers of the cell are caps on the boundaries.** -/
theorem isPullback_cellCorner :
    IsPullback (pullback.fst (cellBoundary g hg)
        (mapSpace.precomp (HigherCat.representableBoundaryι _) X)) (cellCorner g hg) g
      (mapSpace.precomp (shapeMap cornerBoundary_le) (basedPlane j X x)) := by
  have h₁ : IsPullback (pullback.fst (cellBoundary g hg)
      (mapSpace.precomp (HigherCat.representableBoundaryι _) X)) (cellSquare g hg)
        (boundarySquare g hg) (basedFaceBoundary (basedPlane j X x) (basedPoint j X x)
          cornerBase_le_boundary squareFace squareFace_mem) := by
    refine IsPullback.of_bot ?_ ((isPullback_squareToCell X x).lift_fst _ _ _).symm
      (isPullback_squareToCell X x)
    rw [cellSquare, (isPullback_squareToCell X x).lift_snd]
    exact IsPullback.of_hasPullback _ _
  have h₂ := h₁.paste_vert (isPullback_basedFaceBoundary (basedPlane j X x) (basedPoint j X x)
    cornerBase_le_boundary squareFace squareFace_mem)
  refine IsPullback.of_bot ?_ ((isPullback_cornerSquare _).lift_fst _ _ _).symm
    (isPullback_cornerSquare _)
  rw [cellCorner, (isPullback_cornerSquare _).lift_snd]
  rw [boundarySquare, pullback.lift_fst] at h₂
  exact h₂

/-- **Values on configurations with chosen fillers of the cell** from those on the pairs of a
boundary and a chosen cap. -/
theorem isWeakEquivalence_components_cellFillers (hX : Canon.IsInjectivelyFibrant X)
    (hY : Canon.IsInjectivelyFibrant (basedPlane j X x)) [SSet.KanComplex N] {N' V : SSet.{0}}
    [SSet.KanComplex N'] {a : N' ⟶ N} (ha : Canon.IsWeakEquivalence a)
    {β' : N' ⟶ mapSpace
      (HigherCat.representableBoundary.{0} (HigherCat.cellIndex (j + 2) (j + 2))) X}
    (hβ : β' = a ≫ cellBoundary g hg)
    {U : Set (SSet.π₀ (mapSpace (shape pairCorner).toDiagram (basedPlane j X x)))}
    {S' : Set (SSet.π₀ (pullback β'
      (mapSpace.precomp (HigherCat.representableBoundaryι _) X) : SSet.{0}))}
    (hS : ∀ c, c ∈ S' ↔ SSet.mapπ₀ (pullback.map _ _ _ _ a (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans hβ) (by simp) ≫ cellCorner g hg) c ∈ U)
    {ev : N ⟶ V}
    (h : Canon.IsWeakEquivalence ((capPairs g
      (mapSpace.precomp (shapeMap cornerBoundary_le) (basedPlane j X x)) U).ι ≫
        pullback.fst _ _ ≫ ev)) :
    Canon.IsWeakEquivalence
      ((componentsSubcomplex _ S').ι ≫ pullback.fst _ _ ≫ a ≫ ev) := by
  subst hβ
  have := Canon.mapSpace.fibration_precomp (HigherCat.representableBoundaryι
    (HigherCat.cellIndex (j + 2) (j + 2))) hX
  have := Canon.mapSpace.fibration_precomp (shapeMap cornerBoundary_le) hY
  let κ := mapSpace.precomp
    (HigherCat.representableBoundaryι (HigherCat.cellIndex (j + 2) (j + 2))) X
  let m : pullback (a ≫ cellBoundary g hg) κ ⟶ pullback (cellBoundary g hg) κ :=
    pullback.map _ _ _ _ a (𝟙 _) (𝟙 _) (Category.comp_id _) (by simp)
  have sqm : IsPullback (pullback.fst (a ≫ cellBoundary g hg) κ) m a
      (pullback.fst (cellBoundary g hg) κ) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)
    rw [pullback.lift_snd, Category.comp_id]
    exact IsPullback.of_hasPullback _ _
  have sq := sqm.paste_vert (isPullback_cellCorner g hg)
  refine isWeakEquivalence_components_of_capPairs (φ := sq.isoPullback.hom) ha
    (.of_isIso _) sq.isoPullback_hom_fst (U := U) (fun c ↦ ?_) h
  rw [hS, sq.isoPullback_hom_snd]

open MonoidalCategory in
/-- **Values on configurations with chosen fillers of the cell** from those on the pairs of a
boundary and a chosen cap, when the boundaries give the configurations up to equivalence and
their boundaries of the cell up to homotopy. -/
theorem isWeakEquivalence_components_cellFillers_of_map (hX : Canon.IsInjectivelyFibrant X)
    (hY : Canon.IsInjectivelyFibrant (basedPlane j X x)) [SSet.KanComplex N] {N' V : SSet.{0}}
    [SSet.KanComplex N'] {f : N ⟶ N'} (hf : Canon.IsWeakEquivalence f)
    {β' : N' ⟶ mapSpace
      (HigherCat.representableBoundary.{0} (HigherCat.cellIndex (j + 2) (j + 2))) X}
    {H : N ⊗ Δ[1] ⟶ mapSpace
      (HigherCat.representableBoundary.{0} (HigherCat.cellIndex (j + 2) (j + 2))) X}
    (h₀ : SSet.ι₀ ≫ H = f ≫ β') (h₁ : SSet.ι₁ ≫ H = cellBoundary g hg)
    {U : Set (SSet.π₀ (mapSpace (shape pairCorner).toDiagram (basedPlane j X x)))}
    {S' : Set (SSet.π₀ (pullback β'
      (mapSpace.precomp (HigherCat.representableBoundaryι _) X) : SSet.{0}))}
    (hS : ∀ c, SSet.mapπ₀ (pullback.map (f ≫ β') _ β' _ f (𝟙 _) (𝟙 _)
        (Category.comp_id _) (by simp)) c ∈ S' ↔
      c ∈ homotopyClasses H (mapSpace.precomp (HigherCat.representableBoundaryι _) X)
        (SSet.mapπ₀ (cellCorner g hg) ⁻¹' U))
    {v : N' ⟶ V}
    (h : Canon.IsWeakEquivalence ((capPairs g
      (mapSpace.precomp (shapeMap cornerBoundary_le) (basedPlane j X x)) U).ι ≫
        pullback.fst _ _ ≫ f ≫ v)) :
    Canon.IsWeakEquivalence ((componentsSubcomplex _ S').ι ≫ pullback.fst _ _ ≫ v) := by
  have := Canon.mapSpace.fibration_precomp (HigherCat.representableBoundaryι
    (HigherCat.cellIndex (j + 2) (j + 2))) hX
  have : SSet.KanComplex (mapSpace
      (HigherCat.representableBoundary.{0} (HigherCat.cellIndex (j + 2) (j + 2))) X) :=
    Canon.mapSpace.kanComplex hX
  let κ := mapSpace.precomp
    (HigherCat.representableBoundaryι (HigherCat.cellIndex (j + 2) (j + 2))) X
  let U' : Set (SSet.π₀ (pullback (cellBoundary g hg) κ : SSet.{0})) :=
    SSet.mapπ₀ (cellCorner g hg) ⁻¹' U
  have key := isWeakEquivalence_components_cellFillers g hg hX hY (a := 𝟙 N) (.of_isIso _)
    (β' := cellBoundary g hg) (Category.id_comp _).symm (S' := U') (ev := f ≫ v) (U := U)
    (fun c ↦ by
      rw [show pullback.map (cellBoundary g hg) κ (cellBoundary g hg) κ (𝟙 N) (𝟙 _) (𝟙 _)
          (by simp) (by simp) = 𝟙 _ from pullback.map_id, Category.id_comp]
      rfl) h
  rw [Category.id_comp] at key
  have key₀ := isWeakEquivalence_homotopyClasses (κ := κ) h₀ h₁ key
  have := Canon.fibration_pullback_fst (f ≫ β') κ
  have := Canon.fibration_pullback_fst β' κ
  let m : pullback (f ≫ β') κ ⟶ pullback β' κ :=
    pullback.map _ _ _ _ f (𝟙 _) (𝟙 _) (Category.comp_id _) (by simp [κ])
  have hm : Canon.IsWeakEquivalence m := by
    refine hf.of_isPullback (p := pullback.fst β' κ) (c := pullback.fst (f ≫ β') κ) ?_
    refine IsPullback.of_right (h₁₂ := pullback.snd _ _) (h₂₂ := β') ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback _ _).flip
    rw [pullback.lift_snd, Category.comp_id]
    exact (IsPullback.of_hasPullback _ _).flip
  have : SSet.KanComplex (pullback (f ≫ β') κ : SSet.{0}) :=
    isFibrant_of_fibration (pullback.fst _ κ)
  have : SSet.KanComplex (pullback β' κ : SSet.{0}) := isFibrant_of_fibration (pullback.fst β' κ)
  have hk := Canon.isWeakEquivalence_componentsLift (S := homotopyClasses H κ U') (T := S') hm
    (fun c ↦ (hS c).symm) (Canon.componentsLift_ι S'
      ((componentsSubcomplex _ (homotopyClasses H κ U')).ι ≫ m) fun z ↦ by
        rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk m]
        exact (hS _).2 (Canon.π₀_mk_mem_of_componentsSubcomplex (homotopyClasses H κ U') z))
  refine (Canon.IsWeakEquivalence.comp_iff_right hk).1 ?_
  rw [Canon.componentsLift_ι_assoc, Category.assoc]
  refine Eq.subst (motive := Canon.IsWeakEquivalence) ?_ key₀
  rw [show m ≫ pullback.fst β' κ ≫ v = pullback.fst _ _ ≫ f ≫ v from
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v) (pullback.lift_fst _ _ _)).trans
      (Category.assoc _ _ _))]

variable {T Conf Band VBand CapBand ConfBand : SSet.{0}} {label : Conf ⟶ T}
  {β : Conf ⟶ mapSpace
    (HigherCat.representableBoundary.{0} (HigherCat.cellIndex (j + 2) (j + 2))) X}
  {P : Set (SSet.π₀ (capped β
    (mapSpace.precomp (HigherCat.representableBoundaryι _) X)))}
  {p : Band ⟶ T} {labelBand : ConfBand ⟶ Band} {bConf : ConfBand ⟶ Conf}

open MonoidalCategory in
/-- **Values of universal caps are a trivial fibration over a band** when over one point in each of
its components the boundaries give the configurations up to equivalence and homotopy, with their
values,
and the value is a weak equivalence on the pairs of a boundary and a universal cap. -/
theorem rlp_capValues_of_capPairs (hX : Canon.IsInjectivelyFibrant X)
    (hY : Canon.IsInjectivelyFibrant (basedPlane j X x)) [SSet.KanComplex N]
    [SSet.KanComplex Band] {εBand : VBand ⟶ Band} [Fibration εBand] [Fibration label]
    (hConf : labelBand ≫ p = bConf ≫ label) {capLabel : CapBand ⟶ Band} [Fibration capLabel]
    {bCap : CapBand ⟶ universalFamily β (mapSpace.precomp (HigherCat.representableBoundaryι _) X) P}
    (sqCap : IsPullback capLabel bCap p
      (familyLabel label β (mapSpace.precomp (HigherCat.representableBoundaryι _) X) P))
    {capConf : CapBand ⟶ ConfBand} (hcap : capConf ≫ labelBand = capLabel)
    (hcap' : capConf ≫ bConf = bCap ≫ (componentsSubcomplex (capped β
      (mapSpace.precomp (HigherCat.representableBoundaryι _) X)) P).ι ≫ pullback.fst _ _)
    {toBand : ConfBand ⟶ VBand} (hband : toBand ≫ εBand = labelBand)
    [Fibration (capConf ≫ toBand)]
    (U : Set (SSet.π₀ (mapSpace (shape pairCorner).toDiagram (basedPlane j X x))))
    (h : ∀ s : Band _⦋0⦌, ∃ a : Band _⦋0⦌, SSet.π₀.mk a = SSet.π₀.mk s ∧
      ∃ (f : N ⟶ pullback label (SSet.const (X := Δ[0]) (p.app (op ⦋0⦌) a)))
        (H : N ⊗ Δ[1] ⟶ mapSpace
          (HigherCat.representableBoundary.{0} (HigherCat.cellIndex (j + 2) (j + 2))) X)
        (v : pullback label (SSet.const (X := Δ[0]) (p.app (op ⦋0⦌) a)) ⟶
          pullback εBand (SSet.const (X := Δ[0]) a)),
        SSet.ι₀ ≫ H =
            f ≫ pullback.fst label (SSet.const (X := Δ[0]) (p.app (op ⦋0⦌) a)) ≫ β ∧
        SSet.ι₁ ≫ H = cellBoundary g hg ∧
        Canon.IsWeakEquivalence f ∧
        bandFibre hConf a ≫ v = pullback.map _ _ εBand (SSet.const (X := Δ[0]) a) toBand
            (𝟙 _) (𝟙 _) (by simp [hband]) (by simp) ∧
        (∀ c, SSet.mapπ₀ (pullback.map (f ≫ pullback.fst label
              (SSet.const (X := Δ[0]) (p.app (op ⦋0⦌) a)) ≫ β) _ _ _ f (𝟙 _) (𝟙 _)
            (Category.comp_id _) (by simp)) c ∈
              SSet.mapπ₀ (cappedAt label β _ (p.app (op ⦋0⦌) a)) ⁻¹' P ↔
          c ∈ homotopyClasses H (mapSpace.precomp (HigherCat.representableBoundaryι _) X)
            (SSet.mapπ₀ (cellCorner g hg) ⁻¹' U)) ∧
        Canon.IsWeakEquivalence ((capPairs g
          (mapSpace.precomp (shapeMap cornerBoundary_le) (basedPlane j X x)) U).ι ≫
            pullback.fst _ _ ≫ f ≫ v)) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (capConf ≫ toBand) := by
  refine rlp_capValues_of_fibre hConf sqCap hcap hcap' hband fun s ↦ ?_
  obtain ⟨a, ha, f, H, v, h₀, h₁, hwe, hv, hS, hR⟩ := h s
  have := Canon.fibration_pullback_snd label (SSet.const (X := Δ[0]) (p.app (op ⦋0⦌) a))
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := HigherCat.kanComplex_stdSimplex_zero
  have : SSet.KanComplex (pullback label (SSet.const (X := Δ[0]) (p.app (op ⦋0⦌) a)) : SSet.{0}) :=
    isFibrant_of_fibration (pullback.snd label _)
  exact ⟨a, ha, v, hv,
    isWeakEquivalence_components_cellFillers_of_map g hg hX hY hwe h₀ h₁ hS hR⟩

end TangleGeneral.Values
