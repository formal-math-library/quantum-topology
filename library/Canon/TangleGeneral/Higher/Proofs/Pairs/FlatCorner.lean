import Canon.TangleGeneral.Higher.Proofs.Pairs.CornerSlide
import Canon.TangleGeneral.Higher.Proofs.Pairs.FlatBirths
import Canon.TangleGeneral.Values.Proofs.ForcedUnits.AlignedCorner

/-!
# The two configurations of flat births have one corner

At one parameter the flat birth members of the configuration of a pair and of the mirrored one
have the same planes and turns.  The bending cap over these, with a constant mark, joins the corner
of the first to the shifted corner of the second in any class which contains it on the faces of the
corner, and so in whatever receives this class.

## Main definitions

* `TangleGeneral.Higher.Member.bendingCap`: the member of the bending cap over a plane.

## Main results

* `TangleGeneral.Higher.π₀_mk_corner_of_isFlatBirth`: **the two corners lie in one component.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Function HigherBord HigherTangle
open HigherCat hiding cellIndex
open CobordismLow.DimensionTwo.DualPart (cellIndex)
open CobordismLow.Local (pairIndex pairRegion pairCorner)
open CobordismGeneral.Generation (cubePairIndex cubeRegion cubeFaces)
open CobordismGeneral.Values (mirrorRegion shiftVertices)
open TangleGeneral.Generation (pairIntervals faceIntervals mirrorGrid chirality)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Continuous (constMark markedTangles)
open TangleGeneral.Values (Faces shape shapeMap plane planeIndex cubeReading prefixFace
  prefixFace_mem_cubeFaces labelledFace faceValue corepToRepresentable cornerSlide
  alignedSlideHeight shiftedCorner regionCorner prefixMap prefixFace_comp_left
  prefixFace_comp_right)
open Canon (mapSpace)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 2)}

/-- The one point of the extended simplex of dimension zero. -/
theorem extSimplex_zero_val (s : ExtSimplex 0) : s.1 = Pi.single 0 1 := funext fun i ↦ by
  obtain rfl : i = 0 := Fin.eq_zero i
  have h := s.2
  rw [Fin.sum_univ_one] at h
  simpa using h

/-- **The bending cap** over the plane and the turn of a member at one parameter. -/
def Member.bendingCap (M : Member k (n + 1) 0) (p : Fin (n + 2)) : Member k (n + 1) 1 where
  dir _ := M.dir (Pi.single 0 1)
  along _ := M.along (Pi.single 0 1)
  height q := flatHeight p alignedSlideHeight (M.dir (Pi.single 0 1) q.1, q.2)
  turn q := M.turn (⟨Pi.single 0 1, by simp⟩, q.2)
  smooth_dir := contDiff_const
  continuous_along := continuous_const
  along_dir _ v := M.along_dir ⟨Pi.single 0 1, by simp⟩ v
  smooth_height := (contDiff_flatHeight Values.contDiff_alignedSlideHeight).comp
    (((M.dir (Pi.single 0 1)).contDiff.comp contDiff_fst).prodMk contDiff_snd)
  continuous_turn := M.continuous_turn.comp (continuous_const.prodMk continuous_snd)
  injective_turn _ := M.injective_turn _
  turn_zero _ := M.turn_zero _
  turn_one _ := M.turn_one _

/-- The bending cap is a flat birth with its profile. -/
theorem Member.isFlatBirth_bendingCap {M : Member k (n + 1) 0} {c : Bool}
    (h : M.IsFlatBirth p (pairAxisProfile c fun _ ↦ 0)) :
    (M.bendingCap p).IsFlatBirth p alignedSlideHeight where
  hasRowAxes _ := h.hasRowAxes ⟨Pi.single 0 1, by simp⟩
  height_eq _ _ := rfl

/-- At an end of the edge the bending cap is the member of the cubic of that chirality. -/
theorem Member.sameOn_bendingCap {M M' : Member k (n + 1) 0} (v : Fin 2)
    (hM' : M'.IsFlatBirth p (pairAxisProfile (v == 0) fun _ ↦ 0))
    (hdir : ∀ s : ExtSimplex 0, M'.dir s.1 = M.dir s.1)
    (halong : ∀ s : ExtSimplex 0, M'.along s.1 = M.along s.1) (hturn : M'.turn = M.turn) :
    ((M.bendingCap p).spatial fun _ : Fin 1 ↦ v).SameOn M' where
  dir s := by rw [hdir, extSimplex_zero_val s]; rfl
  along s := by rw [halong, extSimplex_zero_val s]; rfl
  height τ s := by
    rw [hM'.height_eq τ s, hdir]
    show flatHeight p alignedSlideHeight
      (M.dir (Pi.single 0 1) τ, (ExtSimplex.map (fun _ : Fin 1 ↦ v) s).1) = _
    rw [Values.map_const_eq_vertex, extSimplex_zero_val s]
    simp only [flatHeight, pairAxisProfile]
    exact congrArg (· + _) (Values.alignedSlideHeight_vertex v _)
  turn := by
    funext q
    rw [hturn]
    exact congrArg (fun s : ExtSimplex 0 ↦ M.turn (s, q.2))
      (Subtype.ext (extSimplex_zero_val q.1).symm)

/-- The bending cap is placed on the faces of the corner. -/
theorem Member.isPlaced_bendingCap {M : Member k (n + 1) 0} {c : Bool}
    (hM : M.IsFlatBirth p (pairAxisProfile c fun _ ↦ 0))
    {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J)
    (h : labelledFace f ∈ pairCorner) :
    (M.bendingCap p).sheet.IsPlaced fun i ↦
      (cornerSlide (k + n) i).reindex ((prefixFace (k + n) f).unop i).toOrderHom :=
  (Member.isFlatBirth_bendingCap hM).isPlaced_sheet Values.contDiff_alignedSlideHeight
    (isPairPlaced_cornerSlide _ (prefixFace_mem_cubeFaces (k + n) h))

section Marked

variable {m : ℕ} (v : Mark k m) {K K' : (Fin (k + (m + 1)) → SimplexCategory)ᵒᵖ}

/-- Selecting intervals for a member with a constant mark. -/
theorem constMark_tangle_reindex (U : K ⟶ K') {l : SimplexCategoryᵒᵖ}
    (M : Member k m l.unop.len)
    {I : ∀ i, IntSimplex (K.unop i).len l.unop.len}
    {I' : ∀ i, IntSimplex (K'.unop i).len l.unop.len} (hI : M.sheet.IsPlaced I)
    (hI' : M.sheet.IsPlaced I') (e : ∀ i, I' i = (I i).reindex (U.unop i).toOrderHom) :
    ((constMark k (m + 1) v).app K').app l (M.sheet.tangle hI') =
      ((markedTangles (baseMap 0 k (m + 1)) (Mark k m)).map U).app l
        (((constMark k (m + 1) v).app K).app l (M.sheet.tangle hI)) := by
  obtain rfl := funext e
  refine Eq.trans (congrArg (((constMark k (m + 1) v).app K').app l)
    (Higher.Sheet.tangle_reindex (C := M.sheet) hI _).symm) ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    ((constMark k (m + 1) v).naturality U) l) (M.sheet.tangle hI)

/-- Restricting a member with a constant mark along a map of parameters. -/
theorem constMark_tangle_map {l l' : SimplexCategoryᵒᵖ} (φ : l ⟶ l')
    {M : Member k m l.unop.len} {M' : Member k m l'.unop.len}
    (so : (M.spatial φ.unop.toOrderHom).SameOn M')
    {I : ∀ i, IntSimplex (K.unop i).len l.unop.len}
    {I' : ∀ i, IntSimplex (K.unop i).len l'.unop.len} (hI : M.sheet.IsPlaced I)
    (hI' : M'.sheet.IsPlaced I') (e : ∀ i, (I i).spatial φ.unop.toOrderHom = I' i) :
    ((markedTangles (baseMap 0 k (m + 1)) (Mark k m)).obj K).map φ
        (((constMark k (m + 1) v).app K).app l (M.sheet.tangle hI)) =
      ((constMark k (m + 1) v).app K).app l' (M'.sheet.tangle hI') := by
  cases funext e
  refine (ConcreteCategory.congr_hom (((constMark k (m + 1) v).app K).naturality φ)
    (M.sheet.tangle hI)).symm.trans ?_
  refine congrArg (((constMark k (m + 1) v).app K).app l') ?_
  exact (Member.tangle_spatial M hI φ.unop.toOrderHom (hI.spatial M.sheet _)).trans
    (so.tangle_eq rfl _ hI')

end Marked

variable {S : SSet.{0}} (E E' : MemberFamily k (n + 1) S)
  (hJ : ∀ {l m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) i,
    (pairIntervals (𝟙 (cubePairIndex (k + n))) l i).spatial f =
      pairIntervals (𝟙 (cubePairIndex (k + n))) m i)
  (hρ : E.IsPlacedOver (pairIntervals (𝟙 (cubePairIndex (k + n))))
    ((shape (cubeRegion (k + n))).ι ≫ corepToRepresentable _))
  (hJ' : ∀ {l m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) i,
    (faceIntervals (mirrorGrid (k + n)) (𝟙 (cubePairIndex (k + n))) l i).spatial f =
      faceIntervals (mirrorGrid (k + n)) (𝟙 (cubePairIndex (k + n))) m i)
  (hρ' : E'.IsPlacedOver (faceIntervals (mirrorGrid (k + n)) (𝟙 (cubePairIndex (k + n))))
    ((shape (cubeFaces (k + n) mirrorRegion)).ι ≫ corepToRepresentable _))
  (v : Mark k (n + 1))
  {W : Local.Sub (markedTangles (baseMap 0 k (n + 1 + 1)) (Mark k (n + 1)))}
  {Y : Local.Diagram (k + n + 2)} (f : W.toDiagram ⟶ Y)
  (C : (shape (cubeRegion (k + n))).toDiagram ⋙ tensorRight S ⟶ W.toDiagram)
  (hC : C ≫ W.ι = E.toTang hJ hρ ≫ constMark k (n + 1 + 1) v)
  (C' : (shape (cubeFaces (k + n) mirrorRegion)).toDiagram ⋙ tensorRight S ⟶ W.toDiagram)
  (hC' : C' ≫ W.ι = E'.toTang hJ' hρ' ≫ constMark k (n + 1 + 1) v) (a : S _⦋0⦌)
  (ha : (E.member a).IsFlatBirth p (pairAxisProfile true fun _ ↦ 0))
  (ha' : (E'.member a).IsFlatBirth p (pairAxisProfile false fun _ ↦ 0))
  (hdir : ∀ s : ExtSimplex 0, (E'.member a).dir s.1 = (E.member a).dir s.1)
  (halong : ∀ s : ExtSimplex 0, (E'.member a).along s.1 = (E.member a).along s.1)
  (hturn : (E'.member a).turn = (E.member a).turn)

/-- The bending cap on a face of the corner, as a marked tangle. -/
def cornerCap {J : (Fin 2 → SimplexCategory)ᵒᵖ} (g : op pairIndex ⟶ J)
    (h : labelledFace g ∈ pairCorner) :
    ((markedTangles (baseMap 0 k (n + 1 + 1)) (Mark k (n + 1))).obj
      ((planeIndex (k + n)).op.obj J)) _⦋1⦌ :=
  ((constMark k (n + 1 + 1) v).app _).app (op ⦋1⦌)
    (((E.member a).bendingCap p).sheet.tangle (Member.isPlaced_bendingCap ha g h))

/-- The faces of the caps are caps. -/
theorem cornerCap_comp {J J' : (Fin 2 → SimplexCategory)ᵒᵖ} (g : op pairIndex ⟶ J) (u : J ⟶ J')
    (h : labelledFace g ∈ pairCorner) (h' : labelledFace (g ≫ u) ∈ pairCorner) :
    cornerCap E v a ha (g ≫ u) h' =
      ((markedTangles (baseMap 0 k (n + 1 + 1)) (Mark k (n + 1))).map
        ((planeIndex (k + n)).op.map u)).app (op ⦋1⦌) (cornerCap E v a ha g h) := by
  have hcomp : ∀ {K₀ K₁ K₂ : Fin (k + n + 2) → SimplexCategory} (U : K₂ ⟶ K₁) (φ : K₁ ⟶ K₀)
      (T : ∀ i, IntSimplex (K₀ i).len 1) (i : Fin (k + n + 2)),
      (T i).reindex ((U ≫ φ) i).toOrderHom =
        ((T i).reindex (φ i).toOrderHom).reindex (U i).toOrderHom := fun _ _ _ _ ↦ rfl
  have e : ∀ i, (cornerSlide (k + n) i).reindex ((prefixFace (k + n) (g ≫ u)).unop i).toOrderHom =
      ((cornerSlide (k + n) i).reindex ((prefixFace (k + n) g).unop i).toOrderHom).reindex
        (((planeIndex (k + n)).map u.unop) i).toOrderHom := fun i ↦ by
    rw [prefixFace_comp_right, unop_comp, Functor.op_map, Quiver.Hom.unop_op]
    exact hcomp _ _ _ i
  exact constMark_tangle_reindex (K := (planeIndex (k + n)).op.obj J)
    (K' := (planeIndex (k + n)).op.obj J') v ((planeIndex (k + n)).op.map u) (l := op ⦋1⦌)
    ((E.member a).bendingCap p) (Member.isPlaced_bendingCap ha g h)
    (Member.isPlaced_bendingCap ha (g ≫ u) h') e

/-- **The caps over the corner in the plane**, along the edge. -/
def cornerCaps (hslide : ∀ {J} (g : op pairIndex ⟶ J) (h : labelledFace g ∈ pairCorner),
      W.Mem (cornerCap E v a ha g h)) :
    (shape pairCorner).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      plane (k + n) W.toDiagram where
  app J :=
    { app := fun L ↦ ↾fun z ↦ (W.toDiagram.obj ((planeIndex (k + n)).op.obj J)).map
        (SSet.stdSimplex.objEquiv z.2).op ⟨cornerCap E v a ha z.1.1 z.1.2, hslide z.1.1 z.1.2⟩
      naturality := fun L L' θ ↦ by
        ext z
        exact ConcreteCategory.congr_hom
          ((W.toDiagram.obj ((planeIndex (k + n)).op.obj J)).map_comp
            (SSet.stdSimplex.objEquiv z.2).op θ)
          ⟨cornerCap E v a ha z.1.1 z.1.2, hslide z.1.1 z.1.2⟩ }
  naturality J J' u := by
    ext L z
    let h' := (((shape pairCorner).toDiagram.map u).app L z.1).2
    let φ := (SSet.stdSimplex.objEquiv z.2).op
    let x : (W.toDiagram.obj ((planeIndex (k + n)).op.obj J)).obj (op ⦋1⦌) :=
      ⟨cornerCap E v a ha z.1.1 z.1.2, hslide z.1.1 z.1.2⟩
    show (W.toDiagram.obj ((planeIndex (k + n)).op.obj J')).map φ
        ⟨cornerCap E v a ha (z.1.1 ≫ u) h', hslide _ h'⟩ =
      (W.toDiagram.map ((planeIndex (k + n)).op.map u)).app L
        ((W.toDiagram.obj ((planeIndex (k + n)).op.obj J)).map φ x)
    rw [NatTrans.naturality_apply]
    exact congrArg _ (Subtype.ext (cornerCap_comp E v a ha z.1.1 u z.1.2 h'))

/-- A cap at an end of the edge has the intervals and the member there. -/
theorem spatial_cornerCap {J : (Fin 2 → SimplexCategory)ᵒᵖ} (g : op pairIndex ⟶ J)
    (h : labelledFace g ∈ pairCorner) (b : Fin 2) {M' : Member k (n + 1) 0}
    (hM' : M'.IsFlatBirth p (pairAxisProfile (b == 0) fun _ ↦ 0))
    (hdir : ∀ s : ExtSimplex 0, M'.dir s.1 = (E.member a).dir s.1)
    (halong : ∀ s : ExtSimplex 0, M'.along s.1 = (E.member a).along s.1)
    (hturn : M'.turn = (E.member a).turn)
    {I : ∀ i, IntSimplex ((planeIndex (k + n)).obj J.unop i).len 0}
    (eI : ∀ i, (((cornerSlide (k + n) i).reindex
      ((prefixFace (k + n) g).unop i).toOrderHom).spatial fun _ : Fin 1 ↦ b) = I i)
    (hI : M'.sheet.IsPlaced I) :
    ((markedTangles (baseMap 0 k (n + 1 + 1)) (Mark k (n + 1))).obj
        ((planeIndex (k + n)).op.obj J)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ b).op
        (cornerCap E v a ha g h) =
      ((constMark k (n + 1 + 1) v).app ((planeIndex (k + n)).op.obj J)).app (op ⦋0⦌)
        (M'.sheet.tangle hI) := by
  exact constMark_tangle_map v (SimplexCategory.const ⦋0⦌ ⦋1⦌ b).op
    (Member.sameOn_bendingCap b hM' hdir halong hturn) (Member.isPlaced_bendingCap ha g h) hI eI

include hC hC' ha ha' hdir halong hturn in
/-- **The shifted corner of the mirrored configuration of flat births is joined to the corner of
the configuration of a pair** in whatever receives a class with the bending caps. -/
theorem π₀_mk_corner_of_isFlatBirth
    (hslide : ∀ {J} (g : op pairIndex ⟶ J) (h : labelledFace g ∈ pairCorner),
      W.Mem (cornerCap E v a ha g h))
    {w : (shape pairRegion).toDiagram ⟶ plane (k + n) Y}
    (hw : mapSpace.ofHom w =
      (cubeReading (k + n) (s := pairRegion) (S := cubeRegion (k + n)) le_rfl Y).app _
        ((Local.member _ Y S).app (op ⦋0⦌) (a, mapSpace.ofHom (C ≫ f))))
    {w' : (shape mirrorRegion).toDiagram ⟶ plane (k + n) Y}
    (hw' : mapSpace.ofHom w' =
      (cubeReading (k + n) (S := cubeFaces (k + n) mirrorRegion) le_rfl Y).app _
        ((Local.member _ Y S).app (op ⦋0⦌) (a, mapSpace.ofHom (C' ≫ f)))) :
    SSet.π₀.mk (mapSpace.ofHom (shiftedCorner ≫ w')) =
      SSet.π₀.mk (regionCorner (mapSpace.ofHom w)) := by
  let G : (shape pairCorner).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ plane (k + n) Y :=
    cornerCaps E v a ha hslide ≫ Functor.whiskerLeft (planeIndex (k + n)).op f
  let u : Fin 2 → ((shape pairCorner).toDiagram ⟶ plane (k + n) Y) := fun b ↦
    Local.insertAt _ (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ b) :
      (Δ[1] : SSet.{0}) _⦋0⦌) ≫ G
  have hu : SSet.π₀.mk (mapSpace.ofHom (u 0)) = SSet.π₀.mk (mapSpace.ofHom (u 1)) := by
    refine Canon.mapSpace.π₀_mk_ofHom_of_homotopy G (fun J ↦ ?_) fun J ↦ ?_
    all_goals
      refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
      refine congrArg (fun y ↦ (G.app J).app L y) (Prod.ext rfl ?_)
      refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun q ↦ ?_)))
      first
        | exact SSet.ι₀_app_snd_apply x q
        | exact SSet.ι₁_app_snd_apply x q
  have hvalue : ∀ (b : Fin 2) {J : (Fin 2 → SimplexCategory)ᵒᵖ} (g : op pairIndex ⟶ J)
      (h : labelledFace g ∈ pairCorner)
      (z : (W.toDiagram.obj ((planeIndex (k + n)).op.obj J)) _⦋0⦌),
      ((markedTangles (baseMap 0 k (n + 1 + 1)) (Mark k (n + 1))).obj
          ((planeIndex (k + n)).op.obj J)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ b).op
          (cornerCap E v a ha g h) = z.1 →
        faceValue (mapSpace.ofHom (u b)) g h = (f.app _).app (op ⦋0⦌) z :=
    fun b _ g h z e ↦ congrArg ((f.app _).app (op ⦋0⦌)) (Subtype.ext e)
  have hle : pairCorner ≤ pairRegion := CobordismLow.Local.pairCorner_le_old.trans
    (CobordismLow.Local.pairOld_le.trans CobordismLow.Local.pairCell_le)
  have h₀ : shapeMap hle ≫ w = u 0 := Values.ext_of_faceValue fun J g h ↦ by
    refine Eq.trans (show _ = faceValue (mapSpace.ofHom w) g (hle h) from rfl) ?_
    rw [hw]
    refine (Values.faceValue_cubeShapeMaps (k + n) pairRegion _ _ g _).trans ?_
    rw [Values.member_app_vertex, Canon.mapSpace.precomp_ofHom]
    refine Eq.trans ?_ (hvalue 0 g h ((C.app _).app (op ⦋0⦌)
      (⟨prefixFace (k + n) g, prefixFace_mem_cubeFaces (k + n) (hle h)⟩, a)) ?_).symm
    · exact congrArg (fun B ↦ (f.app _).app (op ⦋0⦌) ((C.app _).app (op ⦋0⦌)
        (⟨prefixFace (k + n) g, prefixFace_mem_cubeFaces (k + n) (hle h)⟩, B)))
          (Values.map_const_self a)
    · refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hC
        ((planeIndex (k + n)).op.obj J)) (op ⦋0⦌)) (show (((shape (cubeRegion (k + n))).toDiagram ⋙
          tensorRight S).obj ((planeIndex (k + n)).op.obj J)) _⦋0⦌ from
            (⟨prefixFace (k + n) g, prefixFace_mem_cubeFaces (k + n) (hle h)⟩, a))).symm
      exact spatial_cornerCap E v a ha g h 0 ha (fun _ ↦ rfl) (fun _ ↦ rfl) rfl
        (fun i ↦ Values.cornerSlide_start (prefixFace (k + n) g).unop i)
        (hρ (K := (planeIndex (k + n)).op.obj J) (L := op ⦋0⦌)
          ⟨prefixFace (k + n) g, prefixFace_mem_cubeFaces (k + n) (hle h)⟩ a)
  have h₁ : shiftedCorner ≫ w' = u 1 := Values.ext_of_faceValue fun J g h ↦ by
    let g' := shiftVertices.op ≫ g
    have hg' : labelledFace g' ∈ mirrorRegion :=
      Values.labelledFace_shiftVertices_comp_mem g h
    refine Eq.trans (show _ = faceValue (mapSpace.ofHom w') g' hg' from rfl) ?_
    rw [hw']
    refine (Values.faceValue_cubeShapeMaps (k + n) mirrorRegion _ _ g' _).trans ?_
    rw [Values.member_app_vertex, Canon.mapSpace.precomp_ofHom]
    refine Eq.trans ?_ (hvalue 1 g h ((C'.app _).app (op ⦋0⦌)
      (⟨prefixFace (k + n) g', prefixFace_mem_cubeFaces (k + n) hg'⟩, a)) ?_).symm
    · exact congrArg (fun B ↦ (f.app _).app (op ⦋0⦌) ((C'.app _).app (op ⦋0⦌)
        (⟨prefixFace (k + n) g', prefixFace_mem_cubeFaces (k + n) hg'⟩, B)))
          (Values.map_const_self a)
    · refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hC'
        ((planeIndex (k + n)).op.obj J)) (op ⦋0⦌)) (show (((shape (cubeFaces (k + n)
          mirrorRegion)).toDiagram ⋙ tensorRight S).obj ((planeIndex (k + n)).op.obj J)) _⦋0⦌ from
            (⟨prefixFace (k + n) g', prefixFace_mem_cubeFaces (k + n) hg'⟩, a))).symm
      refine spatial_cornerCap E v a ha g h 1 ha' hdir halong hturn (fun i ↦ ?_)
        (hρ' (K := (planeIndex (k + n)).op.obj J) (L := op ⦋0⦌)
          ⟨prefixFace (k + n) g', prefixFace_mem_cubeFaces (k + n) hg'⟩ a)
      refine (Values.cornerSlide_finish (prefixFace (k + n) g).unop i).trans ?_
      rw [← prefixFace_comp_left shiftVertices (k + n) g]
      rfl
  have e : ∀ {Z : Local.Diagram 2} (w : (shape pairRegion).toDiagram ⟶ Z),
      regionCorner (mapSpace.ofHom w) = mapSpace.ofHom (shapeMap hle ≫ w) := fun w ↦ by
    simp only [regionCorner, Values.oldData, Values.toCorner, Canon.mapSpace.precomp_ofHom]
    refine congrArg mapSpace.ofHom ?_
    rw [← Category.assoc]
    exact congrArg (· ≫ w) rfl
  rw [e w, h₀, h₁]
  exact hu.symm

end TangleGeneral.Higher
