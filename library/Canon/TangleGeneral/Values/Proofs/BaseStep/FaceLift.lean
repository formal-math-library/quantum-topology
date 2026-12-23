import Canon.TangleGeneral.Values.Proofs.Pointed.Face

/-!
# Based maps out of a shape given on its further face

When a shape is a smaller one with one further face attached, a family of points at the
multi-index of the face which are degenerate at an object on the part in the smaller shape gives
one of maps out of the shape which are constant there, and only one.

## Main definitions

* `TangleGeneral.Values.objPoint y J`: the degenerate point at an object.
* `TangleGeneral.Values.faceLift`: the family of based maps with given values at the further face.

## Main results

* `TangleGeneral.Values.faceLift_faceEval`, `faceLift_base`: its values.
* `TangleGeneral.Values.hom_ext_based`: based families with equal values at the face are equal.
* `TangleGeneral.Values.eq_const_of_range`, `eq_const_of_isEmpty`: when values are degenerate on the
  part of the face in the smaller shape.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {N : ℕ} {K : Fin N → SimplexCategory} {Y : Local.Diagram N}

/-- The degenerate point at an object. -/
abbrev objPoint (y : NUpleSimplicialSpace.Obj Y) (J : (Fin N → SimplexCategory)ᵒᵖ) :
    (Y.obj J) _⦋0⦌ :=
  (Y.map (toZero J.unop).op).app (op ⦋0⦌) y

variable (y : NUpleSimplicialSpace.Obj Y) {M : SSet.{0}} {J J₀ : (Fin N → SimplexCategory)ᵒᵖ}

/-- The constant map at an object is the degenerate point at every multi-index. -/
theorem const_constVertex_evalCorep :
    (SSet.const (constVertex (Canon.mapSpace.corep J) y) : M ⟶ _) ≫
      (mapSpace.evalCorep J Y).hom = SSet.const (objPoint y J) := by
  rw [SSet.const_comp]
  refine congrArg SSet.const ?_
  exact ((ConcreteCategory.congr_hom (SSet.const_app (X := (Canon.mapSpace.corep J).obj J)
      (objPoint y J) (op ⦋0⦌)) (𝟙 J)).trans
    ((congrArg (fun t ↦ (Y.obj J).map t _) (Subsingleton.elim _ (𝟙 (op ⦋0⦌)))).trans
      ((Y.obj J).map_id_apply _ _)))

/-- Restriction to faces is natural in the face. -/
theorem faceEval_map {s : Faces K} (f : op K ⟶ J) (a : J ⟶ J₀) (h : labelledFace f ∈ s)
    {f' : op K ⟶ J₀} (e : f' = f ≫ a) {h' : labelledFace f' ∈ s} :
    (faceEval f h ≫ Y.map a : mapSpace (shape s).toDiagram Y ⟶ _) = faceEval f' h' := by
  subst e
  rw [faceEval, faceEval, Category.assoc, ← mapSpace.precomp_corepMap, ← Category.assoc,
    ← mapSpace.precomp_comp]
  refine congrArg (fun g ↦ mapSpace.precomp g Y ≫ _) ?_
  ext d l g
  exact Subtype.ext (Category.assoc f a g).symm

variable {T : Local.Sub (Canon.mapSpace.corep J)}

/-- Values which are degenerate at the image of a smaller multi-index are constant on the part of
a face consisting of its image. -/
theorem eq_const_of_range (a₀ : J ⟶ J₀)
    (hT : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (a : ((Canon.mapSpace.corep J).obj d).obj l), T.Mem a ↔ ∃ c : J₀ ⟶ d, a₀ ≫ c = a)
    (hinj : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} (c c' : J₀ ⟶ d), a₀ ≫ c = a₀ ≫ c' → c = c')
    (e : M ⟶ Y.obj J) (he : e ≫ Y.map a₀ = SSet.const (objPoint y J₀)) :
    (e ≫ (mapSpace.evalCorep J Y).inv) ≫ mapSpace.precomp T.ι Y =
      SSet.const (constVertex T.toDiagram y) := by
  let φ : Canon.mapSpace.corep J₀ ⟶ T.toDiagram :=
    Local.Sub.lift (Canon.mapSpace.corepMap a₀) T fun c ↦ (hT _).2 ⟨c, rfl⟩
  have : IsIso φ := Local.Sub.isIso_lift _ _ _ (fun {d l} c c' h ↦ hinj c c' h)
    fun a ha ↦ (hT a).1 ha
  have : IsIso (mapSpace.precomp φ Y) := ⟨mapSpace.precomp (inv φ) Y,
    by rw [← mapSpace.precomp_comp, IsIso.inv_hom_id, mapSpace.precomp_id],
    by rw [← mapSpace.precomp_comp, IsIso.hom_inv_id, mapSpace.precomp_id]⟩
  rw [← cancel_mono (mapSpace.precomp φ Y), ← cancel_mono (mapSpace.evalCorep J₀ Y).hom,
    Category.assoc _ _ (mapSpace.precomp φ Y), ← mapSpace.precomp_comp, SSet.const_comp,
    precomp_constVertex, const_constVertex_evalCorep, Local.Sub.lift_ι, Category.assoc,
    mapSpace.precomp_corepMap, ← he]
  simp

/-- Families of maps out of an empty part agree. -/
theorem eq_const_of_isEmpty
    (hT : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (a : ((Canon.mapSpace.corep J).obj d).obj l), ¬T.Mem a)
    (g : M ⟶ mapSpace T.toDiagram Y) : g = SSet.const (constVertex T.toDiagram y) := by
  ext l x
  exact NatTrans.ext (funext fun d ↦ SSet.hom_ext fun m ↦
    ConcreteCategory.hom_ext _ _ fun z ↦ (hT z.1.1 z.1.2).elim)

variable {y} {b s : Faces K} (hbs : b ≤ s) (f : op K ⟶ J) (h : labelledFace f ∈ s)
  [IsIso (basedFaceEval Y y hbs f h)]

/-- **The based maps with given values at the further face.** -/
def faceLift (e : M ⟶ Y.obj J)
    (he : (e ≫ (mapSpace.evalCorep J Y).inv) ≫ mapSpace.precomp (faceTrace b f h).ι Y =
      SSet.const (constVertex (faceTrace b f h).toDiagram y)) :
    M ⟶ mapSpace (shape s).toDiagram Y :=
  pullback.lift (e ≫ (mapSpace.evalCorep J Y).inv) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
      (he.trans (SSet.comp_const _ _).symm) ≫
    inv (basedFaceEval Y y hbs f h) ≫ pullback.fst _ _

variable (e : M ⟶ Y.obj J)
  (he : (e ≫ (mapSpace.evalCorep J Y).inv) ≫ mapSpace.precomp (faceTrace b f h).ι Y =
    SSet.const (constVertex (faceTrace b f h).toDiagram y))

/-- **Their values at the face are the given ones.** -/
theorem faceLift_faceEval : faceLift hbs f h e he ≫ faceEval f h = e := by
  have key : inv (basedFaceEval Y y hbs f h) ≫ pullback.fst _ _ ≫
      mapSpace.precomp (faceMap f h) Y = pullback.fst _ _ := by
    rw [IsIso.inv_comp_eq]
    exact (pullback.lift_fst _ _ _).symm
  rw [faceLift, faceEval, Category.assoc, Category.assoc, reassoc_of% key,
    pullback.lift_fst_assoc]
  simp

/-- **They are constant on the smaller shape.** -/
theorem faceLift_base :
    faceLift hbs f h e he ≫ mapSpace.precomp (shapeMap hbs) Y =
      SSet.const (constVertex (shape b).toDiagram y) := by
  rw [faceLift, Category.assoc, Category.assoc, pullback.condition]
  simp only [SSet.comp_const]

include hbs h in
/-- **Based families with equal values at the face are equal.** -/
theorem hom_ext_based {g g' : M ⟶ mapSpace (shape s).toDiagram Y}
    (hg : g ≫ mapSpace.precomp (shapeMap hbs) Y = SSet.const (constVertex (shape b).toDiagram y))
    (hg' : g' ≫ mapSpace.precomp (shapeMap hbs) Y = SSet.const (constVertex (shape b).toDiagram y))
    (e : g ≫ faceEval f h = g' ≫ faceEval f h) : g = g' := by
  have w : ∀ {g : M ⟶ mapSpace (shape s).toDiagram Y}, g ≫ mapSpace.precomp (shapeMap hbs) Y =
      SSet.const (constVertex (shape b).toDiagram y) → g ≫ mapSpace.precomp (shapeMap hbs) Y =
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : M ⟶ Δ[0]) ≫
        SSet.const (constVertex (shape b).toDiagram y) :=
    fun hg ↦ hg.trans (SSet.comp_const _ _).symm
  have key : pullback.lift g _ (w hg) ≫ basedFaceEval Y y hbs f h =
      pullback.lift g' _ (w hg') ≫ basedFaceEval Y y hbs f h := by
    refine pullback.hom_ext ?_ ?_
    · rw [faceEval, ← Category.assoc, ← Category.assoc, cancel_mono] at e
      rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        pullback.lift_fst_assoc]
      exact e
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        pullback.lift_snd_assoc]
  have := congrArg (· ≫ pullback.fst _ _) ((cancel_mono _).1 key)
  rwa [pullback.lift_fst, pullback.lift_fst] at this

omit [IsIso (basedFaceEval Y y hbs f h)] in
/-- Based families restrict to based families. -/
theorem precomp_base {g : M ⟶ mapSpace (shape s).toDiagram Y}
    (hg : g ≫ mapSpace.precomp (shapeMap hbs) Y = SSet.const (constVertex (shape b).toDiagram y))
    {b' t : Faces K} (hts : t ≤ s) (hb't : b' ≤ t) (hb'b : b' ≤ b) :
    (g ≫ mapSpace.precomp (shapeMap hts) Y) ≫ mapSpace.precomp (shapeMap hb't) Y =
      SSet.const (constVertex (shape b').toDiagram y) := by
  rw [Category.assoc, ← mapSpace.precomp_comp,
    show shapeMap hb't ≫ shapeMap hts = shapeMap hb'b ≫ shapeMap hbs from rfl,
    mapSpace.precomp_comp, ← Category.assoc, hg, SSet.const_comp, precomp_constVertex]

end TangleGeneral.Values
