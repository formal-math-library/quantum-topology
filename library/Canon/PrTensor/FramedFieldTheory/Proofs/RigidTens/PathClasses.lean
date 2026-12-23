/-
Classes of families of paths and of edges over a space of parameters.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.HomotopyArrows

/-!
# Classes of paths and edges over a space of parameters

For a Kan complex `K` of parameters, an arrow of the paths of `K` is carried by every map from `K`
to the objects of a Segal space to an isomorphism of its homotopy category, a family of edges
over `K` gives a morphism at each point and a family of paths an isomorphism, both natural in
the arrows of paths. All are strictly natural in maps of Segal spaces.

* `BraidedDualizability.FramedPointing.pathImage`, `edgeClass`, `pathClass`.
* `edgeClass_natural`, `pathClass_natural`: naturality along arrows of paths.
* `pathImage_const`: constant maps carry arrows of paths to identities.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.HoPoint

namespace BraidedDualizability.FramedPointing

variable {K : SSet.{u}} {hK : IsSegalSpace (constSimplicialSpace K)}
  {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}

variable (hZ) in
/-- The object of a parameter under a map to the objects. -/
abbrev objAt (f : K ⟶ Z _⦋0⦌) (x : HoPoint hK) : HoPoint hZ :=
  ⟨f.app (op ⦋0⦌) x.point⟩

/-- The functor of a map has the expected objects. -/
theorem pointFunctor_obj (f : K ⟶ Z _⦋0⦌) (x : HoPoint hK) :
    (pointFunctor (hZ := hZ) f).obj x = objAt hZ f x :=
  congrArg HoPoint.mk (point_pointFunctor (hZ := hZ) f x)

variable (hZ) in
/-- The image of an arrow of paths under a map to the objects. -/
def pathImage (f : K ⟶ Z _⦋0⦌) {x y : HoPoint hK} (t : x ⟶ y) : objAt hZ f x ⟶ objAt hZ f y :=
  eqToHom (pointFunctor_obj f x).symm ≫ (pointFunctor f).map t ≫ eqToHom (pointFunctor_obj f y)

/-- Its arrow. -/
theorem arrow_pathImage (f : K ⟶ Z _⦋0⦌) {x y : HoPoint hK} (t : x ⟶ y) :
    arrow (pathImage hZ f t) = (arrow t).map (constSpaceMap f ≫ constMap Z) :=
  (arrow_eqToHom_comp_comp_eqToHom _ _ _).trans (arrow_map _ _)

instance isIso_pathImage [SSet.KanComplex K] (f : K ⟶ Z _⦋0⦌) {x y : HoPoint hK} (t : x ⟶ y) :
    IsIso (pathImage hZ f t) := by
  have := isIso_constSpace t
  unfold pathImage
  infer_instance

variable (hZ) in
/-- The image of an arrow of paths, as an isomorphism. -/
abbrev pathImageIso [SSet.KanComplex K] (f : K ⟶ Z _⦋0⦌) {x y : HoPoint hK} (t : x ⟶ y) :
    objAt hZ f x ≅ objAt hZ f y :=
  @asIso _ _ _ _ (pathImage hZ f t) (isIso_pathImage f t)

/-- The image along a composite is the image of the image. -/
theorem pathImage_comp {K' : SSet.{u}} {hK' : IsSegalSpace (constSimplicialSpace K')}
    (a : K ⟶ K') (f : K' ⟶ Z _⦋0⦌) {x y : HoPoint hK} (t : x ⟶ y) :
    pathImage hZ (a ≫ f) t =
      pathImage hZ f ((HoPoint.map (hZ' := hK') (constSpaceMap a)).map t) := by
  refine arrow_injective (p := objAt hZ (a ≫ f) x) (q := objAt hZ (a ≫ f) y) ?_
  refine (arrow_pathImage _ t).trans (Eq.trans ?_ (arrow_pathImage f _).symm)
  rw [arrow_map, HoArrow.map_map, ← Category.assoc, ← Functor.map_comp]

/-- A map of Segal spaces carries images to images. -/
theorem arrow_map_pathImage {Z' : SimplicialObject SSet.{u}} {hZ' : IsSegalSpace Z'} (φ : Z ⟶ Z')
    (f : K ⟶ Z _⦋0⦌) {x y : HoPoint hK} (t : x ⟶ y) :
    arrow ((HoPoint.map (hZ' := hZ') φ).map (pathImage hZ f t)) =
      arrow (pathImage hZ' (f ≫ φ.app (op ⦋0⦌)) t) := by
  rw [arrow_map, arrow_pathImage, arrow_pathImage, HoArrow.map_map, Category.assoc,
    ← constMap_naturality, ← Category.assoc]
  exact congrArg (fun k => HoArrow.map (k ≫ constMap Z') (arrow t))
    ((Functor.const SimplexCategoryᵒᵖ).map_comp f (φ.app (op ⦋0⦌))).symm

/-- An arrow of the constant space on the point is the identity. -/
theorem arrow_eq_id_of_point {hpt : IsSegalSpace (constSimplicialSpace (Δ[0] : SSet.{u}))}
    {x y : HoPoint hpt} (t : x ⟶ y) : arrow t = HoArrow.id x.point := by
  obtain rfl : x = y := congrArg HoPoint.mk (SSet.yonedaEquiv.symm.injective
    (SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.yonedaEquiv.symm x.point) _))
  obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective t
  refine congrArg (fun c => (⟨x.point, x.point, c⟩ : HoArrow _))
    (congrArg SSet.π₀.mk (SSet.yonedaEquiv.symm.injective ?_))
  exact hoPullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (MonoidalClosed.uncurry_injective (CartesianMonoidalCategory.hom_ext _ _
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))

/-- Constant maps carry arrows of paths to identities. -/
theorem pathImage_const (z : (Z _⦋0⦌) _⦋0⦌) {x y : HoPoint hK} (t : x ⟶ y) :
    pathImage hZ (SSet.const z) t =
      eqToHom (congrArg HoPoint.mk
        ((const_app_vertex z x.point).trans (const_app_vertex z y.point).symm)) := by
  refine arrow_injective (p := objAt hZ (SSet.const z) x) (q := objAt hZ (SSet.const z) y) ?_
  let hpt : IsSegalSpace (constSimplicialSpace (Δ[0] : SSet.{u})) :=
    @isSegalSpace_const _ kanComplex_stdSimplex_zero
  let c : K ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from K
  have e : (SSet.const z : K ⟶ Z _⦋0⦌) = c ≫ SSet.const z := (SSet.comp_const _ _).symm
  refine (arrow_pathImage _ t).trans (Eq.trans ?_ (arrow_eqToHom _).symm)
  rw [e, show constSpaceMap (c ≫ SSet.const z) = constSpaceMap c ≫ constSpaceMap (SSet.const z)
    from (Functor.const SimplexCategoryᵒᵖ).map_comp _ _, Category.assoc, ← HoArrow.map_map,
    ← arrow_map (hZ' := hpt) (constSpaceMap c) t, arrow_eq_id_of_point, HoArrow.map_id_arrow]
  exact congrArg HoArrow.id ((constMap_app_zero_apply Z _).trans rfl)

/-- The arrow of a composite depends only on the arrows. -/
theorem arrow_comp_congr {p q r p' q' r' : HoPoint hZ} {f : p ⟶ q} {g : q ⟶ r} {f' : p' ⟶ q'}
    {g' : q' ⟶ r'} (hf : arrow f = arrow f') (hg : arrow g = arrow g') :
    arrow (f ≫ g) = arrow (f' ≫ g') := by
  obtain rfl : p = p' := congrArg HoPoint.mk (congrArg (·.src) hf)
  obtain rfl : q = q' := congrArg HoPoint.mk (congrArg (·.tgt) hf)
  obtain rfl : r = r' := congrArg HoPoint.mk (congrArg (·.tgt) hg)
  rw [arrow_injective hf, arrow_injective hg]

/-- The arrow of an inverse depends only on the arrow. -/
theorem arrow_inv_congr {p q p' q' : HoPoint hZ} {f : p ≅ q} {f' : p' ≅ q'}
    (h : arrow f.hom = arrow f'.hom) : arrow f.inv = arrow f'.inv := by
  obtain rfl : p = p' := congrArg HoPoint.mk (congrArg (·.src) h)
  obtain rfl : q = q' := congrArg HoPoint.mk (congrArg (·.tgt) h)
  rw [Iso.ext (arrow_injective h)]

variable [SSet.KanComplex K]

section Edges

variable (E : K ⟶ Z _⦋1⦌) {f g : K ⟶ Z _⦋0⦌}
  (hf : E ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = f)
  (hg : E ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = g)

variable (hZ) in
/-- The morphism of a family of edges at a parameter. -/
def edgeClass (x : HoPoint hK) : objAt hZ f x ⟶ objAt hZ g x :=
  edgeHom (E.app (op ⦋0⦌) x.point) (congrArg (fun k => k.app (op ⦋0⦌) x.point) hf)
    (congrArg (fun k => k.app (op ⦋0⦌) x.point) hg)

omit [SSet.KanComplex K] in
/-- Its arrow. -/
theorem arrow_edgeClass (x : HoPoint hK) :
    arrow (edgeClass hZ E hf hg x) = HoArrow.ofEdge (E.app (op ⦋0⦌) x.point) :=
  arrow_edgeHom _ _ _

/-- Families of edges are natural along arrows of paths. -/
theorem edgeClass_natural {x y : HoPoint hK} (t : x ⟶ y) :
    edgeClass hZ E hf hg x ≫ pathImage hZ g t = pathImage hZ f t ≫ edgeClass hZ E hf hg y := by
  have h := comp_map_comm_of_edgeMap (hZ := hZ) E f g hf hg t
    (eqToHom (pointFunctor_obj f x) ≫ edgeClass hZ E hf hg x ≫
      eqToHom (pointFunctor_obj g x).symm)
    ((arrow_eqToHom_comp_comp_eqToHom _ _ _).trans (arrow_edgeClass E hf hg x))
    (eqToHom (pointFunctor_obj f y) ≫ edgeClass hZ E hf hg y ≫
      eqToHom (pointFunctor_obj g y).symm)
    ((arrow_eqToHom_comp_comp_eqToHom _ _ _).trans (arrow_edgeClass E hf hg y))
  have h' := eqToHom (pointFunctor_obj f x).symm ≫= h =≫ eqToHom (pointFunctor_obj g y)
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans,
    Category.comp_id] at h'
  simpa [pathImage] using h'

end Edges

section Paths

variable [SSet.KanComplex (Z _⦋0⦌)] (P : K ⟶ pathSpace (Z _⦋0⦌)) {f g : K ⟶ Z _⦋0⦌}
  (hf : P ≫ pathSpace.ev _ 0 = f) (hg : P ≫ pathSpace.ev _ 1 = g)

omit [SSet.KanComplex K] [SSet.KanComplex (Z _⦋0⦌)] in
include hf hg in
/-- A family of paths is a homotopy of its ends. -/
theorem exists_homotopy :
    ∃ H : SSet.Homotopy f g, homotopyPath H = P := by
  refine ⟨{ h := (β_ K (Δ[1] : SSet.{u})).hom ≫ MonoidalClosed.uncurry P,
            h₀ := ?_, h₁ := ?_, rel := ?_ }, ?_⟩
  · refine Eq.trans ?_ hf
    rw [pathSpace.comp_ev, ← Category.assoc]
    refine congrArg (· ≫ MonoidalClosed.uncurry P) ?_
    ext : 1 <;> simp [pathSpace.incl]
  · refine Eq.trans ?_ hg
    rw [pathSpace.comp_ev, ← Category.assoc]
    refine congrArg (· ≫ MonoidalClosed.uncurry P) ?_
    ext : 1 <;> simp [pathSpace.incl]
  · ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx
  · change MonoidalClosed.curry ((β_ (Δ[1] : SSet.{u}) K).hom ≫ (β_ K (Δ[1] : SSet.{u})).hom ≫
      MonoidalClosed.uncurry P) = P
    rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp,
      MonoidalClosed.curry_uncurry]

variable (hZ) in
/-- The isomorphism of a family of paths at a parameter. -/
def pathClass (x : HoPoint hK) : objAt hZ f x ⟶ objAt hZ g x :=
  eqToHom (pointFunctor_obj f x).symm ≫
    (homotopyNat (exists_homotopy P hf hg).choose).app x ≫ eqToHom (pointFunctor_obj g x)

omit [SSet.KanComplex K] in
/-- Its arrow. -/
theorem arrow_pathClass (x : HoPoint hK) :
    arrow (pathClass hZ P hf hg x) =
      (pathSpaceArrow (P.app (op ⦋0⦌) x.point)).map (constMap Z) := by
  rw [pathClass, arrow_eqToHom_comp_comp_eqToHom, arrow_homotopyNat,
    (exists_homotopy P hf hg).choose_spec]

instance isIso_pathClass (x : HoPoint hK) : IsIso (pathClass hZ P hf hg x) := by
  have := isIso_homotopyNat (hZ := hZ) (exists_homotopy P hf hg).choose x
  unfold pathClass
  infer_instance

variable (hZ) in
/-- The isomorphism of a family of paths at a parameter, as an isomorphism. -/
abbrev pathIso (x : HoPoint hK) : objAt hZ f x ≅ objAt hZ g x :=
  @asIso _ _ _ _ (pathClass hZ P hf hg x) (isIso_pathClass P hf hg x)

omit [SSet.KanComplex K] in
/-- Families of paths are natural along arrows of paths. -/
theorem pathClass_natural {x y : HoPoint hK} (t : x ⟶ y) :
    pathClass hZ P hf hg x ≫ pathImage hZ g t = pathImage hZ f t ≫ pathClass hZ P hf hg y := by
  simp [pathClass, pathImage]

variable {Z' : SimplicialObject SSet.{u}} {hZ' : IsSegalSpace Z'} [SSet.KanComplex (Z' _⦋0⦌)]
  {K' : SSet.{u}} {hK' : IsSegalSpace (constSimplicialSpace K')} [SSet.KanComplex K']

omit [SSet.KanComplex K] [SSet.KanComplex K'] in
/-- A map carries the isomorphisms of paths to those of the image. -/
theorem arrow_map_pathClass (φ : Z ⟶ Z') (a : K ⟶ K') {P' : K' ⟶ pathSpace (Z' _⦋0⦌)}
    {f' g' : K' ⟶ Z' _⦋0⦌} (hf' : P' ≫ pathSpace.ev _ 0 = f') (hg' : P' ≫ pathSpace.ev _ 1 = g')
    (h : a ≫ P' = P ≫ (ihom Δ[1]).map (φ.app (op ⦋0⦌))) (x : HoPoint hK) (x' : HoPoint hK')
    (hx : x'.point = a.app (op ⦋0⦌) x.point) :
    arrow ((HoPoint.map (hZ' := hZ') φ).map (pathClass hZ P hf hg x)) =
      arrow (pathClass hZ' P' hf' hg' x') := by
  rw [arrow_map, arrow_pathClass, arrow_pathClass, HoArrow.map_map, ← constMap_naturality,
    ← HoArrow.map_map, pathSpaceArrow_map, hx]
  exact congrArg (fun Q => (pathSpaceArrow Q).map (constMap Z'))
    (congrArg (fun k => k.app (op ⦋0⦌) x.point) h).symm

end Paths

end BraidedDualizability.FramedPointing

end
