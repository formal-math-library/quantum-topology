import Canon.TangleGeneral.Values.Proofs.BaseStep.Recursion
import Canon.TangleGeneral.Values.Proofs.Hemispheres.BandSphere
import Canon.TangleGeneral.Values.Proofs.Pointed.BottomValue

/-!
# Theories on a sphere in a target read backwards

The slices of tangles forget the last direction of the target, so theories on a sphere into a
target are those into the target with this direction read backwards.  The triangle of such a theory
is the same in the based plane read backwards, so its boundary is that of the given triangle there.
Hence the boundary of the band of a cap is, along the reading of the band, that of a theory on the
sphere of one dimension less in the reversed truncation, as soon as their triangles are homotopic.

## Main definitions

* `TangleGeneral.Values.strictReverse`: maps out of slices, into a target read backwards.

## Main results

* `TangleGeneral.Values.strictReverse_strictRestrict`: it commutes with restriction.
* `TangleGeneral.Values.sphereReverse_sphereValue`: **it keeps triangles**.
* `TangleGeneral.Values.isWeakEquivalence_sphereReverse_restrictToHalf`
* `TangleGeneral.Values.isHomotopic_boundaryReading_reversed`: homotopic boundaries from triangles.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open HigherBord HigherTangle
open TangleGeneral.Labels TangleGeneral.Slices
open CobordismLow.Local (cornerBoundary)
open CobordismLow.DimensionTwo (DualPart.cellIndex)
open CobordismGeneral.Values (revDirections revMap_of_ne)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

section Strict

variable (N : ℕ)

/-- Reading the last direction backwards and forgetting it is forgetting it. -/
def revForgetIso : (revDirections (Fin.last N)).op ⋙ (initFunctor N).op ≅ (initFunctor N).op :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {K K'} f ↦ by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine Quiver.Hom.unop_inj ?_
    exact funext fun i ↦ revMap_of_ne (Fin.last N) f.unop (Fin.castSucc_lt_last i).ne

variable {N} (A : Local.Diagram N) (Z : Local.Diagram (N + 1))

/-- Maps out of a diagram of slices, into the target read backwards. -/
def forgetReverse : mapSpace ((initFunctor N).op ⋙ A) Z ≅
    mapSpace ((initFunctor N).op ⋙ A) (Values.reverse (Fin.last N) Z) where
  hom := mapSpace.precomp (Functor.whiskerRight (revForgetIso N).hom A) Z ≫
    (mapSpace.adjointIso ((revOpAdjunction (Fin.last N)).whiskerLeft SSet.{0})
      ((initFunctor N).op ⋙ A) Z).inv
  inv := (mapSpace.adjointIso ((revOpAdjunction (Fin.last N)).whiskerLeft SSet.{0})
      ((initFunctor N).op ⋙ A) Z).hom ≫
    mapSpace.precomp (Functor.whiskerRight (revForgetIso N).inv A) Z
  hom_inv_id := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← mapSpace.precomp_comp,
      ← Functor.whiskerRight_comp, Iso.inv_hom_id, Functor.whiskerRight_id']
    exact mapSpace.precomp_id _ _
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (mapSpace.precomp _ Z) (mapSpace.precomp _ Z),
      ← mapSpace.precomp_comp, ← Functor.whiskerRight_comp, Iso.hom_inv_id,
      Functor.whiskerRight_id']
    erw [mapSpace.precomp_id, Category.id_comp, Iso.hom_inv_id]

variable {A Z} {A' : Local.Diagram N}

/-- It is natural in the slices. -/
theorem forgetReverse_precomp (f : A' ⟶ A) :
    (forgetReverse A Z).hom ≫ mapSpace.precomp (extendHom f) (Values.reverse (Fin.last N) Z) =
      mapSpace.precomp (extendHom f) Z ≫ (forgetReverse A' Z).hom := by
  unfold forgetReverse
  rw [Category.assoc, adjointIso_inv_precomp, ← Category.assoc, ← Category.assoc,
    ← mapSpace.precomp_comp, ← mapSpace.precomp_comp]
  refine congrArg (fun t ↦ mapSpace.precomp t Z ≫ _) ?_
  exact NatTrans.ext (funext fun K ↦ (f.naturality ((revForgetIso N).hom.app K)).symm)

/-- Its values are those of the given maps. -/
theorem forgetReverse_app {l : SimplexCategoryᵒᵖ}
    (φ : (mapSpace ((initFunctor N).op ⋙ A) Z).obj l)
    {J : (Fin (N + 1) → SimplexCategory)ᵒᵖ} {l' : SimplexCategoryᵒᵖ}
    (a : (((initFunctor N).op ⋙ A).obj J).obj l')
    (u : (SSet.stdSimplex.{0}.obj l.unop).obj l') :
    ((((forgetReverse A Z).hom.app l φ).app J).app l' (a, u)) = (φ.app J).app l' (a, u) := by
  change (φ.app J).app l' ((A.map _).app l' (((initFunctor N).op ⋙ A).map _ |>.app l' a), u) = _
  refine congrArg (fun t ↦ (φ.app J).app l' (t, u)) ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_id _) l') _).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (((initFunctor N).op ⋙ A).map_id J) l') a

variable (z : NUpleSimplicialSpace.Obj Z)

/-- It keeps the constant map at an object. -/
theorem forgetReverse_constVertex :
    (forgetReverse A Z).hom.app (op ⦋0⦌) (constVertex ((initFunctor N).op ⋙ A) z) =
      constVertex (Y := Values.reverse (Fin.last N) Z) ((initFunctor N).op ⋙ A) z := by
  refine NatTrans.ext (funext fun J ↦ SSet.hom_ext fun l ↦
    ConcreteCategory.hom_ext _ _ fun u ↦ ?_)
  exact match u with
  | (a, w) => (forgetReverse_app (constVertex _ z) a w).trans
    (congrArg (fun v ↦
        ((SSet.const v : (((initFunctor N).op ⋙ A).obj J ⊗ Δ[0]) ⟶ Z.obj J).app l (a, w)))
      (congrArg (fun t ↦ (Z.map t).app (op ⦋0⦌) z) (Quiver.Hom.unop_inj (hom_zeroIndex_ext
        (toZero J.unop) ((revDirections (Fin.last N)).map (toZero J.unop))))))

/-- Values at a map of cells are unchanged. -/
theorem forgetReverse_evalCorep {J : (Fin (N + 1) → SimplexCategory)ᵒᵖ}
    (α : Canon.mapSpace.corep J ⟶ (initFunctor N).op ⋙ A) :
    (forgetReverse A Z).hom ≫ mapSpace.precomp α (Values.reverse (Fin.last N) Z) ≫
        (mapSpace.evalCorep J (Values.reverse (Fin.last N) Z)).hom =
      mapSpace.precomp α Z ≫ (mapSpace.evalCorep J Z).hom := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ ?_
  exact forgetReverse_app φ ((α.app J).app l (𝟙 J)) _

variable {A₀ : Local.Diagram N} (i : A₀ ⟶ A)

/-- **Maps constant on a base out of slices, into the target read backwards.** -/
def strictReverse : strictBased (extendHom i) Z z ⟶
    strictBased (extendHom i) (Values.reverse (Fin.last N) Z) z :=
  pullback.map _ _ _ _ (forgetReverse A Z).hom (𝟙 _) (forgetReverse A₀ Z).hom
    (forgetReverse_precomp i).symm
    ((SSet.const_comp _ _).trans ((congrArg SSet.const (forgetReverse_constVertex z)).trans
      (Category.id_comp _).symm))

/-- It is an isomorphism. -/
instance isIso_strictReverse : IsIso (strictReverse z i) := by
  unfold strictReverse
  exact @pullback.map_isIso _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Iso.isIso_hom _)
    (inferInstanceAs (IsIso (𝟙 Δ[0]))) (Iso.isIso_hom _)

/-- **It commutes with restriction.** -/
theorem strictReverse_strictRestrict {i' : A₀ ⟶ A'} (f : A' ⟶ A)
    (w : extendHom i' ≫ extendHom f = extendHom i) :
    strictReverse z i ≫ strictRestrict (extendHom f) w (Values.reverse (Fin.last N) Z) z =
      strictRestrict (extendHom f) w Z z ≫ strictReverse z i' := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  simp only [strictReverse, strictRestrict, pullback.map, Category.assoc, pullback.lift_fst,
    pullback.lift_fst_assoc, forgetReverse_precomp]

end Strict

/-- The identification of a based plane read backwards keeps the values of the target. -/
theorem reverseBasedPlaneIso_planeVal (j : ℕ) (X : Local.Diagram (j + 2))
    (x : NUpleSimplicialSpace.Obj X) (K : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (reverseBasedPlaneIso j X x).hom.app K ≫
        planeVal j (Values.reverse (Fin.last (j + 1)) X) x K = planeVal j X x K := by
  induction j with
  | zero => exact Category.comp_id _
  | succ j ih =>
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (loopSub _ _).ι.app _) (basedPlaneCongr_planeVal j
        (reverseLoopIso (Fin.last (j + 1)) X x)
        (reverseLoopIso_loopPoint (Fin.last (j + 1)) X x) K)))).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (ih (loopFibre X x) (loopPoint X x)))))).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (planeVal j _ _ K ≫ ·) ?_)
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun t ↦ ?_
    change (X.map _ ≫ 𝟙 _).app l t.1 = t.1
    simp only [Iso.op_hom, Iso.app_hom, eqToIso.hom, eqToHom_app, eqToHom_op, Category.comp_id]
    change (X.map (𝟙 _)).app l t.1 = t.1
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id _) l) t.1

/-- A value of the based plane is determined by that of the target. -/
theorem mono_planeVal (j : ℕ) (X : Local.Diagram (j + 2)) (x : NUpleSimplicialSpace.Obj X)
    (K : (Fin 2 → SimplexCategory)ᵒᵖ) : Mono (planeVal j X x K) := by
  induction j with
  | zero => exact inferInstanceAs (Mono (𝟙 _))
  | succ j ih =>
    have : Mono (planeVal j (loopFibre X x) (loopPoint X x) K) := ih _ _
    exact @mono_comp _ _ _ _ _ _ this _
      ((NatTrans.mono_iff_mono_app (loopSub X x).ι).1 inferInstance _)

variable (c m : ℕ) (X : Local.Diagram (c + 1 + m + 2)) (x : NUpleSimplicialSpace.Obj X)

/-- **Theories on the sphere, into the target read backwards.** -/
def sphereReverse :
    basedSphere c m X x ⟶ basedSphere c m (Values.reverse (Fin.last (c + 1 + m + 1)) X) x :=
  strictReverse x (emptyLabelled (pathStart (spherePlane c (m + 1))))

/-- It is an isomorphism. -/
instance isIso_sphereReverse : IsIso (sphereReverse c m X x) :=
  isIso_strictReverse x (emptyLabelled (pathStart (spherePlane c (m + 1))))

/-- **Reading backwards keeps the triangle of a theory on the sphere.** -/
theorem sphereReverse_sphereValue :
    sphereReverse c m X x ≫
        sphereValue c m (Values.reverse (Fin.last (c + 1 + m + 1)) X) x =
      sphereValue c m X x ≫ (reverseBasedPlaneIso (c + 1 + m) X x).hom.app
        (op (DualPart.cellIndex 2 0)) := by
  have := mono_planeVal (c + 1 + m) (Values.reverse (Fin.last (c + 1 + m + 1)) X) x
    (op (DualPart.cellIndex 2 0))
  refine (cancel_mono (planeVal (c + 1 + m) (Values.reverse (Fin.last (c + 1 + m + 1)) X) x
    (op (DualPart.cellIndex 2 0)))).1 ?_
  refine ((Category.assoc _ _ _).trans
    (congrArg (sphereReverse c m X x ≫ ·) (basedValue_planeVal _ _ _ _ _ _))).trans (Eq.trans ?_
      (((Category.assoc _ _ _).trans (congrArg (sphereValue c m X x ≫ ·)
        (reverseBasedPlaneIso_planeVal (c + 1 + m) X x _))).trans
          (basedValue_planeVal _ _ _ _ _ _)).symm)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans ?_)
  exact (Category.assoc _ _ _).trans
    (congrArg (pullback.fst _ _ ≫ ·) (forgetReverse_evalCorep _))

/-- **Reading backwards commutes with restriction to a half**, so a family of theories on the
sphere is a weak equivalence to those on a half as soon as it is one before reading backwards. -/
theorem isWeakEquivalence_sphereReverse_restrictToHalf {M : SSet.{0}}
    {f : M ⟶ basedSphere c m X x}
    (v : RadiusSphere (m + 1))
    (h : labelSub (pathStart (spherePlane c (m + 1))) (bandLabels c (m + 1)) ≤
      halfSub c (m + 1) v) (hf : Canon.IsWeakEquivalence (f ≫ restrictToHalf c m X x v h)) :
    Canon.IsWeakEquivalence (f ≫ sphereReverse c m X x ≫
      restrictToHalf c m (Values.reverse (Fin.last (c + 1 + m + 1)) X) x v h) := by
  have e : sphereReverse c m X x ≫
      restrictToHalf c m (Values.reverse (Fin.last (c + 1 + m + 1)) X) x v h =
      restrictToHalf c m X x v h ≫
        strictReverse x (emptyBand c (m + 1) ≫ Local.Sub.homOfLE h) :=
    strictReverse_strictRestrict x (emptyLabelled (pathStart (spherePlane c (m + 1))))
      (halfSub c (m + 1) v).ι (emptyHalfSlices_ι c m v h)
  refine (congrArg Canon.IsWeakEquivalence
    ((congrArg (f ≫ ·) e).trans (Category.assoc _ _ _).symm)).mpr ?_
  exact hf.comp (@Canon.IsWeakEquivalence.of_isIso _ _ _
    (isIso_strictReverse x (emptyBand c (m + 1) ≫ Local.Sub.homOfLE h)))

section Boundary

variable {Y Y' : Local.Diagram 2} {y : NUpleSimplicialSpace.Obj Y}
  {y' : NUpleSimplicialSpace.Obj Y'} {M : SSet.{0}}

/-- **Boundaries from triangles are natural in the plane.** -/
theorem boundaryReading_postcomp (φ : Y ⟶ Y')
    (hy : (φ.app (op (zeroIndex 2))).app (op ⦋0⦌) y = y')
    (τ : M ⟶ Y.obj (op (DualPart.cellIndex 2 0)))
    (h : ∀ v : Fin 2, τ ≫ Y.map (triangleVertex (![0, 2] v)) = SSet.const (objPoint y _))
    (h' : ∀ v : Fin 2, (τ ≫ φ.app _) ≫ Y'.map (triangleVertex (![0, 2] v)) =
      SSet.const (objPoint y' _)) :
    boundaryReading τ h ≫ mapSpace.postcomp _ φ = boundaryReading (τ ≫ φ.app _) h' := by
  subst hy
  refine hom_ext_based (y := (φ.app (op (zeroIndex 2))).app (op ⦋0⦌) y) outerBase_le_boundary
    topTriangle topTriangle_mem_cornerBoundary ?_ (boundaryReading_base _ _) ?_
  · rw [Category.assoc, ← mapSpace_precomp_postcomp, ← Category.assoc, boundaryReading_base,
      SSet.const_comp]
    exact congrArg SSet.const ((mapSpace.postcomp_ofHom _ _).trans
      (congrArg mapSpace.ofHom (constAt_comp φ y)))
  · rw [Category.assoc, postcomp_faceEval, ← Category.assoc, boundaryReading_faceEval,
      boundaryReading_faceEval]

/-- Homotopic triangles with outer vertices at the object have homotopic boundaries. -/
theorem isHomotopic_boundaryReading {τ τ' : M ⟶ Y.obj (op (DualPart.cellIndex 2 0))}
    (H : M ⊗ Δ[1] ⟶ Y.obj (op (DualPart.cellIndex 2 0))) (h₀ : SSet.ι₀ ≫ H = τ)
    (h₁ : SSet.ι₁ ≫ H = τ')
    (hH : ∀ v : Fin 2, H ≫ Y.map (triangleVertex (![0, 2] v)) = SSet.const (objPoint y _))
    (hτ : ∀ v : Fin 2, τ ≫ Y.map (triangleVertex (![0, 2] v)) = SSet.const (objPoint y _))
    (hτ' : ∀ v : Fin 2, τ' ≫ Y.map (triangleVertex (![0, 2] v)) = SSet.const (objPoint y _)) :
    Canon.IsHomotopic (boundaryReading τ hτ) (boundaryReading τ' hτ') := by
  refine Canon.IsHomotopic.of_homotopy (boundaryReading H hH) ?_ ?_
  · subst h₀; exact comp_boundaryReading _ H hH
  · subst h₁; exact comp_boundaryReading _ H hH

end Boundary

/-- A triangle with outer vertices at the base keeps them when the based plane is read backwards. -/
theorem comp_reverseBasedPlaneIso_vertices {M : SSet.{0}} {T : Local.Diagram (c + 1 + m + 2)}
    (t : NUpleSimplicialSpace.Obj T)
    (τ : M ⟶ (basedPlane (c + 1 + m) T t).obj (op (DualPart.cellIndex 2 0)))
    (hτ : ∀ v : Fin 2, τ ≫ (basedPlane (c + 1 + m) T t).map (triangleVertex (![0, 2] v)) =
      SSet.const (objPoint (basedPoint (c + 1 + m) T t) _)) (v : Fin 2) :
    (τ ≫ (reverseBasedPlaneIso (c + 1 + m) T t).hom.app (op (DualPart.cellIndex 2 0))) ≫
        (basedPlane (c + 1 + m) (Values.reverse (Fin.last (c + 1 + m + 1)) T) t).map
          (triangleVertex (![0, 2] v)) =
      SSet.const (objPoint (basedPoint _ (Values.reverse (Fin.last (c + 1 + m + 1)) T) t) _) := by
  have e : (Values.reverse 1 (basedPlane (c + 1 + m) T t)).map (triangleVertex (![0, 2] v)) =
      (basedPlane (c + 1 + m) T t).map (triangleVertex (![0, 2] v)) :=
    congrArg (basedPlane (c + 1 + m) T t).map (Quiver.Hom.unop_inj (funext fun i ↦ by
      fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ by
        fin_cases t; rfl))))
  refine (Category.assoc _ _ _).trans ((congrArg (τ ≫ ·)
    (((reverseBasedPlaneIso (c + 1 + m) T t).hom.naturality _).symm.trans
      (congrArg (· ≫ _) e))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hτ v)).trans ?_)
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  rw [← reverseBasedPlaneIso_point (c + 1 + m) T t]
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((reverseBasedPlaneIso (c + 1 + m) T t).hom.naturality
      (toZero (DualPart.cellIndex 0 0)).op) (op ⦋0⦌)) _)
  exact congrArg (fun u ↦ ((reverseBasedPlaneIso (c + 1 + m) T t).hom.app _).app (op ⦋0⦌)
      (((basedPlane (c + 1 + m) T t).map u).app (op ⦋0⦌) (basedPoint _ _ _)))
    (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))

/-- **Homotopic boundaries one dimension down from triangles.**  If the triangle of a family in the
bottom plane is, with outer vertices at the base, homotopic in the based plane of the truncation
to that of theories on the sphere there, the boundaries read backwards are homotopic. -/
theorem isHomotopic_boundaryReading_reversed {MW : SSet.{0}}
    {Z : Local.Diagram (c + 1 + m + 3)} (z : NUpleSimplicialSpace.Obj Z)
    {τW : MW ⟶ (bottomPlane (basedSolid (c + 1 + m) Z z)).obj (op (DualPart.cellIndex 2 0))}
    (hτW : ∀ v : Fin 2, τW ≫ (bottomPlane (basedSolid (c + 1 + m) Z z)).map
        (triangleVertex (![0, 2] v)) =
      SSet.const (objPoint (bottomPoint _ (basedSolidPoint (c + 1 + m) Z z)) _))
    (b : MW ⟶ basedSphere c m ((NUpleSimplicialSpace.truncation (c + 1 + m + 2) 1).obj Z)
      (truncationBase Z z))
    (H : MW ⊗ Δ[1] ⟶ (basedPlane (c + 1 + m)
      ((NUpleSimplicialSpace.truncation (c + 1 + m + 2) 1).obj Z) (truncationBase Z z)).obj
        (op (DualPart.cellIndex 2 0)))
    (hH : ∀ v : Fin 2, H ≫ (basedPlane _ _ _).map (triangleVertex (![0, 2] v)) =
      SSet.const (objPoint (basedPoint _ _ _) _))
    (h₀ : SSet.ι₀ ≫ H = τW ≫ (bottomPlaneBasedSolidIso (c + 1 + m) Z z).hom.app _)
    (h₁ : SSet.ι₁ ≫ H = b ≫ sphereValue c m _ _) :
    Canon.IsHomotopic
      (boundaryReading (Y := Values.reverse 1 (bottomPlane (basedSolid (c + 1 + m) Z z))) τW
          (reverse_outer_vertices hτW) ≫
        mapSpace.postcomp _ (bottomPlaneReverseIso (c + 1 + m) Z z).hom)
      ((b ≫ sphereReverse c m ((NUpleSimplicialSpace.truncation (c + 1 + m + 2) 1).obj Z)
          (truncationBase Z z)) ≫
        sphereBoundary c m (reversedTruncation Z) (truncationBase Z z)) := by
  let φ := bottomPlaneReverseIso (c + 1 + m) Z z
  let P := basedPlane (c + 1 + m) ((NUpleSimplicialSpace.truncation (c + 1 + m + 2) 1).obj Z)
    (truncationBase Z z)
  let ρ := reverseBasedPlaneIso (c + 1 + m)
    ((NUpleSimplicialSpace.truncation (c + 1 + m + 2) 1).obj Z) (truncationBase Z z)
  have hv : ∀ {M : SSet.{0}} (τ : M ⟶ P.obj (op (DualPart.cellIndex 2 0))),
      (∀ v : Fin 2, τ ≫ P.map (triangleVertex (![0, 2] v)) =
        SSet.const (objPoint (basedPoint _ _ _) _)) →
      ∀ v : Fin 2, (τ ≫ ρ.hom.app (op (DualPart.cellIndex 2 0))) ≫
          (basedPlane (c + 1 + m) (reversedTruncation Z) (truncationBase Z z)).map
            (triangleVertex (![0, 2] v)) =
        SSet.const (objPoint (basedPoint _ (reversedTruncation Z) (truncationBase Z z)) _) :=
    fun τ hτ ↦ comp_reverseBasedPlaneIso_vertices c m _ τ hτ
  have hb : ∀ v : Fin 2, (b ≫ sphereValue c m _ _) ≫ P.map (triangleVertex (![0, 2] v)) =
      SSet.const (objPoint (basedPoint _ _ _) _) :=
    comp_outer_vertices b (sphereValue_base c m _ _)
  have hw : ∀ v : Fin 2, (τW ≫ (bottomPlaneBasedSolidIso (c + 1 + m) Z z).hom.app _) ≫
      P.map (triangleVertex (![0, 2] v)) = SSet.const (objPoint (basedPoint _ _ _) _) :=
    fun v ↦ by
    rw [← h₀, Category.assoc, hH, SSet.comp_const]
  have htri : τW ≫ φ.hom.app (op (DualPart.cellIndex 2 0)) =
      (τW ≫ (bottomPlaneBasedSolidIso (c + 1 + m) Z z).hom.app _) ≫
        ρ.hom.app (op (DualPart.cellIndex 2 0)) := (Category.assoc _ _ _).symm
  have e₀ := boundaryReading_postcomp φ.hom (bottomPlaneReverseIso_point (c + 1 + m) Z z) τW
    (reverse_outer_vertices hτW) (fun v ↦ (congrArg (· ≫ _) htri).trans (hv _ hw v))
  have e₁ : (b ≫ sphereReverse c m ((NUpleSimplicialSpace.truncation (c + 1 + m + 2) 1).obj Z)
        (truncationBase Z z)) ≫
      sphereValue c m (reversedTruncation Z) (truncationBase Z z) =
      (b ≫ sphereValue c m _ _) ≫ ρ.hom.app (op (DualPart.cellIndex 2 0)) :=
    (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) (sphereReverse_sphereValue c m _ _)).trans
      (Category.assoc _ _ _).symm)
  refine (Canon.IsHomotopic.of_eq e₀).trans (Canon.IsHomotopic.trans
    (isHomotopic_boundaryReading (H ≫ ρ.hom.app (op (DualPart.cellIndex 2 0)))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₀).trans htri.symm))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans e₁.symm))
      (hv _ hH) _ (fun v ↦ (congrArg (· ≫ _) e₁).trans (hv _ hb v)))
    (Canon.IsHomotopic.of_eq ?_))
  exact (comp_boundaryReading _ _ (sphereValue_base c m _ _)).symm

end TangleGeneral.Values
