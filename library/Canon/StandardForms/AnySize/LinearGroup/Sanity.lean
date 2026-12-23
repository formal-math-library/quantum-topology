import Canon.Bordism.Higher.LinearAction.Sanity
import Canon.Bordism.Higher.ShapeEvaluation.Sanity
import Canon.CobordismLurie.AnyUniverse.Sanity
import Canon.Lemmas.StandardForms.AnySize.CoherentHomLift
import Canon.Lemmas.StandardForms.AnySize.FrameValue
import Canon.Lemmas.StandardForms.AnySize.ShapeChoice
import Canon.StandardForms.AnySize.LinearGroup

/-!
# Tests for the lifted action of the general linear group and the lifted comparison map

* In the lowest universe the action and the comparison map are the small ones, and on small theories
  lifted together with their target they are the lifts of the small ones, in every universe.
* Restricted along the lifted inclusion of the orthogonal group the action is that of the orthogonal
  group. The translate of a theory by an invertible matrix `g` takes at the point, and at every cell
  of framed bordisms, the value of the theory there with the framings changed by `g⁻¹`: the matrix
  `2` halves the framing of the point and the reflection of the line sends a value in a group to its
  inverse. Different matrices translate the identity theory differently, a theory that does not see
  the framings is fixed, and a path of matrices joins the translates by its ends.
* The pairing of framed bordisms with the shape keeps the bordisms. A structure on the trivial
  family over `ℝ^0` gives a tangent vector its value at the coordinates of that vector; on frames it
  is the pairing with the frames, and the point goes to the point with the structure of the frame.
* On frames the comparison map is the restriction along the frames, so at the point it takes the
  value at the point with the structure of the frame; this is the equation on the span. It commutes
  with the general linear group, and it is natural in the structures and in the target.
* The identity theory has different values at different frames. For the trivial bundle over a point
  the theory is recovered from its value at the standard frame. On the Möbius line the values in a
  group are their own inverses. For the one-point target the map is a weak equivalence.
* The choice of points in the chains of cartesian spaces is harmless: another choice gives a pairing
  that is joined to the chosen one by a family over the line, and a homotopic comparison map.
-/

namespace StandardForms.AnySize.LinearGroupSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Bundle
open HigherCat HigherBord CobordismLurie CobordismGeneral
open ShapeEvaluationSanity (constFrames)

universe w

/-- Small theories, lifted together with their small target, are the theories on the lifted
bordisms with values in the lifted target. -/
noncomputable def liftTheories {n : ℕ} (A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    liftSSet.{w} (symmMonoidalFun A D).core ≅
      (symmMonoidalFun (liftGamma.{w} A) (liftGamma.{w} D)).core :=
  (coherentHomLift.{w} (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
    (Functor.uncurry.obj A) (Functor.uncurry.obj D)).app (op (zeroIndex n))

/-! ### The action of the general linear group -/

/-- In the lowest universe the action is the small one. -/
theorem compare_smulApp (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (c : SimplexCategoryᵒᵖ)
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ)).obj c)
    (Z : (symmMonoidalFun (liftGamma.{0} (PBordFrGamma n n)) C).core.obj c) :
    letI := liftedLinearAction n C
    (AnyUniverseSanity.compare (PBordFrGamma n n) C).app c
        (smulApp (liftSSet.{0} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.GeneralLinearGroup (Fin n) ℝ))) _ (ULift.up g) Z) =
      smulApp _ _ g ((AnyUniverseSanity.compare (PBordFrGamma n n) C).app c Z) :=
  rfl

/-- On theories lifted with their target the action is the lift of the action on small theories. -/
theorem smulApp_liftTheories (n : ℕ) (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (c : SimplexCategoryᵒᵖ)
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ)).obj c)
    (Z : (symmMonoidalFun (PBordFrGamma n n) D).core.obj c) :
    letI := liftedLinearAction n (liftGamma.{w} D)
    smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.GeneralLinearGroup (Fin n) ℝ))) _ (ULift.up g)
        ((liftTheories.{w} (PBordFrGamma n n) D).hom.app c (ULift.up Z)) =
      (liftTheories (PBordFrGamma n n) D).hom.app c (ULift.up (smulApp _ _ g Z)) :=
  rfl

/-- **Lurie's action is recovered**: restricted along the lifted inclusion of the orthogonal group,
the action is that of the orthogonal group. -/
theorem scalarRestriction_orthogonalToGL (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    letI := liftedLinearAction n C
    Mod.scalarRestriction (liftSSet.map.{w} (orthogonalToGL n))
        (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core =
      liftedFramedAction n C := by
  apply ModObj.ext
  rfl

/-- The translate of a lifted theory by an invertible matrix `g` takes at the point the value of the
theory at the point with its framing changed by `g⁻¹`. -/
theorem evalPoint_smul (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (g : Matrix.GeneralLinearGroup (Fin n) ℝ) (Δ : SimplexCategoryᵒᵖ)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core.obj Δ) :
    letI := liftedLinearAction n C
    (liftedEvalPoint n C).app Δ
        (smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.GeneralLinearGroup (Fin n) ℝ))) _ (ULift.up (ContinuousMap.const _ g)) Z) =
      (symmMonoidalFun.evalObj (A := liftGamma.{w} (PBordFrGamma n n)) C
        (ULift.up (StableStrTuple.reframe (ContinuousMap.const (ExtSimplex 0) g⁻¹)
          (PBordFrGamma.point n)))).app Δ Z :=
  symmMonoidalFun.evalObj_smul
    (liftSSet.{w}
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ)))
    (liftGamma.{w} (PBordFrGamma n n)) C (ULift.up (ContinuousMap.const _ g))
    (ULift.up (PBordFrGamma.point n)) Δ Z

/-- The same at every cell of framed bordisms, of whatever shape. -/
theorem evalAt_smul (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (g : Matrix.GeneralLinearGroup (Fin n) ℝ) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (p : (((PBordFrGamma n n).obj (1 : ℕ)).obj K) _⦋0⦌) (Δ : SimplexCategoryᵒᵖ)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core.obj Δ) :
    letI := liftedLinearAction n C
    (symmMonoidalFun.evalAt (A := liftGamma.{w} (PBordFrGamma n n)) C K (ULift.up p)).app Δ
        (smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.GeneralLinearGroup (Fin n) ℝ))) _ (ULift.up (ContinuousMap.const _ g)) Z) =
      (symmMonoidalFun.evalAt (A := liftGamma.{w} (PBordFrGamma n n)) C K
        (ULift.up (StableStrTuple.reframe (ContinuousMap.const (ExtSimplex 0) g⁻¹) p))).app Δ Z :=
  symmMonoidalFun.evalAt_smul
    (liftSSet.{w}
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ)))
    (liftGamma.{w} (PBordFrGamma n n)) C (ULift.up (ContinuousMap.const _ g)) K (ULift.up p) Δ Z

/-- The translate of the identity lifted theory by `g` takes at the point the unit cube whose
framing is `g⁻¹`. -/
theorem evalPoint_smul_id (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    letI := liftedLinearAction n (liftGamma.{w} (PBordFrGamma n n))
    (liftedEvalPoint n (liftGamma.{w} (PBordFrGamma n n))).app (op ⦋0⦌)
        (smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
            (Matrix.GeneralLinearGroup (Fin n) ℝ))) _
          (ULift.up (ContinuousMap.const _ g)) (symmMonoidalFun.ofNatTrans (𝟙 _))) =
      ULift.up (StableStrTuple.reframe (ContinuousMap.const (ExtSimplex 0) g⁻¹)
        (PBordFrGamma.point n)) :=
  (evalPoint_smul n _ g (op ⦋0⦌) _).trans (MonoidalFunSanity.evalObj_ofNatTrans _ _)

/-- The action is faithful: different matrices translate the identity lifted theory differently. -/
theorem smul_id_injective (n : ℕ) :
    letI := liftedLinearAction n (liftGamma.{w} (PBordFrGamma n n))
    Function.Injective fun g : Matrix.GeneralLinearGroup (Fin n) ℝ =>
      smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.GeneralLinearGroup (Fin n) ℝ)))
        (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n))
          (liftGamma.{w} (PBordFrGamma n n))).core
        (ULift.up (ContinuousMap.const _ g) :
          (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
            (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj (op ⦋0⦌))
        (symmMonoidalFun.ofNatTrans (𝟙 _)) := fun g h hgh =>
  inv_injective (PBordFrGamma.reframe_point_injective n (congrArg ULift.down
    (((evalPoint_smul_id n g).symm.trans (congrArg _ hgh)).trans (evalPoint_smul_id n h))))

/-- The scalar matrix `2` halves the framing of the point: the translate of the identity lifted
theory takes at the point the unit cube on which a tangent vector `v` over the centre has the
coordinates `v / 2`. -/
theorem evalPoint_two_smul_id (n : ℕ) (v : Fin n → ℝ) :
    letI := liftedLinearAction n (liftGamma.{w} (PBordFrGamma n n))
    ((((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, v)),
        ⟨PUnit.unit, WithLp.toLp 2 (fun i => v i / 2)⟩) :
        GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
          n 0) ∈
      (show (((PBordFrGamma n n).obj (1 : ℕ)).obj (op (zeroIndex n))) _⦋0⦌ from
        ULift.down ((liftedEvalPoint n (liftGamma.{w} (PBordFrGamma n n))).app (op ⦋0⦌)
          (smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
              (Matrix.GeneralLinearGroup (Fin n) ℝ))) _
            (ULift.up (ContinuousMap.const _ (LinearActionSanity.two n)))
            (symmMonoidalFun.ofNatTrans (𝟙 _))))).1.2 0 := by
  have h := LinearActionSanity.two_smul_id_point n v
  rw [LinearActionSanity.evalObj_point_smul_id] at h
  exact (congrArg ULift.down (evalPoint_smul_id.{w} n (LinearActionSanity.two n))).symm ▸ h

/-- A lifted theory that does not depend on the framings is fixed. -/
theorem smul_forget (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (F : liftGamma.{w} (PBordGamma n n) ⟶ C) (g : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    letI := liftedLinearAction n C
    let Z : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core _⦋0⦌ :=
      symmMonoidalFun.ofNatTrans (Functor.whiskerRight
        (PBordStrGamma.forget _ _ n n : PBordFrGamma n n ⟶ PBordGamma n n) _ ≫ F)
    smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin n) ℝ))) _ (ULift.up (ContinuousMap.const _ g)) Z = Z :=
  symmMonoidalFun.smul_ofNatTrans
    (liftSSet.{w}
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ)))
    (liftGamma.{w} (PBordFrGamma n n)) C _
    (fun m k c γ x => congrArg (fun y => ((F.app m).app k).app c (ULift.up y))
      (StableStrTuple.forget_reframe (ULift.down γ) (ULift.down x)))
    (ULift.up (ContinuousMap.const _ g))

/-- A path of invertible matrices joins the translates of a lifted theory by its ends by an edge. -/
theorem exists_edge_smul (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (γ : C(ExtSimplex 1, Matrix.GeneralLinearGroup (Fin n) ℝ))
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core _⦋0⦌) :
    letI := liftedLinearAction n C
    let translate (g : Matrix.GeneralLinearGroup (Fin n) ℝ) :=
      smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.GeneralLinearGroup (Fin n) ℝ))) _ (ULift.up (ContinuousMap.const _ g)) Z
    ∃ e : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core _⦋1⦌,
      (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core.δ 1 e =
          translate (γ (ExtSimplex.vertex 0)) ∧
        (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core.δ 0 e =
          translate (γ (ExtSimplex.vertex 1)) := by
  intro translate
  have hface : ∀ i : Fin 2,
      γ.comp ⟨ExtSimplex.map (SimplexCategory.δ i).toOrderHom,
          ExtSimplex.continuous_map (SimplexCategory.δ i).toOrderHom⟩ =
        ContinuousMap.const (ExtSimplex 0) (γ (ExtSimplex.vertex (Fin.succAbove i 0))) := by
    intro i
    ext1 s
    show γ (ExtSimplex.map (SimplexCategory.δ i).toOrderHom s) = _
    rw [ExtSimplex.eq_vertex_zero s, ExtSimplex.map_vertex]
    rfl
  let F := (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core
  let g : (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin n) ℝ))) _⦋1⦌ := ULift.up γ
  refine ⟨smulApp _ _ g (F.σ 0 Z), ?_, ?_⟩
  · refine (map_smulApp _ _ (SimplexCategory.δ (1 : Fin 2)).op g _).trans ?_
    exact congrArg₂ (smulApp _ _) (congrArg ULift.up (hface 1))
      (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ F (i := 0)) Z)
  · refine (map_smulApp _ _ (SimplexCategory.δ (0 : Fin 2)).op g _).trans ?_
    exact congrArg₂ (smulApp _ _) (congrArg ULift.up (hface 0))
      (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self F (i := 0)) Z)

/-- Example 2.4.12 of the source, in a commutative monoid: the reflection of the line sends a theory
to one whose value at the point is the inverse of the value of the theory, its dual. -/
theorem evalPoint_add_smul_neg {M : Type} [AddCommMonoid M]
    (Z : (symmMonoidalFun (liftGamma.{0} (PBordFrGamma 1 1))
      ((gammaConst 1).obj (AddCommMonCat.of M))).Obj) :
    letI := liftedLinearAction 1 ((gammaConst 1).obj (AddCommMonCat.of M))
    gammaConst.toElement ((liftedEvalPoint 1 ((gammaConst 1).obj (AddCommMonCat.of M))).app
        (op ⦋0⦌) Z) +
      gammaConst.toElement ((liftedEvalPoint 1 ((gammaConst 1).obj (AddCommMonCat.of M))).app
        (op ⦋0⦌) (smulApp (liftSSet.{0} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.GeneralLinearGroup (Fin 1) ℝ))) _
            (ULift.up (ContinuousMap.const _ (orthogonalToGLHom 1 (-1)))) Z)) = 0 :=
  AnyUniverseSanity.liftedEvalPoint_add_smul_neg Z

section Shape

variable {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle (EuclideanSpace ℝ (Fin n)) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-! ### The pairing of framed bordisms with the shape -/

/-- The pairing keeps the bordisms and changes only their structure. -/
theorem forget_liftedShapePairing (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (c : SimplexCategoryᵒᵖ) (x : (((PBordFrGamma n n).obj m).obj K).obj c)
    (z : ((borelHomotopyColimit CartesianSpaceᵒᵖ
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj
          (structurePresheaf n E)).X.obj c) :
    (((PBordStrGamma.forget (EuclideanSpace ℝ (Fin n)) E n n).app m).app K).app c
        (ULift.down ((liftedShapePairing.{w} n E m K).app c (ULift.up x, ULift.up z))) =
      (((PBordStrGamma.forget (EuclideanSpace ℝ (Fin n)) _ n n).app m).app K).app c x :=
  StableStrTuple.forget_postcomp (isFibrewiseIso_shapeTotal z) x

/-- At a family `σ` of structures on `ℝ^n → ℝ^0` a tangent vector whose framing is `v` gets, over
the parameter `s`, the structure with value `σ s` at the vector `v` over the origin. -/
theorem mem_liftedShapePairing_graph (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (c : SimplexCategoryᵒᵖ) (x : (((PBordFrGamma n n).obj m).obj K).obj c)
    (σ : C(ExtSimplex c.unop.len, FamilyStructure n E (wholeSpace 0).carrier))
    (e : (homotopyFixedPoints.universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj c) (β : Fin m)
    (y : GraphInf (EuclideanSpace ℝ (Fin n)) E n c.unop.len) :
    y ∈ (ULift.down ((liftedShapePairing.{w} n E m K).app c (ULift.up x,
        ULift.up ((ofObj (structurePresheaf n E ⋙ Mod.forget _)
          (op (wholeSpace 0))).app c σ, e))) :
          (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj m).obj K).obj c).1.2 β ↔
      ∃ y' ∈ x.1.2 β, y.1 = y'.1 ∧
        y.2 = (σ y'.1.1.2.2).toContinuousMap ((0, pointSpaceOrigin), y'.2.snd) := by
  have h (s : ExtSimplex c.unop.len) (v : EuclideanSpace ℝ (Fin n)) (u : (wholeSpace 0).carrier) :
      (σ s).toContinuousMap ((0, u), v) = (σ s).toContinuousMap ((0, pointSpaceOrigin), v) :=
    congrArg (fun u => (σ s).toContinuousMap ((0, u), v)) (Subsingleton.elim _ _)
  constructor
  · rintro ⟨y', hy', rfl⟩
    exact ⟨y', hy', rfl, h _ _ _⟩
  · rintro ⟨y', hy', h1, h2⟩
    exact ⟨y', hy', Prod.ext h1.symm ((h _ _ _).trans h2.symm)⟩

/-- The pairing may read the structures at any other compatible points of the chains of cartesian
spaces: a family of pairings over the line joins it to the one that does. -/
theorem liftedShapePairing_choice (v : FurtherTheory.ChainPoint (𝟙_ SSet.{0})) :
    ∃ H : FurtherTheory.ChainPoint (ContinuousMap.yonedaPresheaf extSimplexTop ℝ),
      ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) (c : SimplexCategoryᵒᵖ)
        (x : (((liftGamma.{w} (PBordFrGamma n n)).obj m).obj K).obj c)
        (z : (liftSSet.{w} ((borelHomotopyColimit CartesianSpaceᵒᵖ _).obj
          (structurePresheaf n E)).X).obj c),
        (choicePairing E H m K).app c (x, (z, ULift.up (ContinuousMap.const _ 0))) =
            (liftedShapePairing n E m K).app c (x, z) ∧
          (choicePairing E H m K).app c (x, (z, ULift.up (ContinuousMap.const _ 1))) =
            (choicePairing E v m K).app c (x, (z, ULift.up PUnit.unit)) := by
  obtain ⟨H, h⟩ := v.exists_homotopy
  refine ⟨H, fun m K c x z => ⟨?_, ?_⟩⟩
  · exact congrArg ULift.up (StableStrTuple.postcomp_congr
      (congrArg (structureTotal _) (congrArg DFunLike.coe (h c _).1))
      (H.isFibrewiseIso_total _ _) (isFibrewiseIso_shapeTotal _) x.down)
  · exact congrArg ULift.up (StableStrTuple.postcomp_congr
      (congrArg (structureTotal _) (congrArg DFunLike.coe (h c _).2))
      (H.isFibrewiseIso_total _ _) (v.isFibrewiseIso_total _ _) x.down)

/-! ### The comparison map -/

/-- In the lowest universe the comparison map is the small one. -/
theorem compare_liftedEvalShape (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (k c : SimplexCategoryᵒᵖ) (θ : k ⟶ c)
    (T : (symmMonoidalFun
      (liftGamma.{0} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core.obj k)
    (z : ((borelHomotopyColimit CartesianSpaceᵒᵖ
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj
          (structurePresheaf n E)).X.obj c) :
    (AnyUniverseSanity.compare (PBordFrGamma n n) C).app c
        (((liftedEvalShape n E C).app k T).1.app c θ (ULift.up z)) =
      ((PBordStrGamma.evalShape n E C).app k
        ((AnyUniverseSanity.compare (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).app
          k T)).1.app c θ z :=
  rfl

/-- For a lifted target the comparison map is the lift of the small one. -/
theorem liftedEvalShape_liftTheories (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    {k c : SimplexCategoryᵒᵖ} (θ : k ⟶ c)
    (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) D).core.obj k)
    (z : ((borelHomotopyColimit CartesianSpaceᵒᵖ
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj
          (structurePresheaf n E)).X.obj c) :
    ((liftedEvalShape n E (liftGamma.{w} D)).app k
        ((liftTheories _ D).hom.app k (ULift.up T))).1.app c θ (ULift.up z) =
      (liftTheories (PBordFrGamma n n) D).hom.app c
        (ULift.up (((PBordStrGamma.evalShape n E D).app k T).1.app c θ z)) :=
  rfl

/-- **The choice of points is harmless**: reading the structures at any other compatible points of
the chains gives a homotopic comparison map, for every target. -/
theorem liftedEvalShape_choice (v : FurtherTheory.ChainPoint (𝟙_ SSet.{0}))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    HomotopyClass.mk (lift (𝟙 _)
        (SSet.const (Y := liftSSet.{w} (𝟙_ SSet.{0})) (ULift.up PUnit.unit)) ≫ choiceEval E v C) =
      HomotopyClass.mk (liftedEvalShape n E C) :=
  mk_choiceEval v C

/-- **The comparison map is natural in the target.** -/
theorem liftedEvalShape_naturality_target {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (f : C ⟶ C') (k c : SimplexCategoryᵒᵖ) (θ : k ⟶ c)
    (T : (symmMonoidalFun
      (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core.obj k)
    (z : (liftSSet.{w} ((borelHomotopyColimit CartesianSpaceᵒᵖ _).obj
      (structurePresheaf n E)).X).obj c) :
    ((liftedEvalShape n E C').app k
        ((coherentNat.postcomp _ (Functor.uncurry.map f)).app k T)).1.app c θ z =
      (coherentNat.postcomp _ (Functor.uncurry.map f)).app c
        (((liftedEvalShape n E C).app k T).1.app c θ z) :=
  rfl

/-- **The comparison map is natural in the structures**: restricting theories along a map `φ` of
bundles amounts to following the structures with `φ`. -/
theorem liftedEvalShape_naturality {ξ η : TangentialType n} (φ : ξ ⟶ η)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    (symmMonoidalFun.precomp (A := liftGamma.{w} ((TangentialType.bordisms n).obj ξ))
        (A' := liftGamma.{w} ((TangentialType.bordisms n).obj η))
        (Functor.whiskerRight ((TangentialType.bordisms n).map φ) _) C).app _ ≫
        liftedEvalShape n ξ.bundle.E C ≫ SSet.Subcomplex.ι _ =
      (liftedEvalShape n η.bundle.E C ≫ SSet.Subcomplex.ι _) ≫
        (MonoidalClosed.pre (SSet.uliftFunctor.{w, 0}.map ((borelHomotopyColimit CartesianSpaceᵒᵖ
          _).map ((TangentialType.structures n).map φ)).hom)).app _ :=
  curry_liftedShapePairing_naturality φ C

end Shape

section Frames

variable {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- On the constant structures of frames, over every cartesian space, the pairing is the pairing
with the frames. -/
theorem liftedShapePairing_constFrames (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (U : CartesianSpace) (c : SimplexCategoryᵒᵖ)
    (x : (((liftGamma.{w} (PBordFrGamma n n)).obj m).obj K).obj c)
    (β : C(ExtSimplex c.unop.len, OrthonormalFrameB n E))
    (e : (homotopyFixedPoints.universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj c) :
    (liftedShapePairing n E m K).app c (x, ULift.up (constFrames n E U β e)) =
      (liftedFrame n E m K).app c (x, ULift.up β) :=
  congrArg ULift.up (StableStrTuple.postcomp_congr
    (rfl : shapeTotal n E (constFrames n E U β e) = frameTotal β)
    (isFibrewiseIso_shapeTotal _) (isFibrewiseIso_frameTotal _) (ULift.down x))

/-- The framed point, paired with a frame, is the point with the structure of that frame. -/
theorem liftedShapePairing_point (U : CartesianSpace) (b : OrthonormalFrameB n E)
    (e : (homotopyFixedPoints.universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj (op ⦋0⦌)) :
    (liftedShapePairing.{w} n E (1 : ℕ) (op (zeroIndex n))).app (op ⦋0⦌)
        (ULift.up (PBordFrGamma.point n),
          ULift.up ((ofObj (structurePresheaf n E ⋙ Mod.forget _) (op U)).app (op ⦋0⦌)
            ((extSing.map (frameStructureMap (n := n) (E := E) U.carrier)).app (op ⦋0⦌)
              (ContinuousMap.const _ b)), e)) =
      ULift.up (PBordStrGamma.point b.proj b.basis) :=
  (liftedShapePairing_constFrames _ _ U _ _ _ e).trans (AnyUniverseSanity.liftedFrame_point b)

/-- On the constant structures of frames, over every cartesian space, the comparison map is the
restriction along the frames. -/
theorem liftedEvalShape_constFrames (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    {k c : SimplexCategoryᵒᵖ} (θ : k ⟶ c) (U : CartesianSpace)
    (T : (symmMonoidalFun
      (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core.obj k)
    (β : C(ExtSimplex c.unop.len, OrthonormalFrameB n E))
    (e : (homotopyFixedPoints.universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj c) :
    ((liftedEvalShape n E C).app k T).1.app c θ (ULift.up (constFrames n E U β e)) =
      ((liftedEvalFrames n E C).app k T).1.app c θ (ULift.up β) := by
  let q : ContinuousMap.yonedaPresheaf extSimplexTop (OrthonormalFrameB n E) ⊗
      homotopyFixedPoints.universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.GeneralLinearGroup (Fin n) ℝ)) ⟶
      ((borelHomotopyColimit CartesianSpaceᵒᵖ
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj
            (structurePresheaf n E)).X :=
    lift (fst _ _ ≫ extSing.map (frameStructureMap (n := n) (E := E) U.carrier) ≫
      ofObj (structurePresheaf n E ⋙ Mod.forget _) (op U)) (snd _ _)
  exact symmMonoidalFun.pair_app_eq (liftedShapePairing n E) (liftedShapePairing_map n E)
    (liftedShapePairing_app n E) (liftedFrame n E) (liftedFrame_map n E) (liftedFrame_app n E)
    (liftSSet.map.{w} q) (liftSSet.map.{w} (fst _ _))
    (fun m K d x r => liftedShapePairing_constFrames m K U d x (ULift.down r).1 (ULift.down r).2)
    C ((symmMonoidalFun _ C).core.map θ T) (ULift.up (β, e))

/-- **Lurie's description of the equivalence**: at a constant frame, evaluated at the point, the
comparison map gives the value of the theory at the point with the structure of the frame. -/
theorem liftedEvalPoint_liftedEvalShape (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (U : CartesianSpace) (b : OrthonormalFrameB n E) (k : SimplexCategoryᵒᵖ)
    (T : (symmMonoidalFun
      (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core.obj k)
    (e : (homotopyFixedPoints.universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj k) :
    (liftedEvalPoint n C).app k (((liftedEvalShape n E C).app k T).1.app k (𝟙 k)
        (ULift.up (constFrames n E U (ContinuousMap.const _ b) e))) =
      (symmMonoidalFun.evalObj C (ULift.up (PBordStrGamma.point b.proj b.basis))).app k T :=
  (congrArg ((liftedEvalPoint n C).app k) (liftedEvalShape_constFrames C (𝟙 k) U T _ e)).trans
    (liftedEvalPoint_liftedEvalFrames_const C b k T)

/-- **Lurie's form is recovered**: read on the lifted span, the comparison map is the restriction
along the frames. -/
theorem liftedEvalShape_frameShapeSpan (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    liftedEvalShape n E C ≫ SSet.Subcomplex.ι _ ≫
        (MonoidalClosed.pre (SSet.uliftFunctor.{w, 0}.map (frameShapeSpan n E).2.2.hom)).app _ =
      liftedEvalFrames n E C ≫ SSet.Subcomplex.ι _ ≫
        (MonoidalClosed.pre (SSet.uliftFunctor.{w, 0}.map (frameShapeSpan n E).2.1.hom)).app _ := by
  ext k T
  refine Functor.HomObj.ext (funext fun c => funext fun θ => ?_)
  ext z
  exact liftedEvalShape_constFrames C θ (wholeSpace 0) T (ULift.down z).1 (ULift.down z).2

/-- The comparison map commutes with every simplex of the general linear group: at the translate
of constant frames, a family of linear frames, its value is the translate of its value at the
frames. -/
theorem liftedEvalShape_smul_constFrames (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (U : CartesianSpace) {k : SimplexCategoryᵒᵖ}
    (T : (symmMonoidalFun
      (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core.obj k)
    (γ : C(ExtSimplex k.unop.len, Matrix.GeneralLinearGroup (Fin n) ℝ))
    (β : C(ExtSimplex k.unop.len, OrthonormalFrameB n E))
    (e : (homotopyFixedPoints.universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj k) :
    letI := liftedLinearAction n C
    ((liftedEvalShape n E C).app k T).1.app k (𝟙 k)
        (ULift.up (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.GeneralLinearGroup (Fin n) ℝ)) _ γ (constFrames n E U β e))) =
      smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.GeneralLinearGroup (Fin n) ℝ))) _ (ULift.up γ)
        (((liftedEvalFrames n E C).app k T).1.app k (𝟙 k) (ULift.up β)) :=
  (((liftedEvalShape n E C).app k T).2 k (𝟙 k) (ULift.up γ)
    (ULift.up (constFrames n E U β e))).trans
    (congrArg (smulApp _ _ _) (liftedEvalShape_constFrames C (𝟙 k) U T β e))

/-- The identity theory tells the frames of `E` apart through the comparison map. -/
theorem liftedEvalShape_id_injective (U : CartesianSpace)
    (e : (homotopyFixedPoints.universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj (op ⦋0⦌)) :
    Function.Injective fun b : OrthonormalFrameB n E =>
      ((liftedEvalShape n E (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n))).app
          (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 _))).1.app (op ⦋0⦌) (𝟙 _)
        (ULift.up (constFrames n E U (ContinuousMap.const _ b) e)) := by
  intro b b' h
  have value (b : OrthonormalFrameB n E) := (liftedEvalPoint_liftedEvalShape
    (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) U b (op ⦋0⦌)
    (symmMonoidalFun.ofNatTrans (𝟙 _)) e).trans (MonoidalFunSanity.evalObj_ofNatTrans _ _)
  have hp : PBordStrGamma.point b.proj b.basis = PBordStrGamma.point b'.proj b'.basis :=
    congrArg ULift.down ((value b).symm.trans ((congrArg _ h).trans (value b')))
  obtain ⟨x, b⟩ := b
  obtain ⟨y, b'⟩ := b'
  obtain rfl : x = y := FramedPointSanity.strPoint_proj_injective hp
  exact congrArg _ (FramedPointSanity.strPoint_injective x hp)

end Frames

/-- For the trivial bundle over a point, whose theories are the framed ones, the value of the
comparison map at the standard frame is the theory itself. -/
theorem liftedEvalShape_standardFrame (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (U : CartesianSpace) (k : SimplexCategoryᵒᵖ)
    (T : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core.obj k)
    (e : (homotopyFixedPoints.universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj k) :
    ((liftedEvalShape n (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) C).app k T).1.app k (𝟙 k)
      (ULift.up (constFrames n _ U (ContinuousMap.const _ (standardFrame n)) e)) = T :=
  (liftedEvalShape_constFrames C (𝟙 k) U T _ e).trans
    (AnyUniverseSanity.liftedEvalFrames_standardFrame n C k T)

/-- Hence in that case the comparison map is injective in every dimension. -/
theorem liftedEvalShape_injective (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (k : SimplexCategoryᵒᵖ) :
    Function.Injective
      ((liftedEvalShape n (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) C).app k) :=
  fun T T' h =>
    (liftedEvalShape_standardFrame n C (wholeSpace 0) k T (fun _ => oneApp _ k)).symm.trans
    ((congrArg (fun a => a.1.app k (𝟙 k) (ULift.up (constFrames n _ (wholeSpace 0)
      (ContinuousMap.const _ (standardFrame n)) (fun _ => oneApp _ k)))) h).trans
      (liftedEvalShape_standardFrame n C (wholeSpace 0) k T' (fun _ => oneApp _ k)))

/-- For the one-point target the comparison map is a weak equivalence in every universe. -/
theorem isWeakEquivalence_liftedEvalShape_point {n : ℕ} {X : Type} [TopologicalSpace X]
    (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle (EuclideanSpace ℝ (Fin n)) E]
    [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E] :
    IsWeakEquivalence (liftedEvalShape n E (AnyUniverseSanity.pointTarget.{w} n)) := by
  have : IsIso (liftedEvalShape n E (AnyUniverseSanity.pointTarget.{w} n)) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun q => ?_)
    rw [isIso_iff_bijective]
    exact ⟨fun a b _ => (AnyUniverseSanity.subsingleton_core_pointTarget _ q).elim a b, fun y =>
      ⟨(symmMonoidalFun _ _).core.map (q.unop.const ⦋0⦌ 0).op (AnyUniverseSanity.pointTheory _),
        Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun _ =>
          ConcreteCategory.hom_ext _ _ fun _ =>
            (AnyUniverseSanity.subsingleton_core_pointTarget _ c).elim _ _))⟩⟩
  exact isWeakEquivalence_of_isIso _

/-- **A theory on the Möbius line.** With values in a lifted group the comparison map takes at every
frame, evaluated at the point, a value that is its own inverse. -/
theorem liftedEvalShape_mobius_self_dual {A : Type} [AddCommGroup A]
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 1)) MobiusLine 1 1)
      ((gammaConst 1).obj (AddCommMonCat.of A))).Obj) (p : OrthonormalFrameB 1 MobiusLine)
    (U : CartesianSpace) (e : (homotopyFixedPoints.universalSpace (ContinuousMap.yonedaPresheaf
      extSimplexTop (Matrix.GeneralLinearGroup (Fin 1) ℝ))).obj (op ⦋0⦌)) :
    let a : A := gammaConst.toElement (ULift.down ((liftedEvalPoint 1
      (liftGamma.{w} ((gammaConst 1).obj (AddCommMonCat.of A)))).app (op ⦋0⦌)
        (((liftedEvalShape 1 MobiusLine _).app (op ⦋0⦌)
          ((liftTheories _ _).hom.app (op ⦋0⦌) (ULift.up Z))).1.app (op ⦋0⦌) (𝟙 _)
            (ULift.up (constFrames 1 MobiusLine U (ContinuousMap.const _ p) e)))))
    a = -a :=
  ShapeEvaluationSanity.evalShape_mobius_self_dual Z p U e

end StandardForms.AnySize.LinearGroupSanity
