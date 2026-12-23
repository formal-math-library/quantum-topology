/-
Objects of the part on classes of cells of the marked space.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Objects
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.CellMarks
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.CellPartMembership
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.MarkedSpace
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PartRange

/-!
# Objects of the part of the marked space

Every object of the pointed space has a marking, so it lies under an object of the marked space.
The markings of the faces of a degenerate cell on it are degenerate. When two classes of 1- and
2-cells contain the identities, the objects are in the part on them, so the part has an object over
every object of the sub-4-category.

* `BraidedDualizability.RigidField.exists_markedSpace_object`: marked objects.
* `BraidedDualizability.RigidField.exists_cellClassesPart_object`: objects of the part.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe v u w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.FramedPart

/-- The markings cover the vertices that have one. -/
theorem surjective_markingsProj {J : Type w} [Category.{v} J] {Z : J ⥤ SSet.{u}}
    {F : (simplices Z).Elements ⥤ Type u} {j : J}
    (h : ∀ z, Nonempty (Marks Z F (j, op ⦋0⦌) z)) :
    Function.Surjective (((markingsProj F).app j).app (op ⦋0⦌)) :=
  fun z => ⟨⟨z, (h z).some⟩, rfl⟩

variable {n : ℕ} {J : Type w} [Category.{v} J] {B : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {M : J × SimplexCategoryᵒᵖ ⥤ SSet.{u}} {p : M ⟶ rowObjects B}
  (hp : ∀ x, IsCovering (p.app x)) {j : J}

/-- Objects lift to the marked part when their levels have markings. -/
theorem exists_markedPart_object
    (h : Function.Surjective ((p.app (j, op ⦋0⦌)).app (op ⦋0⦌))) (y : (B.obj j).Obj) :
    ∃ z : ((markedPart B p).obj j).Obj, objMap ((markedPartι B p).app j) z = y := by
  let f : zeroIndex (n + 2) ⟶
      (consFunctor (n + 1)).obj (⦋0⦌, (consFunctor n).obj (⦋0⦌, zeroIndex n)) :=
    fun i => Fin.cases (𝟙 _) (fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i) i
  let g : (consFunctor (n + 1)).obj (⦋0⦌, (consFunctor n).obj (⦋0⦌, zeroIndex n)) ⟶
      zeroIndex (n + 2) := toZero _
  obtain ⟨s, hs⟩ := h (((B.obj j).map g.op).app (op ⦋0⦌) y)
  obtain ⟨w, -, hw, -⟩ := exists_markedObjects (B := B) (p := p) j (op ⦋0⦌)
  refine ⟨(((markedPart B p).obj j).map f.op).app (op ⦋0⦌) (w.app (op ⦋0⦌) s), ?_⟩
  refine (congrArg (fun t => t.app (op ⦋0⦌) (w.app (op ⦋0⦌) s))
    (((markedPartι B p).app j).naturality f.op)).trans ?_
  let K : Fin (n + 2) → SimplexCategory :=
    (consFunctor (n + 1)).obj (⦋0⦌, (consFunctor n).obj (⦋0⦌, zeroIndex n))
  have e : ((markedPartι B p).app j).app (op K) =
      (((repointedι (rows B) p).app (j, op ⦋0⦌)).app
          (op ((consFunctor n).obj (⦋0⦌, zeroIndex n))) ≫ 𝟙 _) ≫
        (B.obj j).map (relabelFirst (n + 1) K).op := rfl
  refine (congrArg (fun t => ((B.obj j).map f.op).app (op ⦋0⦌) (t.app (op ⦋0⦌)
    (w.app (op ⦋0⦌) s))) e).trans ?_
  refine (congrArg (fun t => ((B.obj j).map f.op).app (op ⦋0⦌)
    (((B.obj j).map (relabelFirst (n + 1) K).op).app (op ⦋0⦌) t))
      ((congrArg (fun t => t.app (op ⦋0⦌) s) hw).trans hs)).trans ?_
  refine (map_app_map_app (B.obj j) _ _ _).trans ?_
  refine (map_app_map_app (B.obj j) _ _ y).trans ?_
  exact (congrArg (fun t : zeroIndex (n + 2) ⟶ zeroIndex (n + 2) =>
    ((B.obj j).map (Quiver.Hom.op t)).app (op ⦋0⦌) y) (hom_zeroIndex_ext _ (𝟙 _))).trans
    (congrArg (fun t : (B.obj j).obj (op (zeroIndex (n + 2))) ⟶
        (B.obj j).obj (op (zeroIndex (n + 2))) => t.app (op ⦋0⦌) y)
      ((B.obj j).map_id (op (zeroIndex (n + 2)))))

/-- Objects lift to a marked part given as a map of diagrams of 4-uple spaces. -/
theorem exists_markedPart_object_four {J : Type w} [Category.{v} J]
    {B : J ⥤ NUpleSimplicialSpace.{u} 4} {M : J × SimplexCategoryᵒᵖ ⥤ SSet.{u}}
    {p : M ⟶ rowObjects (n := 2) B} {j : J}
    (h : Function.Surjective ((p.app (j, op ⦋0⦌)).app (op ⦋0⦌)))
    {F G : J ⥤ NUpleSimplicialSpace.{u} 4} {ψ : F ⟶ G} (eF : markedPart (n := 2) B p = F)
    (eG : B = G) (hψ : HEq (markedPartι (n := 2) B p) ψ) (y : (G.obj j).Obj) :
    ∃ z : (F.obj j).Obj, objMap (ψ.app j) z = y := by
  subst eF eG
  obtain rfl := eq_of_heq hψ
  exact exists_markedPart_object h y

end BraidedDualizability.FramedPart

namespace BraidedDualizability.RigidField

open Reading FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k} (hA : IsSymmetricMonoidal A)

/-- Every object of the pointed space lies under a marked object. -/
theorem exists_markedSpace_object (y : ((pointed P hP R).obj (1 : ℕ)).Obj) :
    ∃ z : ((markedSpace P hP R hA).obj (1 : ℕ)).Obj,
      objMap ((markedSpaceι P hP R hA).app (1 : ℕ)) z = y :=
  exists_markedPart_object_four (ψ := markedSpaceι P hP R hA)
    (surjective_markingsProj fun w => (nonempty_unique_readingMarks (τ := pointSpaceι P hP R)
      (fun m => (hA.1 m).1) (1 : ℕ) w).map fun i => i.default) rfl rfl HEq.rfl y

/-- **The objects of the part.** When two classes contain the identities, the part on them has
an object over every object of `R`. -/
theorem exists_cellClassesPart_object (hA' : IsSymmetricMonoidalComplete A)
    (hprod : ∀ (m : ℕ) z, (∀ β, IsPointAt P hP R
      (((pointFibre A e).map (SegalGamma.segalMorphism m β)).app (op ⦋0⦌) z)) →
        IsPointAt P hP R z)
    {V : Set ((((markedSpace P hP R hA).obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌)}
    {G : Set ((((markedSpace P hP R hA).obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌)}
    (hU : CellUnits (markedSpace P hP R hA) V G)
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} {ι : D ⟶ markedSpace P hP R hA}
    (hι : ∀ K z, z ∈ cellPart cellShapes (cellClasses (markedSpace P hP R hA) V G) (1 : ℕ) K →
      z ∈ Set.range (((ι.app (1 : ℕ)).app K).app (op ⦋0⦌)))
    {X : BrTensCat k} (hX : R.obj X) :
    ∃ x : (D.obj (1 : ℕ)).Obj, IsEquivalentObj (A.obj (1 : ℕ))
      (objMap (((ι ≫ markedSpaceι P hP R hA) ≫
        repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)).app (1 : ℕ)) x)
          (P.obj ⟨X, trivial⟩) := by
  obtain ⟨y, hy⟩ := exists_pointed_object hP R hA' hprod hX
  obtain ⟨z, rfl⟩ := exists_markedSpace_object hA y
  obtain ⟨x, rfl⟩ := hι _ z (hU.mem_cellPart_zeroIndex z)
  exact ⟨x, hy⟩

end BraidedDualizability.RigidField

end
