/-
The first direction of the marked part of a change of objects read in pointed objects.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointReading
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointsFaithful

/-!
# The reading of the marked part

The first direction of the marked part of a change of objects goes to its rows of markings by
levelwise equivalences, and the fixed rows to the rows of markings by functors bijective on
objects and morphisms. So the homotopy category of the first direction goes to pointed objects.

## Main definitions and results

* `BraidedDualizability.FFT.inverseOfBijective`: the inverse of a bijective functor.
* `BraidedDualizability.FramedPart.markedReading`: the reading.
-/

universe u v v' w w'

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FFT

section Inverse

variable {C : Type w} [Category.{v} C] {D : Type w'} [Category.{v'} D] (F : C ⥤ D)
  (h₀ : Function.Bijective F.obj)
  (h₁ : ∀ p q : C, Function.Bijective fun c : p ⟶ q => F.map c)

/-- The object over an object. -/
abbrev objectOver (x : D) : C :=
  Function.surjInv h₀.2 x

theorem obj_objectOver (x : D) : F.obj (objectOver F h₀ x) = x :=
  Function.surjInv_eq h₀.2 x

/-- The morphism over a morphism. -/
def morphismOver {x y : D} (f : x ⟶ y) : objectOver F h₀ x ⟶ objectOver F h₀ y :=
  Function.surjInv (h₁ (objectOver F h₀ x) (objectOver F h₀ y)).2
    (eqToHom (obj_objectOver F h₀ x) ≫ f ≫ eqToHom (obj_objectOver F h₀ y).symm)

theorem map_morphismOver {x y : D} (f : x ⟶ y) :
    F.map (morphismOver F h₀ h₁ f) =
      eqToHom (obj_objectOver F h₀ x) ≫ f ≫ eqToHom (obj_objectOver F h₀ y).symm :=
  Function.surjInv_eq (h₁ (objectOver F h₀ x) (objectOver F h₀ y)).2 _

/-- The inverse of a functor bijective on objects and morphisms. -/
def inverseOfBijective : D ⥤ C where
  obj := objectOver F h₀
  map := morphismOver F h₀ h₁
  map_id x := (h₁ _ _).1 (by simp [map_morphismOver])
  map_comp f g := (h₁ _ _).1 (by simp [map_morphismOver])

/-- It is a right inverse. -/
theorem inverseOfBijective_comp : inverseOfBijective F h₀ h₁ ⋙ F = 𝟭 D :=
  CategoryTheory.Functor.ext (obj_objectOver F h₀) fun _ _ f => map_morphismOver F h₀ h₁ f

/-- It is faithful. -/
theorem faithful_inverseOfBijective : (inverseOfBijective F h₀ h₁).Faithful where
  map_injective {x y} f g h := by
    have e := congrArg F.map h
    change F.map (morphismOver F h₀ h₁ f) = F.map (morphismOver F h₀ h₁ g) at e
    rw [map_morphismOver, map_morphismOver, cancel_epi, cancel_mono] at e
    exact e

/-- It is full. -/
theorem full_inverseOfBijective : (inverseOfBijective F h₀ h₁).Full where
  map_surjective {x y} := by
    have key : ∀ c : objectOver F h₀ x ⟶ objectOver F h₀ y,
        ∃ f : x ⟶ y, morphismOver F h₀ h₁ f = c := fun c =>
      ⟨eqToHom (obj_objectOver F h₀ x).symm ≫ F.map c ≫ eqToHom (obj_objectOver F h₀ y),
        (h₁ _ _).1 (by simp [map_morphismOver])⟩
    exact key

end Inverse

/-- The functor of a levelwise equivalence of Segal spaces is bijective on morphisms. -/
theorem bijective_map_of_isWeakEquivalence {Z Z' : SimplicialObject SSet.{u}}
    {hZ : IsSegalSpace Z} {hZ' : IsSegalSpace Z'} {φ : Z ⟶ Z'}
    (hφ : ∀ a : ℕ, IsWeakEquivalence (φ.app (op ⦋a⦌))) (p q : HoPoint hZ) :
    Function.Bijective fun c : p ⟶ q => (HoPoint.map (hZ' := hZ') φ).map c :=
  (isWeakEquivalence_mapSpace_map φ hφ hZ.1 hZ'.1 p.point q.point).bijective_mapπ₀

end BraidedDualizability.FFT

namespace BraidedDualizability.FramedPart

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} (hA : ∀ m, IsNUpleSegal (A.obj m))
  (m : SegalGamma) [SSet.KanComplex (Q.obj m)]

/-- The first direction of the marked part. -/
abbrev markedLine : SimplicialObject SSet.{u} :=
  ((markedPart (repointed A (pointingTarget τ)) (markingsProj (readingMarks hA))).obj m).slice 0
    (zeroIndex (n + 2))

omit [SSet.KanComplex (Q.obj m)] in
/-- The levels `(a, 0, …, 0)` of a diagram of spaces are spaces. -/
theorem kanComplex_rowObjects {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
    (hB : ∀ K, SSet.KanComplex ((B.obj m).obj K)) (a : SimplexCategoryᵒᵖ) :
    SSet.KanComplex ((rowObjects B).obj (m, a)) :=
  hB (op ((consFunctor (n + 1)).obj (a.unop, (consFunctor n).obj (⦋0⦌, zeroIndex n))))

include hA in
/-- The changed objects are spaces. -/
theorem kanComplex_repointed_pointing (K : (Fin (n + 2) → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex (((repointed A (pointingTarget τ)).obj m).obj K) :=
  kanComplex_repointed (A := A) (fun K => (hA m).kanComplex_obj 0 K.unop) K

include hA in
/-- The markings are spaces. -/
theorem kanComplex_readingRow (a : SimplexCategoryᵒᵖ) :
    SSet.KanComplex ((markings (readingMarks (τ := τ) hA)).obj (m, a)) :=
  have : SSet.KanComplex ((rowObjects (repointed A (pointingTarget τ))).obj (m, a)) :=
    kanComplex_rowObjects m (kanComplex_repointed_pointing (τ := τ) hA m) a
  (isCovering_markingsProj (isTransported_readingMarks (τ := τ) hA) (m, a)).kanComplex

variable (hC : IsSegalSpace (markedLine (τ := τ) hA m))

include hA hC in
/-- The rows of markings are Segal spaces. -/
theorem isSegalSpace_readingRow :
    IsSegalSpace (markRow (markings (readingMarks (τ := τ) hA)) m) := by
  have hM : ∀ a, SSet.KanComplex ((markings (readingMarks (τ := τ) hA)).obj (m, a)) :=
    kanComplex_readingRow hA m
  exact isSegalSpace_markRow (M := markings (readingMarks (τ := τ) hA))
    (repointed A (pointingTarget τ)) (markingsProj (readingMarks hA)) m hC hM

/-- The functor to the rows of markings. -/
abbrev rowFunctor : HoPoint hC ⥤ HoPoint (isSegalSpace_readingRow hA m hC) :=
  HoPoint.map (markRowMap (repointed A (pointingTarget τ)) (markingsProj (readingMarks hA)) m)

include hA in
/-- The functor to the rows of markings is bijective on morphisms. -/
theorem bijective_map_rowFunctor (p q : HoPoint hC) :
    Function.Bijective fun c : p ⟶ q => (rowFunctor hA m hC).map c :=
  FFT.bijective_map_of_isWeakEquivalence (fun a => isWeakEquivalence_markRowMap
    (repointed A (pointingTarget τ)) (markingsProj (readingMarks hA)) m (op ⦋a⦌)) p q

/-- The functor of the inclusion of the fixed row. -/
abbrev fixedFunctor :
    HoPoint (isSegalSpace_fixedRow (τ := τ) hA m (isSegalSpace_readingRow hA m hC)) ⥤
      HoPoint (isSegalSpace_readingRow hA m hC) :=
  HoPoint.map (fixedι (rowLabels hA m))

include hA in
/-- The inclusion of the fixed row is bijective on objects. -/
theorem bijective_obj_fixedFunctor : Function.Bijective (fixedFunctor (τ := τ) hA m hC).obj :=
  bijective_obj_fixedι (d := rowLabels hA m)

include hA in
/-- The inclusion of the fixed row is bijective on morphisms. -/
theorem bijective_map_fixedFunctor
    (p q : HoPoint (isSegalSpace_fixedRow (τ := τ) hA m (isSegalSpace_readingRow hA m hC))) :
    Function.Bijective fun c : p ⟶ q => (fixedFunctor hA m hC).map c :=
  have := fibration_rowLabels (τ := τ) hA m
  bijective_map_fixedι (d := rowLabels hA m) (isWeakEquivalence_rowLabels hA m) p q

/-- The functor to the fixed row. -/
def toFixedRow : HoPoint (isSegalSpace_readingRow (τ := τ) hA m hC) ⥤
    HoPoint (isSegalSpace_fixedRow (τ := τ) hA m (isSegalSpace_readingRow hA m hC)) :=
  FFT.inverseOfBijective (fixedFunctor hA m hC) (bijective_obj_fixedFunctor hA m hC)
    (bijective_map_fixedFunctor hA m hC)

/-- **The reading of the marked part.** -/
def markedReading : HoPoint hC ⥤ FFT.PointedObj (cellsBase (e := e) hA m) :=
  rowFunctor hA m hC ⋙ toFixedRow hA m hC ⋙
    pointReading hA m (isSegalSpace_readingRow hA m hC)

end BraidedDualizability.FramedPart

end
