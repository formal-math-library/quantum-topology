import Canon.Lemmas.HigherCat.BarInitGamma
import Canon.Lemmas.HigherCat.ClosedValueBar
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.TensorCat.TC.Presentation.Sanity
import Canon.TensorCat.TC.StrictUnit

/-!
# Tests for strictness of a presentation at the unit

* The image of a point of the unit part with its two identities qualifies. In `Γ`-objects of the
  natural numbers another object, another endomorphism of the unit, or another endomorphism of
  its identity does not.
* A presentation is strict at one object of `A⟨0⟩` at most; every presentation has the three
  cells up to equivalence, and one with identities labelled on the nose is strict wherever the
  object of `Vect` is an image; it is not strict at an object with another image, and at a strict
  one the object of `Vect` is a unit object whose labelled identities are identities and whose
  3-endomorphisms are the 3-fold loops at the image of that object.
-/

namespace TensorCat

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra

universe w

namespace TCPresentation

/-- Equal cells have equal spaces of loops: where `f` is the identity arrow of `a`, `a` is `x`
and `φ` is the identity arrow of `f`, the arrows from `φ` to itself form the 3-fold looping at
`x`. -/
private theorem eq_looping {X : NUpleSimplicialSpace.{w} 3} {x a : X.Obj}
    (ha : a = x) {f : (X.homSpace a a).Obj} (hf : f = X.idHom a)
    {φ : ((X.homSpace a a).homSpace f f).Obj} (hφ : φ = (X.homSpace a a).idHom f) :
    iteratedLooping 3 (n := 0) X x = ((X.homSpace a a).homSpace f f).homSpace φ φ := by
  subst ha hf hφ
  rfl

/-! ### Strictness at the unit -/

section Strict

open IsStrictAtUnit (IsUnitCells)

/-- The image of a point of `A⟨0⟩`, its identity arrow and the identity arrow of that are the
unit and its identities at that point. -/
theorem IsStrictAtUnit.isUnitCells_idHom (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3)
    (e : (A.obj (0 : ℕ)).Obj) :
    IsUnitCells A e (objMap (A.map unitMorphism) e) ((A.obj (1 : ℕ)).idHom _)
      ((oneHom (A.obj (1 : ℕ)) _ _).idHom _) :=
  ⟨rfl, rfl, rfl⟩

/-- In the bar construction of the natural numbers along the first of three indices, the image
of a point of the unit part with an arrow to itself other than its identity arrow, and any
arrow from that to itself, are not the unit and its identities. -/
theorem IsStrictAtUnit.exists_not_isUnitCells_one
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hB : B = (barInitGamma 1 3 (by decide)).obj (AddCommMonCat.of ℕ))
    (e : (B.obj (0 : ℕ)).Obj) :
    ∃ f : (oneHom (B.obj (1 : ℕ)) (objMap (B.map unitMorphism) e)
        (objMap (B.map unitMorphism) e)).Obj,
      ∀ g : (twoHom (B.obj (1 : ℕ)) f f).Obj, ¬ IsUnitCells B e _ f g := by
  subst hB
  obtain ⟨f, hf⟩ := exists_hom_ne_idHom_of_subsingleton (n := 2)
    (barInitGamma.subsingleton_obj_obj ℕ (n := 3) (j := 1) (by decide)
      (K := (consFunctor 2).obj (⦋0⦌, zeroIndex 2)) 0 rfl)
    (barInitGamma.exists_vertex_ne (n := 3) (j := 1) (by decide)
      (K := (consFunctor 2).obj (⦋1⦌, zeroIndex 2)) fun i => by
        fin_cases i
        rfl) (objMap ((((barInitGamma 1 3 (by decide)).obj (AddCommMonCat.of ℕ))).map unitMorphism) e)
  exact ⟨f, fun g h => hf h.2.1⟩

/-- In the bar construction of the natural numbers along the first two of three indices, the
image of a point of the unit part with its identity arrow and an arrow from that to itself
other than the identity arrow are not the unit and its identities. -/
theorem IsStrictAtUnit.exists_not_isUnitCells_two
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hB : B = (barInitGamma 2 3 (by decide)).obj (AddCommMonCat.of ℕ))
    (e : (B.obj (0 : ℕ)).Obj) :
    ∃ g : (twoHom (B.obj (1 : ℕ)) ((B.obj (1 : ℕ)).idHom (objMap (B.map unitMorphism) e))
        ((B.obj (1 : ℕ)).idHom (objMap (B.map unitMorphism) e))).Obj,
      ¬ IsUnitCells B e _ _ g := by
  subst hB
  obtain ⟨g, hg⟩ := exists_hom_ne_idHom_of_subsingleton (n := 1)
    (subsingleton_homSpace_obj_obj (n := 2) _ _ ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))
      (barInitGamma.subsingleton_obj_obj ℕ (n := 3) (j := 2) (by decide) 0 rfl)
      (barInitGamma.subsingleton_obj_obj ℕ (n := 3) (j := 2) (by decide) 1 rfl))
    (exists_vertex_ne_homSpace (n := 2) _ _ ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))
      (barInitGamma.subsingleton_obj_obj ℕ (n := 3) (j := 2) (by decide) 0 rfl)
      (barInitGamma.exists_vertex_ne (n := 3) (j := 2) (by decide) fun i => by
        fin_cases i <;> rfl))
    ((((barInitGamma 2 3 (by decide)).obj (AddCommMonCat.of ℕ)).obj (1 : ℕ)).idHom
      (objMap (((barInitGamma 2 3 (by decide)).obj (AddCommMonCat.of ℕ)).map unitMorphism) e))
  exact ⟨g, fun h => hg h.2.2⟩

/-- An object other than the image of a given point of the unit part is no unit at that point,
whatever its arrows: so it is for the object `1` of the `Γ`-object of the natural numbers,
constant in the multi-index. -/
theorem IsStrictAtUnit.not_isUnitCells_ofElement_one
    (e : (((gammaConst 3).obj (AddCommMonCat.of ℕ)).obj (0 : ℕ)).Obj) :
    ¬ IsUnitCells ((gammaConst 3).obj (AddCommMonCat.of ℕ)) e
      (gammaConst.ofElement 3 _ (1 : ℕ))
      ((((gammaConst 3).obj (AddCommMonCat.of ℕ)).obj (1 : ℕ)).idHom _)
      ((oneHom (((gammaConst 3).obj (AddCommMonCat.of ℕ)).obj (1 : ℕ)) _ _).idHom _) :=
  fun h => by
  have h₁ : unitMorphism = SegalGamma.fromZero := SegalGamma.hom_zero_ext _ _
  have h₂ : objMap (((gammaConst 3).obj (AddCommMonCat.of ℕ)).map unitMorphism) e =
      fun _ => 0 := by
    rw [h₁]
    exact gammaConst_map_fromZero (n := 3) (M := ℕ) e _ _
  exact one_ne_zero (α := ℕ) (congrFun (h.1.trans h₂) 0)

end Strict

/-! ### Strict presentations -/

section Presentation

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) {e : (A.obj (0 : ℕ)).Obj}
  (hP : IsStrictAtUnit.IsUnitCells A e (P.obj (FinTensorCat.vect k))
    (P.one (FinBimodCat.regular (FinTensorCat.vect k)))
    (P.two (𝟙 (FinBimodCat.regular (FinTensorCat.vect k)))))

include hP in
/-- A presentation is strict only at objects of `A⟨0⟩` with one image in `A⟨1⟩`. -/
theorem IsStrictAtUnit.gammaBase_eq {e' : (A.obj (0 : ℕ)).Obj}
    (hP' : IsStrictAtUnit.IsUnitCells A e' (P.obj (FinTensorCat.vect k))
    (P.one (FinBimodCat.regular (FinTensorCat.vect k)))
    (P.two (𝟙 (FinBimodCat.regular (FinTensorCat.vect k))))) :
    gammaBase A e (1 : ℕ) = gammaBase A e' (1 : ℕ) :=
  hP.1.symm.trans hP'.1

include hP in
/-- A presentation is strict at one object of `A⟨0⟩` at most: the morphism `⟨0⟩ ⟶ ⟨1⟩` has a
left inverse, so an object of `A⟨0⟩` is determined by its image in `A⟨1⟩`. The base point is
therefore the unit of the presentation and no choice. -/
theorem IsStrictAtUnit.unique {e' : (A.obj (0 : ℕ)).Obj}
    (hP' : IsStrictAtUnit.IsUnitCells A e' (P.obj (FinTensorCat.vect k))
    (P.one (FinBimodCat.regular (FinTensorCat.vect k)))
    (P.two (𝟙 (FinBimodCat.regular (FinTensorCat.vect k))))) :
    e = e' := by
  have key : A.map (SegalGamma.unitHom (1 : ℕ)) ≫ A.map (SegalGamma.zeroHom (1 : ℕ)) = 𝟙 _ := by
    rw [← A.map_comp, SegalGamma.unitHom_comp_zeroHom, A.map_id]
  exact ((congrArg (fun s => objMap s e) key).symm.trans
    (congrArg (objMap (A.map (SegalGamma.zeroHom (1 : ℕ)))) (hP.1.symm.trans hP'.1))).trans
    (congrArg (fun s => objMap s e') key)

omit e in
/-- Strictness at the unit only makes equalities of equivalences that every presentation has:
for every presentation the object of the vector spaces is equivalent to the image of an object
of the unit part, the 1-morphism of the vector spaces as a bimodule category over themselves is
equivalent to the identity arrow of that object, and the 2-morphism of its identity functor to
the identity arrow of that arrow. -/
theorem exists_isEquivalentObj_unitCells :
    (∃ e' : (A.obj (0 : ℕ)).Obj, IsEquivalentObj (A.obj (1 : ℕ))
        (objMap (A.map unitMorphism) e') (P.obj (FinTensorCat.vect k))) ∧
      IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k))
          (P.obj (FinTensorCat.vect k)))
        (P.one (FinBimodCat.regular (FinTensorCat.vect k)))
        ((A.obj (1 : ℕ)).idHom (P.obj (FinTensorCat.vect k))) ∧
      IsEquivalentObj (twoHom (A.obj (1 : ℕ)) (P.one (FinBimodCat.regular (FinTensorCat.vect k)))
          (P.one (FinBimodCat.regular (FinTensorCat.vect k))))
        (P.two (𝟙 (FinBimodCat.regular (FinTensorCat.vect k))))
        ((oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k))
            (P.obj (FinTensorCat.vect k))).idHom
          (P.one (FinBimodCat.regular (FinTensorCat.vect k)))) :=
  ⟨(SegalGamma.hom_zero_ext (SegalGamma.unitHom (1 : ℕ)) unitMorphism) ▸ P.obj_vect.2,
    P.one_regular _, P.two_id _⟩

/-- Where the object of the vector spaces is the image of an object of the unit part and the
identities are labelled by equalities, as in a presentation with identities on the nose, the
presentation is strict at that object. -/
theorem isStrictAtUnit_of_eq {e' : (A.obj (0 : ℕ)).Obj}
    (h₀ : P.obj (FinTensorCat.vect k) = gammaBase A e' (1 : ℕ))
    (h₁ : ∀ C, P.one (FinBimodCat.regular C) = (A.obj (1 : ℕ)).idHom (P.obj C))
    (h₂ : ∀ {C D : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k C D),
      P.two (𝟙 M) = (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).idHom (P.one M)) :
    P.IsStrictAtUnit e' :=
  ⟨h₀, h₁ _, h₂ _⟩

/-- A presentation is not strict at an object of `A⟨0⟩` whose image is not the object that it
assigns to the finite-dimensional vector spaces; that object is a unit object nevertheless. -/
theorem not_isStrictAtUnit_of_ne {e' : (A.obj (0 : ℕ)).Obj}
    (h : gammaBase A e' (1 : ℕ) ≠ P.obj (FinTensorCat.vect k)) :
    ¬ P.IsStrictAtUnit e' ∧ IsUnitObj A (P.obj (FinTensorCat.vect k)) :=
  ⟨fun hP' => h hP'.1.symm, P.obj_vect⟩

/-- A presentation strict at an object `e'` is strict at an object exactly when that object is
`e'`. -/
theorem IsStrictAtUnit.iff_eq {e' e'' : (A.obj (0 : ℕ)).Obj} (h : P.IsStrictAtUnit e') :
    P.IsStrictAtUnit e'' ↔ e' = e'' :=
  ⟨fun h' => IsStrictAtUnit.unique P h h', fun h' => h' ▸ h⟩

/-- Where a presentation is strict, the 3-morphisms from the identity 2-morphism of the vector
spaces to itself are the 3-fold loops of `A⟨1⟩` at the image of the object. -/
theorem IsStrictAtUnit.iteratedLooping_eq_homSpace {e' : (A.obj (0 : ℕ)).Obj}
    (h : P.IsStrictAtUnit e') :
    iteratedLooping 3 (n := 0) (A.obj (1 : ℕ)) (gammaBase A e' (1 : ℕ)) =
      (twoHom (A.obj (1 : ℕ)) (P.one (FinBimodCat.regular (FinTensorCat.vect k)))
          (P.one (FinBimodCat.regular (FinTensorCat.vect k)))).homSpace
        (P.two (𝟙 (FinBimodCat.regular (FinTensorCat.vect k))))
        (P.two (𝟙 (FinBimodCat.regular (FinTensorCat.vect k)))) :=
  eq_looping h.1 h.2.1 h.2.2

include hP in
/-- Where a presentation is strict, the image of the object is a unit object, and its identity
arrow is the 1-morphism of the vector spaces as a bimodule category over themselves, in the
space of all 1-morphisms. -/
theorem IsStrictAtUnit.isUnitObj_and_objMap_idHom_eq :
    IsUnitObj A (gammaBase A e (1 : ℕ)) ∧
      objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _)
          ((A.obj (1 : ℕ)).idHom (gammaBase A e (1 : ℕ))) =
        objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _)
          (P.one (FinBimodCat.regular (FinTensorCat.vect k))) := by
  refine ⟨hP.1 ▸ P.obj_vect, ?_⟩
  rw [← hP.1, hP.2.1]

end Presentation

end TCPresentation

end TensorCat
