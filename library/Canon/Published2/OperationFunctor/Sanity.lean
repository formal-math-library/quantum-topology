/-
Tests for the functors of operations.
-/
import Canon.Lemmas.Links2.GammaSpace.Components
import Canon.Published2.OperationFunctor
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# Tests for the functors of operations

* The functor of an operation exists, if the functors `F(ρ i)` give an equivalence, and is unique up
  to isomorphism.
* The functor of `ρ i` is the `i`-th projection, and that of a composite `f ≫ g` is the functor of
  `f` followed by `F(g)`.
* When the categories are sets, it is a function of several variables.  For the category of
  operators of a commutative monoid, the operation that joins two points is the addition.
-/

namespace Published2.OperationFunctorSanity

universe w v u

open CategoryTheory Bicategory HigherCat CobordismGeneral

section General

variable {B : Type*} [Bicategory B] (F : B ⥤ᵖ Cat.{v, u}) {ι : Type*} {X Y W : B} {Z : ι → B}
  {ρ : ∀ i, X ⟶ Z i}

/-- **Existence.** -/
theorem exists_isOperationFunctor (h : (Functor.pi' fun i => (F.map (ρ i)).toFunctor).IsEquivalence)
    (f : X ⟶ Y) : ∃ T, IsOperationFunctor F ρ f T :=
  let P := Functor.pi' fun i => (F.map (ρ i)).toFunctor
  ⟨P.inv ⋙ (F.map f).toFunctor, h, ⟨(Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight P.asEquivalence.unitIso.symm _ ≪≫ Functor.leftUnitor _⟩⟩

/-- **Uniqueness.** -/
theorem nonempty_iso {f : X ⟶ Y} {T T' : (∀ i, F.obj (Z i)) ⥤ F.obj Y}
    (h : IsOperationFunctor F ρ f T) (h' : IsOperationFunctor F ρ f T') : Nonempty (T ≅ T') := by
  obtain ⟨_, ⟨e⟩⟩ := h
  obtain ⟨-, ⟨e'⟩⟩ := h'
  let P := Functor.pi' fun i => (F.map (ρ i)).toFunctor
  exact ⟨((Functor.whiskeringLeft _ _ _).obj P).preimageIso (e ≪≫ e'.symm)⟩

/-- **The projections.** -/
theorem isOperationFunctor_eval (h : (Functor.pi' fun i => (F.map (ρ i)).toFunctor).IsEquivalence)
    (i : ι) : IsOperationFunctor F ρ (ρ i) (Pi.eval _ i) :=
  ⟨h, ⟨Iso.refl _⟩⟩

/-- **Composites.** -/
theorem comp {f : X ⟶ Y} {T : (∀ i, F.obj (Z i)) ⥤ F.obj Y} (h : IsOperationFunctor F ρ f T)
    (g : Y ⟶ W) : IsOperationFunctor F ρ (f ≫ g) (T ⋙ (F.map g).toFunctor) := by
  obtain ⟨h, ⟨e⟩⟩ := h
  exact ⟨h, ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e _ ≪≫
    (Cat.Hom.toNatIso (F.mapComp f g)).symm⟩⟩

end General

section Sets

variable {ι : Type*}

/-- A function of several variables, as a functor between sets. -/
def ofFunction {S : ι → Type w} {R : Type w} (t : (∀ i, S i) → R) :
    (∀ i, Discrete (S i)) ⥤ Discrete R where
  obj x := ⟨t fun i => (x i).as⟩
  map g := Discrete.eqToHom (congrArg t (funext fun i => Discrete.eq_of_hom (g i)))

variable {O : Type*} [Category O] (G : O ⥤ Type w) {X Y : O} {Z : ι → O}

/-- **Operations on sets** are functions of several variables. -/
theorem isOperationFunctor_ofFunction_iff (ρ : ∀ i, X ⟶ Z i) (f : X ⟶ Y)
    (t : (∀ i, G.obj (Z i)) → G.obj Y) :
    IsOperationFunctor (G ⋙ typeToCat).toPseudofunctor' (fun i => (ρ i).toLoc) f.toLoc
        (ofFunction t) ↔
      (Function.Bijective fun x i => G.map (ρ i) x) ∧
        ∀ x, t (fun i => G.map (ρ i) x) = G.map f x := by
  let P : Discrete (G.obj X) ⥤ ∀ i, Discrete (G.obj (Z i)) :=
    Functor.pi' fun i => Discrete.functor (Discrete.mk ∘ G.map (ρ i))
  let Q : Discrete (G.obj X) ⥤ Discrete (G.obj Y) := Discrete.functor (Discrete.mk ∘ G.map f)
  change P.IsEquivalence ∧ Nonempty (P ⋙ ofFunction t ≅ Q) ↔ _
  refine and_congr ⟨fun h => ⟨fun x y hxy => ?_, fun z => ?_⟩, fun h => ?_⟩
    ⟨fun ⟨e⟩ x => Discrete.eq_of_hom (e.hom.app ⟨x⟩), fun h =>
      ⟨Discrete.natIso fun x => eqToIso (Discrete.ext (h x.as))⟩⟩
  · have g : P.obj ⟨x⟩ ⟶ P.obj ⟨y⟩ := fun i => Discrete.eqToHom (congrFun hxy i)
    exact Discrete.eq_of_hom (P.preimage g)
  · have e := P.objObjPreimageIso fun i => ⟨z i⟩
    exact ⟨_, funext fun i => Discrete.eq_of_hom (e.hom i)⟩
  · exact
      { faithful := ⟨fun _ => Subsingleton.elim _ _⟩
        full := ⟨fun g => ⟨Discrete.eqToHom (h.1 (funext fun i => Discrete.eq_of_hom (g i))),
          funext fun _ => Subsingleton.elim _ _⟩⟩
        essSurj := ⟨fun z => by
          obtain ⟨x, hx⟩ := h.2 fun i => (z i).as
          exact ⟨⟨x⟩, ⟨eqToIso (funext fun i => Discrete.ext (congrFun hx i))⟩⟩⟩ }

/-- **The addition of a commutative monoid** is the operation that joins two points. -/
theorem isOperationFunctor_add (M : Type w) [AddCommMonoid M] :
    IsOperationFunctor (gammaSet.obj (AddCommMonCat.of M) ⋙ typeToCat).toPseudofunctor'
      (fun i : Fin 2 => (SegalGamma.segalMorphism 2 i).toLoc) SegalGamma.fold.toLoc
      (ofFunction fun a : Fin 2 → Fin 1 → M => a 0 + a 1) := by
  refine (isOperationFunctor_ofFunction_iff _ _ _ _).2
    ⟨GammaSpace.isSpecialGamma_discrete_iff.1 (GammaSpace.isSpecialGamma_gammaSet M) 2, fun x => ?_⟩
  change Fin 2 → M at x
  refine funext fun j : Fin 1 => ?_
  obtain rfl := Subsingleton.elim 0 j
  change gammaPush (SegalGamma.segalMorphism 2 0).hom.toFun x 0 +
    gammaPush (SegalGamma.segalMorphism 2 1).hom.toFun x 0 =
      gammaPush SegalGamma.fold.hom.toFun x 0
  simp [gammaPush, SegalGamma.segalMorphism, SegalGamma.fold]

end Sets

end Published2.OperationFunctorSanity
