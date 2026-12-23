import Canon.HigherCat.NUple
import Canon.TangleGeneral.Free.Proofs.Freeness.Closed

/-!
# Small subdiagrams of an n-uple simplicial space

An n-uple simplicial space is a functor to types on pairs of a multi-index and a simplex.  Its
subfunctors there are its subdiagrams, closed under every structure map.  A small one lies in a
small one onto which all countable diagrams over the space retract.

## Main definitions

* `TangleGeneral.Freeness.SubDiagram X`, with `SubDiagram.diagram` and `SubDiagram.incl`.
* `TangleGeneral.Freeness.SubDiagram.range f`: the image of a map.
* `TangleGeneral.Freeness.IsCountableDiagram W`: the simplices at each level form countable sets.

## Main results

* `TangleGeneral.Freeness.exists_small_retractsCountable`
* `TangleGeneral.Freeness.RetractsCountable.exists_retraction`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace TangleGeneral.Freeness

variable {N : ℕ}

/-- An n-uple simplicial space as one functor to types. -/
abbrev total (X : NUpleSimplicialSpace.{u} N) :
    (Fin N → SimplexCategory)ᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u :=
  Functor.uncurry.obj X

/-- A subdiagram: simplices at every level, closed under all structure maps. -/
abbrev SubDiagram (X : NUpleSimplicialSpace.{u} N) := Subfunctor (total X)

/-- A diagram with countably many simplices in each dimension of each level. -/
def IsCountableDiagram (W : NUpleSimplicialSpace.{u} N) : Prop :=
  ∀ K m, Countable ((W.obj K).obj m)

variable {X W : NUpleSimplicialSpace.{u} N}

/-- A subdiagram as an n-uple simplicial space. -/
def SubDiagram.diagram (Y : SubDiagram X) : NUpleSimplicialSpace.{u} N :=
  Functor.curry.obj Y.toFunctor

/-- The inclusion of a subdiagram. -/
def SubDiagram.incl (Y : SubDiagram X) : Y.diagram ⟶ X :=
  Functor.curry.map Y.ι ≫ (Functor.currying.unitIso.app X).inv

/-- The inclusion is injective. -/
theorem SubDiagram.incl_injective (Y : SubDiagram X) (K : (Fin N → SimplexCategory)ᵒᵖ)
    (m : SimplexCategoryᵒᵖ) : Function.Injective ((Y.incl.app K).app m) :=
  fun _ _ h ↦ Subtype.ext h

/-- The inclusion is a monomorphism. -/
theorem SubDiagram.incl_cancel (Y : SubDiagram X) {V : NUpleSimplicialSpace.{u} N}
    {p q : V ⟶ Y.diagram} (h : p ≫ Y.incl = q ≫ Y.incl) : p = q :=
  NatTrans.ext (funext fun K ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    Y.incl_injective K m (congrArg (fun g : V ⟶ X ↦ (g.app K).app m x) h))

/-- A natural map of subdiagrams as functors, as a map of n-uple simplicial spaces. -/
def SubDiagram.mapOfHom {Y Z : SubDiagram X} (r : Y.toFunctor ⟶ Z.toFunctor) :
    Y.diagram ⟶ Z.diagram :=
  Functor.curry.map r

/-- The image of a map. -/
def SubDiagram.range (f : W ⟶ X) : SubDiagram X := Subfunctor.range (Functor.uncurry.map f)

/-- A map as a map onto its image. -/
def SubDiagram.toRange (f : W ⟶ X) : W ⟶ (SubDiagram.range f).diagram :=
  (Functor.currying.unitIso.app W).hom ≫
    Functor.curry.map (Subfunctor.toRange (Functor.uncurry.map f))

/-- A map is the map onto its image followed by the inclusion. -/
@[simp]
theorem SubDiagram.toRange_incl (f : W ⟶ X) :
    SubDiagram.toRange f ≫ (SubDiagram.range f).incl = f :=
  NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- The image of a countable diagram is countable. -/
theorem countable_range_obj (f : W ⟶ X) (hW : IsCountableDiagram W)
    (c : (Fin N → SimplexCategory)ᵒᵖ × SimplexCategoryᵒᵖ) :
    ((SubDiagram.range f).obj c).Countable :=
  have : Countable ((total W).obj c) := hW c.1 c.2
  Set.countable_range _

/-- The image of a countable diagram is a countable diagram. -/
theorem isCountableDiagram_range (f : W ⟶ X) (hW : IsCountableDiagram W) :
    IsCountableDiagram (SubDiagram.range f).diagram :=
  fun K m ↦ Set.countable_coe_iff.2 (countable_range_obj f hW (K, m))

/-- A subdiagram with small sets of simplices. -/
def SubDiagram.IsSmall (Y : SubDiagram X) : Prop :=
  ∀ c, Small.{0} (Y.obj c)

/-- There are countably many objects of the simplex category. -/
instance : Countable SimplexCategory :=
  Function.Injective.countable (f := SimplexCategory.len) fun _ _ h ↦ SimplexCategory.ext h

/-- **A small subdiagram lies in a small one onto which countable diagrams retract.** -/
theorem exists_small_retractsCountable (T : SubDiagram X) (hT : T.IsSmall) :
    ∃ Y : SubDiagram X, T ≤ Y ∧ Y.IsSmall ∧ RetractsCountable Y :=
  have : Countable (Fin N → SimplexCategory)ᵒᵖ := Opposite.equivToOpposite.symm.injective.countable
  have : Countable SimplexCategoryᵒᵖ := Opposite.equivToOpposite.symm.injective.countable
  exists_retractsCountable T hT

/-- **Retraction**: a map to the space from a countable diagram which on part of it factors
through `Y` gives a map to `Y` with the same restriction there. -/
theorem RetractsCountable.exists_retraction {Y : SubDiagram X} (hY : RetractsCountable Y)
    {V : NUpleSimplicialSpace.{u} N} (hW : IsCountableDiagram W) (i : V ⟶ W) (g : W ⟶ X)
    (p : V ⟶ Y.diagram) (h : i ≫ g = p ≫ Y.incl) : ∃ r : W ⟶ Y.diagram, i ≫ r = p := by
  obtain ⟨r, hr⟩ := hY (SubDiagram.range g) (countable_range_obj g hW)
  refine ⟨SubDiagram.toRange g ≫ SubDiagram.mapOfHom r, Y.incl_cancel ?_⟩
  refine NatTrans.ext (funext fun K ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  have hx : (g.app K).app m ((i.app K).app m x) = ((p.app K).app m x).1 :=
    congrArg (fun e : V ⟶ X ↦ (e.app K).app m x) h
  refine Eq.trans (hr (K, m) ((SubDiagram.toRange g).app K |>.app m ((i.app K).app m x)) ?_) hx
  show (g.app K).app m ((i.app K).app m x) ∈ Y.obj (K, m)
  rw [hx]
  exact ((p.app K).app m x).2

end TangleGeneral.Freeness
