import Canon.Lemmas.Links3.SegalSpace.Composition
import Canon.Lemmas.Links3.SegalSpace.NerveMappingSpace
import Canon.Published3.SegalSpace.Composition

/-!
# Tests for compositions in a Segal space

* `nonempty_composition_iff`, `subsingleton_composition`: in the discrete nerve of a category two
  composable arrows have exactly one composition, and its result is the composite.
* `isEmpty_composition_one`: so in the monoid of the natural numbers `1` is not the result of a
  composition of `1` and `1`.
* `ofNerve_map_arrowClass`: in the discrete nerve of a category the class of an arrow is the arrow;
  `arrowClass_ne`: the numbers `0` and `1` have different classes.
* `arrowClass_comp_arrowClass`, `arrowClass_identity`: the class of the result of a composition is
  the composite of the classes, and the class of an identity arrow is an identity.
-/

namespace Published3.SegalSpace.CompositionSanity

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

open nerveSpace (obj)

section Nerve

variable {C : Type u} [Category.{v} C]

/-- In the discrete nerve of a category two arrows have a composition with result `h` exactly when
`h` is their composite. -/
theorem nonempty_composition_iff {x y z : C} (f : x ⟶ y) (g : y ⟶ z) (h : x ⟶ z) :
    Nonempty (Composition (X := nerveSpace (0 : Fin 1) C) ((homEquiv x y).symm f)
      ((homEquiv y z).symm g) ((homEquiv x z).symm h)) ↔ f ≫ g = h := by
  rw [← nerve.nonempty_compStruct_iff]
  constructor
  · rintro ⟨k, hf, hg, hh⟩
    exact ⟨SSet.Edge.CompStruct.mk (X := nerve C) k.1 (congrArg Subtype.val hf)
      (congrArg Subtype.val hg) (congrArg Subtype.val hh)⟩
  · rintro ⟨c⟩
    refine ⟨⟨c.simplex, (mem_level_zero_iff _ _ _).2 fun i => ?_⟩, Subtype.ext c.d₂,
      Subtype.ext c.d₀, Subtype.ext c.d₁⟩
    fin_cases i
    · exact (congrArg ((nerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) c.d₂).trans
        (ComposableArrows.ext₀ rfl)
    · exact (congrArg ((nerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) c.d₂).trans
        (ComposableArrows.ext₀ rfl)
    · exact (congrArg ((nerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) c.d₀).trans
        (ComposableArrows.ext₀ rfl)

/-- Two arrows of the discrete nerve have at most one composition. -/
theorem subsingleton_composition {x y z : C} (f : x ⟶ y) (g : y ⟶ z) (h : x ⟶ z) :
    Subsingleton (Composition (X := nerveSpace (0 : Fin 1) C) ((homEquiv x y).symm f)
      ((homEquiv y z).symm g) ((homEquiv x z).symm h)) := by
  have key (s t : ComposableArrows C 2) (h₂ : (nerve C).δ 2 s = (nerve C).δ 2 t)
      (h₀ : (nerve C).δ 0 s = (nerve C).δ 0 t) : s = t :=
    ComposableArrows.ext₂_of_arrow
      (ComposableArrows.arrowEquiv.symm.injective
        ((nerve.δ₂_two s).symm.trans (h₂.trans (nerve.δ₂_two t))))
      (ComposableArrows.arrowEquiv.symm.injective
        ((nerve.δ₂_zero s).symm.trans (h₀.trans (nerve.δ₂_zero t))))
  exact ⟨fun k k' => Subtype.ext (Subtype.ext (key _ _
    (congrArg Subtype.val (k.2.1.trans k'.2.1.symm))
    (congrArg Subtype.val (k.2.2.1.trans k'.2.2.1.symm))))⟩

/-- In the discrete nerve the class of an arrow is the arrow. -/
theorem ofNerve_map_arrowClass {x y : C} (f : x ⟶ y) :
    (hoCat.ofNerve C).map
      (arrowClass (X := nerveSpace (0 : Fin 1) C) ((homEquiv x y).symm f)) = f := by
  refine (hoCat.ofNerve_map_homMk _).trans
    ((congrArg nerve.homEquiv (SSet.Edge.ext ?_)).trans (nerve.homEquiv_edgeMk f))
  exact (SSet.yonedaEquiv_comp (hoPullback.lift _) (hoPullback.fst _ _)).symm.trans
    ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const _))

end Nerve

/-- The number `1` is not the result of a composition of `1` and `1`. -/
theorem isEmpty_composition_one : IsEmpty (Composition (number 1) (number 1) (number 1)) := by
  refine not_nonempty_iff.1 fun h => ?_
  have := (nonempty_composition_iff (C := SingleObj (Multiplicative ℕ)) _ _ _).1 h
  exact absurd (show 1 + 1 = 1 from this) (by decide)

/-- The numbers `0` and `1` have different classes. -/
theorem arrowClass_ne : arrowClass (number 0) ≠ arrowClass (number 1) := by
  intro h
  have := (ofNerve_map_arrowClass _).symm.trans
    ((congrArg (hoCat.ofNerve (SingleObj (Multiplicative ℕ))).map h).trans
      (ofNerve_map_arrowClass _))
  exact absurd (show 0 = 1 from this) (by decide)

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- The class of the result of a composition is the composite of the classes. -/
theorem arrowClass_comp_arrowClass {x y z : X.Obj} {f : (mappingSpace X x y).Obj}
    {g : (mappingSpace X y z).Obj} {h : (mappingSpace X x z).Obj} (k : Composition f g h) :
    arrowClass f ≫ arrowClass g = arrowClass h :=
  k.arrowClass_comp

/-- The class of an identity arrow is an identity. -/
theorem arrowClass_identity (x : X.Obj) : arrowClass (mappingSpace.id X x) = 𝟙 (hoCat.mk x) :=
  arrowClass_id x

end Published3.SegalSpace.CompositionSanity
