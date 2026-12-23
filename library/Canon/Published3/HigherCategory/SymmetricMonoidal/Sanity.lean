/-
Tests for symmetric monoidal categories as symmetric monoidal infinity-categories.
-/
import Canon.Lemmas.Links3.HigherCategory.OrderedSums
import Canon.Published3.HigherCategory.SymmetricMonoidal
import Mathlib.CategoryTheory.Limits.FintypeCat
import Mathlib.CategoryTheory.Limits.Lattice

/-!
# Tests for symmetric monoidal categories as symmetric monoidal infinity-categories

* The underlying infinity-category is equivalent to the nerve of the category.  Under this
  equivalence the tensor product and the unit are those of the category.
* For the natural numbers with addition there is a morphism from the unit to every object, and back
  only from `0`; the tensor product of `2` and `3` is `5`.
* In the coCartesian structure the tensor product is the coproduct, and the unit is initial.  For
  finite sets the numbers of elements are added, and in a partially ordered set the tensor product
  is the join.
-/

namespace Published3.SymmetricMonoidalSanity

universe u

open CategoryTheory MonoidalCategory Limits Opposite Simplicial HigherCat MonoidalHigherCategory
  SumDiagrams

section General

variable (C : Type u) [SmallCategory C] [MonoidalCategory C] [SymmetricCategory C]

/-- The value of sum diagrams over `⟨1⟩` at the element `1`. -/
def valueOne : SumDiagram C (pointedSet.obj (1 : ℕ)) ⥤ C :=
  value C (pointedSet.obj (1 : ℕ)) (1 : Fin 2) (one_ne_zero (α := Fin 2))

/-- Value: the underlying infinity-category is equivalent to the nerve of `C`. -/
theorem isEquivalence_underlying :
    InfinityCat.IsEquivalence (X := (ofCategory C).underlying) (nerveMap (valueOne C)) := by
  have h : ∀ x : Fin 2, x ≠ 0 → x = 1 := by decide
  have : (valueOne C).IsEquivalence := isEquivalence_value C _ h
  exact CoherentNerve.isEquivalence_nerveMap (valueOne C).asEquivalence

variable {C}

/-- The object of `C` that an object of the underlying infinity-category gives. -/
def object (x : (ofCategory C).underlying _⦋0⦌) : C :=
  (valueOne C).obj (nerveEquiv x)

/-- Value: every choice of a unit gives the unit object. -/
theorem object_unit (e : (ofCategory C).UnitPoint) :
    object ((ofCategory C).unit e (1 : ℕ) (op (zeroIndex 0))) = 𝟙_ C := by
  let X : SumDiagram C (pointedSet.obj (0 : ℕ)) := nerveEquiv e
  let S := UnbasedSet.preimage (single (A := pointedSet.obj (1 : ℕ)) (1 : Fin 2)
    (one_ne_zero (α := Fin 2))) (pointedSet.map (SegalGamma.unitHom (1 : ℕ)))
  have hS (a : Fin 1) : a ∉ S.1 := by
    obtain rfl : a = 0 := Subsingleton.elim _ _
    exact S.2
  exact X.obj_empty (Set.eq_empty_of_forall_notMem hS)

/-- Value: the tensor product of two objects is their tensor product in `C`. -/
theorem nonempty_object_tensor_iso (l : (Fin 0 → SimplexCategory)ᵒᵖ)
    (w : (((ofCategory C).diagram.obj (2 : ℕ)).obj l) _⦋0⦌) :
    Nonempty (object ((((ofCategory C).tensor.map WalkingSpan.Hom.snd).app l).app _ w) ≅
      object ((((ofCategory C).diagram.map (SegalGamma.segalMorphism 2 0)).app l).app _ w) ⊗
        object ((((ofCategory C).diagram.map (SegalGamma.segalMorphism 2 1)).app l).app _ w)) := by
  let X : SumDiagram C (pointedSet.obj (2 : ℕ)) := nerveEquiv w
  let s : UnbasedSet (pointedSet.obj (1 : ℕ)) :=
    single (A := pointedSet.obj (1 : ℕ)) (1 : Fin 2) (one_ne_zero (α := Fin 2))
  refine ⟨(X.sum (S := s.preimage (pointedSet.map (SegalGamma.segalMorphism 2 0)))
    (T := s.preimage (pointedSet.map (SegalGamma.segalMorphism 2 1)))
    (R := s.preimage (pointedSet.map (SegalGamma.foldMorphism 2))) ?_ ?_).symm⟩
  · exact Set.disjoint_left.2 fun x h h' => (by decide : ∀ x : Fin 3,
      (SegalGamma.segalMorphism 2 0).hom.toFun x = (1 : Fin 2) →
        (SegalGamma.segalMorphism 2 1).hom.toFun x ≠ (1 : Fin 2)) x h h'
  · exact Set.ext (by decide : ∀ x : Fin 3,
      (SegalGamma.segalMorphism 2 0).hom.toFun x = (1 : Fin 2) ∨
        (SegalGamma.segalMorphism 2 1).hom.toFun x = (1 : Fin 2) ↔
          (SegalGamma.foldMorphism 2).hom.toFun x = (1 : Fin 2))

/-- Value: the morphisms of the underlying infinity-category are those of `C`. -/
theorem nonempty_edge_equiv (x y : (ofCategory C).underlying _⦋0⦌) :
    Nonempty (SSet.Edge x y ≃ (object x ⟶ object y)) := by
  have h : ∀ x : Fin 2, x ≠ 0 → x = 1 := by decide
  have : (valueOne C).IsEquivalence := isEquivalence_value C _ h
  obtain ⟨X, rfl⟩ := (nerveEquiv (C := SumDiagram C (pointedSet.obj (1 : ℕ)))).symm.surjective x
  obtain ⟨Y, rfl⟩ := (nerveEquiv (C := SumDiagram C (pointedSet.obj (1 : ℕ)))).symm.surjective y
  exact ⟨nerve.homEquiv.trans (Functor.FullyFaithful.ofFullyFaithful (valueOne C)).homEquiv⟩

end General

/-! ### The natural numbers -/

section Natural

attribute [local instance] OrderedSums.monoidal OrderedSums.symmetric

/-- Example: among the natural numbers with addition there is a morphism from the unit to every
object. -/
theorem nonempty_edge_unit_nat (e : (ofCategory ℕ).UnitPoint)
    (x : (ofCategory ℕ).underlying _⦋0⦌) :
    Nonempty (SSet.Edge ((ofCategory ℕ).unit e (1 : ℕ) (op (zeroIndex 0))) x) := by
  obtain ⟨i⟩ := nonempty_edge_equiv ((ofCategory ℕ).unit e (1 : ℕ) (op (zeroIndex 0))) x
  exact ⟨i.symm (homOfLE ((object_unit e).trans_le (Nat.zero_le _)))⟩

/-- Non-example: there is no morphism from the natural number `1` to the unit. -/
theorem isEmpty_edge_unit_nat (e : (ofCategory ℕ).UnitPoint)
    (x : (ofCategory ℕ).underlying _⦋0⦌) (hx : object x = 1) :
    IsEmpty (SSet.Edge x ((ofCategory ℕ).unit e (1 : ℕ) (op (zeroIndex 0)))) := by
  obtain ⟨i⟩ := nonempty_edge_equiv x ((ofCategory ℕ).unit e (1 : ℕ) (op (zeroIndex 0)))
  refine ⟨fun f => absurd (leOfHom (i f)) ?_⟩
  rw [hx, object_unit]
  exact Nat.not_succ_le_zero 0

/-- Value: the tensor product of the natural numbers `2` and `3` is `5`. -/
theorem object_tensor_nat (l : (Fin 0 → SimplexCategory)ᵒᵖ)
    (w : (((ofCategory ℕ).diagram.obj (2 : ℕ)).obj l) _⦋0⦌) (h : ∀ i, object
      ((((ofCategory ℕ).diagram.map (SegalGamma.segalMorphism 2 i)).app l).app _ w) = ![2, 3] i) :
    object ((((ofCategory ℕ).tensor.map WalkingSpan.Hom.snd).app l).app _ w) = 5 := by
  obtain ⟨i⟩ := nonempty_object_tensor_iso l w
  exact (le_antisymm (leOfHom i.hom) (leOfHom i.inv)).trans (congrArg₂ (· + ·) (h 0) (h 1))

end Natural

/-! ### Coproducts -/

section Coproduct

attribute [local instance] monoidalOfHasFiniteCoproducts symmetricOfHasFiniteCoproducts

variable {C : Type u} [SmallCategory C] [HasFiniteCoproducts C]

/-- Property: the unit of the coCartesian structure is initial. -/
theorem nonempty_unique_edge_unit (e : (coCartesian C).UnitPoint)
    (x : (coCartesian C).underlying _⦋0⦌) :
    Nonempty (Unique (SSet.Edge ((coCartesian C).unit e (1 : ℕ) (op (zeroIndex 0))) x)) := by
  obtain ⟨i⟩ := nonempty_edge_equiv ((ofCategory C).unit e (1 : ℕ) (op (zeroIndex 0))) x
  have h : object ((ofCategory C).unit e (1 : ℕ) (op (zeroIndex 0))) = ⊥_ C := object_unit e
  exact ⟨(i.trans (eqToIso h).homFromEquiv).unique⟩

/-- Value: the tensor product of the coCartesian structure is the coproduct. -/
theorem nonempty_object_coCartesian_tensor_iso (l : (Fin 0 → SimplexCategory)ᵒᵖ)
    (w : (((coCartesian C).diagram.obj (2 : ℕ)).obj l) _⦋0⦌) :
    Nonempty (object ((((coCartesian C).tensor.map WalkingSpan.Hom.snd).app l).app _ w) ≅
      object ((((coCartesian C).diagram.map (SegalGamma.segalMorphism 2 0)).app l).app _ w) ⨿
        object ((((coCartesian C).diagram.map (SegalGamma.segalMorphism 2 1)).app l).app _ w)) :=
  nonempty_object_tensor_iso l w

end Coproduct

/-! ### Finite sets -/

section FiniteSet

open FintypeCat

instance : HasFiniteCoproducts Skeleton.{0} :=
  ⟨fun _ => Adjunction.hasColimitsOfShape_of_equivalence Skeleton.equivalence.functor⟩

/-- The coproduct of two finite sets has the sum of their numbers of elements. -/
theorem len_coprod (A B : Skeleton.{0}) : (A ⨿ B).len = A.len + B.len := by
  have e : (A ⨿ B ⟶ Skeleton.mk 2) ≃ (A ⟶ Skeleton.mk 2) × (B ⟶ Skeleton.mk 2) :=
    { toFun := fun f => (coprod.inl ≫ f, coprod.inr ≫ f)
      invFun := fun p => coprod.desc p.1 p.2
      left_inv := fun f => coprod.hom_ext (coprod.inl_desc _ _) (coprod.inr_desc _ _)
      right_inv := fun p => Prod.ext (coprod.inl_desc _ _) (coprod.inr_desc _ _) }
  have h (X : Skeleton.{0}) : Nat.card (X ⟶ Skeleton.mk 2) = 2 ^ X.len := by
    change Nat.card (ULift (Fin X.len) → ULift (Fin 2)) = _
    simp
  have h' := Nat.card_congr e
  rw [Nat.card_prod, h, h, h, ← pow_add] at h'
  exact Nat.pow_right_injective le_rfl h'

attribute [local instance high] monoidalOfHasFiniteCoproducts symmetricOfHasFiniteCoproducts

/-- Example: for finite sets the tensor product of two objects has the sum of their numbers of
elements.  So the tensor product of a set with one element with itself is another object. -/
theorem len_object_tensor (l : (Fin 0 → SimplexCategory)ᵒᵖ)
    (w : (((coCartesian Skeleton.{0}).diagram.obj (2 : ℕ)).obj l) _⦋0⦌) :
    (object ((((coCartesian Skeleton.{0}).tensor.map WalkingSpan.Hom.snd).app l).app _ w)).len =
      (object ((((coCartesian Skeleton.{0}).diagram.map
        (SegalGamma.segalMorphism 2 0)).app l).app _ w)).len +
      (object ((((coCartesian Skeleton.{0}).diagram.map
        (SegalGamma.segalMorphism 2 1)).app l).app _ w)).len := by
  rw [Skeleton.is_skeletal (nonempty_object_coCartesian_tensor_iso l w), len_coprod]

end FiniteSet

/-! ### Joins -/

section Join

attribute [local instance] monoidalOfHasFiniteCoproducts symmetricOfHasFiniteCoproducts

/-- Example: in a partially ordered set with finite joins the tensor product is the join. -/
theorem object_tensor_eq_sup {P : Type u} [SemilatticeSup P] [OrderBot P]
    (l : (Fin 0 → SimplexCategory)ᵒᵖ) (w : (((coCartesian P).diagram.obj (2 : ℕ)).obj l) _⦋0⦌) :
    object ((((coCartesian P).tensor.map WalkingSpan.Hom.snd).app l).app _ w) =
      object ((((coCartesian P).diagram.map (SegalGamma.segalMorphism 2 0)).app l).app _ w) ⊔
        object ((((coCartesian P).diagram.map (SegalGamma.segalMorphism 2 1)).app l).app _ w) := by
  obtain ⟨i⟩ := nonempty_object_coCartesian_tensor_iso l w
  exact (le_antisymm (leOfHom i.hom) (leOfHom i.inv)).trans (CompleteLattice.coprod_eq_sup _ _)

/-- Example: among the truth values there is a morphism from the unit, which is false, to both. -/
theorem nonempty_edge_unit_bool (e : (coCartesian Bool).UnitPoint)
    (x : (coCartesian Bool).underlying _⦋0⦌) :
    Nonempty (SSet.Edge ((coCartesian Bool).unit e (1 : ℕ) (op (zeroIndex 0))) x) :=
  (nonempty_unique_edge_unit e x).map fun h => h.default

end Join

end Published3.SymmetricMonoidalSanity
