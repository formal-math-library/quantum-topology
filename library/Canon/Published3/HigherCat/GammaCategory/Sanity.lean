import Canon.HigherCat.SpecialGamma
import Canon.Lemmas.Links3.HigherCat.GammaExamples
import Canon.Published2.GammaSpace.SegalMaps
import Canon.Published3.HigherCat.GammaCategory
import Mathlib.CategoryTheory.Monoidal.Cartesian.Cat

/-!
# Tests for special Γ-categories

The examples are the two Γ-categories of a commutative monoid `M`: tuples of elements of `M` with
only identity morphisms, and categories with one object whose endomorphisms are such tuples. On
tuples the Segal functors pick the entries and the fold map adds them up. Both Γ-categories are
special. A constant functor is special only if its value is equivalent to the category with one
morphism.

A Γ-category is special exactly when its values at wedges are equivalent to products and its value
at `⟨0⟩` is equivalent to the category with one morphism. An object over `⟨m⟩` of a special
Γ-category is determined, up to a unique isomorphism, by its `m` components.
-/

namespace Published3

namespace GammaCategorySanity

universe v u

open CategoryTheory HigherCat GammaCategory

/-- Only the base point goes to the base point under the fold map. -/
theorem foldMap_eq_zero_iff {m : ℕ} (j : Fin (m + 1)) : (foldMap m).hom.toFun j = 0 ↔ j = 0 := by
  change (if j = 0 then (0 : Fin 2) else 1) = 0 ↔ j = 0
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- The fold map adds up the entries of a tuple of elements of a commutative monoid. -/
theorem foldMap_discreteGamma {M : Type u} [AddCommMonoid M] {m : ℕ} (a : Fin m → M) :
    ((discreteGamma M).map (foldMap m)).toFunctor.obj (Discrete.mk a) =
      Discrete.mk fun _ : Fin 1 => ∑ i, a i :=
  Discrete.ext (funext fun j => gammaPush_eq_sum _ (fun i =>
    (if_neg (Fin.succ_ne_zero i) : (if i.succ = 0 then (0 : Fin 2) else 1) = 1)) a j)

/-- On tuples of elements of a commutative monoid the Segal functor picks the entries. -/
theorem segalFunctor_discreteGamma {M : Type u} [AddCommMonoid M] {m : ℕ} (a : Fin m → M)
    (i : Fin m) : (segalFunctor (discreteGamma M) m).obj (Discrete.mk a) i =
      Discrete.mk fun _ : Fin 1 => a i :=
  Discrete.ext (funext fun j => gammaPush_segalMorphism m i a j)

/-- The Γ-category of the tuples of elements of a commutative monoid is special. -/
theorem isSpecial_discreteGamma (M : Type u) [AddCommMonoid M] : IsSpecial (discreteGamma M) :=
  segalDiagram_discreteGamma M

/-- The Γ-category of the one-object categories of tuples is special. -/
theorem isSpecial_loopGamma (M : Type u) [AddCommMonoid M] : IsSpecial (loopGamma M) :=
  segalDiagram_loopGamma M

/-- The constant functor at `C` is special exactly when `C` is equivalent to the category with one
morphism. -/
theorem isSpecial_const_iff (C : Type u) [Category.{v} C] :
    IsSpecial ((Functor.const SegalGamma).obj (Cat.of C)) ↔ Nonempty (C ≌ Discrete PUnit.{1}) := by
  constructor
  · intro h
    let F : C ⥤ (Fin 0 → C) := gammaSegal ((Functor.const SegalGamma).obj (Cat.of C)) 0
    have : F.IsEquivalence := h 0
    have : (Functor.star C).IsEquivalence :=
      { faithful := ⟨fun {x y f g} _ => F.map_injective (funext fun i => i.elim0)⟩
        full := ⟨fun {x y} f => ⟨F.preimage fun i => i.elim0, Subsingleton.elim _ _⟩⟩
        essSurj := ⟨fun y => ⟨F.objPreimage fun i => i.elim0, ⟨eqToIso (Subsingleton.elim _ _)⟩⟩⟩ }
    exact ⟨(Functor.star C).asEquivalence⟩
  · rintro ⟨e⟩ m
    have h : ∀ {x y : C} (f g : x ⟶ y), f = g := fun f g =>
      e.functor.map_injective (Subsingleton.elim _ _)
    let i : ∀ x y : C, x ≅ y := fun x y => e.functor.preimageIso (eqToIso (Subsingleton.elim _ _))
    exact
      { faithful := ⟨fun {x y f g} _ => h f g⟩
        full := ⟨fun {x y} f => ⟨(i x y).hom, funext fun j => h _ _⟩⟩
        essSurj := ⟨fun y => ⟨e.inverse.obj ⟨⟨⟩⟩, ⟨Pi.isoMk fun j => i _ _⟩⟩⟩ }

section Wedge

variable (P : SegalGamma ⥤ Cat.{v, u})

/-- The components of the Segal functor are those of the Segal map of `P`, as a functor from `Γ` to
a category with finite products. -/
theorem segalMap_π (m : ℕ) (i : Fin m) :
    ((Published2.GammaSpace.segalMap Cat.{v, u} m ≫ Limits.Pi.π _ i).app P).toFunctor =
      segalFunctor P m ⋙ Pi.eval _ i := by
  rw [Published2.GammaSpace.segalMap, Limits.Pi.lift_π]
  rfl

/-- The functor from `P⟨k + l⟩` to the product of `P⟨k⟩` and `P⟨l⟩` given by the two pointed maps
that collapse one of the members of the wedge of `⟨k⟩` and `⟨l⟩`. -/
abbrev wedgeFunctor (k l : ℕ) : gammaLevel P (k + l) ⥤ gammaLevel P k × gammaLevel P l :=
  (gammaPr P (SegalGamma.collapseLeft k l)).prod' (gammaPr P (SegalGamma.collapseRight k l))

/-- The tuples of length `k + l` as pairs of tuples. -/
def split (C : Type*) [Category* C] (k l : ℕ) :
    (Fin (k + l) → C) ⥤ (Fin k → C) × (Fin l → C) where
  obj x := (fun i => x (Fin.castAdd l i), fun i => x (Fin.natAdd k i))
  map f := Prod.mkHom (fun i => f (Fin.castAdd l i)) (fun i => f (Fin.natAdd k i))

instance (C : Type*) [Category* C] (k l : ℕ) : (split C k l).IsEquivalence where
  faithful := ⟨fun {x y f g} h => funext fun i => by
    induction i using Fin.addCases with
    | left i => exact congrFun (congrArg Prod.fst h) i
    | right i => exact congrFun (congrArg Prod.snd h) i⟩
  full := ⟨fun {x y} f => ⟨fun i => Fin.addCases (motive := fun i => x i ⟶ y i) f.1 f.2 i, by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change Fin.addCases (motive := fun i => x i ⟶ y i) f.1 f.2 (Fin.castAdd l i) = f.1 i
      exact Fin.addCases_left i
    · change Fin.addCases (motive := fun i => x i ⟶ y i) f.1 f.2 (Fin.natAdd k i) = f.2 i
      exact Fin.addCases_right i⟩⟩
  essSurj := ⟨fun X => ⟨Fin.append X.1 X.2, ⟨eqToIso (by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact Fin.append_left _ _ i
    · exact Fin.append_right _ _ i)⟩⟩⟩

/-- The Segal functor at a wedge. -/
theorem gammaSegal_split (k l : ℕ) : gammaSegal P (k + l) ⋙ split _ k l =
    wedgeFunctor P k l ⋙ (gammaSegal P k).prod (gammaSegal P l) := by
  have h₁ (i : Fin k) : gammaPr P (SegalGamma.segalMorphism (k + l) (Fin.castAdd l i)) =
      gammaPr P (SegalGamma.collapseLeft k l) ⋙ gammaPr P (SegalGamma.segalMorphism k i) :=
    SegalDiagram.pr_comp _ _ (SegalGamma.hom_ext fun j => by
      rw [SegalGamma.comp_toFun]
      obtain ⟨j, hj⟩ := j
      obtain ⟨i, hi⟩ := i
      by_cases h : j ≤ k
      · simp [SegalGamma.segalMorphism, SegalGamma.collapseLeft, h]
      · simp [SegalGamma.segalMorphism, SegalGamma.collapseLeft, h]
        omega)
  have h₂ (i : Fin l) : gammaPr P (SegalGamma.segalMorphism (k + l) (Fin.natAdd k i)) =
      gammaPr P (SegalGamma.collapseRight k l) ⋙ gammaPr P (SegalGamma.segalMorphism l i) :=
    SegalDiagram.pr_comp _ _ (SegalGamma.hom_ext fun j => by
      rw [SegalGamma.comp_toFun]
      obtain ⟨j, hj⟩ := j
      obtain ⟨i, hi⟩ := i
      by_cases h : k < j
      · simp [SegalGamma.segalMorphism, SegalGamma.collapseRight, h]
        congr 1
        simp
        omega
      · simp [SegalGamma.segalMorphism, SegalGamma.collapseRight, h]
        omega)
  exact congrArg₂ (fun a b => (Functor.pi' a).prod' (Functor.pi' b)) (funext h₁) (funext h₂)

/-- The product of two equivalences. -/
theorem isEquivalence_prod {A B C D : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] (F : A ⥤ B) (G : C ⥤ D) [F.IsEquivalence] [G.IsEquivalence] :
    (F.prod G).IsEquivalence :=
  (F.asEquivalence.prod G.asEquivalence).isEquivalence_functor

/-- The Segal functor at `⟨1⟩` is always an equivalence. -/
theorem isEquivalence_gammaSegal_one : (gammaSegal P 1).IsEquivalence := by
  have e (i : Fin 1) : gammaPr P (SegalGamma.segalMorphism 1 i) = 𝟭 _ := by
    have h : SegalGamma.segalMorphism 1 i = 𝟙 _ := SegalGamma.hom_ext (by revert i; decide)
    exact (congrArg (gammaPr P) h).trans (congrArg Cat.Hom.toFunctor (P.map_id _))
  rw [show gammaSegal P 1 = Functor.pi' fun _ => 𝟭 _ from congrArg Functor.pi' (funext e)]
  exact
    { faithful := ⟨fun h => congrFun h 0⟩
      full := ⟨fun f => ⟨f 0, funext fun i => by fin_cases i; rfl⟩⟩
      essSurj := ⟨fun x => ⟨x 0, ⟨eqToIso (funext fun i => by fin_cases i; rfl)⟩⟩⟩ }

variable {P} in
/-- The value of a special Γ-category at `⟨0⟩` is equivalent to the category with one morphism. -/
theorem nonempty_equivalence_zero (hP : IsSpecial P) :
    Nonempty (P.obj (0 : ℕ) ≌ Discrete PUnit.{1}) := by
  have : (Functor.star (gammaLevel P 0)).IsEquivalence :=
    { faithful := ⟨fun {x y f g} _ => SegalDiagram.zero_hom_ext hP f g⟩
      full := ⟨fun {x y} f => ⟨(SegalDiagram.zeroIso hP x y).hom, Subsingleton.elim _ _⟩⟩
      essSurj := ⟨fun y => ⟨SegalDiagram.lift hP Fin.elim0, ⟨eqToIso (Subsingleton.elim _ _)⟩⟩⟩ }
  exact ⟨(Functor.star (gammaLevel P 0)).asEquivalence⟩

/-- A Γ-category is special exactly when its value at every wedge of two finite pointed sets is
equivalent to the product of its values at the two sets, and its value at the one-point set is
equivalent to the category with one morphism. -/
theorem isSpecial_iff_wedge : IsSpecial P ↔
    (∀ k l : ℕ, (wedgeFunctor P k l).IsEquivalence) ∧
      Nonempty (P.obj (0 : ℕ) ≌ Discrete PUnit.{1}) := by
  constructor
  · refine fun h => ⟨fun k l => ?_, nonempty_equivalence_zero h⟩
    have h' : ∀ m, (gammaSegal P m).IsEquivalence := h
    have := isEquivalence_prod (gammaSegal P k) (gammaSegal P l)
    have : (wedgeFunctor P k l ⋙ (gammaSegal P k).prod (gammaSegal P l)).IsEquivalence := by
      rw [← gammaSegal_split]
      infer_instance
    exact Functor.isEquivalence_of_comp_right _ ((gammaSegal P k).prod (gammaSegal P l))
  · rintro ⟨h, ⟨e⟩⟩ m
    induction m with
    | zero => exact
      { faithful := ⟨fun _ => e.functor.map_injective (Subsingleton.elim _ _)⟩
        full := ⟨fun {S T} _ => ⟨e.functor.preimage (eqToHom (Subsingleton.elim _ _)),
          funext fun i => i.elim0⟩⟩
        essSurj := ⟨fun x => ⟨e.inverse.obj ⟨⟨⟩⟩, ⟨Pi.isoMk fun i => i.elim0⟩⟩⟩ }
    | succ m ih =>
      have := isEquivalence_gammaSegal_one P
      have := isEquivalence_prod (gammaSegal P m) (gammaSegal P 1)
      have := h m 1
      have : (gammaSegal P (m + 1) ⋙ split _ m 1).IsEquivalence := by
        rw [gammaSegal_split]
        infer_instance
      exact Functor.isEquivalence_of_comp_right _ (split _ m 1)

end Wedge

/-- In a special Γ-category, isomorphisms of the components of two objects over `⟨m⟩` come from one
isomorphism of the objects. -/
theorem existsUnique_iso {P : SegalGamma ⥤ Cat.{v, u}} (hP : IsSpecial P) {m : ℕ}
    (W W' : gammaLevel P m) (e : ∀ i, (segalFunctor P m).obj W i ≅ (segalFunctor P m).obj W' i) :
    ∃! f : W ≅ W', ∀ i, (segalFunctor P m).map f.hom i = (e i).hom := by
  have := hP m
  refine ⟨(gammaSegal P m).preimageIso (Pi.isoMk e), fun i => ?_, fun f hf => ?_⟩
  · exact congrFun ((gammaSegal P m).map_preimage (Pi.isoMk e).hom) i
  · exact Iso.ext ((gammaSegal P m).map_injective
      ((funext hf).trans ((gammaSegal P m).map_preimage (Pi.isoMk e).hom).symm))

end GammaCategorySanity

end Published3
