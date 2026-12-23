import Canon.Lemmas.Bicategory.Whitehead
import Canon.HigherCat.Gamma
import Canon.Lemmas.StatementNotions.HomotopyBicategory.Products
import Canon.StatementNotions.HomotopyBicategoryMap.Diagram
import Canon.StatementNotions.HomotopyBicategoryMap.Sanity

/-!
# Tests of the homotopy 2-categories of a diagram

The 1-morphisms between two points form the homotopy category of the space of arrows.  Weak
equivalences of the diagram go to equivalences of bicategories, and a symmetric monoidal n-fold
Segal space has a symmetric monoidal homotopy 2-category in Segal form. The nerves of a diagram of
categories give back the diagram, the double nerve of the natural numbers has 2-morphisms that are
not invertible, and their twofold bar construction has parallel 2-morphisms.
-/

namespace StatementNotions.HomotopyBicategoriesTests

universe u v w

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  CobordismLurie

section General

variable {n : ℕ}

/-- The objects are those of the spaces, and the maps of the diagram act on them. -/
theorem exists_equiv_obj {J : Type w} [Category.{v} J] (T : J ⥤ NUpleSimplicialSpace.{u} (n + 2))
    (hT : ∀ j, IsNFoldSegal (T.obj j)) :
    ∃ e : ∀ j, (homotopyBicategories T hT).obj j ≃ (T.obj j).Obj, ∀ {i j : J} (f : i ⟶ j) a,
      e j (((homotopyBicategories T hT).map f).obj a) = objMap (T.map f) (e i a) :=
  ⟨fun _ => ⟨HomotopyBicategory.obj, HomotopyBicategory.mk, fun _ => rfl, fun _ => rfl⟩,
    fun _ _ => rfl⟩

/-- The 1-morphisms between two points of a 2-fold Segal space form the homotopy category of its
space of arrows. -/
theorem exists_hom_equivalence_hoCat {J : Type w} [Category.{v} J]
    (T : J ⥤ NUpleSimplicialSpace.{u} 2) (hT : ∀ j, IsNFoldSegal (T.obj j)) :
    ∃ e : ∀ j, (homotopyBicategories (n := 0) T hT).obj j ≃ (T.obj j).Obj, ∀ j a b,
      Nonempty ((a ⟶ b) ≌ hoCat ((T.obj j).homSpace (e j a) (e j b))) :=
  ⟨fun _ => ⟨HomotopyBicategory.obj, HomotopyBicategory.mk, fun _ => rfl, fun _ => rfl⟩,
    fun j => HomotopyBicategory.Tests.nonempty_hom_equivalence_hoCat (hX := hT j)⟩

/-- A weak equivalence in the diagram goes to an equivalence of bicategories. -/
theorem isEquivalence_map {J : Type w} [Category.{v} J] (T : J ⥤ NUpleSimplicialSpace.{u} (n + 2))
    (hT : ∀ j, IsNFoldSegal (T.obj j)) {i j : J} (f : i ⟶ j)
    (hf : ∀ K, IsWeakEquivalence ((T.map f).app K)) :
    Pseudofunctor.IsEquivalence ((homotopyBicategories T hT).map f) := by
  refine Pseudofunctor.isEquivalence_of_essSurj_of_mapFunctor _ (fun b => ?_)
    (HomotopyBicategoryMapTests.isEquivalence_mapFunctor (hX := hT i) (hY := hT j) (T.map f) hf)
  obtain ⟨c, hc⟩ := (hf (op (zeroIndex (n + 2)))).bijective_mapπ₀.2 (SSet.π₀.mk b.obj)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  exact ⟨⟨x⟩, HomotopyBicategory.equivalent_of_π₀_mk_eq ((SSet.mapπ₀_mk _ _).symm.trans hc)⟩

/-- The homotopy 2-categories of a symmetric monoidal n-fold Segal space are a symmetric monoidal
2-category in Segal form: the 2-category at `⟨m⟩` is equivalent to the `m`-fold power of that at
`⟨1⟩`, by the Segal maps. -/
theorem segal {T : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} (hT : IsSymmetricMonoidal T)
    (m : ℕ) :
    (∀ b : Fin m → (homotopyBicategories T hT.1).obj (1 : ℕ),
      ∃ a : (homotopyBicategories T hT.1).obj m, ∀ β, Equivalent _
        (((homotopyBicategories T hT.1).map (SegalGamma.segalMorphism m β)).obj a) (b β)) ∧
      ∀ a b : (homotopyBicategories T hT.1).obj m, (Functor.pi' fun β : Fin m =>
        ((homotopyBicategories T hT.1).map
          (SegalGamma.segalMorphism m β)).mapFunctor a b).IsEquivalence :=
  ⟨exists_equivalent_obj (fun β => T.map (SegalGamma.segalMorphism m β)) (hT.2 m),
    isEquivalence_pi'_mapFunctor (fun β => T.map (SegalGamma.segalMorphism m β)) (hT.2 m)⟩

end General

section Nerves

open IsSegalDiagram.SpaceTests

/-- The homotopy 2-categories of the nerves of a diagram of categories are the diagram: the
1-morphisms are the morphisms, composed in the same order, the functors act on them, and only equal
ones are joined by 2-morphisms. -/
theorem nerves_recover_diagram {J : Type} [SmallCategory J] (C : J ⥤ Cat.{0, 0}) :
    ∃ (hT : ∀ j, IsNFoldSegal ((C ⋙ nerveFunctor ⋙ discreteSpace ⋙ extensionFunctor 1).obj j))
      (e : ∀ j, (homotopyBicategories (n := 0) _ hT).obj j ≃ C.obj j)
      (m : ∀ j (a b : (homotopyBicategories (n := 0) _ hT).obj j), (a ⟶ b) ≃ (e j a ⟶ e j b)),
      (∀ j a b c (f : a ⟶ b) (g : b ⟶ c), m j a c (f ≫ g) = m j a b f ≫ m j b c g) ∧
      (∀ {i j : J} (k : i ⟶ j) a b (f : a ⟶ b),
        m j _ _ (((homotopyBicategories (n := 0) _ hT).map k).map f) ≍
          (C.map k).toFunctor.map (m i a b f)) ∧
      ∀ j a b (f g : a ⟶ b), (f ⟶ g) → m j a b f = m j a b g := by
  let hT := fun j => isNFoldSegal_nerveTwo (C.obj j)
  let e (j : J) : HomotopyBicategory (n := 0) (nerveTwo (C.obj j)) (hT j) ≃ C.obj j :=
    { toFun a := nerveEquiv a.obj
      invFun x := ⟨nerveEquiv.symm x⟩
      left_inv a := congrArg HomotopyBicategory.mk (nerveEquiv.symm_apply_apply a.obj)
      right_inv x := nerveEquiv.apply_symm_apply x }
  have h (j : J) := (HomotopyBicategory.Tests.nerve_recovers_category (C.obj j)).2
  exact ⟨hT, e, fun j a b => Equiv.ofBijective _ (h j a b b).1, fun j a b c => (h j a b c).2.1,
    fun k a b f => heq_of_eq (HomotopyBicategoryMapTests.nerve_map (C.map k).toFunctor f),
    fun j a b => (h j a b b).2.2.2⟩

end Nerves

open HomotopyBicategory HomotopyBicategory.Tests in
/-- 2-morphisms need not be invertible: for the double nerve of the natural numbers the 1-morphisms
are the numbers, and there is a 2-morphism from one to another exactly if it is smaller. -/
theorem twoMorphisms_doubleNerve :
    ∃ (hT : ∀ j, IsNFoldSegal (((Functor.const (Discrete PUnit.{1})).obj
        (doubleNerveSpace (Multiplicative ℕ))).obj j))
      (a : (homotopyBicategories _ hT).obj ⟨⟨⟩⟩) (e : (a ⟶ a) → ℕ), Function.Surjective e ∧
        ∀ f g : a ⟶ a, Nonempty (f ⟶ g) ↔ e f ≤ e g := by
  let a : HomotopyBicategory (doubleNerveSpace (Multiplicative ℕ)) isNFoldSegal_doubleNerve_nat :=
    ⟨(OrderHom.const (Fin 1) (MonoidChain.ofList [] 0) :
      Fin 1 →o MonoidChain (Multiplicative ℕ) 0)⟩
  refine ⟨fun _ => isNFoldSegal_doubleNerve_nat, a,
    fun f => (nerveElement (M := Multiplicative ℕ) (Hom.arrow f)).toAdd, fun k => ?_,
    fun f g => (doubleNerve_twoMorphisms (Multiplicative ℕ) _ a a f g).1⟩
  obtain ⟨x, hx⟩ := exists_nerveElement_eq a.obj a.obj (Multiplicative.ofAdd k)
  exact ⟨homMk x, congrArg Multiplicative.toAdd hx⟩

/-- Parallel 2-morphisms may differ: for the twofold bar construction of the natural numbers some
1-morphism has two endomorphisms. -/
theorem exists_twoMorphisms_ne :
    ∃ hT : ∀ j, IsNFoldSegal (((Functor.const (Discrete PUnit.{1})).obj (bar 2 ℕ)).obj j),
      ∀ a : (homotopyBicategories (n := 0) _ hT).obj ⟨⟨⟩⟩, ∃ (f : a ⟶ a) (φ ψ : f ⟶ f), φ ≠ ψ :=
  ⟨fun _ => bar_isNFoldSegal ℕ, HomotopyBicategory.Tests.bar_exists_two_twoMorphisms⟩

end StatementNotions.HomotopyBicategoriesTests
