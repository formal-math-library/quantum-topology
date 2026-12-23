import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.CoreNerve
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.Isofibration

/-!
# The classifying diagram of a product of categories

The nerve of the groupoid of chains in a product of categories is, up to weak equivalence, the
product of the nerves, and the one of a category equivalent to a point is contractible.
-/

universe w

open CategoryTheory Simplicial Opposite Limits

namespace BraidedDualizability.BrTensModel.Universe

open Canon

/-- Chains in a product and families of chains, on cores. -/
abbrev coreChainsPi {J : Type} (B : J → Type w) [∀ j, Category.{w} (B j)] (n : ℕ) :
    Core (ComposableArrows (∀ j, B j) n) ⥤ ∀ j, Core (ComposableArrows (B j) n) :=
  Functor.pi' fun j ↦ ((Pi.eval B j).mapComposableArrows n).core

/-- Chains in a product of categories are families of chains. -/
theorem isEquivalence_coreChainsPi {J : Type} (B : J → Type w) [∀ j, Category.{w} (B j)] (n : ℕ) :
    (coreChainsPi B n).IsEquivalence where
  faithful := ⟨fun h ↦ Core.hom_ext (NatTrans.ext (funext fun i ↦ funext fun j ↦
    NatTrans.congr_app (congrArg (fun t ↦ t.iso.hom) (congrFun h j)) i))⟩
  full := ⟨fun u ↦ ⟨⟨NatIso.ofComponents (fun i ↦ Pi.isoMk fun j ↦ (u j).iso.app i)
    (fun f ↦ funext fun j ↦ (u j).iso.hom.naturality f)⟩,
    funext fun _ ↦ Core.hom_ext (NatTrans.ext rfl)⟩⟩
  essSurj := ⟨fun y ↦ ⟨⟨Functor.pi' fun j ↦ (y j).of⟩, ⟨eqToIso (funext fun j ↦
    congrArg Core.mk (Functor.pi'_eval _ j))⟩⟩⟩

/-- The nerve of the groupoid of chains in a product is the product of the nerves. -/
theorem isWeakEquivalence_coreNerve_pi {J : Type} (A : J → Cat.{w, w}) (c : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (Pi.lift fun j ↦ coreNerve.{w}.map (X := (Cat.of (∀ j, A j), c)) (Y :=
        (A j, c))
      ((Pi.eval (fun j ↦ (A j : Type w)) j).toCatHom, 𝟙 c)) := by
  let B := fun j ↦ (A j : Type w)
  let C := fun j ↦ Core (ComposableArrows (B j) c.unop.len)
  have := isEquivalence_coreChainsPi B c.unop.len
  have key : ∀ f : ∀ j, nerve (Core (ComposableArrows (∀ j, B j) c.unop.len)) ⟶ nerve (C j),
      (∀ j, nerveMap (coreChainsPi B c.unop.len) ≫ nerveMap (Pi.eval C j) = f j) →
        IsWeakEquivalence (Pi.lift f) := fun f hf ↦ by
    have hi : IsIso (Pi.lift fun j ↦ (nerveMap (Pi.eval C j) : nerve (∀ j, C j) ⟶ nerve (C j))) :=
      isIso_nervePi C
    rw [show Pi.lift f = nerveMap (coreChainsPi B c.unop.len) ≫
        Pi.lift fun j ↦ (nerveMap (Pi.eval C j) : nerve (∀ j, C j) ⟶ nerve (C j)) from
      Pi.hom_ext _ _ fun j ↦ by rw [Category.assoc, Pi.lift_π, Pi.lift_π, hf]]
    exact (isWeakEquivalence_nerveMap _).comp (@IsWeakEquivalence.of_isIso _ _ _ hi)
  exact key _ fun j ↦ congrArg nerveMap (Functor.pi'_eval _ j)

/-- In a category with exactly one morphism between any two objects the classifying diagram is
contractible. -/
theorem isWeakEquivalence_terminal_coreNerve (A : Cat.{w, w}) [Nonempty A] [Quiver.IsThin A]
    (h : ∀ x y : A, Nonempty (x ⟶ y)) (c : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (terminal.from (coreNerve.{w}.obj (A, c))) := by
  let D := Discrete PUnit.{w + 1}
  let F : Core (ComposableArrows A c.unop.len) ⥤ D := (Functor.const _).obj ⟨⟨⟩⟩
  have iso : ∀ x y : Core (ComposableArrows A c.unop.len), Nonempty (x ≅ y) := fun x y ↦
    ⟨Core.isoMk (NatIso.ofComponents (fun i ↦ ⟨(h _ _).some, (h _ _).some,
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩) fun _ ↦ Subsingleton.elim _ _)⟩
  have : F.IsEquivalence :=
    { faithful := ⟨fun _ ↦ Core.hom_ext (NatTrans.ext (funext fun _ ↦
        Subsingleton.elim _ _))⟩
      full := ⟨fun {x y} u ↦ ⟨(iso x y).some.hom, Subsingleton.elim _ _⟩⟩
      essSurj := ⟨fun _ ↦ ⟨⟨(Functor.const _).obj (Classical.arbitrary A)⟩,
        ⟨eqToIso (Subsingleton.elim _ _)⟩⟩⟩ }
  have point : ∀ l, Subsingleton ((nerve D).obj l) := fun l ↦
    ⟨fun s t ↦ CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim _ _) fun _ _ _ ↦
      Subsingleton.elim _ _⟩
  let t : IsTerminal (nerve D) := IsTerminal.ofUniqueHom
    (fun X ↦ { app := fun l ↦ ↾fun _ ↦ (Functor.const _).obj ⟨⟨⟩⟩ })
    (fun X f ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (point l).allEq _ _)
  have : IsIso (terminal.from (nerve D)) := by
    rw [Subsingleton.elim (terminal.from (nerve D)) (t.uniqueUpToIso terminalIsTerminal).hom]
    infer_instance
  have := (isWeakEquivalence_nerveMap F).comp (IsWeakEquivalence.of_isIso (terminal.from (nerve D)))
  rwa [terminal.comp_from] at this

end BraidedDualizability.BrTensModel.Universe
