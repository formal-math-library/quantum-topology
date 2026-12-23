/-
The 2-morphisms that isomorphisms of 1-cells of a dicategory object give.
-/
import Canon.Lemmas.StatementNotions.Dicategory.CellClasses
import Canon.StatementNotions.Dicategory.Whiskers

/-!
# Companions in a dicategory object

An isomorphism of 1-cells of a dicategory object that is the identity on sources and targets gives
a 2-morphism, unique up to isomorphism. So the associator of composition, which is an isomorphism
of 1-cells, is also a 2-morphism.

## Main definitions

* `StatementNotions.HomBicategory.Tight`: the isomorphisms of 1-cells over identities.
* `StatementNotions.HomBicategory.Companionship φ f`: the ways in which `f` is a companion of `φ`.
* `StatementNotions.HomBicategory.Tight.companion`: the 2-morphism that an isomorphism of 1-cells
  gives.
* `StatementNotions.HomBicategory.assocOne`: the associator of composition as a 2-morphism.
-/

universe u v

noncomputable section

open CategoryTheory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomBicategory

open CellClasses

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c d : ZeroCell C}
  {D E D' E' : HomBicategory C a b}

/-- The morphism `p` of 2-cells is `φ` on sources and `ψ` on targets. -/
def IsOver {f : D ⟶ E} {f' : D' ⟶ E'} (φ : D.1 ⟶ D'.1) (ψ : E.1 ⟶ E'.1) (p : f.1 ⟶ f'.1) : Prop :=
  IsEqUpTo (C.s₁.toFunctor.map p) φ ∧ IsEqUpTo (C.t₁.toFunctor.map p) ψ

variable (D E) in
/-- The isomorphisms of 1-cells from `D` to `E` over identities. -/
def Tight : Type v :=
  {φ : D.1 ≅ E.1 // IsEqToHom (C.s₀.toFunctor.map φ.hom) ∧ IsEqToHom (C.t₀.toFunctor.map φ.hom)}

/-- The ways in which a 2-morphism `f` is a companion of an isomorphism `φ` of 1-cells: the
isomorphisms of 2-cells from an identity to `f` over an identity and `φ`. -/
def Companionship (φ : Tight D E) (f : D ⟶ E) : Type v :=
  {p : (𝟙 D : D ⟶ D).1 ≅ f.1 // IsOver (𝟙 D.1) φ.1.hom p.hom}

/-- An isomorphism of 1-cells over identities has a companion. -/
instance (φ : Tight D E) : Nonempty (Σ f : D ⟶ E, Companionship φ f) :=
  (exists_isCompanion φ.1 φ.2.1 φ.2.2).elim fun f w =>
    w.elim fun p h => ⟨⟨f, w.source_eq, w.target_eq⟩, p, h⟩

/-- A companion of an isomorphism of 1-cells. Any two are isomorphic. -/
def Tight.chosen (φ : Tight D E) : Σ f : D ⟶ E, Companionship φ f :=
  Classical.arbitrary _

/-- The 2-morphism that an isomorphism of 1-cells over identities gives. -/
abbrev Tight.companion (φ : Tight D E) : D ⟶ E := φ.chosen.1

/-- The 2-morphism that an isomorphism `φ` of 1-cells gives. -/
def companion (φ : D.1 ≅ E.1) (hs : IsEqToHom (C.s₀.toFunctor.map φ.hom))
    (ht : IsEqToHom (C.t₀.toFunctor.map φ.hom)) : D ⟶ E :=
  Tight.companion ⟨φ, hs, ht⟩

/-- Consecutive 1-morphisms are composable. -/
theorem composable (D : HomBicategory C a b) (F : HomBicategory C b c) :
    C.tgt₀ D.1 = C.src₀ F.1 :=
  D.2.2.trans F.2.1.symm

/-- The associator of composition, as an isomorphism of 1-cells over identities. -/
def assocTight (D : HomBicategory C a b) (F : HomBicategory C b c) (G : HomBicategory C c d) :
    Tight (hcomp (hcomp D F) G) (hcomp D (hcomp F G)) :=
  ⟨C.hassoc D.1 F.1 G.1 (composable D F) (composable F G), C.hassoc_source .., C.hassoc_target ..⟩

/-- The associator of composition of 1-morphisms, as a 2-morphism. -/
def assocOne (D : HomBicategory C a b) (F : HomBicategory C b c) (G : HomBicategory C c d) :
    hcomp (hcomp D F) G ⟶ hcomp D (hcomp F G) :=
  (assocTight D F G).companion

end StatementNotions.HomBicategory
