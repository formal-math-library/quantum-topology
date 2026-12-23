import Canon.CobordismLow.Structured.Proofs.Stage.Deformations
import Canon.TangleGeneral.Local.Proofs.Closure

/-!
# Subdiagrams into which all simplices deform

Let each space of a diagram have pullbacks of its simplices along continuous maps of parameters.
A subdiagram decided at single parameters has Kan levels, and if each simplex with boundary in it
deforms into it relative to the boundary, its inclusion is a weak equivalence at each index, so it
is local.  The criterion is that of `CobordismLow.Local` for indexed diagrams, read in a constant
diagram.

## Main definitions

* `TangleGeneral.Local.Pullbacks`: pullbacks of the simplices of one space.
* `TangleGeneral.Local.Pullbacks.Deforms`: deformations relative to the boundary.

## Main results

* `TangleGeneral.Local.Pullbacks.kanComplex_of_pointwise`
* `TangleGeneral.Local.Pullbacks.isWeakEquivalence_ι_of_deformations`
* `TangleGeneral.Local.Sub.isLocal_ι_of_deformations`
-/

open CategoryTheory Simplicial Opposite
open scoped unitInterval

noncomputable section

namespace TangleGeneral.Local

/-- Pullbacks of the simplices of a space along continuous maps of parameters, which extend its
simplicial maps. -/
structure Pullbacks (X : SSet.{0}) where
  /-- The pullback. -/
  pull : ∀ {a b : ℕ}, C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex b) →
    X _⦋b⦌ → X _⦋a⦌
  /-- Along a simplicial map it is that map. -/
  pull_map : ∀ {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋b⦌) (x : X _⦋b⦌),
    pull (Canon.TopologicalSimplex.map α) x = X.map α.op x
  /-- Pullbacks compose. -/
  pull_pull : ∀ {a b c : ℕ} (v : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex b))
    (u : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex c)) (x : X _⦋c⦌),
    pull v (pull u x) = pull (u.comp v) x

variable {X : SSet.{0}}

/-- Pullbacks on a space as pullbacks on the constant diagram at it. -/
private abbrev Pullbacks.constant (P : Pullbacks X) :
    CobordismLow.Local.Pullbacks ((Functor.const (CobordismLow.Local.Index 0)).obj X) where
  pull := P.pull
  pull_map := P.pull_map
  pull_pull := P.pull_pull
  map_pull _ _ _ _ _ := rfl

/-- A subcomplex as a subdiagram of the constant diagram. -/
private abbrev constantSub (A : X.Subcomplex) :
    CobordismLow.Local.Sub ((Functor.const (CobordismLow.Local.Index 0)).obj X) where
  set _ := A
  map_mem _ _ _ h := h

/-- **A deformation of a simplex into a subcomplex relative to its boundary**: pullbacks along
maps into the interval times the simplex which start at those of the simplex and lie in the
subcomplex at the end and over the boundary. -/
def Pullbacks.Deforms (P : Pullbacks X) (A : X.Subcomplex) {l : ℕ} (x : X _⦋l⦌) : Prop :=
  ∃ Φ : ∀ {a : ℕ}, C(Canon.TopologicalSimplex a, I × Canon.TopologicalSimplex l) → X _⦋a⦌,
    (∀ {a a' : ℕ} (α : ⦋a⦌ ⟶ ⦋a'⦌) (w : C(Canon.TopologicalSimplex a',
        I × Canon.TopologicalSimplex l)),
      X.map α.op (Φ w) = Φ (w.comp (Canon.TopologicalSimplex.map α))) ∧
    (∀ {a : ℕ} (u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex l)),
      Φ ((ContinuousMap.const _ (0 : I)).prodMk u) = P.pull u x) ∧
    ∀ {a : ℕ} (w : C(Canon.TopologicalSimplex a, I × Canon.TopologicalSimplex l)),
      (∀ s, (w s).1 = 1 ∨ ∃ j, (w s).2.1 j = 0) → Φ w ∈ A.obj (op ⦋a⦌)

/-- A subcomplex decided at single parameters of a Kan complex is a Kan complex. -/
theorem Pullbacks.kanComplex_of_pointwise (P : Pullbacks X) (A : X.Subcomplex)
    [SSet.KanComplex X]
    (hA : ∀ {l : ℕ} (x : X _⦋l⦌), x ∈ A.obj (op ⦋l⦌) ↔ ∀ s : Canon.TopologicalSimplex l,
      P.pull (ContinuousMap.const (Canon.TopologicalSimplex 0) s) x ∈ A.obj (op ⦋0⦌)) :
    SSet.KanComplex (A : SSet.{0}) :=
  have : SSet.KanComplex (((Functor.const (CobordismLow.Local.Index 0)).obj X).obj
      (CobordismLow.Local.Index.mk 0 fun i ↦ i.elim0)) := ‹_›
  P.constant.kanComplex_of_pointwise (constantSub A)
    (d := CobordismLow.Local.Index.mk 0 fun i ↦ i.elim0) hA

/-- **The criterion**: a subcomplex with a Kan complex into which every simplex with boundary
there deforms relative to the boundary includes by a weak equivalence. -/
theorem Pullbacks.isWeakEquivalence_ι_of_deformations (P : Pullbacks X) (A : X.Subcomplex)
    [SSet.KanComplex X] [SSet.KanComplex (A : SSet.{0})]
    (h : ∀ {l : ℕ} (x : X _⦋l⦌),
      (∀ {a : ℕ} (α : ⦋a⦌ ⟶ ⦋l⦌), ¬ Function.Surjective α.toOrderHom →
        X.map α.op x ∈ A.obj (op ⦋a⦌)) → P.Deforms A x) :
    Canon.IsWeakEquivalence A.ι :=
  have : SSet.KanComplex (((Functor.const (CobordismLow.Local.Index 0)).obj X).obj
      (CobordismLow.Local.Index.mk 0 fun i ↦ i.elim0)) := ‹_›
  have : SSet.KanComplex ((constantSub A).set
      (CobordismLow.Local.Index.mk 0 fun i ↦ i.elim0) : SSet.{0}) := ‹SSet.KanComplex (A : SSet)›
  (HigherCat.Bridge.isWeakEquivalence_iff A.ι).2 <|
    P.constant.isWeakEquivalence_ι_of_deformations (constantSub A)
      (d := CobordismLow.Local.Index.mk 0 fun i ↦ i.elim0) h

/-- **The criterion for a subdiagram**: if it is decided at single parameters and every simplex
with boundary in it deforms into it, its inclusion is local. -/
theorem Sub.isLocal_ι_of_deformations {N : ℕ} {F : Diagram N} (A : Sub F)
    (P : ∀ K, Pullbacks (F.obj K)) (hF : ∀ K, SSet.KanComplex (F.obj K))
    (hA : ∀ {K} {l : ℕ} (x : (F.obj K) _⦋l⦌), A.Mem x ↔ ∀ s : Canon.TopologicalSimplex l,
      A.Mem ((P K).pull (ContinuousMap.const (Canon.TopologicalSimplex 0) s) x))
    (h : ∀ {K} {l : ℕ} (x : (F.obj K) _⦋l⦌),
      (∀ {a : ℕ} (α : ⦋a⦌ ⟶ ⦋l⦌), ¬ Function.Surjective α.toOrderHom →
        A.Mem ((F.obj K).map α.op x)) → (P K).Deforms (A.set K) x) :
    IsLocal A.ι :=
  isLocal_of_levelwise fun K ↦ by
    have := hF K
    have := (P K).kanComplex_of_pointwise (A.set K) hA
    exact (P K).isWeakEquivalence_ι_of_deformations (A.set K) h

end TangleGeneral.Local
