import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.PreorderExhaustion
import Canon.TangleGeneral.Excision.Proofs.Stage.LocalInParameter

/-!
# The simplices lying in a subdiagram near each parameter

The base of a tower of cutting stages: with a subdiagram kept by pullbacks, the simplices whose
small pullbacks lie in it.  By the theorem of small simplices the subdiagram includes in them by
a weak equivalence at each index.  So for a subdiagram which is a union over an open cover, such
as the members which lie in one of the open sets, one may start from the members which do so near
each parameter.

## Main definitions

* `TangleGeneral.Local.locallyIn Y pl hnat`: the simplices lying in `Y` near each parameter.

## Main results

* `TangleGeneral.Local.isLocal_le_locallyIn`: `Y` includes locally in them.
-/

open CategoryTheory Simplicial Opposite Set
open Canon (TopologicalSimplex)
open Canon.MultiSimplicialSpace (isIso_of_bijective)

noncomputable section

namespace TangleGeneral.Local

variable {N : ℕ} {X : Diagram N} (Y : Sub X) (pl : ∀ d : Index N, Pullbacks (X.obj d))
  (hnat : ∀ {d d' : Index N} (f : d ⟶ d') {a b : ℕ}
    (u : C(TopologicalSimplex a, TopologicalSimplex b)) (σ : (X.obj d) _⦋b⦌),
    (X.map f).app (op ⦋a⦌) ((pl d).pull u σ) = (pl d').pull u ((X.map f).app (op ⦋b⦌) σ))

/-- The simplices which lie in `Y` near each parameter. -/
def locallyIn : Sub X :=
  locallyMarked (subMarking (P := PUnit.{1}) Y) pl hnat

/-- A simplex lies in `Y` near each parameter when each parameter has a neighbourhood the
pullbacks into which lie in `Y`. -/
theorem mem_locallyIn_iff {d : Index N} {l : ℕ} (σ : (X.obj d) _⦋l⦌) :
    (locallyIn Y pl hnat).Mem σ ↔ ∀ x : TopologicalSimplex l, ∃ O : Set (TopologicalSimplex l),
      IsOpen O ∧ x ∈ O ∧ ∀ {m : ℕ} (u : C(TopologicalSimplex m, TopologicalSimplex l)),
        range u ⊆ O → Y.Mem ((pl d).pull u σ) :=
  ⟨fun h x ↦ let ⟨_, O, hO, hx, hY⟩ := h x; ⟨O, hO, hx, hY⟩,
    fun h x ↦ let ⟨O, hO, hx, hY⟩ := h x; ⟨⟨⟩, O, hO, hx, hY⟩⟩

variable (hpull : ∀ {d : Index N} {m n : ℕ}
  (u : C(TopologicalSimplex m, TopologicalSimplex n)) {σ : (X.obj d) _⦋n⦌},
  Y.Mem σ → Y.Mem ((pl d).pull u σ))

include hpull in
/-- The simplices of `Y` lie in `Y` near each parameter. -/
theorem le_locallyIn : Y ≤ locallyIn Y pl hnat :=
  fun _ _ _ h ↦ le_locallyMarked (subMarking (P := PUnit.{1}) Y) pl hnat (fun u _ _ h ↦ hpull u h)
    (S := ⟨⟩) h

/-- The simplices of `Y` with the only chains of marks in a type of one mark. -/
def onlyMarkMap : Y.toDiagram ⟶ X ⋙ MonoidalCategory.tensorLeft (nerve PUnit.{1}) where
  app _ :=
    { app := fun L ↦ ↾fun z ↦
        (((Functor.const _).obj ⟨⟩ : ComposableArrows PUnit.{1} L.unop.len), z.1)
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

/-- The simplices of `Y` with the only mark, as simplices with chains of valid marks. -/
def toOnlyMark : Y.toDiagram ⟶ markDiagram (subMarking (P := PUnit.{1}) Y) :=
  Sub.lift (onlyMarkMap Y) _ fun z _ ↦ z.2

/-- A subdiagram is the diagram of its simplices with the only mark. -/
theorem isIso_toOnlyMark : IsIso (toOnlyMark Y) :=
  isIso_of_bijective _ fun _ _ ↦
    ⟨fun _ _ e ↦ Subtype.ext (congrArg (fun z ↦ z.1.2) e :),
      fun z ↦ ⟨⟨z.1.2, z.2 0⟩, Subtype.ext (Prod.ext
        (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _) rfl)⟩⟩

include hpull in
/-- **Small simplices.** `Y` includes locally in the simplices lying in it near each parameter. -/
theorem isLocal_le_locallyIn : IsLocal (Sub.homOfLE (le_locallyIn Y pl hnat hpull)) := by
  have := isIso_toOnlyMark Y
  have e : Sub.homOfLE (le_locallyIn Y pl hnat hpull) =
      toOnlyMark Y ≫ markToLocally (subMarking (P := PUnit.{1}) Y) pl hnat
        (fun u _ _ h ↦ hpull u h) := rfl
  rw [e]
  refine (isLocal_of_isIso _).comp (isLocal_of_levelwise fun d ↦
    isWeakEquivalence_markToLocally _ pl hnat (fun u _ _ h ↦ hpull u h) (fun σ S hS ↦ ?_) d)
  refine Canon.isContractible_nerve_of_exhaustion (S := fun _ ↦ univ) monotone_const
    (fun _ ↦ ⟨0, trivial⟩) (p₀ := ⟨S, hS⟩) trivial fun k ↦ ?_
  refine Relation.EqvGen.rel _ _ ⟨{ app := fun x ↦ homOfLE ?_ }⟩
  exact le_of_eq (Subtype.ext (Subtype.ext (Subsingleton.elim _ _)))

variable (T : Trimming X)

/-- Lying in `Y` near each parameter is decided near each parameter. -/
theorem isLocalInParameter_locallyIn :
    T.IsLocalInParameter (locallyIn Y T.pullbacks T.map_pull) :=
  isLocalInParameter_locallyMarked _ T

end TangleGeneral.Local
