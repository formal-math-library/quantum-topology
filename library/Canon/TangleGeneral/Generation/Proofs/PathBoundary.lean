import Canon.TangleGeneral.Generation.Proofs.PathSlots
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The boundary of a cell relative to a part of its parameters

The boundary of a cell times parameters, with the cell over a part of them, is the pushout of
these two pieces along their meet.  For a path of parameters the part is the two ends, which do
not meet.

## Main definitions

* `TangleGeneral.Generation.relBoundarySide`, `relBoundaryTop`: the two pieces.
* `TangleGeneral.Generation.pathEnds S`: the two ends of the paths in `S`.

## Main results

* `TangleGeneral.Generation.isPushout_relBoundary`: the boundary is the pushout of its pieces.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open TangleGeneral.Local (Diagram Sub)

noncomputable section

namespace TangleGeneral.Generation

variable {N : ℕ} (a : Fin N → SimplexCategory) {T : SSet.{0}} (T₀ : T.Subcomplex)

variable {T₀} in
/-- More parameters make a larger relative boundary. -/
theorem relBoundary_mono {T₁ : T.Subcomplex} (h : T₀ ≤ T₁) :
    relBoundary a T₀ ≤ relBoundary a T₁ :=
  fun _ _ _ hz ↦ hz.imp_right (h _ ·)

/-- The boundary of a cell over a part of the parameters, in that over all of them. -/
abbrev boundaryPartι :
    HigherCat.representableBoundary.{0} a ⋙ tensorRight (T₀ : SSet.{0}) ⟶
      HigherCat.representableBoundary.{0} a ⋙ tensorRight T :=
  Functor.whiskerLeft _ ((curriedTensor SSet.{0}).flip.map T₀.ι)

/-- The boundary over all parameters, in the relative boundary. -/
def relBoundarySide :
    HigherCat.representableBoundary.{0} a ⋙ tensorRight T ⟶ (relBoundary a T₀).toDiagram :=
  Sub.lift (Functor.whiskerRight (HigherCat.representableBoundaryι a) (tensorRight T)) _
    fun z ↦ Or.inl z.1.2

/-- The cell over the part of the parameters, in the relative boundary. -/
def relBoundaryTop :
    HigherCat.representable.{0} a ⋙ tensorRight (T₀ : SSet.{0}) ⟶ (relBoundary a T₀).toDiagram :=
  Sub.lift (Functor.whiskerLeft _ ((curriedTensor SSet.{0}).flip.map T₀.ι)) _
    fun z ↦ Or.inr z.2.2

/-- **The relative boundary is a pushout** of the boundary over all parameters and the cell over
the part, along the boundary over the part. -/
theorem isPushout_relBoundary :
    IsPushout (boundaryPartι a T₀)
      (Functor.whiskerRight (HigherCat.representableBoundaryι a) (tensorRight (T₀ : SSet.{0})))
      (relBoundarySide a T₀) (relBoundaryTop a T₀) := by
  refine Sub.isPushout_of_app rfl fun K l ↦ ?_
  have : Mono (((relBoundarySide a T₀).app K).app l) := (mono_iff_injective _).2 fun x y e ↦
    Prod.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) e :)) (congrArg (fun z ↦ z.1.2) e :)
  refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ fun y y' _ _ e ↦ ?_
  · refine (Types.isPullback_iff _ _ _ _).2 ⟨rfl, fun x x' e ↦ ?_, fun x y e ↦ ?_⟩
    · exact Prod.ext (congrArg (fun z ↦ z.1) e.1 :) (congrArg (fun z ↦ z.2) e.2 :)
    · have e₁ : x.1.1 = y.1 := congrArg (fun z ↦ z.1.1) e
      have e₂ : x.2 = y.2.1 := congrArg (fun z ↦ z.1.2) e
      exact ⟨(x.1, y.2), Prod.ext rfl e₂.symm, Prod.ext e₁ rfl⟩
  · refine Set.eq_univ_of_forall fun z ↦ ?_
    rcases z.2 with h | h
    · exact Or.inl ⟨(⟨z.1.1, h⟩, z.1.2), rfl⟩
    · exact Or.inr ⟨(z.1.1, ⟨z.1.2, h⟩), rfl⟩
  · exact Prod.ext (congrArg (fun z ↦ z.1.1) e :)
      (Subtype.ext (congrArg (fun z ↦ z.1.2) e :))

section Ends

variable (S : SSet.{0})

/-- The two ends of the paths in a space of parameters. -/
def pathEnds : (S ⊗ Δ[1]).Subcomplex :=
  Subfunctor.range (SSet.ι₀ : S ⟶ S ⊗ Δ[1]) ⊔ Subfunctor.range (SSet.ι₁ : S ⟶ S ⊗ Δ[1])

/-- The first end. -/
def pathEndZero : S ⟶ (pathEnds S : SSet.{0}) :=
  SSet.Subcomplex.lift SSet.ι₀ le_sup_left

/-- The last end. -/
def pathEndOne : S ⟶ (pathEnds S : SSet.{0}) :=
  SSet.Subcomplex.lift SSet.ι₁ le_sup_right

variable {S}

/-- The two ends of the paths do not meet. -/
theorem ι₀_app_ne_ι₁_app {l : SimplexCategoryᵒᵖ} (x y : S.obj l) :
    (SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app l x ≠ (SSet.ι₁ : S ⟶ S ⊗ Δ[1]).app l y := by
  induction l using Opposite.rec with
  | op n =>
    induction n using SimplexCategory.rec with
    | mk m =>
      intro e
      have h := congrArg (fun z ↦ (z.2 : Δ[1] _⦋m⦌) 0) e
      exact Fin.zero_ne_one
        ((SSet.ι₀_app_snd_apply x 0).symm.trans (h.trans (SSet.ι₁_app_snd_apply y 0)))

/-- A simplex of the ends is at the first or at the last one. -/
theorem pathEnd_cases {l : SimplexCategoryᵒᵖ} (z : (pathEnds S : SSet.{0}).obj l) :
    (∃ x, (pathEndZero S).app l x = z) ∨ ∃ x, (pathEndOne S).app l x = z :=
  z.2.imp (fun ⟨x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩) fun ⟨x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩

/-- The boundary at one end, in the boundary over all paths. -/
abbrev boundaryEnd (e : S ⟶ S ⊗ Δ[1]) :
    HigherCat.representableBoundary.{0} a ⋙ tensorRight S ⟶
      HigherCat.representableBoundary.{0} a ⋙ tensorRight (S ⊗ Δ[1]) :=
  Functor.whiskerLeft _ ((curriedTensor SSet.{0}).flip.map e)

end Ends

end TangleGeneral.Generation
