import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Invariance
import Canon.TangleGeneral.Generation.Proofs.PathBoundary
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# The ends of a moving cell

A cell times parameters moving along an interval has the boundary throughout and the last
position.  These include in the whole by a local map, and adding the first position is a cobase
change of the boundary of the cell.

## Main definitions

* `TangleGeneral.Higher.lastEnd S`: the last end of the paths in `S`.
* `TangleGeneral.Higher.movingStart`: a cell at the first position, among both ends.

## Main results

* `TangleGeneral.Higher.isLocal_relBoundary_lastEnd`: the boundary with the last position.
* `TangleGeneral.Higher.isPushout_movingStart`: both ends from the last one.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open TangleGeneral.Local (Diagram IsLocal Sub isLocal_of_levelwise)
open TangleGeneral.Generation (relBoundary relBoundary_mono relBoundarySide relBoundaryTop
  boundaryPartι boundaryEnd pathEnds IsOnBoundary isPushout_relBoundary ι₀_app_ne_ι₁_app)

noncomputable section

namespace TangleGeneral.Higher

/-- The last end of the paths in a space of parameters. -/
abbrev lastEnd (S : SSet.{0}) : (S ⊗ Δ[1]).Subcomplex :=
  Subfunctor.range (SSet.ι₁ : S ⟶ S ⊗ Δ[1])

variable {N : ℕ} (a : Fin N → SimplexCategory) {S : SSet.{0}}

/-- The last end is a weak equivalence, with any further coordinates. -/
theorem isWeakEquivalence_whiskerLeft_lastEnd (X : SSet.{0}) :
    Canon.IsWeakEquivalence (X ◁ (lastEnd S).ι) := by
  have : Mono (SSet.ι₁ : S ⟶ S ⊗ Δ[1]) :=
    mono_of_mono_fac (show SSet.ι₁ ≫ CartesianMonoidalCategory.fst S Δ[1] = 𝟙 S from rfl)
  have : IsIso (SSet.Subcomplex.toRange (SSet.ι₁ : S ⟶ S ⊗ Δ[1])) := inferInstance
  have : IsIso (X ◁ SSet.Subcomplex.toRange (SSet.ι₁ : S ⟶ S ⊗ Δ[1])) := inferInstance
  refine (Canon.IsWeakEquivalence.comp_iff_right
    (Canon.IsWeakEquivalence.of_isIso (X ◁ SSet.Subcomplex.toRange (SSet.ι₁ : S ⟶ _)))).1 ?_
  rw [show X ◁ SSet.Subcomplex.toRange (SSet.ι₁ : S ⟶ _) ≫ X ◁ (lastEnd S).ι =
    (SSet.ι₁ : X ⊗ S ⟶ (X ⊗ S) ⊗ Δ[1]) ≫ (α_ X S Δ[1]).hom from rfl]
  exact (Canon.isWeakEquivalence_ι (X ⊗ S)).2.comp (.of_isIso _)

/-- **The boundary with the last position** includes locally in the moving cell. -/
theorem isLocal_relBoundary_lastEnd : IsLocal (relBoundary a (lastEnd S)).ι := by
  have hl : ∀ X : Diagram N,
      IsLocal (Functor.whiskerLeft X ((curriedTensor SSet.{0}).flip.map (lastEnd S).ι)) :=
    fun X ↦ isLocal_of_levelwise fun K ↦ isWeakEquivalence_whiskerLeft_lastEnd (X.obj K)
  have : Mono (boundaryPartι a (lastEnd S)) :=
    (NatTrans.mono_iff_mono_app _).2 fun K ↦ (NatTrans.mono_iff_mono_app _).2 fun l ↦
      (mono_iff_injective _).2 fun x y e ↦
        Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  exact ((hl _).of_isPushout (isPushout_relBoundary a (lastEnd S)).flip).of_comp_left (hl _)

/-- The cell at one end of the paths. -/
abbrev cellPathEnd (e : S ⟶ S ⊗ Δ[1]) :
    HigherCat.representable.{0} a ⋙ tensorRight S ⟶
      HigherCat.representable.{0} a ⋙ tensorRight (S ⊗ Δ[1]) :=
  Functor.whiskerLeft _ ((curriedTensor SSet.{0}).flip.map e)

/-- The cell at the first position, in the boundary with both ends. -/
def movingStart :
    HigherCat.representable.{0} a ⋙ tensorRight S ⟶ (relBoundary a (pathEnds S)).toDiagram :=
  Sub.lift (cellPathEnd a SSet.ι₀) _ fun z ↦ Or.inr (Or.inl ⟨z.2, rfl⟩)

/-- **Both ends** are the boundary with the last one and the cell at the first, glued along the
boundary at the first. -/
theorem isPushout_movingStart :
    IsPushout (boundaryEnd a SSet.ι₀ ≫ relBoundarySide a (lastEnd S))
      (Functor.whiskerRight (HigherCat.representableBoundaryι.{0} a) (tensorRight S))
      (Sub.homOfLE (relBoundary_mono a (show lastEnd S ≤ pathEnds S from le_sup_right)))
      (movingStart a) := by
  refine Sub.isPushout_of_app rfl fun K l ↦ ?_
  have : Mono (((Sub.homOfLE (relBoundary_mono a
      (show lastEnd S ≤ pathEnds S from le_sup_right))).app K).app l) :=
    (mono_iff_injective _).2 fun x y e ↦ Subtype.ext (congrArg Subtype.val e :)
  refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ fun y y' _ _ e ↦ ?_
  · refine (Types.isPullback_iff _ _ _ _).2 ⟨rfl, fun x x' e ↦ ?_, fun v y e ↦ ?_⟩
    · exact Prod.ext (Subtype.ext (congrArg Prod.fst e.2 :)) (congrArg Prod.snd e.2 :)
    · have e₁ : v.1.1 = y.1 := (congrArg (fun z ↦ z.1.1) e :)
      have e₂ : v.1.2 = (SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app l y.2 := (congrArg (fun z ↦ z.1.2) e :)
      have hy : IsOnBoundary a y.1.down := by
        rcases v.2 with h | ⟨x, hx⟩
        · exact e₁ ▸ h
        · exact absurd (e₂.symm.trans hx.symm) (ι₀_app_ne_ι₁_app y.2 x)
      exact ⟨(⟨y.1, hy⟩, y.2), Subtype.ext (Prod.ext e₁.symm e₂.symm), rfl⟩
  · refine Set.eq_univ_of_forall fun z ↦ ?_
    rcases z.2 with h | ⟨x, hx⟩ | h
    · exact Or.inl ⟨⟨z.1, Or.inl h⟩, rfl⟩
    · exact Or.inr ⟨(z.1.1, x), Subtype.ext (Prod.ext rfl hx)⟩
    · exact Or.inl ⟨⟨z.1, Or.inr h⟩, rfl⟩
  · exact Prod.ext (congrArg (fun z ↦ z.1.1) e :) (congrArg (fun z ↦ z.1.2.1) e :)

end TangleGeneral.Higher
