import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Product
import Canon.TangleGeneral.Generation.Proofs.PathBoundary
import Canon.TangleGeneral.Local.Proofs.Closure

/-!
# The boundary of a cell of paths from its far end

Let the parameters of a cell have a part `T₁` which is a smaller part `T₀` and a piece `U` away
from it.  Then the boundary relative to `T₁` is the boundary relative to `T₀` with the cell times
`U` attached along its boundary; and its inclusion in the cell is a levelwise weak equivalence as
soon as `T₀` is all the parameters up to weak equivalence, as one end of an edge is.

## Main definitions

* `TangleGeneral.Values.nearBoundary`, `nearCell`: the attaching maps of the piece.

## Main results

* `TangleGeneral.Values.isPushout_nearCell`, `isWeakEquivalence_relBoundary_ι_app`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open TangleGeneral.Local (Diagram Sub)
open TangleGeneral.Generation (relBoundary relBoundary_mono relBoundarySide relBoundaryTop
  isPushout_relBoundary boundaryPartι)

noncomputable section

namespace TangleGeneral.Values

variable {N : ℕ} (a : Fin N → SimplexCategory) {T U : SSet.{0}} {T₀ T₁ : T.Subcomplex}

variable (T₀) in
/-- The boundary of the cell times the piece, in the boundary relative to the rest. -/
def nearBoundary (u : U ⟶ T) :
    HigherCat.representableBoundary.{0} a ⋙ tensorRight U ⟶ (relBoundary a T₀).toDiagram :=
  Functor.whiskerLeft _ ((curriedTensor SSet.{0}).flip.map u) ≫ relBoundarySide a T₀

/-- The cell times the piece, in the boundary. -/
def nearCell (u : U ⟶ (T₁ : SSet.{0})) :
    HigherCat.representable.{0} a ⋙ tensorRight U ⟶ (relBoundary a T₁).toDiagram :=
  Functor.whiskerLeft _ ((curriedTensor SSet.{0}).flip.map u) ≫ relBoundaryTop a T₁

/-- **The boundary from the rest.**  Relative to `T₁` the boundary is that relative to `T₀` with
the cell times the piece attached. -/
theorem isPushout_nearCell (u : U ⟶ (T₁ : SSet.{0})) [Mono u] (h : T₀ ≤ T₁)
    (hdisj : ∀ {l} (x : U.obj l), (u.app l x).1 ∉ T₀.obj l)
    (hcover : ∀ {l} (y : (T₁ : SSet.{0}).obj l), y.1 ∈ T₀.obj l ∨ ∃ x, u.app l x = y) :
    IsPushout (nearBoundary a T₀ (u ≫ T₁.ι))
      (Functor.whiskerRight (HigherCat.representableBoundaryι a) (tensorRight U))
      (Sub.homOfLE (relBoundary_mono a h)) (nearCell a u) := by
  refine Sub.isPushout_of_app rfl fun K l ↦ ?_
  have : Mono (((Sub.homOfLE (relBoundary_mono a h)).app K).app l) := (mono_iff_injective _).2
    fun x y e ↦ Subtype.ext (congrArg Subtype.val e :)
  have hu : Function.Injective (u.app l) := (mono_iff_injective _).1 inferInstance
  refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ fun y y' _ _ e ↦ ?_
  · refine (Types.isPullback_iff _ _ _ _).2 ⟨rfl, fun x x' e ↦ ?_, fun x y e ↦ ?_⟩
    · exact Prod.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) e.1 :))
        (congrArg (fun z ↦ z.2) e.2 :)
    · have e₁ : x.1.1 = y.1 := congrArg (fun z ↦ z.1.1) e
      have e₂ : x.1.2 = (u.app l y.2).1 := congrArg (fun z ↦ z.1.2) e
      have hb := x.2.resolve_right fun h ↦ hdisj y.2 (e₂ ▸ h)
      exact ⟨(⟨x.1.1, hb⟩, y.2), Subtype.ext (Prod.ext rfl e₂.symm), Prod.ext e₁ rfl⟩
  · refine Set.eq_univ_of_forall fun z ↦ ?_
    rcases z.2 with h | h
    · exact Or.inl ⟨⟨z.1, Or.inl h⟩, rfl⟩
    · rcases hcover ⟨z.1.2, h⟩ with h' | ⟨x, hx⟩
      · exact Or.inl ⟨⟨z.1, Or.inr h'⟩, rfl⟩
      · exact Or.inr ⟨(z.1.1, x), Subtype.ext (Prod.ext rfl (congrArg Subtype.val hx))⟩
  · exact Prod.ext (congrArg (fun z ↦ z.1.1) e :)
      (hu (Subtype.ext (congrArg (fun z ↦ z.1.2) e :)))

variable (T₀) in
/-- Relative to all the parameters up to weak equivalence the boundary is the cell up to weak
equivalence. -/
theorem isWeakEquivalence_relBoundary_ι_app (hT : Canon.IsWeakEquivalence T₀.ι)
    (K : (Fin N → SimplexCategory)ᵒᵖ) :
    Canon.IsWeakEquivalence ((relBoundary a T₀).ι.app K) := by
  have sq := (isPushout_relBoundary a T₀).map
    ((evaluation (Fin N → SimplexCategory)ᵒᵖ SSet.{0}).obj K)
  have : Mono (((evaluation (Fin N → SimplexCategory)ᵒᵖ SSet.{0}).obj K).map
      (boundaryPartι a T₀)) :=
    (NatTrans.mono_iff_mono_app _).2 fun l ↦
    (mono_iff_injective _).2 fun x y e ↦ Prod.ext (congrArg Prod.fst e :)
      (Subtype.ext (congrArg (fun z ↦ z.2) e :))
  have hb : Canon.IsWeakEquivalence ((boundaryPartι a T₀).app K) :=
    (Canon.IsWeakEquivalence.id _).tensorHom hT
  have ht : Canon.IsWeakEquivalence ((relBoundaryTop a T₀).app K) := hb.of_isPushout sq.flip
  have e : (relBoundaryTop a T₀).app K ≫ (relBoundary a T₀).ι.app K =
      (HigherCat.representable.{0} a).obj K ◁ T₀.ι := rfl
  refine (Canon.IsWeakEquivalence.comp_iff_right ht).1 ?_
  rw [e]
  exact (Canon.IsWeakEquivalence.id _).tensorHom hT

end TangleGeneral.Values
