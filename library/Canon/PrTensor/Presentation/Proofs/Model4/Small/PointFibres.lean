import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Canon.PrTensor.Presentation.Proofs.Model4.Small.HoSmall

/-!
# Homotopically small homotopy fibres

Whether the homotopy fibre of a map of Kan complexes over a point is homotopically small depends
only on the path component of the point.

## Main results

* `BraidedDualizability.BrTensModel.Small.isHoSmall_hoFibre_congr`
-/

universe w v

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite HigherCat

namespace BraidedDualizability.BrTensModel.Small

variable {X Y Z : SSet.{v}} [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]

/-- Two pairs of vertices of Kan complexes with componentwise equal path components lie in one
path component of the product. -/
theorem π₀_mk_pair_eq {a a' : X _⦋0⦌} {b b' : Y _⦋0⦌} (ha : SSet.π₀.mk a = SSet.π₀.mk a')
    (hb : SSet.π₀.mk b = SSet.π₀.mk b') :
    (SSet.π₀.mk ((a, b) : (X ⊗ Y : SSet.{v}) _⦋0⦌) : SSet.π₀ (X ⊗ Y)) =
      SSet.π₀.mk ((a', b') : (X ⊗ Y : SSet.{v}) _⦋0⦌) := by
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq X ha
  obtain ⟨e'⟩ := nonempty_edge_of_π₀_mk_eq Y hb
  exact SSet.π₀.sound (SSet.Edge.mk ((e.edge, e'.edge) : (X ⊗ Y : SSet.{v}) _⦋1⦌)
    (Prod.ext e.src_eq e'.src_eq) (Prod.ext e.tgt_eq e'.tgt_eq))

/-- Homotopic smallness of a homotopy fibre over a point depends only on the path component of the
point. -/
theorem isHoSmall_hoFibre_congr (f : X ⟶ Z) {z z' : Z _⦋0⦌}
    (h : SSet.π₀.mk z = SSet.π₀.mk z')
    (hz : IsHoSmall.{w} (hoPullback f (SSet.const z : Δ[0] ⟶ Z))) :
    IsHoSmall.{w} (hoPullback f (SSet.const z' : Δ[0] ⟶ Z)) := by
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq Z h
  have : SSet.KanComplex (Δ[0] : SSet.{v}) := kanComplex_stdSimplex_zero
  have := kanComplex_hoPullback f (SSet.const z : Δ[0] ⟶ Z)
  have := kanComplex_hoPullback f (SSet.const z' : Δ[0] ⟶ Z)
  let γ := SSet.yonedaEquiv.symm e.edge
  have h₀ : (SSet.const z : Δ[0] ⟶ Z) ≫ 𝟙 Z = intervalVertex 0 ≫ γ := by
    rw [Category.comp_id]
    exact (intervalVertex_zero_comp_edge e).symm
  have h₁ : (SSet.const z' : Δ[0] ⟶ Z) ≫ 𝟙 Z = intervalVertex 1 ≫ γ := by
    rw [Category.comp_id]
    exact (intervalVertex_one_comp_edge e).symm
  -- both fibres map to a Kan replacement of the homotopy fibre product over the path
  obtain ⟨R, η, hR, hη⟩ := exists_functor_isWeakEquivalence_kanComplex.{v}
  have := hR (hoPullback f γ)
  have w₀ := (isWeakEquivalence_hoPullback_map_const f γ 0 h₀).comp (hη (hoPullback f γ))
  have w₁ := (isWeakEquivalence_hoPullback_map_const f γ 1 h₁).comp (hη (hoPullback f γ))
  exact (isHoSmall_congr w₁).2 ((isHoSmall_congr w₀).1 hz)

end BraidedDualizability.BrTensModel.Small
