import Canon.HigherCat.PathSpace
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.Logic.Small.Set

/-!
# Homotopically small simplicial sets

A simplicial set of the universe `v` is homotopically `w`-small when, for every map from the
boundary of a simplex, some `w`-small set of extensions to the simplex meets all extensions up to
homotopy relative to the boundary. In dimension `0` this says that a `w`-small set of vertices
meets every path component.

## Main definitions

* `BraidedDualizability.BrTensModel.Small.IsHoSmall`
-/

universe w v

open CategoryTheory Simplicial HigherCat

namespace BraidedDualizability.BrTensModel.Small

/-- For every map from the boundary of a simplex a `w`-small set of extensions to the simplex meets
every extension up to a path that is constant on the boundary. -/
def IsHoSmall (K : SSet.{v}) : Prop :=
  ∀ (n : ℕ) (b : (∂Δ[n] : SSet.{v}) ⟶ K), ∃ S : Set (Δ[n] ⟶ K), _root_.Small.{w} S ∧
    (∀ σ ∈ S, (∂Δ[n] : (Δ[n] : SSet.{v}).Subcomplex).ι ≫ σ = b) ∧
      ∀ τ : Δ[n] ⟶ K, (∂Δ[n] : (Δ[n] : SSet.{v}).Subcomplex).ι ≫ τ = b →
        ∃ σ ∈ S, ∃ R : Δ[n] ⟶ pathSpace K, R ≫ pathSpace.ev K 0 = σ ∧
          R ≫ pathSpace.ev K 1 = τ ∧
            (∂Δ[n] : (Δ[n] : SSet.{v}).Subcomplex).ι ≫ R = b ≫ pathSpace.const K

end BraidedDualizability.BrTensModel.Small
