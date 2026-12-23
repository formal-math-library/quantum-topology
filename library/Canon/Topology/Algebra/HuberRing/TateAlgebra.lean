import Canon.AlgebraicGeometry.Adic.Spectrum
import Mathlib.Topology.Algebra.Algebra
import Mathlib.Order.Filter.Bases.Basic


open Topology Pointwise

universe u v

class IsTateAlgebra (k : Type u) [Field k] [TopologicalSpace k] [IsNonarchimedeanField k]
    (R : Type v) [CommRing R] [TopologicalSpace R] [Algebra k R] : Prop where
  isTopologicalRing : IsTopologicalRing R
  continuousSMul : ContinuousSMul k R
  exists_subring : ∃ R₀ : Subring R, (𝓝 (0 : R)).HasBasis (fun a : k => a ≠ 0)
    (fun a => a • (R₀ : Set R)) ∧ ∀ a : k, a ≠ 0 → IsOpen (a • (R₀ : Set R))
