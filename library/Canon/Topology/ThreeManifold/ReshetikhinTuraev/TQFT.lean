import Canon.Topology.ThreeManifold.ReshetikhinTuraev.Basic
import Canon.AlgebraicTopology.HQFT.Basic

open scoped Manifold ContDiff TensorProduct
open Set

universe u v

noncomputable section

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

structure XManifold.MappingCylinder {M : XManifold.{u} X x n} (φ : M.XHomeomorph M)
    (W : XCobordism.{u} X x n) where
  toDiffeomorph : (M.M × Icc (0 : ℝ) 1) ≃ₘ⟮(𝓡 n).prod (𝓡∂ 1), 𝓡∂ (n + 1)⟯ W.W
  base₀ : M.XHomeomorph W.xBase₀
  base₁ : M.XHomeomorph W.xBase₁
  zero : ∀ m, toDiffeomorph (m, ⟨0, le_rfl, zero_le_one⟩) = W.incl₀ (base₀.toDiffeomorph m)
  one : ∀ m, toDiffeomorph (m, ⟨1, zero_le_one, le_rfl⟩) =
    W.incl₁ (base₁.toDiffeomorph (φ.toDiffeomorph m))
  charMap_eq : ∀ m t, W.charMap (toDiffeomorph (m, t)) = M.charMap m

end HQFT

end
