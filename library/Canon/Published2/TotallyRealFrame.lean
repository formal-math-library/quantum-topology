/-
Complex frames along totally real submanifolds.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator

/-!
# Frames along totally real submanifolds

Let `X` be a manifold with an almost complex structure `J` and `T` a totally real submanifold of
half the dimension.  A trivialisation of the tangent bundle of `T` extends to a complex
trivialisation of the tangent bundle of `X` over `T`, which carries `ℝ^d` onto the tangent spaces of
`T`.  For the tori of a Heegaard diagram one gets it from an order and orientations of the attaching
circles.

## Main definition

* `Published2.TotallyRealFrame.IsFrame J T Φ`: the maps `Φ x` are a complex trivialisation over `T`
  that comes from a trivialisation of the tangent bundle of `T`.
-/

open Set HeegaardFloer

open scoped Manifold ContDiff

namespace Published2.TotallyRealFrame

/-- The maps `Φ x`, from `ℂ^d` to the tangent spaces of `X`, are a *complex trivialisation over the
totally real submanifold* `T` that comes from a trivialisation of the tangent bundle of `T`: at the
points of `T` they are bijective, carry the multiplication by `i` to `J` and the vectors of `ℝ^d` to
the tangent vectors of `T`, and along `T` they are smooth.

See more: ozsvath-szabo-holomorphic-disks p.28
Convention: smooth along `T` means smooth along every smooth curve in `T`, which may be defined on a part of the line; values off `T` do not matter. -/
structure IsFrame {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    (J : ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (T : Set X) (Φ : X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  /-- The maps are bijective. -/
  bijective : ∀ x ∈ T, Function.Bijective (Φ x)
  /-- They are complex linear. -/
  map_I_smul : ∀ x ∈ T, ∀ v, Φ x (Complex.I • v) = J x (Φ x v)
  /-- They carry real vectors to tangent vectors of the submanifold. -/
  image_realVectors : ∀ x ∈ T, Φ x '' realVectors d = tangentVectors T x
  /-- They are smooth along the submanifold. -/
  contMDiffOn : ∀ (c : ℝ → X) (s : Set ℝ), ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ c s →
    MapsTo c s T → ∀ v, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun t => (⟨c t, Φ (c t) v⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) s

end Published2.TotallyRealFrame
