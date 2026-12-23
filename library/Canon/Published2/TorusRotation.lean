import Canon.HeegaardFloer.Holomorphic.SymmetricProduct

/-!
# The rotation of the tangent spaces of a torus

In a trivialisation of the tangent bundle of a symmetric product along a path on the torus of a
family of curves, the tangent spaces of the torus are a path of totally real subspaces of `ℂ^d`.
The Maslov index of a disk or a polygon is put together from the rotations of such paths.

## Main definition

* `Published2.HasTorusRotation q c γ Ψ t₀ t₁ r`: the tangent spaces rotate by `r`.
-/

open HeegaardFloer
open scoped Manifold

namespace Published2

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X]

/-- Along the path `γ t`, `t₀ ≤ t ≤ t₁`, on the torus of the family `c` of `d` curves, the tangent
spaces of the torus **rotate by the angle `r`** in the frame `Ψ`.

The path runs in a model `X` of the symmetric product with quotient map `q`, and `Ψ t` is a complex
linear isomorphism of the tangent space of `X` at `γ t` with `ℂ^d`, which depends continuously on
`t`. It carries the tangent space of the torus to a totally real subspace of `ℂ^d`.  With `D t` the
determinant of a real basis of this subspace, `r` is the increase from `t₀` to `t₁` of a continuous
function `ϑ` for which `D t ^ 2` is `|D t| ^ 2 e ^ (i ϑ t)`.  So a full turn of the subspaces
through a loop of Maslov index `μ` is the rotation by `2 π μ`.

See more: ozsvath-szabo-holomorphic-disks p.27
See more: standard notion (the Maslov index of a path of totally real subspaces by the angle of the squared determinant; McDuff and Salamon, J-holomorphic Curves and Symplectic Topology, C.3)
Convention: the real number that the Maslov index counts in units of `2 π` when the path is closed; that `t₀ ≤ t₁` and that `Ψ` is continuous are left to its user. -/
def HasTorusRotation (q : (Fin d → S) → X) (c : Fin d → Set S) (γ : ℝ → X)
    (Ψ : ℝ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (t₀ t₁ r : ℝ) : Prop :=
  ∃ ϑ : ℝ → ℝ, ContinuousOn ϑ (Set.Icc t₀ t₁) ∧ ϑ t₁ - ϑ t₀ = r ∧
    ∀ t ∈ Set.Icc t₀ t₁, ∃ (p : Fin d → S) (τ : Fin d → ℂ) (D : ℂ), q p = γ t ∧
      (∀ k, p k ∈ c k ∧ IsTangentVector (c k) (p k) (τ k)) ∧
      D = (Matrix.of fun i k : Fin d => Ψ t (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ))
        𝓘(ℂ, Fin d → ℂ) q p (Pi.single k (τ k))) i).det ∧
      D ≠ 0 ∧ D ^ 2 = (‖D‖ ^ 2 : ℝ) * Complex.exp (ϑ t * Complex.I)

end Published2
