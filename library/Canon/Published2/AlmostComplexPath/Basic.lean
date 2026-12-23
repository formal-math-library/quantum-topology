/-
Paths of almost complex structures: pullback, homotopies and infinitesimal perturbations.
-/
import Canon.FloerAnalysis.Continuation
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Paths of almost complex structures

In Lagrangian Floer theory the holomorphic strips are those of a path `J_s`, `0 ≤ s ≤ 1`, of almost
complex structures on a manifold.  A diffeomorphism pulls such a path back.  Two paths are compared
by a homotopy between them, which defines a continuation map, and a path is perturbed in the
directions tangent to the space of all paths.

## Main definitions

* `Published2.AlmostComplexPath.pullback`: the pullback of a path along a diffeomorphism.
* `Published2.AlmostComplexPath.IsHomotopy`: a homotopy from one path to another.
* `Published2.AlmostComplexPath.directions`: the infinitesimal perturbations of a path.
-/

open scoped Manifold ContDiff

namespace Published2.AlmostComplexPath

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  {X X' : Type*} [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace X'] [ChartedSpace H' X']

/-- The **pullback** of the path `J` of almost complex structures on `X'` along the diffeomorphism
`φ : X → X'`: the path on `X` for which `φ` is holomorphic at every time `s`, that is
`(dφ)⁻¹ ∘ J_s ∘ dφ`.

See more: standard textbooks
Convention: defined for every family of endomorphisms of the tangent spaces. -/
noncomputable def pullback (φ : X ≃ₘ⟮I, I'⟯ X')
    (J : ℝ → ∀ y : X', TangentSpace I' y →L[ℝ] TangentSpace I' y) :
    ℝ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x := fun s x =>
  (φ.mfderivToContinuousLinearEquiv (by simp) x).symm.toContinuousLinearMap ∘L J s (φ x) ∘L
    mfderiv I I' φ x

/-- The family `K_{s,t}` is a **homotopy from the path** `J_s` **to the path** `J'_s` of almost
complex structures, constant outside the times `-T < t < T`: it is a smooth family of almost
complex structures, equal to `J_s` for `t ≤ -T` and to `J'_s` for `t ≥ T`.  Such a family defines a
continuation map between the Floer complexes of the two paths.

See more: ozsvath-szabo-holomorphic-disks p.48
Convention: only `0 ≤ s ≤ 1` matters. That every `K_{s,t}` lies in a given open set `U` of almost complex structures, as in the source, is a further condition, asked beside this one. -/
def IsHomotopy [IsManifold I ∞ X] (T : ℝ)
    (J J' : ℝ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x)
    (K : ℝ → ℝ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x) : Prop :=
  FloerAnalysis.IsAlmostComplexFamily I K ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t, (t ≤ -T → K s t = J s) ∧ (T ≤ t → K s t = J' s)

/-- The **infinitesimal perturbations** of the path `J_s` of almost complex structures that leave
it unchanged on the set `V`: the smooth paths `K_s` of endomorphisms of the tangent spaces that
anticommute with `J_s` and vanish on `V`.  They are the tangent vectors at `J` of the space of the
paths of almost complex structures that are fixed on `V`, as one sees by differentiating
`J_s ∘ J_s = -1`.

See more: standard textbooks
Convention: only `0 ≤ s ≤ 1` matters; taming a symplectic form is an open condition and restricts no direction. -/
def directions [IsManifold I ∞ X] (V : Set X)
    (J : ℝ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x) :
    Set (ℝ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x) :=
  {K | ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent) I.tangent ∞
      (fun a : ℝ × TangentBundle I X => (⟨a.2.1, K a.1 a.2.1 a.2.2⟩ : TangentBundle I X))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, J s x ∘L K s x = -(K s x ∘L J s x) ∧ (x ∈ V → K s x = 0)}

end Published2.AlmostComplexPath
