import Canon.Other.Proofs.Manifold.Morse
import Canon.Other.Proofs.Manifold.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Morse indices, self-indexing functions and gradient-like vector fields

On a manifold modelled on `ℝⁿ`, a Morse chart of index `i` at a point is a chart centred there in
which the function is its value at the point, minus the squares of the first `i` coordinates, plus
the squares of the others. A gradient-like vector field of a Morse function increases it away from
the critical points and is, in Morse charts, the linear field with the same signs.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The sign of coordinate `l` in the normal form of index `i`: `-1` for the first `i`
coordinates and `1` for the others. -/
def morseSign (i : ℕ) (l : Fin n) : ℝ := if (l : ℕ) < i then -1 else 1

/-- `φ` is a smooth chart centred at `p` in which `f` is `f p` minus the squares of the first `i`
coordinates plus the squares of the others. -/
def IsMorseChart (f : M → ℝ) (p : M) (i : ℕ)
    (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) : Prop :=
  φ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M ∧ p ∈ φ.source ∧ φ p = 0 ∧
    ∀ x ∈ φ.source, f x = f p + ∑ l, morseSign i l * φ x l ^ 2

variable (n) in
/-- The point `p` has Morse index `i` for `f`: `i ≤ n`, and some smooth chart centred at `p` puts
`f` in the normal form with `i` negative squares.


-/
def HasMorseIndex (f : M → ℝ) (p : M) (i : ℕ) : Prop :=
  i ≤ n ∧ ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), IsMorseChart f p i φ

variable (n) in
/-- A self-indexing Morse function: a Morse function whose value at each critical point is the
index of that point.


-/
def IsSelfIndexing (f : M → ℝ) : Prop :=
  IsMorseFunction (𝓡 n) f ∧
    ∀ p, IsCriticalPoint (𝓡 n) f p → ∃ i : ℕ, HasMorseIndex n f p i ∧ f p = i

/-- A gradient-like vector field `X` of a function `f` on a smooth manifold: it is smooth, the
derivative of `f` along it is positive away from the critical points, and at each critical point
there is a Morse chart in which it is the linear field `y ↦ (-y₁, …, -y_i, y_{i+1}, …, y_n)`.


-/
def IsGradientLike [IsManifold (𝓡 n) ∞ M] (f : M → ℝ)
    (X : M → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)) ∧
    (∀ x, ¬ IsCriticalPoint (𝓡 n) f x → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x (X x)) ∧
    ∀ p, IsCriticalPoint (𝓡 n) f p → ∃ i, ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
      IsMorseChart f p i φ ∧
      ∀ x ∈ φ.source, ∀ l, differential (𝓡 n) (𝓡 n) φ x (X x) l = morseSign i l * φ x l

end Canon

end
