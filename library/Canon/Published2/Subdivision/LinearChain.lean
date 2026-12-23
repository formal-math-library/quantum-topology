/-
Linear chains of a convex set, with their cone, subdivision and homotopy operators.
-/
import Canon.AlgebraicTopology.SingularHomology.ChainsOver
import Canon.Published2.Subdivision.LinearSimplex
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Linear chains

The linear chains of a convex set form a chain complex with an augmentation.  On them barycentric
subdivision is defined by coning from barycentres.

## Main definitions

* `Published2.LinearChain.boundary`, `augmentation`, `map`: the augmented chain complex and the maps
  induced by affine maps.
* `Published2.LinearChain.cone`: the cone operator of a point.
* `Published2.LinearChain.subdivision`, `subdivisionHomotopy`: barycentric subdivision and the chain
  homotopy that joins it to the identity.
* `Published2.LinearChain.pushforward`: linear chains as singular chains.
-/

universe u v w

noncomputable section

namespace Published2.LinearChain

section Algebra

variable {E : Type u}

/-- The **boundary** of linear chains, `∂[w₀, …, wₙ₊₁] = ∑ᵢ (-1)ⁱ [w₀, …, ŵᵢ, …, wₙ₊₁]`.

See more: Møller, From singular chains to Alexander Duality, 1.21, (1.22), 1.33; Gathmann, Algebraic
Topology of Smooth Manifolds, Definition 2.5 -/
def boundary (Y : Set E) (n : ℕ) : LinearChain Y (n + 1) →ₗ[ℤ] LinearChain Y n :=
  Finsupp.linearCombination ℤ fun w =>
    ∑ i : Fin (n + 2), Finsupp.single (i.removeNth w) ((-1) ^ (i : ℕ))

/-- The **augmentation** of linear chains of dimension zero: the sum of the coefficients.

See more: Møller, From singular chains to Alexander Duality, 1.21, (1.22), 1.33; Gathmann, Algebraic
Topology of Smooth Manifolds, Definition 2.5 -/
def augmentation (Y : Set E) : LinearChain Y 0 →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun _ => 1

/-- The map of linear chains that a map `f` induces: `[w₀, …, wₙ]` goes to `[f w₀, …, f wₙ]`.  For
an affine map `f` this is the composition of linear simplices with `f`.

Original citation: Hatcher, Algebraic Topology, Proposition 2.21.
See more: Møller, From singular chains to Alexander Duality; Boardman, The Cone Operator in Singular
Homology
Convention: any map of points is allowed; only for an affine one is the image simplex the composite. -/
def map {F : Type v} {Y : Set E} {Z : Set F} (f : Y → Z) (n : ℕ) :
    LinearChain Y n →ₗ[ℤ] LinearChain Z n :=
  Finsupp.lmapDomain ℤ ℤ (f ∘ ·)

/-- The identity map of the standard simplex of dimension `n`, as a linear chain: the linear simplex
on the vertices `e₀, …, eₙ` in their order.

See more: Møller, From singular chains to Alexander Duality, 1.21, (1.22), 1.33; Gathmann, Algebraic
Topology of Smooth Manifolds, Definition 2.5 -/
def identity (n : ℕ) : LinearChain (stdSimplex ℝ (Fin (n + 1))) n :=
  Finsupp.single (fun i => stdSimplex.vertex i) 1

variable {Y : Set E}

/-- The **cone operator** of a point `b` of `Y`: `[w₀, …, wₙ]` goes to `[b, w₀, …, wₙ]`.

See more: Møller, From singular chains to Alexander Duality, 1.21, (1.22), 1.33; Gathmann, Algebraic
Topology of Smooth Manifolds, Definition 2.5 -/
def cone (b : Y) (n : ℕ) : LinearChain Y n →ₗ[ℤ] LinearChain Y (n + 1) :=
  Finsupp.lmapDomain ℤ ℤ fun w => (Fin.cons b w : Fin (n + 2) → Y)

variable [AddCommGroup E] [Module ℝ E]

/-- The barycentre `(w₀ + ⋯ + wₙ) / (n + 1)` of a linear simplex of a convex set.

See more: standard textbooks -/
def barycentre (hY : Convex ℝ Y) {n : ℕ} (w : Fin (n + 1) → Y) : Y :=
  ⟨∑ i, ((n : ℝ) + 1)⁻¹ • (w i : E), hY.sum_mem (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ,
      mul_inv_cancel₀ (by positivity)]) fun i _ => (w i).2⟩

/-- The **barycentric subdivision** `S` of linear chains of a convex set.  It is the identity on
chains of dimension zero, and a linear simplex `λ` of positive dimension goes to the cone from its
barycentre on the subdivided boundary, `S λ = b_λ (S ∂λ)`.

See more: Møller, From singular chains to Alexander Duality, 1.21, (1.22), 1.33; Gathmann, Algebraic
Topology of Smooth Manifolds, Definition 2.5 -/
def subdivision (hY : Convex ℝ Y) : (n : ℕ) → LinearChain Y n →ₗ[ℤ] LinearChain Y n
  | 0 => LinearMap.id
  | n + 1 => Finsupp.linearCombination ℤ fun w =>
      cone (barycentre hY w) n (subdivision hY n (boundary Y n (Finsupp.single w 1)))

/-- The operator `T` on linear chains of a convex set with `∂T + T∂ = 1 - S`, where `S` is the
barycentric subdivision.  With `b_λ` the cone operator of the barycentre of `λ` it is given by
`T λ = b_λ λ` in dimension zero and by `T λ = b_λ (λ - T ∂λ)` in positive dimensions.

See more: Møller, From singular chains to Alexander Duality, 1.21, (1.22), 1.33; Gathmann, Algebraic
Topology of Smooth Manifolds, Definition 2.5 -/
def subdivisionHomotopy (hY : Convex ℝ Y) : (n : ℕ) → LinearChain Y n →ₗ[ℤ] LinearChain Y (n + 1)
  | 0 => Finsupp.linearCombination ℤ fun w => cone (barycentre hY w) 0 (Finsupp.single w 1)
  | n + 1 => Finsupp.linearCombination ℤ fun w => cone (barycentre hY w) (n + 1)
      (Finsupp.single w 1 - subdivisionHomotopy hY n (boundary Y n (Finsupp.single w 1)))

end Algebra

open CategoryTheory Opposite Simplicial

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {Y : Set E}

/-- The **singular chain of a linear chain** in `X`, for a continuous map `f` from the convex set
`Y` to `X`: the linear simplex `[w₀, …, wₙ]` goes to the singular simplex `f ∘ [w₀, …, wₙ]`.  For
the identity `f` this is the inclusion of the linear chains into the singular chains of `Y`, and for
a singular simplex `f = σ` of `X`, with `Y` the standard simplex, it is the map `σ_♯`.

Original citation: Hatcher, Algebraic Topology, Proposition 2.21.
See more: Møller, From singular chains to Alexander Duality; Boardman, The Cone Operator in Singular
Homology
Convention: coefficients of the singular chains in a commutative ring, the integers being the usual case. -/
def pushforward (R : Type v) [CommRing R] {X : Type w} [TopologicalSpace X] (hY : Convex ℝ Y)
    (f : C(Y, X)) (n : ℕ) :
    LinearChain Y n →ₗ[ℤ] ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n :=
  (Finsupp.linearCombination ℤ fun w =>
    Finsupp.single (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm (f.comp (simplex hY w))) 1 :
      LinearChain Y n →ₗ[ℤ] (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ R)

end Published2.LinearChain
