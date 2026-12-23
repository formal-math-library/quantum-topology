import Canon.Other.Proofs.Manifold.FundamentalCycle
import Canon.Other.Proofs.TQFT.Bordism
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# The signature of a compact oriented four-manifold with boundary

The cup square of real singular 2-cocycles that vanish on the boundary, evaluated on a fundamental
cycle, is a quadratic form, whose value depends only on the class in `H²(W, ∂W; ℝ)`. Its
signature is that of the intersection form.

## Main definitions

* `Canon.relativeTwoCocycles A`: real singular 2-cocycles vanishing on the simplices in `A`;
* `Canon.cupEvaluation c`: the bilinear form `(a, b) ↦ ⟨a ⌣ b, c⟩`;
* `Canon.HasSignature o k`: the signature of an oriented 4-manifold, possibly with boundary, is `k`.
-/

noncomputable section

open Module
open scoped Manifold

namespace Canon

variable {X : Type} [TopologicalSpace X] {n m : ℕ}

/-- The simplex spanned by some of the vertices of a singular simplex. -/
def SingularSimplex.restrictVertices (σ : SingularSimplex X n) (f : Fin (m + 1) → Fin (n + 1)) :
    SingularSimplex X m :=
  σ.comp ⟨stdSimplex.map f, stdSimplex.continuous_map _⟩

/-- The real singular 2-cochains that have coboundary zero and vanish on the simplices lying
in `A`. -/
def relativeTwoCocycles (A : Set X) : Submodule ℝ (SingularSimplex X 2 → ℝ) where
  carrier := {a | (∀ τ : SingularSimplex X 3, ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * a (τ.face i) = 0) ∧
    ∀ σ : SingularSimplex X 2, Set.range σ ⊆ A → a σ = 0}
  add_mem' {a b} ha hb := ⟨fun τ => by simp [mul_add, Finset.sum_add_distrib, ha.1 τ, hb.1 τ],
    fun σ hσ => by simp [ha.2 σ hσ, hb.2 σ hσ]⟩
  zero_mem' := ⟨fun τ => by simp, fun σ _ => rfl⟩
  smul_mem' t a ha := ⟨fun τ => by
      simp [mul_left_comm _ t, ← Finset.mul_sum, ha.1 τ],
    fun σ hσ => by simp [ha.2 σ hσ]⟩

/-- The cup product of two real 2-cochains at a 4-simplex: the value of the first on the front
triangle times that of the second on the back one. -/
def cupTwoTwo (a b : SingularSimplex X 2 → ℝ) (σ : SingularSimplex X 4) : ℝ :=
  a (σ.restrictVertices ![0, 1, 2]) * b (σ.restrictVertices ![2, 3, 4])

/-- The bilinear form `(a, b) ↦ ⟨a ⌣ b, c⟩` of a 4-chain on real 2-cochains. -/
def cupEvaluation (c : singularChains X 4) : LinearMap.BilinForm ℝ (SingularSimplex X 2 → ℝ) :=
  LinearMap.mk₂ ℝ (fun a b => evalChain (cupTwoTwo a b) c)
    (fun a a' b => DFunLike.congr_fun (singularChains_addHom_ext
      (g := evalChain (cupTwoTwo a b) + evalChain (cupTwoTwo a' b))
      fun σ => by simp [cupTwoTwo, add_mul]) c)
    (fun t a b => DFunLike.congr_fun (singularChains_addHom_ext
      (g := (AddMonoidHom.mulLeft t).comp (evalChain (cupTwoTwo a b)))
      fun σ => by simp [cupTwoTwo, mul_assoc]) c)
    (fun a b b' => DFunLike.congr_fun (singularChains_addHom_ext
      (g := evalChain (cupTwoTwo a b) + evalChain (cupTwoTwo a b'))
      fun σ => by simp [cupTwoTwo, mul_add]) c)
    (fun t a b => DFunLike.congr_fun (singularChains_addHom_ext
      (g := (AddMonoidHom.mulLeft t).comp (evalChain (cupTwoTwo a b)))
      fun σ => by simp [cupTwoTwo, mul_left_comm]) c)

/-- The form `(a, b) ↦ ⟨a ⌣ b, c⟩` on the cocycles relative to `A`. -/
def relativeCupForm (A : Set X) (c : singularChains X 4) :
    LinearMap.BilinForm ℝ (relativeTwoCocycles A) :=
  (cupEvaluation c).compl₁₂ (relativeTwoCocycles A).subtype (relativeTwoCocycles A).subtype

/-- The signature of the square `x ↦ B x x` of a bilinear form on a subspace. -/
def formSignature {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (B : LinearMap.BilinForm ℝ Z)
    (V : Submodule ℝ Z) : ℤ :=
  (sigPos ((LinearMap.BilinMap.toQuadraticMap B).restrict V) : ℤ) -
    sigNeg ((LinearMap.BilinMap.toQuadraticMap B).restrict V)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]

/-- The signature of the oriented 4-manifold `W`, possibly with boundary, is `k`: for some
fundamental cycle `c` and some finite-dimensional space `V` of cocycles relative to the boundary
that exhausts them modulo the radical of `(a, b) ↦ ⟨a ⌣ b, c⟩`, the cup square on `V` has `k`
more positive than negative squares.


-/
def HasSignature (o : ManifoldOrientation I W) (k : ℤ) : Prop :=
  ∃ c : singularChains W 4, IsFundamentalCycle o c ∧
    ∃ V : Submodule ℝ (relativeTwoCocycles (I.boundary W)), FiniteDimensional ℝ V ∧
      (∀ a, ∃ v ∈ V, ∀ b, relativeCupForm (I.boundary W) c (a - v) b = 0 ∧
        relativeCupForm (I.boundary W) c b (a - v) = 0) ∧
      k = formSignature (relativeCupForm (I.boundary W) c) V

end Canon

end
