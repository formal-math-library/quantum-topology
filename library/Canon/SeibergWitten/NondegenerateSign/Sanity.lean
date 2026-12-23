/-
Tests for the rolled-up operator, non-degenerate monopoles and the sign of a configuration.
-/
import Canon.SeibergWitten.NondegenerateSign
import Canon.SeibergWitten.Linearization.Sanity

/-!
# Tests for the rolled-up operator, non-degenerate monopoles and the sign of a configuration

The blocks, at a point of any three-manifold with a frame:

* the block `L` is the derivative of the perturbed Seiberg-Witten map: the map is quadratic, and
  its value at `J + K` is its value at `J` plus the block of `J` on `K` plus the quadratic term
  `((1/2) c(i b) φ, (1/2) q(φ))`; the leading part of `L` on one-forms is `-∗d`;
* the block `G` is the derivative at the identity of the gauge orbit map
  `γ ↦ (γ⁻¹ ψ, A + 2 γ⁻¹ dγ)`, along the path `γ_t = exp (i t f)`;
* the block `G^*` is the formal adjoint of `G`: pointwise
  `⟨G (i f), (φ, i b)⟩ - ⟨i f, G^* (φ, i b)⟩` is the divergence of the field `2 f b`, and its
  integral for the volume of the frame vanishes when `(φ, b)` has compact support;
* the block matrix is the pointwise operator of the library (`SeibergWitten.linearizationAt`);
  it pairs a function with a spinor and a one-form symmetrically up to the same divergence, and
  at a reducible configuration it vanishes on the constant function.

General facts, for every three-manifold with a frame:

* the first component of `SeibergWitten.operatorNondegeneracySign` is the rolled-up operator of
  the library (`SeibergWitten.linearization`), for any representatives of the spinor and of the
  one-form of the configuration; on a variation `(φ, i b, 0)` of the configuration its first
  two components are the derivative of the perturbed Seiberg-Witten map, the block `L`; on
  functions it is the infinitesimal gauge action
  `i f ↦ (-(i f) ψ, 2 d(i f), 0)`, the block `G`; at a reducible configuration it is
  `(b, f) ↦ (-∗d b + 2 d f, 2 d^* b)` on one-forms and functions; it is formally self-adjoint,
  and of first order with injective principal symbol;
* the second component is non-degeneracy (`SeibergWitten.IsNondegenerate`): the configuration
  is an irreducible monopole of the given perturbation and the first component is invertible,
  every square integrable class being the image of exactly one element of `L²_1`;
* the third component is the sign of the library (`SeibergWitten.monopoleSign`), a function
  with the values `1` and `-1` which does not depend on the perturbation;
* on a compact manifold, for a smooth field without zeros, the sign is determined by the
  spectral flow of the path of operators `T_(tψ,A)`, `0 ≤ t ≤ 1`: it is `(-1)` to the power of
  the flow, so it is `1` exactly when the flow is even; this holds for every non-degenerate
  irreducible monopole, for which the defaults play no role;
* on a compact Hausdorff manifold each operator of the path is the graph of `T_(tψ,A)` on the
  classes of `L²_1`, the path starts at the operator of the reducible configuration `(0, A)`
  and ends at the first component, and the sign is `1` exactly when a path of operators with
  these graphs has an even spectral flow;
* the defaults: the sign is `-1` on a manifold which is not compact and for a field with a zero,
  and on a compact manifold, for a smooth field without zeros, exactly when the path has no even
  spectral flow;
* no configuration is non-degenerate on a manifold which is not compact, and none whose spinor
  vanishes almost everywhere: reducible configurations are degenerate;
* non-degeneracy and the sign are invariant under smooth gauge transformations.

On the flat three-torus, with the spin-c structure of the third coordinate field:

* the operator of a constant configuration takes a constant triple to the constant triple given
  by its part of order zero; at the trivial configuration its kernel is the space of constant
  triples, and at the constant spinor `1` it is injective;
* the constant spinor `1` with the base gauge field is a non-degenerate irreducible monopole for
  the perturbation `(1 / 4) • θ⁰ ∧ θ¹`, of sign `1`: the spectral flow of its path is `-4`, and
  the path starts at an operator with kernel, whose eigenvalue zero counts as non-negative;
* the same configuration is not non-degenerate for the unperturbed equations, which it does not
  solve, and no configuration at all is; its sign is still `1`;
* the constant configuration with vanishing spinor has the sign `1`, although it is reducible
  and so degenerate for every perturbation: the sign is defined for all configurations.

On the half-turn manifold the path of a constant configuration has the odd spectral flow `-1`:
its sign is `-1`.
-/

namespace SeibergWitten

open scoped Manifold ContDiff ComplexConjugate
open Set Quaternion Manifold MeasureTheory Filter

section Blocks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-! ### The block `L` -/

/-- The block `L` is the part of the pointwise operator of the library on spinors and
one-forms: its value on the jet of `(φ, b)` is the pair of the first two components of
`SeibergWitten.linearizationSymbol` on the jet of `(φ, b, 0)`. -/
theorem derivativeBlock_eq_linearizationSymbol (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ)
    (K : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    derivativeBlock he u x ψ a K =
      ((linearizationSymbol he u x ψ a
          ((K.1.1, K.1.2, 0), fun i => ((K.2 i).1, (K.2 i).2, 0))).1,
        (linearizationSymbol he u x ψ a
          ((K.1.1, K.1.2, 0), fun i => ((K.2 i).1, (K.2 i).2, 0))).2.1) := by
  refine Prod.ext ?_ (funext fun k => ?_)
  · simp [derivativeBlock, linearizationSymbol, linearizationSpinor]
  · simp [derivativeBlock, linearizationSymbol, linearizationForm]

/-- **The Seiberg-Witten map is quadratic, with linear part the block `L`.**  At every point
`x`, for all first-order jets `J = ((ψ, a), (dψ, da))` of a configuration and
`K = ((φ, b), (dφ, db))` of a variation of it, the perturbed Seiberg-Witten map
`(D_A ψ, (1/2) q(ψ) - ∗(F_A + i η))` at `J + K` is its value at `J` plus the value on `K` of the
block of `J` plus the quadratic term `((1/2) c(i b) φ, (1/2) q(φ))`, for every perturbation. -/
theorem seibergWittenAt_add_eq_add_derivativeBlock (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (J K : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    seibergWittenAt he u η x (J + K) =
      seibergWittenAt he u η x J + derivativeBlock he u x J.1.1 J.1.2 K
        + ((1 / 2 : ℝ) • spinorSMul (direction he u x) Complex.I (clifford K.1.2 K.1.1),
          fun k => (1 / 2) * (quadratic (direction he u x) K.1.1 (Pi.single k 1)).im) := by
  have h := seibergWittenAt_add_smul he u η x J.1.1 K.1.1 J.1.2 K.1.2 (fun i => (J.2 i).1)
    (fun i => (K.2 i).1) (fun i => (J.2 i).2) (fun i => (K.2 i).2) 1
  rw [derivativeBlock_eq_linearizationSymbol]
  simp only [one_smul, one_pow] at h
  exact h

/-- **The block `L` is the derivative of the Seiberg-Witten map.**  At every point `x`, for all
first-order jets `J` of a configuration and `K` of a variation of it, the derivative at `t = 0`
of the perturbed Seiberg-Witten map along the line `J + t K` is the value on `K` of the block of
`J`, for every perturbation `η`. -/
theorem hasDerivAt_seibergWittenAt_derivativeBlock (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (J K : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    HasDerivAt (fun t : ℝ => seibergWittenAt he u η x (J + t • K))
      (derivativeBlock he u x J.1.1 J.1.2 K) 0 := by
  have hquad : ∀ S A B : ℍ[ℝ] × (Fin 3 → ℝ),
      HasDerivAt (fun t : ℝ => S + t • A + (t ^ 2) • B) A 0 := by
    intro S A B
    have e1 := ((hasDerivAt_id (0 : ℝ)).smul_const A).const_add S
    have e2 := (hasDerivAt_pow 2 (0 : ℝ)).smul_const B
    exact (e1.add e2).congr_deriv (by norm_num)
  have key : ∀ t : ℝ, seibergWittenAt he u η x (J + t • K) =
      seibergWittenAt he u η x J + t • derivativeBlock he u x J.1.1 J.1.2 K
        + (t ^ 2) • ((1 / 2 : ℝ) • spinorSMul (direction he u x) Complex.I
            (clifford K.1.2 K.1.1),
          fun k => (1 / 2) * (quadratic (direction he u x) K.1.1 (Pi.single k 1)).im) := by
    intro t
    rw [derivativeBlock_eq_linearizationSymbol]
    exact seibergWittenAt_add_smul he u η x J.1.1 K.1.1 J.1.2 K.1.2 (fun i => (J.2 i).1)
      (fun i => (K.2 i).1) (fun i => (J.2 i).2) (fun i => (K.2 i).2) t
  exact (hquad _ _ _).congr_of_eventuallyEq (Eventually.of_forall key)

/-- **The leading part of `L` on one-forms is `-∗d`.**  On the jet with vanishing value whose
derivative along `e i` is `ξ i • (0, b)`, the block has the value `(0, -ξ × b)`: the principal
symbol at the covector `ξ` of the operator `b ↦ -∗d b` on one-forms. -/
theorem derivativeBlock_oneForm_symbol (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (ψ : ℍ[ℝ]) (a ξ b : Fin 3 → ℝ) :
    derivativeBlock he u x ψ a (0, fun i => ξ i • ((0 : ℍ[ℝ]), b)) = (0, -crossProduct ξ b) := by
  refine Prod.ext ?_ (funext fun k => ?_)
  · simp [derivativeBlock, dirac_zero, clifford_zero_left, spinorSMul_zero]
  · fin_cases k <;> simp [derivativeBlock, quadraticPolar_eq, spinorInner, spinorSMul,
      crossProduct]

/-! ### The block `G` -/

/-- **The block `G` is the derivative of the gauge orbit map at the identity.**  Let
`γ_t = exp (i t f)` be the path of gauge transformations through the identity with derivative
`i f` at `t = 0`; at a point it has the value `exp (t f i)` and the derivatives
`t (e k f) i exp (t f i)` along the frame.  The configuration
`γ_t · (ψ, A₀ + i a) = (γ_t⁻¹ ψ, A₀ + i a + 2 γ_t⁻¹ dγ_t)` of the gauge action, whose one-form has
the components `a k + 2 Im (γ_t⁻¹ (e k γ_t))`, has at `t = 0` the derivative given by the block
on the jet `F = (f, df)`: the spinor `-(i f) ψ` and the one-form `2 d(i f)`. -/
theorem hasDerivAt_gaugeAction_gaugeBlock (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ)
    (F : ℝ × (Fin 3 → ℝ)) :
    HasDerivAt
        (fun t : ℝ => spinorSMul (direction he u x) (Complex.exp (t * F.1 * Complex.I))⁻¹ ψ)
        (gaugeBlock he u x ψ F).1 0 ∧
      ∀ k, HasDerivAt
        (fun t : ℝ => a k + 2 * ((Complex.exp (t * F.1 * Complex.I))⁻¹ *
          (t * F.2 k * Complex.I * Complex.exp (t * F.1 * Complex.I))).im)
        ((gaugeBlock he u x ψ F).2 k) 0 := by
  constructor
  · have hfun : (fun t : ℝ =>
        spinorSMul (direction he u x) (Complex.exp (t * F.1 * Complex.I))⁻¹ ψ) =
        fun t : ℝ => ψ * (Real.cos (t * F.1) • (1 : ℍ[ℝ])
          + Real.sin (t * F.1) • imQ (direction he u x)) := by
      funext t
      have h1 : (Complex.exp (t * F.1 * Complex.I))⁻¹ =
          Complex.exp (((-(t * F.1) : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_neg]
        congr 1
        push_cast
        ring
      have hcoe : ∀ r : ℝ, (r : ℍ[ℝ]) = r • 1 := fun r => by ext <;> simp
      rw [spinorSMul, h1, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Real.cos_neg, Real.sin_neg, neg_smul, sub_neg_eq_add, hcoe]
    rw [hfun]
    have hcos := (Real.hasDerivAt_cos (0 * F.1)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).mul_const F.1)
    have hsin := (Real.hasDerivAt_sin (0 * F.1)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).mul_const F.1)
    have h := ((hcos.smul_const (1 : ℍ[ℝ])).add
      (hsin.smul_const (imQ (direction he u x)))).const_mul ψ
    refine h.congr_deriv ?_
    simp [gaugeBlock, spinorSMul]
  · intro k
    have hfun : (fun t : ℝ => a k + 2 * ((Complex.exp (t * F.1 * Complex.I))⁻¹ *
        (t * F.2 k * Complex.I * Complex.exp (t * F.1 * Complex.I))).im) =
        fun t : ℝ => a k + 2 * (t * F.2 k) := by
      funext t
      rw [mul_comm (t * F.2 k * Complex.I : ℂ), inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]
      simp
    rw [hfun]
    have h := ((((hasDerivAt_id (0 : ℝ)).mul_const (F.2 k)).const_mul 2).const_add (a k))
    refine h.congr_deriv ?_
    simp [gaugeBlock]

/-! ### The block `G^*` -/

/-- **The block `G^*` is the formal adjoint of `G`, pointwise.**  For the jet `F = (f, df)` of a
function and the jet `K = ((φ, b), (dφ, db))` of a spinor and a one-form,
`⟨G (i f), (φ, i b)⟩ - ⟨i f, G^* (φ, i b)⟩` is the divergence, for the volume of the frame, of
the vector field with components `2 f b i`: the sum of the derivatives
`2 ((e i f) b i + f (e i (b i)))` of the components along the frame and of `(div e i) 2 f b i`.
The scalar products are the real part of the Hermitian product of spinors, the Euclidean one
of one-forms and the product of functions. -/
theorem gaugeBlock_inner_sub_mul_gaugeAdjointBlock (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (ψ : ℍ[ℝ]) (F : ℝ × (Fin 3 → ℝ))
    (K : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    (spinorInner (direction he u x) (gaugeBlock he u x ψ F).1 K.1.1).re
        + (gaugeBlock he u x ψ F).2 ⬝ᵥ K.1.2 - F.1 * gaugeAdjointBlock he u x ψ K =
      ∑ i, (2 * (F.2 i * K.1.2 i + F.1 * (K.2 i).2 i)
        + frameDivergence he i x * (2 * (F.1 * K.1.2 i))) := by
  simp only [gaugeBlock, gaugeAdjointBlock, LinearMap.coe_mk, AddHom.coe_mk, dotProduct,
    Fin.sum_univ_three]
  simp [spinorInner, spinorSMul]
  ring

/-! ### The block matrix -/

/-- **The block matrix is the pointwise operator of the library.** -/
theorem rolledUpAt_eq_linearizationAt (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ) :
    rolledUpAt he u x ψ a = linearizationAt he u x ψ a := by
  refine LinearMap.ext fun J => Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
  · simp [rolledUpAt, jetSplit, derivativeBlock, gaugeBlock, gaugeAdjointBlock, linearizationAt,
      linearizationSymbol, linearizationSpinor, sub_eq_add_neg]
  · simp [rolledUpAt, jetSplit, derivativeBlock, gaugeBlock, gaugeAdjointBlock, linearizationAt,
      linearizationSymbol, linearizationForm, sub_eq_add_neg]
  · simp [rolledUpAt, jetSplit, derivativeBlock, gaugeBlock, gaugeAdjointBlock, linearizationAt,
      linearizationSymbol, linearizationFunction, sub_eq_add_neg]

/-- **The rows of the block matrix.**  On the jet of a function alone the block matrix is the
block `G` with vanishing last component, and on the jet of a spinor and a one-form alone it is
the pair of the blocks `L` and `G^*`. -/
theorem rolledUpAt_function_and_rolledUpAt_pair (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ) (F : ℝ × (Fin 3 → ℝ))
    (K : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    rolledUpAt he u x ψ a ((0, 0, F.1), fun i => (0, 0, F.2 i)) =
        ((gaugeBlock he u x ψ F).1, (gaugeBlock he u x ψ F).2, 0) ∧
      rolledUpAt he u x ψ a ((K.1.1, K.1.2, 0), fun i => ((K.2 i).1, (K.2 i).2, 0)) =
        ((derivativeBlock he u x ψ a K).1, (derivativeBlock he u x ψ a K).2,
          gaugeAdjointBlock he u x ψ K) := by
  have hF : jetSplit ((0, 0, F.1), fun i => (0, 0, F.2 i)) = (0, F) := rfl
  have hK : jetSplit ((K.1.1, K.1.2, 0), fun i => ((K.2 i).1, (K.2 i).2, 0)) = (K, 0) := rfl
  constructor
  · simp [rolledUpAt, hF]
  · simp [rolledUpAt, hK]

/-- **The block matrix is formally self-adjoint between functions and pairs.**  For the jet
`F = (f, df)` of a function and the jet `K = ((φ, b), (dφ, db))` of a spinor and a one-form,
`⟨T (0, 0, i f), (φ, i b, 0)⟩ - ⟨(0, 0, i f), T (φ, i b, 0)⟩` is the divergence of the vector
field with components `2 f b i`, as for the blocks `G` and `G^*`. -/
theorem rolledUpAt_function_inner_sub_mul_rolledUpAt_pair (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ) (F : ℝ × (Fin 3 → ℝ))
    (K : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    (spinorInner (direction he u x)
          (rolledUpAt he u x ψ a ((0, 0, F.1), fun i => (0, 0, F.2 i))).1 K.1.1).re
        + (rolledUpAt he u x ψ a ((0, 0, F.1), fun i => (0, 0, F.2 i))).2.1 ⬝ᵥ K.1.2
        - F.1 * (rolledUpAt he u x ψ a
            ((K.1.1, K.1.2, 0), fun i => ((K.2 i).1, (K.2 i).2, 0))).2.2 =
      ∑ i, (2 * (F.2 i * K.1.2 i + F.1 * (K.2 i).2 i)
        + frameDivergence he i x * (2 * (F.1 * K.1.2 i))) := by
  obtain ⟨h1, h2⟩ := rolledUpAt_function_and_rolledUpAt_pair he u x ψ a F K
  rw [h1, h2]
  exact gaugeBlock_inner_sub_mul_gaugeAdjointBlock he u x ψ F K

/-- **The constants at a reducible configuration.**  At a vanishing spinor value the block
matrix vanishes on the jet of a constant function: the constant gauge transformations fix a
reducible configuration, and this is why such a configuration is degenerate. -/
theorem rolledUpAt_zero_const (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (a : Fin 3 → ℝ) (r : ℝ) :
    rolledUpAt he u x 0 a ((0, 0, r), 0) = 0 := by
  have hF : jetSplit (((0 : ℍ[ℝ]), (0 : Fin 3 → ℝ), r), 0) = (0, (r, 0)) := rfl
  rw [rolledUpAt, LinearMap.comp_apply, LinearMap.comp_apply, hF]
  simp [gaugeBlock, spinorSMul_zero]
  rfl

end Blocks

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {η η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  {c : Configuration he}

/-! ### The blocks on functions -/

/-- **The block `G^*` is the formal adjoint of `G`.**  On a Hausdorff, sigma-compact manifold,
for every field of spinor values `ψ`, every smooth function `f` and every smooth pair `Φ` of a
spinor and a one-form with compact support, the integral of
`⟨G (i f), Φ⟩ - ⟨i f, G^* Φ⟩` for the volume of the frame vanishes.  The blocks are applied to
the jets of `f` and of `Φ`, their values with their derivatives along the frame. -/
theorem integral_gaugeBlock_inner_sub_mul_gaugeAdjointBlock [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (ψ : M → ℍ[ℝ])
    {f : M → ℝ} {Φ : M → ℍ[ℝ] × (Fin 3 → ℝ)} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hΦ : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ Φ) (hc : HasCompactSupport Φ) :
    ∫ x, ((spinorInner (direction he u x)
            (gaugeBlock he u x (ψ x) (f x, fun i => frameDeriv e i f x)).1 (Φ x).1).re
          + (gaugeBlock he u x (ψ x) (f x, fun i => frameDeriv e i f x)).2 ⬝ᵥ (Φ x).2
          - f x * gaugeAdjointBlock he u x (ψ x) (Φ x, fun i => frameDeriv e i Φ x))
        ∂frameVolume e = 0 := by
  have hB : ∀ i : Fin 3, ∃ B : ℝ →L[ℝ] (ℍ[ℝ] × (Fin 3 → ℝ)) →L[ℝ] ℝ,
      ∀ r v, B r v = 2 * (r * v.2 i) := fun i =>
    ⟨(2 : ℝ) • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.id ℝ ℝ)
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))),
      fun r v => by simp⟩
  choose B hBv using hB
  have hX : ∀ i, ContMDiff I 𝓘(ℝ) ∞ fun x => B i (f x) (Φ x) := fun i =>
    ((B i).contMDiff.comp hf).clm_apply hΦ
  have hXc : ∀ i, HasCompactSupport fun x => B i (f x) (Φ x) := fun i =>
    hc.mono fun x hx => by
      intro h0
      apply hx
      show B i (f x) (Φ x) = 0
      rw [show Φ x = 0 from h0, map_zero]
  have hX1 : ∀ i, ContMDiff I 𝓘(ℝ) 1 fun x => B i (f x) (Φ x) := fun i =>
    (hX i).of_le (by simp)
  have hpt : ∀ x, (spinorInner (direction he u x)
        (gaugeBlock he u x (ψ x) (f x, fun i => frameDeriv e i f x)).1 (Φ x).1).re
      + (gaugeBlock he u x (ψ x) (f x, fun i => frameDeriv e i f x)).2 ⬝ᵥ (Φ x).2
      - f x * gaugeAdjointBlock he u x (ψ x) (Φ x, fun i => frameDeriv e i Φ x) =
      ∑ i, (frameDeriv e i (fun y => B i (f y) (Φ y)) x +
        frameDivergence he i x * B i (f x) (Φ x)) := by
    intro x
    refine (gaugeBlock_inner_sub_mul_gaugeAdjointBlock he u x (ψ x)
      (f x, fun i => frameDeriv e i f x) (Φ x, fun i => frameDeriv e i Φ x)).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [frameDeriv_bilin e i (B i) (hf.mdifferentiableAt (by simp))
      (hΦ.mdifferentiableAt (by simp))]
    simp only [hBv]
    ring
  rw [integral_congr_ae (ae_of_all _ hpt), integral_finsetSum _ fun i _ => by
    simpa only [smul_eq_mul] using
      integrable_frameDeriv_add_frameDivergence_smul he i (hX1 i) (hXc i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  simpa only [smul_eq_mul] using
    integral_frameDeriv_add_frameDivergence_smul he i (hX1 i) (hXc i)

/-! ### The rolled-up operator -/

/-- **The operator assembled from the blocks is the rolled-up operator of the library.** -/
theorem rolledUp_eq_linearization (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (ψ : M → ℍ[ℝ]) (a : M → Fin 3 → ℝ) :
    rolledUp he u ψ a = linearization he u ψ a := by
  unfold rolledUp linearization
  simp only [rolledUpAt_eq_linearizationAt]

/-- **The path of operators is the path of the library.** -/
theorem rolledUpPath_eq_linearizationPath (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (c : Configuration he) :
    rolledUpPath he u c = linearizationPath he u c := by
  funext t
  unfold rolledUpPath linearizationPath linearizationOperator
  rw [rolledUp_eq_linearization]

/-- **The first component is the rolled-up operator of the library**, for any representatives
`ψ` and `a` of the spinor and of the one-form of the configuration. -/
theorem operatorNondegeneracySign_fst_eq_of_ae_eq {ψ : M → ℍ[ℝ]} {a : M → Fin 3 → ℝ}
    (hc : ∀ᵐ x ∂frameVolume e, (c.1 x).1 = (ψ x, a x)) :
    (operatorNondegeneracySign he u η).1 c = linearization he u ψ a :=
  (rolledUp_eq_linearization he u _ _).trans
    (linearization_congr_ae he u (hc.mono fun _ hx => congrArg Prod.fst hx)
      (hc.mono fun _ hx => congrArg Prod.snd hx))

/-- The first component is the operator of the library for the spinor and the one-form of the
configuration. -/
theorem operatorNondegeneracySign_fst_eq_linearization :
    (operatorNondegeneracySign he u η).1 c =
      linearization he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2) :=
  rolledUp_eq_linearization he u _ _

/-- **The block `L`, the derivative of the Seiberg-Witten map.**  Let `c = (ψ, A)` and
`δ = (φ, i b)` be configurations.  There is an element `J` of `L²_1` given by `(φ, i b, 0)`
(`SeibergWitten.IsVariationJet`), and for every representative `g` of the image of `J` under
the operator of `c`, at almost every point the derivative at `t = 0` of the perturbed
Seiberg-Witten map `SW (ψ, A) = (D_A ψ, (1/2) q(ψ) - ∗(F_A + i η))` along the line `c + t δ` is
the pair of the first two components of `g`. -/
theorem exists_isVariationJet_hasDerivAt_operatorNondegeneracySign_fst
    (c δ : Configuration he) :
    ∃ J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he), IsVariationJet he J δ ∧
      ∀ g : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ,
        (operatorNondegeneracySign he u η).1 c J =
          ((g : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
            (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) →
        ∀ᵐ x ∂frameVolume e, HasDerivAt
          (fun t : ℝ => seibergWittenAt he u η x (c.1 x + t • δ.1 x))
          ((g x).1, (g x).2.1) 0 := by
  simp only [operatorNondegeneracySign_fst_eq_linearization]
  exact exists_isVariationJet_hasDerivAt_seibergWittenAt he u η c δ

/-- **The block `G`, the infinitesimal gauge action.**  On an element of `L²_1` with vanishing
spinor and one-form, given by the function `i f` with derivatives `df`, the operator of the
configuration `(ψ, A)` is `i f ↦ (-(i f) ψ, 2 d(i f), 0)`, the derivative at the identity of
`γ ↦ (γ⁻¹ ψ, A + 2 γ⁻¹ dγ)`. -/
theorem operatorNondegeneracySign_fst_function
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) (f : M → ℝ) (df : Fin 3 → M → ℝ)
    (hJ : ∀ᵐ x ∂frameVolume e, J.1 x = ((0, 0, f x), fun i => (0, 0, df i x))) :
    (operatorNondegeneracySign he u η).1 c J =
      ((fun x => (-(f x • spinorSMul (direction he u x) Complex.I (c.1 x).1.1),
          fun k => 2 * df k x, 0) : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
        (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) := by
  rw [operatorNondegeneracySign_fst_eq_linearization]
  exact linearization_function he u _ _ J f df hJ

/-- **The operator of a reducible configuration on one-forms and functions.**  Where the spinor
of the configuration vanishes almost everywhere, the operator takes the pair of the one-form
`i b` and of the function `i f`, with derivatives `db` and `df` along the frame, to
`(0, -∗d b + 2 d f, 2 d^* b)`: its leading part on one-forms is `b ↦ -∗d b`, and the blocks `G`
and `G^*` are `2 d` and `2 d^*`. -/
theorem operatorNondegeneracySign_fst_of_ae_eq_zero
    (hc : ∀ᵐ x ∂frameVolume e, (c.1 x).1.1 = 0)
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) (b : M → Fin 3 → ℝ) (f : M → ℝ)
    (db : Fin 3 → M → Fin 3 → ℝ) (df : Fin 3 → M → ℝ)
    (hJ : ∀ᵐ x ∂frameVolume e, J.1 x = ((0, b x, f x), fun i => (0, db i x, df i x))) :
    (operatorNondegeneracySign he u η).1 c J =
      ((fun x => (0,
        fun k => -(db (k + 1) x (k + 2) - db (k + 2) x (k + 1)
            - ∑ m, structureFunction he (k + 1) (k + 2) m x * b x m) + 2 * df k x,
        -2 * ∑ i, (db i x i + frameDivergence he i x * b x i)) :
        M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) : (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) := by
  have h := linearization_congr_ae he u (ψ := fun x => (c.1 x).1.1) (ψ' := fun _ => 0)
    (a := fun x => (c.1 x).1.2) hc (ae_eq_refl _)
  rw [operatorNondegeneracySign_fst_eq_linearization]
  refine (congrFun (congrArg DFunLike.coe h) J).trans ?_
  rw [linearization_zero_spinor he u _ J hJ]
  congr 1
  funext x
  simp [dirac_zero]

/-- **Formal self-adjointness.**  On a Hausdorff, sigma-compact manifold let `u` vanish nowhere.
For every configuration and all smooth triples `F`, `F'`, the second with compact support, the
integral of `⟨T F, F'⟩ - ⟨F, T F'⟩` vanishes.  Here `J` and `J'` are the elements of `L²_1`
given by `F` and `F'` with their derivatives along the frame (`SeibergWitten.IsJetOf`), and `g`,
`g'` are any representatives of the classes of their images. -/
theorem operatorNondegeneracySign_fst_formally_selfAdjoint [T2Space M] [SigmaCompactSpace M]
    (hu : ∀ y, u y ≠ 0) {F F' : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ}
    (hF : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ∞ F)
    (hF' : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ∞ F') (hc : HasCompactSupport F')
    (J J' : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he))
    (hJ : IsJetOf he J F) (hJ' : IsJetOf he J' F')
    {g g' : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ}
    (hg : (operatorNondegeneracySign he u η).1 c J =
      ((g : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
        (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)))
    (hg' : (operatorNondegeneracySign he u η).1 c J' =
      ((g' : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
        (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))) :
    ∫ x, (tripleInner (direction he u x) (g x) (F' x) -
      tripleInner (direction he u x) (F x) (g' x)) ∂frameVolume e = 0 := by
  rw [operatorNondegeneracySign_fst_eq_linearization] at hg hg'
  exact linearization_formally_selfAdjoint he u hu _ _ hF hF' hc J J' hJ hJ' hg hg'

/-- **Ellipticity.**  The operator is of first order with injective principal symbol.  Let `w`
be a differentiable function and `F` a differentiable triple, and let `J`, `J'` in `L²_1` be
given by `F` and by `w F` with their derivatives.  Then `T J' - w T J` is the class of a
function `g` which at `x` is the principal symbol at the covector `ξ = dw_x` applied to
`F x = (φ, b, f)`, namely `(c(ξ) φ, -ξ × b + 2 f ξ, -2 ξ · b)`, and `g x` is not zero where
`dw_x` and `F x` are not zero. -/
theorem operatorNondegeneracySign_fst_elliptic {w : M → ℝ} {F : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ}
    (hw : MDifferentiable I 𝓘(ℝ) w)
    (hF : MDifferentiable I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) F)
    (J J' : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he))
    (hJ : IsJetOf he J F) (hJ' : IsJetOf he J' fun x => w x • F x) :
    ∃ g : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ,
      (operatorNondegeneracySign he u η).1 c J' -
          ((w : M → ℝ) : (ae (frameVolume e)).Germ ℝ) •
            (operatorNondegeneracySign he u η).1 c J =
        ((g : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
          (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) ∧
      (∀ x, g x = (clifford (fun i => frameDeriv e i w x) (F x).1,
        -crossProduct (fun i => frameDeriv e i w x) (F x).2.1 +
          (2 * (F x).2.2) • fun i => frameDeriv e i w x,
        -2 * ((fun i => frameDeriv e i w x) ⬝ᵥ (F x).2.1))) ∧
      ∀ x, (∃ i, frameDeriv e i w x ≠ 0) → F x ≠ 0 → g x ≠ 0 := by
  rw [operatorNondegeneracySign_fst_eq_linearization]
  exact linearization_elliptic he u _ _ hw hF J J' hJ hJ'

/-! ### Non-degeneracy -/

/-- **The second component is non-degeneracy**, the notion of the library. -/
theorem operatorNondegeneracySign_snd_fst_iff :
    (operatorNondegeneracySign he u η).2.1 c ↔ IsNondegenerate he u η c := by
  show (_ ∧ _ ∧ _ ∧ _) ↔ _
  rw [rolledUp_eq_linearization]
  rfl

/-- **The rolled-up operator is invertible.**  The second component holds for a configuration
`(ψ, A)` exactly when it is a monopole for the perturbation, it is irreducible, its operator
`T_(ψ,A)`, the first component, maps `L²_1` into the square integrable classes, and every square
integrable class is the image of exactly one element of `L²_1`. -/
theorem operatorNondegeneracySign_snd_fst_iff_existsUnique :
    (operatorNondegeneracySign he u η).2.1 c ↔ IsMonopole he u η c ∧ IsIrreducible he u c ∧
      (∀ J, (operatorNondegeneracySign he u η).1 c J ∈
          squareIntegrableGerms (frameVolume e) (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) ∧
        ∀ g ∈ squareIntegrableGerms (frameVolume e) (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ),
          ∃! J, (operatorNondegeneracySign he u η).1 c J = g := by
  rw [operatorNondegeneracySign_snd_fst_iff, operatorNondegeneracySign_fst_eq_linearization]
  exact isNondegenerate_iff he u η c

/-- A non-degenerate configuration is an irreducible monopole for the perturbation. -/
theorem isMonopole_and_isIrreducible_of_operatorNondegeneracySign_snd_fst
    (h : (operatorNondegeneracySign he u η).2.1 c) : IsMonopole he u η c ∧ IsIrreducible he u c :=
  ⟨h.1, h.2.1⟩

/-! ### The sign -/

/-- **The third component is the sign of the library.** -/
theorem operatorNondegeneracySign_snd_snd_eq_monopoleSign :
    (operatorNondegeneracySign he u η).2.2 c = monopoleSign he u c := by
  unfold operatorNondegeneracySign monopoleSign
  dsimp only
  rw [rolledUpPath_eq_linearizationPath]

/-- **The sign is `(-1)` to the power of the spectral flow.**  On a compact manifold, for a
smooth field without zeros: where the path of operators `T_(tψ,A)`, `0 ≤ t ≤ 1`, has the
spectral flow `n`, the sign of the configuration is `(-1) ^ n`. -/
theorem operatorNondegeneracySign_snd_snd_eq_neg_one_pow [CompactSpace M]
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {n : ℤ} (hn : SpectralFlow.IsSpectralFlow (rolledUpPath he u c) 0 1 n) :
    (operatorNondegeneracySign he u η).2.2 c = (-1) ^ n.natAbs := by
  rw [rolledUpPath_eq_linearizationPath] at hn
  rw [operatorNondegeneracySign_snd_snd_eq_monopoleSign]
  exact monopoleSign_eq_neg_one_pow he hu c hn

/-- The sign is `1` or `-1`. -/
theorem operatorNondegeneracySign_snd_snd_eq_one_or_eq_neg_one :
    (operatorNondegeneracySign he u η).2.2 c = 1 ∨
      (operatorNondegeneracySign he u η).2.2 c = -1 := by
  rw [operatorNondegeneracySign_snd_snd_eq_monopoleSign]
  exact monopoleSign_eq_one_or_neg_one he u c

/-- On a compact manifold, for a smooth field without zeros, the sign is `1` exactly when the
spectral flow of the path of operators `T_(tψ,A)`, `0 ≤ t ≤ 1`, is even, and `-1` when it is
odd. -/
theorem operatorNondegeneracySign_snd_snd_eq_one_iff_even [CompactSpace M]
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {n : ℤ} (hn : SpectralFlow.IsSpectralFlow (rolledUpPath he u c) 0 1 n) :
    (operatorNondegeneracySign he u η).2.2 c = 1 ↔ Even n := by
  rw [operatorNondegeneracySign_snd_snd_eq_neg_one_pow hu hn,
    neg_one_pow_eq_one_iff_even (by norm_num), Int.natAbs_even]

/-- **The default on a closed manifold.**  On a compact manifold, for a smooth field without
zeros, the sign is `-1` exactly when the path of operators `T_(tψ,A)`, `0 ≤ t ≤ 1`, has no even
spectral flow: when its spectral flow is odd, and by default when it has none. -/
theorem operatorNondegeneracySign_snd_snd_eq_neg_one_iff [CompactSpace M]
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) :
    (operatorNondegeneracySign he u η).2.2 c = -1 ↔
      ¬ ∃ n : ℤ, SpectralFlow.IsSpectralFlow (rolledUpPath he u c) 0 1 n ∧ Even n := by
  rw [operatorNondegeneracySign_snd_snd_eq_monopoleSign, rolledUpPath_eq_linearizationPath]
  exact monopoleSign_eq_neg_one_iff he hu c

/-- **The sign does not depend on the perturbation**, and neither does the operator. -/
theorem operatorNondegeneracySign_snd_snd_eq_snd_snd :
    (operatorNondegeneracySign he u η).2.2 c = (operatorNondegeneracySign he u η').2.2 c ∧
      (operatorNondegeneracySign he u η).1 c = (operatorNondegeneracySign he u η').1 c :=
  ⟨rfl, rfl⟩

/-- **The sign of a non-degenerate irreducible monopole.**  For such a configuration the
manifold is compact and the field smooth without zeros, so the defaults play no role: where the
path of operators `T_(tψ,A)`, `0 ≤ t ≤ 1`, has the spectral flow `n`, the sign is `(-1) ^ n`. -/
theorem operatorNondegeneracySign_snd_snd_eq_neg_one_pow_of_snd_fst
    (h : (operatorNondegeneracySign he u η).2.1 c) {n : ℤ}
    (hn : SpectralFlow.IsSpectralFlow (rolledUpPath he u c) 0 1 n) :
    (operatorNondegeneracySign he u η).2.2 c = (-1) ^ n.natAbs := by
  have := h.2.1.1
  exact operatorNondegeneracySign_snd_snd_eq_neg_one_pow h.2.1.2.1 hn

/-- **The operators of the path are given by graphs.**  On a Hausdorff, sigma-compact manifold,
such as a closed one, weak derivatives are unique, so the pairs of the class of an element `J`
of `L²_1` and of `T_(tψ,A) J` form the graph of an operator: the operator of the path at `t`
has the class of `J` in its domain and maps it to `T_(tψ,A) J`.  The zero operator, which
stands in for a set of pairs that is no graph, does not occur there. -/
theorem rolledUpPath_apply_sobolevInclusion [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (c : Configuration he)
    (t : ℝ) (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) :
    ∃ h : sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J ∈ (rolledUpPath he u c t).domain,
      rolledUpPath he u c t ⟨sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J, h⟩ =
        rolledUp he u (fun x => t • (c.1 x).1.1) (fun x => (c.1 x).1.2) J := by
  rw [rolledUpPath_eq_linearizationPath, rolledUp_eq_linearization]
  exact linearizationOperator_apply he u _ _ J

/-- **The ends of the path of the sign.**  On a Hausdorff, sigma-compact manifold the operator
at `t = 1` of the path of a configuration `(ψ, A)` has as its graph the set of pairs of the
class of an element `J` of `L²_1` and of its image under the first component, and the operator
at `t = 0` has the graph of the operator of the reducible configuration `(0, A)`. -/
theorem graph_rolledUpPath_one_and_zero [T2Space M] [SigmaCompactSpace M] :
    (rolledUpPath he u c 1).graph =
        LinearMap.range ((sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)).prod
          ((operatorNondegeneracySign he u η).1 c)) ∧
      (rolledUpPath he u c 0).graph =
        LinearMap.range ((sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)).prod
          (rolledUp he u (fun _ => 0) (fun x => (c.1 x).1.2))) := by
  have hgraph : ∀ T : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →ₗ[ℝ]
      (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ),
      (LinearMap.range ((sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)).prod T)).toLinearPMap.graph =
        LinearMap.range ((sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)).prod T) := by
    intro T
    refine Submodule.toLinearPMap_graph_eq _ ?_
    rintro p ⟨J, rfl⟩ h0
    have hJ : J = 0 := sobolevInclusion_injective he (h0.trans (map_zero _).symm)
    rw [hJ]
    exact map_zero _
  constructor
  · have h1 : rolledUpPath he u c 1 =
        (LinearMap.range ((sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)).prod
          ((operatorNondegeneracySign he u η).1 c))).toLinearPMap := by
      unfold rolledUpPath
      simp only [one_smul]
      rfl
    rw [h1]
    exact hgraph _
  · have h0 : rolledUpPath he u c 0 =
        (LinearMap.range ((sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)).prod
          (rolledUp he u (fun _ => 0) (fun x => (c.1 x).1.2)))).toLinearPMap := by
      unfold rolledUpPath
      simp only [zero_smul]
    rw [h0]
    exact hgraph _

/-- **The sign on a compact Hausdorff manifold.**  There the pairs of the class of an element
`J` of `L²_1` and of `T_(tψ,A) J` form the graph of an operator for every `t`, and the sign is
the orientation transport of the path of these operators: for a smooth field without zeros the
sign of `c` is `1` exactly when a path of operators which have these sets of pairs as their
graphs has an even spectral flow.  The zero operator, which stands in for a set of pairs that
is no graph, does not occur. -/
theorem operatorNondegeneracySign_snd_snd_eq_one_iff_exists_graph [T2Space M] [CompactSpace M]
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) :
    (operatorNondegeneracySign he u η).2.2 c = 1 ↔
      ∃ T : ℝ → ((ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →ₗ.[ℝ]
          (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)),
        (∀ t, (T t).graph =
          LinearMap.range ((sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)).prod
            (rolledUp he u (fun x => t • (c.1 x).1.1) (fun x => (c.1 x).1.2)))) ∧
        ∃ n : ℤ, SpectralFlow.IsSpectralFlow T 0 1 n ∧ Even n := by
  have hgraph : ∀ t, (linearizationPath he u c t).graph =
      LinearMap.range ((sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)).prod
        (rolledUp he u (fun x => t • (c.1 x).1.1) (fun x => (c.1 x).1.2))) := fun t => by
    rw [rolledUp_eq_linearization]
    unfold linearizationPath linearizationOperator
    refine Submodule.toLinearPMap_graph_eq _ ?_
    rintro p ⟨J, rfl⟩ h0
    have hJ : J = 0 := sobolevInclusion_injective he (h0.trans (map_zero _).symm)
    rw [hJ]
    exact map_zero _
  rw [operatorNondegeneracySign_snd_snd_eq_monopoleSign, monopoleSign_eq_one_iff]
  constructor
  · rintro ⟨-, -, n, hn, hev⟩
    exact ⟨linearizationPath he u c, hgraph, n, hn, hev⟩
  · rintro ⟨T, hT, n, hn, hev⟩
    have hTeq : T = linearizationPath he u c :=
      funext fun t => LinearPMap.eq_of_eq_graph ((hT t).trans (hgraph t).symm)
    rw [hTeq] at hn
    exact ⟨inferInstance, hu, n, hn, hev⟩

/-- **A default, outside the setting of the source.**  On a manifold which is not compact, such
as flat space, every configuration has the sign `-1`. -/
theorem operatorNondegeneracySign_snd_snd_eq_neg_one_of_noncompactSpace [NoncompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (c : Configuration he) :
    (operatorNondegeneracySign he u η).2.2 c = -1 := by
  rw [operatorNondegeneracySign_snd_snd_eq_monopoleSign]
  exact monopoleSign_eq_neg_one_of_noncompactSpace he u c

/-- **A default, outside the setting of the source.**  For a field with a zero, which defines
no spin-c structure, every configuration has the sign `-1`. -/
theorem operatorNondegeneracySign_snd_snd_eq_neg_one_of_eq_zero {x : M} (hx : u x = 0) :
    (operatorNondegeneracySign he u η).2.2 c = -1 := by
  rw [operatorNondegeneracySign_snd_snd_eq_monopoleSign]
  exact monopoleSign_eq_neg_one_of_eq_zero he hx c

/-- **Closed manifolds only.**  On a manifold which is not compact, such as flat space, no
configuration is a non-degenerate irreducible monopole. -/
theorem not_operatorNondegeneracySign_snd_fst_of_noncompactSpace [NoncompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (c : Configuration he) :
    ¬ (operatorNondegeneracySign he u η).2.1 c := by
  rw [operatorNondegeneracySign_snd_fst_iff]
  exact not_isNondegenerate_of_noncompactSpace he u η c

/-- **Reducible configurations are degenerate.**  On a non-empty Hausdorff manifold a
configuration whose spinor vanishes almost everywhere is not non-degenerate, for any
perturbation. -/
theorem not_operatorNondegeneracySign_snd_fst_of_ae_eq_zero [T2Space M] [Nonempty M]
    (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (c : Configuration he)
    (hc : ∀ᵐ x ∂frameVolume e, (c.1 x).1.1 = 0) :
    ¬ (operatorNondegeneracySign he u η).2.1 c := by
  rw [operatorNondegeneracySign_snd_fst_iff]
  exact not_isNondegenerate_of_ae_eq_zero he u η c hc

/-- **Gauge invariance.**  On a compact Hausdorff manifold let `u` be a nowhere vanishing field
with smooth direction.  If a smooth function `γ` of modulus one carries the configuration `c` to
`c'`, then `c'` is non-degenerate exactly when `c` is, and the two configurations have the same
sign: the operators along the two paths are conjugate under multiplication by `γ⁻¹`. -/
theorem operatorNondegeneracySign_iff_of_gaugeCarries_of_contMDiff [T2Space M] [CompactSpace M]
    (hu : ∀ x, u x ≠ 0) (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {γ : M → ℂ}
    (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) (hγ1 : ∀ x, ‖γ x‖ = 1) {c c' : Configuration he}
    (h : GaugeCarries he u γ c c') :
    ((operatorNondegeneracySign he u η).2.1 c' ↔ (operatorNondegeneracySign he u η).2.1 c) ∧
      (operatorNondegeneracySign he u η).2.2 c' = (operatorNondegeneracySign he u η).2.2 c := by
  simp only [operatorNondegeneracySign_snd_fst_iff,
    operatorNondegeneracySign_snd_snd_eq_monopoleSign]
  exact ⟨isNondegenerate_iff_of_gaugeCarries_of_contMDiff hu hdir hγ hγ1 h,
    monopoleSign_eq_of_gaugeCarries_of_contMDiff hu hdir hγ hγ1 h⟩

end General

section Torus

open Manifold.FlatTorus

/-- **Values of the operator on a closed manifold.**  On the flat three-torus with the spin-c
structure of the third coordinate field, the operator of the constant configuration
`(ψ₀, A₀ + i a₀)` takes the constant triple `p = (φ, b, f)` to the constant triple given by the
part of order zero of `T`:
`((1/2) c(i a₀) φ + (1/2) c(i b) ψ₀ - (i f) ψ₀, q(ψ₀, φ) / i, -Im ⟨φ, ψ₀⟩)`. -/
theorem operatorNondegeneracySign_fst_torusConstJet
    (η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ) (ψ₀ : ℍ[ℝ])
    (a₀ : Fin 3 → ℝ) (p : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    (operatorNondegeneracySign isLocalFrameOn_torusFrame (torusFrame 2) η).1
        (torusConstJet (d := 3) ((ψ₀, a₀) : ℍ[ℝ] × (Fin 3 → ℝ))) (torusConstJet p) =
      ((fun _ => (-((1 / 2 : ℝ) • (imQ a₀ * p.1 * imQ (Pi.single 2 1)))
            - (1 / 2 : ℝ) • (imQ p.2.1 * ψ₀ * imQ (Pi.single 2 1))
            + p.2.2 • (ψ₀ * imQ (Pi.single 2 1)),
          fun k => (quadraticPolar (Pi.single 2 1) ψ₀ p.1 (Pi.single k 1)).im,
          -(spinorInner (Pi.single 2 1) p.1 ψ₀).im) :
        FlatTorus 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
        (ae (frameVolume (torusFrame (d := 3)))).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) := by
  rw [operatorNondegeneracySign_fst_eq_of_ae_eq (ψ := fun _ => ψ₀) (a := fun _ => a₀)
    ((torusConstJet_ae (d := 3) ((ψ₀, a₀) : ℍ[ℝ] × (Fin 3 → ℝ))).mono fun _ hx => by rw [hx])]
  exact linearization_torusConstJet ψ₀ a₀ p

/-- **The kernel at the trivial configuration.**  On the flat three-torus the operator of the
configuration with vanishing spinor and the base gauge field vanishes exactly on the constant
triples, the harmonic spinors, the harmonic one-forms and the constant functions: a kernel of
dimension eight. -/
theorem operatorNondegeneracySign_fst_torusConstJet_zero_eq_zero_iff
    (η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ)
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (isLocalFrameOn_torusFrame (d := 3)))) :
    (operatorNondegeneracySign isLocalFrameOn_torusFrame (torusFrame 2) η).1
        (torusConstJet (d := 3) ((0, 0) : ℍ[ℝ] × (Fin 3 → ℝ))) J = 0 ↔
      ∃ p : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ, J = torusConstJet p := by
  rw [operatorNondegeneracySign_fst_eq_of_ae_eq (ψ := fun _ => 0) (a := fun _ => 0)
    ((torusConstJet_ae (d := 3) ((0, 0) : ℍ[ℝ] × (Fin 3 → ℝ))).mono fun _ hx => by rw [hx])]
  exact linearization_torusFrame_zero_eq_zero_iff J

/-- **An injective operator.**  On the flat three-torus the operator of the constant
configuration with spinor `1` and the base gauge field is injective on `L²_1`. -/
theorem injective_operatorNondegeneracySign_fst_torusConstJet_one
    (η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ) :
    Function.Injective ((operatorNondegeneracySign isLocalFrameOn_torusFrame (torusFrame 2) η).1
      (torusConstJet (d := 3) ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ)))) := by
  rw [operatorNondegeneracySign_fst_eq_of_ae_eq (ψ := fun _ => 1) (a := fun _ => 0)
    ((torusConstJet_ae (d := 3) ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ))).mono fun _ hx => by rw [hx])]
  exact linearization_torusFrame_one_injective

/-- **The path starts at an operator with kernel.**  On the flat three-torus the operator at
`t = 0` of the path of the constant configuration with spinor `1` and the base gauge field is
`T_(0,A₀)`, and the class of the constant triple `(0, 0, 1)`, the constant function `1`, is a
non-zero element of its kernel.  The spectral flow `-4` of this path counts the eigenvalue zero
at the start as non-negative: four of the eight eigenvalues which start at zero become
negative. -/
theorem eigenspace_rolledUpPath_torusConstJet_one_zero_ne_bot :
    SpectralFlow.eigenspace (rolledUpPath (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (torusConstJet ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ))) 0) 0 ≠ ⊥ := by
  rw [rolledUpPath_eq_linearizationPath]
  have hne : (ae (frameVolume (torusFrame (d := 3)))).NeBot :=
    ae_neBot.mpr frameVolume_torusFrame_ne_zero
  have hae := torusConstJet_ae (d := 3) ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ))
  have hop : linearizationPath (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (torusConstJet ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ))) 0 =
      linearizationOperator (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
        (fun _ => 0) (fun _ => 0) := by
    unfold linearizationPath linearizationOperator
    rw [linearization_congr_ae (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (ψ := fun _ => 0) (a := fun _ => 0)
      (ψ' := fun x => (0 : ℝ) • ((torusConstJet (d := 3) ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ))).1 x).1.1)
      (a' := fun x => ((torusConstJet (d := 3) ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ))).1 x).1.2) ?_ ?_]
    · exact ae_of_all _ fun x => (zero_smul ℝ _).symm
    · filter_upwards [hae] with x hx
      rw [hx]
  rw [hop]
  intro hbot
  have hmem : sobolevInclusion isLocalFrameOn_torusFrame (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
      (torusConstJet (d := 3) ((0, 0, 1) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) ∈
      SpectralFlow.eigenspace (linearizationOperator (isLocalFrameOn_torusFrame (d := 3))
        (torusFrame 2) (fun _ => 0) (fun _ => 0)) 0 := by
    rw [mem_eigenspace_linearizationOperator]
    refine ⟨_, rfl, ?_⟩
    rw [zero_smul]
    exact (linearization_torusFrame_zero_eq_zero_iff _).2 ⟨_, rfl⟩
  rw [hbot, Submodule.mem_bot, sobolevInclusion_eq_of_ae_eq _ _
    (torusConstJet_ae (d := 3) ((0, 0, 1) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))] at hmem
  obtain ⟨x, hx⟩ := (Filter.Germ.coe_eq.mp (hmem.trans Filter.Germ.coe_zero.symm)).exists
  simpa using congrArg (fun v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => v.2.2) hx

/-- **A non-degenerate monopole and its sign.**  On the flat three-torus with the spin-c
structure of the third coordinate field, the constant configuration with spinor `1` and the base
gauge field is a non-degenerate irreducible monopole for the perturbation
`(1 / 4) • θ⁰ ∧ θ¹`, and its sign is `1`: the spectral flow of its path of operators is the even
number `-4`. -/
theorem operatorNondegeneracySign_torusConstJet_one :
    (operatorNondegeneracySign (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
        (frameTwoForm isLocalFrameOn_torusFrame fun _ => ![0, 0, 1 / 4])).2.1
        (torusConstJet ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ))) ∧
      SpectralFlow.IsSpectralFlow
        (rolledUpPath (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
          (torusConstJet ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ)))) 0 1 (-4) ∧
      (operatorNondegeneracySign (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
        (frameTwoForm isLocalFrameOn_torusFrame fun _ => ![0, 0, 1 / 4])).2.2
        (torusConstJet ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ))) = 1 := by
  rw [operatorNondegeneracySign_snd_fst_iff, rolledUpPath_eq_linearizationPath,
    operatorNondegeneracySign_snd_snd_eq_monopoleSign]
  exact ⟨isNondegenerate_torusConstJet_one,
    isSpectralFlow_linearizationPath_torusConstJet_one.1, monopoleSign_torusConstJet_one⟩

/-- **The perturbation matters for non-degeneracy and not for the sign.**  The same
configuration is not non-degenerate for the unperturbed equations, which it does not solve; its
sign is still `1`. -/
theorem operatorNondegeneracySign_zero_torusConstJet_one :
    ¬ (operatorNondegeneracySign (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) 0).2.1
        (torusConstJet ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ))) ∧
      (operatorNondegeneracySign (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) 0).2.2
        (torusConstJet ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ))) = 1 := by
  rw [operatorNondegeneracySign_snd_fst_iff, operatorNondegeneracySign_snd_snd_eq_monopoleSign]
  exact ⟨not_isNondegenerate_zero_torusConstJet_one, monopoleSign_torusConstJet_one⟩

/-- On the flat three-torus with the spin-c structure of the third coordinate field no
configuration is a non-degenerate irreducible monopole of the unperturbed equations: every
solution has a spinor which vanishes almost everywhere. -/
theorem not_operatorNondegeneracySign_snd_fst_zero_torusFrame
    (c : Configuration (isLocalFrameOn_torusFrame (d := 3))) :
    ¬ (operatorNondegeneracySign (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) 0).2.1 c := by
  rw [operatorNondegeneracySign_snd_fst_iff]
  exact not_isNondegenerate_zero_torusFrame c

/-- **A sign without non-degeneracy.**  The constant configuration of the flat three-torus with
vanishing spinor and the base gauge field has the sign `1`, for every perturbation, although it
is not a non-degenerate monopole: it is reducible.  The sign is defined for all configurations,
and it is used for the non-degenerate irreducible monopoles. -/
theorem operatorNondegeneracySign_torusConstJet_zero
    (η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ) :
    ¬ (operatorNondegeneracySign isLocalFrameOn_torusFrame (torusFrame 2) η).2.1
        (torusConstJet (d := 3) ((0, 0) : ℍ[ℝ] × (Fin 3 → ℝ))) ∧
      (operatorNondegeneracySign isLocalFrameOn_torusFrame (torusFrame 2) η).2.2
        (torusConstJet (d := 3) ((0, 0) : ℍ[ℝ] × (Fin 3 → ℝ))) = 1 := by
  rw [operatorNondegeneracySign_snd_fst_iff, operatorNondegeneracySign_snd_snd_eq_monopoleSign]
  exact ⟨not_isNondegenerate_torusConstJet_zero η 0, monopoleSign_torusConstJet_zero⟩

end Torus

section HalfTurn

open Manifold.HalfTurn

/-- **A sign `-1`.**  On the half-turn manifold the path of operators of the constant
configuration with spinor `1 / 4` and gauge field `A₀ + 8 i θ¹` has the odd spectral flow `-1`,
and the sign of this configuration is `-1`. -/
theorem operatorNondegeneracySign_snd_snd_halfTurnConstJet
    (η : (x : HalfTurn) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) :
    SpectralFlow.IsSpectralFlow
        (rolledUpPath isLocalFrameOn_frame (frame 1)
          (halfTurnConstJet (((1 / 4 : ℝ) • (1 : ℍ[ℝ]), ![0, 8, 0]) : ℍ[ℝ] × (Fin 3 → ℝ))))
        0 1 (-1) ∧
      (operatorNondegeneracySign isLocalFrameOn_frame (frame 1) η).2.2
        (halfTurnConstJet (((1 / 4 : ℝ) • (1 : ℍ[ℝ]), ![0, 8, 0]) : ℍ[ℝ] × (Fin 3 → ℝ))) = -1 := by
  rw [rolledUpPath_eq_linearizationPath, operatorNondegeneracySign_snd_snd_eq_monopoleSign]
  exact ⟨isSpectralFlow_linearizationPath_halfTurnConstJet.1, monopoleSign_halfTurnConstJet⟩

end HalfTurn

end SeibergWitten
