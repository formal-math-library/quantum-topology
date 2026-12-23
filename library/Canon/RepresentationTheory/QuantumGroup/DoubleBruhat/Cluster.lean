import Canon.RepresentationTheory.QuantumGroup.DoubleBruhat.Basic
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.TensorProduct.Basic

noncomputable section
open Module
open scoped TensorProduct

namespace RatFunc
variable (k : Type*) [Field k]

/-- The bar involution `f(q) ↦ f(q⁻¹)` of `k(q)`, fixing `k`: the lift of `p ↦ p(q⁻¹)`, injective
on `k[q]` since `q⁻¹` is transcendental.
See more: berenstein-zelevinsky-quantum-cluster, §10.2, p. 37, prose.
Catalogue: qt-def-lusztig-bar-involution. -/
def barInvolution : RatFunc k →+* RatFunc k :=
  (liftAlgHom (Polynomial.aeval (X⁻¹ : RatFunc k))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (transcendental_iff_injective.1 fun h =>
        transcendental_X (IsAlgebraic.inv_iff.1 h)))).toRingHom

end RatFunc

namespace Matrix.Realization
variable {I : Type*} [Fintype I] {A : Matrix I I ℤ} {K H : Type*} [Field K] [AddCommGroup H]
  [Module K H] (R : A.Realization K H) (hA : A.IsGeneralizedCartan) (ω : I → Dual K H)
  (i : DoubleWord I)

/-- The weight `γ_k = s_{-i_1} ⋯ s_{-i_k} ω_{|i_k|}` of a double word (`n = k - 1`, 0-based;
`s_{-j} = 1` for `j > 0`). The family `ω` is a parameter, any weights: the source's `ω_j` are
the fundamental weights, which the caller supplies. The double word `i` is any, where the
source works with a more restricted class of double words.
See more: berenstein-zelevinsky-quantum-cluster, §10.1, p. 35, prose.
Catalogue: qt-con-weights-gamma-k-delta-k-and-cluster-quantum-minors-delta-gam. -/
def gammaWeight (n : Fin i.length) : Dual K H :=
  R.partialProduct hA i (-1) 1 ((n : ℕ) + 1) (ω i[n].2)

/-- The weight `δ_k = s_{i_m} ⋯ s_{i_{k+1}} ω_{|i_k|} = (s_{i_{k+1}} ⋯ s_{i_m})⁻¹ ω_{|i_k|}`
(`n = k - 1`, 0-based).
See more: berenstein-zelevinsky-quantum-cluster, §10.1, p. 35, prose.
Catalogue: qt-con-weights-gamma-k-delta-k-and-cluster-quantum-minors-delta-gam. -/
def deltaWeight (n : Fin i.length) : Dual K H :=
  (R.partialProduct hA i 1 ((n : ℕ) + 2) i.length)⁻¹ (ω i[n].2)

end Matrix.Realization

namespace QuantumGroup
variable (k : Type*) [Field k] {I : Type} (A : Matrix I I ℤ) (d : I → ℕ)

/-- Lusztig's bar involution `u ↦ ū` of `U`: the ring endomorphism with `q̄ = q⁻¹` on scalars,
`Ē_i = E_i`, `F̄_i = F_i`, `K̄_i = K_i⁻¹` (so `K̄_μ = K_{-μ}`). The laws determine it on the
generators, hence it is an involutive ring automorphism.
See more: berenstein-zelevinsky-quantum-cluster, §10.2, p. 37, prose.
Catalogue: qt-def-lusztig-bar-involution. -/
structure BarInvolution where
  /-- `u ↦ ū`. -/
  toRingHom : Uvrat k A d →+* Uvrat k A d
  /-- `\overline{c u} = c̄ ū` for `c ∈ k(q)`, with `q̄ = q⁻¹`. -/
  map_algebraMap (c : RatFunc k) :
    toRingHom (algebraMap (RatFunc k) _ c) = algebraMap _ _ (RatFunc.barInvolution k c)
  /-- `Ē_i = E_i`. -/
  map_E (i : I) : toRingHom (UqAt.gen A d (ratParam k) (.E i)) = UqAt.gen A d (ratParam k) (.E i)
  /-- `F̄_i = F_i`. -/
  map_F (i : I) : toRingHom (UqAt.gen A d (ratParam k) (.F i)) = UqAt.gen A d (ratParam k) (.F i)
  /-- `K̄_i = K_i⁻¹`. -/
  map_K (i : I) :
    toRingHom (UqAt.gen A d (ratParam k) (.K i)) = UqAt.gen A d (ratParam k) (.Kinv i)

variable {k A d}

/-- The dual bar involution `f ↦ f̄`, `f̄(u) = \overline{f(ū)}`, on `U^* ⊇ O_q(G)`: additive and
`q ↦ q⁻¹`-semilinear, `\overline{Q f} = Q̄ f̄` for `Q ∈ k(q)`.
See more: berenstein-zelevinsky-quantum-cluster, §10.2, equation (10.7).
Catalogue: qt-def-dual-lusztig-bar-involution-on-the-quantized-coordinate-ring. -/
def BarInvolution.dualBar (B : BarInvolution k A d) :
    (Uvrat k A d → RatFunc k) →ₛₗ[RatFunc.barInvolution k] (Uvrat k A d → RatFunc k) where
  toFun f u := RatFunc.barInvolution k (f (B.toRingHom u))
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_mul _ _ _

variable (k A d) [Fintype I] [DecidableEq I]

/-- The cluster quantum minor `Δ_{γ_k,δ_k} = Δ_{u_{≤k} ω, v_{>k}⁻¹ ω}`, `ω = ω_{|i_k|}`, from the
words `u_{≤k} = s_{-i_1} ⋯ s_{-i_k}` (letters `i_l < 0`, `l ≤ k`) and
`v_{>k}⁻¹ = s_{i_m} ⋯ s_{i_{k+1}}` (letters `i_l > 0`, `l > k`, in decreasing position);
`Δω j = Δ_{ω_j}` (an input, as for `Uvrat.quantumMinor`); `n = k - 1`, 0-based.
That the two words of the body have the products that give `γ_k` and `δ_k`, and that they are
reduced for a double word `i` as in the source (so that (9.10) applies), are statements, not
proved here.
See more: berenstein-zelevinsky-quantum-cluster, §10.1, p. 35, prose.
Catalogue: qt-con-weights-gamma-k-delta-k-and-cluster-quantum-minors-delta-gam. -/
def Uvrat.clusterMinor (i : DoubleWord I) (Δω : I → Uvrat k A d → RatFunc k) (n : Fin i.length) :
    Uvrat k A d → RatFunc k :=
  Uvrat.quantumMinor A d (((i.take ((n : ℕ) + 1)).filter fun a => a.1 = -1).map Prod.snd)
    (((i.drop ((n : ℕ) + 1)).filter fun a => a.1 = 1).map Prod.snd).reverse
    (Pi.single i[n].2 1) (Δω i[n].2)

variable {k A d} {K H : Type*} [Field K] [CharZero K] [AddCommGroup H] [Module K H]
  (R : A.Realization K H) (hA : A.IsGeneralizedCartan)

set_option linter.unusedSimpArgs false in
/-- The induced dual bar involution on `O_q(Ḡ^{u,v})`, `\overline{π_{u,v}(f)} = π_{u,v}(f̄)`. It is
well defined given that `f ↦ f̄` preserves `O_q(G)` (`hO`) and `u ↦ ū` preserves `U_{u,v}` (`hU`),
so that `f ↦ f̄` preserves `J_{u,v}`.
See more: berenstein-zelevinsky-quantum-cluster, §10.2, p. 38, prose.
Catalogue: qt-def-induced-dual-bar-involution-on-o-q-closure-of-g-u-v. -/
def BarInvolution.closedCellDualBar (B : BarInvolution k A d) (u v : R.weylGroup hA)
    (hO : ∀ f ∈ matrixCoefficientSpan A d (ratParam k), B.dualBar f ∈ matrixCoefficientSpan A d (ratParam k))
    (hU : ∀ x ∈ UqAt.doubleBruhatSubspace A d (ratParam k) R hA u v,
      B.toRingHom x ∈ UqAt.doubleBruhatSubspace A d (ratParam k) R hA u v) :
    ClosedDoubleBruhatCell A d (ratParam k) R hA u v →ₛₗ[RatFunc.barInvolution k]
      ClosedDoubleBruhatCell A d (ratParam k) R hA u v :=
  Submodule.mapQ _ _ (LinearMap.codRestrict _ (B.dualBar.comp (matrixCoefficientSpan A d _).subtype)
    fun f => hO f f.2) fun f hf => by
    simp only [Submodule.mem_comap, doubleBruhatIdeal, Submodule.mem_iInf, LinearMap.mem_ker,
      LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.proj_apply] at hf ⊢
    intro x hx
    simp only [LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      BarInvolution.dualBar, LinearMap.coe_mk, AddHom.coe_mk, hf _ hx, hf _ (hU x hx), map_zero]

variable (k)

/-- `k(q^{1/2})`: the field `k(t)`, a `k(q)`-algebra through `q ↦ t²` (`t = q^{1/2}`).
See more: berenstein-zelevinsky-quantum-cluster, §10.3, p. 38-39, prose.
Catalogue: qt-def-scalar-extension-o-q-1-2-g-u-v-and-quantum-subtorus-t-i. -/
def HalfParam : Type _ := RatFunc k

/-- `k(q^{1/2})` is a field.
See more: berenstein-zelevinsky-quantum-cluster, §10.3, p. 38-39, prose.
Catalogue: qt-def-scalar-extension-o-q-1-2-g-u-v-and-quantum-subtorus-t-i. -/
instance : Field (HalfParam k) := inferInstanceAs (Field (RatFunc k))

/-- `k(q) → k(q^{1/2})`, `f(q) ↦ f(t²)`: the map of rational functions induced by `p ↦ p(X²)`.
See more: berenstein-zelevinsky-quantum-cluster, §10.3, p. 38-39, prose.
Catalogue: qt-def-scalar-extension-o-q-1-2-g-u-v-and-quantum-subtorus-t-i. -/
instance : Algebra (RatFunc k) (HalfParam k) :=
  RingHom.toAlgebra (RatFunc.mapAlgHom (Polynomial.expand k 2)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.expand_injective two_pos))).toRingHom

/-- The scalar extension `k(q^{1/2}) ⊗_{k(q)} C` of a `k(q)`-algebra; for `C = O_q(G^{u,v})` this is
`O_{q^{1/2}}(G^{u,v})`.
See more: berenstein-zelevinsky-quantum-cluster, §10.3, p. 38-39, prose.
Catalogue: qt-def-scalar-extension-o-q-1-2-g-u-v-and-quantum-subtorus-t-i. -/
abbrev HalfParamExtension (C : Type*) [Ring C] [Algebra (RatFunc k) C] : Type _ :=
  HalfParam k ⊗[RatFunc k] C

end QuantumGroup
