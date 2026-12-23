/-
The Witten–Reshetikhin–Turaev invariant of a 3-manifold with a bounding 4-manifold.
-/
import Canon.Manifold.OrientedBoundary
import Canon.Manifold.Signature
import Canon.ReshetikhinTuraev.Invariant

/-!
# The Witten–Reshetikhin–Turaev invariant of a pair `(M, [W])`

The Reshetikhin–Turaev invariant `τ(M)` of a closed oriented 3-manifold is the partition
function of a field theory with an anomaly: the theory is defined on 3-manifolds with an extra
structure, which for a closed 3-manifold `M` may be taken to be the class `[W]`, up to cobordism
relative to `M`, of a compact oriented 4-manifold `W` with boundary `M`.  The class enters
through the signature `σ(W)`, and the value of the theory on the pair is

`τ(M, [W]) = (D Δ⁻¹) ^ σ(W) * τ(M)`,

where `D` is the chosen square root of the dimension of the modular category and
`Δ = ∑_i θ_i⁻¹ (dim V_i)²`.  When `M` is obtained from the 3-sphere by surgery along a framed
link `L` with `m` components and `W` is the trace of the surgery, the 4-ball with 2-handles
attached along `L`, the signature of `W` is that of the linking matrix of `L` and the value is
`D ^ (-m - 1) * ∑_λ (∏_c dim V_(λ c)) * F(L, λ)`: the sum over colourings with no correction.

## Main definitions

* `ReshetikhinTuraev.signatureWeight k θ V D s`: the factor `(D Δ⁻¹) ^ s`.
* `ReshetikhinTuraev.IsPairInvariant k θ D oM j oW z`: the scalar `z` is the value on the pair
  of the 3-manifold with orientation `oM` and the 4-manifold with orientation `oW`, of which the
  3-manifold is the oriented boundary by the map `j`.
-/

universe w v u

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory Limits
open scoped Manifold

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

/-- The weight of the signature `s` for a finite family `V` of objects and a scalar `D`: the
scalar `(D * Δ⁻¹) ^ s`, where `Δ = ∑_i θ_i⁻¹ (dim V_i)²`.  It is the factor by which the value
of the anomalous theory on a closed 3-manifold changes when the signature of a bounding
4-manifold grows by `s`; multiplied with the normalised sum of a surgery presentation whose
linking matrix has signature `s`, which carries the factor `Δ ^ s * D ^ (-s)`, it leaves the
sum over the colourings with the power of `D` that counts the components. -/
noncomputable def signatureWeight {J : Type*} [Fintype J] (θ : 𝟭 C ≅ 𝟭 C) (V : J → C) (D : k)
    (s : ℤ) : k :=
  (D * (braidClosureValue.gaussSumInv k θ V)⁻¹) ^ s

/-- The scalar `z` is the **Witten–Reshetikhin–Turaev invariant of the pair** `(M, [W])` of a
closed oriented 3-manifold `M`, with orientation `oM`, and the class of a compact oriented
4-manifold `W`, with orientation `oW`, whose boundary is `M`, for the modular category `C` with
twist `θ` and the square root `D` of its dimension: the manifold `M` with `oM` is the oriented
boundary of `W` with `oW` by the map `j : M → W` (`Manifold.Orientation.IsBoundary`), and

`z = (D * Δ⁻¹) ^ σ * τ`,

where `τ` is the Reshetikhin–Turaev invariant of `(M, oM)` (`ReshetikhinTuraev.IsInvariant`),
`σ` is the signature of `(W, oW)` (`Manifold.IsSignature`), and `Δ = ∑_a θ_a⁻¹ (dim X_a)²` is
the sum over the isomorphism classes `a` of simple objects of `C`, with chosen representatives
`X_a`.  The 4-manifold enters through its signature only, which its class up to cobordism
relative to `M` determines.

See more: brochier-jordan-snyder-dualizability p.19
See more: schommer-pries-thesis-2d-extended-tqft p.17
See more: schommer-pries-thesis-2d-extended-tqft p.18
See more: egno-tensor-categories p.287
Convention: a relation; no value unless C is modular and D² is its dimension; the value of the anomalous theory on M with the weight σ(W): for the trace of a surgery on a link with m components the plain colouring sum times D^(-m-1), for the 3-sphere in the 4-ball D⁻¹; ∂W is the image of M under j; `0⁻¹ = 0`. -/
def IsPairInvariant (θ : 𝟭 C ≅ 𝟭 C) (D : k) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (oM : Manifold.Orientation I M) {W : Type*} [TopologicalSpace W]
    [ChartedSpace H' W] [IsManifold J 1 W] (j : M → W) (oW : Manifold.Orientation J W)
    (z : k) : Prop :=
  oM.IsBoundary j oW ∧ ∃ (s : ℤ) (τ : k) (_ : Fintype (TensorCat.SimpleClass C)),
    Manifold.IsSignature 1 oW s ∧ IsInvariant k θ D M oM τ ∧
      z = signatureWeight k θ (fun a : TensorCat.SimpleClass C => a.out) D s * τ

end ReshetikhinTuraev
