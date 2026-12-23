import Canon.Topology.Grassmannian
import Canon.Bordism.Higher.PBordSimplex
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.UnitInterval

/-!
# Framed submanifolds of a framed manifold

Let `X` be a smooth manifold, possibly with boundary or corners, of dimension `m`, and let `τ` be
an `n`-framing of `X`: an isomorphism of the stabilised tangent bundle `TX ⊕ W` with the trivial
bundle of fibre `V`, where `V` is a Euclidean space of dimension `n` and `W` one of dimension
`n - m`.  A submanifold `M₀` of `X` of codimension `c`, transverse to the boundary and the
corners, has a *Gauss map* to the Grassmannian of `c`-planes of `V`: the point `x` goes to the
orthogonal complement of `τ_x (T_x M₀ ⊕ W)`, the plane that the framing makes of the normal space
of `M₀` at `x`.  A framing of `M₀` is a homotopy from the Gauss map to a constant map.  These are
the `k`-framed submanifolds of the framed manifold `X`, with `k = n - c`, out of which the higher
categories of framed tangles are built.

## Main definitions

* `HigherTangle.IsLocalEquationAt I M₀ x F`: in the chart of `X` at `x`, the subset `M₀` is near
  `x` the zero set of the smooth map `F`, whose derivative is onto along the stratum of `x`.
* `HigherTangle.tangentSpaceAt I M₀ x`: the tangent space of `M₀` at `x`, a subspace of the
  tangent space of `X` at `x`.
* `HigherTangle.StableFraming I X W V`: the trivialisations of `TX ⊕ W` with fibre `V`.
* `HigherTangle.StableFraming.equivAt τ x`: the isomorphism of `T_x X × W` with `V` at `x`.
* `HigherTangle.StableFraming.gaussPlane`: the value of the Gauss map at a point.
* `HigherTangle.Framing τ c M₀ P₀`: the framings of the codimension-`c` submanifold `M₀` of `X`
  with base plane `P₀`.
* `HigherTangle.StableFraming.const I e`: the constant framing of a model space.
* `HigherTangle.StableFraming.self E`: the framing of a vector space `E` by itself.
* `HigherTangle.fibre M s`: the fibre of a family of subsets of `ℝ^r × ℝ^d` over a point of the
  extended simplex, as a subset of the Euclidean space `ℝ^(r+d)`.
* `HigherTangle.basePlane r e n`: the coordinate plane `ℝ^r × ℝ^e × 0` of `ℝ^r × ℝ^(e+n)`, the
  base plane of the framings of tangles.
-/

open scoped Manifold ContDiff

namespace HigherTangle

section Ambient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- The map `F : E → ℝ^c` is, in the chart of `X` at `x`, a local equation at `x` of the subset
`M₀` of `X` that is transverse to the boundary and the corners.  Write `p` for the point of the
model vector space `E` that the chart at `x` assigns to `x`.  The conditions are: `F` is smooth;
on some open neighbourhood of `p`, the points of the chart that correspond to points of `M₀` are
exactly the points of the chart at which `F` vanishes; and every `w` in `ℝ^c` is the derivative of
`F` at `p` along a vector `v` such that both `v` and `-v` lie in the tangent cone at `p` of the
range of the model.  Such vectors `v` are the directions of the stratum of `X` through `x`: all
vectors at an interior point, where the condition says that the derivative is onto, and the
vectors tangent to the boundary at a point of the smooth part of the boundary. -/
def IsLocalEquationAt (M₀ : Set X) (x : X) {c : ℕ} (F : E → Fin c → ℝ) : Prop :=
  ContDiff ℝ ∞ F ∧
    (∀ w : Fin c → ℝ, ∃ v : E, v ∈ posTangentConeAt (Set.range I) (extChartAt I x x) ∧
      -v ∈ posTangentConeAt (Set.range I) (extChartAt I x x) ∧
      fderiv ℝ F (extChartAt I x x) v = w) ∧
    ∃ U : Set E, IsOpen U ∧ extChartAt I x x ∈ U ∧
      (extChartAt I x).symm ⁻¹' M₀ ∩ (extChartAt I x).target ∩ U =
        F ⁻¹' {0} ∩ (extChartAt I x).target ∩ U

/-- The tangent space at the point `x` of a subset `M₀` of the manifold `X`, as a linear subspace
of the tangent space of `X` at `x`: the tangent vectors killed by the derivative, at the point of
the chart at `x` that corresponds to `x`, of every local equation of `M₀` at `x` that is
transverse to the boundary and the corners.  The notion is meant for the points near which `M₀`
is a submanifold of this kind; at a point with no such local equation the value is the whole
tangent space of `X`. -/
noncomputable def tangentSpaceAt (M₀ : Set X) (x : X) : Submodule ℝ (TangentSpace I x) :=
  ⨅ (c : ℕ) (F : E → Fin c → ℝ) (_ : IsLocalEquationAt I M₀ x F),
    LinearMap.ker (fderiv ℝ F (extChartAt I x x) : E →ₗ[ℝ] Fin c → ℝ)

variable [IsManifold I ∞ X] {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V]

variable (X W V) in
/-- The framings of the manifold `X` stabilised by the vector space `W`, with values in the vector
space `V`: the trivialisations of the vector bundle `TX ⊕ W` over `X` with fibre `V`.  Such a
framing `τ` gives a linear isomorphism `τ x` of `T_x X × W` with `V` for every point `x` of `X`,
such that the image of `(v, w)`, with `v` a tangent vector of `X`, depends continuously on `v`
and `w`, and the preimage of `u` at the point `x` depends continuously on `x` and `u`.  For `X` of
dimension `m`, `W = ℝ^(n-m)` and `V = ℝ^n` these are the `n`-framings of `X`. -/
abbrev StableFraming [NormedSpace ℝ V] : Type _ :=
  {τ : ∀ x : X, (TangentSpace I x × W) ≃L[ℝ] V //
    (Continuous fun p : TangentBundle I X × W => τ p.1.proj (p.1.2, p.2)) ∧
      Continuous fun p : X × V =>
        ((⟨p.1, ((τ p.1).symm p.2).1⟩ : TangentBundle I X), ((τ p.1).symm p.2).2)}

variable {I} in
/-- The isomorphism of `T_x X × W` with `V` that the framing `τ` gives at the point `x`. -/
abbrev StableFraming.equivAt [NormedSpace ℝ V] (τ : StableFraming I X W V) (x : X) :
    (TangentSpace I x × W) ≃L[ℝ] V :=
  τ.1 x

variable {I} [InnerProductSpace ℝ V]

/-- The value at the point `x` of the Gauss map of the subset `M₀` of the manifold `X` with
stable framing `τ`: the orthogonal complement in `V` of the image under `τ_x` of the vectors
`(v, w)` with `v` tangent to `M₀` at `x` and `w` arbitrary in the stabilising space.  For a
submanifold `M₀` of codimension `c` it is a plane of dimension `c`, which `τ_x` followed by the
orthogonal projection identifies with the normal space of `M₀` in `X` at `x`. -/
noncomputable def StableFraming.gaussPlane (τ : StableFraming I X W V) (M₀ : Set X) (x : X) :
    Submodule ℝ V :=
  (((tangentSpaceAt I M₀ x).prod ⊤).map (τ.equivAt x : TangentSpace I x × W →ₗ[ℝ] V))ᗮ

/-- A framing of a subset `M₀` of the manifold `X`, with stable framing `τ` valued in the
Euclidean space `V`, as a submanifold of codimension `c`, with base plane `P₀`.  It consists of
the fact that `M₀` is a smooth submanifold of `X` of codimension `c` that meets the boundary and
the corners of `X` transversely (each of its points has, in the chart at the point, a transverse
local equation with values in `ℝ^c`) and of a nullhomotopy of the Gauss map of `M₀`: a continuous
map `h` from `M₀ × [0, 1]` to the Grassmannian of `c`-planes of `V` such that `h (x, 0)` is the
Gauss plane of `M₀` at `x`, the orthogonal complement of the image under `τ_x` of the stabilised
tangent space of `M₀` at `x`, and `h (x, 1)` is the plane `P₀`, for every point `x` of `M₀`.  With
`V` of dimension `n` and `c = n - k`, a subset with such a framing is a `k`-framed submanifold of
the `n`-framed manifold `X`.

See more: lurie-classification-tft-cobordism-hypothesis p.105
Convention: n is the dimension of V and k = n - c; the Gauss map sends x to the orthogonal complement in V of τ_x(T_x M₀ × W), a c-plane; the nullhomotopy ends at a prescribed plane P₀; near each point M₀ is the zero set in the chart of a smooth map to ℝ^c with derivative onto along the stratum of the point. -/
structure Framing [FiniteDimensional ℝ V] (τ : StableFraming I X W V) (c : ℕ) (M₀ : Set X)
    (P₀ : Submodule ℝ V) where
  /-- Every point of `M₀` has, in the chart at the point, a local equation with values in `ℝ^c`
  that is transverse to the boundary and the corners. -/
  isSubmanifold : ∀ x ∈ M₀, ∃ F : E → Fin c → ℝ, IsLocalEquationAt I M₀ x F
  /-- The homotopy: a `c`-plane of `V` for each point of `M₀` and each time. -/
  toFun (x : M₀) (t : unitInterval) : RealGrassmannian c V
  /-- The homotopy is continuous in the point and the time together. -/
  continuous_toFun : Continuous fun p : M₀ × unitInterval => toFun p.1 p.2
  /-- At time `0` the plane at `x` is the Gauss plane of `M₀` at `x`. -/
  map_zero : ∀ x : M₀, (toFun x 0).toSubmodule = τ.gaussPlane M₀ x
  /-- At time `1` the plane at every point is the base plane. -/
  map_one : ∀ x : M₀, (toFun x 1).toSubmodule = P₀

end Ambient

/-- The constant framing of a model space `H`, with or without boundary, by a linear isomorphism
`e` of `E × W` with `V`: the tangent space at every point of `H` is the model vector space `E`,
and `e` serves at all points. -/
def StableFraming.const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {W V : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V] (e : (E × W) ≃L[ℝ] V) :
    StableFraming I H W V :=
  ⟨fun _ => e,
    e.continuous.comp
      (((continuous_snd.comp (tangentBundleModelSpaceHomeomorph I).continuous).comp
        continuous_fst).prodMk continuous_snd),
    ((tangentBundleModelSpaceHomeomorph I).symm.continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp (e.symm.continuous.comp continuous_snd)))).prodMk
      (continuous_snd.comp (e.symm.continuous.comp continuous_snd))⟩

/-- The framing of a real normed space `E`, as a manifold modelled on itself, by itself: the
tangent space at every point is `E`, nothing is added to it, and the isomorphism with `E` is the
identity. -/
noncomputable def StableFraming.self (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    StableFraming 𝓘(ℝ, E) E (Fin 0 → ℝ) E :=
  StableFraming.const 𝓘(ℝ, E) (ContinuousLinearEquiv.prodUnique ℝ E (Fin 0 → ℝ))

/-- The fibre over the parameter `s` of a family `M ⊆ ℝ^r × ℝ^d × |Δ^l|_e` over the extended
simplex, as a subset of the Euclidean space `ℝ^(r+d)`: the vectors `v` whose first `r`
coordinates, last `d` coordinates and `s` form a point of `M`. -/
def fibre {r d l : ℕ} (M : Set (HigherBord.Total r d l)) (s : HigherBord.ExtSimplex l) :
    Set (EuclideanSpace ℝ (Fin r ⊕ Fin d)) :=
  {v | (fun i => v (Sum.inl i), fun j => v (Sum.inr j), s) ∈ M}

/-- The coordinate plane `ℝ^r × ℝ^e × 0` of the Euclidean space `ℝ^r × ℝ^(e+n)`: the vectors
whose last `n` coordinates vanish. -/
def basePlane (r e n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) where
  carrier := {v | ∀ j : Fin n, v (Sum.inr (Fin.natAdd e j)) = 0}
  add_mem' ha hb j := by simp [ha j, hb j]
  zero_mem' _ := rfl
  smul_mem' c _ h j := by simp [h j]

end HigherTangle
