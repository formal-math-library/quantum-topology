/-
Pure gauge connections of a group of matrices.
-/
import Canon.Gauge.Connection
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Pure gauge connections

Let `M` be a smooth manifold and `G` a group of matrices, given as a submonoid of a real normed
algebra `𝔸`.  A smooth map `g` from `M` to `G` pulls the Maurer–Cartan form of `G` back to the
one-form `g⁻¹ dg` on `M`.  This is the connection to which `g` carries the trivial connection, a
connection that is pure gauge.  A flat connection is pure gauge on small open sets.

## Main definitions

* `Published2.GaugeTheory.pureGauge I g`: the one-form `g⁻¹ dg`.
* `Published2.GaugeTheory.IsPureGaugeOn I G A U g`: on the open set `U` the one-form `A` is
  `g⁻¹ dg` for the smooth map `g` from `U` to `G`.
-/

noncomputable section

namespace Published2.GaugeTheory

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The **pure gauge** connection form `g⁻¹ dg` of a smooth map `g` from the manifold `M` to a group
of matrices, the pull-back by `g` of the Maurer–Cartan form of the group: on a tangent vector `v`
at the point `x` its value is `(g x)⁻¹ * dg v`, for the derivative `dg` of `g` as a map to the
algebra of matrices.

See more: freed-classical-chern-simons p.9
See more: standard textbooks
Convention: meant where `g` is differentiable with an invertible value; elsewhere the derivative or the inverse is replaced by zero, and so is the form. -/
def pureGauge (g : M → 𝔸) (x : M) : TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) 𝔸 (0 : Fin 1)
    (ContinuousLinearMap.mul ℝ 𝔸 (Ring.inverse (g x)) ∘L mvfderiv I g x)

/-- The one-form `A` on the manifold `M`, such as a connection on the trivial principal `G`-bundle
for a group `G` of matrices, is **pure gauge on the open set** `U`, by the map `g`: the map `g` is
smooth on `U` with values in `G`, and `A = g⁻¹ dg` there.  Such a `g` is a primitive of `A` on `U`,
or a local gauge; every flat connection has one near each point.

See more: standard textbooks
Convention: the values of `g` on `U` are invertible elements of the submonoid `G` with their inverses in `G`; the values of `g` and `A` elsewhere play no part; the source takes a contractible patch `U`. -/
structure IsPureGaugeOn (G : Submonoid 𝔸) (A : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸)
    (U : Set M) (g : M → 𝔸) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen U
  /-- The map is smooth on the set. -/
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, 𝔸) ∞ g U
  /-- The values of the map are invertible. -/
  isUnit : ∀ x ∈ U, IsUnit (g x)
  /-- The values of the map lie in the group. -/
  mem : ∀ x ∈ U, g x ∈ G
  /-- The inverses of the values of the map lie in the group. -/
  inverse_mem : ∀ x ∈ U, Ring.inverse (g x) ∈ G
  /-- The form is pure gauge. -/
  eq_pureGauge : ∀ x ∈ U, A x = pureGauge I g x

end Published2.GaugeTheory
