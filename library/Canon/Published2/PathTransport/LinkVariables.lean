import Canon.Gauge.WilsonLoop

/-!
# Link variables

Lattice gauge theory on a surface replaces a gauge field by finitely many matrices, one for each link
of a graph on the surface: the transport of the field from the start of the link to its end.

## Main definition

* `Published2.PathTransport.linkVariables I A ρ arc`: the link variables of the gauge field `A` in
  the representation `ρ`, for a graph whose links are drawn along the paths `arc`.
-/

open scoped Manifold ContDiff

namespace Published2.PathTransport

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- The **link variables** `U^ρ(i) = P exp ∫ A_ρ` of the gauge field `A` in the representation `ρ`:
the parallel transport of `A_ρ` along the link `i`, from its start to its end. The gauge field is a
one-form with values in the Lie algebra `𝔤` of the structure group, `A_ρ` consists of the matrices
of its values in the representation, and the link `i` is drawn along `arc i`, run over `[0, 1]`. The
links of a fat graph `Γ` on a Riemann surface with marked points, a
`RiemannSurface.OrientedFatGraph`, are drawn along `Γ.arc`. For a group of matrices the defining
representation gives the link variables `U(i)` in the group.

See more: alekseev-grosse-schomerus-i p.8
See more: standard textbooks
Convention: any family of smooth links on a manifold of any dimension, since vertices, cyclic orders and plaquettes play no part in the transport; later factors stand to the right, `k' = k A_ρ`; the field need be neither flat nor smooth, so it may be singular at marked points; a link without a parallel transport has the value `0`, for instance one that is not smooth, so a link with corners is run in such a way that it stops at them. -/
noncomputable def linkVariables (A : (x : M) → TangentSpace I x →ₗ[ℝ] 𝔤)
    (ρ : 𝔤 →ₗ⁅ℝ⁆ Matrix ι ι ℂ) {L : Type*} (arc : L → ℝ → M) (i : L) : Matrix ι ι ℂ :=
  if h : ∃ k, Manifold.IsHolonomy I (Gauge.representationForm I ρ A) 0 1 (arc i) k then
    (h.choose 1).unop
  else 0

end Published2.PathTransport
