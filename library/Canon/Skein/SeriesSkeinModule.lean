/-
The Kauffman bracket skein module of formal power series of framed links.
-/
import Canon.Skein.LinkSpaceSeries
import Canon.Skein.Module
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# The Kauffman bracket skein module `K(M)` over `ℂ[[h]]`

Bullock, Frohman and Kania-Bartoszyńska define the Kauffman bracket skein module of an oriented
3-manifold `M` as a module over the ring `ℂ[[h]]` of formal power series.  One starts from the
module `V[[h]]` of formal power series with coefficients in the vector space `V` with basis the
framed links of `M`, puts `t = e^{h/4}`, and divides by the smallest submodule, closed in the
`h`-adic topology, that contains the skein relations `L + t L₀ + t⁻¹ L∞` and the framing
relations `L ⊔ O + (t² + t⁻²) L`.

## Main definitions

* `Skein.HSeries.t`: the unit `t = e^{h/4}` of `ℂ[[h]]`.
* `Skein.SeriesModule.const x`: the vector `x` as a constant series; the `h`-adic topology of
  `V[[h]]` is an instance.
* `Skein.seriesSkeinSubmodule o`: the closed submodule `S(M)` of relations.
* `Skein.seriesSkeinModule o`: the module `K(M) = V[[h]] / S(M)`, and
  `Skein.seriesSkeinModule.mk o`, the class of a series.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace HSeries

/-- The series `e^{ch} = ∑ cⁿ hⁿ / n!` of `ℂ[[h]]`, for a complex number `c`. -/
def exp (c : ℂ) : HSeries :=
  PowerSeries.rescale c (PowerSeries.exp ℂ)

/-- The series `e^{ch}` and `e^{-ch}` are inverse to each other. -/
theorem exp_mul_exp_neg (c : ℂ) : exp c * exp (-c) = 1 := by
  change PowerSeries.rescale c (PowerSeries.exp ℂ) * PowerSeries.rescale (-c) (PowerSeries.exp ℂ) =
    1
  rw [PowerSeries.exp_mul_exp_eq_exp_add, add_neg_cancel, PowerSeries.rescale_zero_apply,
    PowerSeries.constantCoeff_exp, map_one]

/-- The series `e^{ch}` as a unit of `ℂ[[h]]`, with inverse `e^{-ch}`. -/
def expUnit (c : ℂ) : HSeriesˣ :=
  Units.mkOfMulEqOne (exp c) (exp (-c)) (exp_mul_exp_neg c)

/-- The unit `t = e^{h/4}` of `ℂ[[h]]`. -/
def t : HSeriesˣ :=
  expUnit (1 / 4)

end HSeries

namespace SeriesModule

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The vector `x` of `V` as an element of `V[[h]]`: the series `x + 0 h + 0 h² + ⋯`. -/
def const (x : V) : SeriesModule V := fun n =>
  if n = 0 then x else 0

/-- The `h`-adic topology of the `ℂ[[h]]`-module `V[[h]]`, the adic topology of the ideal `(h)`:
the submodules `hⁿ V[[h]]`, `n ≥ 0`, form a basis of neighbourhoods of `0`. -/
instance instTopologicalSpace : TopologicalSpace (SeriesModule V) :=
  (Ideal.span {HSeries.h}).adicModuleTopology (SeriesModule V)

end SeriesModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The framed link `L` as an element of `ℂ ℒ_M[[h]]`: the constant series of the basis vector
of its isotopy class. -/
def linkSeries (L : FramedLink I M) : SeriesModule (LinkSpace I M) :=
  SeriesModule.const (Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L) 1)

/-- The relations of the Kauffman bracket skein module in `ℂ ℒ_M[[h]]`, with `t = e^{h/4}`: the
skein relations `L + t L₀ + t⁻¹ L∞`, one for each skein triple `(L, L₀, L∞)` of framed links, and
the framing relations `L ⊔ O + (t² + t⁻²) L`, one for each framed link `L` and each union
`L ⊔ O` of `L` with a trivial framed knot. -/
def seriesSkeinRelators (o : Manifold.Orientation I M) : Set (SeriesModule (LinkSpace I M)) :=
  {x | ∃ L L0 Li : FramedLink I M, IsSkeinTriple o L L0 Li ∧
      x = linkSeries L + (HSeries.t : HSeries) • linkSeries L0 +
        ((HSeries.t⁻¹ : HSeriesˣ) : HSeries) • linkSeries Li} ∪
    {x | ∃ L L' : FramedLink I M, IsTrivialUnion o L L' ∧
      x = linkSeries L' +
        ((HSeries.t : HSeries) ^ 2 + ((HSeries.t⁻¹ : HSeriesˣ) : HSeries) ^ 2) • linkSeries L}

/-- The submodule `S(M)` of `ℂ ℒ_M[[h]]`: the smallest `ℂ[[h]]`-submodule that is closed in the
`h`-adic topology and contains all skein relations and all framing relations. -/
def seriesSkeinSubmodule (o : Manifold.Orientation I M) :
    Submodule HSeries (SeriesModule (LinkSpace I M)) :=
  sInf {S | IsClosed (S : Set (SeriesModule (LinkSpace I M))) ∧ seriesSkeinRelators o ⊆ S}

/-- The Kauffman bracket skein module `K(M)` of the oriented manifold `M`, as a module over the
ring `ℂ[[h]]` of formal power series.  Let `V` be the complex vector space with basis the framed
links of `M` up to isotopy, the empty link among them, and `V[[h]]` the `ℂ[[h]]`-module of formal
power series with coefficients in `V`.  With `t = e^{h/4}`, the module `K(M)` is the quotient of
`V[[h]]` by the smallest submodule `S(M)`, closed in the `h`-adic topology, that contains

* the skein relations `L + t L₀ + t⁻¹ L∞`, for framed links `L`, `L₀`, `L∞` that coincide
  outside a ball and are a crossing, its `0`-smoothing and its `∞`-smoothing inside it
  (`Skein.IsSkeinTriple`), and
* the framing relations `L ⊔ O + (t² + t⁻²) L`, for a framed link `L` and its union `L ⊔ O`
  with an unknotted, unlinked component of framing `0` (`Skein.IsTrivialUnion`).

See more: bullock-frohman-kania-bartoszynska-understanding p.3
See more: bullock-frohman-kania-bartoszynska-understanding p.4
Convention: the source takes a compact oriented 3-manifold; the module is formed in the same way for every oriented smooth manifold, in which skein triples and trivial components exist only in dimension three; which smoothing of a crossing is `L₀` and which is `L∞` is fixed as in `Skein.IsSkeinTriple`, so that with `A = -t` the relations are those of `Skein.SkeinModule`. -/
def seriesSkeinModule (o : Manifold.Orientation I M) : ModuleCat HSeries :=
  ModuleCat.of HSeries (SeriesModule (LinkSpace I M) ⧸ seriesSkeinSubmodule o)

/-- The class in `K(M)` of a formal power series of framed links. -/
def seriesSkeinModule.mk (o : Manifold.Orientation I M) :
    SeriesModule (LinkSpace I M) →ₗ[HSeries] seriesSkeinModule o :=
  (seriesSkeinSubmodule o).mkQ

end Skein
