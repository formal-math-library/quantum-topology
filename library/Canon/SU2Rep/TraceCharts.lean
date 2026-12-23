/-
Trace functions on the space of `SU(2)`-representations and the smooth structure that they define
on its irreducible locus.
-/
import Canon.SU2Rep.RepSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Trace charts on the irreducible locus

Every element `γ` of a group `Γ` gives a real function on the representation space of `Γ`: the
class of `ρ` goes to the trace of `ρ γ`.  On the irreducible locus these trace functions serve
as local coordinates.  A *trace chart* is a homeomorphism from an open subset of the irreducible
locus onto an open subset of `ℝⁿ` whose `n` coordinates are trace functions and in which every
trace function is smooth.  Two trace charts are smoothly compatible, so when they cover the
irreducible locus it is a smooth manifold of dimension `n`, in exactly one way.

## Main definitions

* `SU2Rep.RepSpace.trace γ`: the trace function of `γ` on the representation space.
* `SU2Rep.HasTraceCharts.IsTraceChart e`: the local homeomorphism `e` is a trace chart.
* `SU2Rep.HasTraceCharts Γ n`: the irreducible locus of `Γ` is covered by trace charts with
  values in `ℝⁿ`.  Under this assumption the file gives the irreducible locus its structure of
  smooth manifold modelled on `ℝⁿ`.
-/

open Matrix
open scoped Manifold ContDiff

namespace SU2Rep

variable {Γ : Type*} [Group Γ]

/-- The trace function of an element `γ` of `Γ` on the representation space of `Γ`: the class of
a representation `ρ` is sent to the trace of the matrix `ρ γ`.  This trace is a real number, and
it does not change when `ρ` is conjugated: the value of the trace function at a class is the
real number `tr ρ(γ)`, for every representation `ρ` in the class.

See more: marche-santharoubane-asymptotics p.7
See more: charles-marche-multicurves p.5
Convention: the trace itself, with no sign and no normalising factor; since the trace of a matrix of SU(2) is a real number, the value is recorded as the real part of the complex trace. -/
noncomputable def RepSpace.trace (γ : Γ) : RepSpace Γ → ℝ :=
  Quotient.lift (fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => (Matrix.trace (ρ γ).1).re) (by
    rintro ρ σ ⟨g, rfl⟩
    show (Matrix.trace (ρ γ).1).re = (Matrix.trace ((g : Matrix (Fin 2) (Fin 2) ℂ) *
      (ρ γ).1 * (g⁻¹).1)).re
    rw [Matrix.trace_mul_cycle, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, one_mul])

/-- The trace coordinates given by elements `γ 0, …, γ (n - 1)` of `Γ`: the map from the
irreducible locus to `ℝⁿ` whose `i`-th coordinate is the trace function of `γ i`. -/
noncomputable def traceCoord {n : ℕ} (γ : Fin n → Γ) (x : irreducibleLocus Γ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => RepSpace.trace (γ i) x.1

/-- A homeomorphism `e` from an open subset of the irreducible locus of `Γ` onto an open subset
of `ℝⁿ` is a trace chart: its `n` coordinates are the trace functions of `n` elements of `Γ`,
and every trace function, written in the chart, is a smooth function on the image of `e`. -/
def HasTraceCharts.IsTraceChart {n : ℕ}
    (e : OpenPartialHomeomorph (irreducibleLocus Γ) (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∃ γ : Fin n → Γ, ∀ x ∈ e.source, e x = traceCoord γ x) ∧
    ∀ δ : Γ, ContDiffOn ℝ ∞ (fun y => RepSpace.trace δ (e.symm y).1) e.target

variable (Γ) in
/-- The irreducible locus of the representation space of `Γ` is a smooth manifold of dimension
`n` on which the trace functions are smooth and serve as local coordinates: every class of
irreducible representations has an open neighbourhood in the irreducible locus which `n` trace
functions map homeomorphically onto an open subset of `ℝⁿ`, in such a way that every trace
function is a smooth function of these `n`.  The symplectic form that this manifold carries when
`Γ` is a surface group is not part of this notion.

See more: charles-marche-multicurves p.5
See more: marche-santharoubane-asymptotics p.7
Convention: a property of the group: its irreducible locus is a smooth `n`-manifold in charts of `n` trace functions, all trace functions smooth; this structure is unique, so none is chosen; the passage's symplectic form is the separate notion `SU2Rep.goldmanPairing`; an empty locus qualifies for every `n`. -/
class HasTraceCharts (n : ℕ) : Prop where
  /-- Every irreducible class lies in the domain of a trace chart. -/
  exists_chart : ∀ x : irreducibleLocus Γ,
    ∃ e : OpenPartialHomeomorph (irreducibleLocus Γ) (EuclideanSpace ℝ (Fin n)),
      HasTraceCharts.IsTraceChart e ∧ x ∈ e.source

/-- The atlas of all trace charts on the irreducible locus, when they cover it. -/
noncomputable instance instChartedSpaceIrreducibleLocus {n : ℕ} [h : HasTraceCharts Γ n] :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) (irreducibleLocus Γ) where
  atlas := {e | HasTraceCharts.IsTraceChart e}
  chartAt x := Classical.choose (h.exists_chart x)
  mem_chart_source x := (Classical.choose_spec (h.exists_chart x)).2
  chart_mem_atlas x := (Classical.choose_spec (h.exists_chart x)).1

/-- Any two trace charts are smoothly compatible, so the atlas of trace charts makes the
irreducible locus a smooth manifold. -/
instance instIsManifoldIrreducibleLocus {n : ℕ} [HasTraceCharts Γ n] :
    IsManifold (𝓡 n) ∞ (irreducibleLocus Γ) := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have he₁ : HasTraceCharts.IsTraceChart e := he
  have he₂ : HasTraceCharts.IsTraceChart e' := he'
  obtain ⟨⟨γ, hγ⟩, -⟩ := he₂
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, Set.range_id, Set.inter_univ, Set.preimage_id_eq, id_eq]
  have h1 : ContDiffOn ℝ ∞ (fun y => traceCoord γ (e.symm y)) e.target :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.2 fun i => he₁.2 (γ i))
  refine (h1.mono ?_).congr ?_
  · intro y hy
    rw [OpenPartialHomeomorph.trans_source] at hy
    exact hy.1
  · intro y hy
    rw [OpenPartialHomeomorph.trans_source] at hy
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    exact hγ _ hy.2

end SU2Rep
