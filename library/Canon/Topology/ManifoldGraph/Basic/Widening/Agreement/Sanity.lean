import Canon.Topology.ManifoldGraph.Basic.Widening.Agreement
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace ComplementaryLemmas.OpenCells.Sanity

open Set ManifoldGraph

/-- The interval `(0, 1)` of the line is one open interval, parametrised by itself. -/
theorem ioo : IsComposedOfOpenCells (m := 1) (n := 0) (Ioo (0 : ℝ) 1) fun _ ↦ id :=
  ⟨(Homeomorph.sumEmpty _ _).trans (Homeomorph.uniqueProd _ _),
    fun i s ↦ by obtain rfl := Subsingleton.elim i default; rfl, fun j ↦ j.elim0⟩

/-- The unit circle is one circle, parametrised by `t ↦ exp (2πit)`. -/
theorem circle : IsComposedOfOpenCells (m := 0) (n := 1) (univ : Set Circle)
    fun _ t ↦ Circle.exp (2 * Real.pi * t) :=
  ⟨((Homeomorph.emptySum _ _).trans (Homeomorph.uniqueProd _ _)).trans
      ((AddCircle.homeomorphCircle one_ne_zero).trans (Homeomorph.Set.univ _).symm),
    fun i ↦ i.elim0, fun j s ↦ by
      obtain rfl := Subsingleton.elim j default
      change AddCircle.homeomorphCircle one_ne_zero (s : UnitAddCircle) = _
      rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]⟩

/-- The plane is not an open interval: without one point it stays connected. -/
theorem not_plane (f : Fin 1 ⊕ Fin 0 → ℝ → ℂ) : ¬ IsComposedOfOpenCells univ f := by
  rintro ⟨e, -, -⟩
  let g : ℂ ≃ₜ Ioo (0 : ℝ) 1 := (Homeomorph.Set.univ _).symm.trans
    (e.symm.trans ((Homeomorph.sumEmpty _ _).trans (Homeomorph.uniqueProd _ _)))
  have hc := (isConnected_compl_singleton_of_one_lt_rank (by simp)
    (g.symm ⟨1 / 2, by norm_num⟩)).isPreconnected.image (fun z ↦ (g z : ℝ))
    (continuous_subtype_val.comp g.continuous).continuousOn
  have hm (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (h : t ≠ 1 / 2) :
      t ∈ (fun z ↦ (g z : ℝ)) '' {g.symm ⟨1 / 2, by norm_num⟩}ᶜ :=
    ⟨g.symm ⟨t, ht⟩, fun h' ↦ h (congrArg Subtype.val (g.symm.injective h')), by simp⟩
  obtain ⟨z, hz, hz'⟩ := hc.ordConnected.out (hm (1 / 4) (by norm_num) (by norm_num))
    (hm (3 / 4) (by norm_num) (by norm_num)) (by norm_num : (1 / 2 : ℝ) ∈ Icc (1 / 4) (3 / 4))
  exact hz (g.injective (Subtype.ext (by simpa using hz')))

/-- The interval `[0, 1)` is not a circle: it is not compact. -/
theorem not_ico (f : Fin 0 ⊕ Fin 1 → ℝ → ℝ) : ¬ IsComposedOfOpenCells (Ico 0 1) f := by
  rintro ⟨e, -, -⟩
  have := e.compactSpace
  have h : IsClosed (Ico (0 : ℝ) 1) := (isCompact_iff_compactSpace.2 this).isClosed
  have := h.closure_eq
  rw [closure_Ico zero_ne_one] at this
  simpa using this.subset (right_mem_Icc.2 zero_le_one)

end ComplementaryLemmas.OpenCells.Sanity
