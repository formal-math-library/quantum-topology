import Canon.Lemmas.Tangle.Higher.VerticalFibre
import Canon.TangleGeneral.Generation.Proofs.Classes.Jets
import Canon.TangleGeneral.Generation.Proofs.OpenCurve

/-!
# The jets of families of curves on open domains

In the tangle of a placed family of curves on an open domain the curves parametrise the members
near each of their points: a point is horizontal exactly when the last velocity vanishes there,
and the derivatives of the height along a member are those of the last coordinate of its curve.

## Main results

* `TangleGeneral.Generation.OpenCurve.isHorizontal_iff`: the horizontal points.
* `TangleGeneral.Generation.OpenCurve.isCurveAt`: the parameter at a point.
* `TangleGeneral.Generation.OpenCurve.heightDeriv_parameterAt`: the derivatives of the height.
-/

open Set Function Filter Module HigherBord HigherTangle
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Generation.OpenCurve

variable {k l : ℕ} {kk : Fin (k + 1) → ℕ} {I : ∀ i, IntSimplex (kk i) l} (C : OpenCurve I)
  {x : Total 0 (k + 1) l}

/-- **A point is horizontal exactly when the last velocity vanishes there.** -/
theorem isHorizontal_iff (hI : C.IsPlaced) (hx : x ∈ (C.tangle hI).M) :
    IsHorizontal (C.tangle hI).M x ↔
      C.velocity (C.coord x.2, x.2.2.1) (Fin.last k) = 0 := by
  have h := (C.tangle hI).tangentSpace_fibre_eq hx
  rw [show tangentSpace (fibre (C.tangle hI).M x.2.2) (euclid 0 (k + 1) (x.1, x.2.1)) = _ from
    (C.fibre_isLocalEquation (euclid_mem_fibre hx)).2] at h
  have hcoord : (fun i ↦ euclid 0 (k + 1) (x.1, x.2.1) (Sum.inr i)) = x.2.1 := rfl
  rw [hcoord] at h
  constructor
  · intro hh
    obtain ⟨u, hu, he⟩ := h.le (Submodule.mem_span_singleton_self _)
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) ↦ v (Sum.inr (Fin.last k))) he
    exact ((show u.2 (Fin.last k) = _ from this).symm).trans (hh u hu)
  · intro hv u hu
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
      (h.ge ⟨u, hu, rfl⟩ : euclid 0 (k + 1) u ∈ _)
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) ↦ v (Sum.inr (Fin.last k))) ha
    refine (show u.2 (Fin.last k) = _ from this.symm).trans ?_
    simp [boxVector_inr, hv]

/-- The curve of a member through a point, with the point at time zero. -/
def parameterAt (x : Total 0 (k + 1) l) (t : ℝ) : Fin (k + 1) → ℝ :=
  C.path (C.coord x.2 + t, x.2.2.1)

/-- **The curves are parameters of the members.** -/
theorem isCurveAt (hI : C.IsPlaced) (hx : x ∈ (C.tangle hI).M) :
    IsCurveAt (C.tangle hI).M x (C.parameterAt x) := by
  obtain ⟨hd, he⟩ := C.coord_spec hx
  set g := fun t : ℝ ↦ ((C.coord x.2 + t, x.2.2.1) : ℝ × (Fin (l + 1) → ℝ)) with hgdef
  have hg : ContDiff ℝ ∞ g := (contDiff_const.add contDiff_id).prodMk contDiff_const
  have hg0 : g 0 = (C.coord x.2, x.2.2.1) := by simp [hgdef]
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ C.dom :=
    hg.continuous.continuousAt.preimage_mem_nhds (hg0 ▸ C.isOpen_dom.mem_nhds hd)
  have hs : ContDiffAt ℝ ∞ (C.parameterAt x) 0 :=
    ((C.smooth_path.contDiffAt (hg0 ▸ C.isOpen_dom.mem_nhds hd)).comp 0 hg.contDiffAt :)
  have h0 : C.parameterAt x 0 = x.2.1 := by
    rw [parameterAt, add_zero]
    exact he.symm
  have hder : HasDerivAt (C.parameterAt x) (C.velocity (C.coord x.2, x.2.2.1)) 0 :=
    ((C.smooth_path.contDiffAt (C.isOpen_dom.mem_nhds hd)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (((hasDerivAt_id (0 : ℝ)).const_add _).prodMk (hasDerivAt_const 0 x.2.2.1)) (by simp)
  refine ⟨hs, h0, ?_, ?_⟩
  · rw [hder.deriv]
    exact C.velocity_ne_zero hd
  · obtain ⟨W, hW, hWI⟩ := exists_isOpen_ambient_box 0 I
    have hcont : ContinuousAt (fun t : ℝ ↦
        ((x.1, C.parameterAt x t, x.2.2.1) : Ambient 0 (k + 1) l)) 0 :=
      continuousAt_const.prodMk (hs.continuousAt.prodMk continuousAt_const)
    have hmem : ((x.1, C.parameterAt x 0, x.2.2.1) : Ambient 0 (k + 1) l) ∈ W := by
      rw [h0]
      exact (hWI x).2 hx.1
    filter_upwards [hcont.preimage_mem_nhds (hW.mem_nhds hmem), hnear] with t ht ht'
    exact ⟨(hWI (x.1, C.parameterAt x t, x.2.2)).1 ht, _, ht', rfl⟩

/-- The derivatives of the height are those of the last coordinate of the curve. -/
theorem heightDeriv_parameterAt (j : ℕ) :
    heightDeriv (C.parameterAt x) j = iteratedDeriv j
      (fun t ↦ C.path (t, x.2.2.1) (Fin.last k)) (C.coord x.2) := by
  rw [heightDeriv]
  simp only [parameterAt]
  rw [iteratedDeriv_comp_const_add j (fun t ↦ C.path (t, x.2.2.1) (Fin.last k)) (C.coord x.2)]
  simp

end TangleGeneral.Generation.OpenCurve
