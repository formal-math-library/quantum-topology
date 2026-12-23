/-
Orientation-preserving maps into a surface read in a plane of the surface.
-/
import Canon.Lemmas.Surface.PreservesOrientation
import Canon.Lemmas.Topology.LocalDegreeTransport

/-!
# Maps read in a plane of a surface

A map of the plane which preserves orientation into an oriented surface and lands in a plane of
the surface keeps preserving orientation when that plane is replaced by another one.

## Main results

* `BordismPresentation.ModularFunctor.isOrientationPreservingAt_of_plane`.
* `BordismPresentation.ModularFunctor.preservesOrientationAt_change_plane`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module Topology

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S}

omit [FiniteDimensional ℝ E] in
/-- Two linear isomorphisms of the plane onto one space which carry the orientation of the plane
to one orientation differ by a map of positive determinant. -/
theorem det_trans_symm_pos {A B : ℂ ≃ₗ[ℝ] E}
    (h : _root_.Orientation.reindex ℝ E
        ((finCongr Complex.finrank_real_complex.symm).trans (finCongr A.finrank_eq))
        (_root_.Orientation.map (Fin 2) A Complex.orientation) =
      _root_.Orientation.reindex ℝ E
        ((finCongr Complex.finrank_real_complex.symm).trans (finCongr B.finrank_eq))
        (_root_.Orientation.map (Fin 2) B Complex.orientation)) :
    0 < LinearMap.det (A.trans B.symm).toLinearMap := by
  refine (_root_.Orientation.map_eq_iff_det_pos Complex.orientation (A.trans B.symm)
    (by simp [Complex.finrank_real_complex])).1 ?_
  have h' := (_root_.Orientation.reindex ℝ E _).injective h
  have e : ∀ u, _root_.Orientation.map (Fin 2) (A.trans B.symm) u =
      _root_.Orientation.map (Fin 2) B.symm (_root_.Orientation.map (Fin 2) A u) := fun u => by
    induction u using Module.Ray.ind with | h v hv => rfl
  rw [e, h', ← _root_.Orientation.map_symm, Equiv.symm_apply_apply]

variable [I.Boundaryless]

omit [FiniteDimensional ℝ E] in
/-- **A map which preserves orientation into a surface has local degree one in a plane of the
surface.** -/
theorem isOrientationPreservingAt_of_plane {p : ℂ → S} (hp : IsOpenEmbedding p) {g : ℂ → ℂ}
    {z : ℂ} (hg : ContinuousAt g z) (hpo : Surface.PreservesOrientationAt o p (g z))
    (h : Surface.PreservesOrientationAt o (p ∘ g) z) : IsOrientationPreservingAt g z := by
  obtain ⟨A, hA, hd⟩ := h
  obtain ⟨B, hB, hdp⟩ := hpo
  let A₀ : ℂ ≃ₗ[ℝ] E := A
  let B₀ : ℂ ≃ₗ[ℝ] E := B
  let L : ℂ ≃L[ℝ] ℂ := (A₀.trans B₀.symm).toContinuousLinearEquiv
  have hL : 0 < LinearMap.det (L.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) :=
    det_trans_symm_pos (A := A₀) (B := B₀) (hA.trans hB.symm)
  let e := extChartAt I (p (g z))
  let F : ℂ → ℂ := fun w => B₀.symm (e (p w))
  have hcomp : IsOrientationPreservingAt (F ∘ g) z := by
    refine ((isOrientationPreservingAt_linear_comp_iff L hL).2 hd).congr
      (Eventually.of_forall fun w => ?_)
    show B₀.symm (A₀ (A₀.symm (e (p (g w))))) = B₀.symm (e (p (g w)))
    rw [A₀.apply_symm_apply]
  -- the inverse of the plane read in the chart
  let Pp := hp.toOpenPartialHomeomorph p
  let k : ℂ → ℂ := fun u => Pp.symm (e.symm (B₀ u))
  have hks : ∀ w, p w ∈ e.source → k (F w) = w := fun w hw => by
    simp only [k, F, B₀.apply_symm_apply, e.left_inv hw]
    exact Pp.left_inv (x := w) (by simp [Pp])
  have hB₀ : Continuous B₀ := B₀.toContinuousLinearEquiv.continuous
  let O : Set ℂ := B₀ ⁻¹' (e.target ∩ e.symm ⁻¹' range p)
  have hO : IsOpen O := ((continuousOn_extChartAt_symm (p (g z))).isOpen_inter_preimage
    (isOpen_extChartAt_target (p (g z))) hp.isOpen_range).preimage hB₀
  have hzO : F (g z) ∈ O := by
    have hs := mem_extChartAt_source (I := I) (p (g z))
    simp only [O, F, mem_preimage, B₀.apply_symm_apply, mem_inter_iff]
    exact ⟨e.map_source hs, g z, (e.left_inv hs).symm⟩
  have hk := hdp.of_leftInverse (k := k) (hks (g z) (mem_extChartAt_source (p (g z)))) ?_ ?_
  · refine (hk.comp hcomp).congr ?_
    filter_upwards [hg.preimage_mem_nhds ((hp.continuous.continuousAt (x := g z)).preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := I) (p (g z))))] with w hw
    exact hks (g w) hw
  · filter_upwards [hO.mem_nhds hzO] with u hu
    have h1 : ContinuousAt e.symm (B₀ u) :=
      (continuousOn_extChartAt_symm (p (g z))).continuousAt
        ((isOpen_extChartAt_target (p (g z))).mem_nhds hu.1)
    have h2 : ContinuousAt Pp.symm (e.symm (B₀ u)) :=
      Pp.continuousOn_symm.continuousAt
        (Pp.open_target.mem_nhds (by simpa [Pp] using hu.2))
    exact (ContinuousAt.comp (x := B₀ u) h2 h1).comp hB₀.continuousAt
  · filter_upwards [hO.mem_nhds hzO] with u hu
    obtain ⟨w, hw⟩ := hu.2
    show B₀.symm (e (p (Pp.symm (e.symm (B₀ u))))) = u
    rw [show p (Pp.symm (e.symm (B₀ u))) = e.symm (B₀ u) from
      Pp.right_inv (by simpa [Pp] using hu.2), e.right_inv hu.1, B₀.symm_apply_apply]

omit [FiniteDimensional ℝ E] in
/-- **Planes of surfaces may be exchanged after an orientation-preserving map.** -/
theorem preservesOrientationAt_change_plane {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S']
    [IsManifold I' ∞ S'] {o' : Manifold.Orientation I' S'} {p : ℂ → S} (hp : IsOpenEmbedding p)
    (hpo : ∀ w, Surface.PreservesOrientationAt o p w) {g : ℂ → ℂ} {z : ℂ} (hg : ContinuousAt g z)
    (h : Surface.PreservesOrientationAt o (p ∘ g) z) {q : ℂ → S'}
    (hq : Surface.PreservesOrientationAt o' q (g z)) :
    Surface.PreservesOrientationAt o' (q ∘ g) z :=
  hq.comp_right (isOrientationPreservingAt_of_plane hp hg (hpo _) h)

end BordismPresentation.ModularFunctor

end
