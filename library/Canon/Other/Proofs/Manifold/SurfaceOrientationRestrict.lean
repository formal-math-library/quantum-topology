import Canon.Other.Proofs.Lemmas.Manifold.Surface.Orientation
import Canon.Other.Proofs.Manifold.SurfaceOrientation

/-!
# The orientation of an open part of a surface

An open subspace of an oriented surface is oriented by the charts of the surface cut down to it,
and a map into it is positive when it is positive as a map to the surface.

## Main definitions

* `Canon.SurfaceOrientation.restrict`: the orientation of an open subspace.
-/

open Filter Topology Set

noncomputable section

namespace Canon.SurfaceOrientation

variable {S : Type*} [TopologicalSpace S]

/-- The orientation of an open subspace: its charts are the restrictions to it of the charts of the
surface, possibly to a smaller domain.



-/
def restrict (o : SurfaceOrientation S) {U : Set S} (hU : IsOpen U) : SurfaceOrientation U where
  charts := {c | ∃ e ∈ o.charts, (∀ x, c x = e (x : S)) ∧ c.source ⊆ Subtype.val ⁻¹' e.source}
  exists_chart x hx := by
    have : Nonempty U := ⟨x⟩
    obtain ⟨b, hb⟩ := hx
    obtain ⟨e, he, hxe⟩ := o.exists_chart (x : S)
      ⟨((hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).symm.trans b),
        ⟨by simp, by simpa [hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv] using hb⟩⟩
    exact ⟨(hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).trans e,
      ⟨e, he, fun y => rfl, fun y hy => hy.2⟩, mem_univ _, hxe⟩
  compatible := by
    rintro c ⟨e, he, hce, hcs⟩ c' ⟨e', he', hce', hcs'⟩ x ⟨hx, hx'⟩
    rw [hce]
    refine (o.compatible e he e' he' x ⟨hcs hx, hcs' hx'⟩).congr ?_
    filter_upwards [c.open_target.mem_nhds ((hce x) ▸ c.map_source hx)] with z hz
    have h : ((c.symm z : U) : S) = e.symm z := by
      conv_rhs => rw [← c.right_inv hz, hce]
      exact (e.left_inv (hcs (c.map_target hz))).symm
    simp [hce', h]

/-- A map into an open subspace is positive when it is positive as a map to the surface. -/
theorem isPositiveAt_restrict {o : SurfaceOrientation S} {U : Set S} {hU : IsOpen U}
    {h : ℂ → U} {p : ℂ} (hh : o.IsPositiveAt (fun z => (h z : S)) p) :
    (o.restrict hU).IsPositiveAt h p := by
  obtain ⟨⟨b, hb⟩, hcont, hc⟩ := hh
  have : Nonempty U := ⟨h p⟩
  refine ⟨⟨(hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).trans b,
    mem_univ _, hb⟩, IsInducing.subtypeVal.continuousAt_iff.2 hcont, ?_⟩
  rintro c ⟨e, he, hce, hcs⟩ hp
  exact (hc e he (hcs hp)).congr (Eventually.of_forall fun z => (hce (h z)).symm)

/-- A positive map into an open subspace is positive as a map to the surface. -/
theorem isPositiveAt_coe {o : SurfaceOrientation S} {U : Set S} {hU : IsOpen U}
    {h : ℂ → U} {p : ℂ} (hh : (o.restrict hU).IsPositiveAt h p) :
    o.IsPositiveAt (fun z => (h z : S)) p := by
  obtain ⟨⟨b, hb⟩, hcont, hc⟩ := hh
  have : Nonempty U := ⟨h p⟩
  set v := hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  have hv : v.symm (h p : S) = h p :=
    hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv _
  refine ⟨⟨v.symm.trans b, by simp [v], by simpa [hv] using hb⟩,
    continuous_subtype_val.continuousAt.comp hcont, fun e he hp => ?_⟩
  exact hc (v.trans e) ⟨e, he, fun y => rfl, fun y hy => hy.2⟩ ⟨mem_univ _, hp⟩

end Canon.SurfaceOrientation

end
