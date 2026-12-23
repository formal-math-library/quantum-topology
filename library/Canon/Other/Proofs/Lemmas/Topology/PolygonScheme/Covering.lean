import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Separated
import Mathlib.Topology.Covering.Quotient

/-!
# The covering of a polygon scheme over the scheme without shifts

For a separated scheme of one polygon the group acts freely on the realisation, and the
projection to the realisation without shifts is the quotient covering map of this action.

## Main results

* `Canon.PolygonScheme.IsSeparated.eq_one_of_smul_eq`
* `Canon.PolygonScheme.IsSeparated.proj_eq_proj_iff`
* `Canon.PolygonScheme.IsSeparated.isQuotientCoveringMap_proj`
* `Canon.PolygonScheme.IsSeparated.isCoveringMap_proj`
-/

noncomputable section

open Set Metric Topology

namespace Canon

namespace PolygonScheme

variable {α G : Type*} [Group G] {P : PolygonScheme Unit α G}

theorem isQuotientMap_proj : IsQuotientMap P.proj := by
  let σ : (Σ _ : PUnit × Unit, closedBall (0 : ℂ) 1) → P.Realisation := fun x => P.pt 1 x.1.2 x.2
  refine IsQuotientMap.of_comp (f := σ)
    (continuous_sigma fun x => P.continuous_pt 1 x.2) P.continuous_proj ?_
  exact P.unshift.isQuotientMap_disc

namespace IsSeparated

/-- The group acts freely. -/
theorem eq_one_of_smul_eq (hP : P.IsSeparated) {g : G} {x : P.Realisation} (h : g • x = x) :
    g = 1 := by
  obtain ⟨a, ⟨⟩, z, rfl⟩ := P.exists_pt_eq x
  rw [smul_pt] at h
  rcases hP.pt_eq_pt_iff.1 h with ⟨h, -⟩ | h
  exacts [mul_eq_right.1 h, (hP.ne_of_glue h rfl).elim]

/-- The fibres of the projection are the orbits. -/
theorem proj_eq_proj_iff (hP : P.IsSeparated) {x y : P.Realisation} :
    P.proj x = P.proj y ↔ ∃ g : G, g • y = x := by
  refine ⟨fun h => ?_, fun ⟨g, hg⟩ => by rw [← hg, proj_smul]⟩
  obtain ⟨a, ⟨⟩, z, rfl⟩ := P.exists_pt_eq x
  obtain ⟨b, ⟨⟩, z', rfl⟩ := P.exists_pt_eq y
  rw [proj_pt, proj_pt] at h
  rcases hP.unshift.pt_eq_pt_iff.1 h with ⟨-, rfl⟩ | ⟨u, ⟨⟩, ⟨⟩, k, l, c, s, hk, hl, hs, hx, hy⟩
  · exact ⟨a * b⁻¹, by rw [smul_pt, inv_mul_cancel_right]⟩
  · obtain rfl : z = _ := congrArg (fun p => p.2) hx
    obtain rfl : z' = _ := congrArg (fun p => p.2) hy
    refine ⟨a * P.weight c * b⁻¹, ?_⟩
    rw [smul_pt, inv_mul_cancel_right]
    exact (P.pt_eq_of_isSide (i := ()) (j := ()) hk hl hs a).symm

/-- The projection is the quotient covering map of the action. -/
theorem isQuotientCoveringMap_proj (hP : P.IsSeparated) : IsQuotientCoveringMap P.proj G where
  toIsQuotientMap := isQuotientMap_proj
  toContinuousConstSMul := inferInstance
  apply_eq_iff_mem_orbit := hP.proj_eq_proj_iff
  disjoint x := by
    -- the points over `x` have disjoint neighbourhoods in the polygon
    obtain ⟨V, hV, hVd⟩ :=
      ((hP.finite_fibre x).image (fun p => p.2)).t2_separation
    let W : Set (Σ _ : G × Unit, closedBall (0 : ℂ) 1) :=
      ⋃ p ∈ {p | P.disc p = x}, Sigma.mk p.1 '' V p.2
    have hW : IsOpen W := isOpen_biUnion fun p _ => isOpenMap_sigmaMk _ (hV p.2).2
    obtain ⟨U, hU, hxU, hUW⟩ := hP.exists_isOpen_fibre hW fun p hp =>
      mem_iUnion₂.2 ⟨p, hp, p.2, (hV p.2).1, rfl⟩
    refine ⟨U, hU.mem_nhds hxU, fun g ⟨_, ⟨u, hu, rfl⟩, hgu⟩ => ?_⟩
    obtain ⟨⟨⟨a, ⟨⟩⟩, z⟩, rfl⟩ := surjective_disc u
    obtain ⟨p, hp, v, hv, hpv⟩ := mem_iUnion₂.1 (hUW (show _ ∈ P.disc ⁻¹' U from hu))
    obtain ⟨q, hq, v', hv', hqv⟩ :=
      mem_iUnion₂.1 (hUW (a := ⟨(g * a, ()), z⟩) (show _ ∈ P.disc ⁻¹' U from hgu))
    obtain rfl : v = z := congrArg (fun r => r.2) hpv
    obtain rfl : v' = v := congrArg (fun r => r.2) hqv
    have hpq : p.2 = q.2 := hVd.elim_set (mem_image_of_mem _ hp) (mem_image_of_mem _ hq) v' hv hv'
    have e₁ : p.1.1 = a := congrArg (fun r => r.1.1) hpv
    have e₂ : q.1.1 = g * a := congrArg (fun r => r.1.1) hqv
    rw [← hP.injOn_snd_fibre x hp hq hpq, e₁] at e₂
    exact mul_eq_right.1 e₂.symm

/-- The projection is a covering map. -/
theorem isCoveringMap_proj (hP : P.IsSeparated) : IsCoveringMap P.proj :=
  hP.isQuotientCoveringMap_proj.isCoveringMap

end IsSeparated

end PolygonScheme

end Canon
