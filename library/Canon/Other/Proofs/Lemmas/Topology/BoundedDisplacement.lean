import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Injective maps of bounded displacement

A continuous injective map of a finite-dimensional space to itself that moves every point a bounded
distance is a homeomorphism: it is open by invariance of domain and closed as it is proper.
-/

noncomputable section

open Set Filter Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A continuous injective map of bounded displacement of a finite-dimensional space is a
homeomorphism. -/
theorem exists_homeomorph_of_bounded_displacement {g : E → E} (hg : Continuous g)
    (hinj : Function.Injective g) {C : ℝ} (hC : ∀ x, ‖g x - x‖ ≤ C) :
    ∃ e : E ≃ₜ E, ⇑e = g := by
  have hopen : IsOpenMap g := fun U hU =>
    isOpen_image_of_continuousOn_injOn hU hg.continuousOn hinj.injOn
  have hproper : IsProperMap g := by
    refine isProperMap_iff_tendsto_cocompact.2 ⟨hg, ?_⟩
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
    refine tendsto_atTop_mono (fun x => ?_) (tendsto_atTop_add_const_right _ (-C) tendsto_comap)
    have h := norm_sub_norm_le x (g x)
    rw [norm_sub_rev] at h
    change ‖x‖ + -C ≤ ‖g x‖
    linarith [hC x]
  have hrange : range g = univ :=
    IsClopen.eq_univ ⟨hproper.isClosedMap.isClosed_range, hopen.isOpen_range⟩ (range_nonempty g)
  exact ⟨(IsHomeomorph.mk hg hopen ⟨hinj, range_eq_univ.1 hrange⟩).homeomorph g, rfl⟩

end Canon

end
