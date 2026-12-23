import Canon.TangleGeneral.Higher.Proofs.Birth.StarCover
import Canon.TangleGeneral.Higher.Proofs.Birth.StarData

/-!
# The values on the fold of a family about a profile

The fold and its values in a family about a smooth star profile are those of the profile.  So the
derivatives along the axis agree and every member is a star.

## Main results

* `TangleGeneral.Higher.FoldStar.foldValue_eventuallyEq`: the values are the profile.
* `TangleGeneral.Higher.FoldStar.isStarAt`: the members are stars.
-/

open Set Filter HigherBord HigherTangle
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}

namespace FoldStar

variable {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} (C : FoldStar σ) (hn : 1 ≤ n)
  (hc : HasMemberCharts σ p) {X : ℝ} {s : ExtSimplex l}
include hn hc

omit hn hc in
/-- The times of the profile are those of the fold of the family. -/
theorem mem_foldSet_iff_profile : X ∈ foldSet σ s ↔ X ∈ C.toProfile.foldSet s := by
  refine ⟨?_, fun hX ↦ ?_⟩
  · rintro ⟨y, hy, hf, rfl⟩
    exact (C.isFold _ hy hf).1
  obtain ⟨⟨z, y, t⟩, hy, rfl, e, hf⟩ := C.onFold s X hX
  obtain rfl := Subsingleton.elim z 0
  exact ⟨y, hy, hf, e⟩

/-- The values on the fold are the profile. -/
theorem foldValue_eq_profile (hX : X ∈ foldSet σ s) :
    foldValue σ (X, s) = C.toProfile.profile (X, s) := by
  obtain ⟨y, hy⟩ := hX
  obtain rfl : y (axisDir k n) = X := hy.2.2
  exact (hc.foldValue_eq_last hn hy).trans (C.isFold _ hy.1 hy.2.1).2

/-- **Near a point of the fold the values are the profile.** -/
theorem foldValue_eventuallyEq (hX : X ∈ foldSet σ s) :
    (fun Y ↦ foldValue σ (Y, s)) =ᶠ[𝓝 X] fun Y ↦ C.toProfile.profile (Y, s) :=
  (((hc.isOpen_foldSet hn).preimage (Continuous.prodMk_left s)).eventually_mem
    (show X ∈ (fun Y ↦ (Y, s)) ⁻¹' {z | z.1 ∈ foldSet σ z.2} from hX)).mono
      fun _ hY ↦ C.foldValue_eq_profile hn hc hY

include C in
/-- **A family about a profile is a star at every parameter.** -/
theorem isStarAt (s : ExtSimplex l) : IsStarAt σ s := by
  intro j v hv
  obtain ⟨X, hX, eX⟩ := C.toProfile.star.exists_level s j v hv
  have hX' : X ∈ foldSet σ s := C.mem_foldSet_iff_profile.2 hX
  refine ⟨⟨X, ⟨hX', (C.foldValue_eq_profile hn hc hX').trans eX⟩, fun Y ⟨hY, eY⟩ ↦ ?_⟩,
    fun Y hY eY ↦ ?_⟩
  · exact C.toProfile.star.unique s j v hv Y (C.mem_foldSet_iff_profile.1 hY) X hX
      ((C.foldValue_eq_profile hn hc hY).symm.trans eY) eX
  · rw [(C.foldValue_eventuallyEq hn hc hY).deriv_eq]
    exact C.toProfile.star.rise s j v hv Y (C.mem_foldSet_iff_profile.1 hY)
      ((C.foldValue_eq_profile hn hc hY).symm.trans eY)

end FoldStar

end TangleGeneral.Higher
