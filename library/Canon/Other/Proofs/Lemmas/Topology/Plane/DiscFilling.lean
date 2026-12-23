import Canon.Other.Proofs.Lemmas.Topology.Plane.Separation

/-!
# Filling a map of the plane into a closed disc

A map of the plane that stays off an embedded closed disc near infinity can be changed, where it is
cut off from infinity by the preimage of the disc, to take values in the disc; afterwards the
preimage of the disc has connected complement.

## Main results

* `Canon.exists_filling_of_closedDisc`
-/

noncomputable section

open Set Metric Topology

namespace Canon

/-- A map of the plane that outside the unit ball avoids an embedded closed disc agrees there with
a map that has no new values off the disc and takes its values off the disc on a connected set. -/
theorem exists_filling_of_closedDisc {X : Type*} [TopologicalSpace X] {F : ℂ → X}
    (hF : Continuous F) {φ : C(closedBall (0 : ℂ) 1, X)} (hφ : IsClosedEmbedding φ)
    (hfar : ∀ z, 1 ≤ ‖z‖ → F z ∉ range φ) :
    ∃ F₁ : ℂ → X, Continuous F₁ ∧ IsPreconnected (F₁ ⁻¹' range φ)ᶜ ∧
      (∀ z, F₁ z ∈ range F ∪ range φ) ∧ ∀ z, 1 ≤ ‖z‖ → F₁ z = F z := by
  classical
  set Z := F ⁻¹' range φ
  have hZ : IsClosed Z := hφ.isClosed_range.preimage hF
  set C := connectedComponentIn Zᶜ 1
  have hfront : frontier C ⊆ Z := fun z hz => not_not.1
    (frontier_connectedComponentIn_subset_compl hZ.isOpen_compl 1 hz)
  have hout : (ball (0 : ℂ) 1)ᶜ ⊆ C := by
    refine IsPreconnected.subset_connectedComponentIn ?_ (by simp)
      fun z hz => hfar z (by simpa using hz)
    rw [← interior_closedBall (0 : ℂ) one_ne_zero, ← closure_compl]
    exact (isPreconnected_compl_closedBall 0 1).closure
  let ψ := hφ.isEmbedding.toHomeomorph
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hZ
    ⟨fun z : Z => ψ.symm ⟨F z, z.2⟩,
      ψ.symm.continuous.comp ((hF.comp continuous_subtype_val).subtype_mk fun z : Z => z.2)⟩
  have hgZ : ∀ z ∈ Z, φ (g z) = F z := fun z hz => by
    rw [show g z = ψ.symm ⟨F z, hz⟩ from DFunLike.congr_fun hg ⟨z, hz⟩]
    exact congrArg Subtype.val (ψ.apply_symm_apply ⟨F z, hz⟩)
  refine ⟨fun z => if z ∈ C then F z else φ (g z),
    continuous_if (fun z hz => (hgZ z (hfront hz)).symm) hF.continuousOn
      (φ.continuous.comp g.continuous).continuousOn, ?_, fun z => ?_,
    fun z hz => if_pos (hout (by simpa using hz))⟩
  · convert isPreconnected_connectedComponentIn (F := Zᶜ) (x := (1 : ℂ)) using 1
    ext z
    simp only [mem_compl_iff, mem_preimage]
    by_cases hz : z ∈ C
    · simp only [if_pos hz]
      exact iff_of_true (connectedComponentIn_subset _ _ hz) hz
    · simp only [if_neg hz]
      exact iff_of_false (not_not_intro (mem_range_self _)) hz
  · dsimp only
    split_ifs
    exacts [.inl (mem_range_self z), .inr (mem_range_self _)]

end Canon
