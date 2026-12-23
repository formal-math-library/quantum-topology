import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Spaces exhausted by balls

A set is exhausted by balls if each of its compact subsets lies in an embedded closed ball inside
it. For the universal cover of a compact 3-manifold this is the invariant that passes from the
pieces of a hierarchy to the whole.

## Main definitions

* `Canon.IsBallExhausted`: every compact subset lies in a closed ball of the given dimension.

## Main results

* `Canon.mem_nhds_of_ball_image`: an embedded ball is a neighbourhood of its inside points.
-/

noncomputable section

open Set Metric Topology

namespace Canon

variable {W : Type*} [TopologicalSpace W]

/-- Every compact subset of `U` lies in an embedded closed `n`-ball inside `U`. -/
def IsBallExhausted (n : ℕ) (U : Set W) : Prop :=
  ∀ C ⊆ U, IsCompact C → ∃ b : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → W,
    IsEmbedding b ∧ range b ⊆ U ∧ C ⊆ range b

/-- In a space that locally embeds in `n`-space, a set that contains an embedded `n`-ball is a
neighbourhood of the points inside the ball. -/
theorem mem_nhds_of_ball_image {n : ℕ}
    (hW : ∀ x : W, ∃ (O : Set W) (ψ : W → EuclideanSpace ℝ (Fin n)),
      IsOpen O ∧ x ∈ O ∧ ContinuousOn ψ O ∧ InjOn ψ O)
    {b : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → W} (hb : IsEmbedding b) {A : Set W}
    (hA : range b ⊆ A) (v : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) (hv : ‖v.1‖ < 1) :
    A ∈ 𝓝 (b v) := by
  classical
  obtain ⟨O, ψ, hO, hxO, hψc, hψi⟩ := hW (b v)
  let β : EuclideanSpace ℝ (Fin n) → W := fun u =>
    if h : u ∈ closedBall 0 1 then b ⟨u, h⟩ else b v
  have hβ : ∀ u : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, β u = b u := fun u => dif_pos u.2
  have hβc : ContinuousOn β (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hb.continuous.congr fun u => (hβ u).symm
  have hβi : InjOn β (closedBall 0 1) := fun u hu w hw h => by
    rw [hβ ⟨u, hu⟩, hβ ⟨w, hw⟩] at h
    exact congrArg Subtype.val (hb.injective h)
  set V := ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∩ β ⁻¹' O
  have hV : IsOpen V := (hβc.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball hO
  have hVb : V ⊆ closedBall 0 1 := inter_subset_left.trans ball_subset_closedBall
  have hg : IsOpen ((ψ ∘ β) '' V) := isOpen_image_of_continuousOn_injOn hV
    (hψc.comp (hβc.mono hVb) fun u hu => hu.2)
    (hψi.comp (hβi.mono hVb) fun u hu => hu.2)
  have hvV : v.1 ∈ V := ⟨mem_ball_zero_iff.2 hv, by rwa [mem_preimage, hβ v]⟩
  refine Filter.mem_of_superset ((hψc.isOpen_inter_preimage hO hg).mem_nhds
    ⟨hxO, v.1, hvV, by simp [hβ v]⟩) ?_
  rintro w ⟨hwO, u, hu, huw⟩
  rw [← hψi hu.2 hwO huw, show β u = b ⟨u, hVb hu⟩ from hβ ⟨u, hVb hu⟩]
  exact hA (mem_range_self _)

end Canon
