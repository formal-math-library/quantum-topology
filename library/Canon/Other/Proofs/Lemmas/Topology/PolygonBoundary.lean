import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Maps of a polygon that preserve its corners

An injective continuous map of a polygon which sends the boundary to the boundary and exactly
the corners to corners permutes the corners as a symmetry of the cyclic graph does, and sends
each side into the side between the images of its ends.
-/

open Set Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-- The corners of a polygon are permuted as by a symmetry of the cycle, and each side goes into
the side between the images of its ends. -/
theorem exists_corner_map {K : Set E} {v : Fin (m + 2) → E} (hv : Function.Injective v)
    (hKc : IsClosed K) (hfr : frontier K = ⋃ k, segment ℝ (v k) (v (k + 1)))
    (hside : ∀ k l, v l ∉ openSegment ℝ (v k) (v (k + 1)))
    (hdisj : ∀ k l, k ≠ l →
      Disjoint (openSegment ℝ (v k) (v (k + 1))) (openSegment ℝ (v l) (v (l + 1))))
    {ψ : E → E} (hψ : ContinuousOn ψ K) (hi : InjOn ψ K)
    (hψf : MapsTo ψ (frontier K) (frontier K))
    (hψv : ∀ z ∈ frontier K, ψ z ∈ range v ↔ z ∈ range v) :
    ∃ ν : Fin (m + 2) → Fin (m + 2), Function.Injective ν ∧ ∀ k,
      ψ (v k) = v (ν k) ∧ (ν (k + 1) = ν k + 1 ∨ ν k = ν (k + 1) + 1) ∧
        MapsTo ψ (segment ℝ (v k) (v (k + 1))) (segment ℝ (v (ν k)) (v (ν (k + 1)))) ∧
        MapsTo ψ (openSegment ℝ (v k) (v (k + 1)))
          (openSegment ℝ (v (ν k)) (v (ν (k + 1)))) := by
  classical
  have hsegf : ∀ k, segment ℝ (v k) (v (k + 1)) ⊆ frontier K := fun k =>
    hfr ▸ subset_iUnion (fun k => segment ℝ (v k) (v (k + 1))) k
  have hvf : ∀ k, v k ∈ frontier K := fun k => hsegf k (left_mem_segment ℝ _ _)
  choose ν hν using fun k => (hψv _ (hvf k)).2 ⟨k, rfl⟩
  have hνi : Function.Injective ν := fun a b h => hv <|
    hi (hKc.frontier_subset (hvf a)) (hKc.frontier_subset (hvf b))
      ((hν a).symm.trans ((congrArg v h).trans (hν b)))
  refine ⟨ν, hνi, fun k => ⟨(hν k).symm, ?_⟩⟩
  -- the image of an open side is connected and free of corners
  set O : Fin (m + 2) → Set E := fun l => openSegment ℝ (v l) (v (l + 1))
  have hOseg : ∀ l z, z ∈ segment ℝ (v l) (v (l + 1)) → z ∈ range v ∨ z ∈ O l := fun l z hz => by
    rw [← insert_endpoints_openSegment] at hz
    rcases hz with rfl | rfl | h
    exacts [.inl ⟨_, rfl⟩, .inl ⟨_, rfl⟩, .inr h]
  have hK : segment ℝ (v k) (v (k + 1)) ⊆ K := (hsegf k).trans hKc.frontier_subset
  set X := ψ '' O k
  have hX : IsPreconnected X := (convex_openSegment (v k) (v (k + 1))).isPreconnected.image ψ
    (hψ.mono ((openSegment_subset_segment ℝ _ _).trans hK))
  have hXv : ∀ x ∈ X, x ∈ frontier K ∧ x ∉ range v := by
    rintro _ ⟨z, hz, rfl⟩
    have hzf := hsegf k (openSegment_subset_segment ℝ _ _ hz)
    refine ⟨hψf hzf, fun h => ?_⟩
    obtain ⟨l, rfl⟩ := (hψv z hzf).1 h
    exact hside k l hz
  obtain ⟨x, hx⟩ : X.Nonempty :=
    ⟨_, mem_image_of_mem ψ (show (2⁻¹ : ℝ) • v k + (2⁻¹ : ℝ) • v (k + 1) ∈ O k from
      ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩)⟩
  obtain ⟨j, hj⟩ : ∃ j, x ∈ segment ℝ (v j) (v (j + 1)) := mem_iUnion.1 (hfr ▸ (hXv x hx).1)
  have hclosed : ∀ l, IsClosed (segment ℝ (v l) (v (l + 1))) := fun l => by
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
  have hXj : X ⊆ segment ℝ (v j) (v (j + 1)) := by
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hX _
      (⋃ l ∈ ({j}ᶜ : Set (Fin (m + 2))), segment ℝ (v l) (v (l + 1))) (hclosed j)
      ((toFinite _).isClosed_biUnion fun l _ => hclosed l) (fun y hy => ?_) ?_).resolve_right ?_
    · obtain ⟨l, hl⟩ := mem_iUnion.1 (hfr ▸ (hXv y hy).1)
      rcases eq_or_ne l j with rfl | hlj
      · exact .inl hl
      · exact .inr (mem_biUnion hlj hl)
    · refine eq_empty_iff_forall_notMem.2 fun y ⟨hy, hyj, hyl⟩ => ?_
      obtain ⟨l, hlj, hl⟩ := mem_iUnion₂.1 hyl
      exact (hdisj l j hlj).notMem_of_mem_left ((hOseg l y hl).resolve_left (hXv y hy).2)
        ((hOseg j y hyj).resolve_left (hXv y hy).2)
    · intro hsub
      obtain ⟨l, hlj, hl⟩ := mem_iUnion₂.1 (hsub hx)
      exact (hdisj l j hlj).notMem_of_mem_left ((hOseg l x hl).resolve_left (hXv x hx).2)
        ((hOseg j x hj).resolve_left (hXv x hx).2)
  have hcl : ψ '' segment ℝ (v k) (v (k + 1)) ⊆ segment ℝ (v j) (v (j + 1)) := by
    rw [← closure_openSegment]
    refine (ContinuousOn.image_closure ?_).trans (closure_minimal hXj (hclosed j))
    rw [closure_openSegment]
    exact hψ.mono hK
  have hend : ∀ l, v (ν l) ∈ segment ℝ (v j) (v (j + 1)) → ν l = j ∨ ν l = j + 1 := by
    intro l hl
    rw [← insert_endpoints_openSegment] at hl
    rcases hl with h | h | h
    exacts [.inl (hv h), .inr (hv h), absurd h (hside j _)]
  have h₀ := hend k (hν k ▸ hcl ⟨_, left_mem_segment ℝ _ _, rfl⟩)
  have h₁ := hend (k + 1) (hν (k + 1) ▸ hcl ⟨_, right_mem_segment ℝ _ _, rfl⟩)
  have hne : ν k ≠ ν (k + 1) := fun h => by
    have := hνi h
    simp at this
  have hOO : MapsTo ψ (O k) (O j) := fun z hz =>
    (hOseg j _ (hXj ⟨z, hz, rfl⟩)).resolve_left (hXv _ ⟨z, hz, rfl⟩).2
  rcases h₀ with e₀ | e₀ <;> rcases h₁ with e₁ | e₁
  · exact absurd (e₀.trans e₁.symm) hne
  · refine ⟨.inl (e₀ ▸ e₁), ?_⟩
    rw [e₀, e₁]
    exact ⟨fun z hz => hcl ⟨z, hz, rfl⟩, hOO⟩
  · refine ⟨.inr (e₁ ▸ e₀), ?_⟩
    rw [e₀, e₁, segment_symm ℝ (v (j + 1)), openSegment_symm ℝ (v (j + 1))]
    exact ⟨fun z hz => hcl ⟨z, hz, rfl⟩, hOO⟩
  · exact absurd (e₀.trans e₁.symm) hne

end Canon
