import Canon.Other.Proofs.Lemmas.Topology.Flow.Attractor
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Connectedness off a thin closed set and of the attractor

A convex open set stays connected when finitely many subspaces of codimension at least two are
removed. A connected space stays connected when a closed set with empty interior is removed, if
each point of that set has a neighbourhood which stays connected. The attractor of a flow is then
connected when the complement of the points not attracted is.
-/

open Set Filter Topology Metric

namespace Canon

/-- A set which is locally thin does not disconnect a connected space. -/
theorem isPreconnected_compl_of_locally {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {K : Set X} (hK : IsClosed K) (hint : interior K = ∅)
    (hloc : ∀ x ∈ K, ∃ N ∈ 𝓝 x, IsPreconnected (N \ K)) : IsPreconnected Kᶜ := by
  intro u v hu hv hcov hnu hnv
  by_contra hne
  have hdense : Dense Kᶜ := interior_eq_empty_iff_dense_compl.1 hint
  have hcl : closure (Kᶜ ∩ u) ∪ closure (Kᶜ ∩ v) = univ := by
    rw [← closure_union, ← inter_union_distrib_left, inter_eq_left.2 hcov, hdense.closure_eq]
  obtain ⟨x, -, hxu, hxv⟩ := isPreconnected_closed_iff.1 isPreconnected_univ _ _ isClosed_closure
    isClosed_closure hcl.ge (hnu.mono fun y hy => ⟨trivial, subset_closure hy⟩)
    (hnv.mono fun y hy => ⟨trivial, subset_closure hy⟩)
  have hxK : x ∈ K := by
    by_contra hxK
    rcases hcov hxK with h | h
    · obtain ⟨y, ⟨hyK, hyu⟩, hyK', hyv⟩ := mem_closure_iff.1 hxv _
        (hK.isOpen_compl.inter hu) ⟨hxK, h⟩
      exact hne ⟨y, hyK, hyu, hyv⟩
    · obtain ⟨y, ⟨hyK, hyv⟩, hyK', hyu⟩ := mem_closure_iff.1 hxu _
        (hK.isOpen_compl.inter hv) ⟨hxK, h⟩
      exact hne ⟨y, hyK, hyu, hyv⟩
  obtain ⟨N, hN, hNK⟩ := hloc x hxK
  obtain ⟨y, ⟨hyN, hyK⟩, hy⟩ := hNK u v hu hv (fun z hz => hcov hz.2)
    (by obtain ⟨z, hz, hzK, hzu⟩ := mem_closure_iff_nhds.1 hxu N hN
        exact ⟨z, ⟨hz, hzK⟩, hzu⟩)
    (by obtain ⟨z, hz, hzK, hzv⟩ := mem_closure_iff_nhds.1 hxv N hN
        exact ⟨z, ⟨hz, hzK⟩, hzv⟩)
  exact hne ⟨y, hyK, hy⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace FlowAttractor

variable {M : Type*} [TopologicalSpace M] {φ : Flow ℝ M} {Eu Es : Type*}
  [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [FiniteDimensional ℝ Eu]
  [NormedAddCommGroup Es] [NormedSpace ℝ Es] {ι : Type*} {p : ι → M} {S : Set M}
  (ψ : ∀ i, LinearRestPoint φ (p i) Eu Es) (hS : ∀ q ∈ S, IsStable φ q)
  (hbranch : ∀ i a, ‖a‖ = (ψ i).radius →
    ∃ q ∈ S, Tendsto (fun t => φ t ((ψ i).toFun (a, 0))) atTop (𝓝 q))

include hS hbranch

/-- If the points that tend to sinks and saddles form a connected set, their attractor is
connected. -/
theorem isPreconnected_attractor [T2Space M] [CompactSpace M] [Finite ι] (hSfin : S.Finite)
    {D : Set M} (hD : IsPreconnected D)
    (hKD : attractor ψ S ⊆ D)
    (hlim : ∀ x ∈ D, ∃ q ∈ S ∪ range p, Tendsto (fun t => φ t x) atTop (𝓝 q)) :
    IsPreconnected (attractor ψ S) := by
  have hKc := isCompact_attractor ψ hS hbranch hSfin
  rw [isPreconnected_closed_iff]
  intro A B hA hB hcov hnA hnB
  by_contra hne
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (hKc.inter_right hA) (hKc.inter_right hB)
    (disjoint_left.2 fun x hx hx' => hne ⟨x, hx.1, hx.2, hx'.2⟩)
  have hKU : attractor ψ S ⊆ U ∪ V := fun x hx => (hcov hx).imp (fun h => hAU ⟨hx, h⟩)
    fun h => hBV ⟨hx, h⟩
  have hK := attractor_subset_interior ψ hS hbranch (hU.union hV) hKU
  set I := interior (forwardStaying φ (U ∪ V))
  set W : Set M → Set M := fun O => ⋃ T : ℕ, φ T ⁻¹' (I ∩ O) with hW
  have hWo : ∀ {O}, IsOpen O → IsOpen (W O) := fun hO =>
    isOpen_iUnion fun T => (isOpen_interior.inter hO).preimage (φ.continuous_toFun _)
  have hcovD : D ⊆ W U ∪ W V := fun x hx => by
    obtain ⟨q, hq, hq'⟩ := hlim x hx
    have hqK : q ∈ attractor ψ S := Or.inl hq
    obtain ⟨T, hT⟩ := ((hq'.comp tendsto_natCast_atTop_atTop).eventually
      (isOpen_interior.mem_nhds (hK hqK))).exists
    rcases interior_subset hT 0 le_rfl with h | h <;>
      rw [φ.map_zero_apply] at h
    · exact Or.inl (mem_iUnion.2 ⟨T, hT, h⟩)
    · exact Or.inr (mem_iUnion.2 ⟨T, hT, h⟩)
  -- an orbit that stays in `U ∪ V` stays in one of them
  have hside : ∀ x (T T' : ℕ), φ T x ∈ I ∩ U → φ T' x ∈ I ∩ V → T ≤ T' → False := by
    intro x T T' hT hT' hle
    have hc : IsPreconnected ((fun t => φ t x) '' Icc (T : ℝ) T') :=
      isPreconnected_Icc.image _ (φ.continuous continuous_id continuous_const).continuousOn
    have hTT : (T : ℝ) ≤ T' := Nat.cast_le.2 hle
    have := hc.subset_left_of_subset_union hU hV hUV (by
      rintro _ ⟨t, ht, rfl⟩
      show φ t x ∈ U ∪ V
      rw [show φ t x = φ (t - T) (φ T x) by rw [← φ.map_add, sub_add_cancel]]
      exact interior_subset hT.1 _ (sub_nonneg.2 ht.1))
      ⟨φ T x, mem_image_of_mem (fun t => φ t x) (left_mem_Icc.2 hTT), hT.2⟩
      (mem_image_of_mem (fun t => φ t x) (right_mem_Icc.2 hTT))
    exact hUV.le_bot ⟨this, hT'.2⟩
  have hW0 : ∀ {O}, ∀ x ∈ attractor ψ S, x ∈ O → x ∈ W O := fun x hx hxO =>
    mem_iUnion.2 ⟨0, by simpa using ⟨hK hx, hxO⟩⟩
  obtain ⟨x, hxD, hxU, hxV⟩ := hD (W U) (W V) (hWo hU) (hWo hV) hcovD
    (hnA.imp fun x hx => ⟨hKD hx.1, hW0 x hx.1 (hAU hx)⟩)
    (hnB.imp fun x hx => ⟨hKD hx.1, hW0 x hx.1 (hBV hx)⟩)
  obtain ⟨T, hT⟩ := mem_iUnion.1 hxU
  obtain ⟨T', hT'⟩ := mem_iUnion.1 hxV
  rcases le_total T T' with h | h
  · exact hside x T T' hT hT' h
  · have hc : IsPreconnected ((fun t => φ t x) '' Icc (T' : ℝ) T) :=
      isPreconnected_Icc.image _ (φ.continuous continuous_id continuous_const).continuousOn
    have hTT : (T' : ℝ) ≤ T := Nat.cast_le.2 h
    have := hc.subset_left_of_subset_union hV hU hUV.symm (by
      rintro _ ⟨t, ht, rfl⟩
      show φ t x ∈ V ∪ U
      rw [union_comm, show φ t x = φ (t - T') (φ T' x) by rw [← φ.map_add, sub_add_cancel]]
      exact interior_subset hT'.1 _ (sub_nonneg.2 ht.1))
      ⟨φ T' x, mem_image_of_mem (fun t => φ t x) (left_mem_Icc.2 hTT), hT'.2⟩
      (mem_image_of_mem (fun t => φ t x) (right_mem_Icc.2 hTT))
    exact hUV.le_bot ⟨hT.2, this⟩

end FlowAttractor

end Canon
