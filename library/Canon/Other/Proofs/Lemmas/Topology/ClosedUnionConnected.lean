import Mathlib.Topology.Connected.Clopen

/-!
# Connectedness of one of two closed sets

Of two closed sets with connected union and connected intersection each is connected.

## Main results

* `Canon.isPreconnected_of_union_of_inter`
-/

noncomputable section

open Set Topology

namespace Canon

/-- If two closed sets have preconnected union and intersection, the first is preconnected. -/
theorem isPreconnected_of_union_of_inter {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hu : IsPreconnected (A ∪ B))
    (hi : IsPreconnected (A ∩ B)) : IsPreconnected A := by
  rw [isPreconnected_closed_iff]
  intro u v hu' hv' hcov hAu hAv
  by_contra he
  rw [not_nonempty_iff_eq_empty] at he
  wlog hiu : A ∩ B ⊆ u generalizing u v
  · refine this v u hv' hu' (union_comm u v ▸ hcov) hAv hAu (inter_comm u v ▸ he) fun x hx => ?_
    obtain ⟨y, hy, hyu⟩ := not_subset.1 hiu
    by_contra hxv
    obtain ⟨z, hz, hz'⟩ := isPreconnected_closed_iff.1 hi u v hu' hv' (inter_subset_left.trans hcov)
      ⟨x, hx, (hcov hx.1).resolve_right hxv⟩ ⟨y, hy, (hcov hy.1).resolve_left hyu⟩
    exact absurd (show z ∈ A ∩ (u ∩ v) from ⟨hz.1, hz'⟩) (by simp [he])
  obtain ⟨z, hz, hz'⟩ := isPreconnected_closed_iff.1 hu (A ∩ u ∪ B) (A ∩ v)
    ((hA.inter hu').union hB) (hA.inter hv')
    (fun x hx => hx.elim (fun h => (hcov h).elim (fun h' => .inl (.inl ⟨h, h'⟩))
      fun h' => .inr ⟨h, h'⟩) fun h => .inl (.inr h))
    (hAu.mono fun x hx => ⟨.inl hx.1, .inl hx⟩) (hAv.mono fun x hx => ⟨.inl hx.1, hx⟩)
  have h0 : ∀ x, x ∈ A → x ∈ u → x ∈ v → False := fun x h1 h2 h3 => by
    have : x ∈ A ∩ (u ∩ v) := ⟨h1, h2, h3⟩
    simp [he] at this
  exact hz'.1.elim (fun h => h0 z h.1 h.2 hz'.2.2)
    fun h => h0 z hz'.2.1 (hiu ⟨hz'.2.1, h⟩) hz'.2.2

end Canon
