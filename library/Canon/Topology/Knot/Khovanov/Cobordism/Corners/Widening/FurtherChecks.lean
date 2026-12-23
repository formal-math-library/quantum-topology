import Canon.Topology.Knot.Khovanov.Cobordism.Corners

open Set

namespace OneCobordism

variable {M N : OrientedZeroManifold}

/-- The matching `arc` is read off the manifold: the arc with tail `t` ends at the head `h`
exactly when the boundary point `h` lies in the connected component of the boundary point `t`.
It holds for every `(m, n)`-cobordism (`StdCobordism m n`) as it stands.
See more: Khovanov, A functor-valued invariant of tangles, §6.4 (unnumbered).
Catalogue: qt-def-oriented-0-manifold-n-and-m-n-cobordisms. -/
theorem arc_eq_iff_connected (c : OneCobordism M N) (t : Tail M N) (h : Head M N) :
    c.arc t = h ↔ c.boundary (Sum.map Subtype.val Subtype.val h) ∈
      connectedComponent (c.boundary (Sum.map Subtype.val Subtype.val t)) := by
  classical
  have hT : c.boundary (Sum.map Subtype.val Subtype.val t) = .inl ⟨t, 0⟩ := by
    rcases t with ⟨x, hx⟩ | ⟨y, hy⟩
    · simp [OneCobordism.boundary, hx]
    · simp [OneCobordism.boundary, hy]
  have hH : c.boundary (Sum.map Subtype.val Subtype.val h) = .inl ⟨c.arc.symm h, 1⟩ := by
    rcases h with ⟨x, hx⟩ | ⟨y, hy⟩
    · simp [OneCobordism.boundary, hx]
    · simp [OneCobordism.boundary, hy]
  rw [hT, hH]
  constructor
  · rintro rfl
    rw [Equiv.symm_apply_apply]
    exact (isPreconnected_range (continuous_inl.comp continuous_sigmaMk)).subset_connectedComponent
      ⟨0, rfl⟩ ⟨1, rfl⟩
  · intro hmem
    let g : c.space → Bool := Sum.elim (fun p => decide (p.1 = t)) (fun _ => false)
    have hg : Continuous g :=
      continuous_sum_dom.2 ⟨continuous_sigma fun i =>
        show Continuous fun _ : unitInterval => decide (i = t) from continuous_const,
        continuous_const⟩
    have hs : IsClopen (g ⁻¹' {true}) := (isClopen_discrete _).preimage hg
    have hm := hs.connectedComponent_subset (x := .inl ⟨t, 0⟩) (by simp [g]) hmem
    have ht : c.arc.symm h = t := by simpa [g] using hm
    exact (c.arc.symm_apply_eq.1 ht).symm

end OneCobordism
