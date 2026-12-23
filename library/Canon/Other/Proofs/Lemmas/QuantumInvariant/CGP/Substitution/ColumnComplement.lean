import Canon.Other.Proofs.Lemmas.Manifold.Graph.Complement
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Substitution.GeneralPosition

/-!
# The complement of a graph and a column

In a closed connected three-manifold the complement of a graph and of a column of a chart is
connected, also without one point more, when the graph meets the boundary of the column in the
middle plane only: a path that misses the middle rectangle, the strands and the coupons outside
is moved off the whole column.

## Main results

* `Canon.EmbeddedRibbonGraph.isPreconnected_compl_column`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.EmbeddedRibbonGraph

open Skein Skein.RibbonTangle

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
  (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M) {o : ManifoldOrientation (𝓡 3) M}

/-- The complement of a graph, of a column and of a point off both is connected. -/
theorem isPreconnected_compl_column {φ : Space → M} (hφ : IsPositiveEmbedding o φ) {δ : ℝ}
    (hδ : 0 < δ)
    (hside : ∀ x ∈ columnBox (-(1 + δ)) (1 + δ), φ x ∈ T.image →
      (|x 0| < 1 ∧ |x 1| < 1 + δ ∧ |x 2| < 1) ∨ x 2 = 0)
    (hcoupon : ∀ c, Disjoint (T.coupon c '' Icc 0 1) (φ '' columnBox (-(1 + δ)) (1 + δ)) ∨
      T.coupon c '' Icc 0 1 ⊆ φ '' columnBox (-(1 + δ)) (1 + δ))
    {p : M} (hp : p ∉ T.image ∪ φ '' columnBox (-(1 + δ)) (1 + δ)) :
    IsPreconnected (T.image ∪ φ '' columnBox (-(1 + δ)) (1 + δ) ∪ {p})ᶜ := by
  set C := φ '' columnBox (-(1 + δ)) (1 + δ)
  obtain ⟨n, sq, hsm, himm, hinj, hout, hmiddle, hsq⟩ := T.exists_squares_column hφ hδ
  set B := ⋃ i, sq i '' Icc (0 : ℝ × ℝ) 1
  have hBc : IsClosed B :=
    (isCompact_iUnion fun i => isCompact_Icc.image (hsm i).continuous).isClosed
  set S := ⋃ e, T.curve e '' T.domain e
  have hS : IsClosed S := by
    refine (isCompact_iUnion fun e => ?_).isClosed
    rcases e with i | i
    · show IsCompact ((fun t => (T.loop i t).proj) '' univ)
      rw [image_univ, ← Periodic.image_Icc (fun t => congrArg (fun q => q.proj)
        (T.isFramedLinkBand.periodic i t)) one_pos 0]
      exact isCompact_Icc.image (T.isFramedLinkBand.contMDiff_proj i).continuous
    · exact isCompact_Icc.image_of_continuousOn ((Bundle.contMDiff_proj (IB := 𝓡 3)
        (TangentSpace (𝓡 3) : M → Type _)).comp_contMDiffOn (T.smooth_edge i)).continuousOn
  -- the strands do not disconnect what the squares leave
  have hconn : IsPreconnected (Bᶜ \ (S ∪ {p})) := by
    refine isPreconnected_diff_of_subset_curveImages (I := 𝓡 3)
      (γ := Sum.elim T.curve (Sum.elim
        (fun (e : T.Strand × Fin 2) (_ : ℝ) => T.curve e.1 ((e.2 : ℕ) : ℝ))
        fun (_ : Unit) (_ : ℝ) => p))
      (s := Sum.elim (fun e => interior (T.domain e)) fun _ => univ)
      (by simp) hBc.isOpen_compl ?_ ?_ (hS.union isClosed_singleton) ?_
    · have hI : Icc (0 : ℝ × ℝ) 1 = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
        (Icc_prod_Icc (0 : ℝ) 1 (0 : ℝ) 1).symm
      exact isPreconnected_compl_pieces hsm (fun _ => isCompact_Icc)
        (fun _ => hI ▸ (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1))
        (c := fun _ => ((1 / 2, 1 / 2) : ℝ × ℝ))
        (fun _ => by rw [hI, interior_prod_eq]; simp; norm_num) himm hinj
    · rintro (e | e) t ht
      · rcases e with i | i
        · exact ((T.isFramedLinkBand.contMDiff_proj i).of_le (by simp)).contMDiffAt
        · exact (((Bundle.contMDiff_proj (IB := 𝓡 3)
            (TangentSpace (𝓡 3) : M → Type _)).comp_contMDiffOn (T.smooth_edge i)).of_le
              (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contMDiffAt (mem_interior_iff_mem_nhds.1 ht)
      · rcases e with e | e <;> exact contMDiffAt_const
    · rintro x (hx | rfl)
      · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
        by_cases hti : t ∈ interior (T.domain e)
        · exact mem_iUnion.2 ⟨.inl e, t, hti, rfl⟩
        obtain ⟨b, rfl⟩ : ∃ b : Fin 2, ((b : ℕ) : ℝ) = t := by
          rcases e with i | i
          · exact absurd (show t ∈ interior (univ : Set ℝ) by simp) hti
          · change t ∈ Icc (0 : ℝ) 1 at ht
            rw [show interior (T.domain (.inr i)) = Ioo (0 : ℝ) 1 from interior_Icc] at hti
            rcases ht.1.lt_or_eq with h | h
            · rcases ht.2.lt_or_eq with h' | h'
              · exact absurd ⟨h, h'⟩ hti
              · exact ⟨1, by simp [h']⟩
            · exact ⟨0, by simp [← h]⟩
        exact mem_iUnion.2 ⟨.inr (.inl (e, b)), 0, trivial, rfl⟩
      · exact mem_iUnion.2 ⟨.inr (.inr ()), 0, trivial, rfl⟩
  -- paths are moved off the column
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  have hsub : ∀ x ∈ (T.image ∪ C ∪ {p})ᶜ, x ∈ Bᶜ \ (S ∪ {p}) := fun x hx =>
    ⟨fun h => hx (.inl (hsq h)), fun h => h.elim (fun h => hx (.inl (.inl (.inl h))))
      fun h => hx (.inr h)⟩
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨γ, hγ⟩ := ((hBc.isOpen_compl.sdiff (hS.union isClosed_singleton)
    ).isConnected_iff_isPathConnected.1 ⟨⟨a, hsub a ha⟩, hconn⟩).joinedIn a (hsub a ha) b
      (hsub b hb)
  have hFT : Disjoint (T.image ∪ C) {a, b, p} := by
    refine disjoint_right.2 ?_
    rintro x (rfl | rfl | rfl)
    exacts [fun h => ha (.inl h), fun h => hb (.inl h), hp]
  have hT' : ∀ w ∈ T.image, w ∉ C → w ∉ range γ := by
    rintro _ hw hwC ⟨u, rfl⟩
    rcases hw with hw | hw
    · exact (hγ u).2 (.inl hw)
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hw
      rcases hcoupon c with h | h
      · exact (hγ u).1 (hout c h hc)
      · exact hwC (h hc)
  obtain ⟨D, hD, hd⟩ := T.exists_isotopy_off_column_of_disjoint (K := range γ) hφ hδ hside
    (isCompact_range γ.continuous).isClosed hT'
    (fun x hx hx2 => fun ⟨u, hu⟩ => (hγ u).1 (hu ▸ hmiddle x hx hx2))
    (Set.toFinite _).isClosed hFT
  have hfix : ∀ x ∈ ({a, b, p} : Set M), D x = x := fun x hx =>
    hD.apply_of_notMem fun h => h hx
  refine ⟨range (D ∘ γ), ?_, ⟨0, ?_⟩, ⟨1, ?_⟩,
    (isPreconnected_range (hD.contMDiff.continuous.comp γ.continuous))⟩
  · rintro _ ⟨u, rfl⟩ (h | h)
    · exact disjoint_left.1 hd h (mem_image_of_mem D (mem_range_self u))
    · obtain ⟨D', rfl⟩ := hD.exists_diffeomorph
      exact (hγ u).2 (.inr (D'.injective ((mem_singleton_iff.1 h).trans
        (hfix p (.inr (.inr rfl))).symm)))
  · rw [comp_apply, γ.source, hfix a (.inl rfl)]
  · rw [comp_apply, γ.target, hfix b (.inr (.inl rfl))]

end Canon.EmbeddedRibbonGraph

end
