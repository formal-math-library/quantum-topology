/-
A setting in which every triangle of the shadow has a disc edge.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineSubdivision
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.VertexGraph
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Reconstruction.Assembly

/-!
# Disc edges

In a derived subdivision every triangle of a full subcomplex of dimension two has an edge from
the centre of a triangle to that of one of its edges, and only two triangles lie on it.

## Main results

* `HandleCalculus.exists_discEdge_derived`: the edge.
* `HandleCalculus.exists_derived_setting_discEdge`: the setting, one subdivision up.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines

namespace HandleCalculus

/-- Every triangle of the derived subdivision in a two-dimensional full subcomplex has an edge
with just one other triangle on it. -/
theorem exists_discEdge_derived {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] {K : SimplicialComplex ℝ E} {c : Finset E → E} (hc : IsCentreMap K c)
    {X : Set E} (hfull : fullSet K X = X) (hdim : ∀ s ∈ (restrict K X).faces, s.card ≤ 3)
    {σ : Finset E} (hσ : σ ∈ (restrict (derived K c hc) X).faces) (hσc : σ.card = 3) :
    ∃ e σ', e ∈ (restrict (derived K c hc) X).faces ∧ e.card = 2 ∧
      σ' ∈ (restrict (derived K c hc) X).faces ∧ σ'.card = 3 ∧ σ' ≠ σ ∧ e ⊆ σ ∧ e ⊆ σ' ∧
      ∀ τ ∈ (restrict (derived K c hc) X).faces, τ.card = 3 → e ⊆ τ → τ = σ ∨ τ = σ' := by
  have hread : ∀ τ ∈ (restrict (derived K c hc) X).faces, τ.card = 3 → ∃ v a b : Finset E,
      v ∈ K.faces ∧ a ∈ K.faces ∧ b ∈ (restrict K X).faces ∧ v.card = 1 ∧ a.card = 2 ∧
      b.card = 3 ∧ v ⊆ a ∧ a ⊆ b ∧ τ = {c b, c a, c v} := by
    intro τ hτ hτc
    rw [faces_restrict_derived hc hfull] at hτ
    obtain ⟨C, hC, -, rfl⟩ := mem_derived.1 hτ
    have hCK : ∀ s ∈ C, s ∈ K.faces := fun s hs ↦ (hC.1 s hs).1
    rw [Finset.card_image_of_injOn (hc.injOn.mono fun s hs ↦ hCK s hs)] at hτc
    have hcard : InjOn Finset.card (C : Set (Finset E)) := fun s hs t ht h ↦
      (hC.2 s hs t ht).elim (fun hle ↦ Finset.eq_of_subset_of_card_le hle h.ge)
        fun hle ↦ (Finset.eq_of_subset_of_card_le hle h.le).symm
    have hrange : C.image Finset.card = {1, 2, 3} := Finset.eq_of_subset_of_card_le
      (fun n hn ↦ by
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hn
        have h1 := Finset.card_pos.2 (K.nonempty_of_mem_faces (hCK s hs))
        have h2 := hdim s (hC.1 s hs)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega)
      (by rw [Finset.card_image_of_injOn hcard, hτc]; simp)
    have hex : ∀ n ∈ ({1, 2, 3} : Finset ℕ), ∃ s ∈ C, s.card = n := fun n hn ↦
      Finset.mem_image.1 (hrange.symm ▸ hn)
    obtain ⟨v, hv, hvc⟩ := hex 1 (by simp)
    obtain ⟨a, ha, hac⟩ := hex 2 (by simp)
    obtain ⟨b, hb, hbc⟩ := hex 3 (by simp)
    have hle : ∀ s ∈ C, ∀ t ∈ C, s.card < t.card → s ⊆ t := fun s hs t ht h ↦
      (hC.2 s hs t ht).resolve_right fun hle ↦ absurd (Finset.card_le_card hle) (by omega)
    refine ⟨v, a, b, hCK v hv, hCK a ha, hC.1 b hb, hvc, hac, hbc, hle v hv a ha (by omega),
      hle a ha b hb (by omega), ?_⟩
    have hCe : C = {b, a, v} := (Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, hv, ha, hb])
      (by
        rw [hτc, Finset.card_insert_of_notMem, Finset.card_pair (fun h ↦ by rw [h] at hac; omega)]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h) <;> rw [h] at hbc <;> omega)).symm
    simp [hCe]
  obtain ⟨v, a, b, hv, ha, hb, hvc, hac, hbc, hva, hab, rfl⟩ := hread σ hσ hσc
  obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 hvc
  obtain ⟨w, hw, hwu⟩ : ∃ w ∈ a, w ≠ u :=
    Finset.exists_mem_ne (s := a) (by omega) u
  have hae : a = {u, w} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset (Finset.singleton_subset_iff.1 hva) (Finset.singleton_subset_iff.2 hw))
    (by rw [hac, Finset.card_pair hwu.symm])).symm
  have hwK : ({w} : Finset E) ∈ K.faces :=
    K.down_closed ha (Finset.singleton_subset_iff.2 hw) (Finset.singleton_nonempty w)
  have hne : ∀ s t : Finset E, s ∈ K.faces → t ∈ K.faces → s ≠ t → c s ≠ c t :=
    fun s t hs ht h e ↦ h (hc.injOn hs ht e)
  have hba : b ≠ a := fun h ↦ by rw [h] at hbc; omega
  have hbw : b ≠ {w} := fun h ↦ by rw [h] at hbc; simp at hbc
  have haw : a ≠ {w} := fun h ↦ by rw [h] at hac; simp at hac
  have hσ' : ({c b, c a, c {w}} : Finset E) ∈ (restrict (derived K c hc) X).faces := by
    rw [faces_restrict_derived hc hfull]
    refine mem_derived.2 ⟨{b, a, {w}}, ⟨?_, ?_⟩, Finset.insert_nonempty _ _,
      by simp [Finset.image_insert]⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hb, (restrict K X).down_closed hb hab (Finset.card_pos.1 (by omega)),
        (restrict K X).down_closed hb ((Finset.singleton_subset_iff.2 hw).trans hab)
          (Finset.singleton_nonempty w)⟩
    · simp [hab, hw, hab hw]
  refine ⟨{c b, c a}, {c b, c a, c {w}}, ?_, Finset.card_pair (hne b a hb.1 ha hba), hσ', ?_, ?_,
    by simp [Finset.insert_subset_iff], by simp [Finset.insert_subset_iff], fun τ hτ hτc he ↦ ?_⟩
  · exact (restrict (derived K c hc) X).down_closed hσ' (by simp [Finset.insert_subset_iff])
      (Finset.insert_nonempty _ _)
  · rw [Finset.card_insert_of_notMem, Finset.card_pair (hne a {w} ha hwK haw)]
    simp [hne b a hb.1 ha hba, hne b {w} hb.1 hwK hbw]
  · intro h
    have : c {w} ∈ ({c b, c a, c {u}} : Finset E) := h ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h' | h' | h'
    · exact hne b {w} hb.1 hwK hbw h'.symm
    · exact hne a {w} ha hwK haw h'.symm
    · exact hne {w} {u} hwK hv (by simpa using hwu) h'
  · obtain ⟨v', a', b', hv', ha', hb', hv'c, ha'c, hb'c, hva', hab', rfl⟩ := hread τ hτ hτc
    have hpick : ∀ s ∈ K.faces, c s ∈ ({c b', c a', c v'} : Finset E) →
        s = b' ∨ s = a' ∨ s = v' := fun s hs h ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h
      exacts [.inl (hc.injOn hs hb'.1 h), .inr (.inl (hc.injOn hs ha' h)),
        .inr (.inr (hc.injOn hs hv' h))]
    obtain rfl : b = b' := by
      rcases hpick b hb.1 (he (by simp)) with h | h | h
      exacts [h, by rw [h] at hbc; omega, by rw [h] at hbc; omega]
    obtain rfl : a = a' := by
      rcases hpick a ha (he (by simp)) with h | h | h
      exacts [by rw [h] at hac; omega, h, by rw [h] at hac; omega]
    obtain ⟨u', rfl⟩ := Finset.card_eq_one.1 hv'c
    have hu' : u' ∈ a := Finset.singleton_subset_iff.1 hva'
    rw [hae, Finset.mem_insert, Finset.mem_singleton] at hu'
    rcases hu' with rfl | rfl <;> simp

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]

/-- **The setting with disc edges.** -/
theorem exists_derived_setting_discEdge {W : SimplicialComplex ℝ E}
    (hW : W.IsCombinatorialManifoldWithBoundary 4) {X : Set E}
    (hX : IsFlatSimpleSubpolyhedron X W.space) {W' : SimplicialComplex ℝ F}
    (hW' : W'.IsCombinatorialManifoldWithBoundary 4) {X' : Set F}
    (hX' : IsFlatSimpleSubpolyhedron X' W'.space) {f : E → F}
    (hf : IsPiecewiseAffineBijOn f X X') :
    ∃ (K : SimplicialComplex ℝ E) (K' : SimplicialComplex ℝ F) (c : Finset E → E)
      (c' : Finset F → F) (hc : IsCentreMap K c) (hc' : IsCentreMap K' c')
      (c₁ : Finset E → E) (c₁' : Finset F → F),
      IsCentreMap (derived K c hc) c₁ ∧ IsCentreMap (derived K' c' hc') c₁' ∧
      K.IsCombinatorialManifoldWithBoundary 4 ∧ K'.IsCombinatorialManifoldWithBoundary 4 ∧
      IsSubdivision K W ∧ IsSubdivision K' W' ∧
      fullSet K X = X ∧ fullSet K' X' = X' ∧
      Disjoint X (K.boundary 4).space ∧ Disjoint X' (K'.boundary 4).space ∧
      IsVertexIso f (restrict K X) (restrict K' X') ∧
      (∀ s ∈ (restrict K X).faces, ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (s : Set E))) ∧
      (∀ s ∈ (restrict K X).faces, c' (s.image f) = f (c s)) ∧
      IsVertexIso f (restrict (derived K c hc) X) (restrict (derived K' c' hc') X') ∧
      (∀ r ∈ (restrict (derived K c hc) X).faces, c₁' (r.image f) = f (c₁ r)) ∧
      ∀ σ ∈ (restrict K X).faces, σ.card = 3 → ∃ e σ', e ∈ (restrict K X).faces ∧ e.card = 2 ∧
        σ' ∈ (restrict K X).faces ∧ σ'.card = 3 ∧ σ' ≠ σ ∧ e ⊆ σ ∧ e ⊆ σ' ∧
        ∀ τ ∈ (restrict K X).faces, τ.card = 3 → e ⊆ τ → τ = σ ∨ τ = σ' := by
  obtain ⟨K₀, K₀', c₀, c₀', hc₀, hc₀', c₁, c₁', hc₁, hc₁', hK₀, hK₀', hKW, hKW', hfull, hfull',
    hdisj, hdisj', hiso, haff, hcc, hiso₁, hcc₁⟩ := exists_derived_setting hW hX hW' hX' hf
  have hsub := isSubdivision_derived hc₀
  have hsub' := isSubdivision_derived hc₀'
  have hK : (derived K₀ c₀ hc₀).IsCombinatorialManifoldWithBoundary 4 :=
    isCombinatorialManifoldWithBoundary_of_bijOn (m := 3) hK₀ (finite_derived hK₀.1) (f := id)
      ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _,
        hsub.space_eq ▸ bijOn_id _⟩
  have hK' : (derived K₀' c₀' hc₀').IsCombinatorialManifoldWithBoundary 4 :=
    isCombinatorialManifoldWithBoundary_of_bijOn (m := 3) hK₀' (finite_derived hK₀'.1) (f := id)
      ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ F) _,
        hsub'.space_eq ▸ bijOn_id _⟩
  have hfull₁ := fullSet_derived hc₀ hfull
  have hfull₁' := fullSet_derived hc₀' hfull'
  have haff₁ : ∀ r ∈ (restrict (derived K₀ c₀ hc₀) X).faces,
      ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (r : Set E)) := fun r hr ↦ by
    rw [faces_restrict_derived hc₀ hfull] at hr
    obtain ⟨s, hs, hrs⟩ := (isSubdivision_derived _).exists_face r hr
    obtain ⟨g, hg⟩ := haff s hs
    exact ⟨g, hg.mono (convexHull_min hrs (convex_convexHull ℝ _))⟩
  obtain ⟨c₂, hc₂⟩ := GluingSpines.exists_isCentreMap (derived (derived K₀ c₀ hc₀) c₁ hc₁)
  have hiso₂ : IsVertexIso f (restrict (derived (derived K₀ c₀ hc₀) c₁ hc₁) X)
      (restrict (derived (derived K₀' c₀' hc₀') c₁' hc₁') X') := by
    rw [SimplicialComplex.ext (faces_restrict_derived hc₁ hfull₁),
      SimplicialComplex.ext (faces_restrict_derived hc₁' hfull₁')]
    exact hiso₁.derived _ _ hcc₁
  have haff₂ : ∀ r ∈ (restrict (derived (derived K₀ c₀ hc₀) c₁ hc₁) X).faces,
      ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (r : Set E)) := fun r hr ↦ by
    rw [faces_restrict_derived hc₁ hfull₁] at hr
    obtain ⟨s, hs, hrs⟩ := (isSubdivision_derived _).exists_face r hr
    obtain ⟨g, hg⟩ := haff₁ s hs
    exact ⟨g, hg.mono (convexHull_min hrs (convex_convexHull ℝ _))⟩
  obtain ⟨c₂', hc₂', hcc₂⟩ := exists_centres_compatible hiso₂ haff₂
    (hf.bijOn.injOn.mono (space_restrict.trans (fullSet_derived hc₁ hfull₁)).subset) hc₂
  exact ⟨derived K₀ c₀ hc₀, derived K₀' c₀' hc₀', c₁, c₁', hc₁, hc₁', c₂, c₂', hc₂, hc₂', hK, hK',
    ⟨hsub.space_eq.trans hKW.space_eq, fun s hs ↦ by
      obtain ⟨t, ht, hst⟩ := hsub.exists_face s hs
      obtain ⟨r, hr, htr⟩ := hKW.exists_face t ht
      exact ⟨r, hr, hst.trans (convexHull_min htr (convex_convexHull ℝ _))⟩⟩,
    ⟨hsub'.space_eq.trans hKW'.space_eq, fun s hs ↦ by
      obtain ⟨t, ht, hst⟩ := hsub'.exists_face s hs
      obtain ⟨r, hr, htr⟩ := hKW'.exists_face t ht
      exact ⟨r, hr, hst.trans (convexHull_min htr (convex_convexHull ℝ _))⟩⟩,
    hfull₁, hfull₁', space_boundary_of_subdivision hK₀ hK hsub ▸ hdisj,
    space_boundary_of_subdivision hK₀' hK' hsub' ▸ hdisj', hiso₁, haff₁, hcc₁, hiso₂, hcc₂,
    fun _ hσ hσc ↦ exists_discEdge_derived hc₀ hfull
      (fun s hs ↦ card_le_three_of_subset hfull hX.1 hs.1 hs.2) hσ hσc⟩

end HandleCalculus
