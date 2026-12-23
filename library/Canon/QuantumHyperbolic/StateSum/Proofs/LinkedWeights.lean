/-
Barycentric weights in which a link is a union of edges.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.CutTriangulation
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.VertexMap

/-!
# Weights in which a link is a union of edges

A tame link in a closed 3-manifold is a union of edges of barycentric weights with vertex maps on
numbered vertices, two edges at each of its vertices: the cut triangulation of a smooth model in
which the link is straight has a subdivision with vertex maps, and in a chart in which the link is
the axis the link leaves a vertex along one edge on either side.

## Main definitions

* `QuantumHyperbolic.IsLinkEdges`: edges which cover a set, two or none at each vertex.

## Main results

* `QuantumHyperbolic.IsStraightLink.exists_isLinkEdges`
* `QuantumHyperbolic.IsTameLink.exists_isLinkEdges`
-/

noncomputable section

open Set Function Filter Topology Metric Geometry TopologicalSpace
open scoped Manifold ContDiff

namespace Manifold3

namespace Weights

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {V U : Type*}

/-- Weights read through a homeomorphism. -/
def comap (W : Weights M V) (e : N ≃ₜ M) : Weights N V where
  faces := W.faces
  nonempty := W.nonempty
  mono := W.mono
  weight v p := W.weight v (e p)
  continuous_weight v := (W.continuous_weight v).comp e.continuous
  weight_nonneg v p := W.weight_nonneg v (e p)
  carrier p := W.carrier (e p)
  mem_carrier := W.mem_carrier
  carrier_mem p := W.carrier_mem (e p)
  sum_carrier p := W.sum_carrier (e p)
  eq_of_weight p q h := e.injective (W.eq_of_weight _ _ h)
  exists_point s hs w hw hw₁ := by
    obtain ⟨p, hp⟩ := W.exists_point s hs w hw hw₁
    exact ⟨e.symm p, fun v => by rw [e.apply_symm_apply]; exact hp v⟩
  finite_star := W.finite_star
  isCompact_face s hs := by
    exact (Homeomorph.isCompact_preimage e (s := {p | W.carrier p ⊆ s})).2 (W.isCompact_face s hs)

/-- The closed simplices of the weights read through a homeomorphism. -/
theorem closedFace_comap (W : Weights M V) (e : N ≃ₜ M) (s : Finset V) :
    (W.comap e).closedFace s = e ⁻¹' W.closedFace s := rfl

variable [DecidableEq U]

/-- Weights with the vertices renamed by a map with a left inverse on them. -/
def relabel (W : Weights M V) (f : V → U) (g : U → V)
    (hgf : ∀ s ∈ W.faces, ∀ v ∈ s, g (f v) = v) : Weights M U where
  faces := Finset.image f '' W.faces
  nonempty := by
    rintro _ ⟨s, hs, rfl⟩
    exact (W.nonempty s hs).image f
  mono := by
    rintro _ ⟨s, hs, rfl⟩ t ht htne
    obtain ⟨t', ht', rfl⟩ := Finset.subset_image_iff.1 ht
    exact ⟨t', W.mono s hs t' ht' (Finset.image_nonempty.1 htne), rfl⟩
  weight u p := if f (g u) = u then W.weight (g u) p else 0
  continuous_weight u := by
    split_ifs
    exacts [W.continuous_weight _, continuous_const]
  weight_nonneg u p := by
    split_ifs
    exacts [W.weight_nonneg _ _, le_rfl]
  carrier p := (W.carrier p).image f
  mem_carrier {u p} := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [hgf _ (W.carrier_mem p) v hv, if_pos rfl]
      exact W.mem_carrier.1 hv
    · intro h
      split_ifs at h with hu
      exacts [⟨g u, W.mem_carrier.2 h, hu⟩, absurd h (lt_irrefl 0)]
  carrier_mem p := mem_image_of_mem _ (W.carrier_mem p)
  sum_carrier p := by
    have hcar := hgf _ (W.carrier_mem p)
    rw [Finset.sum_image fun v hv v' hv' h => by rw [← hcar v hv, h, hcar v' hv']]
    exact (Finset.sum_congr rfl fun v hv => by rw [hcar v hv, if_pos rfl]).trans (W.sum_carrier p)
  eq_of_weight p q h := W.eq_of_weight p q fun v => by
    by_cases hv : {v} ∈ W.faces
    · have := h (f v)
      rwa [hgf _ hv v (Finset.mem_singleton_self v), if_pos rfl, if_pos rfl] at this
    · have h0 : ∀ p, W.weight v p = 0 := fun p => weight_eq_zero fun h' =>
        hv (W.mono _ (W.carrier_mem p) _ (Finset.singleton_subset_iff.2 h')
          (Finset.singleton_nonempty v))
      rw [h0, h0]
  exists_point := by
    rintro _ ⟨s, hs, rfl⟩ w hw hw₁
    have hinj : InjOn f (s : Set V) := fun v hv v' hv' h => by
      rw [← hgf s hs v hv, h, hgf s hs v' hv']
    rw [Finset.sum_image hinj] at hw₁
    obtain ⟨p, hp⟩ := W.exists_point s hs (w ∘ f) (fun v hv => hw _ (Finset.mem_image_of_mem f hv))
      hw₁
    refine ⟨p, fun u => ?_⟩
    by_cases hu : f (g u) = u
    · rw [if_pos hu, hp]
      by_cases hgu : g u ∈ s
      · rw [indicator_of_mem (Finset.mem_coe.2 hgu), indicator_of_mem (Finset.mem_coe.2
          (hu ▸ Finset.mem_image_of_mem f hgu)), comp_apply, hu]
      · rw [indicator_of_notMem (Finset.mem_coe.not.2 hgu), indicator_of_notMem]
        intro h
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h)
        exact hgu ((hgf s hs v hv).symm ▸ hv)
    · rw [if_neg hu, indicator_of_notMem]
      intro h
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h)
      exact hu (by rw [hgf s hs v hv])
  finite_star u := by
    refine ((W.finite_star (g u)).image (Finset.image f)).subset ?_
    rintro _ ⟨⟨s, hs, rfl⟩, hu⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
    exact ⟨s, ⟨hs, (hgf s hs v hv).symm ▸ hv⟩, rfl⟩
  isCompact_face := by
    rintro _ ⟨s, hs, rfl⟩
    refine (congrArg IsCompact ?_).mpr (W.isCompact_face s hs)
    ext p
    refine ⟨fun h v hv => ?_, fun h => Finset.image_subset_image h⟩
    obtain ⟨v', hv', hvv'⟩ := Finset.mem_image.1 (h (Finset.mem_image_of_mem f hv))
    rwa [← hgf _ (W.carrier_mem p) v hv, ← hvv', hgf s hs v' hv']

/-- The closed simplices of renamed weights. -/
theorem closedFace_relabel (W : Weights M V) (f : V → U) (g : U → V)
    (hgf : ∀ s ∈ W.faces, ∀ v ∈ s, g (f v) = v) {s : Finset V} (hs : s ∈ W.faces) :
    (W.relabel f g hgf).closedFace (s.image f) = W.closedFace s := by
  ext p
  refine ⟨fun h v hv => ?_, fun h => Finset.image_subset_image h⟩
  obtain ⟨v', hv', hvv'⟩ := Finset.mem_image.1 (h (Finset.mem_image_of_mem f hv))
  rwa [← hgf _ (W.carrier_mem p) v hv, ← hvv', hgf s hs v' hv']

end Weights

/-- Vertex maps read through a homeomorphism. -/
def VertexMaps.comap {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {V : Type*}
    {W : Weights M V} (P : VertexMaps W) (e : N ≃ₜ M) : VertexMaps (W.comap e) where
  pos := P.pos
  injOn v _ hp _ hq h := e.injective (P.injOn v hp hq h)

/-- Vertex maps with the vertices renamed. -/
def VertexMaps.relabel {M : Type*} [TopologicalSpace M] {V U : Type*} [DecidableEq U]
    {W : Weights M V} (P : VertexMaps W) (f : V → U) (g : U → V)
    (hgf : ∀ s ∈ W.faces, ∀ v ∈ s, g (f v) = v) : VertexMaps (W.relabel f g hgf) where
  pos u u' := P.pos (g u) (g u')
  injOn u := by
    have hmem : ∀ p ∈ (W.relabel f g hgf).openStar {u}, p ∈ W.openStar {g u} := fun p hp => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hp (Finset.mem_singleton_self u))
      exact Finset.singleton_subset_iff.2 ((hgf _ (W.carrier_mem p) v hv).symm ▸ hv)
    have hmap : ∀ p ∈ (W.relabel f g hgf).openStar {u},
        (W.relabel f g hgf).linearMapAt (fun u' => P.pos (g u) (g u')) u p =
          W.linearMapAt (P.pos (g u)) (g u) p := fun p hp => by
      have hcar := hgf _ (W.carrier_mem p)
      rw [Weights.linearMapAt_eq_carrier _ hp, Weights.linearMapAt_eq_carrier _ (hmem p hp)]
      refine (Finset.sum_image fun v hv v' hv' h => by rw [← hcar v hv, h, hcar v' hv']).trans
        (Finset.sum_congr rfl fun v hv => ?_)
      show (if f (g (f v)) = f v then W.weight (g (f v)) p else 0) • P.pos (g u) (g (f v)) = _
      rw [hcar v hv, if_pos rfl]
    exact fun p hp q hq h => P.injOn (g u) (hmem p hp) (hmem q hq) (hmap p hp ▸ hmap q hq ▸ h)

end Manifold3

namespace QuantumHyperbolic

open Manifold3 Canon

variable {M : Type*} [TopologicalSpace M] {V : Type*} [DecidableEq V]

/-- Edges which cover the set, two or none of them at each vertex. -/
structure IsLinkEdges (W : Weights M V) (H : Finset (Finset V)) (L : Set M) : Prop where
  /-- They are simplices. -/
  mem_faces : ∀ e ∈ H, e ∈ W.faces
  /-- They have two ends. -/
  card_eq_two : ∀ e ∈ H, e.card = 2
  /-- A vertex is on two of them or on none. -/
  degree : ∀ a, (H.filter (a ∈ ·)).card = 0 ∨ (H.filter (a ∈ ·)).card = 2
  /-- They cover the set exactly. -/
  iUnion_eq : (⋃ e ∈ H, W.closedFace e) = L

/-- Link edges read through a homeomorphism. -/
theorem IsLinkEdges.comap {N : Type*} [TopologicalSpace N] {W : Weights M V}
    {H : Finset (Finset V)} {L : Set M} (h : IsLinkEdges W H L) (e : N ≃ₜ M) :
    IsLinkEdges (W.comap e) H (e ⁻¹' L) :=
  ⟨h.mem_faces, h.card_eq_two, h.degree, by
    rw [← h.iUnion_eq, preimage_iUnion₂]
    rfl⟩

/-- Link edges renamed. -/
theorem IsLinkEdges.relabel {U : Type*} [DecidableEq U] {W : Weights M V}
    {H : Finset (Finset V)} {L : Set M} (h : IsLinkEdges W H L) (f : V → U) (g : U → V)
    (hgf : ∀ s ∈ W.faces, ∀ v ∈ s, g (f v) = v) :
    IsLinkEdges (W.relabel f g hgf) (H.image (Finset.image f)) L := by
  have hback : ∀ e ∈ H, (e.image f).image g = e := fun e he => by
    rw [Finset.image_image]
    exact (Finset.image_congr fun v hv => hgf e (h.mem_faces e he) v hv).trans Finset.image_id
  have hinj : InjOn (Finset.image f) (H : Set (Finset V)) := fun e he e' he' h' => by
    rw [← hback e he, h', hback e' he']
  refine ⟨?_, ?_, fun u => ?_, ?_⟩
  · simp only [Finset.forall_mem_image]
    exact fun e he => mem_image_of_mem _ (h.mem_faces e he)
  · simp only [Finset.forall_mem_image]
    exact fun e he => (Finset.card_image_of_injOn fun v hv v' hv' h' => by
      rw [← hgf e (h.mem_faces e he) v hv, h', hgf e (h.mem_faces e he) v' hv']).trans
      (h.card_eq_two e he)
  · rw [Finset.filter_image, Finset.card_image_of_injOn
      (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]
    by_cases hu : f (g u) = u
    · rw [Finset.filter_congr (q := (g u ∈ ·)) fun e he => ⟨fun hue => ?_,
        fun hue => hu ▸ Finset.mem_image_of_mem f hue⟩]
      · exact h.degree (g u)
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hue
        rwa [hgf e (h.mem_faces e he) v hv]
    · refine Or.inl (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun e he hue => hu ?_))
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hue
      rw [hgf e (h.mem_faces e he) v hv]
  · rw [← h.iUnion_eq, Finset.set_biUnion_finset_image]
    exact iUnion₂_congr fun e he => Weights.closedFace_relabel W f g hgf (h.mem_faces e he)

variable [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {W : Weights M V}

omit [T2Space M] in
/-- The edges inside a straight set which is cut by the weights are two or none at each vertex. -/
theorem IsStraightLink.isLinkEdges {L : Set M} (hs : IsStraightLink L) (hfin : W.faces.Finite)
    (hcut : ∀ p ∈ L, W.closedFace (W.carrier p) ⊆ L)
    (hdim : ∀ s ∈ W.faces, W.closedFace s ⊆ L → s.card ≤ 2) :
    ∃ H, IsLinkEdges W H L := by
  classical
  set H := hfin.toFinset.filter fun e => e.card = 2 ∧ W.closedFace e ⊆ L
  have hH : ∀ e, e ∈ H ↔ e ∈ W.faces ∧ e.card = 2 ∧ W.closedFace e ⊆ L := fun e => by
    simp [H]
  -- near a vertex on the set the two sides of the axis are two of the edges
  have key : ∀ a p, p ∈ L → W.carrier p = {a} → (H.filter (a ∈ ·)).card = 2 := by
    intro a p hp hpa
    obtain ⟨c, -, -, hpc, -, -, hcL⟩ := hs p hp
    obtain ⟨hs0, hps⟩ := (axis_spec hcL).2 p hpc hp
    set s₀ := c p 2
    set τ : ℝ → M := fun s => c.symm (axisPoint s)
    set T : Set ℝ := axisPoint ⁻¹' (c.target ∩ c.symm ⁻¹' W.openStar {a})
    have hT : IsOpen T := (c.isOpen_inter_preimage_symm (Weights.isOpen_openStar _)).preimage
      continuous_axisPoint
    have hpT : s₀ ∈ T := ⟨hs0, by rw [mem_preimage, hps]; exact hpa.ge⟩
    obtain ⟨η, hη, hηT⟩ := Metric.isOpen_iff.1 hT s₀ hpT
    rw [Real.ball_eq_Ioo] at hηT
    set J := Ioo (s₀ - η) (s₀ + η)
    have hτc : ContinuousOn τ J := c.continuousOn_symm.comp continuous_axisPoint.continuousOn
      fun s hs => (hηT hs).1
    have hτi : InjOn τ J := fun s hs s' hs' h => by
      simpa [axisPoint] using congrFun (c.symm.injOn (hηT hs).1 (hηT hs').1 h) 2
    have hτe : ∀ s ∈ J, s ≠ s₀ → ∃ b, b ≠ a ∧ {a, b} ∈ H ∧ W.carrier (τ s) = {a, b} := by
      intro s hs hne
      have hsL : τ s ∈ L := (axis_spec hcL).1 s (hηT hs).1
      have has : a ∈ W.carrier (τ s) := (hηT hs).2 (Finset.mem_singleton_self a)
      have hsub := hcut _ hsL
      have hcard := hdim _ (W.carrier_mem _) hsub
      have h2 : (W.carrier (τ s)).card = 2 := by
        refine le_antisymm hcard (not_lt.1 fun hlt => hne (hτi hs (by simpa [J] using hη) ?_))
        have hcar : W.carrier (τ s) = {a} := Finset.eq_singleton_iff_unique_mem.2
          ⟨has, fun b hb => Finset.card_le_one.1 (by omega) b hb a has⟩
        show τ s = c.symm (axisPoint s₀)
        rw [hps]
        refine W.eq_of_weight _ _ fun v => ?_
        rcases eq_or_ne v a with rfl | hv
        · have h1 := W.sum_carrier (τ s)
          have h1' := W.sum_carrier p
          rw [hcar, Finset.sum_singleton] at h1
          rw [hpa, Finset.sum_singleton] at h1'
          rw [h1, h1']
        · rw [Weights.weight_eq_zero (by simp [hcar, hv]),
            Weights.weight_eq_zero (by simp [hpa, hv])]
      obtain ⟨x, y, hxy, hc2⟩ := Finset.card_eq_two.1 h2
      obtain ⟨b, hba, hb⟩ : ∃ b, b ≠ a ∧ W.carrier (τ s) = {a, b} := by
        rw [hc2, Finset.mem_insert, Finset.mem_singleton] at has
        rcases has with rfl | rfl
        · exact ⟨y, hxy.symm, hc2⟩
        · exact ⟨x, hxy, hc2.trans (Finset.pair_comm _ _)⟩
      exact ⟨b, hba, (hH _).2 ⟨hb ▸ W.carrier_mem _, hb ▸ h2, hb ▸ hsub⟩, hb⟩
    -- the other end does not change along a side
    have hside : ∀ I : Set ℝ, IsPreconnected I → I.Nonempty → I ⊆ J → s₀ ∉ I →
        ∃ b, b ≠ a ∧ {a, b} ∈ H ∧ ∀ s ∈ I, W.carrier (τ s) = {a, b} := by
      intro I hI ⟨s, hs⟩ hIJ hs₀
      obtain ⟨b, hba, hbH, hb⟩ := hτe s (hIJ hs) fun h => hs₀ (h ▸ hs)
      refine ⟨b, hba, hbH, fun s' hs' => ?_⟩
      obtain ⟨b', hba', -, hb'⟩ := hτe s' (hIJ hs') fun h => hs₀ (h ▸ hs')
      by_contra hne
      have hbb : b' ≠ b := fun h => hne (h ▸ hb')
      have hcw : ∀ v, ContinuousOn (fun s => W.weight v (τ s)) I := fun v =>
        (W.continuous_weight v).comp_continuousOn (hτc.mono hIJ)
      have hone : ∀ t ∈ I, W.weight b (τ t) = 0 ∨ W.weight a (τ t) + W.weight b (τ t) = 1 := by
        intro t ht
        obtain ⟨d, hda, -, hd⟩ := hτe t (hIJ ht) fun h => hs₀ (h ▸ ht)
        rcases eq_or_ne d b with rfl | hdb
        · right
          have := W.sum_carrier (τ t)
          rwa [hd, Finset.sum_pair hda.symm] at this
        · exact Or.inl (Weights.weight_eq_zero (by simp [hd, hba, Ne.symm hdb]))
      have hpos : ∀ t ∈ I, W.weight a (τ t) < 1 := by
        intro t ht
        obtain ⟨d, hda, -, hd⟩ := hτe t (hIJ ht) fun h => hs₀ (h ▸ ht)
        have h1 := W.sum_carrier (τ t)
        rw [hd, Finset.sum_pair hda.symm] at h1
        linarith [W.mem_carrier.1 (show d ∈ W.carrier (τ t) by simp [hd])]
      -- the share of `b` in what `a` leaves takes no value between zero and one
      set F : ℝ → ℝ := fun t => W.weight b (τ t) / (1 - W.weight a (τ t))
      have hF : ContinuousOn F I := (hcw b).div (continuousOn_const.sub (hcw a))
        fun t ht => (sub_pos.2 (hpos t ht)).ne'
      have hF1 : F s = 1 := by
        have h1 := W.sum_carrier (τ s)
        rw [hb, Finset.sum_pair hba.symm] at h1
        exact (div_eq_one_iff_eq (sub_pos.2 (hpos s hs)).ne').2 (by linarith)
      have hF0 : F s' = 0 := by
        simp [F, Weights.weight_eq_zero (show b ∉ W.carrier (τ s') by simp [hb', hba, hbb.symm])]
      obtain ⟨t, ht, hFt⟩ := hI.intermediate_value hs' hs hF
        (show (1 / 2 : ℝ) ∈ Icc (F s') (F s) by rw [hF0, hF1]; norm_num)
      rcases hone t ht with h | h
      · simp [F, h] at hFt
      · have : F t = 1 := (div_eq_one_iff_eq (sub_pos.2 (hpos t ht)).ne').2 (by linarith)
        norm_num [this] at hFt
    have hl : s₀ - η / 2 ∈ Ioo (s₀ - η) s₀ := ⟨by linarith, by linarith⟩
    have hr : s₀ + η / 2 ∈ Ioo s₀ (s₀ + η) := ⟨by linarith, by linarith⟩
    obtain ⟨b₁, hb₁a, hb₁H, hb₁⟩ := hside _ isPreconnected_Ioo ⟨_, hl⟩
      (Ioo_subset_Ioo_right (by linarith)) fun h => lt_irrefl _ h.2
    obtain ⟨b₂, hb₂a, hb₂H, hb₂⟩ := hside _ isPreconnected_Ioo ⟨_, hr⟩
      (Ioo_subset_Ioo_left (by linarith)) fun h => lt_irrefl _ h.1
    have hne : b₁ ≠ b₂ := by
      rintro rfl
      set F : ℝ → ℝ := fun s => W.weight b₁ (τ s)
      have hF : ContinuousOn F J := (W.continuous_weight _).comp_continuousOn hτc
      have hmem : s₀ ∈ J := by simpa [J] using hη
      have hF0 : F s₀ = 0 :=
        Weights.weight_eq_zero (by simp only [τ, hps, hpa, Finset.mem_singleton]; exact hb₁a)
      have hinj : InjOn F J := by
        intro s hs t ht h
        refine hτi hs ht (W.eq_of_weight _ _ fun v => ?_)
        have hcar : ∀ u ∈ J, W.carrier (τ u) ⊆ {a, b₁} := fun u hu => by
          rcases lt_trichotomy u s₀ with hlt | rfl | hgt
          · exact (hb₁ u ⟨hu.1, hlt⟩).le
          · simp [τ, hps, hpa]
          · exact (hb₂ u ⟨hgt, hu.2⟩).le
        have hsum : ∀ u ∈ J, W.weight a (τ u) + W.weight b₁ (τ u) = 1 := fun u hu => by
          have := Weights.sum_eq_one (hcar u hu)
          rwa [Finset.sum_pair hb₁a.symm] at this
        rcases eq_or_ne v b₁ with rfl | hvb
        · exact h
        rcases eq_or_ne v a with rfl | hva
        · linarith [hsum s hs, hsum t ht, show W.weight b₁ (τ s) = W.weight b₁ (τ t) from h]
        · rw [Weights.weight_eq_zero fun hv => by simpa [hva, hvb] using hcar s hs hv,
            Weights.weight_eq_zero fun hv => by simpa [hva, hvb] using hcar t ht hv]
      have hnhds := image_mem_nhds_of_injOn hF hinj
        (isOpen_Ioo.mem_nhds hmem : J ∈ 𝓝 s₀)
      rw [hF0] at hnhds
      obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hnhds
      obtain ⟨u, -, hu⟩ := hεs (show -(ε / 2) ∈ ball (0 : ℝ) ε by
        simp [abs_of_pos hε]; linarith)
      linarith [W.weight_nonneg b₁ (τ u), show W.weight b₁ (τ u) = -(ε / 2) from hu]
    have hfil : H.filter (a ∈ ·) = {{a, b₁}, {a, b₂}} := by
      refine Finset.ext fun e => ⟨fun he => ?_, fun he => ?_⟩
      · obtain ⟨heH, hae⟩ := Finset.mem_filter.1 he
        obtain ⟨hef, he2, heL⟩ := (hH e).1 heH
        obtain ⟨b, hba, rfl⟩ : ∃ b, b ≠ a ∧ e = {a, b} := by
          obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 he2
          rcases Finset.mem_insert.1 hae with rfl | hy
          · exact ⟨y, hxy.symm, rfl⟩
          · rw [Finset.mem_singleton] at hy
            subst hy
            exact ⟨x, hxy, Finset.pair_comm _ _⟩
        -- points of the edge near the vertex
        have hpt : ∀ n : ℕ, ∃ q ∈ W.closedFace {a, b},
            W.weight a q = 1 - 1 / (n + 2) ∧ W.weight b q = 1 / (n + 2) := fun n => by
          obtain ⟨q, hq⟩ := W.exists_point _ hef
            (fun v => if v = a then 1 - 1 / ((n : ℝ) + 2) else 1 / ((n : ℝ) + 2))
            (fun v _ => by
              have : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
              split_ifs <;> [linarith; positivity])
            (by rw [Finset.sum_pair hba.symm]; simp [hba])
          refine ⟨q, fun v hv => ?_, by rw [hq a]; simp, by rw [hq b]; simp [hba]⟩
          by_contra h
          rw [W.mem_carrier, hq v, indicator_of_notMem (by simpa using h)] at hv
          exact lt_irrefl _ hv
        choose q hqf hqa hqb using hpt
        have hpw : W.weight a p = 1 ∧ W.weight b p = 0 := by
          have h1 := W.sum_carrier p
          rw [hpa, Finset.sum_singleton] at h1
          exact ⟨h1, Weights.weight_eq_zero (by simp [hpa, hba])⟩
        have hlim : Tendsto q atTop (𝓝 p) := by
          refine (Weights.tendsto_of_wt hef (show p ∈ W.closedFace {a, b} by
            simp [Weights.mem_closedFace, hpa]) (Eventually.of_forall hqf) ?_).mono_right
            nhdsWithin_le_nhds
          have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
              tendsto_natCast_atTop_atTop)
          refine tendsto_pi_nhds.2 fun ⟨v, hv⟩ => ?_
          rcases Finset.mem_insert.1 hv with rfl | hv
          · simpa [Weights.wt, hqa, hpw.1] using h0.const_sub 1
          · obtain rfl := Finset.mem_singleton.1 hv
            simpa [Weights.wt, hqb, hpw.2] using h0
        obtain ⟨n, hnc, hnJ⟩ := ((hlim.eventually (c.open_source.mem_nhds hpc)).and
          (hlim.eventually (((continuous_apply 2).continuousAt.comp
            (c.continuousAt hpc)).preimage_mem_nhds (isOpen_Ioo.mem_nhds
              (show s₀ ∈ J by simpa [J] using hη))))).exists
        change c (q n) 2 ∈ J at hnJ
        have hτq : τ (c (q n) 2) = q n := ((axis_spec hcL).2 _ hnc (heL (hqf n))).2
        have hcar : W.carrier (q n) = {a, b} := Finset.Subset.antisymm (hqf n) fun v hv => by
          refine W.mem_carrier.2 ?_
          rcases Finset.mem_insert.1 hv with rfl | hv
          · rw [hqa, sub_pos, div_lt_one (by positivity)]; linarith
          · rw [Finset.mem_singleton.1 hv, hqb]; positivity
        rcases lt_trichotomy (c (q n) 2) s₀ with hlt | heq | hgt
        · have := hb₁ _ ⟨hnJ.1, hlt⟩
          rw [hτq, hcar] at this
          simp [this]
        · rw [← hτq, heq] at hcar
          simp [τ, hps, hpa, Finset.ext_iff] at hcar
          exact absurd hcar hba
        · have := hb₂ _ ⟨hgt, hnJ.2⟩
          rw [hτq, hcar] at this
          simp [this]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> simp [hb₁H, hb₂H]
    rw [hfil, Finset.card_pair]
    intro h
    have : b₁ ∈ ({a, b₂} : Finset V) := h ▸ by simp
    simp [hb₁a, hne] at this
  have hvert : ∀ a, {a} ∈ W.faces → ∃ p, W.carrier p = {a} := fun a ha => by
    obtain ⟨p, hp⟩ := W.exists_point _ ha (fun _ => 1) (by simp) (by simp)
    refine ⟨p, Finset.ext fun v => ?_⟩
    rw [W.mem_carrier, hp v]
    by_cases hv : v = a <;> simp [hv]
  refine ⟨H, fun e he => ((hH e).1 he).1, fun e he => ((hH e).1 he).2.1, fun a => ?_, ?_⟩
  · by_cases hne : (H.filter (a ∈ ·)).Nonempty
    · obtain ⟨e, he⟩ := hne
      obtain ⟨heH, hae⟩ := Finset.mem_filter.1 he
      obtain ⟨hef, -, heL⟩ := (hH e).1 heH
      have haf := W.mono e hef _ (Finset.singleton_subset_iff.2 hae) (Finset.singleton_nonempty a)
      obtain ⟨p, hp⟩ := hvert a haf
      exact Or.inr (key a p (heL (show W.carrier p ⊆ e by
        rw [hp]; exact Finset.singleton_subset_iff.2 hae)) hp)
    · exact Or.inl (Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 hne))
  · refine subset_antisymm (iUnion₂_subset fun e he => ((hH e).1 he).2.2) fun p hp => ?_
    have hcard := hdim _ (W.carrier_mem p) (hcut p hp)
    have h0 := (W.nonempty _ (W.carrier_mem p)).card_pos
    rcases (show (W.carrier p).card = 1 ∨ (W.carrier p).card = 2 by omega) with h1 | h2
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
      obtain ⟨e, he⟩ := Finset.card_pos.1 (show 0 < (H.filter (a ∈ ·)).card by
        rw [key a p hp ha]; norm_num)
      obtain ⟨heH, hae⟩ := Finset.mem_filter.1 he
      exact mem_iUnion₂.2 ⟨e, heH, show W.carrier p ⊆ e by simp [ha, hae]⟩
    · exact mem_iUnion₂.2 ⟨_, (hH _).2 ⟨W.carrier_mem p, h2, hcut p hp⟩, fun _ h => h⟩

/-- A compact straight link of a closed smooth 3-manifold is a union of edges of weights with
vertex maps. -/
theorem IsStraightLink.exists_isLinkEdges {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [Nonempty X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    [IsManifold (𝓡 3) ∞ X] {L : Set X} (hs : IsStraightLink L) (hL : IsCompact L) :
    ∃ (W : Weights X ℕ) (_ : VertexMaps W) (H : Finset (Finset ℕ)),
      W.faces.Finite ∧ IsLinkEdges W H L := by
  classical
  obtain ⟨m, K, h, hh, himg, hcut⟩ := hs.exists_cutComplex hL
  have hbij : BijOn h K.space univ := himg ▸ hh.injOn.bijOn_image
  have hcont : ∀ s ∈ K.faces, ContinuousOn h (convexHull ℝ (s : Set (Fin m → ℝ))) := fun s hs' => by
    obtain ⟨g, O, -, hsO, hg, heq, -⟩ := hh.smooth s hs'
    exact (hg.continuousOn.mono hsO).congr heq
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanSpace ℝ (Fin 3)) X
  obtain ⟨R, W, P, -, hR, hWf, hWw, -, -, -⟩ := Manifold3.exists_vertexMaps hbij hcont
    (fun C _ => hh.finite.subset fun s hs' => hs'.1)
    (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      (n := 3) (M := X) manifoldInterior_eq_univ_of_chartedSpace).exists_chart
  have hRfin : R.faces.Finite := (hh.finite.biUnion fun t ht => hR.2.2 t ht).subset fun σ hσ => by
    obtain ⟨t, ht, hσt⟩ := hR.2.1 σ hσ
    exact mem_iUnion₂.2 ⟨t, ht, hσ, hσt⟩
  have hbijR : BijOn h R.space univ := hR.1.symm ▸ hbij
  have hcutR : IsCutAlong R h L := hcut.of_exists_face fun σ hσ => by
    obtain ⟨t, ht, hσt⟩ := hR.2.1 σ hσ
    exact ⟨t, ht, (subset_convexHull ℝ _).trans hσt⟩
  -- the closed simplices of the weights are the images of those of the complex
  have hcar : ∀ σ ∈ R.faces, ∀ x ∈ openFace σ, W.carrier (h x) = σ := fun σ hσ x hx => by
    ext v
    rw [W.mem_carrier, hWw v x (R.convexHull_subset_space hσ (openFace_subset_convexHull σ hx)),
      bary_pos_iff hσ hx]
  have hface : ∀ σ ∈ R.faces, W.closedFace σ = h '' convexHull ℝ (σ : Set (Fin m → ℝ)) := by
    intro σ hσ
    ext p
    obtain ⟨x, hx, rfl⟩ := hbijR.surjOn (mem_univ p)
    obtain ⟨r, hr, hxr⟩ := exists_face_mem_openFace R hx
    rw [Weights.mem_closedFace, hcar r hr x hxr]
    refine ⟨fun hsub => ⟨x, convexHull_mono (Finset.coe_subset.2 hsub)
      (openFace_subset_convexHull r hxr), rfl⟩, ?_⟩
    rintro ⟨y, hy, hyx⟩
    rw [hbijR.injOn (R.convexHull_subset_space hσ hy) hx hyx] at hy
    exact face_subset_of_mem hr hσ hxr hy
  have hcutW : ∀ p ∈ L, W.closedFace (W.carrier p) ⊆ L := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := hbijR.surjOn (mem_univ p)
    obtain ⟨r, hr, hxr⟩ := exists_face_mem_openFace R hx
    obtain ⟨t, ht, hxt, htL⟩ := hcutR x hx hp
    rw [hcar r hr x hxr, hface r hr]
    exact (image_mono (convexHull_mono (Finset.coe_subset.2
      (face_subset_of_mem hr ht hxr hxt)))).trans htL.image_subset
  have hdim : ∀ s ∈ W.faces, W.closedFace s ⊆ L → s.card ≤ 2 := fun s hs' hsub => by
    rw [hWf] at hs'
    obtain ⟨t, ht, hst⟩ := hR.2.1 s hs'
    exact hs.card_le_two (R.indep hs') ((hcont t ht).mono hst)
      (hbijR.injOn.mono (R.convexHull_subset_space hs'))
      (mapsTo_iff_image_subset.2 (hface s hs' ▸ hsub))
  obtain ⟨H, hH⟩ := hs.isLinkEdges (hWf ▸ hRfin) hcutW hdim
  -- number the vertices
  let S : Finset (Fin m → ℝ) := hRfin.toFinset.biUnion id
  let f : (Fin m → ℝ) → ℕ := fun v => if hv : v ∈ S then S.equivFin ⟨v, hv⟩ else 0
  have hf : InjOn f (S : Set (Fin m → ℝ)) := fun v hv v' hv' h' => by
    simp only [f, dif_pos (Finset.mem_coe.1 hv), dif_pos (Finset.mem_coe.1 hv')] at h'
    exact congrArg Subtype.val (S.equivFin.injective (Fin.val_injective h'))
  have hgf : ∀ s ∈ W.faces, ∀ v ∈ s, invFunOn f (S : Set (Fin m → ℝ)) (f v) = v :=
    fun s hs' v hv => hf.leftInvOn_invFunOn (Finset.mem_biUnion.2
      ⟨s, hRfin.mem_toFinset.2 (hWf ▸ hs'), hv⟩)
  exact ⟨W.relabel f _ hgf, P.relabel f _ hgf, _, (hWf ▸ hRfin).image _, hH.relabel f _ hgf⟩

/-- A tame link of a closed 3-manifold is a union of edges of weights with vertex maps. -/
theorem IsTameLink.exists_isLinkEdges {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [Nonempty X] (hX : ∀ y : X, ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)),
      y ∈ φ.source) {L : Set X} (hL : IsTameLink L) :
    ∃ (W : Weights X ℕ) (_ : VertexMaps W) (H : Finset (Finset ℕ)),
      W.faces.Finite ∧ IsLinkEdges W H L := by
  obtain ⟨O, cs, hO, hOu, hLc, hs⟩ := hL.exists_straight hX
  let e : X ≃ₜ O := ((Homeomorph.Set.univ X).symm.trans (Homeomorph.setCongr hOu.symm))
  have : CompactSpace O := e.compactSpace
  have : Nonempty O := ⟨e (Classical.arbitrary X)⟩
  obtain ⟨W, P, H, hfin, hH⟩ := hs.exists_isLinkEdges
    (hLc.preimage continuous_subtype_val).isCompact
  exact ⟨W.comap e, P.comap e, H, hfin, by
    have := hH.comap e
    rwa [show e ⁻¹' (Subtype.val ⁻¹' L) = L from rfl] at this⟩

end QuantumHyperbolic

end
