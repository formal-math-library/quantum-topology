import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.SmoothTriangulation
import Canon.Topology.ThreeManifold.Moise.Proofs.Straightening.Shear
import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Straight
import Canon.Lemmas.SimplicialComplex.PLInverse

/-!
# Vertex maps in which a link of the triangulation is straight

At each vertex on a link made of edges the vertex map of a triangulated 3-manifold is composed
with the shear that opens the bend of the link there.  On a subdivision on which the shears are
linear on each simplex these are vertex maps again, and about each of its vertices on the link
the link is a straight line in the vertex map.

## Main results

* `Manifold3.exists_straight_vertexMaps`
-/

noncomputable section

open Set Filter Topology Function
open Geometry (SimplicialComplex)
open Canon

namespace Manifold3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] {f : E → M}
  {R : SimplicialComplex ℝ E} {W : Weights M E} {A : Set E}

/-- A finite triangulation with vertex maps, holding a link made of its edges, has a subdivision
with vertex maps in which the link is straight about each vertex on it. -/
theorem exists_straight_vertexMaps (hR : R.faces.Finite) (hbij : BijOn f R.space univ)
    (hcont : ∀ s ∈ R.faces, ContinuousOn f (convexHull ℝ (s : Set E))) (hWf : W.faces = R.faces)
    (hWw : ∀ u, ∀ x ∈ R.space, W.weight u (f x) = bary R u x) (P : VertexMaps W)
    (hA : IsCellUnion R A) (hA₂ : IsLocallyTwoRays A) :
    ∃ (R' : SimplicialComplex ℝ E) (W' : Weights M E) (P' : VertexMaps W'),
      R'.faces.Finite ∧ IsSubdivision R' R ∧ W'.faces = R'.faces ∧
      (∀ u, ∀ x ∈ R'.space, W'.weight u (f x) = bary R' u x) ∧
      ∀ u, ({u} : Finset E) ∈ R'.faces → u ∈ A →
        ∃ D c₀ : EuclideanSpace ℝ (Fin 3), D ≠ 0 ∧
          ∀ᶠ q in 𝓝 (f u), q ∈ f '' A ↔ ∃ r : ℝ, W'.linearMapAt (P'.pos u) u q = c₀ + r • D := by
  classical
  set c : E → E → EuclideanSpace ℝ (Fin 3) := fun v x => W.linearMapAt (P.pos v) v (f x)
  have hcar : ∀ s ∈ R.faces, ∀ x ∈ convexHull ℝ (s : Set E), W.carrier (f x) ⊆ s := by
    intro s hs x hx u hu
    by_contra hus
    have := W.mem_carrier.1 hu
    rw [hWw u x (R.convexHull_subset_space hs hx), (bary_spec hs hx).2.1 u hus] at this
    exact lt_irrefl _ this
  have haff : ∀ v, ∀ s ∈ R.faces, v ∈ s → ∃ a : E →ᴬ[ℝ] EuclideanSpace ℝ (Fin 3),
      EqOn (c v) a (convexHull ℝ (s : Set E)) := by
    intro v s hs hv
    obtain ⟨a, ha⟩ := exists_affine_interpolation (R.indep hs) (P.pos v)
    refine ⟨a, fun x hx => ?_⟩
    obtain ⟨-, -, h₂, h₃⟩ := bary_spec hs hx
    conv_rhs => rw [← h₃, affine_sum_smul a h₂]
    exact (Weights.linearMapAt_eq _ (hWf.symm ▸ hs) hv (hcar s hs x hx)).trans
      (Finset.sum_congr rfl fun y hy => by
        rw [hWw y x (R.convexHull_subset_space hs hx), ha y hy])
  choose! a ha using haff
  have hcinj : ∀ v, InjOn (c v) {x ∈ R.space | 0 < bary R v x} := fun v x hx y hy h =>
    hbij.injOn hx.1 hy.1 (P.injOn v
      (Weights.mem_openStar_singleton.2 (hWw v x hx.1 ▸ hx.2))
      (Weights.mem_openStar_singleton.2 (hWw v y hy.1 ▸ hy.2)) h)
  have hvv : ∀ v, {v} ∈ R.faces → bary R v v = 1 := fun v hv => by
    simpa using (bary_spec hv (subset_convexHull ℝ _ (Finset.mem_singleton_self v))).2.2.1
  -- a ray at a vertex goes to a ray
  have hray : ∀ v, {v} ∈ R.faces → ∀ d : E, (∀ᶠ t : ℝ in 𝓝[≥] 0, v + t • d ∈ R.space) →
      ∃ D, ∀ᶠ t : ℝ in 𝓝[≥] 0, c v (v + t • d) = c v v + t • D ∧ 0 < bary R v (v + t • d) := by
    intro v hv d hd
    obtain ⟨U, hU, hvU, hUs⟩ := exists_star_nhds hR hv (by rw [openFace_singleton]; exact rfl)
    obtain ⟨t₀, ht₀, ht₀'⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ v + t₀ • d ∈ R.space ∩ U := by
      have h : ∀ᶠ t : ℝ in 𝓝[≥] 0, v + t • d ∈ U :=
        (((by fun_prop : Continuous fun t : ℝ => v + t • d).tendsto' 0 v (by simp)).mono_left
          nhdsWithin_le_nhds).eventually (hU.mem_nhds hvU)
      obtain ⟨t, ⟨h₁, h₂⟩, ht⟩ := (((hd.and h).filter_mono
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)).and
        (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi (0 : ℝ)))).exists
      exact ⟨t, ht, h₁, h₂⟩
    obtain ⟨t, ht, hvt, hpt⟩ := hUs _ ht₀'
    have hvt' : v ∈ t := hvt (Finset.mem_singleton_self v)
    refine ⟨t₀⁻¹ • (c v (v + t₀ • d) - c v v), ?_⟩
    obtain ⟨b, hb⟩ := exists_affineMap_eq_bary ht v
    filter_upwards [Ico_mem_nhdsGE ht₀] with r hr
    have hl : r / t₀ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hr.1 ht₀.le, (div_le_one ht₀).2 hr.2.le⟩
    have hvs : v ∈ convexHull ℝ (t : Set E) := subset_convexHull ℝ _ hvt'
    have hps : v + t₀ • d ∈ convexHull ℝ (t : Set E) := openFace_subset_convexHull t hpt
    have hline : AffineMap.lineMap v (v + t₀ • d) (r / t₀) = v + r • d := by
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, smul_smul,
        div_mul_cancel₀ r ht₀.ne', add_comm]
    have hmem : v + r • d ∈ convexHull ℝ (t : Set E) :=
      hline ▸ (convex_convexHull ℝ _).lineMap_mem hvs hps hl
    refine ⟨?_, ?_⟩
    · rw [ha v t ht hvt' hmem, ha v t ht hvt' hvs, ha v t ht hvt' hps, ← hline,
        ← ContinuousAffineMap.coe_toAffineMap, AffineMap.apply_lineMap,
        AffineMap.lineMap_apply_module', div_eq_mul_inv, mul_smul]
      abel
    · rw [hb hmem, ← hline, AffineMap.apply_lineMap, ← hb hvs, ← hb hps, hvv v hv,
        AffineMap.lineMap_apply_module', smul_eq_mul]
      have hp1 : 0 < bary R v (v + t₀ • d) := (bary_pos_iff ht hpt v).2 hvt'
      nlinarith [mul_nonneg hl.1 hp1.le, (div_lt_one ht₀).2 hr.2]
  -- the shears
  have hshear : ∀ v, ∃ (ξ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (e : EuclideanSpace ℝ (Fin 3)),
      ξ e = 0 ∧ ({v} ∈ R.faces → v ∈ A → ∃ (d₁ d₂ : E) (D₀ : EuclideanSpace ℝ (Fin 3)) (k : ℝ),
        0 < k ∧ D₀ ≠ 0 ∧ d₁ ≠ 0 ∧ d₂ ≠ 0 ∧ (∀ᶠ y in 𝓝 v, y ∈ A ↔
          (∃ t : ℝ, 0 ≤ t ∧ y = v + t • d₁) ∨ ∃ t : ℝ, 0 ≤ t ∧ y = v + t • d₂) ∧
        ∀ᶠ t : ℝ in 𝓝[≥] 0,
          c v (v + t • d₁) - c v v - |ξ (c v (v + t • d₁) - c v v)| • e = t • D₀ ∧
          c v (v + t • d₂) - c v v - |ξ (c v (v + t • d₂) - c v v)| • e = -((t * k) • D₀)) := by
    intro v
    by_cases hv : ({v} : Finset E) ∈ R.faces ∧ v ∈ A
    swap
    · exact ⟨0, 0, by simp, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hv⟩
    obtain ⟨d₁, d₂, hd₁, hd₂, hns, h⟩ := hA₂ v hv.2
    have hmem := eventually_add_smul_mem h
    obtain ⟨D₁, hD₁⟩ := hray v hv.1 d₁ (hmem.mono fun t h => hA.subset h.1)
    obtain ⟨D₂, hD₂⟩ := hray v hv.1 d₂ (hmem.mono fun t h => hA.subset h.2)
    have hv0 : v ∈ {x ∈ R.space | 0 < bary R v x} :=
      ⟨hA.subset hv.2, by rw [hvv v hv.1]; exact one_pos⟩
    have hne : ∀ d D, (∀ᶠ t : ℝ in 𝓝[≥] 0, c v (v + t • d) = c v v + t • D ∧
        0 < bary R v (v + t • d)) → (∀ᶠ t : ℝ in 𝓝[≥] 0, v + t • d ∈ R.space) → d ≠ 0 →
        D ≠ 0 := by
      intro d D hD hd hd0 hD0
      obtain ⟨t, ⟨⟨hval, hpos⟩, hsp⟩, ht⟩ := (((hD.and hd).filter_mono
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)).and
        (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi (0 : ℝ)))).exists
      have := hcinj v ⟨hsp, hpos⟩ hv0 (by rw [hval, hD0, smul_zero, add_zero])
      simp [(show (0 : ℝ) < t from ht).ne', hd0] at this
    have hD₁0 := hne d₁ D₁ hD₁ (hmem.mono fun t h => hA.subset h.1) hd₁
    have hD₂0 := hne d₂ D₂ hD₂ (hmem.mono fun t h => hA.subset h.2) hd₂
    have hns' : ¬ SameRay ℝ D₁ D₂ := by
      intro hsr
      obtain ⟨k, hk, rfl⟩ := hsr.exists_pos_left hD₁0 hD₂0
      have htk : Tendsto (fun t : ℝ => t * k) (𝓝[≥] 0) (𝓝[≥] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun t : ℝ => t * k).tendsto' 0 0
          (by simp)).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun t ht => mul_nonneg ht hk.le⟩
      obtain ⟨t, ⟨⟨⟨h₁, hp₁⟩, hs₁, -⟩, ⟨h₂, hp₂⟩, -, hs₂⟩, ht⟩ :=
        (((((htk.eventually (hD₁.and hmem))).and (hD₂.and hmem)).filter_mono
          (nhdsWithin_mono 0 Ioi_subset_Ici_self)).and
          (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi (0 : ℝ)))).exists
      have := hcinj v ⟨hA.subset hs₁, hp₁⟩ ⟨hA.subset hs₂, hp₂⟩ (by rw [h₁, h₂, smul_smul])
      rw [add_right_inj, mul_smul] at this
      refine hns ((SameRay.sameRay_pos_smul_right d₁ hk).trans ?_ fun h0 => ?_)
      · rw [smul_right_injective E (show (t : ℝ) ≠ 0 from (show (0 : ℝ) < t from ht).ne') this]
      · exact absurd h0 (smul_ne_zero hk.ne' hd₁)
    obtain ⟨ξ, e, hξe, hD₀, k, hk, hk'⟩ := exists_shear hD₁0 hD₂0 hns'
    refine ⟨ξ, e, hξe, fun _ _ => ⟨d₁, d₂, _, k, hk, hD₀, hd₁, hd₂, h, ?_⟩⟩
    filter_upwards [hD₁, hD₂, self_mem_nhdsWithin] with t h₁ h₂ (ht : (0 : ℝ) ≤ t)
    rw [h₁.1, h₂.1, add_sub_cancel_left, add_sub_cancel_left, shear_smul ξ e ht,
      shear_smul ξ e ht, hk', smul_neg, mul_smul]
    exact ⟨rfl, rfl⟩
  choose ξ e hξe hstr using hshear
  set D : E → E → EuclideanSpace ℝ (Fin 3) := fun v x =>
    c v v + (c v x - c v v - |ξ v (c v x - c v v)| • e v)
  have hDinj : ∀ v, InjOn (D v) {x ∈ R.space | 0 < bary R v x} := fun v x hx y hy h =>
    hcinj v hx hy (sub_left_injective (shear_injective (ξ v) (hξe v) (add_left_cancel h)))
  -- the subdivision
  let H : Finset E → Set (E →ᵃ[ℝ] ℝ) := fun s => (fun v =>
    (ξ v).toLinearMap.toAffineMap.comp
      ((a v s : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)) - AffineMap.const ℝ E (c v v))) '' (s : Set E)
  obtain ⟨R', -, hR', hsign⟩ := SimplicialComplex.exists_subdivision_sign_locallyFinite R
    (fun v _ => hR.subset fun s hs => hs.1) hR.countable H
    fun s _ => s.finite_toSet.image _
  have hR'fin : R'.faces.Finite :=
    (hR.biUnion fun s hs => hR'.2.2 s hs).subset fun σ hσ => by
      obtain ⟨s, hs, hσs⟩ := hR'.2.1 σ hσ
      exact mem_iUnion₂.2 ⟨s, hs, hσ, hσs⟩
  have hsub : IsSubdivision R' R := ⟨hR'.1, fun σ hσ => by
    obtain ⟨s, hs, hσs⟩ := hR'.2.1 σ hσ
    exact ⟨s, hs, (subset_convexHull ℝ _).trans hσs⟩⟩
  have hbij' : BijOn f R'.space univ := hR'.1.symm ▸ hbij
  have hcont' : ∀ σ ∈ R'.faces, ContinuousOn f (convexHull ℝ (σ : Set E)) := fun σ hσ => by
    obtain ⟨s, hs, hσs⟩ := hR'.2.1 σ hσ
    exact (hcont s hs).mono hσs
  obtain ⟨W', hWf', hWw'⟩ := exists_weights hbij' hcont' fun C _ => hR'fin.subset fun s hs => hs.1
  have hDaff : ∀ σ ∈ R'.faces, ∀ s ∈ R.faces, convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E) →
      ∀ v ∈ s, ∃ b : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
        EqOn (D v) b (convexHull ℝ (σ : Set E)) := by
    intro σ hσ s hs hσs v hv
    set a' : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (a v s : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)) - AffineMap.const ℝ E (c v v) with ha'
    obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, ∀ x ∈ convexHull ℝ (σ : Set E), |ξ v (a' x)| = κ * ξ v (a' x) := by
      rcases hsign σ hσ s hs hσs _ ⟨v, hv, rfl⟩ with h | h
      · exact ⟨1, fun x hx => by rw [one_mul]; exact abs_of_nonneg (h x hx)⟩
      · exact ⟨-1, fun x hx => by rw [neg_one_mul]; exact abs_of_nonpos (h x hx)⟩
    refine ⟨(AffineMap.id ℝ _ - (((κ • (ξ v).toLinearMap).smulRight (e v)).toAffineMap) +
      AffineMap.const ℝ _ (c v v)).comp a', fun x hx => ?_⟩
    have hval : a' x = c v x - c v v := by simp [ha', ha v s hs hv (hσs hx)]
    simp only [D, ← hval, hκ x hx]
    simp
    abel
  -- a vertex of the given complex for each point of its space
  have hvtx : ∀ u : E, ∃ v, u ∈ R.space → ∃ r ∈ R.faces, u ∈ openFace r ∧ v ∈ r := fun u => by
    by_cases hu : u ∈ R.space
    · obtain ⟨r, hr, hur⟩ := exists_face_mem_openFace R hu
      obtain ⟨v, hv⟩ := R.nonempty_of_mem_faces hr
      exact ⟨v, fun _ => ⟨r, hr, hur, hv⟩⟩
    · exact ⟨u, fun h => absurd h hu⟩
  choose vtx hvtx using hvtx
  -- on the open star the map is that of the chosen vertex
  have key : ∀ u, ∀ x ∈ R'.space, 0 < bary R' u x →
      (x ∈ R.space ∧ 0 < bary R (vtx u) x) ∧
        W'.linearMapAt (fun y => D (vtx u) y) u (f x) = D (vtx u) x := by
    intro u x hx hpos
    obtain ⟨σ, hσ, hxσ⟩ := exists_face_mem_openFace R' hx
    have hcar' : W'.carrier (f x) = σ := by
      ext y
      rw [W'.mem_carrier, hWw' y x hx, bary_pos_iff hσ hxσ]
    have huσ : u ∈ σ := (bary_pos_iff hσ hxσ u).1 hpos
    obtain ⟨s, hs, hσs⟩ := hR'.2.1 σ hσ
    have hus : u ∈ convexHull ℝ (s : Set E) := hσs (subset_convexHull ℝ _ huσ)
    obtain ⟨r, hr, hur, hvr⟩ := hvtx u (R.convexHull_subset_space hs hus)
    have hv : vtx u ∈ s := face_subset_of_mem hr hs hur hus hvr
    have hxR : x ∈ R.space := hR'.1 ▸ hx
    obtain ⟨hw₀, -, h₂, h₃⟩ := bary_spec hσ (openFace_subset_convexHull σ hxσ)
    refine ⟨⟨hxR, ?_⟩, ?_⟩
    · obtain ⟨b, hb⟩ := exists_affineMap_eq_bary hs (vtx u)
      rw [hb (hσs (openFace_subset_convexHull σ hxσ)), ← h₃,
        SimplicialComplex.affineMap_apply_sum_smul b σ _ h₂]
      refine Finset.sum_pos' (fun y hy => ?_) ⟨u, huσ, ?_⟩
      · rw [← hb (hσs (subset_convexHull ℝ _ hy))]
        exact smul_nonneg (hw₀ y) ((bary_spec hs (hσs (subset_convexHull ℝ _ hy))).1 _)
      · rw [← hb hus]
        exact mul_pos hpos ((bary_pos_iff hr hur _).2 hvr)
    · obtain ⟨b, hb⟩ := hDaff σ hσ s hs hσs _ hv
      rw [Weights.linearMapAt_eq_carrier _ (Weights.mem_openStar_singleton.2
        (hWw' u x hx ▸ hpos)), hcar', hb (openFace_subset_convexHull σ hxσ)]
      conv_rhs => rw [← h₃, SimplicialComplex.affineMap_sum_smul b σ _ h₂]
      exact Finset.sum_congr rfl fun y hy => by
        rw [hWw' y x hx, hb (subset_convexHull ℝ _ hy)]
  have hinjP : ∀ u, InjOn (W'.linearMapAt (fun y => D (vtx u) y) u) (W'.openStar {u}) := by
    intro u p hp q hq h
    obtain ⟨x, hx, rfl⟩ := hbij'.surjOn (mem_univ p)
    obtain ⟨y, hy, rfl⟩ := hbij'.surjOn (mem_univ q)
    rw [Weights.mem_openStar_singleton, hWw' u x hx] at hp
    rw [Weights.mem_openStar_singleton, hWw' u y hy] at hq
    rw [(key u x hx hp).2, (key u y hy hq).2] at h
    exact congrArg f (hDinj _ (key u x hx hp).1 (key u y hy hq).1 h)
  refine ⟨R', W', ⟨fun u y => D (vtx u) y, hinjP⟩, hR'fin, hsub, hWf', hWw', fun u hu huA => ?_⟩
  set v := vtx u
  have huR : u ∈ R.space := hA.subset huA
  obtain ⟨r, hr, hur, hvr⟩ := hvtx u huR
  have hrA : convexHull ℝ (r : Set E) ⊆ A := hA.convexHull_subset r hr ⟨u, hur, huA⟩
  have hvR : ({v} : Finset E) ∈ R.faces :=
    R.down_closed hr (Finset.singleton_subset_iff.2 hvr) (Finset.singleton_nonempty v)
  have hvA : v ∈ A := hrA (subset_convexHull ℝ _ hvr)
  obtain ⟨d₁, d₂, D₀, k, hk, hD₀, hd₁, hd₂, hnh, hval⟩ := hstr v hvR hvA
  -- the two rays of the link at the new vertex go to opposite rays
  obtain ⟨b₁, b₂, D', k', hk', hD', hb₁, hb₂, hnh', hval'⟩ : ∃ (b₁ b₂ : E)
      (D' : EuclideanSpace ℝ (Fin 3)) (k' : ℝ), 0 < k' ∧ D' ≠ 0 ∧ b₁ ≠ 0 ∧ b₂ ≠ 0 ∧
      (∀ᶠ y in 𝓝 u, y ∈ A ↔
        (∃ t : ℝ, 0 ≤ t ∧ y = u + t • b₁) ∨ ∃ t : ℝ, 0 ≤ t ∧ y = u + t • b₂) ∧
      ∀ᶠ t : ℝ in 𝓝[≥] 0, D v (u + t • b₁) = D v u + t • D' ∧
        D v (u + t • b₂) = D v u - (t * k') • D' := by
    have hDv : D v v = c v v := by simp [D]
    have hcard : r.card = 1 ∨ r.card = 2 := by
      have := (R.nonempty_of_mem_faces hr).card_pos
      have := hA₂.card_le_two hr hrA
      omega
    rcases hcard with hc | hc
    · obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 hc
      rw [openFace_singleton, mem_singleton_iff] at hur
      rw [Finset.mem_singleton] at hvr
      rw [show u = v from hur.trans hvr.symm]
      refine ⟨d₁, d₂, D₀, k, hk, hD₀, hd₁, hd₂, hnh, ?_⟩
      filter_upwards [hval] with t ht
      rw [hDv, show D v (v + t • d₁) = c v v + t • D₀ from congrArg (c v v + ·) ht.1,
        show D v (v + t • d₂) = c v v + -((t * k) • D₀) from congrArg (c v v + ·) ht.2,
        sub_eq_add_neg]
      exact ⟨rfl, rfl⟩
    · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 hc
      obtain ⟨w, hwv, hwr⟩ : ∃ w, w ≠ v ∧ ({p, q} : Finset E) = {v, w} := by
        rcases Finset.mem_insert.1 hvr with h | h
        · have h' : v = p := h
          exact ⟨q, fun hq => hpq (h'.symm.trans hq.symm), by rw [h']⟩
        · have h' : v = q := Finset.mem_singleton.1 h
          exact ⟨p, fun hp => hpq (hp.trans h'), by rw [h', Finset.pair_comm]⟩
      rw [hwr] at hr hur hrA
      have hd0 : w - v ≠ 0 := sub_ne_zero.2 hwv
      have hspan : w - v ∈ vectorSpan ℝ (({v, w} : Finset E) : Set E) :=
        vsub_mem_vectorSpan ℝ (by simp) (by simp)
      have hlineA := (eventually_add_smul_mem_openFace hur hspan).mono fun x hx =>
        hrA (openFace_subset_convexHull _ hx)
      obtain ⟨wt, hwt, hwt₁, hwtu⟩ := hur
      rw [Finset.sum_pair hwv.symm] at hwt₁ hwtu
      have hu_eq : u = v + wt w • (w - v) := by
        rw [← hwtu, eq_sub_of_add_eq hwt₁]
        simp only [sub_smul, one_smul, smul_sub]
        abel
      set g := a v {v, w} w - a v {v, w} v with hg
      set D' := g - |ξ v g| • e v
      have hvs : v ∈ convexHull ℝ (({v, w} : Finset E) : Set E) := subset_convexHull ℝ _ (by simp)
      have hws : w ∈ convexHull ℝ (({v, w} : Finset E) : Set E) := subset_convexHull ℝ _ (by simp)
      have hlin : ∀ τ ∈ Icc (0 : ℝ) 1, D v (v + τ • (w - v)) = c v v + τ • D' := by
        intro τ hτ
        have hline : AffineMap.lineMap v w τ = v + τ • (w - v) := by
          rw [AffineMap.lineMap_apply_module', add_comm]
        have hmem := (convex_convexHull ℝ _).lineMap_mem hvs hws hτ
        rw [hline] at hmem
        have h1 : c v (v + τ • (w - v)) - c v v = τ • g := by
          rw [hg, ha v _ hr (by simp) hmem, ha v _ hr (by simp) hvs, ← hline,
            ← ContinuousAffineMap.coe_toAffineMap, AffineMap.apply_lineMap,
            AffineMap.lineMap_apply_module', add_sub_cancel_right]
        simp only [D, h1, shear_smul (ξ v) (e v) hτ.1, D']
      have hwpos : 0 < wt w := hwt w (by simp)
      have hwlt : wt w < 1 := by linarith [hwt v (by simp)]
      have hg0 : g ≠ 0 := fun hg0 => by
        have hτ : ∀ τ ∈ Ico (0 : ℝ) 1, 0 < bary R v (v + τ • (w - v)) := fun τ hτ => by
          obtain ⟨b, hb⟩ := exists_affineMap_eq_bary hr v
          have hline : AffineMap.lineMap v w τ = v + τ • (w - v) := by
            rw [AffineMap.lineMap_apply_module', add_comm]
          have hmem := (convex_convexHull ℝ _).lineMap_mem hvs hws (Ico_subset_Icc_self hτ)
          rw [hline] at hmem
          rw [hb hmem, ← hline, AffineMap.apply_lineMap, ← hb hvs, ← hb hws, hvv v hvR,
            AffineMap.lineMap_apply_module', smul_eq_mul]
          have := (bary_spec hr hws).1 v
          nlinarith [hτ.1, hτ.2]
        have := hDinj v ⟨hA.subset hvA, by simpa using hτ 0 ⟨le_rfl, one_pos⟩⟩
          ⟨huR, hu_eq ▸ hτ _ ⟨hwpos.le, hwlt⟩⟩ (by
            rw [hDv, hu_eq, hlin _ ⟨hwpos.le, hwlt.le⟩]
            simp [D', hg0])
        rw [hu_eq] at this
        simp [hwpos.ne', hd0] at this
      have hD'0 : D' ≠ 0 := fun h => hg0 (shear_injective (ξ v) (hξe v) (by simpa [D'] using h))
      refine ⟨w - v, -(w - v), D', 1, one_pos, hD'0, hd0, neg_ne_zero.2 hd0, ?_, ?_⟩
      · refine (hA₂.eventually_mem_iff_line huA hd0 hlineA).mono fun y hy => hy.trans ?_
        refine ⟨fun ⟨t, ht⟩ => (le_total 0 t).imp (fun h => ⟨t, h, ht⟩)
          fun h => ⟨-t, neg_nonneg.2 h, by rw [ht, smul_neg, neg_smul, neg_neg]⟩, ?_⟩
        rintro (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩)
        exacts [⟨t, rfl⟩, ⟨-t, by rw [smul_neg, neg_smul]⟩]
      · filter_upwards [Ico_mem_nhdsGE (show (0 : ℝ) < min (wt w) (1 - wt w) from
          lt_min hwpos (by linarith))] with t ht
        have h₁ := ht.2.trans_le (min_le_left _ _)
        have h₂ := ht.2.trans_le (min_le_right _ _)
        rw [hu_eq, hlin _ ⟨hwpos.le, hwlt.le⟩, add_assoc, ← add_smul,
          hlin (wt w + t) ⟨by linarith [ht.1], by linarith⟩, smul_neg, ← sub_eq_add_neg,
              add_sub_assoc,
          ← sub_smul, hlin (wt w - t) ⟨by linarith, by linarith [ht.1]⟩, mul_one]
        exact ⟨by rw [add_smul, add_assoc], by rw [sub_smul, add_sub_assoc]⟩
  refine ⟨D', D v u, hD', ?_⟩
  -- back to the manifold
  set gi := invFunOn f R'.space
  have hgi : Continuous gi := continuous_comp_invFunOn hbij' hcont'
    (fun C _ => hR'fin.subset fun s hs => hs.1) fun s _ => continuousOn_id
  have hgiu : gi (f u) = u := hbij'.injOn.leftInvOn_invFunOn (hR'.1.symm ▸ huR)
  have hcontL := Weights.continuous_linearMapAt (W := W') (fun y => D v y) u
  have hu1 : bary R' u u = 1 := by
    simpa using (bary_spec hu (subset_convexHull ℝ _ (Finset.mem_singleton_self u))).2.2.1
  have hfR' : ContinuousOn f R'.space := by
    rw [SimplicialComplex.space]
    have := hR'fin.to_subtype
    rw [biUnion_eq_iUnion]
    exact (locallyFinite_of_finite _).continuousOn_iUnion
      (fun t => t.1.finite_toSet.isClosed_convexHull ℝ) fun t => hcont' t t.2
  have hN : {x ∈ R'.space | 0 < bary R' u x} ∈ 𝓝[R'.space] u := by
    have h : ContinuousWithinAt (fun x => W'.weight u (f x)) R'.space u :=
      (W'.continuous_weight u).continuousAt.comp_continuousWithinAt (hfR' u (hR'.1.symm ▸ huR))
    filter_upwards [self_mem_nhdsWithin, h.eventually (eventually_gt_nhds
      (show 0 < W'.weight u (f u) by
        rw [hWw' u u (hR'.1.symm ▸ huR), hu1]; exact one_pos))] with x hx hx'
    exact ⟨hx, hWw' u x hx ▸ hx'⟩
  have hcontD : ContinuousWithinAt (D v) R'.space u :=
    (hcontL.continuousAt.comp_continuousWithinAt (hfR' u (hR'.1.symm ▸ huR))).congr_of_eventuallyEq
      (eventually_of_mem hN fun x hx => (key u x hx.1 hx.2).2.symm)
      (key u u (hR'.1.symm ▸ huR) (by rw [hu1]; exact one_pos)).2.symm
  have hloc := eventually_mem_iff_of_opposite_rays (X := R'.space)
    (fun x hx => hR'.1.symm ▸ hA.subset hx) hk' hD' hb₁ hb₂ hnh' hval' hcontD hN
    fun x hx y hy h => hDinj v (key u x hx.1 hx.2).1 (key u y hy.1 hy.2).1 h
  have htend : Tendsto gi (𝓝 (f u)) (𝓝[R'.space] u) :=
    tendsto_nhdsWithin_iff.2 ⟨hgi.tendsto' _ _ hgiu,
      Eventually.of_forall fun q => invFunOn_mem (hbij'.surjOn (mem_univ q))⟩
  filter_upwards [htend.eventually (hloc.and hN)] with q hq
  have hfq : f (gi q) = q := invFunOn_eq (hbij'.surjOn (mem_univ q))
  rw [show q ∈ f '' A ↔ gi q ∈ A from ⟨fun ⟨x, hx, hxq⟩ => by
    rw [← hxq, show gi (f x) = x from
      hbij'.injOn.leftInvOn_invFunOn (hR'.1.symm ▸ hA.subset hx)]
    exact hx,
    fun h => ⟨_, h, hfq⟩⟩, hq.1, ← (key u _ hq.2.1 hq.2.2).2, hfq]

end Manifold3
