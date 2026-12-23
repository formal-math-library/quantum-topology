/-
Extending bijections of graphs over starred regions and over products with an interval.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.ConeMaps
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Polyhedra
import Canon.Other.Proofs.Lemmas.Manifold.PL.Coordinates
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.ConeCollapse

/-!
# Starred regions

A set cut by a graph into regions, each the cone from a point over the part of the graph bounding
it, has every bijection of graphs which respects the regions extended to it, by coning.  A
bijection of the boundary of a cube extends to the boundary of the cube one dimension up, as a
product.

## Main results

* `HandleCalculus.exists_extension_of_starred`: regions.
* `HandleCalculus.exists_bijOn_sphere_succ`: one dimension up.
* `HandleCalculus.exists_gauge_bijOn`: a level of a gauge as a model of the boundary of the cube.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The graph `G` cuts `S` into cones from the points `m i` over the parts `B i` of `G`. -/
def IsStarred {ι : Type*} (S G : Set E) (m : ι → E) (B : ι → Set E) : Prop :=
  (∀ i, IsCompactPolyhedron (B i) ∧ IsRadialBase (m i) (B i)) ∧ G = ⋃ i, B i ∧
    S = ⋃ i, coneOver (m i) (B i) ∧
    (∀ i j, i ≠ j → coneOver (m i) (B i) ∩ coneOver (m j) (B j) ⊆ G) ∧
    ∀ i, coneOver (m i) (B i) ∩ G ⊆ B i

/-- A starred set is a compact polyhedron. -/
theorem IsStarred.isCompactPolyhedron [FiniteDimensional ℝ E] {ι : Type*} [Finite ι] {S G : Set E}
    {m : ι → E} {B : ι → Set E} (h : IsStarred S G m B) : IsCompactPolyhedron S := by
  classical
  rw [h.2.2.1]
  refine GluingSpines.isCompactPolyhedron_iUnion fun i ↦ ?_
  obtain ⟨⟨T, hT, hTB⟩, hr⟩ := h.1 i
  rcases (B i).eq_empty_or_nonempty with h0 | ⟨b, hb⟩
  · simpa [coneOver, h0] using GluingSpines.isCompactPolyhedron_biUnion_convexHull (E := E)
      finite_empty
  · obtain ⟨C, hC, hCs⟩ := Shadow.exists_coneComplex (T := T) (v := m i) (hTB.symm ▸ hr)
    refine ⟨C, hC ▸ hT.union (((hT.union (finite_singleton ∅)).image (insert (m i))).subset ?_), ?_⟩
    · rintro t ⟨s, hs, rfl⟩
      exact ⟨s, hs.imp id id, rfl⟩
    · rw [hCs, hTB, insert_eq_of_mem]
      simpa using add_smul_mem_coneOver (v := m i) hb (show (0 : ℝ) ∈ Icc 0 1 by simp)

/-- A bijection of the graphs which carries the boundary of each region to the boundary of a
region extends. -/
theorem exists_extension_of_starred [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {ι : Type*}
    [Finite ι] {S G : Set E} {m : ι → E} {B : ι → Set E} (h : IsStarred S G m B) {S' G' : Set F}
    {m' : ι → F} {B' : ι → Set F} (h' : IsStarred S' G' m' B') {φ : E → F}
    (hφ : IsPiecewiseAffineBijOn φ G G') (σ : Equiv.Perm ι)
    (hσ : ∀ i, φ '' B i = B' (σ i)) :
    ∃ Φ : E → F, IsPiecewiseAffineBijOn Φ S S' ∧ EqOn Φ φ G := by
  classical
  obtain ⟨hB, hG, hS, hdis, hface⟩ := h
  obtain ⟨hB', hG', hS', hdis', hface'⟩ := h'
  have hBG : ∀ i, B i ⊆ G := fun i ↦ hG ▸ subset_iUnion B i
  have hφi : ∀ i, IsPiecewiseAffineBijOn φ (B i) (B' (σ i)) := fun i ↦
    ⟨hφ.isPiecewiseAffineOn.mono (hBG i), hσ i ▸ (hφ.bijOn.injOn.mono (hBG i)).bijOn_image⟩
  have hcone : ∀ i, ∃ Φ : E → F, IsPiecewiseAffineBijOn Φ (coneOver (m i) (B i))
      (coneOver (m' (σ i)) (B' (σ i))) ∧ EqOn Φ φ (B i) := fun i ↦ by
    obtain ⟨⟨T, hT, hTB⟩, hr⟩ := hB i
    obtain ⟨Φ, hΦ, hval⟩ := exists_bijOn_coneOver hT (hTB.symm ▸ hr) (hB' (σ i)).2
      (hTB.symm ▸ hφi i)
    refine ⟨Φ, hTB ▸ hΦ, fun y hy ↦ ?_⟩
    simpa using hval y (hTB.symm ▸ hy) 1 ⟨zero_le_one, le_rfl⟩
  choose Φ hΦ hΦφ using hcone
  let Ψ : E → F := fun x ↦ if hx : ∃ i, x ∈ coneOver (m i) (B i) then Φ hx.choose x else φ x
  have hΨ : ∀ i, EqOn Ψ (Φ i) (coneOver (m i) (B i)) := fun i x hx ↦ by
    have hex : ∃ j, x ∈ coneOver (m j) (B j) := ⟨i, hx⟩
    simp only [Ψ, dif_pos hex]
    rcases eq_or_ne hex.choose i with h | h
    · rw [h]
    · have hxG := hdis _ _ h ⟨hex.choose_spec, hx⟩
      rw [hΦφ _ (hface _ ⟨hex.choose_spec, hxG⟩), hΦφ _ (hface _ ⟨hx, hxG⟩)]
  have hGcone : ∀ i, B i ⊆ coneOver (m i) (B i) := fun i y hy ↦ by
    simpa using add_smul_mem_coneOver (v := m i) hy (show (1 : ℝ) ∈ Icc 0 1 by simp)
  have hEq : EqOn Ψ φ G := fun x hx ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hG ▸ hx)
    exact (hΨ i (hGcone i hi)).trans (hΦφ i hi)
  refine ⟨Ψ, ⟨?_, ?_⟩, hEq⟩
  · refine isPiecewiseAffineOn_of_finite_cover (s := fun i ↦ coneOver (m i) (B i)) (fun i ↦ ?_)
      hS.subset fun i ↦ ((hΦ i).isPiecewiseAffineOn.congr (hΨ i)).mono inter_subset_right
    exact ((((GluingSpines.isCompact_of_isCompactPolyhedron (hB i).1).prod isCompact_Icc)
      |>.image (by fun_prop))).isClosed
  · rw [hS, hS']
    refine ⟨fun x hx ↦ ?_, fun x hx y hy he ↦ ?_, fun z hz ↦ ?_⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨σ i, hΨ i hi ▸ (hΦ i).bijOn.mapsTo hi⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      rcases eq_or_ne i j with rfl | hij
      · exact (hΦ i).bijOn.injOn hi hj ((hΨ i hi).symm.trans (he.trans (hΨ i hj)))
      · have hxi := hΨ i hi ▸ (hΦ i).bijOn.mapsTo hi
        have hyj := hΨ j hj ▸ (hΦ j).bijOn.mapsTo hj
        have hzG : Ψ x ∈ G' := hdis' _ _ (σ.injective.ne hij) ⟨hxi, he ▸ hyj⟩
        have key : ∀ k w, w ∈ coneOver (m k) (B k) → Ψ w ∈ coneOver (m' (σ k)) (B' (σ k)) →
            Ψ w ∈ G' → w ∈ G := fun k w hw hwc hwG ↦ by
          obtain ⟨u, hu, hue⟩ := (hσ k).symm ▸ hface' (σ k) ⟨hwc, hwG⟩
          have : w = u := (hΦ k).bijOn.injOn hw (hGcone k hu)
            (by rw [← hΨ k hw, hΦφ k hu]; exact hue.symm)
          exact hBG k (this ▸ hu)
        have hxG := key i x hi hxi hzG
        have hyG := key j y hj hyj (he ▸ hzG)
        exact hφ.bijOn.injOn hxG hyG (by rw [← hEq hxG, ← hEq hyG, he])
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      obtain ⟨k, rfl⟩ := σ.surjective i
      obtain ⟨x, hx, hxz⟩ := (hΦ k).bijOn.surjOn hi
      exact ⟨x, mem_iUnion.2 ⟨k, hx⟩, (hΨ k hx).trans hxz⟩

/-- A bijection of the boundary of the cube extends to the boundary of the cube one dimension up,
as the product of the cone with the last coordinate. -/
theorem exists_bijOn_sphere_succ {n : ℕ} {ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (hψ : IsPiecewiseAffineBijOn ψ (Metric.sphere 0 1) (Metric.sphere 0 1)) :
    ∃ Φ : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ,
      IsPiecewiseAffineBijOn Φ (Metric.sphere 0 1) (Metric.sphere 0 1) ∧
        ∀ w ∈ Metric.sphere (0 : Fin (n + 1) → ℝ) 1, Φ (Fin.snoc w 0) = Fin.snoc (ψ w) 0 := by
  obtain ⟨T, hT, hTs⟩ : IsCompactPolyhedron (Metric.sphere (0 : Fin (n + 1) → ℝ) 1) := by
    obtain ⟨q, hq⟩ := exists_bijOn_sphereModel n
    exact hq.bijOn.image_eq ▸ GluingSpines.isCompactPolyhedron_image
      ⟨_, finite_properFaceComplex, rfl⟩ hq.isPiecewiseAffineOn
  obtain ⟨f, hf, hval⟩ := exists_bijOn_coneOver hT
    (hTs.symm ▸ isRadialBase_of_subset_sphere subset_rfl) (isRadialBase_of_subset_sphere subset_rfl)
    (φ := ψ) (B := Metric.sphere 0 1) (by rw [hTs]; exact hψ)
  have hball : coneOver (0 : Fin (n + 1) → ℝ) (Metric.sphere 0 1) = Metric.closedBall 0 1 := by
    simpa using coneOver_inter_sphere (R := univ) (fun _ _ _ _ ↦ mem_univ _)
      (by simp [NormedSpace.sphere_nonempty])
  rw [hTs, hball] at hf
  have h1 : EqOn f ψ (Metric.sphere 0 1) := fun y hy ↦ by
    simpa using hval y (hTs.symm ▸ hy) 1 ⟨zero_le_one, le_rfl⟩
  have hsph : ∀ {w}, w ∈ Metric.closedBall (0 : Fin (n + 1) → ℝ) 1 →
      (f w ∈ Metric.sphere 0 1 ↔ w ∈ Metric.sphere 0 1) := fun {w} hw ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ h1 h ▸ hψ.bijOn.mapsTo h⟩
    obtain ⟨u, hu, hue⟩ := hψ.bijOn.surjOn h
    exact hf.bijOn.injOn hw (Metric.sphere_subset_closedBall hu) ((h1 hu).trans hue).symm ▸ hu
  have hnorm : ∀ p : Fin (n + 2) → ℝ, ‖p‖ = max ‖(Fin.init p : Fin (n + 1) → ℝ)‖
      |p (Fin.last _)| := fun p ↦ by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2
      fun i ↦ ?_) (max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg p)).2 fun i ↦
        norm_le_pi_norm p i.castSucc) (norm_le_pi_norm p _))
    induction i using Fin.lastCases with
    | last => exact le_max_right _ _
    | cast i => exact le_max_of_le_left (norm_le_pi_norm (Fin.init p) i)
  have hinit : ∀ {p : Fin (n + 2) → ℝ}, p ∈ Metric.sphere (0 : Fin (n + 2) → ℝ) 1 →
      (Fin.init p : Fin (n + 1) → ℝ) ∈ Metric.closedBall 0 1 ∧ |p (Fin.last _)| ≤ 1 ∧
        ((Fin.init p : Fin (n + 1) → ℝ) ∈ Metric.sphere 0 1 ∨ |p (Fin.last _)| = 1) := by
    intro p hp
    rw [mem_sphere_zero_iff_norm, hnorm] at hp
    rw [mem_closedBall_zero_iff, mem_sphere_zero_iff_norm]
    refine ⟨hp ▸ le_max_left _ _, hp ▸ le_max_right _ _, ?_⟩
    rcases max_choice ‖(Fin.init p : Fin (n + 1) → ℝ)‖ |p (Fin.last _)| with h | h <;>
      rw [h] at hp
    exacts [.inl hp, .inr hp]
  have hmk : ∀ (w : Fin (n + 1) → ℝ) (c : ℝ), w ∈ Metric.closedBall 0 1 → |c| ≤ 1 →
      (w ∈ Metric.sphere (0 : Fin (n + 1) → ℝ) 1 ∨ |c| = 1) →
      (Fin.snoc w c : Fin (n + 2) → ℝ) ∈ Metric.sphere 0 1 := fun w c hw hc h ↦ by
    rw [mem_sphere_zero_iff_norm, hnorm, Fin.init_snoc, Fin.snoc_last]
    rw [mem_closedBall_zero_iff] at hw
    rcases h with h | h
    · rw [mem_sphere_zero_iff_norm] at h
      exact le_antisymm (max_le hw hc) (h ▸ le_max_left _ _)
    · exact le_antisymm (max_le hw hc) (h ▸ le_max_right _ _)
  let Φ : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ := fun p ↦
    Fin.snoc (f (Fin.init p)) (p (Fin.last _))
  refine ⟨Φ, ⟨isPiecewiseAffineOn_pi fun i ↦ ?_, fun p hp ↦ ?_, fun p hp q hq he ↦ ?_,
    fun p hp ↦ ?_⟩, fun w hw ↦ ?_⟩
  · induction i using Fin.lastCases with
    | last =>
      simp only [Φ, Fin.snoc_last]
      exact isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) ↦ ℝ)
          (Fin.last _)).toContinuousAffineMap _
    | cast i =>
      simp only [Φ, Fin.snoc_castSucc]
      exact ((isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i).toContinuousAffineMap
        univ).comp hf.isPiecewiseAffineOn (mapsTo_univ _ _)).comp (isPiecewiseAffineOn_continuousAffineMap
          (ContinuousLinearMap.pi fun j : Fin (n + 1) ↦ ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin (n + 2) ↦ ℝ) j.castSucc).toContinuousAffineMap _)
        fun p hp ↦ (hinit hp).1
  · obtain ⟨hb, hl, ho⟩ := hinit hp
    exact hmk _ _ (hf.bijOn.mapsTo hb) hl (ho.imp_left fun h ↦ (hsph hb).2 h)
  · obtain ⟨h2, h3⟩ := Fin.snoc_injective2 he
    rw [← Fin.snoc_init_self p, ← Fin.snoc_init_self q,
      hf.bijOn.injOn (hinit hp).1 (hinit hq).1 h2, h3]
  · obtain ⟨hb, hl, ho⟩ := hinit hp
    obtain ⟨w, hw, hwe⟩ := hf.bijOn.surjOn hb
    refine ⟨Fin.snoc w (p (Fin.last _)), hmk _ _ hw hl
      (ho.imp_left fun h ↦ (hsph hw).1 (hwe.symm ▸ h)), ?_⟩
    simp only [Φ, Fin.init_snoc, Fin.snoc_last, hwe, Fin.snoc_init_self]
  · simp only [Φ, Fin.init_snoc, Fin.snoc_last, h1 hw]

/-- The level one of a positive gauge is carried onto the boundary of the cube, keeping the part
in a cone which is a union of faces. -/
theorem exists_gauge_bijOn {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : ∀ (t : ℝ) q, 0 ≤ t → g (t • q) = t * g q) (hpos : ∀ q, q ≠ 0 → 0 < g q)
    (hS : IsCompactPolyhedron {q | g q = 1}) {C : Set (Fin n → ℝ)}
    (hC : ∀ r : ℝ, 0 < r → ∀ q, r • q ∈ C ↔ q ∈ C) (hG : IsCompactPolyhedron ({q | g q = 1} ∩ C)) :
    ∃ h : (Fin n → ℝ) → Fin n → ℝ, IsPiecewiseAffineBijOn h {q | g q = 1} (Metric.sphere 0 1) ∧
      h '' ({q | g q = 1} ∩ C) = C ∩ Metric.sphere 0 1 := by
  obtain ⟨T₀, hT₀, hT₀s⟩ := hS
  obtain ⟨A, hA, hAs⟩ := hG
  obtain ⟨T, hT, hsub, -, hfull⟩ := exists_subdivision hT₀ ∅ hA
  have hTs : T.space = {q | g q = 1} := hsub.space_eq.trans hT₀s
  have hr : IsRadialBase 0 T.space := by
    rw [hTs]
    refine ⟨fun h ↦ ?_, fun b hb b' hb' t ht he ↦ ?_⟩
    · have h0 := hg 0 0 le_rfl
      rw [smul_zero, zero_mul] at h0
      simp [h0] at h
    · rw [sub_zero, sub_zero] at he
      have h1 : g b' = t * g b := he ▸ hg t b ht.le
      rw [show g b' = 1 from hb', show g b = 1 from hb, mul_one] at h1
      rw [he, ← h1, one_smul]
  obtain ⟨q, hq, hray⟩ := exists_bijOn_cone_inter_sphere_ray (R := univ) convex_univ
    (fun _ _ _ _ ↦ mem_univ _) hT hr (subset_univ _) fun y _ hy ↦
      ⟨(g y)⁻¹, inv_pos.2 (hpos y hy), by
        rw [hTs]
        exact (hg _ y (inv_nonneg.2 (hpos y hy).le)).trans (inv_mul_cancel₀ (hpos y hy).ne')⟩
  rw [univ_inter, hTs] at hq
  have hiff : ∀ x ∈ {q | g q = 1}, (x ∈ C ↔ q x ∈ C) := fun x hx ↦ by
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace T (hTs.symm ▸ hx)
    obtain ⟨x', hx', t, ht, he⟩ := hray s hs x hxs
    rw [he, hC t ht]
    have key : ∀ a ∈ openFace s, a ∈ C → convexHull ℝ (s : Set _) ⊆ C := fun a ha haC ↦ by
      have hmem : a ∈ A.space := hAs ▸ ⟨hTs.subset (openFace_subset_space hs ha), haC⟩
      exact ((hfull A.faces subset_rfl s hs (.inr ⟨a, ha, hmem⟩)).trans
        (hAs.subset : A.space ⊆ _)).trans inter_subset_right
    exact ⟨fun h ↦ key x hxs h (openFace_subset_convexHull s hx'),
      fun h ↦ key x' hx' h (openFace_subset_convexHull s hxs)⟩
  refine ⟨q, hq, ?_⟩
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxC⟩, rfl⟩
    exact ⟨(hiff x hx).1 hxC, hq.bijOn.mapsTo hx⟩
  · rintro ⟨hyC, hy⟩
    obtain ⟨x, hx, rfl⟩ := hq.bijOn.surjOn hy
    exact ⟨x, ⟨hx, (hiff x hx).2 hyC⟩, rfl⟩

end HandleCalculus
