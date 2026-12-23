/-
Extending bijections of the three graphs to the spheres around them.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.LinkPairs.Models

/-!
# Extensions from the graphs to the spheres

A piecewise-affine bijection between two of the graphs cut in the boundary of the cube of `ℝ³` by
the cones of the models is between two of a kind, as the branch points show.  It carries arcs to
arcs and so regions to regions, and extends by coning; as a product it extends to the boundary of
the cube of `ℝ⁴`.

## Main results

* `HandleCalculus.exists_extension_sphere_two`: in the boundary of the cube of `ℝ³`.
* `HandleCalculus.exists_extension_sphere_three`: in the boundary of the cube of `ℝ⁴`.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends SpineModel

namespace HandleCalculus

open Shadow

/-- The three cones of the models without boundary. -/
def closedCones : Set (Set (Fin 3 → ℝ)) :=
  {discCone, tripleLineCone, vertexConeCone}

/-- Extensions are carried along models. -/
theorem exists_extension_of_model {S S' G G' : Set (Fin 3 → ℝ)} (hS : IsCompactPolyhedron S)
    (hS' : IsCompactPolyhedron S') {h h' : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {D D' : Set (Fin 3 → ℝ)}
    (hh : IsPiecewiseAffineBijOn h S (Metric.sphere 0 1)) (hhG : h '' G = D) (hG : G ⊆ S)
    (hh' : IsPiecewiseAffineBijOn h' S' (Metric.sphere 0 1)) (hhG' : h' '' G' = D') (hG' : G' ⊆ S')
    (hext : ∀ ψ, IsPiecewiseAffineBijOn ψ G G' →
      ∃ Ψ, IsPiecewiseAffineBijOn Ψ S S' ∧ EqOn Ψ ψ G)
    {φ : (Fin 3 → ℝ) → Fin 3 → ℝ} (hφ : IsPiecewiseAffineBijOn φ D D') :
    ∃ Φ, IsPiecewiseAffineBijOn Φ (Metric.sphere 0 1) (Metric.sphere 0 1) ∧ EqOn Φ φ D := by
  obtain ⟨T, hT, rfl⟩ := hS
  obtain ⟨T', hT', rfl⟩ := hS'
  obtain ⟨k, hk, hik⟩ := exists_symm_space hT hh
  obtain ⟨k', hk', hik'⟩ := exists_symm_space hT' hh'
  have hhG₁ : IsPiecewiseAffineBijOn h G D :=
    ⟨hh.isPiecewiseAffineOn.mono hG, hhG ▸ (hh.bijOn.injOn.mono hG).bijOn_image⟩
  have hD' : D' ⊆ Metric.sphere 0 1 := hhG' ▸ (hh'.bijOn.mapsTo.mono_left hG').image_subset
  have hk'₁ : IsPiecewiseAffineBijOn k' D' G' := by
    refine ⟨hk'.isPiecewiseAffineOn.mono hD', ?_⟩
    have : k' '' D' = G' := by
      rw [← hhG', image_image]
      exact (image_congr fun x hx ↦ hik'.1 (hG' hx)).trans (image_id G')
    exact this ▸ (hk'.bijOn.injOn.mono hD').bijOn_image
  obtain ⟨Ψ, hΨ, hΨe⟩ := hext _ ((hk'₁.comp hφ).comp hhG₁)
  refine ⟨h' ∘ Ψ ∘ k, hh'.comp (hΨ.comp hk), fun y hy ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := hhG.symm ▸ hy
  simp only [Function.comp, hik.1 (hG hx), hΨe hx]
  exact hik'.2 (hD' (hφ.bijOn.mapsTo hy))

/-- The circle is the square. -/
theorem discCone_inter_sphere :
    discCone ∩ Metric.sphere 0 1 = segmentGraph squarePoint squareSide := by
  ext q
  simp only [segmentGraph, mem_iUnion, mem_segment_iff₃, mem_inter_iff, mem_sphere_zero_iff_norm,
    discCone, mem_ofPred_eq]
  constructor
  · rintro ⟨h2, hn⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ |q i|
    have hle : ∀ j, |q j| ≤ 1 := fun j ↦ by rw [← hn, ← Real.norm_eq_abs]; exact norm_le_pi_norm q j
    have h1 : |q i| = 1 :=
      le_antisymm (hle i) (hn ▸ (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 hi)
    have h01 := hle 0
    have h11 := hle 1
    rw [abs_le] at h01 h11
    rcases (abs_eq zero_le_one).1 h1 with hv | hv <;> fin_cases i <;> simp [h2] at hv
    · refine ⟨3, (1 + q 1) / 2, ?_⟩; simp [squarePoint, squareSide]; grind
    · refine ⟨0, (1 - q 0) / 2, ?_⟩; simp [squarePoint, squareSide]; grind
    · refine ⟨1, (1 - q 1) / 2, ?_⟩; simp [squarePoint, squareSide]; grind
    · refine ⟨2, (1 + q 0) / 2, ?_⟩; simp [squarePoint, squareSide]; grind
  · rintro ⟨e, t, ht0, ht1, h0, h1, h2⟩
    have h2' : q 2 = 0 := by fin_cases e <;> simp [squarePoint, squareSide] at h2 <;> exact h2
    refine ⟨h2', le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ ?_) ?_⟩
    · rw [Real.norm_eq_abs, abs_le]
      fin_cases j <;> fin_cases e <;> simp [squarePoint, squareSide] at h0 h1 ⊢ <;> grind
    · fin_cases e <;> simp [squarePoint, squareSide] at h0 h1
      · refine le_of_eq_of_le ?_ (norm_le_pi_norm q 1); simp [h1]
      · refine le_of_eq_of_le ?_ (norm_le_pi_norm q 0); simp [h0]
      · refine le_of_eq_of_le ?_ (norm_le_pi_norm q 1); simp [h1]
      · refine le_of_eq_of_le ?_ (norm_le_pi_norm q 0); simp [h0]

/-- Every bijection of the circle extends. -/
theorem exists_extension_disc {φ : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hφ : IsPiecewiseAffineBijOn φ (discCone ∩ Metric.sphere 0 1)
      (discCone ∩ Metric.sphere 0 1)) :
    ∃ Φ, IsPiecewiseAffineBijOn Φ (Metric.sphere 0 1) (Metric.sphere 0 1) ∧
      EqOn Φ φ (discCone ∩ Metric.sphere 0 1) := by
  let up : (Fin 2 → ℝ) →ᴬ[ℝ] (Fin 3 → ℝ) := (ContinuousLinearMap.pi
    ![ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0,
      ContinuousLinearMap.proj 1, 0]).toContinuousAffineMap
  let down : (Fin 3 → ℝ) →ᴬ[ℝ] (Fin 2 → ℝ) := (ContinuousLinearMap.pi
    ![ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0,
      ContinuousLinearMap.proj 1]).toContinuousAffineMap
  have hup : ∀ w, up w = Fin.snoc w 0 := fun w ↦ by
    ext i
    fin_cases i <;> simp [up, Fin.snoc]
  have hnorm : ∀ w, ‖up w‖ = ‖w‖ := fun w ↦ by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun i ↦ ?_)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_)
    · fin_cases i
      · simpa [up] using norm_le_pi_norm w 0
      · simpa [up] using norm_le_pi_norm w 1
      · simp [up]
    · simpa [hup] using norm_le_pi_norm (up w) i.castSucc
  have hdu : ∀ q ∈ discCone, up (down q) = q := fun q hq ↦ by
    ext i
    fin_cases i
    · simp [up, down]
    · simp [up, down]
    · simpa [up, down, discCone] using hq.symm
  have hbu : BijOn up (Metric.sphere 0 1) (discCone ∩ Metric.sphere 0 1) := by
    refine ⟨fun w hw ↦ ⟨by simp [discCone, up], by simpa [hnorm] using hw⟩, fun w _ w' _ h ↦ ?_,
      fun q ⟨hq, hn⟩ ↦ ⟨down q, ?_, hdu q hq⟩⟩
    · rw [hup, hup] at h
      exact (Fin.snoc_injective2 h).1
    · rwa [mem_sphere_zero_iff_norm, ← hnorm, hdu q hq, ← mem_sphere_zero_iff_norm]
  have hbd : BijOn down (discCone ∩ Metric.sphere 0 1) (Metric.sphere 0 1) := by
    refine hbu.symm ⟨fun q hq ↦ hdu q hq.1, fun w _ ↦ ?_⟩
    ext i
    fin_cases i <;> simp [up, down]
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_bijOn_sphere_succ
    (((IsPiecewiseAffineBijOn.of_affine down hbd).comp hφ).comp
      (IsPiecewiseAffineBijOn.of_affine up hbu))
  refine ⟨Φ, hΦ, fun q hq ↦ ?_⟩
  have h := hΦe (down q) (hbd.mapsTo hq)
  simp only [Function.comp, ← hup, hdu q hq.1] at h
  exact h.trans (hdu _ (hφ.bijOn.mapsTo hq).1)

theorem branchPoints_square : branchPoints (segmentGraph squarePoint squareSide) = ∅ := by
  rw [isEmbeddedGraph_square.branchPoints_eq, image_eq_empty]
  ext k
  fin_cases k <;> decide

theorem branchPoints_theta :
    branchPoints (segmentGraph thetaPoint thetaSide) = thetaPoint '' {0, 1} := by
  rw [isEmbeddedGraph_theta.branchPoints_eq]
  congr 1
  ext k
  fin_cases k <;> simp <;> decide

theorem branchPoints_tetra :
    branchPoints (segmentGraph tetrahedronCorner tetraSide) = range tetrahedronCorner := by
  rw [isEmbeddedGraph_tetra.branchPoints_eq, ← image_univ]
  congr 1
  ext k
  fin_cases k <;> simp <;> decide

/-- A model of a cone: the graph, its number of branch points, and the extension property. -/
theorem exists_model {C : Set (Fin 3 → ℝ)} (hC : C ∈ closedCones) :
    ∃ (S G : Set (Fin 3 → ℝ)) (h : (Fin 3 → ℝ) → Fin 3 → ℝ), IsCompactPolyhedron S ∧
      IsCompactPolyhedron G ∧ G ⊆ S ∧ IsPiecewiseAffineBijOn h S (Metric.sphere 0 1) ∧
      h '' G = C ∩ Metric.sphere 0 1 ∧
      (∀ y ∈ G, ∃ D, IsStarAt G y D ∧ D.card ≤ 3) ∧
      (C = discCone ∧ branchPoints G = ∅ ∨ C = tripleLineCone ∧ (branchPoints G).ncard = 2 ∨
        C = vertexConeCone ∧ (branchPoints G).ncard = 4) ∧
      ∀ ψ, IsPiecewiseAffineBijOn ψ G G → ∃ Ψ, IsPiecewiseAffineBijOn Ψ S S ∧ EqOn Ψ ψ G := by
  rcases hC with rfl | rfl | rfl
  · refine ⟨Metric.sphere 0 1, discCone ∩ Metric.sphere 0 1, id, ?_, ?_, inter_subset_right,
      ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ _) _, bijOn_id _⟩,
      image_id _, ?_, .inl ⟨rfl, ?_⟩, fun ψ hψ ↦ exists_extension_disc hψ⟩
    · obtain ⟨q, hq⟩ := exists_bijOn_sphereModel 2
      exact hq.bijOn.image_eq ▸ GluingSpines.isCompactPolyhedron_image
        ⟨_, finite_properFaceComplex, rfl⟩ hq.isPiecewiseAffineOn
    · exact discCone_inter_sphere ▸ isCompactPolyhedron_segmentGraph _ _
    · rw [discCone_inter_sphere]
      exact isEmbeddedGraph_square.exists_isStarAt_le_three (by decide)
    · exact discCone_inter_sphere ▸ branchPoints_square
  · have hG : IsCompactPolyhedron ({q | thetaGauge q = 1} ∩ tripleLineCone) := by
      rw [thetaGauge_inter_cone, ← segmentGraph_theta]
      exact isCompactPolyhedron_segmentGraph _ _
    obtain ⟨h, hh, hhG⟩ := exists_gauge_bijOn (g := thetaGauge)
      (fun t q ht ↦ by
        simp only [thetaGauge, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht, mul_add,
          mul_max_of_nonneg _ _ ht]
        ring_nf)
      (fun q hq ↦ by
        by_contra! hle
        refine hq (funext fun i ↦ ?_)
        simp only [thetaGauge] at hle
        have := abs_nonneg (q 0)
        fin_cases i <;> simp <;> grind)
      isStarred_theta.isCompactPolyhedron modelCone_tripleLine.smul_mem_iff hG
    refine ⟨_, _, h, isStarred_theta.isCompactPolyhedron, hG, inter_subset_left, hh, hhG,
      ?_, .inr (.inl ⟨rfl, ?_⟩), ?_⟩
    · rw [thetaGauge_inter_cone, ← segmentGraph_theta]
      exact isEmbeddedGraph_theta.exists_isStarAt_le_three (by decide)
    · rw [thetaGauge_inter_cone, ← segmentGraph_theta, branchPoints_theta,
        ncard_image_of_injective _ isEmbeddedGraph_theta.1, ncard_pair (by decide)]
    · rw [thetaGauge_inter_cone]
      intro ψ hψ
      have hV : ψ '' (thetaPoint '' {0, 1}) = thetaPoint '' {0, 1} := by
        rw [← branchPoints_theta, segmentGraph_theta]
        exact image_branchPoints (segmentGraph_theta ▸ isCompactPolyhedron_segmentGraph _ _)
          (segmentGraph_theta ▸ isCompactPolyhedron_segmentGraph _ _) hψ
      obtain ⟨π, hπ⟩ := exists_arc_perm isArcFamily_theta isArcFamily_theta
        hψ.isPiecewiseAffineOn.1 hψ.bijOn
        (by rw [← branchPoints_theta, segmentGraph_theta]; exact fun x hx ↦ hx.1) hV
      refine exists_extension_of_starred isStarred_theta isStarred_theta hψ π fun i ↦ ?_
      simp only [image_iUnion₂, (hπ _).1]
      ext y
      simp only [mem_iUnion, exists_prop]
      exact ⟨fun ⟨k, hk, hy⟩ ↦ ⟨π k, π.injective.ne hk, hy⟩,
        fun ⟨k, hk, hy⟩ ↦ ⟨π.symm k, fun h ↦ hk (by simp [← h]), by simpa using hy⟩⟩
  · have hG : IsCompactPolyhedron ({q | tetraGauge q = 1} ∩ vertexConeCone) := by
      rw [tetraGauge_inter_cone]
      exact isCompactPolyhedron_segmentGraph _ _
    obtain ⟨h, hh, hhG⟩ := exists_gauge_bijOn (g := tetraGauge)
      (fun t q ht ↦ by
        simp only [tetraGauge, mul_max_of_nonneg _ _ ht]
        simp [tetraFun, Fin.sum_univ_three]
        ring_nf)
      (fun q hq ↦ by
        by_contra! hle
        refine hq (funext fun i ↦ ?_)
        obtain ⟨h0, h1, h2, h3⟩ := tetraFun_eq q
        simp only [tetraGauge, max_le_iff, h0, h1, h2, h3] at hle
        fin_cases i <;> simp <;> linarith)
      isStarred_tetra.isCompactPolyhedron modelCone_vertexCone.smul_mem_iff hG
    refine ⟨_, _, h, isStarred_tetra.isCompactPolyhedron, hG, inter_subset_left, hh, hhG,
      ?_, .inr (.inr ⟨rfl, ?_⟩), ?_⟩
    · rw [tetraGauge_inter_cone]
      exact isEmbeddedGraph_tetra.exists_isStarAt_le_three (by decide)
    · rw [tetraGauge_inter_cone, branchPoints_tetra,
        ncard_range_of_injective isEmbeddedGraph_tetra.1, Nat.card_fin]
    · rw [tetraGauge_inter_cone]
      intro ψ hψ
      have hV : ψ '' range tetrahedronCorner = range tetrahedronCorner := by
        rw [← branchPoints_tetra]
        exact image_branchPoints (isCompactPolyhedron_segmentGraph _ _)
          (isCompactPolyhedron_segmentGraph _ _) hψ
      have hsub : range tetrahedronCorner ⊆ segmentGraph tetrahedronCorner tetraSide :=
        branchPoints_tetra ▸ fun x hx ↦ hx.1
      obtain ⟨π, hπ⟩ := exists_arc_perm isArcFamily_tetra isArcFamily_tetra
        hψ.isPiecewiseAffineOn.1 hψ.bijOn hsub hV
      have hτ : ∀ k, ∃ l, tetrahedronCorner l = ψ (tetrahedronCorner k) := fun k ↦
        hV.subset (mem_image_of_mem _ (mem_range_self k))
      choose τ hτ using hτ
      have hτi : Function.Injective τ := fun a b hab ↦ isEmbeddedGraph_tetra.1
        (hψ.bijOn.injOn (hsub (mem_range_self a)) (hsub (mem_range_self b))
          (by rw [← hτ, ← hτ, hab]))
      let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτi)
      refine exists_extension_of_starred isStarred_tetra isStarred_tetra hψ σ fun i ↦ ?_
      have hmem : ∀ e, (σ i ≠ (tetraSide (π e)).1 ∧ σ i ≠ (tetraSide (π e)).2) ↔
          (i ≠ (tetraSide e).1 ∧ i ≠ (tetraSide e).2) := fun e ↦ by
        have hp := congrArg (fun s ↦ tetrahedronCorner (σ i) ∈ s) (hπ e).2
        simp only [tetraArc, sub_neg_eq_add, add_neg_cancel, sub_self, zero_div, zero_smul,
          show ((1 : ℝ) + 1) / 2 = 1 by norm_num, one_smul, add_zero, zero_add, mem_insert_iff,
          mem_singleton_iff, ← hτ, isEmbeddedGraph_tetra.1.eq_iff, eq_iff_iff] at hp
        rw [← not_or, ← not_or, ← hp, show τ = σ from rfl, σ.injective.eq_iff, σ.injective.eq_iff]
      simp only [tetraRim, image_iUnion₂, (hπ _).1]
      ext y
      simp only [mem_iUnion, exists_prop]
      exact ⟨fun ⟨e, he, hy⟩ ↦ ⟨π e, (hmem e).2 he, hy⟩,
        fun ⟨e, he, hy⟩ ↦ ⟨π.symm e, (hmem _).1 (by simpa using he), by simpa using hy⟩⟩

/-- **Extension in the 2-sphere.**  A piecewise-affine bijection between two of the graphs cut in
the boundary of the cube by the cones of the models extends to it. -/
theorem exists_extension_sphere_two {C C' : Set (Fin 3 → ℝ)} (hC : C ∈ closedCones)
    (hC' : C' ∈ closedCones) {φ : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hφ : IsPiecewiseAffineBijOn φ (C ∩ Metric.sphere 0 1) (C' ∩ Metric.sphere 0 1)) :
    ∃ Φ, IsPiecewiseAffineBijOn Φ (Metric.sphere 0 1) (Metric.sphere 0 1) ∧
      EqOn Φ φ (C ∩ Metric.sphere 0 1) := by
  obtain ⟨S, G, h, hS, hG, hGS, hh, hhG, -, hkind, hext⟩ := exists_model hC
  obtain ⟨S', G', h', hS', hG', hGS', hh', hhG', -, hkind', -⟩ := exists_model hC'
  have hcard : ∀ {G : Set (Fin 3 → ℝ)} {S : Set (Fin 3 → ℝ)} {h : (Fin 3 → ℝ) → Fin 3 → ℝ}
      {D : Set (Fin 3 → ℝ)}, IsCompactPolyhedron G → G ⊆ S →
      IsPiecewiseAffineBijOn h S (Metric.sphere 0 1) → h '' G = D →
      IsCompactPolyhedron D ∧ (branchPoints D).ncard = (branchPoints G).ncard := by
    intro G S h D hG hGS hh he
    have hD : IsCompactPolyhedron D :=
      he ▸ GluingSpines.isCompactPolyhedron_image hG (hh.isPiecewiseAffineOn.mono hGS)
    refine ⟨hD, ?_⟩
    rw [← image_branchPoints hG hD (φ := h) ⟨hh.isPiecewiseAffineOn.mono hGS,
      he ▸ (hh.bijOn.injOn.mono hGS).bijOn_image⟩]
    exact ((hh.bijOn.injOn.mono hGS).mono fun x hx ↦ hx.1).ncard_image
  obtain ⟨hD, hc⟩ := hcard hG hGS hh hhG
  obtain ⟨hD', hc'⟩ := hcard hG' hGS' hh' hhG'
  have he : (branchPoints G).ncard = (branchPoints G').ncard := by
    rw [← hc, ← hc', ← image_branchPoints hD hD' hφ]
    exact (InjOn.ncard_image (hφ.bijOn.injOn.mono fun x hx ↦ hx.1)).symm
  have hCC : C = C' := by
    rcases hkind with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
      rcases hkind' with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
        first
          | rfl
          | (exfalso; simp only [h1, h2, ncard_empty] at he; omega)
  subst hCC
  exact exists_extension_of_model hS hS hh hhG hGS hh hhG hGS hext hφ

/-- The graphs have at most three half lines at each of their points. -/
theorem exists_isStarAt_flat {C : Set (Fin 3 → ℝ)} (hC : C ∈ closedCones) :
    IsCompactPolyhedron (flat C ∩ Metric.sphere (0 : Fin 4 → ℝ) 1) ∧
      ∀ y ∈ flat C ∩ Metric.sphere (0 : Fin 4 → ℝ) 1,
        ∃ D, IsStarAt (flat C ∩ Metric.sphere 0 1) y D ∧ D.card ≤ 3 := by
  obtain ⟨S, G, h, -, hG, hGS, hh, hhG, hstar, -, -⟩ := exists_model hC
  let up : (Fin 3 → ℝ) →ᴬ[ℝ] (Fin 4 → ℝ) :=
    ⟨hyperplane, hyperplane.continuous_of_finiteDimensional⟩
  have hup : ∀ q, up q = ![q 0, q 1, q 2, 0] := hyperplane_apply
  have hnorm : ∀ q, ‖up q‖ = ‖q‖ := fun q ↦ by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg q)).2 fun i ↦ ?_)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_)
    · fin_cases i <;> simp [hup] <;> exact Real.norm_eq_abs (q _) ▸ norm_le_pi_norm q _
    · refine le_trans (le_of_eq ?_) (norm_le_pi_norm (up q) i.castSucc)
      fin_cases i <;> simp [hup]
  have himg : up '' (C ∩ Metric.sphere 0 1) = flat C ∩ Metric.sphere 0 1 := by
    ext p
    constructor
    · rintro ⟨q, ⟨hq, hn⟩, rfl⟩
      refine ⟨⟨by simp [hup], ?_⟩, by simpa [hnorm] using hn⟩
      rw [init_eq]
      convert hq using 1
      ext i; fin_cases i <;> simp [hup]
    · rintro ⟨⟨hp, hpC⟩, hn⟩
      have he : up (Fin.init p) = p := by
        rw [hup]; ext i; fin_cases i <;> simp [hp, Fin.init]
      exact ⟨Fin.init p, ⟨hpC, by rw [mem_sphere_zero_iff_norm, ← hnorm, he, ← mem_sphere_zero_iff_norm]; exact hn⟩, he⟩
  have hg : IsPiecewiseAffineOn (up ∘ h) G := (isPiecewiseAffineOn_continuousAffineMap up univ).comp
    (hh.isPiecewiseAffineOn.mono hGS) (mapsTo_univ _ _)
  have himg' : (up ∘ h) '' G = flat C ∩ Metric.sphere 0 1 := by rw [image_comp, hhG, himg]
  refine ⟨himg' ▸ GluingSpines.isCompactPolyhedron_image hG hg, ?_⟩
  rw [← himg']
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨D, hD, hc⟩ := hstar x hx
  obtain ⟨D', hD', hc'⟩ := hD.image hx hG hg
    (Function.Injective.comp_injOn injective_hyperplane (hh.bijOn.injOn.mono hGS))
  exact ⟨D', hD', hc' ▸ hc⟩

/-- **Extension in the 3-sphere.**  A piecewise-affine bijection between two of the graphs, in the
equator of the boundary of the cube of `ℝ⁴`, extends to it. -/
theorem exists_extension_sphere_three {C C' : Set (Fin 3 → ℝ)} (hC : C ∈ closedCones)
    (hC' : C' ∈ closedCones) {φ : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hφ : IsPiecewiseAffineBijOn φ (flat C ∩ Metric.sphere 0 1) (flat C' ∩ Metric.sphere 0 1)) :
    ∃ Φ, IsPiecewiseAffineBijOn Φ (Metric.sphere 0 1) (Metric.sphere 0 1) ∧
      EqOn Φ φ (flat C ∩ Metric.sphere 0 1) := by
  let down : (Fin 4 → ℝ) →ᴬ[ℝ] (Fin 3 → ℝ) := (ContinuousLinearMap.pi fun j : Fin 3 ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j.castSucc).toContinuousAffineMap
  let up : (Fin 3 → ℝ) →ᴬ[ℝ] (Fin 4 → ℝ) :=
    ⟨hyperplane, hyperplane.continuous_of_finiteDimensional⟩
  have hdown : ∀ p, down p = Fin.init p := fun p ↦ rfl
  have hup : ∀ q, up q = Fin.snoc q 0 := fun q ↦ by
    show hyperplane q = _
    rw [hyperplane_apply]
    ext i
    fin_cases i <;> simp [Fin.snoc]
    rfl
  have hnorm : ∀ q, ‖up q‖ = ‖q‖ := fun q ↦ by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg q)).2 fun i ↦ ?_)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_)
    · rw [hup]
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last, norm_zero]; exact norm_nonneg q
      | cast i => simpa using norm_le_pi_norm q i
    · simpa [hup] using norm_le_pi_norm (up q) i.castSucc
  have hud : ∀ p : Fin 4 → ℝ, p 3 = 0 → up (down p) = p := fun p hp ↦ by
    rw [hup, hdown]
    conv_rhs => rw [← Fin.snoc_init_self p]
    rw [show Fin.last 3 = 3 from rfl, hp]
  have hflat : ∀ {C q}, up q ∈ flat C ↔ q ∈ C := fun {C q} ↦ by
    rw [hup]
    simp only [flat, mem_ofPred_eq, Fin.init_snoc, show (3 : Fin 4) = Fin.last 3 from rfl,
      Fin.snoc_last, true_and]
  have hbij : ∀ C, BijOn up (C ∩ Metric.sphere 0 1) (flat C ∩ Metric.sphere 0 1) ∧
      BijOn down (flat C ∩ Metric.sphere 0 1) (C ∩ Metric.sphere 0 1) := fun C ↦ by
    have h1 : BijOn up (C ∩ Metric.sphere 0 1) (flat C ∩ Metric.sphere 0 1) :=
      ⟨fun q hq ↦ ⟨hflat.2 hq.1, by simpa [hnorm] using hq.2⟩, fun q _ q' _ h ↦ by
        rw [hup, hup] at h
        exact (Fin.snoc_injective2 h).1,
      fun p hp ↦ ⟨down p, ⟨hflat.1 (by rw [hud p hp.1.1]; exact hp.1), by
        rw [mem_sphere_zero_iff_norm, ← hnorm, hud p hp.1.1, ← mem_sphere_zero_iff_norm]
        exact hp.2⟩, hud p hp.1.1⟩⟩
    refine ⟨h1, h1.symm ⟨fun p hp ↦ hud p hp.1.1, fun q _ ↦ ?_⟩⟩
    rw [hdown, hup, Fin.init_snoc]
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_extension_sphere_two hC hC'
    (((IsPiecewiseAffineBijOn.of_affine down (hbij C').2).comp hφ).comp
      (IsPiecewiseAffineBijOn.of_affine up (hbij C).1))
  obtain ⟨Ψ, hΨ, hΨe⟩ := exists_bijOn_sphere_succ hΦ
  refine ⟨Ψ, hΨ, fun p hp ↦ ?_⟩
  have h := hΨe (down p) ((hbij C).2.mapsTo hp).2
  rw [← hup, hud p hp.1.1, hΦe ((hbij C).2.mapsTo hp), Function.comp_apply, Function.comp_apply,
    hud p hp.1.1, ← hup, hud _ (hφ.bijOn.mapsTo hp).1.1] at h
  exact h

end HandleCalculus
