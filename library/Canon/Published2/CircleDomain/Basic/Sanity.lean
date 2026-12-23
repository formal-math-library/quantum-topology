/-
Tests of the circle domains of the Riemann sphere.
-/
import Canon.Published2.CircleDomain.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Geometry.Euclidean.Circumcenter
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tests

Three points of the sphere lie on exactly one circle.

The sphere is a circle domain, and a closed round disc or a point can be removed from a circle
domain.  So the complement of finitely many disjoint closed discs and points is a circle domain.  A
half-plane is one as well.  The complement of a segment is not, nor is the union of two discs.
-/

namespace Published2.CircleDomain.Tests

open Metric OnePoint Set

/-! ### Circles -/

private theorem existsUnique_isCircle_coe {a b : ℂ} (hab : a ≠ b) {x : OnePoint ℂ} (ha : ↑a ≠ x)
    (hb : ↑b ≠ x) : ∃! C, IsCircle C ∧ ↑a ∈ C ∧ ↑b ∈ C ∧ x ∈ C := by
  have mem_line {p q z : ℂ} :
      (z : OnePoint ℂ) ∈ insert ∞ ((↑) '' (line[ℝ, p, q] : Set ℂ)) ↔ z ∈ line[ℝ, p, q] := by
    rw [mem_insert_iff, coe_injective.mem_set_image]
    simp
  have mem_circle {c z : ℂ} {r : ℝ} :
      (z : OnePoint ℂ) ∈ (↑) '' sphere c r ↔ dist z c = r := coe_injective.mem_set_image
  have hline {p q : ℂ} (hp : a ∈ line[ℝ, p, q]) (hq : b ∈ line[ℝ, p, q]) :
      line[ℝ, p, q] = line[ℝ, a, b] :=
    (affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hab).symm
  by_cases h : x ∈ insert ∞ ((↑) '' (line[ℝ, a, b] : Set ℂ))
  · refine ⟨_, ⟨Or.inr ⟨a, b, hab, rfl⟩, mem_line.2 (left_mem_affineSpan_pair _ _ _),
      mem_line.2 (right_mem_affineSpan_pair _ _ _), h⟩, ?_⟩
    rintro C ⟨⟨c, r, hr, rfl⟩ | ⟨p, q, hpq, rfl⟩, h₁, h₂, h₃⟩
    · obtain ⟨z, hz, rfl⟩ := h₃
      have hs : EuclideanGeometry.Cospherical ({z, a, b} : Set ℂ) :=
        ⟨c, r, by simpa using ⟨hz, mem_circle.1 h₁, mem_circle.1 h₂⟩⟩
      exact absurd (collinear_insert_of_mem_affineSpan_pair (mem_line.1 h))
        (affineIndependent_iff_not_collinear_set.1 (hs.affineIndependent_of_ne
          (fun h => ha (congrArg _ h.symm)) (fun h => hb (congrArg _ h.symm)) hab))
    · rw [hline (mem_line.1 h₁) (mem_line.1 h₂)]
  · induction x using OnePoint.rec with
    | infty => simp at h
    | coe z =>
      have hi : AffineIndependent ℝ ![a, b, z] := affineIndependent_iff_not_collinear_set.2
        fun hc => h (mem_line.2 (hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab))
      let s : Affine.Simplex ℝ ℂ 2 := ⟨_, hi⟩
      have hs (i : Fin 3) : dist (s.points i) s.circumcenter = s.circumradius :=
        s.dist_circumcenter_eq_circumradius i
      refine ⟨_, ⟨Or.inl ⟨s.circumcenter, s.circumradius, s.circumradius_pos, rfl⟩,
        mem_circle.2 (hs 0), mem_circle.2 (hs 1), mem_circle.2 (hs 2)⟩, ?_⟩
      rintro C ⟨⟨c, r, hr, rfl⟩ | ⟨p, q, hpq, rfl⟩, h₁, h₂, h₃⟩
      · by_contra hne
        have h₄ : (⟨c, r⟩ : EuclideanGeometry.Sphere ℂ) ≠ s.circumsphere := fun h' =>
          hne (by rw [← s.circumsphere_center, ← s.circumsphere_radius, ← h'])
        rcases EuclideanGeometry.eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
          Complex.finrank_real_complex h₄ hab (mem_circle.1 h₁) (mem_circle.1 h₂)
          (mem_circle.1 h₃) (hs 0) (hs 1) (hs 2) with rfl | rfl
        · exact ha rfl
        · exact hb rfl
      · refine absurd (mem_line.2 ?_) h
        rw [← hline (mem_line.1 h₁) (mem_line.1 h₂)]
        exact mem_line.1 h₃

/-- Three different points of the sphere lie on exactly one circle. -/
theorem existsUnique_isCircle {x y z : OnePoint ℂ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃! C, IsCircle C ∧ x ∈ C ∧ y ∈ C ∧ z ∈ C := by
  induction x using OnePoint.rec with
  | infty =>
    obtain ⟨b, rfl⟩ := ne_infty_iff_exists.1 hxy.symm
    obtain ⟨c, rfl⟩ := ne_infty_iff_exists.1 hxz.symm
    convert existsUnique_isCircle_coe (fun h => hyz (congrArg _ h)) hxy.symm hxz.symm using 3
    tauto
  | coe a =>
    induction y using OnePoint.rec with
    | infty =>
      obtain ⟨c, rfl⟩ := ne_infty_iff_exists.1 hyz.symm
      convert existsUnique_isCircle_coe (fun h => hxz (congrArg _ h)) hxy hyz.symm using 3
      tauto
    | coe b => exact existsUnique_isCircle_coe (fun h => hxy (congrArg _ h)) hxz hyz

/-- A point is not a circle. -/
theorem not_isCircle_singleton (x : OnePoint ℂ) : ¬ IsCircle {x} := by
  rintro (⟨c, r, hr, h⟩ | ⟨a, b, hab, h⟩)
  · have h₁ : ((c + r : ℂ) : OnePoint ℂ) ∈ ({x} : Set (OnePoint ℂ)) := by
      rw [h]; exact mem_image_of_mem _ (by simp [hr.le])
    have h₂ : ((c - r : ℂ) : OnePoint ℂ) ∈ ({x} : Set (OnePoint ℂ)) := by
      rw [h]; exact mem_image_of_mem _ (by simp [hr.le])
    have h₃ : (r : ℂ) = 0 := by linear_combination coe_injective (h₁.trans h₂.symm) / 2
    exact hr.ne' (by exact_mod_cast h₃)
  · have h₁ : (a : OnePoint ℂ) ∈ ({x} : Set (OnePoint ℂ)) := by
      rw [h]; exact Or.inr (mem_image_of_mem _ (left_mem_affineSpan_pair _ _ _))
    have h₂ : (∞ : OnePoint ℂ) ∈ ({x} : Set (OnePoint ℂ)) := by
      rw [h]; exact Or.inl rfl
    exact coe_ne_infty a (h₁.trans h₂.symm)

/-! ### Circle domains -/

/-- The whole sphere is a circle domain: it has no boundary. -/
theorem isCircleDomain_univ : IsCircleDomain univ := by
  refine ⟨isOpen_univ, ?_, by simp⟩
  have : ConnectedSpace (OnePoint ℂ) := inferInstance
  exact isConnected_univ

private theorem isPreconnected_annulus (c : ℂ) (r R : ℝ) (hr : 0 ≤ r) :
    IsPreconnected (ball c R \ closedBall c r) := by
  have h : ball c R \ closedBall c r =
      (fun p : ℝ × ℝ => c + p.1 * Complex.exp (p.2 * Complex.I)) '' (Ioo r R ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨(‖z - c‖, Complex.arg (z - c)), ⟨⟨?_, ?_⟩, trivial⟩, ?_⟩
      · simpa [dist_eq_norm] using h₂
      · simpa [dist_eq_norm] using h₁
      · simp [Complex.norm_mul_exp_arg_mul_I]
    · rintro ⟨⟨ρ, θ⟩, ⟨⟨h₁, h₂⟩, -⟩, rfl⟩
      have h₀ : |ρ| = ρ := abs_of_nonneg (hr.trans h₁.le)
      simp only [mem_sdiff, mem_ball, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one, h₀]
      exact ⟨h₂, not_le.2 h₁⟩
  rw [h]
  exact (((convex_Ioo r R).isPreconnected).prod isPreconnected_univ).image _ (by fun_prop)

private theorem isConnected_diff {U : Set (OnePoint ℂ)} (hU : IsOpen U) (h : IsConnected U) {c : ℂ}
    {r : ℝ} (hr : 0 ≤ r) (hD : (↑) '' closedBall c r ⊆ U) :
    IsConnected (U \ (↑) '' closedBall c r) := by
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall c r).exists_cthickening_subset_open
    (hU.preimage continuous_coe) (image_subset_iff.1 hD)
  rw [cthickening_closedBall hδ.le hr] at hδU
  set D : Set (OnePoint ℂ) := (↑) '' closedBall c r with hD'
  set B : Set (OnePoint ℂ) := (↑) '' ball c (δ + r) with hB'
  have hDc : IsClosed D := isClosed_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall c r⟩
  have hB : IsOpen B := isOpen_image_coe.2 isOpen_ball
  have hDB : D ⊆ B := image_mono (closedBall_subset_ball (by linarith))
  have hBU : B ⊆ U := image_subset_iff.2 (ball_subset_closedBall.trans hδU)
  have hA : IsPreconnected (B \ D) := by
    rw [hD', hB', ← image_sdiff coe_injective]
    exact (isPreconnected_annulus c r _ hr).image _ continuous_coe.continuousOn
  have hcD : (c : OnePoint ℂ) ∈ D := mem_image_of_mem _ (mem_closedBall_self hr)
  have key {u v : Set (OnePoint ℂ)} (hu : IsOpen u) (hv : IsOpen v) (huv : U \ D ⊆ u ∪ v)
      (hd : (U \ D) ∩ (u ∩ v) = ∅) (hAu : B \ D ⊆ u) : U \ D ⊆ u := by
    have hd' {x} (h₁ : x ∈ U \ D) (h₂ : x ∈ u) (h₃ : x ∈ v) : False :=
      (eq_empty_iff_forall_notMem.1 hd) x ⟨h₁, h₂, h₃⟩
    have hU' : U ⊆ u ∩ (U \ D) ∪ B ∪ v ∩ (U \ D) := by
      intro x hx
      by_cases hxD : x ∈ D
      · exact Or.inl (Or.inr (hDB hxD))
      · rcases huv ⟨hx, hxD⟩ with h₁ | h₁
        · exact Or.inl (Or.inl ⟨h₁, hx, hxD⟩)
        · exact Or.inr ⟨h₁, hx, hxD⟩
    have hd'' : U ∩ ((u ∩ (U \ D) ∪ B) ∩ (v ∩ (U \ D))) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 ?_
      rintro x ⟨-, h₁ | h₁, h₂⟩
      · exact hd' h₁.2 h₁.1 h₂.1
      · exact hd' h₂.2 (hAu ⟨h₁, h₂.2.2⟩) h₂.1
    intro x hx
    rcases isPreconnected_iff_subset_of_disjoint.1 h.isPreconnected _ _
      ((hu.inter (hU.sdiff hDc)).union hB) (hv.inter (hU.sdiff hDc)) hU' hd'' with h' | h'
    · exact (h' hx.1).elim And.left fun h₁ => hAu ⟨h₁, hx.2⟩
    · exact absurd hcD (h' (hD hcD)).2.2
  refine ⟨⟨((c + (δ / 2 + r : ℝ) : ℂ) : OnePoint ℂ), hBU ?_, ?_⟩, ?_⟩
  · refine mem_image_of_mem _ ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith
  · rw [hD', coe_injective.mem_set_image, mem_closedBall, dist_eq_norm, add_sub_cancel_left,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  · refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv huv hd => ?_
    have hAS : B \ D ⊆ U \ D := sdiff_subset_sdiff_left hBU
    rcases isPreconnected_iff_subset_of_disjoint.1 hA u v hu hv (hAS.trans huv)
      (subset_eq_empty (inter_subset_inter_left _ hAS) hd) with h' | h'
    · exact Or.inl (key hu hv huv hd h')
    · exact Or.inr (key hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) h')

private theorem frontier_diff {X : Type*} [TopologicalSpace X] {U D : Set X} (hU : IsOpen U)
    (hD : IsClosed D) (h : D ⊆ U) : frontier (U \ D) = frontier U ∪ frontier D := by
  have hc : closure (U \ D) = closure U \ interior D := by
    ext x
    rw [mem_sdiff, ← mem_compl_iff, ← closure_compl]
    refine ⟨fun hx => ⟨closure_mono sdiff_subset hx, closure_mono (fun _ hy => hy.2) hx⟩,
      fun ⟨h₁, h₂⟩ => ?_⟩
    by_cases hx : x ∈ D
    · exact hU.inter_closure ⟨h hx, h₂⟩
    · rw [sdiff_eq, inter_comm]
      exact hD.isOpen_compl.inter_closure ⟨hx, h₁⟩
  rw [frontier, (hU.sdiff hD).interior_eq, frontier, hU.interior_eq, hD.frontier_eq, hc]
  ext x
  have h₁ := @h x
  have h₂ := @interior_subset _ _ D x
  have h₃ := @subset_closure _ _ U x
  simp only [mem_sdiff, mem_union]
  tauto

private theorem connectedComponentIn_union {X : Type*} [TopologicalSpace X] {F G : Set X}
    (hF : IsClosed F) (hG : IsClosed G) (h : Disjoint F G) {x : X} (hx : x ∈ F) :
    connectedComponentIn (F ∪ G) x = connectedComponentIn F x := by
  refine Subset.antisymm ?_ (connectedComponentIn_mono x subset_union_left)
  have hx' : x ∈ connectedComponentIn (F ∪ G) x := mem_connectedComponentIn (Or.inl hx)
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn hx' ?_
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn F G hF
    hG (connectedComponentIn_subset _ x) (by rw [h.inter_eq, inter_empty]) with h' | h'
  · exact h'
  · exact absurd (h' hx') (disjoint_left.1 h hx)

/-- A closed round disc, or a point when `r = 0`, can be removed from a circle domain.  So the
complement of finitely many disjoint closed discs is a circle domain. -/
theorem isCircleDomain_diff_closedBall {U : Set (OnePoint ℂ)} (h : IsCircleDomain U) {c : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hD : (↑) '' closedBall c r ⊆ U) : IsCircleDomain (U \ (↑) '' closedBall c r) := by
  obtain ⟨hU, hc, hf⟩ := h
  have hDc : IsClosed ((↑) '' closedBall c r : Set (OnePoint ℂ)) :=
    isClosed_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall c r⟩
  have hS : frontier ((↑) '' closedBall c r : Set (OnePoint ℂ)) = (↑) '' sphere c r := by
    have h : (↑) ⁻¹' frontier ((↑) '' closedBall c r : Set (OnePoint ℂ)) = sphere c r := by
      rw [isOpenMap_coe.preimage_frontier_eq_frontier_preimage continuous_coe,
        coe_injective.preimage_image, frontier_closedBall']
    rw [← h, image_preimage_eq_of_subset]
    exact hDc.frontier_subset.trans (image_subset_range _ _)
  have hd : Disjoint (frontier U) ((↑) '' sphere c r) := by
    refine disjoint_left.2 fun x h₁ h₂ => ?_
    rw [hU.frontier_eq] at h₁
    exact h₁.2 (hD (image_mono sphere_subset_closedBall h₂))
  have hSc : IsClosed ((↑) '' sphere c r : Set (OnePoint ℂ)) := hS ▸ isClosed_frontier
  refine ⟨hU.sdiff hDc, isConnected_diff hU hc hr hD, ?_⟩
  rw [frontier_diff hU hDc hD, hS]
  rintro x (hx | hx)
  · rw [connectedComponentIn_union isClosed_frontier hSc hd hx]
    exact hf x hx
  · rw [union_comm, connectedComponentIn_union hSc isClosed_frontier hd.symm hx,
      ((isPreconnected_sphere (by simp) c r).image _
        continuous_coe.continuousOn).connectedComponentIn hx]
    rcases hr.eq_or_lt with rfl | hr
    · right
      simp at hx ⊢
      exact hx.symm
    · exact Or.inl (Or.inl ⟨c, r, hr, rfl⟩)

private theorem infty_mem_closure {V : Set ℂ} (h : ∀ R : ℝ, ∃ z ∈ V, R < ‖z‖) :
    (∞ : OnePoint ℂ) ∈ closure ((↑) '' V) := by
  refine mem_closure_iff.2 fun o ho hi => ?_
  obtain ⟨R, hR⟩ := ((isOpen_iff_of_mem hi).1 ho).2.isBounded.subset_closedBall 0
  obtain ⟨z, hz, hzR⟩ := h R
  refine ⟨z, ?_, mem_image_of_mem _ hz⟩
  by_contra hzo
  exact absurd (mem_closedBall_zero_iff.1 (hR hzo)) (not_le.2 hzR)

/-- The upper half-plane is a circle domain, bounded by the real line with the point at infinity. -/
theorem isCircleDomain_upperHalfPlane : IsCircleDomain ((↑) '' {z : ℂ | 0 < z.im}) := by
  have hf : frontier ((↑) '' {z : ℂ | 0 < z.im} : Set (OnePoint ℂ)) =
      insert ∞ ((↑) '' {z : ℂ | z.im = 0}) := by
    ext x
    induction x using OnePoint.rec with
    | infty =>
      refine iff_of_true ⟨infty_mem_closure fun R => ⟨(|R| + 1 : ℝ) * Complex.I, ?_, ?_⟩, ?_⟩
        (Or.inl rfl)
      · rw [mem_ofPred_eq, Complex.im_ofReal_mul, Complex.I_im]
        positivity
      · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
        linarith [le_abs_self R]
      · exact fun h => infty_notMem_image_coe (interior_subset h)
    | coe z =>
      rw [← mem_preimage, isOpenMap_coe.preimage_frontier_eq_frontier_preimage continuous_coe,
        coe_injective.preimage_image, Complex.frontier_setOfPred_lt_im]
      simp [coe_injective.mem_set_image]
  have hl : {z : ℂ | z.im = 0} = (line[ℝ, (0 : ℂ), 1] : Set ℂ) := by
    ext z
    rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · intro h
      exact ⟨z.re, by simp [AffineMap.lineMap_apply, Complex.ext_iff, h.symm]⟩
    · rintro ⟨t, rfl⟩
      simp [AffineMap.lineMap_apply]
  have hc : IsPreconnected (insert ∞ ((↑) '' {z : ℂ | z.im = 0}) : Set (OnePoint ℂ)) := by
    refine IsPreconnected.subset_closure (s := (↑) '' {z : ℂ | z.im = 0}) ?_ (subset_insert _ _)
      (insert_subset ?_ subset_closure)
    · rw [hl]
      exact (line[ℝ, (0 : ℂ), 1].convex).isPreconnected.image _ continuous_coe.continuousOn
    · refine infty_mem_closure fun R => ⟨(|R| + 1 : ℝ), by simp, ?_⟩
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [le_abs_self R]
  refine ⟨isOpen_image_coe.2 (isOpen_lt continuous_const Complex.continuous_im),
    ⟨⟨_, mem_image_of_mem _ (by simp : Complex.I ∈ _)⟩,
      (convex_halfSpace_im_gt 0).isPreconnected.image _ continuous_coe.continuousOn⟩, ?_⟩
  intro x hx
  rw [hf] at hx ⊢
  rw [hc.connectedComponentIn hx, hl]
  exact Or.inl (Or.inr ⟨0, 1, zero_ne_one, rfl⟩)

/-- The complement of a segment is not a circle domain. -/
theorem not_isCircleDomain_compl_segment :
    ¬ IsCircleDomain ((↑) '' segment ℝ (0 : ℂ) 1)ᶜ := by
  set S : Set (OnePoint ℂ) := (↑) '' segment ℝ (0 : ℂ) 1 with hS
  rintro ⟨-, -, h⟩
  have hf : frontier Sᶜ = S := by
    have hs : IsCompact (segment ℝ (0 : ℂ) 1) := by
      rw [segment_eq_image_lineMap]
      exact isCompact_Icc.image (by fun_prop)
    have hi : interior (segment ℝ (0 : ℂ) 1) = ∅ := by
      refine subset_eq_empty (interior_mono (?_ : _ ⊆ Complex.im ⁻¹' {0})) ?_
      · rintro _ ⟨a, b, -, -, -, rfl⟩
        simp
      · rw [Complex.interior_preimage_im, interior_singleton, preimage_empty]
    have hp : (↑) ⁻¹' frontier S = segment ℝ (0 : ℂ) 1 := by
      rw [isOpenMap_coe.preimage_frontier_eq_frontier_preimage continuous_coe,
        coe_injective.preimage_image, hs.isClosed.frontier_eq, hi, sdiff_empty]
    rw [frontier_compl, ← image_preimage_eq_of_subset (s := frontier S), hp]
    exact (isClosed_image_coe.2 ⟨hs.isClosed, hs⟩).frontier_subset.trans (image_subset_range _ _)
  have h₀ : ((0 : ℂ) : OnePoint ℂ) ∈ S := mem_image_of_mem _ (left_mem_segment _ _ _)
  have h₁ : ((1 : ℂ) : OnePoint ℂ) ∈ S := mem_image_of_mem _ (right_mem_segment _ _ _)
  have h₂ : ((1 / 2 : ℂ) : OnePoint ℂ) ∈ S :=
    mem_image_of_mem _ ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp⟩
  have hc : IsPreconnected S :=
    (convex_segment _ _).isPreconnected.image _ continuous_coe.continuousOn
  specialize h (0 : ℂ)
  rw [hf, hc.connectedComponentIn h₀] at h
  rcases h h₀ with (⟨c, r, hr, h⟩ | ⟨a, b, -, h⟩) | h
  · rw [h, coe_injective.mem_set_image, mem_sphere, Complex.dist_eq] at h₀ h₁ h₂
    have e₀ := congrArg (· ^ 2) h₀
    have e₁ := congrArg (· ^ 2) h₁
    have e₂ := congrArg (· ^ 2) h₂
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im] at e₀ e₁ e₂
    norm_num at e₀ e₁ e₂
    nlinarith
  · exact infty_notMem_image_coe (hS ▸ h.symm ▸ mem_insert _ _)
  · rw [h] at h₁
    exact one_ne_zero (coe_injective h₁)

/-- The union of two disjoint discs is not a circle domain. -/
theorem not_isCircleDomain_two_discs :
    ¬ IsCircleDomain ((↑) '' (ball (0 : ℂ) 1 ∪ ball 2 1)) := by
  rintro ⟨-, ⟨-, h⟩, -⟩
  have hd : Disjoint (ball (0 : ℂ) 1) (ball 2 1) := ball_disjoint_ball (by norm_num)
  rcases isPreconnected_iff_subset_of_disjoint.1 h (OnePoint.some '' ball 0 1)
    (OnePoint.some '' ball 2 1) (isOpen_image_coe.2 isOpen_ball) (isOpen_image_coe.2 isOpen_ball)
    (image_union _ _ _).subset
    (by rw [← image_inter coe_injective, hd.inter_eq, image_empty, inter_empty]) with h | h
  · have h₁ := coe_injective.mem_set_image.1
      (h (mem_image_of_mem _ (Or.inr (mem_ball_self one_pos))))
    norm_num at h₁
  · have h₁ := coe_injective.mem_set_image.1
      (h (mem_image_of_mem _ (Or.inl (mem_ball_self one_pos))))
    norm_num at h₁

end Published2.CircleDomain.Tests
