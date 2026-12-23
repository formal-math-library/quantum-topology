/-
Rigidity of a homeomorphism of cusped manifolds, with its action at the parabolic points.
-/
import Canon.Hyperbolic.BlochInvariant.Proofs.Orientation
import Canon.Hyperbolic.BlochInvariant.Proofs.Rigidity
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Existence
import Canon.Lemmas.Hyperbolic.GlideReflection
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Hyperbolic.IdealMoebius

/-!
# Rigidity of a homeomorphism with its limits at the cusps

An orientation-preserving homeomorphism of oriented hyperbolic 3-manifolds of finite volume has a
lift to hyperbolic space that intertwines the two groups as one Möbius transformation does, and
this lift tends at every parabolic fixed point to the image of the point under that transformation.

## Main results

* `SpineCalculus.interiorHomeomorph`: a homeomorphism of manifolds with boundary, on the interiors.
* `SpineCalculus.tendsto_idealNhds_of_equivariant`: a homeomorphism of hyperbolic space commuting
  with the group fixes the parabolic fixed points as limits.
* `SpineCalculus.exists_lift_tendsto`: the lift with its limits.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold MatrixGroups OnePoint

namespace SpineCalculus

open Hyperbolic Hyperbolic.CompleteStructure

/-- A homeomorphism of manifolds with boundary carries the interior onto the interior. -/
theorem image_interior_eq {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace 3) M'] (f : M ≃ₜ M') :
    f '' (𝓡∂ 3).interior M = (𝓡∂ 3).interior M' := by
  rw [← TopManifold.other_manifoldInterior_eq_modelInterior,
    ← TopManifold.other_manifoldInterior_eq_modelInterior, Canon.image_manifoldInterior]

/-- A homeomorphism of manifolds with boundary, restricted to the interiors. -/
def interiorHomeomorph {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace 3) M'] (f : M ≃ₜ M') :
    ↥((𝓡∂ 3).interior M) ≃ₜ ↥((𝓡∂ 3).interior M') :=
  (f.image _).trans (Homeomorph.setCongr (image_interior_eq f))

/-- The restriction to the interiors is the homeomorphism. -/
@[simp]
theorem coe_interiorHomeomorph {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace 3) M'] (f : M ≃ₜ M') (p : ↥((𝓡∂ 3).interior M)) :
    (interiorHomeomorph f p : M') = f p :=
  rfl

open HalfSpaceAux in
/-- A horoball that misses the horoball of height one about infinity lies below height one, and
its points differ horizontally by at most one. -/
theorem horoball_bounds_of_disjoint (g : SL(2, ℂ))
    (hg : ∀ q : UpperHalfSpace, 1 < q.t → (g • q).t ≤ 1) {x y : UpperHalfSpace}
    (hx : x ∈ horoball g) (hy : y ∈ horoball g) : x.t ≤ 1 ∧ dist x.z y.z ≤ 1 := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  refine ⟨hg p hp, ?_⟩
  have hdet := det_entries g
  set c := g 1 0
  set d := g 1 1
  -- the lower left entry is at least one
  have hc : c ≠ 0 := by
    intro hc
    rcases eq_or_ne d 0 with hd | hd
    · simp [c, d, hc, hd] at hdet
    have hn : 0 < Complex.normSq d := Complex.normSq_pos.2 hd
    set s := Complex.normSq d + 1 with hs
    have h := hg (UpperHalfSpace.mk 0 s (by linarith)) (by simp [hs, hn])
    rw [UpperHalfSpace.smul_t] at h
    simp only [UpperHalfSpace.mk_t, UpperHalfSpace.denom] at h
    rw [show g 1 0 = 0 from hc] at h
    simp only [zero_mul, map_zero, add_zero, zero_add] at h
    rw [div_le_one hn] at h
    linarith
  have hn : 0 < Complex.normSq c := Complex.normSq_pos.2 hc
  have hc1 : 1 ≤ ‖c‖ := by
    suffices 1 ≤ Complex.normSq c by
      rw [Complex.normSq_eq_norm_sq] at this
      nlinarith [norm_nonneg c]
    by_contra hlt
    push Not at hlt
    set s := ((Complex.normSq c)⁻¹ + 1) / 2 with hs
    have h1 : 1 < (Complex.normSq c)⁻¹ := (one_lt_inv₀ hn).2 hlt
    have hs1 : 1 < s := by rw [hs]; linarith
    have h := hg (UpperHalfSpace.mk (-d / c) s (by linarith)) (by simpa using hs1)
    rw [UpperHalfSpace.smul_t] at h
    simp only [UpperHalfSpace.mk_t, UpperHalfSpace.mk_z, UpperHalfSpace.denom] at h
    rw [show g 1 0 * (-d / c) + g 1 1 = 0 by
        show c * (-d / c) + d = 0
        rw [mul_div_cancel₀ _ hc]; ring, map_zero, zero_add, div_le_one (by positivity)] at h
    have h2 : Complex.normSq c * s < 1 := by
      rw [hs]
      field_simp
      linarith
    nlinarith
  -- every point is close to the centre
  have key : ∀ r : UpperHalfSpace, 1 < r.t → dist (g • r).z (g 0 0 / c) ≤ 1 / 2 := by
    intro r hr
    set w := c * r.z + d
    set den : ℝ := Complex.normSq w + Complex.normSq c * r.t ^ 2
    have hden : 0 < den := den_pos hdet r.z r.t_pos
    have he : (g • r).z - g 0 0 / c = -(starRingEnd ℂ) w / (c * (den : ℂ)) := by
      rw [UpperHalfSpace.smul_z]
      have hd' : (den : ℂ) ≠ 0 := by exact_mod_cast hden.ne'
      show _ / (den : ℂ) - _ = _
      rw [div_sub_div _ _ hd' hc, mul_comm c (den : ℂ)]
      congr 1
      have hden' : (den : ℂ) =
          w * (starRingEnd ℂ) w + c * (starRingEnd ℂ) c * (r.t : ℂ) ^ 2 := by
        simp [den, Complex.normSq_eq_conj_mul_self]
        ring
      rw [hden']
      show ((g 0 0 * r.z + g 0 1) * (starRingEnd ℂ) w + g 0 0 * (starRingEnd ℂ) c * _) * c - _ = _
      linear_combination (-(starRingEnd ℂ) w) * hdet
    rw [dist_eq_norm, he, norm_div, norm_neg, Complex.norm_conj, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hden, div_le_iff₀ (mul_pos (norm_pos_iff.2 hc) hden)]
    have h2 : 2 * ‖w‖ * (‖c‖ * r.t) ≤ den := by
      simp only [den, Complex.normSq_eq_norm_sq]
      nlinarith [sq_nonneg (‖w‖ - ‖c‖ * r.t)]
    have h3 : ‖w‖ ≤ ‖w‖ * (‖c‖ * ‖c‖ * r.t) :=
      le_mul_of_one_le_right (norm_nonneg _) (by nlinarith [norm_nonneg c, hr, hc1])
    have h4 : 2 * ‖w‖ * (‖c‖ * r.t) * ‖c‖ ≤ den * ‖c‖ :=
      mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    nlinarith
  calc dist (g • p).z (g • q).z
      ≤ dist (g • p).z (g 0 0 / c) + dist (g • q).z (g 0 0 / c) := dist_triangle_right _ _ _
    _ ≤ 1 / 2 + 1 / 2 := add_le_add (key p hp) (key q hq)
    _ = 1 := by norm_num

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- A point lies above a height at a cusp exactly when its height in the coordinate there is
greater. -/
theorem mem_above_iff (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (T : ℝ) (p : S.Cusp)
    (x : UpperHalfSpace) : x ∈ h.above hΓ T p ↔ T < ((h.coord hΓ p)⁻¹ • x).t := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    rwa [inv_smul_smul]
  · exact fun hx => ⟨_, hx, smul_inv_smul _ _⟩

/-- For a homeomorphism commuting with the group there is one height above which every horoball
goes into the horoball of height one at the same point. -/
theorem exists_forall_mapsTo_above (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (G : UpperHalfSpace ≃ₜ UpperHalfSpace) (hG : ∀ γ ∈ S.Γ, ∀ x, G (γ x) = γ (G x)) :
    ∃ T, 1 ≤ T ∧ ∀ p, MapsTo G (h.above hΓ T p) (h.above hΓ 1 p) := by
  let _ := cuspAction hΓ
  have h1 : moebius (1 : SL(2, ℂ)) ∈ S.Γ := by rw [map_one]; exact S.Γ.one_mem
  let c : Fin k → S.Cusp := fun i => ⟨_, h.isParabolicFixedPoint_centre hΓ h1 i⟩
  have hc : ∀ i, (c i).1 = moebiusAtInfinity (g i) ∞ := fun i =>
    congrArg (fun A => moebiusAtInfinity A ∞) (one_mul (g i))
  have hex : ∀ i, ∃ T, MapsTo G (h.above hΓ T (c i)) (h.above hΓ 1 (c i)) := by
    intro i
    obtain ⟨B, hB, hmap⟩ := h.exists_mapsTo_horoball hΓ G hG (c i) (h.coord_infty hΓ (c i))
    obtain ⟨r, -, hr⟩ := exists_horoball_eq_of_infty_eq (hB.trans (h.coord_infty hΓ (c i)).symm)
    exact ⟨r, fun x hx => hmap (hr.symm ▸ hx)⟩
  choose T hT using hex
  refine ⟨1 + ∑ i, max (T i) 0, le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    le_max_right _ _), fun p x hx => ?_⟩
  obtain ⟨A, i, hA, hp⟩ := h.exists_centre_eq hΓ p.2
  set γ : S.Γ := ⟨moebius A, hA⟩
  have hγ : γ • c i = p := Subtype.ext <| by
    show moebiusAtInfinity ((lift hΓ).toFun γ) (c i).1 = p.1
    rw [SiteCells.moebiusAtInfinity_eq_of_moebius_eq (A' := A) (moebius_lift hΓ γ), hc,
      ← moebiusAtInfinity_mul, hp]
  rw [← hγ] at hx ⊢
  rw [← smul_inv_smul γ x, h.smul_mem_above] at hx
  have hle : T i ≤ 1 + ∑ j, max (T j) 0 :=
    ((le_max_left _ _).trans (Finset.single_le_sum (f := fun j => max (T j) 0)
      (fun j _ => le_max_right _ _) (Finset.mem_univ i))).trans (le_add_of_nonneg_left zero_le_one)
  have hx' : γ⁻¹ • x ∈ h.above hΓ (T i) (c i) := by
    rw [mem_above_iff] at hx ⊢
    exact hle.trans_lt hx
  have := (h.smul_mem_above hΓ 1 γ (c i) _).2 (hT i hx')
  rwa [show γ • G (γ⁻¹ • x) = G x from
    (hG γ.1 γ.2 _).symm.trans (congrArg G (smul_inv_smul γ x))] at this

/-- Outside the horoballs above a height a map commuting with the group moves points a bounded
distance. -/
theorem exists_dist_le_or_mem_above (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (G : UpperHalfSpace ≃ₜ UpperHalfSpace) (hG : ∀ γ ∈ S.Γ, ∀ x, G (γ x) = γ (G x)) {T : ℝ}
    (hT : 0 < T) : ∃ C, ∀ x, dist x (G x) ≤ C ∨ ∃ p, x ∈ h.above hΓ T p := by
  obtain ⟨K, hK, hcov⟩ := h.exists_cover
  obtain ⟨K', hK', hcov'⟩ := S.exists_isCompact_forall_exists_mem_mul_dilationMatrix
    h.linearIndependent h.shift_meridian h.shift_longitude hK hcov (fun _ => T) fun _ => hT
  obtain ⟨C, hC⟩ := hK'.exists_bound_of_continuousOn (f := fun x => dist x (G x))
    (continuous_id.dist G.continuous).continuousOn
  refine ⟨C, fun x => ?_⟩
  obtain ⟨γ, hγ, hmem | hmem⟩ := hcov' x
  · refine .inl ?_
    have := hC _ hmem
    rw [hG γ hγ, γ.dist_eq, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
    rw [horoball_mul_dilationMatrix] at hj
    obtain ⟨u, hu, hue⟩ := hj
    obtain ⟨A, hA⟩ := MonoidHom.mem_range.1 (hΓ (S.Γ.inv_mem hγ))
    have hAΓ : moebius A ∈ S.Γ := hA ▸ S.Γ.inv_mem hγ
    refine .inr ⟨⟨_, h.isParabolicFixedPoint_centre hΓ hAΓ j⟩, ?_⟩
    rw [h.above_eq hΓ T (i := j) hAΓ rfl]
    refine ⟨u, hu, ?_⟩
    show (A * g j) • u = x
    rw [mul_smul, show g j • u = γ x from hue]
    show moebius A (γ x) = x
    rw [hA]
    exact γ.symm_apply_apply x

/-- In the coordinate at a parabolic fixed point, a homeomorphism commuting with the group tends to
infinity at infinity. -/
theorem tendsto_coord_idealNhds_infty (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (G : UpperHalfSpace ≃ₜ UpperHalfSpace) (hG : ∀ γ ∈ S.Γ, ∀ x, G (γ x) = γ (G x))
    (p : S.Cusp) :
    Tendsto (fun x => (h.coord hΓ p)⁻¹ • G (h.coord hΓ p • x)) (idealNhds ∞) (idealNhds ∞) := by
  set B := h.coord hΓ p
  have h0 : Tendsto (fun x : UpperHalfSpace => ‖(x.z, x.t)‖) (idealNhds ∞) atTop :=
    tendsto_norm_cocompact_atTop.comp (tendsto_idealNhds_infty_iff.1 tendsto_id)
  rw [tendsto_idealNhds_infty_iff, ← Metric.cobounded_eq_cocompact,
    ← tendsto_norm_atTop_iff_cobounded, tendsto_atTop]
  intro R
  set R' := max R 1
  have hR' : 0 < R' := one_pos.trans_le (le_max_right _ _)
  obtain ⟨T₀, hT₀, hmap⟩ := exists_forall_mapsTo_above hΓ h G hG
  obtain ⟨B', hB', hmap'⟩ := h.exists_mapsTo_horoball hΓ G hG p
    (A := B * dilationMatrix R' hR')
    ((moebiusAtInfinity_mul_dilationMatrix _ _ _).trans (h.coord_infty hΓ p))
  obtain ⟨r, -, hr⟩ := exists_horoball_eq_of_infty_eq (hB'.trans (h.coord_infty hΓ p).symm)
  set T := max T₀ r
  have hT : 1 ≤ T := hT₀.trans (le_max_left _ _)
  obtain ⟨C, hC⟩ := exists_dist_le_or_mem_above hΓ h G hG (T := T) (one_pos.trans_le hT)
  filter_upwards [h0.eventually_gt_atTop (max (R' * Real.exp C) (R' + 1))] with x hx
  set y := B⁻¹ • G (B • x) with hy
  refine (le_max_left R 1).trans ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨hyz, hyt⟩ : ‖y.z‖ < R' ∧ |y.t| < R' := by
    rwa [Prod.norm_def, max_lt_iff, Real.norm_eq_abs] at hlt
  replace hyt : y.t < R' := (le_abs_self _).trans_lt hyt
  rcases hC (B • x) with hd | ⟨q, hq⟩
  · have hd' : dist x y ≤ C := by
      rw [hy, ← (moebius B).dist_eq]
      show dist (B • x) (B • B⁻¹ • G (B • x)) ≤ C
      rwa [smul_inv_smul]
    have hE : Real.exp (dist x y) ≤ Real.exp C := Real.exp_le_exp.2 hd'
    have h1 : x.t ≤ R' * Real.exp C := (UpperHalfSpace.t_le_mul_exp_dist x y).trans
      (mul_le_mul hyt.le hE (Real.exp_nonneg _) hR'.le)
    have h2 : dist x.z y.z ≤ R' * (Real.exp C - 1) :=
      (Hyperbolic.dist_z_le x y).trans (mul_le_mul hyt.le (by linarith)
        (by linarith [Real.add_one_le_exp (dist x y), dist_nonneg (x := x) (y := y)]) hR'.le)
    have h3 : ‖x.z‖ ≤ R' * Real.exp C := by
      have := norm_le_norm_add_norm_sub' x.z y.z
      rw [← dist_eq_norm] at this
      nlinarith
    have h4 : ‖(x.z, x.t)‖ ≤ R' * Real.exp C := by
      rw [Prod.norm_def, Real.norm_eq_abs, abs_of_pos x.t_pos]
      exact max_le h3 h1
    linarith [le_max_left (R' * Real.exp C) (R' + 1)]
  · rcases eq_or_ne q p with rfl | hqp
    · rw [mem_above_iff, inv_smul_smul] at hq
      have hmem : G (B • x) ∈ horoball (B * dilationMatrix R' hR') :=
        hmap' (hr.symm ▸ ⟨x, (le_max_right T₀ r).trans_lt hq, rfl⟩)
      rw [horoball_mul_dilationMatrix] at hmem
      obtain ⟨u, hu, hue⟩ := hmem
      have hyu : y = u := by rw [hy, ← hue, inv_smul_smul]
      rw [hyu] at hyt
      exact absurd hyt (not_lt.2 hu.le)
    · have hB : ∀ {z : UpperHalfSpace}, z ∈ h.above hΓ 1 q → B⁻¹ • z ∈
          horoball (B⁻¹ * h.coord hΓ q) := by
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨u, hu, mul_smul _ _ _⟩
      have hdisj : ∀ u : UpperHalfSpace, 1 < u.t → ((B⁻¹ * h.coord hΓ q) • u).t ≤ 1 := by
        intro u hu
        by_contra hgt
        push Not at hgt
        rw [mul_smul, ← mem_above_iff] at hgt
        exact hqp (h.eq_of_mem_above hΓ le_rfl le_rfl ⟨u, hu, rfl⟩ hgt)
      have hq₀ : B • x ∈ h.above hΓ T₀ q :=
        (mem_above_iff hΓ h _ _ _).2 ((le_max_left _ _).trans_lt
          ((mem_above_iff hΓ h _ _ _).1 hq))
      have hx1 := hB ((mem_above_iff hΓ h 1 q _).2
        (hT.trans_lt ((mem_above_iff hΓ h _ _ _).1 hq)))
      rw [inv_smul_smul] at hx1
      obtain ⟨hxt, hxy⟩ := horoball_bounds_of_disjoint _ hdisj hx1 (hB (hmap q hq₀))
      have h4 : ‖(x.z, x.t)‖ ≤ R' + 1 := by
        rw [Prod.norm_def, Real.norm_eq_abs, abs_of_pos x.t_pos]
        refine max_le ?_ (hxt.trans (by linarith))
        have := norm_le_norm_add_norm_sub' x.z y.z
        rw [← dist_eq_norm] at this
        linarith
      linarith [le_max_right (R' * Real.exp C) (R' + 1)]

/-- **A homeomorphism commuting with the group fixes the parabolic fixed points as limits.** -/
theorem tendsto_idealNhds_of_equivariant (hΓ : S.IsOriented) (hvol : S.volume < ⊤)
    (G : UpperHalfSpace ≃ₜ UpperHalfSpace) (hG : ∀ γ ∈ S.Γ, ∀ x, G (γ x) = γ (G x))
    {ξ : OnePoint ℂ} (hξ : IsParabolicFixedPoint S.Γ ξ) :
    Tendsto G (idealNhds ξ) (idealNhds ξ) := by
  obtain ⟨k, m, l, g, a, b, h⟩ := exists_isCuspCoordinates hΓ hvol
  set B := h.coord hΓ ⟨ξ, hξ⟩
  have hB : moebiusAtInfinity B ∞ = ξ := h.coord_infty hΓ _
  have h1 : Tendsto (fun x : UpperHalfSpace => B⁻¹ • x) (idealNhds ξ) (idealNhds ∞) := by
    have this : Tendsto (fun x : UpperHalfSpace => B⁻¹ • x) (idealNhds ξ)
        (idealNhds (moebiusAtInfinity B⁻¹ ξ)) := tendsto_smul_idealNhds B⁻¹ ξ
    rwa [show moebiusAtInfinity B⁻¹ ξ = ∞ by rw [← hB, moebiusAtInfinity_inv_apply]] at this
  have h2 : Tendsto (fun x : UpperHalfSpace => B • x) (idealNhds ∞) (idealNhds ξ) := by
    have this : Tendsto (fun x : UpperHalfSpace => B • x) (idealNhds ∞)
        (idealNhds (moebiusAtInfinity B ∞)) := tendsto_smul_idealNhds B ∞
    rwa [hB] at this
  refine ((h2.comp ((tendsto_coord_idealNhds_infty hΓ h G hG ⟨ξ, hξ⟩).comp h1))).congr fun x => ?_
  simp only [Function.comp_apply, B, smul_inv_smul]

/-- **Rigidity with the limits at the cusps.** An orientation-preserving homeomorphism of oriented
hyperbolic 3-manifolds of finite volume has a lift that intertwines the groups as a Möbius
transformation does and tends at each parabolic fixed point to its image under that
transformation. -/
theorem exists_lift_tendsto {Y : Type*} [TopologicalSpace Y] {S' : CompleteStructure Y}
    (hS : S.IsOriented) (hS' : S'.IsOriented) (hvol : S.volume < ⊤) (hvol' : S'.volume < ⊤)
    (h : X ≃ₜ Y) (hp : S.PreservesOrientation S' h) :
    ∃ (A : SL(2, ℂ)) (F : UpperHalfSpace ≃ₜ UpperHalfSpace),
      (∀ x, S'.proj (F x) = h (S.proj x)) ∧
      S'.Γ = S.Γ.map (MulAut.conj (moebius A)).toMonoidHom ∧
      (∀ γ ∈ S.Γ, ∀ x, F (γ x) = moebius A (γ ((moebius A).symm (F x)))) ∧
      ∀ ξ, IsParabolicFixedPoint S.Γ ξ →
        Tendsto F (idealNhds ξ) (idealNhds (moebiusAtInfinity A ξ)) := by
  obtain ⟨f, hf, hpos, -, -⟩ := hp
  obtain ⟨θ, F, hFf, hF⟩ := exists_mulEquiv_lift h f hf
  have hpos' : PreservesStandardOrientation (coordMap F) (range UpperHalfSpace.coordinates) := by
    refine preservesStandardOrientation_coordMap F.continuous F.injective fun p => ?_
    rw [show coordMap F = Function.extend UpperHalfSpace.coordinates
      (fun p => (f p).coordinates) id from by rw [coordMap]; congr 1; funext p; rw [hFf]]
    exact hpos p
  -- the volumes agree, both being structures on the target
  let T : CompleteStructure Y := { S with homeomorph := h.symm.trans S.homeomorph }
  obtain ⟨s, -, hs, hsf⟩ := S.exists_isFundamentalDomain_ne_top hvol
  obtain ⟨D, -, hD, hDf⟩ := S'.exists_isFundamentalDomain_ne_top hvol'
  obtain ⟨κ, hκ, ⟨C⟩⟩ := S.exists_cuspCover (isOrientableManifold_of_isOriented hS) hvol
  have hle := (S.volume_eq_hyperbolicMeasure hs).symm.trans
    ((T.volume_eq_of_isOrientableManifold S' (isOrientableManifold_of_isOriented hS')
      (show T.volume < ⊤ from hvol)).symm.trans (S'.volume_eq_hyperbolicMeasure hD))
  let F₀ := UpperHalfSpace.toOther.symm.toHomeomorph.trans
    (F.trans UpperHalfSpace.toOther.toHomeomorph)
  let θ₀ := (otherGroupEquiv S.Γ).symm.trans (θ.trans (otherGroupEquiv S'.Γ))
  have hF₀ : ∀ (γ : otherGroup S.Γ) p, F₀ (γ • p) = θ₀ γ • F₀ p := fun γ p => by
    obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective γ
    obtain ⟨x, rfl⟩ := UpperHalfSpace.toOther.surjective p
    simp [F₀, θ₀, otherGroupEquiv_smul, hF]
  obtain ⟨g₀, hg₀⟩ := C.exists_conj_of_equiv S.isUniformizingGroup S'.isUniformizingGroup
    hs hsf hD hle.le hDf θ₀ F₀ hF₀
  set φ := isometryGroupEquiv.symm g₀ with hφ
  have hθ : ∀ γ : S.Γ, (θ γ).1 = φ * γ.1 * φ⁻¹ := fun γ => isometryGroupEquiv.injective <| by
    rw [map_mul, map_mul, map_inv, hφ, MulEquiv.apply_symm_apply]
    have := hg₀ (otherGroupEquiv S.Γ γ)
    simp only [θ₀, MulEquiv.trans_apply, MulEquiv.symm_apply_apply] at this
    exact this
  have hconj : ∀ γ ∈ S.Γ, ∀ x, F (γ x) = φ (γ (φ.symm (F x))) := fun γ hγ x => by
    rw [hF ⟨γ, hγ⟩ x, hθ ⟨γ, hγ⟩]
    rfl
  obtain ⟨k, m, l, g, a, b, hc⟩ := exists_isCuspCoordinates hS hvol
  obtain ⟨Dat⟩ := exists_admissibleData hS hc
  obtain ⟨A, hA⟩ := hc.exists_moebius_eq hS Dat F φ hconj hpos'
  rw [hA] at hθ hconj
  refine ⟨A, F, fun x => by rw [hFf]; exact hf x, ?_, hconj, fun ξ hξ => ?_⟩
  · ext δ
    rw [Subgroup.mem_map]
    refine ⟨fun hδ => ?_, ?_⟩
    · obtain ⟨γ, hγ⟩ := θ.surjective ⟨δ, hδ⟩
      exact ⟨γ.1, γ.2, (hθ γ).symm.trans (congrArg Subtype.val hγ)⟩
    · rintro ⟨γ, hγ, rfl⟩
      exact (congrArg (· ∈ S'.Γ) (hθ ⟨γ, hγ⟩)).mp (θ ⟨γ, hγ⟩).2
  · let G := F.trans (moebius A).toHomeomorph.symm
    have hG : ∀ γ ∈ S.Γ, ∀ x, G (γ x) = γ (G x) := fun γ hγ x => by
      show (moebius A).symm (F (γ x)) = γ ((moebius A).symm (F x))
      rw [hconj γ hγ, IsometryEquiv.symm_apply_apply]
    refine ((tendsto_smul_idealNhds A ξ).comp
      (tendsto_idealNhds_of_equivariant hS hvol G hG hξ)).congr fun x => ?_
    exact (moebius A).apply_symm_apply (F x)

end SpineCalculus

end
