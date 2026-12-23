import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Profile
import Canon.Other.Proofs.Lemmas.Topology.EdgeLoop
import Mathlib.Analysis.Convex.Contractible

/-!
# Coordinate neighbourhoods on the surface of the rounded handlebody

Near every point the surface of the rounded standard handlebody is a graph over two of the three
coordinates: over the horizontal plane off the equator, over a vertical plane on the equator, the
vertical plane across the axis being needed where the equator meets the axis.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

/-- Space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {g : ℕ}

/-- The centre of a boundary circle on the axis. -/
def centre (g : ℕ) : Option (Fin g) → ℝ
  | none => 0
  | some i => 3 * ((i : ℕ) + 1)

/-- A point of the surface has squared height equal to the profile. -/
theorem sq_height (p : Surface g) : incl p 2 ^ 2 = profile g (incl p) :=
  (sub_eq_zero.1 (toFun_incl p)).symm

/-- The factors are non-negative on the surface. -/
theorem factor_incl_nonneg (p : Surface g) (k : Option (Fin g)) : 0 ≤ factor g k (incl p) :=
  factor_nonneg (sq_height p ▸ sq_nonneg _) k

/-- The profile vanishes on the boundary circles. -/
theorem profile_eq_zero {q : Space} {k : Option (Fin g)} (hk : factor g k q = 0) :
    profile g q = 0 := by
  refine le_antisymm (not_lt.1 fun h => ((profile_pos_iff.1 h) k).ne' hk)
    (profile_nonneg_of_factor_nonneg fun l => ?_)
  rcases eq_or_ne l k with rfl | h
  · exact hk.ge
  · exact (factor_pos_of_nonpos hk.le h.symm).le

/-- A point of the surface is on the equator exactly when it is on a boundary circle. -/
theorem height_eq_zero_iff (p : Surface g) :
    incl p 2 = 0 ↔ ∃ k, factor g k (incl p) = 0 := by
  refine ⟨fun h => ?_, fun ⟨k, hk⟩ => ?_⟩
  · by_contra hk
    have hpos := profile_pos_iff.2 fun k =>
      lt_of_le_of_ne (factor_incl_nonneg p k) fun e => hk ⟨k, e.symm⟩
    rw [← sq_height p, h] at hpos
    norm_num at hpos
  · simpa using (sq_height p).trans (profile_eq_zero hk)

/-- The derivative of the rounded profile along the vertical. -/
theorem fderiv_rounded_vertical (q : Space) :
    fderiv ℝ (rounded g) q (EuclideanSpace.single 2 1) = -(2 * q 2) := by
  have h1 : HasDerivAt (fun t : ℝ => q + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (2 : Fin 3) 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add q
  have h2 := (((contDiff_rounded g).differentiable (by simp))
    (q + (0 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).hasFDerivAt.comp_hasDerivAt 0 h1
  have h3 : HasDerivAt (fun t : ℝ => profile g q - (q 2 + t) ^ 2) (-(2 * q 2)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add (q 2)).pow 2).const_sub (profile g q)
  simp only [zero_smul, add_zero] at h2
  refine h2.unique (h3.congr_of_eventuallyEq (.of_forall fun t => ?_))
  simp only [Function.comp_apply, rounded]
  rw [profile_congr (q' := q) (by simp) (by simp)]
  simp

/-- On a boundary circle the derivative of the rounded profile along a horizontal coordinate is a
non-zero multiple of that coordinate measured from the centre. -/
theorem exists_fderiv_rounded_horizontal {q : Space} {k : Option (Fin g)} (hk : factor g k q = 0)
    (hz : q 2 = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ fderiv ℝ (rounded g) q (EuclideanSpace.single 0 1) = (q 0 - centre g k) * c ∧
      fderiv ℝ (rounded g) q (EuclideanSpace.single 1 1) = q 1 * c := by
  set D := fderiv ℝ (rounded g) q
  set a := q 0 - centre g k with ha
  set e0 : Space := EuclideanSpace.single 0 1
  set e1 : Space := EuclideanSpace.single 1 1
  have h0 : rounded g q = 0 := by simp [rounded, profile_eq_zero hk, hz]
  let γ : ℝ → Space := fun t =>
    q + (a * (Real.cos t - 1) - q 1 * Real.sin t) • e0 +
      (a * Real.sin t + q 1 * (Real.cos t - 1)) • e1
  have hγ : HasDerivAt γ ((-q 1) • e0 + a • e1) 0 := by
    have hx : HasDerivAt (fun t => a * (Real.cos t - 1) - q 1 * Real.sin t) (-q 1) 0 := by
      simpa using (((Real.hasDerivAt_cos 0).sub_const 1).const_mul a).fun_sub
        ((Real.hasDerivAt_sin 0).const_mul (q 1))
    have hy : HasDerivAt (fun t => a * Real.sin t + q 1 * (Real.cos t - 1)) a 0 := by
      simpa using ((Real.hasDerivAt_sin 0).const_mul a).fun_add
        (((Real.hasDerivAt_cos 0).sub_const 1).const_mul (q 1))
    exact ((hx.smul_const e0).const_add q).fun_add (hy.smul_const e1)
  have hγ0 : ∀ t, rounded g (γ t) = 0 := fun t => by
    have h2 : γ t 2 = 0 := by simp [γ, e0, e1, hz]
    have hc : factor g k (γ t) = factor g k q := by
      have := Real.sin_sq_add_cos_sq t
      cases k <;> simp [factor, γ, e0, e1, a, centre] <;> grind
    simp [rounded, profile_eq_zero (hc.trans hk), h2]
  have htan : D ((-q 1) • e0 + a • e1) = 0 := by
    have h := (((contDiff_rounded g).differentiable (by simp)) (γ 0)).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hγ
    rw [show γ 0 = q by simp [γ]] at h
    exact h.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun t => hγ0 t))
  have hr : 0 < a ^ 2 + q 1 ^ 2 := by
    cases k with
    | none =>
      simp only [factor, centre, sub_zero, a] at hk ⊢
      nlinarith [Nat.cast_nonneg (α := ℝ) g]
    | some i => simp only [factor, centre, a] at hk ⊢; linarith
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at htan
  set u := a * D e0 + q 1 * D e1 with hu
  have he0 : D e0 * (a ^ 2 + q 1 ^ 2) = a * u := by rw [hu]; linear_combination (-q 1) * htan
  have he1 : D e1 * (a ^ 2 + q 1 ^ 2) = q 1 * u := by rw [hu]; linear_combination a * htan
  refine ⟨u / (a ^ 2 + q 1 ^ 2), fun h => ?_, ?_, ?_⟩
  · have hu0 : u = 0 := by simpa [hr.ne'] using h
    refine fderiv_rounded_ne_zero h0 (ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun i => ?_))
    rw [hu0, mul_zero, mul_eq_zero] at he0 he1
    fin_cases i
    · simpa [D, e0] using he0.resolve_right hr.ne'
    · simpa [D, e1] using he1.resolve_right hr.ne'
    · simpa [fderiv_rounded_vertical] using hz
  · field_simp; linear_combination he0
  · field_simp; linear_combination he1

/-- At a point with non-zero derivative along a coordinate, replacing that coordinate by the
rounded profile is a local homeomorphism of space. -/
theorem exists_coordinate_change (x : Surface g) (d : Fin 3)
    (hd : fderiv ℝ (rounded g) (incl x) (EuclideanSpace.single d 1) ≠ 0) :
    ∃ φ : OpenPartialHomeomorph Space Space, incl x ∈ φ.source ∧ (∀ q, φ q d = rounded g q) ∧
      ∀ q j, j ≠ d → φ q j = q j := by
  set e : Space := EuclideanSpace.single d 1
  let Ψ : Space → Space := fun q => q + (rounded g q - q d) • e
  have hΨd : ∀ q, Ψ q d = rounded g q := fun q => by simp [Ψ, e]
  have hΨj : ∀ q, ∀ j, j ≠ d → Ψ q j = q j := fun q j hj => by simp [Ψ, e, hj]
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_id.add
    (((contDiff_rounded g).sub
      (EuclideanSpace.proj d : Space →L[ℝ] ℝ).contDiff).smul contDiff_const)
  let L : Space →L[ℝ] Space := ContinuousLinearMap.id ℝ Space +
    (fderiv ℝ (rounded g) (incl x) - EuclideanSpace.proj d).smulRight e
  have hL : HasFDerivAt Ψ L (incl x) := (hasFDerivAt_id _).add
    ((((contDiff_rounded g).differentiable (by simp)) _).hasFDerivAt.sub
      (EuclideanSpace.proj d : Space →L[ℝ] ℝ).hasFDerivAt |>.smul_const e)
  have hinj : Function.Injective L.toLinearMap := (injective_iff_map_eq_zero _).2 fun v hv => by
    have hv' : ∀ j, j ≠ d → v j = 0 := fun j hj => by
      simpa [L, e, hj] using congrArg (fun w : Space => w j) hv
    have hve : v = v d • e := by
      ext j
      rcases eq_or_ne j d with rfl | hj
      · simp [e]
      · simp [e, hj, hv' j hj]
    have h1 : fderiv ℝ (rounded g) (incl x) v = 0 := by
      simpa [L, e] using congrArg (fun w : Space => w d) hv
    rw [hve, map_smul, smul_eq_mul, mul_eq_zero] at h1
    rw [hve, h1.resolve_right hd, zero_smul]
  let L' : Space ≃L[ℝ] Space :=
      (LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv
  let φ := hΨ.contDiffAt.toOpenPartialHomeomorph Ψ (f' := L') hL (by simp)
  exact ⟨φ, ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _, hΨd, hΨj⟩

/-- At a point with non-zero derivative along a coordinate, replacing that coordinate by the
rounded profile is a homeomorphism of a neighbourhood in the surface onto a convex set. -/
theorem exists_convex_chart (x : Surface g) (d : Fin 3)
    (hd : fderiv ℝ (rounded g) (incl x) (EuclideanSpace.single d 1) ≠ 0) {W : Set (Surface g)}
    (hW : W ∈ 𝓝 x) :
    ∃ (N : Set (Surface g)) (C : Set Space) (h : N ≃ₜ C), IsOpen N ∧ x ∈ N ∧ N ⊆ W ∧ Convex ℝ C ∧
      ∀ p j, j ≠ d → (h p : Space) j = incl p.1 j := by
  classical
  obtain ⟨W₀, hW₀, hsub⟩ := isEmbedding_incl.nhds_eq_comap x ▸ hW
  obtain ⟨W', hW'sub, hW', hxW'⟩ := mem_nhds_iff.1 hW₀
  obtain ⟨φ, hxφ, hΨd, hΨj⟩ := exists_coordinate_change x d hd
  have hO : IsOpen (φ '' (φ.source ∩ W')) :=
    φ.isOpen_image_of_subset_source (φ.open_source.inter hW') inter_subset_left
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO _ (mem_image_of_mem φ ⟨hxφ, hxW'⟩)
  let C : Set Space := {w | w d = 0} ∩ Metric.ball (φ (incl x)) ε
  have hC : Convex ℝ C := by
    refine Convex.inter ?_ (convex_ball _ _)
    exact convex_hyperplane (EuclideanSpace.proj d : Space →L[ℝ] ℝ).toLinearMap.isLinear 0
  have hxC : φ (incl x) ∈ C := ⟨(hΨd _).trans (toFun_incl x), Metric.mem_ball_self hε⟩
  have hCt : ∀ w ∈ C, φ.symm w ∈ φ.source ∩ W' ∧ rounded g (φ.symm w) = 0 ∧ φ (φ.symm w) = w := by
    intro w hw
    obtain ⟨q, hq, rfl⟩ := hball hw.2
    rw [φ.left_inv hq.1]
    exact ⟨hq, (hΨd q).symm.trans hw.1, rfl⟩
  let N : Set (Surface g) := incl ⁻¹' (φ.source ∩ W' ∩ φ ⁻¹' Metric.ball (φ (incl x)) ε)
  have hN : IsOpen N := by
    refine IsOpen.preimage isEmbedding_incl.continuous ?_
    rw [inter_right_comm]
    exact (φ.isOpen_inter_preimage Metric.isOpen_ball).inter hW'
  let h : N ≃ₜ C :=
    { toFun := fun p => ⟨φ (incl p.1), (hΨd _).trans (toFun_incl p.1), p.2.2⟩
      invFun := fun w => ⟨ofPoint x (φ.symm w.1), by
        simp only [N, mem_preimage]
        rw [incl_ofPoint x (hCt _ w.2).2.1]
        exact ⟨(hCt _ w.2).1, by rw [mem_preimage, (hCt _ w.2).2.2]; exact w.2.2⟩⟩
      left_inv := fun p => by
        refine Subtype.ext (isEmbedding_incl.injective ?_)
        show incl (ofPoint x (φ.symm (φ (incl p.1)))) = _
        rw [φ.left_inv p.2.1.1, incl_ofPoint x (toFun_incl p.1)]
      right_inv := fun w => by
        refine Subtype.ext ?_
        show φ (incl (ofPoint x _)) = _
        rw [incl_ofPoint x (hCt _ w.2).2.1, (hCt _ w.2).2.2]
      continuous_toFun := ((φ.continuousOn.comp isEmbedding_incl.continuous.continuousOn
        fun p hp => hp.1.1).domRestrict).subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk (isEmbedding_incl.continuous_iff.2 ?_) _
        refine ((φ.continuousOn_symm.mono fun w hw => ?_).domRestrict).congr fun w =>
          (incl_ofPoint x (hCt _ w.2).2.1).symm
        obtain ⟨hq, -, he⟩ := hCt _ hw
        exact he ▸ φ.map_source hq.1 }
  have hxN : x ∈ N := mem_preimage.2 ⟨⟨hxφ, hxW'⟩, mem_preimage.2 (Metric.mem_ball_self hε)⟩
  have hNW : N ⊆ W := fun p hp => hsub (mem_preimage.2 (hW'sub (mem_preimage.1 hp).1.2))
  have hh : ∀ p j, j ≠ d → (h p : Space) j = incl p.1 j := fun p j hj => hΨj (incl p.1) j hj
  refine ⟨N, C, h, ?_⟩
  exact ⟨hN, hxN, hNW, hC, hh⟩

/-- At a point with non-zero derivative along a coordinate, the surface near the point is a graph
over a convex set in the two other coordinates: it is simply connected there, and each point is
joined to the given one by a path along which those coordinates move linearly. -/
theorem exists_graph_nhds (x : Surface g) (d : Fin 3)
    (hd : fderiv ℝ (rounded g) (incl x) (EuclideanSpace.single d 1) ≠ 0) {W : Set (Surface g)}
    (hW : W ∈ 𝓝 x) :
    ∃ N : Set (Surface g), IsOpen N ∧ x ∈ N ∧ N ⊆ W ∧ IsSimplyConnected N ∧
      ∀ p ∈ N, ∃ γ : Path p x, range γ ⊆ N ∧ ∀ t, ∀ j : Fin 3, j ≠ d →
        incl (γ t) j = (1 - (t : ℝ)) * incl p j + t * incl x j := by
  obtain ⟨N, C, h, hN, hxN, hsub, hC, hh⟩ := exists_convex_chart x d hd hW
  have : ContractibleSpace C := hC.contractibleSpace ⟨_, (h ⟨x, hxN⟩).2⟩
  have : ContractibleSpace N := h.contractibleSpace
  refine ⟨N, hN, hxN, hsub, (inferInstanceAs (SimplyConnectedSpace N)), fun p hp => ?_⟩
  let c : Path (h ⟨p, hp⟩) (h ⟨x, hxN⟩) :=
    { toFun := fun t => ⟨(1 - (t : ℝ)) • (h ⟨p, hp⟩ : Space) + (t : ℝ) • (h ⟨x, hxN⟩ : Space),
        hC (h ⟨p, hp⟩).2 (h ⟨x, hxN⟩).2 (by linarith [t.2.2]) t.2.1 (by ring)⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  let γ : Path p x :=
    { toFun := fun t => (h.symm (c t)).1
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  refine ⟨γ, range_subset_iff.2 fun t => (h.symm (c t)).2, fun t j hj => ?_⟩
  have he : (h (h.symm (c t)) : Space) = (c t).1 := by rw [h.apply_symm_apply]
  rw [show incl (γ t) j = (h (h.symm (c t)) : Space) j from (hh _ j hj).symm, he]
  show (((1 - (t : ℝ)) • (h ⟨p, hp⟩ : Space) + (t : ℝ) • (h ⟨x, hxN⟩ : Space) : Space)) j = _
  simp [hh _ j hj]

end Canon.StandardSurface

end
