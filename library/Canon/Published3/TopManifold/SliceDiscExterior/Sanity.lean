/-
Tests for the exteriors of slice discs in 4-manifolds.
-/
import Canon.Published3.TopManifold.SliceDiscExterior
import Canon.Knot.Exterior
import Canon.TopManifold.FlatDisc
import Canon.Lemmas.TopManifold.SliceDiscBasic
import Canon.Lemmas.TopManifold.SpunDisc

/-!
# Tests for `Published3.IsSliceDiscExterior`

* The flat disc `x₂ = x₃ = 0` of the closed unit ball of `ℝ⁴` has the exterior
  `x₂² + x₃² ≥ 1 / 2`.
* A subset with an exterior is a slice disc, so no subset of `ℝ⁴` has one.
* An exterior is closed and disjoint from the disc, but it is not the whole complement of the disc.
* An exterior is a deformation retract of the complement of the disc.
* An exterior of a slice disc in the 4-ball meets the 3-sphere in a knot exterior.
* The complement of the open unit disc bundle of a flat disc with a trivialised normal bundle is an
  exterior; exteriors are carried along homeomorphisms.
-/

namespace Published3.IsSliceDiscExterior

open Set Metric Topology
open scoped ContinuousMap unitInterval

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {D W : Set X}

/-- An exterior is closed. -/
theorem isClosed (h : IsSliceDiscExterior D W) : IsClosed W := by
  obtain ⟨ν, hν, -, rfl⟩ := h
  exact (hν.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl

/-- An exterior is disjoint from the disc. -/
theorem disjoint (h : IsSliceDiscExterior D W) : Disjoint D W := by
  obtain ⟨ν, hν, rfl, rfl⟩ := h
  refine disjoint_compl_right_iff_subset.2 (image_mono fun p hp => ?_)
  rw [mem_ofPred_eq, show p.2 = 0 from hp, norm_zero]
  exact one_pos

/-- The complement of the disc is not an exterior. -/
theorem ne_compl (h : IsSliceDiscExterior D W) : W ≠ Dᶜ := by
  obtain ⟨ν, hν, rfl, rfl⟩ := h
  intro h
  obtain ⟨p, hp, hpq⟩ : ν (⟨0, by simp⟩, EuclideanSpace.single 0 (1 / 2)) ∈ ν '' {p | p.2 = 0} := by
    rw [← compl_injective h]
    exact ⟨_, by norm_num, rfl⟩
  have h1 := congrArg (fun p => ‖p.2‖) (hν.injective hpq)
  norm_num [show p.2 = 0 from hp] at h1

/-- **A subset with an exterior is a slice disc**. -/
theorem exists_isSliceDisc [T2Space X] (h : IsSliceDiscExterior D W) :
    ∃ K, TopManifold.IsSliceDisc D K := by
  obtain ⟨ν, hν, rfl, rfl⟩ := h
  have h0 : {p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2) |
      p.2 = 0} = univ ×ˢ {0} := by
    ext p
    simp
  have h1 : TopManifold.IsProperSubmanifold (2 + 2) 2
      (univ ×ˢ {0} : Set (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2))) :=
    TopManifold.isProperSubmanifold_prod_singleton_of_halfSpace
      TopManifold.exists_closedBall_chart ⟨OpenPartialHomeomorph.refl _, mem_univ _⟩
  let e := TopManifold.homeomorphUnivProdSingleton
    (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (0 : EuclideanSpace ℝ (Fin 2))
  have h2 : IsCompact (univ ×ˢ {0} :
      Set (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2))) :=
    isCompact_univ.prod isCompact_singleton
  rw [h0]
  exact ⟨_, h1.image_of_isOpenEmbedding_of_isCompact hν h2,
    e.trans (hν.isEmbedding.homeomorphImage _), rfl⟩

/-- No subset of `ℝ⁴`, a manifold without boundary, has an exterior. -/
theorem not_euclideanSpace (D W : Set (EuclideanSpace ℝ (Fin 4))) : ¬ IsSliceDiscExterior D W :=
  fun h => have ⟨K, hK⟩ := h.exists_isSliceDisc
    TopManifold.not_isTopologicallySlice_euclideanSpace K ⟨D, hK⟩

/-- Exteriors are carried along homeomorphisms. -/
theorem image (h : IsSliceDiscExterior D W) (e : X ≃ₜ Y) : IsSliceDiscExterior (e '' D) (e '' W) := by
  obtain ⟨ν, hν, rfl, rfl⟩ := h
  refine ⟨e ∘ ν, e.isOpenEmbedding.comp hν, image_comp _ _ _, ?_⟩
  rw [image_compl_eq e.bijective, image_comp]

/-- The complement of the open unit disc bundle of a flat disc is an exterior of the disc. -/
theorem of_isFlatDiscEmbedding [ChartedSpace (EuclideanHalfSpace 4) X]
    {e : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2) → X}
    (he : TopManifold.IsFlatDiscEmbedding e) :
    IsSliceDiscExterior (e '' {p | p.2 = 0}) (e '' {p | ‖p.2‖ < 1})ᶜ :=
  ⟨e, he.isOpenEmbedding, rfl, rfl⟩

/-- The squared length of a vector of the plane. -/
theorem norm_sq_two (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

/-- The squared length of a vector of `ℝ⁴`. -/
theorem norm_sq_four (v : EuclideanSpace ℝ (Fin 4)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]

/-- **The exterior of the flat disc** `x₂ = x₃ = 0` in the closed unit ball of `ℝ⁴`. -/
theorem flatDisc : IsSliceDiscExterior
    {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0}
    {x | 1 / 2 ≤ x.1 2 ^ 2 + x.1 3 ^ 2} := by
  have hs : ∀ v : EuclideanSpace ℝ (Fin 2), 0 < 1 + ‖v‖ ^ 2 := fun v => by positivity
  have hball : ∀ {n : ℕ} (x : EuclideanSpace ℝ (Fin n)), x ∈ closedBall 0 1 ↔ ‖x‖ ^ 2 ≤ 1 :=
    fun x => by rw [mem_closedBall_zero_iff, sq_le_one_iff₀ (norm_nonneg x)]
  have hsq : ∀ v : EuclideanSpace ℝ (Fin 2), ((√(1 + ‖v‖ ^ 2))⁻¹ * v 0) ^ 2 +
      ((√(1 + ‖v‖ ^ 2))⁻¹ * v 1) ^ 2 = 1 - (1 + ‖v‖ ^ 2)⁻¹ := fun v => by
    have := hs v
    rw [mul_pow, mul_pow, ← mul_add, ← norm_sq_two, inv_pow, Real.sq_sqrt (hs _).le]
    field_simp
    ring
  let e : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2) ≃ₜ
      {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 ^ 2 + x.1 3 ^ 2 < 1} :=
    { toFun := fun p => ⟨⟨(√(1 + ‖p.2‖ ^ 2))⁻¹ • !₂[p.1.1 0, p.1.1 1, p.2 0, p.2 1], by
          have h1 := (hball _).1 p.1.2
          rw [hball, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
            Real.sq_sqrt (hs _).le, inv_mul_le_one₀ (hs _), norm_sq_four, norm_sq_two]
          rw [norm_sq_two] at h1
          simp only [Matrix.cons_val]
          linarith⟩, (hsq p.2).trans_lt (sub_lt_self _ (inv_pos.2 (hs p.2)))⟩
      invFun := fun x => (⟨(√(1 - (x.1.1 2 ^ 2 + x.1.1 3 ^ 2)))⁻¹ • !₂[x.1.1 0, x.1.1 1], by
          have h0 : 0 < 1 - (x.1.1 2 ^ 2 + x.1.1 3 ^ 2) := sub_pos.2 x.2
          have h1 := (hball _).1 x.1.2
          rw [norm_sq_four] at h1
          rw [hball, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
            Real.sq_sqrt h0.le, inv_mul_le_one₀ h0, norm_sq_two]
          simp only [Matrix.cons_val]
          linarith⟩, (√(1 - (x.1.1 2 ^ 2 + x.1.1 3 ^ 2)))⁻¹ • !₂[x.1.1 2, x.1.1 3])
      left_inv := fun p => by
        have h1 : √(1 - (((√(1 + ‖p.2‖ ^ 2))⁻¹ * p.2 0) ^ 2 + ((√(1 + ‖p.2‖ ^ 2))⁻¹ * p.2 1) ^ 2)) =
            (√(1 + ‖p.2‖ ^ 2))⁻¹ := by
          rw [hsq, sub_sub_cancel, Real.sqrt_inv]
        have h2 : √(1 + ‖p.2‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (hs p.2)).ne'
        refine Prod.ext (Subtype.ext ?_) ?_ <;> ext i <;> fin_cases i <;>
          simp [h1, h2]
      right_inv := fun x => by
        have h0 : 0 < 1 - (x.1.1 2 ^ 2 + x.1.1 3 ^ 2) := sub_pos.2 x.2
        have h1 : √(1 + ‖(√(1 - (x.1.1 2 ^ 2 + x.1.1 3 ^ 2)))⁻¹ • !₂[x.1.1 2, x.1.1 3]‖ ^ 2) =
            (√(1 - (x.1.1 2 ^ 2 + x.1.1 3 ^ 2)))⁻¹ := by
          rw [norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
            Real.sq_sqrt h0.le, norm_sq_two, ← Real.sqrt_inv]
          congr 1
          simp only [Matrix.cons_val]
          field_simp
          ring
        have h2 : √(1 - (x.1.1 2 ^ 2 + x.1.1 3 ^ 2)) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
        refine Subtype.ext (Subtype.ext ?_)
        ext i
        fin_cases i <;> simp [h1, h2]
      continuous_toFun := by
        have h1 : Continuous fun p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
          EuclideanSpace ℝ (Fin 2) => (√(1 + ‖p.2‖ ^ 2))⁻¹ := by
            refine Continuous.inv₀ (by fun_prop) fun p => (Real.sqrt_pos.2 (hs _)).ne'
        fun_prop
      continuous_invFun := by
        have h1 : Continuous fun x : {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
            x.1 2 ^ 2 + x.1 3 ^ 2 < 1} => (√(1 - (x.1.1 2 ^ 2 + x.1.1 3 ^ 2)))⁻¹ :=
          Continuous.inv₀ (by fun_prop) fun x => (Real.sqrt_pos.2 (sub_pos.2 x.2)).ne'
        fun_prop }
  have him : ∀ S, (Subtype.val ∘ e) '' S = {x | ∃ h, (e.symm ⟨x, h⟩) ∈ S} := fun S => by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(e p).2, (e.symm_apply_apply p).symm ▸ hp⟩
    · rintro ⟨h, hx⟩
      exact ⟨_, hx, by rw [Function.comp_apply, e.apply_symm_apply]⟩
  refine ⟨Subtype.val ∘ e, (isOpen_lt (by fun_prop) continuous_const).isOpenEmbedding_subtypeVal.comp
    e.isOpenEmbedding, ?_, ?_⟩ <;> rw [him] <;> ext x
  · have h1 : ∀ h : x.1 2 ^ 2 + x.1 3 ^ 2 < 1, (e.symm ⟨x, h⟩).2 = 0 ↔ x.1 2 = 0 ∧ x.1 3 = 0 :=
      fun h => by
        have h2 : √(1 - (x.1 2 ^ 2 + x.1 3 ^ 2)) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 h)).ne'
        show (√(1 - (x.1 2 ^ 2 + x.1 3 ^ 2)))⁻¹ • !₂[x.1 2, x.1 3] = 0 ↔ _
        rw [smul_eq_zero_iff_right (inv_ne_zero h2)]
        refine ⟨fun h => ⟨congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h,
          congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h⟩, fun h => ?_⟩
        ext i
        fin_cases i
        exacts [h.1, h.2]
    exact ⟨fun ⟨h, hx⟩ => (h1 h).1 hx, fun hx => ⟨by norm_num [hx.1, hx.2], (h1 _).2 hx⟩⟩
  · have h1 : ∀ h : x.1 2 ^ 2 + x.1 3 ^ 2 < 1,
        ‖(e.symm ⟨x, h⟩).2‖ < 1 ↔ x.1 2 ^ 2 + x.1 3 ^ 2 < 1 / 2 := fun h => by
      have h2 := sub_pos.2 h
      show ‖(√(1 - (x.1 2 ^ 2 + x.1 3 ^ 2)))⁻¹ • !₂[x.1 2, x.1 3]‖ < 1 ↔ _
      rw [← sq_lt_one_iff₀ (norm_nonneg _), norm_smul, mul_pow, norm_inv,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt h2.le, inv_mul_lt_one₀ h2,
        norm_sq_two]
      simp only [Matrix.cons_val]
      constructor <;> intro h <;> linarith
    rw [mem_compl_iff, mem_ofPred_eq, mem_ofPred_eq, ← not_lt, not_iff_not]
    exact ⟨fun hx => ⟨hx.trans (by norm_num), (h1 _).2 hx⟩, fun ⟨h, hx⟩ => (h1 h).1 hx⟩

/-- **The exterior is a deformation retract of the complement** of the disc. -/
theorem exists_homotopyEquiv [T2Space X] (h : IsSliceDiscExterior D W) :
    ∃ e : W ≃ₕ ↥Dᶜ, ∀ x, (e x : X) = x := by
  obtain ⟨ν, hν, rfl, rfl⟩ := h
  -- the stretching factor
  let m : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t v => max 1 (1 - t + t * ‖v‖⁻¹)
  have hm1 : ∀ t v, 1 ≤ m t v := fun t v => le_max_left _ _
  have hmv : ∀ t ∈ I, ∀ v, 1 ≤ ‖v‖ → m t v = 1 := fun t ht v hv => by
    refine max_eq_left ?_
    nlinarith [ht.1, inv_le_one_of_one_le₀ hv]
  have hm1v : ∀ v ≠ 0, 1 ≤ ‖m 1 v • v‖ := fun v hv => by
    have h1 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (hm1 1 v))]
    calc 1 = ‖v‖⁻¹ * ‖v‖ := (inv_mul_cancel₀ h1).symm
      _ ≤ m 1 v * ‖v‖ := mul_le_mul_of_nonneg_right (by simp [m]) (norm_nonneg v)
  have hm0 : ∀ v, m 0 v = 1 := fun v => by simp [m]
  classical
  have : Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2)) :=
    ⟨⟨0, by simp⟩, 0⟩
  let μ := (hν.toOpenPartialHomeomorph ν).symm
  have hμν : ∀ p, μ (ν p) = p := fun p => (hν.toOpenPartialHomeomorph ν).left_inv (mem_univ p)
  -- the stretching away from the disc
  let H : ℝ → X → X := fun t x => if x ∈ range ν then ν ((μ x).1, m t (μ x).2 • (μ x).2) else x
  have hH : ∀ t p, H t (ν p) = ν (p.1, m t p.2 • p.2) := fun t p => by
    simp only [H, if_pos (mem_range_self p), hμν]
  have hHW : ∀ t ∈ I, ∀ x ∈ (ν '' {p | ‖p.2‖ < 1})ᶜ, H t x = x := by
    intro t ht x hx
    by_cases hxr : x ∈ range ν
    · obtain ⟨p, rfl⟩ := hxr
      rw [hH, hmv t ht p.2 (not_lt.1 fun h => hx ⟨p, h, rfl⟩), one_smul]
    · exact if_neg hxr
  have hH0 : ∀ x, H 0 x = x := fun x => by
    by_cases hxr : x ∈ range ν
    · obtain ⟨p, rfl⟩ := hxr
      rw [hH, hm0, one_smul]
    · exact if_neg hxr
  have hHD : ∀ t, ∀ x ∈ (ν '' {p | p.2 = 0})ᶜ, H t x ∈ (ν '' {p | p.2 = 0})ᶜ := by
    intro t x hx
    by_cases hxr : x ∈ range ν
    · obtain ⟨p, rfl⟩ := hxr
      rw [hH]
      rintro ⟨q, hq, hqp⟩
      have h1 : q.2 = m t p.2 • p.2 := congrArg Prod.snd (hν.injective hqp)
      have h2 : m t p.2 • p.2 = 0 := h1.symm.trans hq
      exact hx ⟨p, (smul_eq_zero.1 h2).resolve_left (by linarith [hm1 t p.2]), rfl⟩
    · rw [show H t x = x from if_neg hxr]
      exact hx
  have hH1 : ∀ x ∈ (ν '' {p | p.2 = 0})ᶜ, H 1 x ∈ (ν '' {p | ‖p.2‖ < 1})ᶜ := by
    intro x hx
    by_cases hxr : x ∈ range ν
    · obtain ⟨p, rfl⟩ := hxr
      rw [hH]
      rintro ⟨q, hq, hqp⟩
      have h1 : q.2 = m 1 p.2 • p.2 := congrArg Prod.snd (hν.injective hqp)
      refine absurd (hm1v p.2 fun h => hx ⟨p, h, rfl⟩) (not_le.2 ?_)
      rw [← h1]
      exact hq
    · rw [show H 1 x = x from if_neg hxr]
      exact fun ⟨p, _, hp⟩ => hxr ⟨p, hp⟩
  have hcont : Continuous fun q : I × ↥(ν '' {p | p.2 = 0})ᶜ => H q.1 q.2 := by
    refine continuous_iff_continuousAt.2 fun ⟨t, x, hx⟩ => ?_
    by_cases hxr : x ∈ range ν
    · obtain ⟨p, rfl⟩ := hxr
      have h1 : ∀ᶠ q : I × ↥(ν '' {p | p.2 = 0})ᶜ in 𝓝 (t, ⟨ν p, hx⟩),
          ν ((μ q.2).1, m q.1 (μ q.2).2 • (μ q.2).2) = H q.1 q.2 := by
        filter_upwards [(hν.isOpen_range.preimage (by fun_prop : Continuous
          fun q : I × ↥(ν '' {p | p.2 = 0})ᶜ => (q.2 : X))).mem_nhds (mem_range_self p)] with q hq
        exact (if_pos hq).symm
      refine ContinuousAt.congr (hν.continuous.continuousAt.comp ?_) h1
      have h2 : ContinuousAt (fun q : I × ↥(ν '' {p | p.2 = 0})ᶜ => μ q.2) (t, ⟨ν p, hx⟩) := by
        refine ContinuousAt.comp (g := μ) ?_ (by fun_prop)
        refine μ.continuousAt ?_
        exact (hν.toOpenPartialHomeomorph ν).map_source (mem_univ p)
      have h3 : ‖(μ (ν p)).2‖ ≠ 0 := by
        rw [hμν]
        exact norm_ne_zero_iff.2 fun h => hx ⟨p, h, rfl⟩
      have h4 : ContinuousAt (fun q : I × ↥(ν '' {p | p.2 = 0})ᶜ => m q.1 (μ q.2).2)
          (t, ⟨ν p, hx⟩) := by
        have h5 : ContinuousAt (fun q : I × ↥(ν '' {p | p.2 = 0})ᶜ => (q.1 : ℝ)) (t, ⟨ν p, hx⟩) := by
          fun_prop
        exact continuousAt_const.max ((continuousAt_const.sub h5).add (h5.mul (h2.snd.norm.inv₀ h3)))
      exact h2.fst.prodMk (h4.smul h2.snd)
    · have h1 : IsCompact (ν '' univ ×ˢ closedBall 0 1) :=
        (isCompact_univ.prod (isCompact_closedBall _ _)).image hν.continuous
      have h2 : ∀ᶠ q : I × ↥(ν '' {p | p.2 = 0})ᶜ in 𝓝 (t, ⟨x, hx⟩), (q.2 : X) = H q.1 q.2 := by
        filter_upwards [(h1.isClosed.isOpen_compl.preimage (by fun_prop : Continuous
          fun q : I × ↥(ν '' {p | p.2 = 0})ᶜ => (q.2 : X))).mem_nhds
            fun h => hxr (image_subset_range _ _ h)] with q hq
        refine (hHW q.1 q.1.2 q.2 fun ⟨p, hp, hpq⟩ => hq ⟨p, ⟨mem_univ _, ?_⟩, hpq⟩).symm
        exact mem_closedBall_zero_iff.2 (le_of_lt hp)
      exact ContinuousAt.congr (by fun_prop) h2
  let i : C(↥(ν '' {p | ‖p.2‖ < 1})ᶜ, ↥(ν '' {p | p.2 = 0})ᶜ) :=
    ⟨fun x => ⟨x, fun ⟨p, hp, hpx⟩ => x.2 ⟨p, by simp [show p.2 = 0 from hp], hpx⟩⟩, by fun_prop⟩
  let r : C(↥(ν '' {p | p.2 = 0})ᶜ, ↥(ν '' {p | ‖p.2‖ < 1})ᶜ) :=
    ⟨fun x => ⟨H 1 x, hH1 x x.2⟩, (hcont.comp (by fun_prop : Continuous
      fun x : ↥(ν '' {p | p.2 = 0})ᶜ => ((1 : I), x))).subtype_mk _⟩
  have hri : r.comp i = .id _ := ContinuousMap.ext fun x =>
    Subtype.ext (hHW 1 ⟨zero_le_one, le_rfl⟩ x x.2)
  refine ⟨⟨i, r, hri ▸ .refl _, ⟨.symm ⟨⟨fun q => ⟨H q.1 q.2, hHD _ _ q.2.2⟩,
    hcont.subtype_mk _⟩, fun x => Subtype.ext (hH0 x), fun x => rfl⟩⟩⟩, fun x => rfl⟩

/-- **The exterior of a slice disc in the 4-ball cuts out a knot exterior of the 3-sphere**, that of
the boundary of the disc. -/
theorem isExterior_sphere {D W : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : IsSliceDiscExterior D W) :
    Knot.IsExterior {x | ⟨x, sphere_subset_closedBall x.2⟩ ∈ D}
      {x | ⟨x, sphere_subset_closedBall x.2⟩ ∈ W} := by
  obtain ⟨ν, hν, rfl, rfl⟩ := h
  let φ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have h1 : ∀ p, ‖(ν p : EuclideanSpace ℝ (Fin 4))‖ = 1 ↔
      ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := fun p => by
    have h2 := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 4) hν p
    have h3 := TopManifold.mem_boundary_prod_iff (k := 2) (m := 2)
      (TopManifold.exists_closedBall_chart p.1)
      ⟨OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 2)), mem_univ p.2⟩
    rw [TopManifold.boundary_closedBall] at h2 h3
    exact h2.trans h3
  let a : Circle × ℂ ≃ₜ ν ⁻¹' {x | ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1} :=
    { toFun := fun q => ⟨(⟨φ q.1, by simp [Circle.norm_coe]⟩, φ q.2),
        (h1 _).2 (by simp [Circle.norm_coe])⟩
      invFun := fun p => (⟨φ.symm p.1.1, by simp [Submonoid.unitSphere, (h1 _).1 p.2]⟩, φ.symm p.1.2)
      left_inv := fun q => Prod.ext (Circle.ext (by simp)) (by simp)
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let b : {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 | ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1} ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    { toFun := fun x => ⟨x.1, mem_sphere_zero_iff_norm.2 x.2⟩
      invFun := fun x => ⟨⟨x, sphere_subset_closedBall x.2⟩, mem_sphere_zero_iff_norm.1 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h2 : ∀ P : EuclideanSpace ℝ (Fin 2) → Prop,
      (fun q => b (restrictPreimage _ ν (a q))) '' {q | P (φ q.2)} =
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          ⟨x, sphere_subset_closedBall x.2⟩ ∈ ν '' {p | P p.2}} := by
    intro P
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨a q, hq, rfl⟩
    · rintro ⟨p, hp, hpx⟩
      have h3 : ‖(ν p : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
        rw [hpx]
        exact mem_sphere_zero_iff_norm.1 x.2
      refine ⟨a.symm ⟨p, h3⟩, ?_, ?_⟩
      · show P (φ (φ.symm p.2))
        rwa [φ.apply_symm_apply]
      · show b (restrictPreimage _ ν (a (a.symm ⟨p, h3⟩))) = x
        rw [a.apply_symm_apply]
        exact Subtype.ext (congrArg
          (fun z : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 => (z : EuclideanSpace ℝ (Fin 4))) hpx)
  refine ⟨fun q => b (restrictPreimage _ ν (a q)),
    b.isOpenEmbedding.comp ((hν.restrictPreimage _).comp a.isOpenEmbedding), ?_, ?_⟩
  · refine Eq.trans ?_ (h2 fun v => v = 0)
    simp
  · have h3 := h2 fun v => ‖v‖ < 1
    simp only [φ.norm_map] at h3
    exact (congrArg compl h3).symm

end Published3.IsSliceDiscExterior
