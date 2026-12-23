/-
A loop of bijections of a two-sphere which turns two discs.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Classification
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.DiscLoop

/-!
# Loops of bijections of a two-sphere turning two discs

A disc inside the square is, after a bijection of the square fixed on the rim, a square about the
centre, and a cell with a complementary cell is the middle half of a larger disc.  So a
piecewise-linear two-sphere with two disjoint discs has a loop of bijections, piecewise affine in
the point and the time together, which carries both discs onto themselves, keeps their centres,
and turns the first once round its centre.

## Main results

* `Canon.MarkedSphere.exists_standard_disc`: discs inside the square.
* `Canon.MarkedSphere.exists_twoDisc_loop`: the loop.
-/

noncomputable section

open Set Topology Metric Filter
open scoped Real

namespace Canon.MarkedSphere

/-- A level-preserving map of the product which restricts to families on two closed parts. -/
theorem IsFamily.exists_union {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S T : Set E}
    {H G : E × ℝ → E} (h : IsFamily S H) (h' : IsFamily T G) (hS : IsClosed S) (hT : IsClosed T)
    (heq : ∀ x ∈ S ∩ T, ∀ t ∈ Icc (0 : ℝ) 1, H (x, t) = G (x, t))
    (honto : ∀ t ∈ Icc (0 : ℝ) 1, SurjOn (fun x ↦ H (x, t)) (S ∩ T) (S ∩ T)) :
    ∃ K, IsFamily (S ∪ T) K ∧ EqOn K H (S ×ˢ Icc 0 1) ∧ EqOn K G (T ×ˢ Icc 0 1) := by
  obtain ⟨k, hk, hkH, hkG⟩ := IsPiecewiseAffineBijOn.exists_union (hS.prod isClosed_Icc)
    (hT.prod isClosed_Icc) h h' (fun z hz ↦ Prod.ext (heq z.1 ⟨hz.1.1, hz.2.1⟩ z.2 hz.1.2) rfl)
    fun z hz ↦ by
      obtain ⟨x, hx, hxz⟩ := honto z.2 hz.1.2 ⟨hz.1.1, hz.2.1⟩
      exact ⟨(x, z.2), ⟨⟨hx.1, hz.1.2⟩, hx.2, hz.1.2⟩, Prod.ext hxz rfl⟩
  rw [← union_prod] at hk
  have hsnd : ∀ z ∈ (S ∪ T) ×ˢ Icc (0 : ℝ) 1, (k z).2 = z.2 := by
    rintro z ⟨hz | hz, ht⟩
    · rw [hkH ⟨hz, ht⟩]; rfl
    · rw [hkG ⟨hz, ht⟩]; rfl
  exact ⟨fun z ↦ (k z).1, hk.congr fun z hz ↦ Prod.ext rfl (hsnd z hz).symm,
    fun z hz ↦ congrArg Prod.fst (hkH hz), fun z hz ↦ congrArg Prod.fst (hkG hz)⟩

/-- A piecewise-affine disc inside the square has an affine piece with an affine inverse. -/
theorem exists_plane_piece {j : (Fin 2 → ℝ) → Fin 2 → ℝ} (hj : IsPiecewiseAffineOn j (plBall 2))
    (hi : InjOn j (plBall 2)) :
    ∃ (q : Fin 2 → ℝ) (L : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)),
      ‖q‖ < 1 ∧ ∀ᶠ y in 𝓝 0, j (q + L y) = j q + y := by
  classical
  obtain ⟨A, hA, hAj⟩ := hj.exists_finite_selection (isCompact_plBall 2)
  have hBsub : ball (0 : Fin 2 → ℝ) 1 ⊆ plBall 2 := plBall_eq_closedBall 2 ▸ ball_subset_closedBall
  obtain ⟨a, -, W, hWB, hW, ⟨q, hq⟩, hja⟩ := PL.exists_open_eqOn_of_selection
    (fun a : (Fin 2 → ℝ) →ᴬ[ℝ] Fin 2 → ℝ ↦ (a : (Fin 2 → ℝ) → Fin 2 → ℝ)) hA.toFinset
    (fun a _ ↦ a.continuous) isOpen_ball ⟨0, mem_ball_self one_pos⟩ (hj.1.mono hBsub)
    fun x hx ↦ by
      obtain ⟨b, hb, hxb⟩ := hAj x (hBsub hx)
      exact ⟨b, hA.mem_toFinset.2 hb, hxb⟩
  set ℓ : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ := a.contLinear.toLinearMap
  have haℓ : ∀ x y, a (x + y) = a x + ℓ y := fun x y ↦ by
    rw [congrFun a.decomp (x + y), congrFun a.decomp x]
    simp only [Pi.add_apply, Function.const_apply, map_add, ℓ, ContinuousLinearMap.coe_coe]
    abel
  have hℓ : Function.Injective ℓ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    by_contra hw0
    have ht : Tendsto (fun t : ℝ ↦ q + t • w) (𝓝[≠] 0) (𝓝 q) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 q
        (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht0⟩ := ((ht.eventually (hW.mem_nhds hq)).and self_mem_nhdsWithin).exists
    have := hi (hBsub (hWB ht)) (hBsub (hWB hq))
      (by rw [hja ht, hja hq, haℓ, map_smul, hw, smul_zero, add_zero])
    rw [add_eq_left, smul_eq_zero] at this
    exact this.elim ht0 hw0
  set e := LinearEquiv.ofInjectiveEndo ℓ hℓ
  refine ⟨q, e.symm, mem_ball_zero_iff.1 (hWB hq), ?_⟩
  have ht : Tendsto (fun y ↦ q + e.symm y) (𝓝 0) (𝓝 q) :=
    (continuous_const.add (e.symm.toLinearMap.continuous_of_finiteDimensional)).tendsto' 0 q
      (by simp)
  filter_upwards [ht.eventually (hW.mem_nhds hq)] with y hy
  rw [hja hy, hja hq, haℓ]
  congr 1
  exact e.apply_symm_apply y

/-- **Discs inside the square.**  A disc inside the square is carried to a square about the centre
by a bijection of the square fixed on the rim. -/
theorem exists_standard_disc {j : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hj : IsPiecewiseAffineOn j (plBall 2)) (hi : InjOn j (plBall 2))
    (hm : MapsTo j (plBall 2) (ball 0 1)) :
    ∃ r T, r ∈ Ioo (0 : ℝ) 1 ∧ IsPiecewiseAffineBijOn T (plBall 2) (plBall 2) ∧
      EqOn T id (plSphere 1) ∧ T 0 = j 0 ∧ T '' closedBall 0 r = j '' closedBall 0 (1 / 2) := by
  have hball : plBall 2 = closedBall (0 : Fin 2 → ℝ) 1 := plBall_eq_closedBall 2
  have hB : ∀ {r : ℝ}, r ≤ 1 → closedBall (0 : Fin 2 → ℝ) r ⊆ plBall 2 := fun h ↦
    hball ▸ closedBall_subset_closedBall h
  have hU : ball (0 : Fin 2 → ℝ) 1 ⊆ plBall 2 := hball ▸ ball_subset_closedBall
  obtain ⟨q, L, hq, hflat⟩ := exists_plane_piece hj hi
  have hqb : q ∈ plBall 2 := hU (mem_ball_zero_iff.2 hq)
  obtain ⟨S₁, Φ, hΦ, hΦs, hΦ0⟩ := Ends.exists_cube_placement hq L
  obtain ⟨τ, hτ, hτs, hτ0⟩ := Ends.exists_translate (q := j q) (mem_ball_zero_iff.1 (hm hqb))
  obtain ⟨ε₀, hε₀, hsmall⟩ := nhds_basis_closedBall.eventually_iff.1
    (hΦ0.and (hτ0.and ((S₁.continuous.tendsto' 0 0 (map_zero _)).eventually hflat)))
  set ε := min ε₀ (1 / 2)
  have hε : 0 < ε := lt_min hε₀ (by norm_num)
  have hεR : ε ≤ 1 / 2 := min_le_right _ _
  obtain ⟨ρ, hρ, hρs, hρ0, hρn⟩ := exists_radial hε hεR (by norm_num)
  -- the move supported on the disc
  set D := j '' plBall 2
  have hjb : IsPiecewiseAffineBijOn j (plBall 2) D := ⟨hj, hi.bijOn_image⟩
  obtain ⟨p, hp, hpj⟩ := (IsConvexUnion.of_convex (convex_plBall 2)
    (isCompact_plBall 2)).exists_inverse hjb
  have hDsub : D ⊆ plBall 2 := (hm.image_subset).trans hU
  have hDc : IsClosed D := ((isCompact_plBall 2).image_of_continuousOn hj.1).isClosed
  set P := plBall 2 \ j '' ball 0 1
  have hPc : IsClosed P := (isCompact_plBall 2).isClosed.sdiff
    (isOpen_image_of_continuousOn_injOn isOpen_ball (hj.1.mono hU) (hi.mono hU))
  have hmeet : ∀ y ∈ D ∩ P, (j ∘ (Φ ∘ ρ) ∘ p) y = y := fun y hy ↦ by
    have hpy : p y ∈ plSphere 1 := by
      have h := hp.bijOn.mapsTo hy.1
      rw [hball, mem_closedBall_zero_iff] at h
      rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm]
      refine h.antisymm (not_lt.1 fun hlt ↦ hy.2.2 ⟨p y, mem_ball_zero_iff.2 hlt, hpj.2 hy.1⟩)
    simp only [Function.comp_apply, hρs hpy, id]
    rw [hΦs hpy, id, hpj.2 hy.1]
  obtain ⟨T₁, hT₁, hT₁D, hT₁P⟩ := IsPiecewiseAffineBijOn.exists_union hDc hPc
    (hjb.comp ((hΦ.comp hρ).comp hp)) (.of_affine (ContinuousAffineMap.id ℝ _) (bijOn_id _))
    (fun y hy ↦ hmeet y hy) fun y hy ↦ ⟨y, hy, hmeet y hy⟩
  have hcov : D ∪ P = plBall 2 := Subset.antisymm (union_subset hDsub sdiff_subset)
    fun y hy ↦ (em (y ∈ j '' ball 0 1)).imp (fun h ↦ image_mono hU h) fun h ↦ ⟨hy, h⟩
  rw [hcov] at hT₁
  obtain ⟨T₂, hT₂, hT₂inv⟩ := (IsConvexUnion.of_convex (convex_plBall 2)
    (isCompact_plBall 2)).exists_inverse hT₁
  have hmove : ∀ x ∈ plBall 2, T₁ (j x) = j (Φ (ρ x)) := fun x hx ↦ by
    rw [hT₁D (mem_image_of_mem j hx)]
    simp only [Function.comp_apply, hpj.1 hx]
  have hρball : ρ '' closedBall 0 (1 / 2) = closedBall 0 ε := by
    refine Subset.antisymm ?_ fun y hy ↦ ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [mem_closedBall_zero_iff] at hx ⊢
      obtain ⟨h1, h2⟩ := hρn x (hB (by norm_num) (mem_closedBall_zero_iff.2 hx))
      rcases hx.lt_or_eq with h | h
      exacts [(h1.2 h).le, (h2.2 h).le]
    · obtain ⟨x, hx, rfl⟩ := hρ.bijOn.surjOn (hB (hεR.trans (by norm_num)) hy)
      refine ⟨x, ?_, rfl⟩
      rw [mem_closedBall_zero_iff] at hy ⊢
      obtain ⟨h1, h2⟩ := hρn x hx
      rcases hy.lt_or_eq with h | h
      exacts [(h1.1 h).le, (h2.1 h).le]
  have hsmall' : ∀ x ∈ closedBall (0 : Fin 2 → ℝ) ε, j (Φ x) = τ (S₁ x) := fun x hx ↦ by
    rw [mem_closedBall_zero_iff] at hx
    obtain ⟨h1, -, h3⟩ := hsmall (mem_closedBall_zero_iff.2 (hx.trans (min_le_left _ _)))
    obtain ⟨-, h2, -⟩ := hsmall (mem_closedBall_zero_iff.2
      (((S₁.norm_map x).trans_le hx).trans (min_le_left _ _)))
    rw [h1, h3, h2]
  have hS₁ : S₁ '' closedBall 0 ε = closedBall 0 ε := by simp
  refine ⟨ε, T₂ ∘ τ, ⟨hε, hεR.trans_lt (by norm_num)⟩, hT₂.comp hτ, fun x hx ↦ ?_, ?_, ?_⟩
  · have hxb := plSphere_subset_plBall 1 hx
    have hxP : x ∈ P := ⟨hxb, fun h ↦ by
      obtain ⟨z, hz, rfl⟩ := h
      have := mem_ball_zero_iff.1 (hm (hU hz))
      rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm] at hx
      linarith⟩
    have h := hT₂inv.1 hxb
    rw [hT₁P hxP] at h
    rw [Function.comp_apply, hτs hx]
    exact h
  · have h0 : (0 : Fin 2 → ℝ) ∈ closedBall 0 ε := mem_closedBall_self hε.le
    have h := hmove 0 (hB le_rfl (mem_closedBall_self zero_le_one))
    rw [hρ0, hsmall' 0 h0, map_zero] at h
    rw [Function.comp_apply, ← h, hT₂inv.1 (hDsub (mem_image_of_mem j
      (hB le_rfl (mem_closedBall_self zero_le_one))))]
  · have h : T₁ '' (j '' closedBall 0 (1 / 2)) = τ '' closedBall 0 ε := by
      rw [image_image, image_congr fun x hx ↦ hmove x (hB (by norm_num) hx),
        ← image_image (fun x ↦ j (Φ x)) ρ, hρball, image_congr hsmall', ← image_image τ S₁, hS₁]
    rw [image_comp, ← h, hT₂inv.1.image_image'
      ((image_mono (hB (by norm_num))).trans hDsub)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A bijection which keeps the distance from the origin carries each ball onto itself. -/
theorem image_closedBall_of_norm {f : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hf : BijOn f (plBall 2) (plBall 2)) (hn : ∀ x ∈ plBall 2, ‖f x‖ = ‖x‖) {r : ℝ} (hr : r ≤ 1) :
    f '' closedBall 0 r = closedBall 0 r := by
  have hsub : closedBall (0 : Fin 2 → ℝ) r ⊆ plBall 2 :=
    plBall_eq_closedBall 2 ▸ closedBall_subset_closedBall hr
  refine Subset.antisymm ?_ fun y hy ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rwa [mem_closedBall_zero_iff, hn x (hsub hx), ← mem_closedBall_zero_iff]
  · obtain ⟨x, hx, rfl⟩ := hf.surjOn (hsub hy)
    rw [mem_closedBall_zero_iff, hn x hx, ← mem_closedBall_zero_iff] at hy
    exact mem_image_of_mem f hy

/-- **The loop turning two discs.** -/
theorem exists_twoDisc_loop {S : Set E} {φ : (Fin 3 → ℝ) → E}
    (hφ : IsPiecewiseAffineBijOn φ (plSphere 2) S) {j j' : (Fin 2 → ℝ) → E} {D D' : Set E}
    (hj : IsPiecewiseAffineBijOn j (plBall 2) D) (hD : D ⊆ S)
    (hj' : IsPiecewiseAffineBijOn j' (plBall 2) D') (hD' : D' ⊆ S) (hdisj : Disjoint D D') :
    ∃ H K, IsFamily S H ∧ (∀ x ∈ S, H (x, 0) = x ∧ H (x, 1) = x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, H (j 0, t) = j 0 ∧ H (j' 0, t) = j' 0 ∧
        (fun x ↦ H (x, t)) '' (j '' closedBall 0 (1 / 2)) = j '' closedBall 0 (1 / 2) ∧
        (fun x ↦ H (x, t)) '' (j' '' closedBall 0 (1 / 2)) = j' '' closedBall 0 (1 / 2)) ∧
      IsFamily (plBall 2) K ∧ (∀ x ∈ plBall 2, K (x, 0) = x ∧ K (x, 1) = x) ∧
      (∀ x ∈ plBall 2, ∀ t ∈ Icc (0 : ℝ) 1, ‖K (x, t)‖ = ‖x‖) ∧
      (∀ x ∈ closedBall (0 : Fin 2 → ℝ) (1 / 2), ∀ t ∈ Icc (0 : ℝ) 1,
        H (j x, t) = j (K (x, t))) ∧
      ∀ x ∈ plBall 2, x ≠ 0 →
        Complex.logChange (fun t : unitInterval ↦ toComplex (K (x, (t : ℝ)))) =
          2 * π * Complex.I := by
  have hball : plBall 2 = closedBall (0 : Fin 2 → ℝ) 1 := plBall_eq_closedBall 2
  have hB : ∀ {r : ℝ}, r ≤ 1 → closedBall (0 : Fin 2 → ℝ) r ⊆ plBall 2 := fun h ↦
    hball ▸ closedBall_subset_closedBall h
  have hrim : ∀ {x : Fin 2 → ℝ}, x ∈ plSphere 1 ↔ ‖x‖ = 1 := fun {x} ↦ by
    rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm]
  obtain ⟨ρ, hρ, hρend, hρturn⟩ := exists_rim_turn
  obtain ⟨K, hK, hKend, hKnorm, hKrim⟩ := exists_disc_loop hρ hρend
  -- the other side, with the second disc in standard position
  set C := S \ j '' ball 0 (1 / 2)
  have hC : Ends.IsPLCell 1 C (j '' sphere 0 (1 / 2)) :=
    isPLCell_compl hφ hj hD (by norm_num) (by norm_num)
  have hD'C : D' ⊆ C := fun y hy ↦ ⟨hD' hy, fun ⟨x, hx, e⟩ ↦
    hdisj.le_bot ⟨e ▸ hj.bijOn.mapsTo (hB (by norm_num) (ball_subset_closedBall hx)), hy⟩⟩
  have hD'R : ∀ y ∈ D', y ∉ j '' sphere 0 (1 / 2) := fun y hy ⟨x, hx, e⟩ ↦
    hdisj.le_bot ⟨e ▸ hj.bijOn.mapsTo (hB (by norm_num) (sphere_subset_closedBall hx)), hy⟩
  obtain ⟨χ, χ', hχ, hχ', hχinv, hχs, -⟩ := hC.exists_chart
  obtain ⟨r, T, hr, hT, hTs, hT0, hTr⟩ := exists_standard_disc (j := χ' ∘ j')
    (hχ'.isPiecewiseAffineOn.comp hj'.isPiecewiseAffineOn fun x hx ↦ hD'C (hj'.bijOn.mapsTo hx))
    (hχ'.bijOn.injOn.comp hj'.bijOn.injOn fun x hx ↦ hD'C (hj'.bijOn.mapsTo hx))
    fun x hx ↦ by
      have hy := hj'.bijOn.mapsTo hx
      rw [Function.comp_apply, mem_ball_zero_iff]
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 (hball ▸ hχ'.bijOn.mapsTo (hD'C hy)))
        fun h ↦ hD'R _ hy ?_
      rw [← hχinv.2 (hD'C hy)]
      exact hχs.bijOn.mapsTo (hrim.2 h)
  set χ₂ := χ ∘ T
  have hχ₂ : IsPiecewiseAffineBijOn χ₂ (plBall 2) C := hχ.comp hT
  have hχ₂s : BijOn χ₂ (plSphere 1) (j '' sphere 0 (1 / 2)) :=
    hχs.bijOn.congr fun x hx ↦ by simp only [χ₂, Function.comp_apply, hTs hx, id]
  have hχ₂0 : χ₂ 0 = j' 0 := by
    simp only [χ₂, Function.comp_apply, hT0]
    exact hχinv.2 (hD'C (hj'.bijOn.mapsTo (hB le_rfl (mem_closedBall_self zero_le_one))))
  have hχ₂r : χ₂ '' closedBall 0 r = j' '' closedBall 0 (1 / 2) := by
    have hsub : j' '' closedBall 0 (1 / 2) ⊆ C :=
      ((image_mono (hB (by norm_num))).trans hj'.bijOn.mapsTo.image_subset).trans hD'C
    rw [image_comp, hTr, image_comp, hχinv.2.image_image' hsub]
  obtain ⟨c, hc, hcχ⟩ := (IsConvexUnion.of_convex (convex_plBall 2)
    (isCompact_plBall 2)).exists_inverse hχ₂
  obtain ⟨p, hp, hpj⟩ := (IsConvexUnion.of_convex (convex_plBall 2)
    (isCompact_plBall 2)).exists_inverse hj
  -- the motion of the common rim
  set Q := sphere (0 : Fin 2 → ℝ) (1 / 2)
  have hQ : Q ⊆ plBall 2 := sphere_subset_closedBall.trans (hB (by norm_num))
  have hKQ : IsFamily Q K := by
    refine .of_levels (hK.isPiecewiseAffineOn.mono (prod_mono hQ subset_rfl)) fun t ht ↦ ?_
    have hb := hK.bijOn_level ht
    refine ⟨fun x hx ↦ ?_, hb.injOn.mono hQ, fun y hy ↦ ?_⟩
    · rw [mem_sphere_zero_iff_norm, hKnorm x (hQ hx) t ht, mem_sphere_zero_iff_norm.1 hx]
    · obtain ⟨x, hx, rfl⟩ := hb.surjOn (hQ hy)
      rw [mem_sphere_zero_iff_norm, hKnorm x hx t ht, ← mem_sphere_zero_iff_norm] at hy
      exact mem_image_of_mem _ hy
  have hjQ : MapsTo j Q C := fun x hx ↦ hC.subset (mem_image_of_mem j hx)
  have hcR : ∀ y ∈ j '' Q, c y ∈ plSphere 1 := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := hχ₂s.surjOn hy
    rwa [hcχ.1 (plSphere_subset_plBall 1 hx)]
  have hψ : IsPiecewiseAffineBijOn (c ∘ j) Q (plSphere 1) := by
    refine ⟨hc.isPiecewiseAffineOn.comp (hj.isPiecewiseAffineOn.mono hQ) hjQ, fun x hx ↦
      hcR _ (mem_image_of_mem j hx), (hc.bijOn.injOn.comp (hj.bijOn.injOn.mono hQ) hjQ),
      fun y hy ↦ ?_⟩
    obtain ⟨x, hx, hxy⟩ := hχ₂s.mapsTo hy
    exact ⟨x, hx, by rw [Function.comp_apply, hxy, hcχ.1 (plSphere_subset_plBall 1 hy)]⟩
  have hχD : MapsTo χ₂ (plSphere 1) D := fun y hy ↦ by
    obtain ⟨x, hx, hxy⟩ := hχ₂s.mapsTo hy
    exact hxy ▸ hj.bijOn.mapsTo (hQ hx)
  have hψ' : IsPiecewiseAffineBijOn (p ∘ χ₂) (plSphere 1) Q := by
    refine ⟨hp.isPiecewiseAffineOn.comp
      (hχ₂.isPiecewiseAffineOn.mono (plSphere_subset_plBall 1)) hχD, fun y hy ↦ ?_,
      hp.bijOn.injOn.comp (hχ₂.bijOn.injOn.mono (plSphere_subset_plBall 1)) hχD, fun x hx ↦ ?_⟩
    · obtain ⟨x, hx, hxy⟩ := hχ₂s.mapsTo hy
      rwa [Function.comp_apply, ← hxy, hpj.1 (hQ hx)]
    · exact ⟨c (j x), hcR _ (mem_image_of_mem j hx),
        by rw [Function.comp_apply, hcχ.2 (hjQ hx), hpj.1 (hQ hx)]⟩
  obtain ⟨K₂, hK₂, hK₂end, hK₂norm, hK₂rim⟩ := exists_disc_loop (hKQ.transport hψ hψ')
    fun y hy ↦ by
      obtain ⟨x, hx, hxy⟩ := hχ₂s.mapsTo hy
      have h1 : p (χ₂ y) = x := by rw [← hxy, hpj.1 (hQ hx)]
      simp only [Function.comp_apply, h1, hKend x (hQ hx), hxy,
        hcχ.1 (plSphere_subset_plBall 1 hy), and_self]
  -- the two families
  have hhalf : IsFamily (closedBall 0 (1 / 2)) K := by
    refine .of_levels (hK.isPiecewiseAffineOn.mono (prod_mono (hB (by norm_num)) subset_rfl))
      fun t ht ↦ ?_
    have h := image_closedBall_of_norm (hK.bijOn_level ht) (fun x hx ↦ hKnorm x hx t ht)
      (r := 1 / 2) (by norm_num)
    have h' := ((hK.bijOn_level ht).injOn.mono (hB (r := 1 / 2) (by norm_num))).bijOn_image
    rwa [h] at h'
  set D₂ := j '' closedBall 0 (1 / 2)
  have hjb : IsPiecewiseAffineBijOn j (closedBall 0 (1 / 2)) D₂ :=
    ⟨hj.isPiecewiseAffineOn.mono (hB (by norm_num)),
      (hj.bijOn.injOn.mono (hB (by norm_num))).bijOn_image⟩
  have hpb : IsPiecewiseAffineBijOn p D₂ (closedBall 0 (1 / 2)) :=
    ⟨hp.isPiecewiseAffineOn.mono
      ((image_mono (hB (by norm_num))).trans hj.bijOn.mapsTo.image_subset),
      InvOn.bijOn (f' := j) ⟨hpj.2.mono ((image_mono (hB (by norm_num))).trans
        hj.bijOn.mapsTo.image_subset), hpj.1.mono (hB (by norm_num))⟩
        (by rintro _ ⟨x, hx, rfl⟩; rwa [hpj.1 (hB (by norm_num) hx)]) hjb.bijOn.mapsTo⟩
  have hmeet : D₂ ∩ C = j '' Q := by
    refine Subset.antisymm ?_ (subset_inter (image_mono sphere_subset_closedBall) hjQ.image_subset)
    rintro _ ⟨⟨x, hx, rfl⟩, -, hout⟩
    refine mem_image_of_mem j (mem_sphere_zero_iff_norm.2 ?_)
    exact (mem_closedBall_zero_iff.1 hx).antisymm (not_lt.1 fun h ↦ hout
      (mem_image_of_mem j (mem_ball_zero_iff.2 h)))
  have hagree : ∀ x ∈ Q, ∀ t ∈ Icc (0 : ℝ) 1,
      j (K (p (j x), t)) = χ₂ (K₂ (c (j x), t)) := fun x hx t ht ↦ by
    rw [hK₂rim _ (hcR _ (mem_image_of_mem j hx)) t ht]
    simp only [Function.comp_apply, hcχ.2 (hjQ hx)]
    rw [hcχ.2 (hjQ (by rw [hpj.1 (hQ hx)]; exact (hKQ.bijOn_level ht).mapsTo hx))]
  obtain ⟨H, hH, hH₁, hH₂⟩ := (hhalf.transport hjb hpb).exists_union (hK₂.transport hχ₂ hc)
    ((isCompact_closedBall _ _).image_of_continuousOn hjb.isPiecewiseAffineOn.1).isClosed
    hC.isCompact.isClosed
    (fun y hy t ht ↦ by
      obtain ⟨x, hx, rfl⟩ := hmeet.le hy
      exact hagree x hx t ht)
    fun t ht ↦ by
      rw [hmeet]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz, hzx⟩ := (hKQ.bijOn_level ht).surjOn hx
      refine ⟨j z, mem_image_of_mem j hz, ?_⟩
      simp only [hpj.1 (hQ hz)] at hzx ⊢
      rw [hzx]
  have hcover : D₂ ∪ C = S := Subset.antisymm
    (union_subset ((image_mono (hB (by norm_num))).trans
      (hj.bijOn.mapsTo.image_subset.trans hD)) sdiff_subset)
    fun y hy ↦ (em (y ∈ j '' ball 0 (1 / 2))).imp
      (fun h ↦ image_mono ball_subset_closedBall h) fun h ↦ ⟨hy, h⟩
  rw [hcover] at hH
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hval : ∀ x ∈ closedBall (0 : Fin 2 → ℝ) (1 / 2), ∀ t ∈ Icc (0 : ℝ) 1,
      H (j x, t) = j (K (x, t)) := fun x hx t ht ↦ by
    rw [hH₁ (mk_mem_prod (mem_image_of_mem j hx) ht)]
    simp only [hpj.1 (hB (by norm_num) hx)]
  have hval₂ : ∀ x ∈ plBall 2, ∀ t ∈ Icc (0 : ℝ) 1, H (χ₂ x, t) = χ₂ (K₂ (x, t)) :=
    fun x hx t ht ↦ by
      rw [hH₂ (mk_mem_prod (hχ₂.bijOn.mapsTo hx) ht)]
      simp only [hcχ.1 hx]
  refine ⟨H, K, hH, fun y hy ↦ ?_, fun t ht ↦ ⟨?_, ?_, ?_, ?_⟩, hK, hKend, hKnorm, hval,
    fun x hx hx0 ↦ ?_⟩
  · rcases hcover.ge hy with h | h
    · obtain ⟨x, hx, rfl⟩ := h
      rw [hval x hx 0 h0I, hval x hx 1 h1I, (hKend x (hB (by norm_num) hx)).1,
        (hKend x (hB (by norm_num) hx)).2, and_self]
    · obtain ⟨x, hx, rfl⟩ := hχ₂.bijOn.surjOn h
      rw [hval₂ x hx 0 h0I, hval₂ x hx 1 h1I, (hK₂end x hx).1, (hK₂end x hx).2, and_self]
  · have h := hKnorm 0 (hB le_rfl (mem_closedBall_self zero_le_one)) t ht
    rw [norm_zero, norm_eq_zero] at h
    rw [hval 0 (mem_closedBall_self (by norm_num)) t ht, h]
  · have h0 := hB le_rfl (mem_closedBall_self (zero_le_one' ℝ))
    have h := hK₂norm 0 h0 t ht
    rw [norm_zero, norm_eq_zero] at h
    rw [← hχ₂0, hval₂ 0 h0 t ht, h]
  · rw [image_image, image_congr fun x hx ↦ hval x hx t ht, ← image_image j,
      image_closedBall_of_norm (hK.bijOn_level ht) (fun x hx ↦ hKnorm x hx t ht) (by norm_num)]
  · rw [← hχ₂r, image_image, image_congr fun x hx ↦ hval₂ x (hB hr.2.le hx) t ht,
      ← image_image χ₂,
      image_closedBall_of_norm (hK₂.bijOn_level ht) (fun x hx ↦ hK₂norm x hx t ht) hr.2.le]
  · have hy : ‖x‖⁻¹ • x ∈ plSphere 1 := hrim.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)])
    rw [logChange_eq_logChange_rim hK.isPiecewiseAffineOn.1
      (fun x hx ↦ (hKend x hx).1.trans (hKend x hx).2.symm) hKnorm hx hx0, ← hρturn _ hy]
    exact congrArg Complex.logChange (funext fun t : unitInterval ↦ by rw [hKrim _ hy _ t.2])

end Canon.MarkedSphere
