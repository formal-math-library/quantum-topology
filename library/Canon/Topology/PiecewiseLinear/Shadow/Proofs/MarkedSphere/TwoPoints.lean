/-
Bijections of the plane with compact support fixing two points.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Moves
import Mathlib.Tactic.FieldSimp

/-!
# Bijections of the plane with two marked points

A compactly supported piecewise-linear bijection of the plane is joined to the identity by
shrinking it towards the origin.  The two marked points move on the way; they are carried back by
similarities, cut off far out.  The product of these similarities takes the two points to
themselves, so it is the identity near the origin: the bijection differs by an isotopy fixing the
two points from one which is the identity on any given square.

## Main results

* `Canon.MarkedSphere.exists_shrinking`: the family towards the origin.
* `Canon.MarkedSphere.exists_core_fixing`: the bijection without effect on a given square.
-/

noncomputable section

open Set Topology Metric Filter

namespace Canon.MarkedSphere

/-- The similarity of the plane about the origin which carries `v` to `w`, applied to `z`. -/
def similarity (v w z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![((v 0 * w 0 + v 1 * w 1) * z 0 - (v 0 * w 1 - v 1 * w 0) * z 1) / (v 0 ^ 2 + v 1 ^ 2),
    ((v 0 * w 1 - v 1 * w 0) * z 0 + (v 0 * w 0 + v 1 * w 1) * z 1) / (v 0 ^ 2 + v 1 ^ 2)]

variable {v w z : Fin 2 → ℝ}

/-- The square of the length of a vector other than zero. -/
theorem normSq_pos (hv : v ≠ 0) : 0 < v 0 ^ 2 + v 1 ^ 2 := by
  by_contra! h
  exact hv (funext fun i ↦ by
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)])

/-- It carries `v` to `w`. -/
theorem similarity_self (hv : v ≠ 0) : similarity v w v = w := by
  have := (normSq_pos hv).ne'
  funext i
  fin_cases i <;> simp [similarity] <;> field_simp <;> ring

/-- Carrying a vector to itself is the identity. -/
theorem similarity_refl (hv : v ≠ 0) : similarity v v z = z := by
  have := (normSq_pos hv).ne'
  funext i
  fin_cases i <;> simp [similarity] <;> field_simp <;> ring

/-- Similarities compose. -/
theorem similarity_comp {u : Fin 2 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    similarity v w (similarity u v z) = similarity u w z := by
  have := (normSq_pos hu).ne'
  have := (normSq_pos hv).ne'
  funext i
  fin_cases i <;> simp [similarity] <;> field_simp <;> ring

/-- The difference from the identity. -/
theorem similarity_sub_id (hv : v ≠ 0) : similarity v w z - z = similarity v (w - v) z := by
  have := (normSq_pos hv).ne'
  funext i
  fin_cases i <;> simp [similarity] <;> field_simp <;> ring

/-- The zero vector stays. -/
theorem similarity_zero : similarity v w 0 = 0 := by
  funext i
  fin_cases i <;> simp [similarity]

/-- It is linear. -/
theorem similarity_sub (x y : Fin 2 → ℝ) :
    similarity v w x - similarity v w y = similarity v w (x - y) := by
  funext i
  fin_cases i <;> simp [similarity] <;> ring

/-- The bound by the lengths. -/
theorem norm_similarity_le (hv : v ≠ 0) :
    ‖similarity v w z‖ ≤ 4 * ‖w‖ / ‖v‖ * ‖z‖ := by
  have hN : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hsq : ‖v‖ ^ 2 ≤ v 0 ^ 2 + v 1 ^ 2 := by
    have : ‖v‖ ≤ Real.sqrt (v 0 ^ 2 + v 1 ^ 2) :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦ by
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by fin_cases i <;> simp <;> positivity)
    calc ‖v‖ ^ 2 ≤ Real.sqrt (v 0 ^ 2 + v 1 ^ 2) ^ 2 := pow_le_pow_left₀ hN.le this 2
      _ = _ := Real.sq_sqrt (by positivity)
  have hD : 0 < v 0 ^ 2 + v 1 ^ 2 := normSq_pos hv
  have hprod : ∀ i j, |v i * w j| ≤ ‖v‖ * ‖w‖ := fun i j ↦ by
    rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm w j) (norm_nonneg _) (norm_nonneg _)
  have hc : |v 0 * w 0 + v 1 * w 1| ≤ 2 * (‖v‖ * ‖w‖) :=
    (abs_add_le _ _).trans (by linarith [hprod 0 0, hprod 1 1])
  have hs : |v 0 * w 1 - v 1 * w 0| ≤ 2 * (‖v‖ * ‖w‖) :=
    (abs_sub _ _).trans (by linarith [hprod 0 1, hprod 1 0])
  have hz : ∀ i, |z i| ≤ ‖z‖ := fun i ↦ (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm z i)
  have key : ∀ a b : ℝ, |a| ≤ 2 * (‖v‖ * ‖w‖) → |b| ≤ 2 * (‖v‖ * ‖w‖) → ∀ x y : ℝ,
      |x| ≤ ‖z‖ → |y| ≤ ‖z‖ →
      |(a * x + b * y) / (v 0 ^ 2 + v 1 ^ 2)| ≤ 4 * ‖w‖ / ‖v‖ * ‖z‖ := fun a b ha hb x y hx hy ↦ by
    rw [abs_div, abs_of_pos hD]
    have h1 : |a * x + b * y| ≤ 4 * (‖v‖ * ‖w‖) * ‖z‖ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      nlinarith [mul_le_mul ha hx (abs_nonneg _) (by positivity),
        mul_le_mul hb hy (abs_nonneg _) (by positivity)]
    calc |a * x + b * y| / (v 0 ^ 2 + v 1 ^ 2) ≤ 4 * (‖v‖ * ‖w‖) * ‖z‖ / ‖v‖ ^ 2 :=
          div_le_div₀ (by positivity) h1 (by positivity) hsq
      _ = _ := by field_simp
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  rw [Real.norm_eq_abs]
  fin_cases i
  · have := key _ (-(v 0 * w 1 - v 1 * w 0)) hc (by rwa [abs_neg]) _ _ (hz 0) (hz 1)
    rw [neg_mul, ← sub_eq_add_neg] at this
    simpa [similarity] using this
  · simpa [similarity] using key _ _ hs hc _ _ (hz 0) (hz 1)

/-- The similarity after a translation as an affine map. -/
theorem exists_affine_similarity (v w p p' : Fin 2 → ℝ) :
    ∃ u : (Fin 2 → ℝ) →ᴬ[ℝ] (Fin 2 → ℝ), ∀ x, u x = p' + similarity v w (x - p) - x := by
  let L : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ :=
    { toFun := similarity v w
      map_add' := fun x y ↦ by funext i; fin_cases i <;> simp [similarity] <;> ring
      map_smul' := fun c x ↦ by funext i; fin_cases i <;> simp [similarity] <;> ring }
  refine ⟨(L - LinearMap.id).toContinuousLinearMap.toContinuousAffineMap +
    ContinuousAffineMap.const ℝ _ (p' - similarity v w p), fun x ↦ ?_⟩
  simp only [ContinuousAffineMap.coe_add, Pi.add_apply, ContinuousAffineMap.coe_const,
    Function.const_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
    LinearMap.coe_toContinuousLinearMap', LinearMap.sub_apply, LinearMap.id_apply,
    ← similarity_sub x p]
  show similarity v w x - x + _ = _
  abel

variable {R : ℝ} {e : (Fin 2 → ℝ) → Fin 2 → ℝ}

/-- A bijection of a cube which is the identity outside is one of every larger cube. -/
theorem bijOn_larger (he : BijOn e (closedBall 0 R) (closedBall 0 R))
    (hout : ∀ x, R ≤ ‖x‖ → e x = x) {R' : ℝ} (hR' : R ≤ R') :
    BijOn e (closedBall 0 R') (closedBall 0 R') := by
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, fun y hy ↦ ?_⟩
  · rcases le_total ‖x‖ R with h | h
    · exact closedBall_subset_closedBall hR' (he.mapsTo (mem_closedBall_zero_iff.2 h))
    · rwa [hout x h]
  · by_cases h1 : ‖x‖ ≤ R <;> by_cases h2 : ‖y‖ ≤ R
    · exact he.injOn (mem_closedBall_zero_iff.2 h1) (mem_closedBall_zero_iff.2 h2) hxy
    · have hm := mem_closedBall_zero_iff.1 (he.mapsTo (mem_closedBall_zero_iff.2 h1))
      rw [hxy, hout y (le_of_not_ge h2)] at hm
      exact absurd hm h2
    · have hm := mem_closedBall_zero_iff.1 (he.mapsTo (mem_closedBall_zero_iff.2 h2))
      rw [← hxy, hout x (le_of_not_ge h1)] at hm
      exact absurd hm h1
    · rwa [hout x (le_of_not_ge h1), hout y (le_of_not_ge h2)] at hxy
  · by_cases h : ‖y‖ ≤ R
    · obtain ⟨x, hx, rfl⟩ := he.surjOn (mem_closedBall_zero_iff.2 h)
      exact ⟨x, closedBall_subset_closedBall hR' hx, rfl⟩
    · exact ⟨y, hy, hout y (le_of_not_ge h)⟩

/-- **Shrinking towards the origin.** -/
theorem exists_shrinking (he : IsPiecewiseAffineBijOn e (closedBall 0 R) (closedBall 0 R))
    (hout : ∀ x, R ≤ ‖x‖ → e x = x) (hR : 0 < R) :
    ∃ H : (Fin 2 → ℝ) × ℝ → Fin 2 → ℝ, (∀ x, H (x, 0) = x) ∧ (∀ x, H (x, 1) = e x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, R ≤ ‖x‖ → H (x, t) = x) ∧
      (∀ t, t ≠ 0 → ∀ x, H (x, t) = t • e (t⁻¹ • x)) ∧
      ∀ R', R ≤ R' → IsFamily (closedBall 0 R') H := by
  classical
  set ψ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ e x - x
  have hψ0 : ∀ x, R ≤ ‖x‖ → ψ x = 0 := fun x hx ↦ by simp [ψ, hout x hx]
  have hψpl : IsPiecewiseAffineOn ψ (closedBall 0 R) :=
    affineOn_sub he.isPiecewiseAffineOn
      (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ _) _)
  obtain ⟨A, hA, hAψ⟩ := hψpl.exists_finite_selection (isCompact_closedBall 0 R)
  have hsel : ∀ x, ∃ a ∈ insert 0 A, ψ x = a x := fun x ↦ by
    by_cases h : ‖x‖ ≤ R
    · obtain ⟨a, ha, hax⟩ := hAψ x (mem_closedBall_zero_iff.2 h)
      exact ⟨a, mem_insert_of_mem _ ha, hax⟩
    · exact ⟨0, mem_insert _ _, by simp [hψ0 x (le_of_not_ge h)]⟩
  have hψc : Continuous ψ := by
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    have h1 : ContinuousOn ψ {y | R ≤ ‖y‖} := continuousOn_const.congr fun y hy ↦ hψ0 y hy
    have h2 := hψpl.1.union_of_isClosed h1 isClosed_closedBall
      (isClosed_le continuous_const continuous_norm)
    have : closedBall (0 : Fin 2 → ℝ) R ∪ {y | R ≤ ‖y‖} = univ :=
      eq_univ_of_forall fun y ↦ (le_total ‖y‖ R).imp mem_closedBall_zero_iff.2 id
    rw [this] at h2
    exact h2.continuousAt univ_mem
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin 2 → ℝ) R).exists_bound_of_continuousOn hψpl.1
  have hbound : ∀ x, ‖ψ x‖ ≤ max C 0 := fun x ↦ by
    rcases le_total ‖x‖ R with h | h
    · exact (hC x (mem_closedBall_zero_iff.2 h)).trans (le_max_left _ _)
    · simp [hψ0 x h]
  set Φ : (Fin 2 → ℝ) × ℝ → Fin 2 → ℝ := fun z ↦ z.2 • ψ (z.2⁻¹ • z.1)
  have hΦc : Continuous Φ := by
    refine continuous_iff_continuousAt.2 fun z ↦ ?_
    by_cases hz : z.2 = 0
    · show Tendsto Φ (𝓝 z) (𝓝 (Φ z))
      rw [show Φ z = 0 by simp [Φ, hz]]
      refine squeeze_zero_norm (a := fun y : (Fin 2 → ℝ) × ℝ ↦ |y.2| * max C 0) (fun y ↦ ?_) ?_
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hbound _) (abs_nonneg _)
      · exact ((continuous_snd.abs.mul continuous_const).tendsto' z 0 (by simp [hz]) :
          Tendsto (fun y : (Fin 2 → ℝ) × ℝ ↦ |y.2| * max C 0) (𝓝 z) (𝓝 0))
    · exact continuousAt_snd.smul
        (hψc.continuousAt.comp ((continuousAt_snd.inv₀ hz).smul continuousAt_fst))
  let lift : ((Fin 2 → ℝ) →ᴬ[ℝ] Fin 2 → ℝ) → (((Fin 2 → ℝ) × ℝ) →ᴬ[ℝ] Fin 2 → ℝ) := fun a ↦
    (a.contLinear.comp (ContinuousLinearMap.fst ℝ _ ℝ) +
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ).smulRight (a 0)).toContinuousAffineMap
  have hΦpl : ∀ s, IsPiecewiseAffineOn Φ s := fun s ↦ by
    refine isPiecewiseAffineOn_of_selection hΦc.continuousOn (insert 0 (lift '' insert 0 A))
      (((hA.insert _).image _).insert _) fun z _ ↦ ?_
    by_cases hz : z.2 = 0
    · exact ⟨0, mem_insert _ _, by simp [Φ, hz]⟩
    · obtain ⟨a, ha, hax⟩ := hsel (z.2⁻¹ • z.1)
      refine ⟨lift a, mem_insert_of_mem _ (mem_image_of_mem _ ha), ?_⟩
      simp only [Φ, hax, lift, ContinuousLinearMap.coe_toContinuousAffineMap,
        add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_snd']
      rw [congrFun a.decomp (z.2⁻¹ • z.1)]
      simp [smul_smul, hz]
  refine ⟨fun z ↦ z.1 + Φ z, fun x ↦ by simp [Φ], fun x ↦ by simp [Φ, ψ], fun t ht x hx ↦ ?_,
    fun t ht x ↦ by simp [Φ, ψ, smul_sub, smul_smul, ht],
    fun R' hR' ↦ .of_levels (affineOn_add
      (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ).toContinuousAffineMap _) (hΦpl _)) fun t ht ↦ ?_⟩
  · rcases ht.1.eq_or_lt with rfl | h
    · simp [Φ]
    · have : R ≤ ‖t⁻¹ • x‖ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, le_inv_mul_iff₀ h]
        nlinarith [ht.2]
      simp [Φ, hψ0 _ this]
  · rcases ht.1.eq_or_lt with rfl | h
    · exact (bijOn_id _).congr fun x _ ↦ by simp [Φ]
    · have hb := bijOn_larger he.bijOn hout (R' := R' / t)
        (by rw [le_div_iff₀ h]; nlinarith [ht.2])
      have hmem : ∀ x : Fin 2 → ℝ, x ∈ closedBall (0 : Fin 2 → ℝ) R' ↔
          t⁻¹ • x ∈ closedBall (0 : Fin 2 → ℝ) (R' / t) := fun x ↦ by
        simp [norm_smul, abs_of_pos h, inv_mul_eq_div, div_le_div_iff_of_pos_right h]
      have heq : ∀ x : Fin 2 → ℝ, x + Φ (x, t) = t • e (t⁻¹ • x) := fun x ↦ by
        simp [Φ, ψ, smul_sub, smul_smul, h.ne']
      simp only [heq]
      refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, fun y hy ↦ ?_⟩
      · rw [hmem, smul_smul, inv_mul_cancel₀ h.ne', one_smul]
        exact hb.mapsTo ((hmem x).1 hx)
      · exact smul_right_injective _ (inv_ne_zero h.ne')
          (hb.injOn ((hmem x).1 hx) ((hmem y).1 hy) (smul_right_injective _ h.ne' hxy))
      · obtain ⟨x, hx, hxy⟩ := hb.surjOn ((hmem y).1 hy)
        refine ⟨t • x, (hmem _).2 ?_, ?_⟩
        · rwa [smul_smul, inv_mul_cancel₀ h.ne', one_smul]
        · simp only
          rw [smul_smul, inv_mul_cancel₀ h.ne', one_smul, hxy, smul_smul,
            mul_inv_cancel₀ h.ne', one_smul]

/-- The moves taking two points `a`, `b` a little way. -/
theorem push_lipschitz (ρ : ℝ) (a b u u' : Fin 2 → ℝ) (x y : Fin 2 → ℝ) :
    ‖(clamp (tent (1 / 8) ρ a x) u + clamp (tent (1 / 8) ρ b x) u') -
        (clamp (tent (1 / 8) ρ a y) u + clamp (tent (1 / 8) ρ b y) u')‖ ≤ 1 / 4 * ‖x - y‖ := by
  rw [add_sub_add_comm]
  refine (norm_add_le _ _).trans ?_
  have h : ∀ c w : Fin 2 → ℝ,
      ‖clamp (tent (1 / 8) ρ c x) w - clamp (tent (1 / 8) ρ c y) w‖ ≤ 1 / 8 * ‖x - y‖ := fun c w ↦
    (norm_clamp_sub_le _ _ _ _).trans (max_le (abs_tent_sub_le (by norm_num) ρ c x y)
      (by simp only [sub_self, norm_zero]; positivity))
  linarith [h a u, h b u']

/-- The displacement pushing `a` by `u` and `b` by `u'`. -/
def pairPush (ρ : ℝ) (a b u u' x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  clamp (tent (1 / 8) ρ a x) u + clamp (tent (1 / 8) ρ b x) u'

variable {ρ M R' : ℝ} {a b a' b' : Fin 2 → ℝ}

/-- Out of reach nothing is pushed. -/
theorem pairPush_eq_zero {x : Fin 2 → ℝ} (ha : ρ ≤ 1 / 8 * ‖x - a‖) (hb : ρ ≤ 1 / 8 * ‖x - b‖)
    (u u' : Fin 2 → ℝ) : pairPush ρ a b u u' x = 0 := by
  rw [pairPush, tent_eq_zero ha, tent_eq_zero hb, clamp_zero, clamp_zero, add_zero]

/-- The pushed points. -/
theorem pairPush_apply (hρ : 0 ≤ ρ) (hab : ρ ≤ 1 / 8 * ‖a - b‖) {u u' : Fin 2 → ℝ} (hu : ‖u‖ ≤ ρ)
    (hu' : ‖u'‖ ≤ ρ) : pairPush ρ a b u u' a = u ∧ pairPush ρ a b u u' b = u' := by
  constructor
  · rw [pairPush, tent_self hρ, tent_eq_zero hab, clamp_zero, add_zero, clamp_eq_self hu]
  · rw [pairPush, tent_eq_zero (by rwa [norm_sub_rev]), tent_self hρ, clamp_zero, zero_add,
      clamp_eq_self hu']

/-- Moving pushes are piecewise affine. -/
theorem affineOn_pairPush {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    (ρ : ℝ) (a b : Fin 2 → ℝ) {u u' x : E → Fin 2 → ℝ} (hu : IsPiecewiseAffineOn u s)
    (hu' : IsPiecewiseAffineOn u' s) (hx : IsPiecewiseAffineOn x s) :
    IsPiecewiseAffineOn (fun z ↦ pairPush ρ a b (u z) (u' z) (x z)) s :=
  affineOn_add (affineOn_clamp (affineOn_tent _ _ (Ends.isPiecewiseAffineOn_const a _) hx) hu)
    (affineOn_clamp (affineOn_tent _ _ (Ends.isPiecewiseAffineOn_const b _) hx) hu')

/-- Two points carried back to their places along a family: what is left is isotopic to the
identity. -/
theorem exists_pushed_back {S : Set (Fin 2 → ℝ)} (hS : S = closedBall 0 R')
    {H : (Fin 2 → ℝ) × ℝ → Fin 2 → ℝ}
    (hfam : IsFamily S H) (hout : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, R' ≤ ‖x‖ → H (x, t) = x)
    {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) {p q : Fin 2 → ℝ}
    (hp : p ∈ S) (hq : q ∈ S) (hρ : 0 ≤ ρ) (hab : ρ ≤ 1 / 8 * ‖H (p, s) - H (q, s)‖)
    (haR : 8 * ρ + ‖H (p, s)‖ ≤ R') (hbR : 8 * ρ + ‖H (q, s)‖ ≤ R')
    (hclose : ∀ t ∈ Icc (0 : ℝ) 1, ‖H (p, s + t * (s' - s)) - H (p, s)‖ ≤ ρ ∧
      ‖H (q, s + t * (s' - s)) - H (q, s)‖ ≤ ρ) :
    ∃ B B' G₀ : (Fin 2 → ℝ) → Fin 2 → ℝ, InvOn B' B S S ∧ MapsTo B' S S ∧
      (∀ x, B x = x + pairPush ρ (H (p, s)) (H (q, s)) (H (p, s') - H (p, s))
        (H (q, s') - H (q, s)) x) ∧
      (∀ x ∈ S, H (G₀ x, s) = x) ∧
      IsotopicToId S ({p, q} ∪ {x | R' ≤ ‖x‖}) fun x ↦ G₀ (B' (H (x, s'))) := by
  subst hS
  set S := closedBall (0 : Fin 2 → ℝ) R'
  have hSu : IsConvexUnion S := isConvexUnion_closedBall R'
  set push : (Fin 2 → ℝ) × ℝ → Fin 2 → ℝ := fun z ↦ pairPush ρ (H (p, s)) (H (q, s))
    (H (p, s + z.2 * (s' - s)) - H (p, s)) (H (q, s + z.2 * (s' - s)) - H (q, s)) z.1
  have hrep := hfam.reparam hs hs'
  have hγ : ∀ x ∈ S, IsPiecewiseAffineOn (fun z : (Fin 2 → ℝ) × ℝ ↦ H (x, s + z.2 * (s' - s)))
      (S ×ˢ Icc 0 1) := fun x hx ↦
    (hrep.isPiecewiseAffineOn.comp (isPiecewiseAffineOn_continuousAffineMap
      ((ContinuousAffineMap.const ℝ ((Fin 2 → ℝ) × ℝ) x).prod
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ).toContinuousAffineMap) (S ×ˢ Icc 0 1))
      fun z hz ↦ mk_mem_prod hx hz.2).congr fun z _ ↦ rfl
  have hfst : IsPiecewiseAffineOn (fun z : (Fin 2 → ℝ) × ℝ ↦ z.1) (S ×ˢ Icc 0 1) :=
    isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ).toContinuousAffineMap _
  have hfar : ∀ x : Fin 2 → ℝ, R' ≤ ‖x‖ → ∀ c : Fin 2 → ℝ, 8 * ρ + ‖c‖ ≤ R' →
      ρ ≤ 1 / 8 * ‖x - c‖ := fun x hx c hc ↦ by linarith [norm_sub_norm_le x c]
  have hu : ∀ x ∈ S, IsPiecewiseAffineOn
      (fun z : (Fin 2 → ℝ) × ℝ ↦ H (x, s + z.2 * (s' - s)) - H (x, s)) (S ×ˢ Icc 0 1) := fun x hx ↦
    affineOn_sub (hγ x hx) (Ends.isPiecewiseAffineOn_const (H (x, s)) _)
  have hpushpl : IsPiecewiseAffineOn push (S ×ˢ Icc 0 1) := by
    exact affineOn_pairPush ρ (H (p, s)) (H (q, s)) (hu p hp) (hu q hq) hfst
  have hpush0 : ∀ t, ∀ x, R' ≤ ‖x‖ → push (x, t) = 0 := fun t x hx ↦
    pairPush_eq_zero (hfar x hx _ haR) (hfar x hx _ hbR) _ _
  have hpushlip : ∀ t x y, ‖push (x, t) - push (y, t)‖ ≤ 1 / 4 * ‖x - y‖ := fun t x y ↦
    push_lipschitz ρ (H (p, s)) (H (q, s)) _ _ x y
  have hB : IsFamily S fun z ↦ z.1 + push z :=
    isFamily_add (ψ := push) (k := 1 / 4) (by norm_num) (by norm_num) hpushpl
      (fun t _ ↦ hpushlip t) fun t _ ↦ hpush0 t
  obtain ⟨B', hB'fam, hB'B⟩ := hB.exists_inverse hSu
  obtain ⟨G₀, hG₀, hG₀inv⟩ := hSu.exists_inverse (hfam.isPiecewiseAffineBijOn_level hs)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hB'0 : ∀ x ∈ S, B' (x, 0) = x := fun x hx ↦ by
    have := (hB'B x hx 0 (left_mem_Icc.2 zero_le_one)).1
    rwa [show push (x, 0) = 0 by simp [push, pairPush, clamp_zero_right (tent_nonneg _ _ _ _)],
      add_zero] at this
  refine ⟨fun x ↦ x + push (x, 1), fun x ↦ B' (x, 1), G₀,
    ⟨fun x hx ↦ (hB'B x hx 1 h1).1, fun x hx ↦ (hB'B x hx 1 h1).2⟩,
    (hB'fam.bijOn_level h1).mapsTo, fun x ↦ by simp [push], fun x hx ↦ hG₀inv.2 hx, ?_⟩
  refine ((hB'fam.comp hrep).isotopicToId (A := {p, q} ∪ {x | R' ≤ ‖x‖}) hG₀ (fun x hx ↦ ?_)
    fun x hx t ht ↦ ?_).congr fun x _ ↦ by simp
  · simp only [zero_mul, add_zero]
    rw [hB'0 _ ((hfam.bijOn_level hs).mapsTo hx)]
    exact hG₀inv.1 hx
  · simp only [zero_mul, add_zero]
    rw [hB'0 _ ((hfam.bijOn_level hs).mapsTo hx.2)]
    obtain ⟨e1, e2⟩ := pairPush_apply hρ hab (hclose t ht).1 (hclose t ht).2
    rcases hx.1 with (rfl | rfl) | hx'
    · have := (hB'B _ ((hfam.bijOn_level hs).mapsTo hp) t ht).1
      simp only [push] at this
      rwa [e1, add_sub_cancel] at this
    · have := (hB'B _ ((hfam.bijOn_level hs).mapsTo hq) t ht).1
      simp only [push] at this
      rwa [e2, add_sub_cancel] at this
    · have hst := (convex_Icc (0 : ℝ) 1).add_smul_sub_mem hs hs' ht
      rw [smul_eq_mul] at hst
      rw [hout _ hst x hx', hout s hs x hx']
      have := (hB'B x hx.2 t ht).1
      rwa [hpush0 t x hx', add_zero] at this

/-- The similarity carrying a pair of points to a near pair, cut off far out, differs from the
push of the two points by an isotopy. -/
theorem exists_cutoff_similarity {S : Set (Fin 2 → ℝ)} (hS : S = closedBall 0 R') {R₀ : ℝ}
    (hne : b - a ≠ 0) (hclose : ‖a' - a‖ ≤ ρ ∧ ‖b' - b‖ ≤ ρ) (hρ : 32 * ρ ≤ ‖b - a‖)
    (hab : ρ ≤ 1 / 8 * ‖a - b‖) (haR : ‖a‖ ≤ R₀) (hbR : ‖b‖ ≤ R₀) (hM : ρ + R₀ ≤ M)
    (hMR : 4 * M ≤ R') (ha8 : 8 * ρ + ‖a‖ ≤ R') (hb8 : 8 * ρ + ‖b‖ ≤ R') :
    ∃ E E', IsPiecewiseAffineBijOn E S S ∧ IsPiecewiseAffineBijOn E' S S ∧ InvOn E' E S S ∧
      (∀ x, ‖x‖ ≤ R₀ → E x = a' + similarity (b - a) (b' - a') (x - a)) ∧
      (∀ x, R' ≤ ‖x‖ → E x = x) ∧
      IsotopicToId S ({a, b} ∪ {x | R' ≤ ‖x‖})
        fun x ↦ E' (x + pairPush ρ a b (a' - a) (b' - b) x) := by
  subst hS
  set S := closedBall (0 : Fin 2 → ℝ) R'
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hclose.1
  obtain ⟨u, hu⟩ := exists_affine_similarity (b - a) (b' - a') a a'
  have hslope : 4 * ‖b' - a' - (b - a)‖ / ‖b - a‖ ≤ 1 / 4 := by
    rw [div_le_iff₀ (norm_pos_iff.2 hne)]
    have : ‖b' - a' - (b - a)‖ ≤ ρ + ρ := by
      rw [sub_sub_sub_comm]
      exact (norm_sub_le _ _).trans (add_le_add hclose.2 hclose.1)
    linarith
  have hulip : ∀ x y, ‖u x - u y‖ ≤ 1 / 4 * ‖x - y‖ := fun x y ↦ by
    have : u x - u y = similarity (b - a) (b' - a' - (b - a)) (x - y) := by
      rw [hu, hu, ← similarity_sub_id hne, ← sub_sub_sub_cancel_right x y a,
        ← similarity_sub (x - a) (y - a)]
      abel
    rw [this]
    exact (norm_similarity_le hne).trans (mul_le_mul_of_nonneg_right hslope (norm_nonneg _))
  have hua : u a = a' - a := by rw [hu, sub_self, similarity_zero, add_zero]
  set ψe : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ clamp (tent (1 / 4) M 0 x) (u x)
  have hψeR : ∀ x, R' ≤ ‖x‖ → ψe x = 0 := fun x hx ↦ by
    simp only [ψe]
    rw [tent_eq_zero (by rw [sub_zero]; linarith), clamp_zero]
  have hψelip : ∀ x y, ‖ψe x - ψe y‖ ≤ 1 / 4 * ‖x - y‖ := fun x y ↦
    (norm_clamp_sub_le _ _ _ _).trans
      (max_le (abs_tent_sub_le (by norm_num) M 0 x y) (hulip x y))
  have hid : IsPiecewiseAffineOn (fun x : Fin 2 → ℝ ↦ x) S :=
    isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ _) _
  have hψepl : IsPiecewiseAffineOn ψe S :=
    affineOn_clamp (affineOn_tent _ _ (Ends.isPiecewiseAffineOn_const 0 _) hid)
      (isPiecewiseAffineOn_continuousAffineMap u _)
  have hcore : ∀ x, ‖x‖ ≤ R₀ → ψe x = u x := fun x hx ↦ by
    refine clamp_eq_self ?_
    have hxa : ‖x - a‖ ≤ R₀ + R₀ := (norm_sub_le _ _).trans (add_le_add hx haR)
    have h2 := le_tent (1 / 4) M 0 x
    rw [sub_zero] at h2
    have h3 := norm_le_norm_add_norm_sub' (u x) (u a)
    have h4 : ‖u a‖ ≤ ρ := hua ▸ hclose.1
    have := hulip x a
    linarith [norm_nonneg x]
  have hE := isPiecewiseAffineBijOn_displacement (by norm_num) (by norm_num) hψepl hψelip hψeR
  obtain ⟨E', hE', hE'inv⟩ := (isConvexUnion_closedBall R').exists_inverse hE
  have hfar : ∀ x : Fin 2 → ℝ, R' ≤ ‖x‖ → ∀ c : Fin 2 → ℝ, 8 * ρ + ‖c‖ ≤ R' →
      ρ ≤ 1 / 8 * ‖x - c‖ := fun x hx c hc ↦ by linarith [norm_sub_norm_le x c]
  refine ⟨_, E', hE, hE', hE'inv, fun x hx ↦ by rw [hcore x hx, hu]; abel,
    fun x hx ↦ by rw [hψeR x hx, add_zero], ?_⟩
  refine isotopicToId_add_pair hψepl
    (affineOn_pairPush ρ a b (Ends.isPiecewiseAffineOn_const _ _)
      (Ends.isPiecewiseAffineOn_const _ _) hid) hψelip (push_lipschitz _ _ _ _ _) hψeR
    (fun x hx ↦ pairPush_eq_zero (hfar x hx a ha8) (hfar x hx b hb8) _ _) ?_ hE'
    fun x hx ↦ hE'inv.1 hx
  obtain ⟨e1, e2⟩ := pairPush_apply hρ0 hab hclose.1 hclose.2
  rintro x (rfl | rfl)
  · rw [hcore _ haR, e1, hua]
  · rw [hcore _ hbR, e2, hu, similarity_self hne, add_sub_cancel]

/-- **Two marked points in the plane.**  A bijection with compact support fixing two points is,
up to an isotopy fixing them, the identity on a given square. -/
theorem exists_core_fixing (he : IsPiecewiseAffineBijOn e (closedBall 0 R) (closedBall 0 R))
    (hout : ∀ x, R ≤ ‖x‖ → e x = x) (hR : 0 < R) {p q : Fin 2 → ℝ} (hpq : p ≠ q)
    (hp : e p = p) (hq : e q = q) (r : ℝ) :
    ∃ R' T T', R ≤ R' ∧ r ≤ R' ∧
      IsPiecewiseAffineBijOn T (closedBall 0 R') (closedBall 0 R') ∧
      IsPiecewiseAffineBijOn T' (closedBall 0 R') (closedBall 0 R') ∧
      InvOn T' T (closedBall (0 : Fin 2 → ℝ) R') (closedBall 0 R') ∧
      (∀ x, ‖x‖ ≤ r → T x = x) ∧ (∀ x, R' ≤ ‖x‖ → T x = x) ∧
      IsotopicToId (closedBall 0 R') ({p, q} ∪ {x | R' ≤ ‖x‖}) fun x ↦ T' (e x) := by
  obtain ⟨H, hH0, hH1, hHout, -, hHfam⟩ := exists_shrinking he hout hR
  set γp : ℝ → Fin 2 → ℝ := fun t ↦ H (p, t)
  set γq : ℝ → Fin 2 → ℝ := fun t ↦ H (q, t)
  set Q := max R (max ‖p‖ ‖q‖)
  have hpQ : p ∈ closedBall (0 : Fin 2 → ℝ) Q := mem_closedBall_zero_iff.2 (by simp [Q])
  have hqQ : q ∈ closedBall (0 : Fin 2 → ℝ) Q := mem_closedBall_zero_iff.2 (by simp [Q])
  have hcont : ∀ x ∈ closedBall (0 : Fin 2 → ℝ) Q,
      ContinuousOn (fun t ↦ H (x, t)) (Icc (0 : ℝ) 1) := fun x hx ↦
    (hHfam Q (le_max_left _ _)).isPiecewiseAffineOn.1.comp
      (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ mk_mem_prod hx ht
  -- the least distance of the two paths
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one (α := ℝ)))
    ((hcont p hpQ).sub (hcont q hqQ)).norm
  set D := ‖γp t₀ - γq t₀‖ with hD
  have hD0 : 0 < D := norm_pos_iff.2 <| sub_ne_zero.2 fun h ↦ hpq
    (((hHfam Q (le_max_left _ _)).bijOn_level ht₀).injOn hpQ hqQ h)
  have hsep : ∀ t ∈ Icc (0 : ℝ) 1, D ≤ ‖γp t - γq t‖ := fun t ht ↦ hmin ht
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 0 < N ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |s - t| ≤ 1 / N → ‖γp s - γp t‖ ≤ D / 32 ∧ ‖γq s - γq t‖ ≤ D / 32 := by
    have huc := fun x hx ↦
      isCompact_Icc.uniformContinuousOn_of_continuous (hcont x hx)
    obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.uniformContinuousOn_iff_le.1 (huc p hpQ) (D / 32) (by linarith)
    obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.uniformContinuousOn_iff_le.1 (huc q hqQ) (D / 32) (by linarith)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hδ₁ hδ₂)
    refine ⟨N + 1, N.succ_pos, fun s hs t ht hst ↦ ?_⟩
    have hst' : dist s t ≤ min δ₁ δ₂ := by
      rw [Real.dist_eq]
      exact hst.trans (by push_cast; exact hN.le)
    exact ⟨(dist_eq_norm (γp s) (γp t)).symm.le.trans (h₁ s hs t ht (hst'.trans (min_le_left _ _))),
      (dist_eq_norm (γq s) (γq t)).symm.le.trans (h₂ s hs t ht (hst'.trans (min_le_right _ _)))⟩
  obtain ⟨hN0, hstep⟩ := hN
  obtain ⟨Cp, hCp⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont p hpQ)
  obtain ⟨Cq, hCq⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont q hqQ)
  set C := max (max Cp Cq) (max ‖p‖ ‖q‖)
  have hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖γp t‖ ≤ C ∧ ‖γq t‖ ≤ C := fun t ht ↦
    ⟨(hCp t ht).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (hCq t ht).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  have hC0 : 0 ≤ C := (norm_nonneg p).trans ((le_max_left _ _).trans (le_max_right _ _))
  set v₀ := q - p
  have hv₀ : v₀ ≠ 0 := sub_ne_zero.2 hpq.symm
  set r₁ := max r (max ‖p‖ ‖q‖)
  have hr₁ : 0 ≤ r₁ := (norm_nonneg p).trans ((le_max_left _ _).trans (le_max_right _ _))
  set R₀ := C + 8 * C / ‖v₀‖ * (r₁ + C)
  have hR₀ : C ≤ R₀ := le_add_of_nonneg_right (by positivity)
  set M := D / 32 + R₀
  set R' := max (max R r₁) (max (4 * M) (C + D))
  have hRR' : R ≤ R' := (le_max_left _ _).trans (le_max_left _ _)
  have hrR' : r₁ ≤ R' := (le_max_right _ _).trans (le_max_left _ _)
  have hMR' : 4 * M ≤ R' := (le_max_left _ _).trans (le_max_right _ _)
  have hCR' : C + D ≤ R' := (le_max_right _ _).trans (le_max_right _ _)
  set S := closedBall (0 : Fin 2 → ℝ) R'
  have hS : IsConvexUnion S := isConvexUnion_closedBall R'
  have hfam : IsFamily S H := hHfam R' hRR'
  have hpS : p ∈ S := mem_closedBall_zero_iff.2
    (((le_max_left _ _).trans (le_max_right r _)).trans hrR')
  have hqS : q ∈ S := mem_closedBall_zero_iff.2
    (((le_max_right _ _).trans (le_max_right r _)).trans hrR')
  set τ : ℕ → ℝ := fun i ↦ (i : ℝ) / N
  have hτ : ∀ i ≤ N, τ i ∈ Icc (0 : ℝ) 1 := fun i hi ↦
    ⟨by positivity, (div_le_one (by exact_mod_cast hN0)).2 (by exact_mod_cast hi)⟩
  set P : ℕ → (Fin 2 → ℝ) → Fin 2 → ℝ := fun i x ↦
    γp (τ i) + similarity v₀ (γq (τ i) - γp (τ i)) (x - p)
  suffices key : ∀ i ≤ N, ∃ T T', IsPiecewiseAffineBijOn T S S ∧ IsPiecewiseAffineBijOn T' S S ∧
      InvOn T' T S S ∧ (∀ x, ‖x‖ ≤ r₁ → T x = P i x) ∧ (∀ x, R' ≤ ‖x‖ → T x = x) ∧
      IsotopicToId S ({p, q} ∪ {x | R' ≤ ‖x‖}) fun x ↦ T' (H (x, τ i)) by
    obtain ⟨T, T', hT, hT', hinv, hTr, hTout, hiso⟩ := key N le_rfl
    have h1 : τ N = 1 := div_self (by exact_mod_cast hN0.ne')
    refine ⟨R', T, T', hRR', (le_max_left _ _).trans hrR', hT, hT', hinv, fun x hx ↦ ?_, hTout,
      hiso.congr fun x _ ↦ by simp only [h1, hH1]⟩
    rw [hTr x (hx.trans (le_max_left _ _))]
    simp only [P, γp, γq, h1, hH1, hp, hq]
    rw [similarity_refl hv₀, add_sub_cancel]
  intro i
  induction i with
  | zero =>
    refine fun _ ↦ ⟨id, id, .of_affine (ContinuousAffineMap.id ℝ _) (bijOn_id _),
      .of_affine (ContinuousAffineMap.id ℝ _) (bijOn_id _), ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
      fun x _ ↦ ?_, fun _ _ ↦ rfl, (IsotopicToId.refl S _).congr fun x _ ↦ by simp [τ, hH0]⟩
    simp [P, τ, γp, γq, hH0]
    simp [v₀, similarity_refl hv₀]
  | succ i ih =>
    intro hi
    have hiN : i ≤ N := (Nat.le_succ i).trans hi
    obtain ⟨T, T', hT, hT', hinv, hTr, hTout, hiso⟩ := ih hiN
    set s := τ i
    set s' := τ (i + 1)
    have hs := hτ i hiN
    have hs' := hτ (i + 1) hi
    set a := γp s
    set b := γq s
    set a' := γp s'
    set b' := γq s'
    have hab : b - a ≠ 0 := by
      intro h
      have := hsep s hs
      rw [norm_sub_rev] at this
      simp only [a, b] at h
      rw [h, norm_zero] at this
      linarith
    have hclose : ∀ t ∈ Icc (0 : ℝ) 1, ‖γp (s + t * (s' - s)) - a‖ ≤ D / 32 ∧
        ‖γq (s + t * (s' - s)) - b‖ ≤ D / 32 := fun t ht ↦ by
      have hgap : s' - s = 1 / (N : ℝ) := by simp only [s, s', τ]; push_cast; ring
      refine hstep _ ?_ s hs ?_
      · have := (convex_Icc (0 : ℝ) 1).add_smul_sub_mem hs hs' ht
        rwa [smul_eq_mul] at this
      · rw [add_sub_cancel_left, hgap, abs_of_nonneg (by have := ht.1; positivity)]
        exact mul_le_of_le_one_left (by positivity) ht.2
    have hdist : D ≤ ‖a - b‖ := hsep s hs
    have hdist' : D ≤ ‖b - a‖ := norm_sub_rev a b ▸ hdist
    obtain ⟨hCa, hCb⟩ := hC s hs
    have haS : a ∈ S := (hfam.bijOn_level hs).mapsTo hpS
    have hbS : b ∈ S := (hfam.bijOn_level hs).mapsTo hqS
    obtain ⟨B, B', G₀, hBinv, hB'maps, hB, hG₀, hI⟩ := exists_pushed_back (ρ := D / 32) rfl hfam
      (fun t ht x hx ↦ hHout t ht x (hRR'.trans hx)) hs hs' hpS hqS (by linarith) (by linarith)
      (by linarith) (by linarith) hclose
    have h1 := hclose 1 (right_mem_Icc.2 zero_le_one)
    simp only [one_mul, add_sub_cancel] at h1
    obtain ⟨E, E', hE, hE', hE'inv, hcore, hEout, hpair⟩ := exists_cutoff_similarity (M := M)
      (R' := R') (R₀ := R₀) (ρ := D / 32) rfl hab h1 (by linarith) (by linarith)
      (hCa.trans hR₀) (hCb.trans hR₀) le_rfl hMR' (by linarith) (by linarith)
    have hTp : T p = a ∧ T q = b := by
      rw [hTr p ((le_max_left _ _).trans (le_max_right _ _)),
        hTr q ((le_max_right _ _).trans (le_max_right _ _))]
      simp only [P]
      rw [sub_self, similarity_self hv₀]
      exact ⟨by rw [similarity_zero, add_zero], add_sub_cancel _ _⟩
    have hconj := (hpair.transport (f' := fun y ↦ T' (E' (B (T y)))) hT' hT hinv.symm
      fun x hx ↦ by simp only [hinv.2 hx, hB]; rfl).mono (B := {p, q} ∪ {x | R' ≤ ‖x‖}) ?_
    swap
    · rintro x ⟨(rfl | rfl) | hx, hxS⟩
      · exact ⟨a, ⟨Or.inl (Or.inl rfl), haS⟩, by rw [← hTp.1]; exact hinv.1 hxS⟩
      · exact ⟨b, ⟨Or.inl (Or.inr rfl), hbS⟩, by rw [← hTp.2]; exact hinv.1 hxS⟩
      · exact ⟨x, ⟨Or.inr hx, hxS⟩, by
          conv_lhs => rw [← hTout x hx]
          exact hinv.1 hxS⟩
    refine ⟨fun x ↦ E (T x), fun x ↦ T' (E' x), hE.comp hT, hT'.comp hE',
      ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
    · exact (congrArg T' (hE'inv.1 (hT.bijOn.mapsTo hx))).trans (hinv.1 hx)
    · simp only
      rw [hinv.2 (hE'.bijOn.mapsTo hx)]
      exact hE'inv.2 hx
    · have hR₀x : ‖P i x‖ ≤ R₀ := by
        refine (norm_add_le _ _).trans (add_le_add hCa ((norm_similarity_le hv₀).trans ?_))
        have h4 : ‖γq (τ i) - γp (τ i)‖ ≤ 2 * C :=
          (norm_sub_le _ _).trans ((add_le_add hCb hCa).trans (two_mul C).symm.le)
        have h5 : ‖x - p‖ ≤ r₁ + C := (norm_sub_le _ _).trans
          (add_le_add hx ((le_max_left _ _).trans (le_max_right _ _)))
        calc 4 * ‖γq (τ i) - γp (τ i)‖ / ‖v₀‖ * ‖x - p‖ ≤ 4 * (2 * C) / ‖v₀‖ * (r₁ + C) :=
              mul_le_mul (div_le_div_of_nonneg_right (by linarith) (norm_nonneg _)) h5
                (norm_nonneg _) (by positivity)
          _ = _ := by ring
      simp only
      rw [hTr x hx, hcore _ hR₀x]
      simp only [P, a, s, add_sub_cancel_left]
      exact congrArg (γp s' + ·) (similarity_comp hv₀ hab)
    · simp only
      rw [hTout x hx, hEout x hx]
    · refine ((hconj.comp hiso).comp hI).congr fun x hx ↦ ?_
      have hy : H (x, s') ∈ S := (hfam.bijOn_level hs').mapsTo hx
      simp only [Function.comp_apply]
      rw [hG₀ _ (hB'maps hy), hinv.2 (hB'maps hy), hBinv.2 hy]

end Canon.MarkedSphere
