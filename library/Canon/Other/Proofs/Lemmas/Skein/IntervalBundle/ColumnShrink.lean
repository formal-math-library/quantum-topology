import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Skein.SkeinModule

/-!
# Shrinking a local model horizontally

Inside the cube of a chart a local model is shrunk towards the vertical axis by an isotopy that is
supported in the half of the cube of height `1/2` and does not touch heights or vertical vectors.
So the part of the model outside a thin column consists of straight horizontal arms only, and in
the coordinates of the column the model is unchanged.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- The two horizontal axes. -/
def axesModel : Set (EuclideanSpace ℝ (Fin 3)) := {p | p 0 * p 1 = 0 ∧ p 2 = 0}

/-- The square of the distance from the vertical axis. -/
def planeSq (p : EuclideanSpace ℝ (Fin 3)) : ℝ := p 0 ^ 2 + p 1 ^ 2

/-- The squared distance from the axis is not negative. -/
lemma planeSq_nonneg (p : EuclideanSpace ℝ (Fin 3)) : 0 ≤ planeSq p :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The stretch of space by the factor `c` in the two horizontal directions. -/
def hscale (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[c * p 0, c * p 1, p 2]

/-- The first coordinate of a stretched point. -/
@[simp] lemma hscale_zero_coord (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    hscale c p 0 = c * p 0 := rfl

/-- The second coordinate of a stretched point. -/
@[simp] lemma hscale_one_coord (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    hscale c p 1 = c * p 1 := rfl

/-- The stretch keeps heights. -/
@[simp] lemma hscale_two_coord (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    hscale c p 2 = p 2 := rfl

/-- A stretch multiplies squared distances from the axis by the squared factor. -/
lemma planeSq_hscale (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    planeSq (hscale c p) = c ^ 2 * planeSq p := by
  simp only [planeSq, hscale_zero_coord, hscale_one_coord]; ring

/-- Stretches compose by multiplying their factors. -/
lemma hscale_hscale (a b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    hscale a (hscale b p) = hscale (a * b) p := by
  ext i; fin_cases i <;> simp [mul_assoc]

/-- `S` is a model in the slab of height `1/4` which outside the cylinder of radius `4/5` consists
of the straight horizontal arms `T`. -/
structure IsArmedModel (S T : Set (EuclideanSpace ℝ (Fin 3))) : Prop where
  flat : ∀ p ∈ S, |p 2| ≤ 1 / 4
  outer : ∀ p, 16 / 25 ≤ planeSq p → (p ∈ S ↔ p ∈ T)
  arms_flat : ∀ p ∈ T, p 2 = 0
  arms_box : ∀ p ∈ T, (p ∈ modelBox ↔ planeSq p < 1)
  arms_conic : ∀ c : ℝ, 0 < c → ∀ p, hscale c p ∈ T ↔ p ∈ T

/-- The points at horizontal distance at least `c` from the axis, measured along a coordinate. -/
def outsideColumn (c : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) := {p | c ≤ |p 0| ∨ c ≤ |p 1|}

/-- The cube halved in height. -/
def lowBox : Set (EuclideanSpace ℝ (Fin 3)) := {p | |p 0| < 1 ∧ |p 1| < 1 ∧ |p 2| < 1 / 2}

/-- The half cube lies in the cube. -/
lemma lowBox_subset_modelBox : lowBox ⊆ modelBox := fun p ⟨h0, h1, h2⟩ i => by
  fin_cases i
  exacts [h0, h1, h2.trans (by norm_num)]

/-- The horizontal profile: one up to radius `4/5` and zero from radius `9/10` on. -/
def shrinkRadial (r : ℝ) : ℝ := Real.smoothTransition ((81 / 100 - r) / (17 / 100))

/-- The vertical profile: one for heights up to `1/3` and zero from height `2/5` on. -/
def shrinkHeight (z : ℝ) : ℝ := Real.smoothTransition ((4 / 25 - z ^ 2) / (11 / 225))

/-- The factor by which a point at squared radius `r` and height `z` moves towards the axis at
time `s`. -/
def shrinkFactor (c s r z : ℝ) : ℝ :=
  1 - Real.smoothTransition s * (1 - c) * (shrinkRadial r * shrinkHeight z)

/-- The horizontal shrinking. -/
def shrinkColumn (c s : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  hscale (shrinkFactor c s (planeSq p) (p 2)) p

variable {c : ℝ}

/-- Outside the support nothing moves. -/
lemma shrinkFactor_eq_one {s r z : ℝ} (h : 81 / 100 ≤ r ∨ 4 / 25 ≤ z ^ 2) :
    shrinkFactor c s r z = 1 := by
  rcases h with h | h
  · simp [shrinkFactor, shrinkRadial,
      Real.smoothTransition.zero_of_nonpos (show (81 / 100 - r) / (17 / 100) ≤ 0 from
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
  · simp [shrinkFactor, shrinkHeight,
      Real.smoothTransition.zero_of_nonpos (show (4 / 25 - z ^ 2) / (11 / 225) ≤ 0 from
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]

/-- In the central cylinder the final factor is `c`. -/
lemma shrinkFactor_one_eq {r z : ℝ} (hr : r ≤ 16 / 25) (hz : |z| ≤ 1 / 3) :
    shrinkFactor c 1 r z = c := by
  have hz2 : z ^ 2 ≤ 1 / 9 := by nlinarith [abs_nonneg z, sq_abs z]
  rw [shrinkFactor, shrinkRadial, shrinkHeight, Real.smoothTransition.one,
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith),
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)]
  ring

/-- The factor is at least `c`. -/
lemma le_shrinkFactor (hc : c ≤ 1) (s r z : ℝ) : c ≤ shrinkFactor c s r z := by
  have h : Real.smoothTransition s * (shrinkRadial r * shrinkHeight z) ≤ 1 :=
    mul_le_one₀ (Real.smoothTransition.le_one _)
      (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
      (mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _))
  unfold shrinkFactor
  nlinarith

/-- The factor is at most one. -/
lemma shrinkFactor_le_one (hc : c ≤ 1) (s r z : ℝ) : shrinkFactor c s r z ≤ 1 := by
  have h : 0 ≤ Real.smoothTransition s * (1 - c) * (shrinkRadial r * shrinkHeight z) :=
    mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (by linarith))
      (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
  unfold shrinkFactor
  linarith

/-- The factor grows with the distance from the axis. -/
lemma monotone_shrinkFactor (hc : c ≤ 1) (s z : ℝ) :
    Monotone fun r => shrinkFactor c s r z := fun r r' hrr => by
  simp only [shrinkFactor]
  have h : shrinkRadial r' ≤ shrinkRadial r :=
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by norm_num))
  have h' := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h (Real.smoothTransition.nonneg ((4 / 25 - z ^ 2) / (11 / 225))))
    (mul_nonneg (Real.smoothTransition.nonneg s) (show 0 ≤ 1 - c by linarith))
  simp only [shrinkHeight]
  linarith

/-- The squared distance from the axis is smooth. -/
lemma contDiff_planeSq : ContDiff ℝ ∞ planeSq := by
  unfold planeSq; fun_prop

/-- The factor is smooth in time and space. -/
lemma contDiff_shrinkFactor : ContDiff ℝ ∞
    fun p : ℝ × EuclideanSpace ℝ (Fin 3) => shrinkFactor c p.1 (planeSq p.2) (p.2 2) := by
  have h := Real.smoothTransition.contDiff (n := ⊤)
  have hq := contDiff_planeSq
  unfold shrinkFactor shrinkRadial shrinkHeight
  exact contDiff_const.sub (((h.comp contDiff_fst).mul contDiff_const).mul
    ((h.comp ((contDiff_const.sub (hq.comp contDiff_snd)).div_const _)).mul
      (h.comp ((contDiff_const.sub (((by fun_prop : ContDiff ℝ ∞
        fun q : EuclideanSpace ℝ (Fin 3) => q 2)).comp contDiff_snd |>.pow 2)).div_const _))))

/-- The shrinking is smooth in time and space. -/
lemma contDiff_shrinkColumn : ContDiff ℝ ∞
    fun p : ℝ × EuclideanSpace ℝ (Fin 3) => shrinkColumn c p.1 p.2 := by
  refine contDiff_piLp' 2 fun i => ?_
  have h := contDiff_shrinkFactor (c := c)
  fin_cases i
  · exact h.mul (show ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 0 by fun_prop)
  · exact h.mul (show ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 1 by fun_prop)
  · exact show ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 2 by fun_prop

/-- Every stage of the shrinking is injective. -/
lemma injective_shrinkColumn (hc0 : 0 < c) (hc : c ≤ 1) (s : ℝ) :
    Injective (shrinkColumn c s) := by
  intro p q h
  have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have e2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  simp only [shrinkColumn, hscale_zero_coord, hscale_one_coord, hscale_two_coord] at e0 e1 e2
  rw [← e2] at e0 e1
  set k := shrinkFactor c s (planeSq p) (p 2)
  set k' := shrinkFactor c s (planeSq q) (p 2)
  have hk : 0 < k := hc0.trans_le (le_shrinkFactor hc ..)
  have hk' : 0 < k' := hc0.trans_le (le_shrinkFactor hc ..)
  have hr : k ^ 2 * planeSq p = k' ^ 2 * planeSq q := by
    simp only [planeSq]; linear_combination (k * p 0 + k' * q 0) * e0 + (k * p 1 + k' * q 1) * e1
  have hrr : planeSq p = planeSq q := by
    rcases lt_trichotomy (planeSq p) (planeSq q) with hlt | heq | hgt
    · have hkk : k ≤ k' := monotone_shrinkFactor hc s (p 2) hlt.le
      nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk.le hkk 2) (planeSq_nonneg p),
        mul_lt_mul_of_pos_left hlt (pow_pos hk' 2)]
    · exact heq
    · have hkk : k' ≤ k := monotone_shrinkFactor hc s (p 2) hgt.le
      nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk'.le hkk 2) (planeSq_nonneg q),
        mul_lt_mul_of_pos_left hgt (pow_pos hk 2)]
  have hkk : k = k' := by simp only [k, k', hrr]
  rw [← hkk] at e0 e1
  ext i
  fin_cases i
  exacts [mul_left_cancel₀ hk.ne' e0, mul_left_cancel₀ hk.ne' e1, e2]

/-- The shrinking is supported in a cylinder inside the half cube. -/
lemma shrinkColumn_eq_self {s : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : 81 / 100 ≤ planeSq p ∨ 4 / 25 ≤ p 2 ^ 2) : shrinkColumn c s p = p := by
  ext i; fin_cases i <;> simp [shrinkColumn, shrinkFactor_eq_one h]

/-- Every stage of the shrinking is an immersion. -/
lemma injective_fderiv_shrinkColumn (hc0 : 0 < c) (hc : c ≤ 1) (s : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : Injective (fderiv ℝ (shrinkColumn c s) p) := by
  set κ : EuclideanSpace ℝ (Fin 3) → ℝ := fun q => shrinkFactor c s (planeSq q) (q 2)
  have hκ : ContDiff ℝ ∞ κ :=
    (contDiff_shrinkFactor (c := c)).comp (contDiff_const.prodMk contDiff_id)
  set D := fderiv ℝ κ p
  have hd : HasFDerivAt κ D p := (hκ.differentiable (by simp) p).hasFDerivAt
  have hF : HasFDerivAt (shrinkColumn c s) (fderiv ℝ (shrinkColumn c s) p) p :=
    (((contDiff_shrinkColumn (c := c)).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) p).hasFDerivAt
  have key : ∀ (i : Fin 3), i ≠ 2 → ∀ v,
      fderiv ℝ (shrinkColumn c s) p v i = κ p * v i + p i * D v := by
    intro i hi v
    have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => κ q * q i)
        (κ p • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) + p i • D) p :=
      hd.mul (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p hF
    have e : (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ shrinkColumn c s =
        fun q : EuclideanSpace ℝ (Fin 3) => κ q * q i := by
      funext q; fin_cases i
      · rfl
      · rfl
      · exact absurd rfl hi
    rw [e] at h2
    exact DFunLike.congr_fun (h2.unique h1) v
  have key2 : ∀ v, fderiv ℝ (shrinkColumn c s) p v 2 = v 2 := fun v => by
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp p hF
    have e : (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) ∘ shrinkColumn c s =
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) → ℝ) := rfl
    rw [e] at h2
    exact DFunLike.congr_fun (h2.unique (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt) v
  set w : EuclideanSpace ℝ (Fin 3) := !₂[p 0, p 1, 0]
  have hw : 0 ≤ D w := by
    set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => p + (Real.exp t - 1) • w
    have hγ : HasDerivAt γ w 0 := by
      simpa [γ] using (((Real.hasDerivAt_exp (0 : ℝ)).sub_const 1).smul_const w).const_add p
    have hγp : γ 0 = p := by simp [γ]
    have hm : Monotone (κ ∘ γ) := fun a b hab => by
      have hγ2 : ∀ t, γ t 2 = p 2 := fun t => by simp [γ, w]
      have hγr : ∀ t, planeSq (γ t) = Real.exp t ^ 2 * planeSq p := fun t => by
        simp only [planeSq, γ, w]; simp; ring
      simp only [comp_apply, κ, hγ2, hγr]
      exact monotone_shrinkFactor hc s _ (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Real.exp_pos a).le (Real.exp_le_exp.2 hab) 2) (planeSq_nonneg p))
    have h := (hγp.symm ▸ hd : HasFDerivAt κ D (γ 0)).comp_hasDerivAt 0 hγ
    rw [← h.deriv]
    exact hm.deriv_nonneg
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h0 := key 0 (by decide) v
  have h1 := key 1 (by decide) v
  have h2 := key2 v
  rw [hv] at h0 h1 h2
  simp only [PiLp.zero_apply] at h0 h1 h2
  have hk : 0 < κ p := hc0.trans_le (le_shrinkFactor hc ..)
  have hv' : v = (-(D v / κ p)) • w := by
    ext i
    fin_cases i
    · simp [w]; field_simp; linarith
    · simp [w]; field_simp; linarith
    · simp [w]; linarith
  have e : D v * (κ p + D w) = 0 := by
    have := congrArg D hv'
    rw [map_smul, smul_eq_mul] at this
    field_simp at this
    linarith
  have : D v = 0 := (mul_eq_zero.1 e).resolve_right (by linarith)
  rw [hv', this]
  simp

/-- Near the horizontal plane the shrinking keeps vertical vectors. -/
lemma fderiv_shrinkColumn_vertical {s : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (h : |p 2| ≤ 1 / 4) :
    fderiv ℝ (shrinkColumn c s) p vertical = vertical := by
  have hd : HasFDerivAt (shrinkColumn c s) (fderiv ℝ (shrinkColumn c s) p)
      (p + (0 : ℝ) • vertical) := by
    rw [zero_smul, add_zero]
    exact (((contDiff_shrinkColumn (c := c)).comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p).hasFDerivAt
  have h1 := hd.comp_hasDerivAt (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add p)
  have he : (shrinkColumn c s ∘ fun t : ℝ => p + t • vertical) =ᶠ[𝓝 0]
      fun t : ℝ => shrinkColumn c s p + t • vertical := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 12 by norm_num)] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have hz : shrinkHeight (p 2 + t) = 1 ∧ shrinkHeight (p 2) = 1 := by
      have hb : ∀ z : ℝ, |z| ≤ 1 / 3 → shrinkHeight z = 1 := fun z hz =>
        Real.smoothTransition.one_of_one_le (by
          rw [le_div_iff₀ (by norm_num)]; nlinarith [abs_nonneg z, sq_abs z])
      exact ⟨hb _ (by linarith [abs_add_le (p 2) t]), hb _ (by linarith)⟩
    ext i
    fin_cases i <;>
      simp [shrinkColumn, shrinkFactor, planeSq, vertical, hz]
  have h2 : HasDerivAt (fun t : ℝ => shrinkColumn c s p + t • vertical) vertical 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add (shrinkColumn c s p)
  simpa using h1.unique (h2.congr_of_eventuallyEq he)

/-- The shrinking is supported in a compact part of the half cube. -/
lemma exists_isCompact_shrinkColumn_eq_self : ∃ C : Set (EuclideanSpace ℝ (Fin 3)),
    IsCompact C ∧ C ⊆ lowBox ∧ ∀ s p, p ∉ C → shrinkColumn c s p = p := by
  set C : Set (EuclideanSpace ℝ (Fin 3)) := {p | planeSq p ≤ 81 / 100 ∧ p 2 ^ 2 ≤ 4 / 25}
  have hC : IsCompact C := by
    refine Metric.isCompact_of_isClosed_isBounded ((isClosed_le contDiff_planeSq.continuous
      continuous_const).inter (isClosed_le ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).pow 2)
        continuous_const)) ?_
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 2)).subset
      fun p hp => ?_
    have h' : p 0 ^ 2 + p 1 ^ 2 ≤ 81 / 100 := hp.1
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
      Real.sqrt_le_left two_pos.le,
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [hp.2]
  have hCbox : C ⊆ lowBox := fun p ⟨h1, h2⟩ => by
    unfold planeSq at h1
    exact ⟨abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (p 1)]) (by norm_num) |>.trans_le le_rfl,
      abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (p 0)]) (by norm_num) |>.trans_le le_rfl,
      abs_lt_of_sq_lt_sq (by linarith) (by norm_num) |>.trans_le le_rfl⟩
  have hgC : ∀ s p, p ∉ C → shrinkColumn c s p = p := fun s p hp => shrinkColumn_eq_self (by
    simp only [C, mem_ofPred_eq, not_and_or, not_le] at hp
    exact hp.imp le_of_lt le_of_lt)
  exact ⟨C, hC, hCbox, hgC⟩

/-- The shrinking starts at the identity. -/
lemma shrinkColumn_zero (p : EuclideanSpace ℝ (Fin 3)) : shrinkColumn c 0 p = p := by
  ext i; fin_cases i <;> simp [shrinkColumn, shrinkFactor, Real.smoothTransition.zero]

/-- Near the horizontal plane the shrinking moves vertical framed points to vertical ones. -/
lemma tangentMap_shrinkColumn_vertical {s : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (h : |p 2| ≤ 1 / 4) :
    tangentMap (𝓡 3) (𝓡 3) (shrinkColumn c s) ⟨p, vertical⟩ = ⟨shrinkColumn c s p, vertical⟩ := by
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv (𝓡 3) (𝓡 3) (shrinkColumn c s) p vertical = vertical
  rw [mfderiv_eq_fderiv]
  exact fderiv_shrinkColumn_vertical h

/-- At the end of the shrinking an armed model is the shrunk model in the column and straight arms
outside it. -/
theorem image_shrinkColumn_one (hc0 : 0 < c) (hc : c ≤ 1)
    {S T : Set (EuclideanSpace ℝ (Fin 3))} (h : IsArmedModel S T) :
    shrinkColumn c 1 '' (S ∩ modelBox) =
      T ∩ outsideColumn c ∩ modelBox ∪ hscale c '' (S ∩ modelBox) := by
  have hcont : ∀ y : EuclideanSpace ℝ (Fin 3),
      Continuous fun l : ℝ => l * shrinkFactor c 1 (planeSq (hscale l y)) 0 := fun y => by
    simp only [planeSq_hscale]
    unfold shrinkFactor shrinkRadial
    fun_prop
  ext y
  constructor
  · rintro ⟨p, ⟨hpS, hpb⟩, rfl⟩
    have hp2 := h.flat p hpS
    rcases le_or_gt (planeSq p) (16 / 25) with hr | hr
    · exact .inr ⟨p, ⟨hpS, hpb⟩, by rw [shrinkColumn, shrinkFactor_one_eq hr (by linarith)]⟩
    have hpT := (h.outer p hr.le).1 hpS
    set k := shrinkFactor c 1 (planeSq p) (p 2)
    have hk : c ≤ k := le_shrinkFactor hc ..
    have hk1 : k ≤ 1 := shrinkFactor_le_one hc ..
    have hyT : shrinkColumn c 1 p ∈ T := (h.arms_conic k (hc0.trans_le hk) p).2 hpT
    by_cases ho : shrinkColumn c 1 p ∈ outsideColumn c
    · refine .inl ⟨⟨hyT, ho⟩, (h.arms_box _ hyT).2 ?_⟩
      rw [shrinkColumn, planeSq_hscale]
      exact (mul_le_of_le_one_left (planeSq_nonneg p) (pow_le_one₀ (hc0.le.trans hk) hk1)).trans_lt
        ((h.arms_box p hpT).1 hpb)
    · have hqT : hscale (k / c) p ∈ T := (h.arms_conic _ (div_pos (hc0.trans_le hk) hc0) p).2 hpT
      refine .inr ⟨hscale (k / c) p, ⟨(h.outer _ ?_).2 hqT, fun i => ?_⟩, ?_⟩
      · rw [planeSq_hscale]
        have : 1 ≤ k / c := (one_le_div hc0).2 hk
        nlinarith [pow_le_pow_left₀ zero_le_one this 2]
      · simp only [outsideColumn, mem_ofPred_eq, not_or, not_le, shrinkColumn, hscale_zero_coord,
          hscale_one_coord] at ho
        fin_cases i
        · simp only [Fin.zero_eta, hscale_zero_coord]
          rw [div_mul_eq_mul_div, abs_div, abs_of_pos hc0, div_lt_one hc0]; exact ho.1
        · simp only [Fin.mk_one, hscale_one_coord]
          rw [div_mul_eq_mul_div, abs_div, abs_of_pos hc0, div_lt_one hc0]; exact ho.2
        · exact lt_of_le_of_lt hp2 (by norm_num)
      · rw [shrinkColumn, hscale_hscale, mul_div_cancel₀ _ hc0.ne']
  · rintro (⟨⟨hyT, ho⟩, hyb⟩ | ⟨q, ⟨hqS, hqb⟩, rfl⟩)
    · have hy2 := h.arms_flat y hyT
      have hr1 : planeSq y < 1 := (h.arms_box y hyT).1 hyb
      have hr0 : c ^ 2 ≤ planeSq y := by
        unfold planeSq
        rcases ho with ho | ho <;>
          nlinarith [pow_le_pow_left₀ hc0.le ho 2, sq_abs (y 0), sq_abs (y 1),
            sq_nonneg (y 0), sq_nonneg (y 1)]
      obtain ⟨l, hl1, hlr, hlk⟩ : ∃ l : ℝ, 1 ≤ l ∧ l ^ 2 * planeSq y < 1 ∧
          l * shrinkFactor c 1 (l ^ 2 * planeSq y) 0 = 1 := by
        rcases le_or_gt (81 / 100) (planeSq y) with hbig | hsmall
        · exact ⟨1, le_rfl, by simpa using hr1, by
            rw [one_mul, shrinkFactor_eq_one (.inl (by simpa using hbig))]⟩
        have hpos : 0 < planeSq y := lt_of_lt_of_le (by positivity) hr0
        set L := Real.sqrt (81 / 100 / planeSq y)
        have hL2 : L ^ 2 * planeSq y = 81 / 100 := by
          rw [Real.sq_sqrt (by positivity)]; field_simp
        have hL : 1 ≤ L := by
          rw [Real.one_le_sqrt, one_le_div hpos]; exact hsmall.le
        obtain ⟨l, ⟨hl, hl'⟩, he⟩ := intermediate_value_Icc hL (hcont y).continuousOn
          (show (1 : ℝ) ∈ Icc (1 * shrinkFactor c 1 (planeSq (hscale 1 y)) 0)
            (L * shrinkFactor c 1 (planeSq (hscale L y)) 0) from ⟨by
              rw [one_mul]; exact shrinkFactor_le_one hc .., by
              rw [planeSq_hscale, hL2, shrinkFactor_eq_one (.inl le_rfl), mul_one]; exact hL⟩)
        simp only [planeSq_hscale] at he
        exact ⟨l, hl, by nlinarith [pow_le_pow_left₀ (by linarith) hl' 2], he⟩
      have hpT : hscale l y ∈ T := (h.arms_conic l (by linarith) y).2 hyT
      have hpr : 16 / 25 ≤ planeSq (hscale l y) := by
        by_contra hlt
        rw [planeSq_hscale, not_le] at hlt
        rw [shrinkFactor_one_eq hlt.le (by norm_num)] at hlk
        have hl : l = 1 / c := by field_simp; linarith
        rw [hl, div_pow, one_pow, one_div_mul_eq_div, div_lt_iff₀ (pow_pos hc0 2)] at hlt
        nlinarith
      refine ⟨hscale l y, ⟨(h.outer _ hpr).2 hpT, (h.arms_box _ hpT).2 (by
        rw [planeSq_hscale]; exact hlr)⟩, ?_⟩
      rw [shrinkColumn, hscale_two_coord, hy2, planeSq_hscale, hscale_hscale, mul_comm, hlk]
      ext i; fin_cases i <;> simp
    · rcases le_or_gt (planeSq q) (16 / 25) with hr | hr
      · exact ⟨q, ⟨hqS, hqb⟩, by
          rw [shrinkColumn, shrinkFactor_one_eq hr (by linarith [h.flat q hqS])]⟩
      have hqT := (h.outer q hr.le).1 hqS
      have hq2 := h.arms_flat q hqT
      obtain ⟨l, ⟨hl0, hl1⟩, he⟩ := intermediate_value_Icc zero_le_one (hcont q).continuousOn
        (show c ∈ Icc (0 * shrinkFactor c 1 (planeSq (hscale 0 q)) 0)
          (1 * shrinkFactor c 1 (planeSq (hscale 1 q)) 0) from ⟨by linarith, by
            rw [one_mul]; exact le_shrinkFactor hc ..⟩)
      simp only [planeSq_hscale] at he
      have hl : 0 < l := lt_of_le_of_ne hl0 fun h0 => by
        rw [← h0, zero_mul] at he; exact hc0.ne he
      have hpT : hscale l q ∈ T := (h.arms_conic l hl q).2 hqT
      have hpr : 16 / 25 ≤ planeSq (hscale l q) := by
        by_contra hlt
        rw [planeSq_hscale, not_le] at hlt
        rw [shrinkFactor_one_eq hlt.le (by norm_num)] at he
        have : l = 1 := mul_right_cancel₀ hc0.ne' (by rw [he, one_mul])
        rw [this, one_pow, one_mul] at hlt
        exact absurd hlt (not_lt.2 hr.le)
      refine ⟨hscale l q, ⟨(h.outer _ hpr).2 hpT, (h.arms_box _ hpT).2 ?_⟩, ?_⟩
      · rw [planeSq_hscale]
        nlinarith [(h.arms_box q hqT).1 hqb, planeSq_nonneg q, pow_le_pow_left₀ hl0 hl1 2]
      · rw [shrinkColumn, hscale_two_coord, hq2, planeSq_hscale, hscale_hscale, mul_comm, he]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ψ : EuclideanSpace ℝ (Fin 3) → M}

omit [FiniteDimensional ℝ E] in
/-- A link that is an armed model in a cube, with nothing else in its half, goes in one step, at
rest outside the chart, to one with the model in a thin column, straight arms next to it and the
rest unchanged. -/
theorem exists_isPinnedStep_hscale (hψ : ContMDiff (𝓡 3) I ∞ ψ) (hemb : Topology.IsOpenEmbedding ψ)
    (hbij : ∀ p, Bijective (mfderiv (𝓡 3) I ψ p)) (hc0 : 0 < c) (hc : c ≤ 1)
    {S T : Set (EuclideanSpace ℝ (Fin 3))} (h : IsArmedModel S T)
    {K : Set (TangentBundle I M)} (hK : Disjoint (TotalSpace.proj '' K) (ψ '' lowBox))
    {L : FramedLink I M} (hL : L.support = K ∪ localPiece ψ S) :
    ∃ L' : FramedLink I M, L.IsPinnedStep id (range ψ) L' ∧
      L'.support = K ∪ localPiece ψ (T ∩ outsideColumn c) ∪
        (fun p => tangentMap (𝓡 3) I ψ ⟨hscale c p, vertical⟩) '' (S ∩ modelBox) := by
  obtain ⟨C, hC, hCbox, hgC⟩ := exists_isCompact_shrinkColumn_eq_self (c := c)
  obtain ⟨L', hiso, hsupp⟩ := FramedLink.exists_isPinnedStep_extendById hψ hemb hbij
    (g := shrinkColumn c) contDiff_shrinkColumn hC hgC shrinkColumn_zero
    (injective_shrinkColumn hc0 hc)
    (injective_fderiv_shrinkColumn hc0 hc) L (K := K)
    (P := (fun p => (⟨p, vertical⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) ''
      (S ∩ modelBox))
    (fun p hp hpC => Set.disjoint_left.1 hK ⟨p, hp, rfl⟩ (image_mono hCbox hpC))
    (by rw [image_image]; exact hL)
  refine ⟨L', hiso, ?_⟩
  rw [hsupp, image_image, image_image, union_assoc]
  rw [image_congr fun p hp => congrArg (tangentMap (𝓡 3) I ψ)
      (tangentMap_shrinkColumn_vertical (c := c) (s := 1) (h.flat p hp.1)),
    ← image_image (fun q => tangentMap (𝓡 3) I ψ ⟨q, vertical⟩) (shrinkColumn c 1),
    image_shrinkColumn_one hc0 hc h, image_union, image_image]
  rfl

end Canon.Skein
