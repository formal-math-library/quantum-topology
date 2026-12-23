import Canon.TangleGeneral.Higher.Proofs.Pairs.Flattened
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.GraphMember
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.SeamIntervals

/-!
# Heights from the corner of the cubic to a flat birth

The planar height of the cubic at signs which are negative on the last `c` squares and the height
of a flat birth of axis `c + 1` are a positive multiple of the standard profile at the last
coordinate plus weighted squares.  Mixing them in the second stage of the edge keeps the weights on
their sides of zero, those of the negative squares at least the multiple of the profile.

## Main definitions

* `TangleGeneral.Higher.seamWeight`, `seamHeight`: the weights and the heights.

## Main results

* `TangleGeneral.Higher.exists_isTailSigns`: signs exist for every count.
* `TangleGeneral.Higher.seamWeight_le`, `one_le_seamWeight`: the sides of the weights.
* `TangleGeneral.Higher.fderiv_seamHeight`, `fderiv_fderiv_seamHeight`: the derivatives.
* `TangleGeneral.Higher.isFlatBirth_seamHeight`: **the end is a flat birth.**
-/

open Set HigherBord
open CobordismLow.Sites (pairProfile hasDerivAt_pairProfile)
open TangleGeneral.Values (seamTime seamTime_mem seamTime_ends contDiff_seamTime seamScale
  seamScale_mem contDiff_seamScale graphDir planeTurned planeUnturned graphMember)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {j m c : ℕ} {ε : Fin m → ℝ}

/-- The signs are negative exactly on the last `c` squares. -/
structure IsTailSigns (ε : Fin m → ℝ) (c : ℕ) : Prop where
  /-- There are at most as many as squares. -/
  le : c ≤ m
  /-- They are signs. -/
  abs_eq : ∀ a, |ε a| = 1
  /-- The negative ones are the last. -/
  neg_iff : ∀ a : Fin m, ε a < 0 ↔ m - c ≤ (a : ℕ)

/-- Signs with any number of negative ones, the last. -/
theorem exists_isTailSigns {c : ℕ} (hc : c ≤ m) : ∃ ε : Fin m → ℝ, IsTailSigns ε c :=
  ⟨fun a ↦ if m - c ≤ (a : ℕ) then -1 else 1, hc, fun a ↦ by split_ifs <;> simp,
    fun a ↦ by split_ifs with h <;> simp [h]⟩

/-- The axis after the negative rows. -/
abbrev IsTailSigns.axis (_ : IsTailSigns ε c) : Fin (m + 2) :=
  ⟨c + 1, by have := ‹IsTailSigns ε c›.le; omega⟩

variable (j)

/-- The factors of the squares of a flat birth. -/
def seamTarget (h : IsTailSigns ε c) (a : Fin (m + 1)) : ℝ :=
  flatWeight h.axis (⟨j + a, by omega⟩ : Fin (j + 1 + (m + 1)))

/-- The weights of the squares at a time. -/
def seamWeight (h : IsTailSigns ε c) (t : ℝ) (a : Fin (m + 1)) : ℝ :=
  (1 - seamTime 1 t) * (Fin.snoc ε (-(1 / 4)) : Fin (m + 1) → ℝ) a +
    seamTime 1 t * seamTarget j h a

/-- **The heights along the edge.** -/
def seamHeight (h : IsTailSigns ε c) (q : (Fin (m + 2) → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  seamScale (q.2 1) * pairProfile 0 (q.1 (Fin.last (m + 1))) +
    ∑ a, seamWeight j h (q.2 1) a * q.1 a.castSucc ^ 2

variable {j}

/-- A sign is one or minus one. -/
theorem IsTailSigns.eq_ite (h : IsTailSigns ε c) (a : Fin m) :
    ε a = if m - c ≤ (a : ℕ) then -1 else 1 := by
  have ha := h.abs_eq a
  by_cases h₁ : m - c ≤ (a : ℕ)
  · rw [if_pos h₁]
    rw [abs_of_neg ((h.neg_iff a).2 h₁)] at ha
    linarith
  · rw [if_neg h₁]
    rwa [abs_of_nonneg (not_lt.1 fun e ↦ h₁ ((h.neg_iff a).1 e))] at ha

variable (h : IsTailSigns ε c)

/-- The factors: those of rows and of the coordinate before them. -/
theorem seamTarget_eq (a : Fin (m + 1)) :
    seamTarget j h a = if m - c ≤ (a : ℕ) then
      (if (a : ℕ) = 0 then -(3 * ((m : ℝ) + 2)) else -1) else 3 * ((m : ℝ) + 2) := by
  have := h.le
  have hlast : (⟨j + a, by omega⟩ : Fin (j + 1 + (m + 1))) ≠ Fin.last (j + 1 + m) :=
    Fin.ne_of_val_ne (by simp; omega)
  have hrow : IsRow (k := j + 1) h.axis (⟨j + a, by omega⟩ : Fin (j + 1 + (m + 1))) ↔
      (a : ℕ) ≠ 0 ∧ m - c ≤ (a : ℕ) :=
    ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by simp at h₁; omega, by simp at h₂; omega⟩,
      fun ⟨h₁, h₂⟩ ↦ ⟨by simp; omega, by simp; omega⟩⟩
  unfold seamTarget flatWeight
  by_cases h₁ : m - c ≤ (a : ℕ)
  · by_cases h₂ : (a : ℕ) = 0
    · rw [if_neg (fun e ↦ (hrow.1 e).1 h₂), if_pos h₁, if_pos h₂, restSign,
        if_pos (Fin.ext (by simp; omega))]
      ring
    · rw [if_pos (hrow.2 ⟨h₂, h₁⟩), if_neg hlast, if_pos h₁, if_neg h₂]
  · have hne : h.axis ≠ Fin.last (m + 1) := Fin.ne_of_val_ne (by simp; omega)
    rw [if_neg (fun e ↦ h₁ (hrow.1 e).2), if_neg h₁, restSign, if_neg hne, one_mul]

/-- **The negative weights** are at most the opposite of the factor of the profile. -/
theorem seamWeight_le {a : Fin (m + 1)} (ha : m - c ≤ (a : ℕ)) (t : ℝ) :
    seamWeight j h t a ≤ -seamScale t := by
  obtain ⟨h₀, h₁⟩ := seamTime_mem 1 t
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have e : seamTarget j h a ≤ -1 := by
    rw [seamTarget_eq, if_pos ha]
    split_ifs <;> linarith
  have e' : (Fin.snoc ε (-(1 / 4)) : Fin (m + 1) → ℝ) a ≤ -(1 / 4) := by
    induction a using Fin.lastCases with
    | last => simp
    | cast a =>
      rw [Fin.snoc_castSucc, h.eq_ite, if_pos (by simpa using ha)]
      norm_num
  have := mul_le_mul_of_nonneg_left e' (sub_nonneg.2 h₁)
  have := mul_le_mul_of_nonneg_left e h₀
  simp only [seamWeight, seamScale]
  linarith

/-- Below the top axis they are at least minus one. -/
theorem neg_one_le_seamWeight (hc : c < m) {a : Fin (m + 1)} (ha : m - c ≤ (a : ℕ)) (t : ℝ) :
    -1 ≤ seamWeight j h t a := by
  obtain ⟨h₀, h₁⟩ := seamTime_mem 1 t
  have e : seamTarget j h a = -1 := by
    rw [seamTarget_eq, if_pos ha, if_neg (by omega)]
  have e' : -1 ≤ (Fin.snoc ε (-(1 / 4)) : Fin (m + 1) → ℝ) a := by
    induction a using Fin.lastCases with
    | last => simp; norm_num
    | cast a => rw [Fin.snoc_castSucc, h.eq_ite, if_pos (by simpa using ha)]
  have := mul_le_mul_of_nonneg_left e' (sub_nonneg.2 h₁)
  simp only [seamWeight, e]
  linarith

/-- **The positive weights.** -/
theorem seamWeight_of_lt {a : Fin (m + 1)} (ha : (a : ℕ) < m - c) (t : ℝ) :
    seamWeight j h t a = 1 - seamTime 1 t + seamTime 1 t * (3 * ((m : ℝ) + 2)) := by
  obtain ⟨a, rfl⟩ : ∃ b : Fin m, b.castSucc = a := ⟨⟨a, by omega⟩, rfl⟩
  simp only [seamWeight, Fin.snoc_castSucc, seamTarget_eq, h.eq_ite,
    if_neg (not_le.2 (show (a : ℕ) < m - c by simpa using ha)), Fin.val_castSucc, mul_one]

/-- They are at least one. -/
theorem one_le_seamWeight {a : Fin (m + 1)} (ha : (a : ℕ) < m - c) (t : ℝ) :
    1 ≤ seamWeight j h t a := by
  rw [seamWeight_of_lt h ha]
  obtain ⟨h₀, -⟩ := seamTime_mem 1 t
  nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- No weight is zero. -/
theorem seamWeight_ne_zero (t : ℝ) (a : Fin (m + 1)) : seamWeight j h t a ≠ 0 := by
  rcases lt_or_ge (a : ℕ) (m - c) with ha | ha
  · have := one_le_seamWeight (j := j) h ha t
    linarith
  · have := seamWeight_le (j := j) h ha t
    have := (seamScale_mem t).1
    linarith

/-! ### Derivatives -/

/-- The heights are smooth. -/
theorem contDiff_seamHeight : ContDiff ℝ ∞ (seamHeight j h) := by
  have h₁ := contDiff_seamTime 1
  have h₂ := contDiff_seamScale
  unfold seamHeight seamWeight pairProfile
  fun_prop

variable (σ : Fin 2 → ℝ) (x u v : Fin (m + 2) → ℝ)

/-- The derivative of a height at a time. -/
theorem fderiv_seamHeight :
    fderiv ℝ (fun y ↦ seamHeight j h (y, σ)) x v =
      seamScale (σ 1) * (3 / 2 * (x (Fin.last (m + 1)) ^ 2 - 1) * v (Fin.last (m + 1))) +
        ∑ a, seamWeight j h (σ 1) a * (2 * x a.castSucc * v a.castSucc) := by
  let π : Fin (m + 2) → (Fin (m + 2) → ℝ) →L[ℝ] ℝ := fun a ↦ ContinuousLinearMap.proj a
  have hd : HasFDerivAt (fun y ↦ seamHeight j h (y, σ)) _ x :=
    (((hasDerivAt_pairProfile 0 _).comp_hasFDerivAt x (π (Fin.last (m + 1))).hasFDerivAt).const_mul
        (seamScale (σ 1))).add
      (HasFDerivAt.fun_sum (u := Finset.univ) fun (a : Fin (m + 1)) _ ↦
        ((π a.castSucc).hasFDerivAt.pow 2).const_mul (seamWeight j h (σ 1) a))
  rw [hd.fderiv]
  simp [π]
  ring_nf
  simp

/-- Along a square. -/
theorem fderiv_seamHeight_single (a : Fin (m + 1)) :
    fderiv ℝ (fun y ↦ seamHeight j h (y, σ)) x (Pi.single a.castSucc 1) =
      2 * seamWeight j h (σ 1) a * x a.castSucc := by
  rw [fderiv_seamHeight, Pi.single_eq_of_ne (Fin.castSucc_ne_last a).symm,
    Finset.sum_eq_single a (fun b _ hb ↦ ?_) (by simp)]
  · simp
    ring
  · simp [hb]

/-- Along the axis. -/
theorem fderiv_seamHeight_last :
    fderiv ℝ (fun y ↦ seamHeight j h (y, σ)) x (Pi.single (Fin.last (m + 1)) 1) =
      seamScale (σ 1) * deriv (pairProfile 0) (x (Fin.last (m + 1))) := by
  rw [fderiv_seamHeight, Finset.sum_eq_zero fun a _ ↦ by
    rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last a)]; ring,
    (hasDerivAt_pairProfile 0 _).deriv]
  simp
  ring_nf
  simp

/-- The second derivative. -/
theorem fderiv_fderiv_seamHeight :
    fderiv ℝ (fderiv ℝ fun y ↦ seamHeight j h (y, σ)) x u v =
      3 * seamScale (σ 1) * x (Fin.last (m + 1)) * (u (Fin.last (m + 1)) * v (Fin.last (m + 1))) +
        2 * ∑ a, seamWeight j h (σ 1) a * (u a.castSucc * v a.castSucc) := by
  let π : Fin (m + 2) → (Fin (m + 2) → ℝ) →L[ℝ] ℝ := fun a ↦ ContinuousLinearMap.proj a
  have hs : ContDiff ℝ ∞ fun y ↦ seamHeight j h (y, σ) :=
    (contDiff_seamHeight h).comp (contDiff_id.prodMk contDiff_const)
  have h1 : fderiv ℝ (fderiv ℝ fun y ↦ seamHeight j h (y, σ)) x u v =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun y ↦ seamHeight j h (y, σ)) y v) x u := by
    rw [fderiv_clm_apply ((hs.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable
      (by simp) x) (differentiableAt_const v)]
    simp
  rw [h1, funext fun y ↦ fderiv_seamHeight h σ y v]
  have hd : HasFDerivAt (fun y : Fin (m + 2) → ℝ ↦
      seamScale (σ 1) * (3 / 2 * (y (Fin.last (m + 1)) ^ 2 - 1) * v (Fin.last (m + 1))) +
        ∑ a, seamWeight j h (σ 1) a * (2 * y a.castSucc * v a.castSucc)) _ x :=
    ((((((π (Fin.last (m + 1))).hasFDerivAt.pow 2).sub_const 1).const_mul (3 / 2)).mul_const
      (v (Fin.last (m + 1)))).const_mul (seamScale (σ 1))).add
      (HasFDerivAt.fun_sum (u := Finset.univ) fun (a : Fin (m + 1)) _ ↦
        (((π a.castSucc).hasFDerivAt.const_mul 2).mul_const (v a.castSucc)).const_mul
          (seamWeight j h (σ 1) a))
  rw [hd.fderiv]
  simp [π, Finset.mul_sum]
  ring_nf
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-! ### The ends -/

/-- At the start it is the planar height of the cubic. -/
theorem seamHeight_zero {σ : Fin 2 → ℝ} (hσ : σ 1 = 0) :
    seamHeight j h (x, σ) = Values.squaresHeight ε
      (fun z ↦ (pairProfile 0 (z 1) - z 0 ^ 2) / 4) x := by
  simp only [seamHeight, seamWeight, seamScale, hσ, (seamTime_ends (show 1 ≤ 2 by norm_num)).1,
    Values.squaresHeight, Values.planeProj_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last]
  rw [show Fin.natAdd m (1 : Fin 2) = Fin.last (m + 1) from Fin.ext (by simp),
    show Fin.natAdd m (0 : Fin 2) = (Fin.last m).castSucc from Fin.ext (by simp)]
  simp [Fin.castAdd, Fin.castSucc]
  ring_nf

/-- **At the end the member of sheets of the height is a flat birth.** -/
theorem isFlatBirth_seamHeight {l : ℕ} (φ : (Fin (l + 1) → ℝ) → Fin 2 → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (h1 : ∀ s : ExtSimplex l, φ s.1 1 = 1) :
    (graphMember j (fun q ↦ seamHeight j h (q.1, φ q.2))
      ((contDiff_seamHeight h).comp
        (contDiff_fst.prodMk (hφ.comp contDiff_snd)))).IsFlatBirth h.axis
      (pairAxisProfile true fun _ ↦ 0) where
  hasRowAxes s r hr := by
    have h₁ : j + 1 ≤ (r : ℕ) := hr.1
    refine ⟨planeUnturned (m + 1) (Pi.single ⟨r - j, by omega⟩ 1), funext fun i ↦ ?_⟩
    show graphDir j (m + 1) _ i = _
    simp only [graphDir, ContinuousLinearMap.pi_apply]
    by_cases hi : j ≤ (i : ℕ)
    · simp [hi, Pi.single_apply, Fin.ext_iff]
      exact if_congr (by omega) rfl rfl
    · have : i ≠ r := fun e ↦ hi (by rw [e]; omega)
      simp [hi, this]
  height_eq τ s := by
    set x := planeTurned (m + 1) τ
    have hT : seamScale 1 = 1 := by
      simp [seamScale, (seamTime_ends (show 1 ≤ 2 by norm_num)).2]
      norm_num
    have hD : ∀ (i : Fin (j + 1 + (m + 1))) (hi : j ≤ (i : ℕ)),
        graphDir j (m + 1) τ i = x ⟨i - j, by omega⟩ := fun i hi ↦ by
      simp [graphDir, hi, x]
    show seamHeight j h (x, φ s.1) = flatHeight h.axis _ (graphDir j (m + 1) τ, s.1)
    simp only [seamHeight, seamWeight, h1, hT, (seamTime_ends (show 1 ≤ 2 by norm_num)).2,
      sub_self, zero_mul, zero_add, one_mul, flatHeight]
    rw [hD _ (by simp; omega)]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [pairAxisProfile, Generation.chirality, if_true, one_mul]
      exact congrArg (pairProfile 0) (congrArg x (Fin.ext (by simp; omega)))
    · symm
      refine Finset.sum_of_injOn (fun a : Fin (m + 1) ↦ (⟨j + a, by omega⟩ : Fin (j + 1 + (m + 1))))
        (fun a _ b _ e ↦ Fin.ext (by simpa [Fin.ext_iff] using e)) (fun _ _ ↦ by simp)
        (fun i _ hi ↦ ?_) (fun a _ ↦ ?_) |>.symm
      · rcases lt_or_ge (i : ℕ) j with h₁ | h₁
        · simp [graphDir, not_le.2 h₁]
        · obtain rfl : i = Fin.last (j + 1 + m) := by
            by_contra hne
            refine hi ⟨⟨i - j, ?_⟩, by simp, Fin.ext (by simp; omega)⟩
            have : (i : ℕ) ≠ j + 1 + m := fun e ↦ hne (Fin.ext e)
            omega
          rw [flatWeight, if_pos (isRow_last _), if_pos rfl, zero_mul]
      · show seamTarget j h a * _ = _
        rw [hD _ (by simp)]
        exact congrArg (seamTarget j h a * ·) (congrArg (· ^ 2) (congrArg x (Fin.ext (by simp))))

end TangleGeneral.Higher
