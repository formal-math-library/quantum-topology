import Canon.Skein.Teichmuller.Penner


noncomputable section

namespace PennerWideningCuspCylinder

open Hyperboloid Hyperboloid.FuchsianAction
open scoped Matrix

theorem mem_quadricSheet_iff (ξ : Fin 3 → ℝ) :
    ξ ∈ SpaceForm.quadricSheet (-1 : SignType) 2 ↔ mostlyMinusPairing ξ ξ = 1 ∧ 0 < ξ 0 := by
  have hne : (-1 : SignType) ≠ 1 := by decide
  change (ξ 0 ^ 2 + ((-1 : SignType) : ℝ) * ∑ i : Fin 2, ξ i.succ ^ 2 = 1 ∧
    ((-1 : SignType) ≠ 1 → 0 < ξ 0)) ↔ _
  rw [SignType.coe_neg_one, Fin.sum_univ_two, mostlyMinusPairing_apply]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨by linear_combination h, h' hne⟩
  · rintro ⟨h, h'⟩
    exact ⟨by linear_combination h, fun _ => h'⟩


def parabolicMatrix (k : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 + k ^ 2 / 2, -(k ^ 2 / 2), k; k ^ 2 / 2, 1 - k ^ 2 / 2, k; k, -k, 1]

theorem parabolicMatrix_mulVec (k : ℝ) (ξ : Fin 3 → ℝ) : parabolicMatrix k *ᵥ ξ =
    ![ξ 0 + k * ξ 2 + k ^ 2 / 2 * (ξ 0 - ξ 1), ξ 1 + k * ξ 2 + k ^ 2 / 2 * (ξ 0 - ξ 1),
      ξ 2 + k * (ξ 0 - ξ 1)] := by
  ext i; fin_cases i <;> simp [parabolicMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

theorem parabolicMatrix_mul (k l : ℝ) :
    parabolicMatrix k * parabolicMatrix l = parabolicMatrix (k + l) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [parabolicMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem det_parabolicMatrix (k : ℝ) : (parabolicMatrix k).det = 1 := by
  simp [parabolicMatrix, Matrix.det_fin_three]; ring

def parabolicHom : Multiplicative ℤ →* Matrix.SpecialLinearGroup (Fin 3) ℝ where
  toFun g := ⟨parabolicMatrix (Multiplicative.toAdd g : ℤ), det_parabolicMatrix _⟩
  map_one' := by
    apply Subtype.ext
    change parabolicMatrix ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℝ) = 1
    rw [toAdd_one, Int.cast_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp [parabolicMatrix]
  map_mul' g h := by
    apply Subtype.ext
    change parabolicMatrix _ = parabolicMatrix _ * parabolicMatrix _
    rw [parabolicMatrix_mul, toAdd_mul, Int.cast_add]

theorem parabolic_apply (g : Multiplicative ℤ) (ξ : Fin 3 → ℝ) :
    (Matrix.SpecialLinearGroup.toLin'.comp parabolicHom) g ξ =
      parabolicMatrix (Multiplicative.toAdd g : ℤ) *ᵥ ξ := by
  rw [MonoidHom.comp_apply, Matrix.SpecialLinearGroup.toLin'_apply, Matrix.toLin'_apply]; rfl

theorem sub_pos_of_mem {ξ : Fin 3 → ℝ} (hξ : ξ ∈ SpaceForm.quadricSheet (-1 : SignType) 2) :
    0 < ξ 0 - ξ 1 := by
  rw [mem_quadricSheet_iff, mostlyMinusPairing_apply] at hξ
  nlinarith [hξ.1, hξ.2, sq_nonneg (ξ 2), sq_nonneg (ξ 0 + ξ 1)]

def cuspCylinder : FuchsianAction (Multiplicative ℤ) where
  toHom := Matrix.SpecialLinearGroup.toLin'.comp parabolicHom
  det_eq_one g := by
    rw [MonoidHom.comp_apply, Matrix.SpecialLinearGroup.toLin'_to_linearMap, LinearMap.det_toLin']
    exact (parabolicHom g).2
  pairing_apply g x y := by
    rw [parabolic_apply, parabolic_apply, parabolicMatrix_mulVec, parabolicMatrix_mulVec]
    simp only [mostlyMinusPairing_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  apply_mem g ξ hξ := by
    have hu := sub_pos_of_mem hξ
    rw [mem_quadricSheet_iff, mostlyMinusPairing_apply] at hξ ⊢
    rw [parabolic_apply, parabolicMatrix_mulVec]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    set k : ℝ := ((Multiplicative.toAdd g : ℤ) : ℝ)
    refine ⟨by linear_combination hξ.1, ?_⟩
    have key : 2 * (ξ 0 - ξ 1) * (ξ 0 + k * ξ 2 + k ^ 2 / 2 * (ξ 0 - ξ 1)) =
        (ξ 0 - ξ 1) ^ 2 + 1 + (ξ 2 + k * (ξ 0 - ξ 1)) ^ 2 := by linear_combination hξ.1
    have hprod : 0 < 2 * (ξ 0 - ξ 1) * (ξ 0 + k * ξ 2 + k ^ 2 / 2 * (ξ 0 - ξ 1)) := by
      rw [key]; positivity
    exact pos_of_mul_pos_right hprod (by linarith)
  eq_one_of_apply_eq g ξ hξ h := by
    have hu := sub_pos_of_mem hξ
    have h2 := congrFun h 2
    rw [parabolic_apply, parabolicMatrix_mulVec] at h2
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
    have hk : ((Multiplicative.toAdd g : ℤ) : ℝ) = 0 := by
      have : ((Multiplicative.toAdd g : ℤ) : ℝ) * (ξ 0 - ξ 1) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hu.ne'
    exact toAdd_eq_zero.mp (Int.cast_eq_zero.mp hk)
  finite_setOf K hK hc := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨ξm, hξm, hmin⟩ := hc.exists_isMinOn hne
      (f := fun ξ : Fin 3 → ℝ => ξ 0 - ξ 1) (by fun_prop)
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (f := fun ξ : Fin 3 → ℝ => ξ 2) (by fun_prop)
    have hm : 0 < ξm 0 - ξm 1 := sub_pos_of_mem (hK hξm)
    set m := ξm 0 - ξm 1
    refine ((Set.finite_Icc (-⌈2 * C / m⌉) ⌈2 * C / m⌉).image Multiplicative.ofAdd).subset ?_
    rintro g ⟨_, ⟨ξ, hξK, rfl⟩, hK'⟩
    have h1 := hC ξ hξK
    have h2 := hC _ hK'
    simp only [Real.norm_eq_abs] at h1 h2
    rw [parabolic_apply, parabolicMatrix_mulVec] at h2
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
    have hu : m ≤ ξ 0 - ξ 1 := hmin hξK
    set k : ℝ := ((Multiplicative.toAdd g : ℤ) : ℝ) with hk_def
    have hk : |k| * (ξ 0 - ξ 1) ≤ 2 * C := by
      have h3 : |k * (ξ 0 - ξ 1)| ≤ 2 * C := by
        calc |k * (ξ 0 - ξ 1)| = |(ξ 2 + k * (ξ 0 - ξ 1)) - ξ 2| := by ring_nf
          _ ≤ |ξ 2 + k * (ξ 0 - ξ 1)| + |ξ 2| := abs_sub _ _
          _ ≤ 2 * C := by linarith
      rwa [abs_mul, abs_of_pos (hm.trans_le hu)] at h3
    have hk' : |k| ≤ 2 * C / m := by
      rw [le_div_iff₀ hm]; nlinarith [abs_nonneg k]
    have hceil := Int.le_ceil (2 * C / m)
    obtain ⟨hlo, hhi⟩ := abs_le.mp hk'
    refine ⟨Multiplicative.toAdd g, ⟨?_, ?_⟩, rfl⟩
    · exact_mod_cast (show ((-⌈2 * C / m⌉ : ℤ) : ℝ) ≤ ((Multiplicative.toAdd g : ℤ) : ℝ) by
        push_cast; linarith [hk_def])
    · exact_mod_cast (show ((Multiplicative.toAdd g : ℤ) : ℝ) ≤ ((⌈2 * C / m⌉ : ℤ) : ℝ) by
        linarith [hk_def])

theorem mem_cuspVectors_cuspCylinder {x : Fin 3 → ℝ} :
    x ∈ cuspCylinder.cuspVectors ↔ 0 < x 0 ∧ x 1 = x 0 ∧ x 2 = 0 := by
  constructor
  · rintro ⟨⟨-, hpos⟩, g, hg, hfix⟩
    have hk : ((Multiplicative.toAdd g : ℤ) : ℝ) ≠ 0 := by
      rw [Int.cast_ne_zero]; exact fun h => hg (toAdd_eq_zero.mp h)
    change (Matrix.SpecialLinearGroup.toLin'.comp parabolicHom) g x = x at hfix
    rw [parabolic_apply, parabolicMatrix_mulVec] at hfix
    have h0 := congrFun hfix 0
    have h2 := congrFun hfix 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h0 h2
    have e1 : x 0 - x 1 = 0 :=
      (mul_eq_zero.mp
        (by linarith : ((Multiplicative.toAdd g : ℤ) : ℝ) * (x 0 - x 1) = 0)).resolve_left hk
    rw [e1, mul_zero, add_zero] at h0
    have e2 : x 2 = 0 :=
      (mul_eq_zero.mp (by linarith : ((Multiplicative.toAdd g : ℤ) : ℝ) * x 2 = 0)).resolve_left hk
    exact ⟨hpos, by linarith, e2⟩
  · rintro ⟨hpos, h1, h2⟩
    refine ⟨⟨by simp [h1, h2], hpos⟩, Multiplicative.ofAdd 1, by decide, ?_⟩
    change (Matrix.SpecialLinearGroup.toLin'.comp parabolicHom) _ x = x
    rw [parabolic_apply, parabolicMatrix_mulVec]
    ext i; fin_cases i <;> simp [h1, h2]

theorem exists_decoration_cuspCylinder (t : ℝ) (ht : 0 < t) :
    ∃ d : cuspCylinder.Decoration, d.vectors = {![t, t, 0]} := by
  have hv : (![t, t, 0] : Fin 3 → ℝ) ∈ cuspCylinder.cuspVectors :=
    mem_cuspVectors_cuspCylinder.mpr ⟨by simpa using ht, by simp, by simp⟩
  refine ⟨⟨{![t, t, 0]}, ?_, fun x hx => ?_, fun g y hy => ?_⟩, rfl⟩
  · rintro y rfl; exact hv
  · obtain ⟨hpos, h1, h2⟩ := mem_cuspVectors_cuspCylinder.mp hx
    refine ⟨t / x 0, ⟨div_pos ht hpos, ?_⟩, fun s hs' => ?_⟩
    · rw [Set.mem_singleton_iff]
      ext i; fin_cases i <;> simp [h1, h2] <;> field_simp
    · obtain ⟨-, hs⟩ := hs'
      rw [Set.mem_singleton_iff] at hs
      have := congrFun hs 0
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at this
      rw [eq_div_iff hpos.ne']; exact this
  · rw [Set.mem_singleton_iff] at hy ⊢
    subst hy
    change (Matrix.SpecialLinearGroup.toLin'.comp parabolicHom) _ _ = _
    rw [parabolic_apply, parabolicMatrix_mulVec]
    ext i; fin_cases i <;> simp

theorem not_isPuncturedFiniteArea_cuspCylinder : ¬ cuspCylinder.IsPuncturedFiniteArea := by
  intro hρ
  obtain ⟨D, -, hD, hcov⟩ := hρ.exists_idealCover
  obtain ⟨c, hc, -⟩ := hcov ![1, 0, 0] (by rw [mem_quadricSheet_iff]; simp)
  obtain ⟨h0c, hpos⟩ := hD c hc 0
  obtain ⟨-, a1, a2⟩ := mem_cuspVectors_cuspCylinder.mp h0c
  obtain ⟨-, b1, b2⟩ := mem_cuspVectors_cuspCylinder.mp (hD c hc 1).1
  rw [show (0 : Fin 3) + 1 = 1 from rfl, mostlyMinusPairing_apply, a1, a2, b1, b2] at hpos
  linarith

theorem cuspCylinder_fg_cuspOrbits : Group.FG (Multiplicative ℤ) ∧
    ∃ F : Set (Fin 3 → ℝ), F.Finite ∧ F.Nonempty ∧ F ⊆ cuspCylinder.cuspVectors ∧
      ∀ x ∈ cuspCylinder.cuspVectors, ∃ g, ∃ y ∈ F, ∃ t : ℝ, 0 < t ∧
        cuspCylinder.toHom g x = t • y := by
  refine ⟨inferInstance, {![1, 1, 0]}, Set.finite_singleton _, Set.singleton_nonempty _, ?_, ?_⟩
  · rintro y rfl
    exact mem_cuspVectors_cuspCylinder.mpr ⟨by simp, by simp, by simp⟩
  · intro x hx
    obtain ⟨hpos, h1, h2⟩ := mem_cuspVectors_cuspCylinder.mp hx
    refine ⟨1, _, rfl, x 0, hpos, ?_⟩
    rw [map_one]
    ext i; fin_cases i <;> simp [h1, h2]


def planeAction : FuchsianAction Unit where
  toHom := 1
  det_eq_one _ := by simp
  pairing_apply _ _ _ := by simp
  apply_mem _ ξ hξ := by simpa using hξ
  eq_one_of_apply_eq _ _ _ _ := Subsingleton.elim _ _
  finite_setOf _ _ _ := Set.toFinite _

theorem cuspVectors_planeAction : planeAction.cuspVectors = ∅ := by
  ext x
  simp only [cuspVectors, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  rintro - ⟨g, hg, -⟩
  exact hg (Subsingleton.elim _ _)

theorem not_isPuncturedFiniteArea_planeAction : ¬ planeAction.IsPuncturedFiniteArea := by
  intro hρ
  obtain ⟨F, -, ⟨x, hx⟩, hF, -⟩ := hρ.exists_cuspOrbits
  have := hF hx
  rw [cuspVectors_planeAction] at this
  exact this


def boostMatrix (k : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cosh k, -Real.sinh k, 0; -Real.sinh k, Real.cosh k, 0; 0, 0, 1]

theorem boostMatrix_mulVec (k : ℝ) (ξ : Fin 3 → ℝ) : boostMatrix k *ᵥ ξ =
    ![Real.cosh k * ξ 0 - Real.sinh k * ξ 1, -Real.sinh k * ξ 0 + Real.cosh k * ξ 1, ξ 2] := by
  ext i; fin_cases i <;> simp [boostMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem boostMatrix_mul (k l : ℝ) : boostMatrix k * boostMatrix l = boostMatrix (k + l) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [boostMatrix, Matrix.mul_apply, Fin.sum_univ_three, Real.cosh_add, Real.sinh_add] <;>
    ring

theorem det_boostMatrix (k : ℝ) : (boostMatrix k).det = 1 := by
  simp [boostMatrix, Matrix.det_fin_three]
  linear_combination Real.cosh_sq_sub_sinh_sq k

def boostHom : Multiplicative ℤ →* Matrix.SpecialLinearGroup (Fin 3) ℝ where
  toFun g := ⟨boostMatrix (Multiplicative.toAdd g : ℤ), det_boostMatrix _⟩
  map_one' := by
    apply Subtype.ext
    change boostMatrix ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℝ) = 1
    rw [toAdd_one, Int.cast_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp [boostMatrix]
  map_mul' g h := by
    apply Subtype.ext
    change boostMatrix _ = boostMatrix _ * boostMatrix _
    rw [boostMatrix_mul, toAdd_mul, Int.cast_add]

theorem boost_apply (g : Multiplicative ℤ) (ξ : Fin 3 → ℝ) :
    (Matrix.SpecialLinearGroup.toLin'.comp boostHom) g ξ =
      boostMatrix (Multiplicative.toAdd g : ℤ) *ᵥ ξ := by
  rw [MonoidHom.comp_apply, Matrix.SpecialLinearGroup.toLin'_apply, Matrix.toLin'_apply]; rfl

theorem add_pos_of_mem {ξ : Fin 3 → ℝ} (hξ : ξ ∈ SpaceForm.quadricSheet (-1 : SignType) 2) :
    0 < ξ 0 + ξ 1 := by
  rw [mem_quadricSheet_iff, mostlyMinusPairing_apply] at hξ
  nlinarith [hξ.1, hξ.2, sq_nonneg (ξ 2), sq_nonneg (ξ 0 - ξ 1)]

theorem boost_sub (k : ℝ) (ξ : Fin 3 → ℝ) :
    (Real.cosh k * ξ 0 - Real.sinh k * ξ 1) - (-Real.sinh k * ξ 0 + Real.cosh k * ξ 1) =
      Real.exp k * (ξ 0 - ξ 1) := by
  rw [← Real.cosh_add_sinh (x := k)]; ring

def hyperbolicCylinder : FuchsianAction (Multiplicative ℤ) where
  toHom := Matrix.SpecialLinearGroup.toLin'.comp boostHom
  det_eq_one g := by
    rw [MonoidHom.comp_apply, Matrix.SpecialLinearGroup.toLin'_to_linearMap, LinearMap.det_toLin']
    exact (boostHom g).2
  pairing_apply g x y := by
    rw [boost_apply, boost_apply, boostMatrix_mulVec, boostMatrix_mulVec]
    simp only [mostlyMinusPairing_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination (x 0 * y 0 - x 1 * y 1) *
      Real.cosh_sq_sub_sinh_sq ((Multiplicative.toAdd g : ℤ) : ℝ)
  apply_mem g ξ hξ := by
    have hu := sub_pos_of_mem hξ
    have hw := add_pos_of_mem hξ
    rw [mem_quadricSheet_iff, mostlyMinusPairing_apply] at hξ ⊢
    rw [boost_apply, boostMatrix_mulVec]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    set k : ℝ := ((Multiplicative.toAdd g : ℤ) : ℝ)
    refine ⟨by linear_combination hξ.1 + (ξ 0 ^ 2 - ξ 1 ^ 2) * Real.cosh_sq_sub_sinh_sq k, ?_⟩
    have key : 2 * (Real.cosh k * ξ 0 - Real.sinh k * ξ 1) =
        Real.exp k * (ξ 0 - ξ 1) + Real.exp (-k) * (ξ 0 + ξ 1) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    nlinarith [mul_pos (Real.exp_pos k) hu, mul_pos (Real.exp_pos (-k)) hw]
  eq_one_of_apply_eq g ξ hξ h := by
    have hu := sub_pos_of_mem hξ
    rw [boost_apply, boostMatrix_mulVec] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have e : Real.exp ((Multiplicative.toAdd g : ℤ) : ℝ) * (ξ 0 - ξ 1) = 1 * (ξ 0 - ξ 1) := by
      rw [← boost_sub]; linear_combination h0 - h1
    have hk := (Real.exp_eq_one_iff _).mp (mul_right_cancel₀ hu.ne' e)
    exact toAdd_eq_zero.mp (Int.cast_eq_zero.mp hk)
  finite_setOf K hK hc := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨ξm, hξm, hmin⟩ := hc.exists_isMinOn hne
      (f := fun ξ : Fin 3 → ℝ => ξ 0 - ξ 1) (by fun_prop)
    obtain ⟨ξM, -, hmax⟩ := hc.exists_isMaxOn hne
      (f := fun ξ : Fin 3 → ℝ => ξ 0 - ξ 1) (by fun_prop)
    have hm : 0 < ξm 0 - ξm 1 := sub_pos_of_mem (hK hξm)
    set m := ξm 0 - ξm 1
    set M := ξM 0 - ξM 1
    refine ((Set.finite_Icc (-⌈M / m⌉) ⌈M / m⌉).image Multiplicative.ofAdd).subset ?_
    rintro g ⟨_, ⟨ξ, hξK, rfl⟩, hK'⟩
    have hu : m ≤ ξ 0 - ξ 1 := hmin hξK
    have hu' : ξ 0 - ξ 1 ≤ M := hmax hξK
    have hv := hmin hK'
    have hv' := hmax hK'
    simp only [Set.mem_ofPred_eq] at hv hv'
    rw [boost_apply, boostMatrix_mulVec] at hv hv'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hv hv'
    set k : ℝ := ((Multiplicative.toAdd g : ℤ) : ℝ) with hk_def
    rw [boost_sub] at hv hv'
    have hE := Real.add_one_le_exp k
    have hF := Real.add_one_le_exp (-k)
    have hEF : Real.exp k * Real.exp (-k) = 1 := by rw [← Real.exp_add]; simp
    have hEpos := Real.exp_pos k
    have hFpos := Real.exp_pos (-k)
    have hk1 : k * m ≤ M := by
      linarith [mul_le_mul_of_nonneg_left hu hEpos.le, mul_le_mul_of_nonneg_right hE hm.le]
    have hk2 : -k * m ≤ M := by
      have hc : Real.exp (-k) * (Real.exp k * (ξ 0 - ξ 1)) = ξ 0 - ξ 1 := by
        rw [← mul_assoc, mul_comm (Real.exp (-k)), hEF, one_mul]
      linarith [mul_le_mul_of_nonneg_left hv hFpos.le, mul_le_mul_of_nonneg_right hF hm.le]
    have hk' : |k| ≤ M / m := by
      rw [le_div_iff₀ hm]
      rcases abs_choice k with h | h <;> rw [h] <;> linarith
    have hceil := Int.le_ceil (M / m)
    obtain ⟨hlo, hhi⟩ := abs_le.mp hk'
    refine ⟨Multiplicative.toAdd g, ⟨?_, ?_⟩, rfl⟩
    · exact_mod_cast (show ((-⌈M / m⌉ : ℤ) : ℝ) ≤ ((Multiplicative.toAdd g : ℤ) : ℝ) by
        push_cast; linarith [hk_def])
    · exact_mod_cast (show ((Multiplicative.toAdd g : ℤ) : ℝ) ≤ ((⌈M / m⌉ : ℤ) : ℝ) by
        linarith [hk_def])

theorem cuspVectors_hyperbolicCylinder : hyperbolicCylinder.cuspVectors = ∅ := by
  ext x
  simp only [cuspVectors, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hnull, hpos⟩ ⟨g, hg, hfix⟩
  change (Matrix.SpecialLinearGroup.toLin'.comp boostHom) g x = x at hfix
  rw [boost_apply, boostMatrix_mulVec] at hfix
  have h0 := congrFun hfix 0
  have h1 := congrFun hfix 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  set k : ℝ := ((Multiplicative.toAdd g : ℤ) : ℝ) with hk_def
  have hk : k ≠ 0 := by
    rw [hk_def, Int.cast_ne_zero]; exact fun h => hg (toAdd_eq_zero.mp h)
  have hE : Real.exp k ≠ 1 := fun h => hk ((Real.exp_eq_one_iff _).mp h)
  have hF : Real.exp (-k) ≠ 1 := fun h => hk (neg_eq_zero.mp ((Real.exp_eq_one_iff _).mp h))
  have eu : (Real.exp k - 1) * (x 0 - x 1) = 0 := by
    have := boost_sub k x
    linear_combination h0 - h1 - this
  have ew : (Real.exp (-k) - 1) * (x 0 + x 1) = 0 := by
    rw [← Real.cosh_sub_sinh (x := k)]; linear_combination h0 + h1
  have a1 := (mul_eq_zero.mp eu).resolve_left (sub_ne_zero.mpr hE)
  have a2 := (mul_eq_zero.mp ew).resolve_left (sub_ne_zero.mpr hF)
  linarith

theorem not_isPuncturedFiniteArea_hyperbolicCylinder :
    ¬ hyperbolicCylinder.IsPuncturedFiniteArea := by
  intro hρ
  obtain ⟨F, -, ⟨x, hx⟩, hF, -⟩ := hρ.exists_cuspOrbits
  have := hF hx
  rw [cuspVectors_hyperbolicCylinder] at this
  exact this


theorem isPuncturedFiniteArea_of_punctured {π : Type*} [Group π]
    (ρ : PuncturedFuchsianAction π) : ρ.toFuchsianAction.IsPuncturedFiniteArea :=
  ρ.isPuncturedFiniteArea

end PennerWideningCuspCylinder
