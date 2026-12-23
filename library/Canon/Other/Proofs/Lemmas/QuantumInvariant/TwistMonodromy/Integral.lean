import Canon.Other.Proofs.Lemmas.QuantumInvariant.TwistMonodromy.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The twist monodromy at minus one

At `p = -1` the twist matrices are integral shears. They generate a free group of matrices in
which every element of trace of absolute value two is conjugate to a power of one of three
parabolic elements, those of the first twist, of the second twist and of their product.
-/

noncomputable section

open Matrix

namespace Canon.TwistMonodromy

/-- The integral matrix of a word: the monodromy at `p = -1`. -/
def integral : FreeGroup Bool →* GL (Fin 2) ℤ :=
  monodromy (-1)

/-- The matrix of the first twist at `-1`. -/
theorem coe_horizontal_neg_one : (horizontal (-1 : ℤˣ) : Matrix (Fin 2) (Fin 2) ℤ) =
    !![1, 1; 0, 1] := by
  simp [horizontal]

/-- The matrix of the second twist at `-1`. -/
theorem coe_vertical_neg_one : (vertical (-1 : ℤˣ) : Matrix (Fin 2) (Fin 2) ℤ) =
    !![1, 0; -4, 1] := by
  simp [vertical]

/-- Integral matrices act on pairs of integers. -/
def pairAction : GL (Fin 2) ℤ →* Equiv.Perm (Fin 2 → ℤ) where
  toFun g :=
    { toFun := fun v => (g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v
      invFun := fun v => ((g⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v
      left_inv := fun v => by simp [mulVec_mulVec]
      right_inv := fun v => by simp [mulVec_mulVec] }
  map_one' := Equiv.ext fun v => by simp
  map_mul' g h := Equiv.ext fun v => by simp [mulVec_mulVec]

/-- A power of the first shear. -/
theorem coe_horizontal_zpow (k : ℤ) :
    ((horizontal (-1 : ℤˣ) ^ k : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, k; 0, 1] := by
  induction k using Int.induction_on with
  | zero => simp [one_fin_two]
  | succ i hi =>
    rw [_root_.zpow_add, zpow_one, Units.val_mul, hi, coe_horizontal_neg_one]
    simp; ring
  | pred i hi =>
    rw [_root_.zpow_sub, zpow_one, Units.val_mul, hi]
    simp [horizontal, Units.inv_mk]; ring

/-- A power of the second shear. -/
theorem coe_vertical_zpow (k : ℤ) :
    ((vertical (-1 : ℤˣ) ^ k : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, 0; -4 * k, 1] := by
  induction k using Int.induction_on with
  | zero => simp [one_fin_two]
  | succ i hi =>
    rw [_root_.zpow_add, zpow_one, Units.val_mul, hi, coe_vertical_neg_one]
    simp; ring
  | pred i hi =>
    rw [_root_.zpow_sub, zpow_one, Units.val_mul, hi]
    simp [vertical, Units.inv_mk]; ring

/-- The matrix whose multiples make up the powers of the product of the two shears. -/
def parabolic : Matrix (Fin 2) (Fin 2) ℤ := !![-2, 1; -4, 2]

/-- A power of the product of the two shears. -/
theorem coe_mul_zpow (k : ℤ) :
    ((integral ((FreeGroup.of false * FreeGroup.of true) ^ k) : GL (Fin 2) ℤ) :
        Matrix (Fin 2) (Fin 2) ℤ) =
      (((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) • (1 - k • parabolic) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i hi =>
    rw [_root_.zpow_add, zpow_one, map_mul, Units.val_mul, hi, integral, map_mul, Units.val_mul,
      monodromy_of_false, monodromy_of_true, coe_horizontal_neg_one, coe_vertical_neg_one,
      _root_.zpow_add]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [parabolic, one_fin_two] <;> ring
  | pred i hi =>
    rw [_root_.zpow_sub, zpow_one, map_mul, Units.val_mul, hi, map_inv, integral, map_mul,
      monodromy_of_false, monodromy_of_true, _root_.mul_inv_rev, Units.val_mul, _root_.zpow_sub]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [horizontal, vertical, parabolic, one_fin_two, Units.inv_mk] <;> ring

/-- The two ping-pong sets of the shears. -/
def pingPongSet (b : Bool) : Set (Fin 2 → ℤ) :=
  bif b then {v | 2 * |v 0| < |v 1|} else {v | |v 1| < 2 * |v 0|}

/-- The two shears generate a free group. -/
theorem integral_injective : Function.Injective integral := by
  suffices h : Function.Injective (pairAction.comp integral) from
    fun _ _ hab => h (congrArg pairAction hab)
  let f : Bool → FreeGroup Unit →* Equiv.Perm (Fin 2 → ℤ) := fun b =>
    FreeGroup.lift fun _ => pairAction (integral (FreeGroup.of b))
  have hf : pairAction.comp integral =
      (Monoid.CoprodI.lift f).comp (@freeGroupEquivCoprodI Bool).toMonoidHom :=
    FreeGroup.ext_hom _ _ fun b => by simp [f]
  rw [hf, MonoidHom.coe_comp]
  refine Function.Injective.comp ?_ (MulEquiv.injective _)
  refine Monoid.CoprodI.lift_injective_of_ping_pong f (Or.inr ⟨false, ?_⟩) pingPongSet ?_ ?_ ?_
  · have : Infinite (FreeGroup Unit) :=
      FreeGroup.freeGroupUnitEquivInt.infinite_iff.2 inferInstance
    exact (Cardinal.natCast_le_aleph0).trans (Cardinal.infinite_iff.1 inferInstance)
  · intro b
    cases b
    · exact ⟨![1, 0], by simp [pingPongSet]⟩
    · exact ⟨![0, 1], by simp [pingPongSet]⟩
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    cases i <;> cases j <;> first | exact absurd rfl hij | skip
    · intro v hv hv'
      simp only [pingPongSet, cond_false, cond_true, Set.mem_ofPred_eq] at hv hv'
      omega
    · intro v hv hv'
      simp only [pingPongSet, cond_false, cond_true, Set.mem_ofPred_eq] at hv hv'
      omega
  · intro i j hij h hh
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, FreeGroup.of () ^ k = h :=
      ⟨FreeGroup.freeGroupUnitEquivInt h, FreeGroup.freeGroupUnitEquivInt.symm_apply_apply h⟩
    have hk : k ≠ 0 := fun hk => hh (by simp [hk])
    rintro _ ⟨v, hv, rfl⟩
    show f i (FreeGroup.of () ^ k) v ∈ _
    simp only [f, map_zpow, FreeGroup.lift_apply_of]
    rw [← map_zpow]
    cases i <;> cases j <;> first | exact absurd rfl hij | skip
    · simp only [pingPongSet, cond_true, cond_false, Set.mem_ofPred_eq] at hv ⊢
      simp only [pairAction, integral, monodromy_of_false, MonoidHom.coe_mk, OneHom.coe_mk,
        Equiv.coe_fn_mk, coe_horizontal_zpow]
      simp [mulVec, dotProduct, Fin.sum_univ_two]
      have h1 : |v 1| ≤ |k * v 1| := by
        rw [abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hk)
      have h2 := abs_sub_abs_le_abs_sub (k * v 1) (-v 0)
      rw [abs_neg, sub_neg_eq_add, add_comm] at h2
      linarith
    · simp only [pingPongSet, cond_true, cond_false, Set.mem_ofPred_eq] at hv ⊢
      simp only [pairAction, integral, monodromy_of_true, MonoidHom.coe_mk, OneHom.coe_mk,
        Equiv.coe_fn_mk, coe_vertical_zpow]
      simp [mulVec, dotProduct, Fin.sum_univ_two]
      have h1 : 4 * |v 0| ≤ |4 * k * v 0| := by
        rw [abs_mul, abs_mul]
        have := mul_le_mul_of_nonneg_right (Int.one_le_abs hk) (abs_nonneg (v 0))
        norm_num
        linarith
      have h2 := abs_sub_abs_le_abs_sub (4 * k * v 0) (v 1)
      rw [abs_sub_comm] at h2
      rw [← sub_eq_neg_add]
      linarith

/-- The entries of an integral word modulo four: it is unipotent upper triangular. -/
theorem integral_mod_four (w : FreeGroup Bool) :
    let M := (integral w : Matrix (Fin 2) (Fin 2) ℤ)
    M.det = 1 ∧ 4 ∣ M 1 0 ∧ 4 ∣ M 0 0 - 1 ∧ 4 ∣ M 1 1 - 1 := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of b => cases b <;> simp [integral, coe_horizontal_neg_one, coe_vertical_neg_one, det_fin_two]
  | inv_of b _ =>
    cases b <;> simp [integral, horizontal, vertical, Units.inv_mk, det_fin_two]
  | mul x y hx hy =>
    obtain ⟨d, ⟨c, hc⟩, ⟨a, ha⟩, ⟨e, he⟩⟩ := hx
    obtain ⟨d', ⟨c', hc'⟩, ⟨a', ha'⟩, ⟨e', he'⟩⟩ := hy
    simp only [map_mul, Units.val_mul, det_mul, d, d', mul_one, true_and]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    rw [sub_eq_iff_eq_add] at ha he ha' he'
    rw [hc, ha, he, hc', ha', he']
    exact ⟨⟨c * (4 * a' + 1) + (4 * e + 1) * c', by ring⟩,
      ⟨(4 * a * a' + a + a') + (integral x : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * c', by ring⟩,
      ⟨c * (integral y : Matrix (Fin 2) (Fin 2) ℤ) 0 1 + (4 * e * e' + e + e'), by ring⟩⟩

/-- A word is parabolic when it is conjugate to a power of a twist or of their product. -/
def IsParabolic (w : FreeGroup Bool) : Prop :=
  ∃ u g : FreeGroup Bool, ∃ k : ℤ, w = u * g ^ k * u⁻¹ ∧
    g ∈ ({FreeGroup.of false, FreeGroup.of true,
      FreeGroup.of false * FreeGroup.of true} : Set (FreeGroup Bool))

/-- Conjugates of parabolic words are parabolic. -/
theorem IsParabolic.conj {w : FreeGroup Bool} (h : IsParabolic w) (u : FreeGroup Bool) :
    IsParabolic (u * w * u⁻¹) := by
  obtain ⟨v, g, k, rfl, hg⟩ := h
  exact ⟨u * v, g, k, by group, hg⟩

/-- An eigenvector on the line of slope two makes a word a power of the product of the twists. -/
theorem isParabolic_of_mulVec_double {w : FreeGroup Bool} {ε x : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hx : x ≠ 0)
    (h : (integral w : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![x, 2 * x] = ε • ![x, 2 * x]) :
    IsParabolic w := by
  obtain ⟨hdet, ⟨c, hc⟩, ⟨a, ha⟩, ⟨e, he⟩⟩ := integral_mod_four w
  rw [sub_eq_iff_eq_add] at ha he
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  simp [mulVec, dotProduct, Fin.sum_univ_two, ha, hc, he] at e0 e1
  rw [det_fin_two, ha, hc, he] at hdet
  set b := (integral w : Matrix (Fin 2) (Fin 2) ℤ) 0 1 with hb
  have f0 : 4 * a + 1 + 2 * b = ε := mul_right_cancel₀ hx (by linear_combination e0)
  have f1 : 4 * c + (4 * e + 1) * 2 = 2 * ε :=
    mul_right_cancel₀ hx (by linear_combination e1)
  have hsum : (4 * a + 1) + (4 * e + 1) = 2 * ε := by
    rcases hε with rfl | rfl
    · rw [show b = -2 * a by omega, show c = -2 * e by omega] at hdet
      ring_nf at hdet
      omega
    · rw [show b = -2 * a - 1 by omega, show c = -2 * e - 1 by omega] at hdet
      ring_nf at hdet
      omega
  refine ⟨1, FreeGroup.of false * FreeGroup.of true, -ε * b, ?_, by simp⟩
  simp only [one_mul, inv_one, mul_one]
  refine (integral_injective (Units.ext ?_)).symm
  have hsign : ((-1 : ℤˣ) ^ (-ε * b) : ℤˣ) = if ε = 1 then 1 else -1 := by
    rcases hε with rfl | rfl
    · rw [if_pos rfl]
      have : Even b := ⟨-a, by omega⟩
      exact Even.neg_one_zpow (by simpa using this)
    · rw [if_neg (by norm_num)]
      have : Odd b := ⟨-a - 1, by omega⟩
      exact Odd.neg_one_zpow (by simpa using this)
  rw [coe_mul_zpow, hsign]
  rcases hε with rfl | rfl <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [parabolic, one_fin_two, ha, hc, he, ← hb] <;> omega

/-- An eigenvector with eigenvalue `±1` makes a word parabolic. -/
theorem isParabolic_of_mulVec_eq {w : FreeGroup Bool} {ε x y : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hne : x ≠ 0 ∨ y ≠ 0)
    (h : (integral w : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![x, y] = ε • ![x, y]) :
    IsParabolic w := by
  induction hn : x.natAbs + y.natAbs using Nat.strong_induction_on generalizing w x y with
  | _ n ih =>
  subst hn
  by_cases hstep : x ≠ 0 ∧ y ≠ 0 ∧ |y| ≠ 2 * |x|
  · obtain ⟨g, x', y', hg, hlt, hne'⟩ : ∃ (g : FreeGroup Bool) (x' y' : ℤ),
        (integral g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![x, y] = ![x', y'] ∧
          x'.natAbs + y'.natAbs < x.natAbs + y.natAbs ∧ (x' ≠ 0 ∨ y' ≠ 0) := by
      obtain ⟨hx, hy, hne2⟩ := hstep
      rcases lt_or_gt_of_ne hne2 with hlt' | hlt'
      · rcases lt_or_gt_of_ne (mul_ne_zero hx hy) with hs | hs
        · refine ⟨FreeGroup.of false, x + y, y, ?_, ?_, Or.inr hy⟩
          · ext i; fin_cases i <;>
              (simp [integral, coe_horizontal_neg_one]; try ring)
          · rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hlt'
            rcases mul_neg_iff.1 hs with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · refine ⟨(FreeGroup.of false)⁻¹, x - y, y, ?_, ?_, Or.inr hy⟩
          · ext i; fin_cases i <;>
              (simp [integral, horizontal, Units.inv_mk]; try ring)
          · rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hlt'
            rcases mul_pos_iff.1 hs with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · rcases lt_or_gt_of_ne (mul_ne_zero hx hy) with hs | hs
        · refine ⟨(FreeGroup.of true)⁻¹, x, 4 * x + y, ?_, ?_, Or.inl hx⟩
          · ext i; fin_cases i <;>
              (simp [integral, vertical, Units.inv_mk]; try ring)
          · rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hlt'
            rcases mul_neg_iff.1 hs with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · refine ⟨FreeGroup.of true, x, -4 * x + y, ?_, ?_, Or.inl hx⟩
          · ext i; fin_cases i <;>
              (simp [integral, coe_vertical_neg_one]; try ring)
          · rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hlt'
            rcases mul_pos_iff.1 hs with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have h' : (integral (g * w * g⁻¹) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![x', y'] =
        ε • ![x', y'] := by
      rw [← hg, mulVec_mulVec, ← Units.val_mul, ← map_mul]
      simp only [inv_mul_cancel_right, map_mul, Units.val_mul, ← mulVec_mulVec, h,
        mulVec_smul]
    simpa [mul_assoc] using (ih _ hlt (w := g * w * g⁻¹) hne' h' rfl).conj g⁻¹
  · obtain ⟨hdet, ⟨c, hc⟩, ⟨a, ha⟩, ⟨e, he⟩⟩ := integral_mod_four w
    rw [sub_eq_iff_eq_add] at ha he
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    simp [mulVec, dotProduct, Fin.sum_univ_two, ha, hc, he] at e0 e1
    rw [det_fin_two, ha, hc, he] at hdet
    have key : ∀ g : FreeGroup Bool, (integral g : Matrix (Fin 2) (Fin 2) ℤ) =
        (integral w : Matrix (Fin 2) (Fin 2) ℤ) → g = w :=
      fun g hg => integral_injective (Units.ext hg)
    rcases eq_or_ne y 0 with rfl | hy
    · have hx : x ≠ 0 := by simpa using hne
      have hc0 : c = 0 := by simpa [hx] using e1
      have hea : 4 * a + 1 = ε := mul_right_cancel₀ hx (by linear_combination e0)
      have ha0 : a = 0 := by omega
      subst hc0 ha0
      have he0 : e = 0 := by linarith
      subst he0
      refine ⟨1, FreeGroup.of false,
        (integral w : Matrix (Fin 2) (Fin 2) ℤ) 0 1, ?_, by simp⟩
      simp only [one_mul, inv_one, mul_one]
      refine (key _ ?_).symm
      rw [map_zpow, show integral (FreeGroup.of false) = horizontal (-1) from monodromy_of_false _,
        coe_horizontal_zpow]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ha, hc, he]
    · rcases eq_or_ne x 0 with rfl | hx
      · have hb0 : (integral w : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := by simpa [hy] using e0
        have hee : 4 * e + 1 = ε := mul_right_cancel₀ hy (by linear_combination e1)
        have he0 : e = 0 := by omega
        subst he0
        rw [hb0] at hdet
        have ha0 : a = 0 := by linarith
        subst ha0
        refine ⟨1, FreeGroup.of true, -c, ?_, by simp⟩
        simp only [one_mul, inv_one, mul_one]
        refine (key _ ?_).symm
        rw [map_zpow, show integral (FreeGroup.of true) = vertical (-1) from monodromy_of_true _,
          coe_vertical_zpow]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [ha, hc, he, hb0]
      · have habs : |y| = 2 * |x| := by
          by_contra hne2
          exact hstep ⟨hx, hy, hne2⟩
        rcases abs_eq_abs.1 (show |y| = |2 * x| by rw [habs, abs_mul, abs_two]) with hy2 | hy2
        · subst hy2
          exact isParabolic_of_mulVec_double hε hx h
        · subst hy2
          have h' : (integral (FreeGroup.of false * w * (FreeGroup.of false)⁻¹) :
              Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![-x, -(2 * x)] = ε • ![-x, -(2 * x)] := by
            have hg : (integral (FreeGroup.of false) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
                ![x, -(2 * x)] = ![-x, -(2 * x)] := by
              ext i; fin_cases i <;> (simp [integral, coe_horizontal_neg_one]; try ring)
            rw [← hg, mulVec_mulVec, ← Units.val_mul, ← map_mul]
            simp only [inv_mul_cancel_right, map_mul, Units.val_mul, ← mulVec_mulVec, h,
              mulVec_smul]
          have := isParabolic_of_mulVec_double (w := FreeGroup.of false * w *
            (FreeGroup.of false)⁻¹) hε (x := -x) (by simpa using hx) (by simpa [mul_neg] using h')
          simpa [mul_assoc] using this.conj (FreeGroup.of false)⁻¹

/-- A word that is not parabolic has trace of absolute value greater than two. -/
theorem two_lt_abs_trace {w : FreeGroup Bool} (hw : ¬ IsParabolic w) :
    2 < |(integral w : Matrix (Fin 2) (Fin 2) ℤ).trace| := by
  obtain ⟨hdet, ⟨c, hc⟩, ⟨a, ha⟩, ⟨e, he⟩⟩ := integral_mod_four w
  rw [sub_eq_iff_eq_add] at ha he
  by_contra hle
  rw [trace_fin_two, ha, he] at hle
  obtain ⟨ε, hε, hsum⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ 4 * a + 1 + (4 * e + 1) = 2 * ε := by
    rw [not_lt, abs_le] at hle
    rcases (show a + e = 0 ∨ a + e = -1 by omega) with h | h
    · exact ⟨1, Or.inl rfl, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega⟩
  have hker : ((integral w : Matrix (Fin 2) (Fin 2) ℤ) - ε • 1).det = 0 := by
    have hd := hdet
    rw [det_fin_two] at hd ⊢
    rcases hε with rfl | rfl <;> simp [ha, hc, he] at hd ⊢
    · linear_combination hd - hsum
    · linear_combination hd + hsum
  obtain ⟨v, hv, hzero⟩ := exists_mulVec_eq_zero_iff.2 hker
  rw [sub_mulVec, sub_eq_zero, smul_mulVec, one_mulVec] at hzero
  have hv' : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  refine hw (isParabolic_of_mulVec_eq (x := v 0) (y := v 1) hε ?_ (by rw [← hv']; exact hzero))
  by_contra h0
  push Not at h0
  exact hv (by rw [hv', h0.1, h0.2]; simp)

/-- A parabolic word has trace of absolute value two. -/
theorem abs_trace_eq_two {w : FreeGroup Bool} (hw : IsParabolic w) :
    |(integral w : Matrix (Fin 2) (Fin 2) ℤ).trace| = 2 := by
  obtain ⟨u, g, k, rfl, hg⟩ := hw
  rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, trace_units_conj]
  rcases hg with rfl | rfl | rfl
  · rw [map_zpow, show integral (FreeGroup.of false) = horizontal (-1) from monodromy_of_false _,
      coe_horizontal_zpow]
    norm_num [trace_fin_two]
  · rw [map_zpow, show integral (FreeGroup.of true) = vertical (-1) from monodromy_of_true _,
      coe_vertical_zpow]
    norm_num [trace_fin_two]
  · rw [coe_mul_zpow, trace_smul]
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ k) with h | h <;>
      simp [h, parabolic, trace_fin_two]

/-- The first twist times the inverse of the second is not parabolic: its trace is six. -/
theorem not_isParabolic_false_mul_inv_true :
    ¬ IsParabolic (FreeGroup.of false * (FreeGroup.of true)⁻¹) := fun h => by
  have := abs_trace_eq_two h
  rw [map_mul, map_inv,
    show integral (FreeGroup.of false) = horizontal (-1) from monodromy_of_false _,
    show integral (FreeGroup.of true) = vertical (-1) from monodromy_of_true _,
    Units.val_mul] at this
  simp [horizontal, vertical, Units.inv_mk, trace_fin_two] at this

end Canon.TwistMonodromy

end
