import Canon.RepresentationTheory.Hecke.Periodic
import Canon.RepresentationTheory.Hecke.Periodic.Sanity
import Mathlib.GroupTheory.SpecificGroups.Dihedral

noncomputable section

open LaurentPolynomial DihedralGroup

namespace RT.Witnesses.RepresentationTheory.Hecke.Periodic

/-- The roots `2, -2`. -/
def a1Root : Fin 2 ↪ ℚ :=
  ⟨![2, -2], by intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h⟩

@[simp] theorem a1Root_zero : a1Root 0 = 2 := rfl
@[simp] theorem a1Root_one : a1Root 1 = -2 := rfl

/-- The coroots `1, -1`. -/
def a1Coroot : Fin 2 ↪ ℚ :=
  ⟨![1, -1], by intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h⟩

@[simp] theorem a1Coroot_zero : a1Coroot 0 = 1 := rfl
@[simp] theorem a1Coroot_one : a1Coroot 1 = -1 := rfl

/-- The root pairing of type `A₁` on `ℚ`, paired with itself by multiplication. -/
def a1 : RootPairing (Fin 2) ℚ ℚ ℚ where
  toLinearMap := LinearMap.mul ℚ ℚ
  root := a1Root
  coroot := a1Coroot
  root_coroot_two i := by fin_cases i <;> norm_num
  reflectionPerm _ := Equiv.swap 0 1
  reflectionPerm_root i j := by
    fin_cases i <;> fin_cases j <;> norm_num
  reflectionPerm_coroot i j := by
    fin_cases i <;> fin_cases j <;> norm_num

@[simp] theorem a1_root_zero : a1.root 0 = 2 := rfl
@[simp] theorem a1_root_one : a1.root 1 = -2 := rfl

theorem a1_coroot'_zero (x : ℚ) : a1.coroot' 0 x = x := by
  change x * 1 = x; ring

theorem a1_coroot'_one (x : ℚ) : a1.coroot' 1 x = -x := by
  change x * (-1) = -x; ring

theorem a1_reflection_apply (i : Fin 2) (x : ℚ) : a1.reflection i x = -x := by
  rw [RootPairing.reflection_apply]
  fin_cases i
  · change x - (x * 1) • (2 : ℚ) = -x; simp; ring
  · change x - (x * (-1)) • (-2 : ℚ) = -x; simp; ring

/-- The base `{α}`, `α = 2`. -/
def a1Base : a1.Base where
  support := {0}
  linearIndepOn_root := by
    simp only [Finset.coe_singleton]
    exact (linearIndepOn_singleton_iff ℚ).mpr (by simp)
  linearIndepOn_coroot := by
    simp only [Finset.coe_singleton]
    exact (linearIndepOn_singleton_iff ℚ).mpr (by simp [a1])
  root_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp⟩)
  coroot_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp [a1]⟩)

theorem a1Base_isPos_zero : a1Base.IsPos 0 := by
  rw [RootPairing.Base.IsPos, RootPairing.Base.height_one_of_mem_support (by simp [a1Base])]
  norm_num

theorem a1Base_not_isPos_one : ¬ a1Base.IsPos 1 := by
  have h : a1.root 1 = ∑ j ∈ a1Base.support, (-Pi.single 0 1 : Fin 2 → ℤ) j • a1.root j := by
    simp [a1Base]
  rw [RootPairing.Base.IsPos, RootPairing.Base.height_eq_sum h]
  simp [a1Base]

theorem a1Base_isPos_iff (j : Fin 2) : a1Base.IsPos j ↔ j = 0 := by
  match j with
  | 0 => simpa using a1Base_isPos_zero
  | 1 => simpa using a1Base_not_isPos_one

theorem card_isPos : Nat.card {j // a1Base.IsPos j} = 1 := by
  simp only [a1Base_isPos_iff]
  simp

/-- `ZMod 0 = ℤ`. -/
abbrev zc : ZMod 0 →+* ℤ := ZMod.castHom (dvd_refl 0) ℤ

theorem zc_injective : Function.Injective zc := ZMod.castHom_injective ℤ

@[simp] theorem intCast_zc (k : ZMod 0) : ((zc k : ℤ) : ZMod 0) = k := ZMod.intCast_zmod_cast k

@[simp] theorem zc_intCast (k : ℤ) : zc (Int.cast k : ZMod 0) = k := by
  rw [ZMod.castHom_apply, ZMod.cast_intCast', Int.cast_id]

/-- `r k ↦ (x ↦ x - 2k)`, `sr k ↦ (x ↦ 2k - x) = s_{α,k}`. -/
def dihAct : DihedralGroup 0 → ℚ ≃ᵃ[ℚ] ℚ
  | r k => AffineEquiv.constVAdd ℚ ℚ (-2 * (zc k : ℚ))
  | sr k => (LinearEquiv.neg ℚ).toAffineEquiv.trans (AffineEquiv.constVAdd ℚ ℚ (2 * (zc k : ℚ)))

theorem dihAct_r (k : ZMod 0) (x : ℚ) : dihAct (r k) x = x - 2 * (zc k : ℚ) := by
  simp only [dihAct, AffineEquiv.constVAdd_apply, vadd_eq_add]; ring

theorem dihAct_sr (k : ZMod 0) (x : ℚ) : dihAct (sr k) x = 2 * (zc k : ℚ) - x := by
  simp only [dihAct, AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply, vadd_eq_add,
    LinearEquiv.coe_toAffineEquiv, LinearEquiv.neg_apply]; ring

/-- The action of `D_∞` on `ℚ` by affine automorphisms. -/
def dihHom : DihedralGroup 0 →* (ℚ ≃ᵃ[ℚ] ℚ) where
  toFun := dihAct
  map_one' := by ext x; change dihAct (r 0) x = x; rw [dihAct_r]; simp
  map_mul' a b := by
    ext x
    rw [AffineEquiv.mul_def, AffineEquiv.trans_apply]
    cases a with
    | r i => cases b with
      | r j => rw [r_mul_r, dihAct_r, dihAct_r, dihAct_r, map_add]; push_cast; ring
      | sr j => rw [r_mul_sr, dihAct_sr, dihAct_sr, dihAct_r, map_sub]; push_cast; ring
    | sr i => cases b with
      | r j => rw [sr_mul_r, dihAct_sr, dihAct_sr, dihAct_r, map_add]; push_cast; ring
      | sr j => rw [sr_mul_sr, dihAct_r, dihAct_sr, dihAct_sr, map_sub]; push_cast; ring

theorem dihHom_apply (g : DihedralGroup 0) : dihHom g = dihAct g := rfl

theorem dihHom_injective : Function.Injective dihHom := by
  intro a b h
  have h0 := congrArg (fun f : ℚ ≃ᵃ[ℚ] ℚ ↦ f 0) h
  have h1 := congrArg (fun f : ℚ ≃ᵃ[ℚ] ℚ ↦ f 1) h
  simp only [dihHom_apply] at h0 h1
  cases a with
  | r i => cases b with
    | r j =>
      rw [dihAct_r, dihAct_r] at h0
      have : zc i = zc j := by exact_mod_cast (by linarith : (zc i : ℚ) = zc j)
      rw [zc_injective this]
    | sr j =>
      rw [dihAct_r, dihAct_sr] at h0 h1
      linarith
  | sr i => cases b with
    | r j =>
      rw [dihAct_sr, dihAct_r] at h0 h1
      linarith
    | sr j =>
      rw [dihAct_sr, dihAct_sr] at h0
      have : zc i = zc j := by exact_mod_cast (by linarith : (zc i : ℚ) = zc j)
      rw [zc_injective this]

theorem affineReflection_zero (m : ℤ) : a1.affineReflection 0 m = dihAct (sr (Int.cast m)) := by
  ext x
  rw [RootPairing.affineReflection_apply, a1_reflection_apply, dihAct_sr, zc_intCast]
  simp; ring

theorem affineReflection_one (m : ℤ) : a1.affineReflection 1 m = dihAct (sr (Int.cast (-m))) := by
  ext x
  rw [RootPairing.affineReflection_apply, a1_reflection_apply, dihAct_sr, zc_intCast]
  simp; ring

theorem range_dihHom : dihHom.range = a1.affineWeylGroup := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    have hmem : ∀ k : ZMod 0, dihAct (sr k) ∈ a1.affineWeylGroup := fun k ↦ by
      have := affineReflection_zero (zc k)
      rw [intCast_zc] at this
      exact this ▸ Subgroup.subset_closure ⟨(0, zc k), rfl⟩
    cases g with
    | sr k => exact hmem k
    | r k =>
      have : dihHom (r k) = dihHom (sr 0) * dihHom (sr k) := by
        rw [← map_mul, sr_mul_sr, sub_zero]
      rw [this]
      exact Subgroup.mul_mem _ (hmem 0) (hmem k)
  · rw [RootPairing.affineWeylGroup, Subgroup.closure_le]
    rintro _ ⟨⟨i, m⟩, rfl⟩
    fin_cases i
    · exact ⟨sr (Int.cast m), (affineReflection_zero m).symm⟩
    · exact ⟨sr (Int.cast (-m)), (affineReflection_one m).symm⟩

/-- `W_a ≃* D_∞`. -/
def weylEquiv : a1.affineWeylGroup ≃* DihedralGroup 0 :=
  ((MonoidHom.ofInjective dihHom_injective).trans
    (MulEquiv.subgroupCongr range_dihHom)).symm

theorem coe_weylEquiv_symm (g : DihedralGroup 0) :
    ((weylEquiv.symm g : a1.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) = dihAct g := rfl

theorem coe_eq_dihAct (w : a1.affineWeylGroup) : (w : ℚ ≃ᵃ[ℚ] ℚ) = dihAct (weylEquiv w) := by
  rw [← coe_weylEquiv_symm, MulEquiv.symm_apply_apply]

/-- The Coxeter matrix of type `Ã₁` (the infinite dihedral group). -/
def cmA1 : CoxeterMatrix (Fin 2) where
  M := Matrix.of fun i j ↦ if i = j then 1 else 0
  isSymm := by unfold Matrix.IsSymm; aesop
  diagonal := by simp
  off_diagonal := by
    intro i j h
    simp [h]

/-- `s_i ↦ sr i`. -/
def realise : cmA1.Group →* DihedralGroup 0 :=
  cmA1.toCoxeterSystem.lift ⟨fun i ↦ sr ((i : ℕ) : ZMod 0), by
    intro i i'
    fin_cases i <;> fin_cases i' <;> simp [cmA1, sr_mul_sr]⟩

theorem realise_simple (i : Fin 2) : realise (cmA1.simple i) = sr ((i : ℕ) : ZMod 0) :=
  CoxeterSystem.lift_apply_simple _ _ i

/-- `a = s₀ s₁`. -/
abbrev rot : cmA1.Group := cmA1.simple 0 * cmA1.simple 1

theorem simple_zero_zpow (k : ℤ) :
    cmA1.simple 0 * rot ^ k = rot ^ (-k) * cmA1.simple 0 := by
  have h : SemiconjBy (cmA1.simple 0) rot rot⁻¹ := by
    unfold SemiconjBy rot
    have h0 := cmA1.toCoxeterSystem.simple_mul_simple_self 0
    have h1 := cmA1.toCoxeterSystem.simple_mul_simple_self 1
    simp only [CoxeterMatrix.toCoxeterSystem_simple] at h0 h1
    rw [mul_inv_rev, ← mul_assoc, h0, one_mul, inv_eq_of_mul_eq_one_right h0,
      inv_eq_of_mul_eq_one_right h1, mul_assoc, h0, mul_one]
  have := h.zpow_right k
  rw [inv_zpow', SemiconjBy] at this
  exact this

/-- The inverse of `realise`: `r k ↦ a^k`, `sr k ↦ s₀ a^k`. -/
def unrealise : DihedralGroup 0 →* cmA1.Group where
  toFun
    | r k => rot ^ (zc k : ℤ)
    | sr k => cmA1.simple 0 * rot ^ (zc k : ℤ)
  map_one' := by change rot ^ (0 : ℤ) = 1; simp
  map_mul' a b := by
    have h0 := cmA1.toCoxeterSystem.simple_mul_simple_self 0
    simp only [CoxeterMatrix.toCoxeterSystem_simple] at h0
    have hc : ∀ k : ℤ, rot ^ k * cmA1.simple 0 = cmA1.simple 0 * rot ^ (-k) := fun k ↦ by
      rw [simple_zero_zpow, neg_neg]
    cases a with
    | r i => cases b with
      | r j =>
        show rot ^ (zc (i + j)) = rot ^ (zc i) * rot ^ (zc j)
        rw [map_add, zpow_add]
      | sr j =>
        show cmA1.simple 0 * rot ^ (zc (j - i)) = rot ^ (zc i) * (cmA1.simple 0 * rot ^ (zc j))
        rw [← mul_assoc, hc, mul_assoc, ← zpow_add, map_sub, sub_eq_neg_add]
    | sr i => cases b with
      | r j =>
        show cmA1.simple 0 * rot ^ (zc (i + j)) = cmA1.simple 0 * rot ^ (zc i) * rot ^ (zc j)
        rw [mul_assoc, ← zpow_add, map_add]
      | sr j =>
        show rot ^ (zc (j - i)) = cmA1.simple 0 * rot ^ (zc i) * (cmA1.simple 0 * rot ^ (zc j))
        rw [simple_zero_zpow, mul_assoc, ← mul_assoc (cmA1.simple 0), h0, one_mul, ← zpow_add,
          map_sub, sub_eq_neg_add]

theorem unrealise_comp_realise : unrealise.comp realise = MonoidHom.id _ :=
  cmA1.toCoxeterSystem.ext_simple fun i ↦ by
    have h0 := cmA1.toCoxeterSystem.simple_mul_simple_self 0
    simp only [CoxeterMatrix.toCoxeterSystem_simple] at h0
    simp only [MonoidHom.comp_apply, CoxeterMatrix.toCoxeterSystem_simple, realise_simple,
      MonoidHom.id_apply]
    fin_cases i
    · show cmA1.simple 0 * rot ^ (zc ((0 : ℕ) : ZMod 0)) = _
      simp
    · show cmA1.simple 0 * rot ^ (zc ((1 : ℕ) : ZMod 0)) = _
      simp [rot, ← mul_assoc, h0]

theorem realise_comp_unrealise : realise.comp unrealise = MonoidHom.id _ := by
  have hrot : realise rot = r 1 := by
    simp only [rot, map_mul, realise_simple]; rfl
  ext g
  cases g with
  | r k =>
    show realise (rot ^ (zc k)) = r k
    rw [map_zpow, hrot, r_one_zpow, intCast_zc]
    rfl
  | sr k =>
    show realise (cmA1.simple 0 * rot ^ (zc k)) = sr k
    rw [map_mul, map_zpow, hrot, r_one_zpow, intCast_zc, realise_simple]
    simp [sr_mul_r]
    rfl

/-- `cmA1.Group ≃* D_∞`. -/
def coxeterEquiv : cmA1.Group ≃* DihedralGroup 0 :=
  realise.toMulEquiv unrealise unrealise_comp_realise realise_comp_unrealise

/-- The Coxeter system `(W_a, {s_{α,0}, s_{α,1}})` of type `Ã₁`. -/
def a1Coxeter : CoxeterSystem cmA1 a1.affineWeylGroup :=
  ⟨weylEquiv.trans coxeterEquiv.symm⟩

theorem weylEquiv_simple (i : Fin 2) :
    weylEquiv (a1Coxeter.simple i) = sr ((i : ℕ) : ZMod 0) := by
  change weylEquiv (weylEquiv.symm (coxeterEquiv (cmA1.simple i))) = _
  rw [MulEquiv.apply_symm_apply]
  exact realise_simple i

/-- The lower wall of the alcove `g A₀` (`A₀ = (0, 1)`). -/
def pos : DihedralGroup 0 → ℤ
  | r k => -2 * zc k
  | sr k => 2 * zc k - 1

theorem pos_bijective : Function.Bijective pos := by
  refine ⟨fun a b h ↦ ?_, fun a ↦ ?_⟩
  · cases a with
    | r i => cases b with
      | r j =>
        have : zc i = zc j := by simp only [pos] at h; omega
        rw [zc_injective this]
      | sr j => simp only [pos] at h; omega
    | sr i => cases b with
      | r j => simp only [pos] at h; omega
      | sr j =>
        have : zc i = zc j := by simp only [pos] at h; omega
        rw [zc_injective this]
  · by_cases ha : a % 2 = 0
    · exact ⟨r (Int.cast (-(a / 2))), by simp only [pos, zc_intCast]; omega⟩
    · exact ⟨sr (Int.cast ((a + 1) / 2)), by simp only [pos, zc_intCast]; omega⟩

/-- Alcoves of `A₁` are numbered by their lower wall: `E w = a` for `w A₀ = (a, a + 1)`. -/
def E : a1.affineWeylGroup ≃ ℤ :=
  weylEquiv.toEquiv.trans (Equiv.ofBijective pos pos_bijective)

theorem E_apply (w : a1.affineWeylGroup) : E w = pos (weylEquiv w) := rfl

/-- The base point `x₀ = 1/2` of `A₀ = (0, 1)`. -/
abbrev x0 : ℚ := 1 / 2

theorem apply_x0 (w : a1.affineWeylGroup) : (w : ℚ ≃ᵃ[ℚ] ℚ) x0 = E w + 1 / 2 := by
  rw [coe_eq_dihAct, E_apply]
  generalize weylEquiv w = g
  cases g with
  | r k => rw [dihAct_r]; simp only [pos]; push_cast; ring
  | sr k => rw [dihAct_sr]; simp only [pos]; push_cast; ring

theorem E_mul_simple (w : a1.affineWeylGroup) (i : Fin 2) :
    E (w * a1Coxeter.simple i) =
      if (E w + (i : ℕ)) % 2 = 1 then E w + 1 else E w - 1 := by
  rw [E_apply, E_apply, map_mul, weylEquiv_simple]
  have hi := i.isLt
  generalize weylEquiv w = g
  have hz : zc ((i : ℕ) : ZMod 0) = ((i : ℕ) : ℤ) := map_natCast zc _
  cases g with
  | r k =>
    rw [r_mul_sr]; simp only [pos, map_sub, hz]
    split_ifs <;> omega
  | sr k =>
    rw [sr_mul_sr]; simp only [pos, map_sub, hz]
    split_ifs <;> omega

theorem isAlcoveAscent_iff (w : a1.affineWeylGroup) (i : Fin 2) :
    a1Base.IsAlcoveAscent a1Coxeter x0 w i ↔ (E w + (i : ℕ)) % 2 = 1 := by
  have h := E_mul_simple w i
  constructor
  · rintro ⟨j, n, hj, h1, h2⟩
    rw [a1Base_isPos_iff] at hj
    subst hj
    rw [a1_coroot'_zero, apply_x0] at h1
    rw [a1_coroot'_zero, apply_x0] at h2
    by_contra hne
    rw [if_neg hne] at h
    rw [h] at h2
    have h1' : E w < n := by exact_mod_cast (by linarith : (E w : ℚ) < n)
    have h2' : n < E w := by push_cast at h2; exact_mod_cast (by linarith : (n : ℚ) < E w)
    omega
  · intro hodd
    rw [if_pos hodd] at h
    refine ⟨0, E w + 1, a1Base_isPos_zero, ?_, ?_⟩
    · rw [a1_coroot'_zero, apply_x0]; push_cast; linarith
    · rw [a1_coroot'_zero, apply_x0, h]; push_cast; linarith

theorem intCast_lt_iff (a m : ℤ) : (a : ℚ) + 1 / 2 < m ↔ a + 1 ≤ m := by
  constructor
  · intro h
    have : a < m := by exact_mod_cast (by linarith : (a : ℚ) < m)
    omega
  · intro h
    have : ((a + 1 : ℤ) : ℚ) ≤ m := by exact_mod_cast h
    push_cast at this; linarith

theorem lt_intCast_iff (a m : ℤ) : (m : ℚ) < a + 1 / 2 ↔ m ≤ a := by
  constructor
  · intro h
    have : m < a + 1 := by exact_mod_cast (by linarith : (m : ℚ) < a + 1)
    omega
  · intro h
    have : (m : ℚ) ≤ a := by exact_mod_cast h
    linarith

/-- The closed alcove of `(a, a + 1)` is `[a, a + 1]`. -/
theorem mem_alcoveClosure_iff (a : ℤ) (x : ℚ) :
    x ∈ a1.alcoveClosure ((a : ℚ) + 1 / 2) ↔ (a : ℚ) ≤ x ∧ x ≤ a + 1 := by
  simp only [RootPairing.alcoveClosure, Set.mem_ofPred_eq]
  constructor
  · intro h
    have h1 := (h 0 (a + 1)).1
    have h2 := (h 0 a).2
    rw [a1_coroot'_zero, a1_coroot'_zero] at h1 h2
    push_cast at h1 h2
    exact ⟨h2 (by linarith), h1 (by linarith)⟩
  · rintro ⟨h1, h2⟩ i m
    fin_cases i
    · simp only [Fin.zero_eta, a1_coroot'_zero]
      rw [intCast_lt_iff, lt_intCast_iff]
      refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
      · have : ((a + 1 : ℤ) : ℚ) ≤ m := by exact_mod_cast hm
        push_cast at this; linarith
      · have : (m : ℚ) ≤ a := by exact_mod_cast hm
        linarith
    · simp only [Fin.mk_one, a1_coroot'_one]
      refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
      · have : -(a : ℚ) - 1 / 2 < m := by linarith
        have h' : ((-a - 1 : ℤ) : ℚ) + 1 / 2 < m := by push_cast; linarith
        rw [intCast_lt_iff] at h'
        have : ((-a : ℤ) : ℚ) ≤ m := by exact_mod_cast (by omega : -a ≤ m)
        push_cast at this; linarith
      · have h' : (m : ℚ) < ((-a - 1 : ℤ) : ℚ) + 1 / 2 := by push_cast; linarith
        rw [lt_intCast_iff] at h'
        have : (m : ℚ) ≤ ((-a - 1 : ℤ) : ℚ) := by exact_mod_cast h'
        push_cast at this; linarith

theorem isSpecialPoint_iff (μ : ℚ) : a1.IsSpecialPoint μ ↔ ∃ k : ℤ, μ = k := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h 0
    exact ⟨k, by rw [← hk, a1_coroot'_zero]⟩
  · rintro ⟨k, rfl⟩ i
    fin_cases i
    · exact ⟨k, a1_coroot'_zero _⟩
    · exact ⟨-k, by simp only [Fin.mk_one]; rw [a1_coroot'_one]; push_cast; ring⟩

/-- The alcoves around the integer `k` are `(k - 1, k)` and `(k, k + 1)`. -/
theorem mem_alcoveClosure_apply_iff (k : ℤ) (w : a1.affineWeylGroup) :
    (k : ℚ) ∈ a1.alcoveClosure ((w : ℚ ≃ᵃ[ℚ] ℚ) x0) ↔ E w = k - 1 ∨ E w = k := by
  rw [apply_x0, mem_alcoveClosure_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : E w ≤ k := by exact_mod_cast h1
    have h2' : k ≤ E w + 1 := by exact_mod_cast h2
    omega
  · rintro (h | h) <;> rw [h] <;> push_cast <;> constructor <;> linarith

/-- The periodic module `𝔐 = W_a →₀ ℤ[t, t⁻¹]` of `A₁`. -/
abbrev PMod := a1.affineWeylGroup →₀ ℤ[T;T⁻¹]

/-- `𝔐 ≃ ℤ →₀ ℤ[t, t⁻¹]`, `e(w) ↦ e(E w)`. -/
def theta : PMod ≃ₗ[ℤ[T;T⁻¹]] (ℤ →₀ ℤ[T;T⁻¹]) := Finsupp.domLCongr E

theorem theta_single (w : a1.affineWeylGroup) (c : ℤ[T;T⁻¹]) :
    theta (Finsupp.single w c) = Finsupp.single (E w) c :=
  Finsupp.domLCongr_single _ _ _

theorem theta_symm_single (a : ℤ) (c : ℤ[T;T⁻¹]) :
    theta.symm (Finsupp.single a c) = Finsupp.single (E.symm a) c := by
  rw [LinearEquiv.symm_apply_eq, theta_single, Equiv.apply_symm_apply]

/-- `T_s` (`s = s_i`) in alcove coordinates: `e(a) ↦ e(a + 1)` if the `i`-wall of `(a, a + 1)` is
its upper wall, `e(a) ↦ q e(a - 1) + (q - 1) e(a)` otherwise. -/
def opZ (i : Fin 2) : (ℤ →₀ ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] (ℤ →₀ ℤ[T;T⁻¹]) :=
  Finsupp.linearCombination ℤ[T;T⁻¹] fun a ↦
    if (a + (i : ℕ)) % 2 = 1 then Finsupp.single (a + 1) 1
    else (T 2 : ℤ[T;T⁻¹]) • Finsupp.single (a - 1) 1 +
      (T 2 - 1 : ℤ[T;T⁻¹]) • Finsupp.single a 1

theorem theta_periodicOperator (i : Fin 2) (u : PMod) :
    theta (a1Base.periodicOperator a1Coxeter x0 i u) = opZ i (theta u) := by
  have : theta.toLinearMap ∘ₗ a1Base.periodicOperator a1Coxeter x0 i =
      opZ i ∘ₗ theta.toLinearMap := by
    ext w : 2
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lsingle_apply,
      RootPairing.Base.periodicOperator, Finsupp.linearCombination_single, one_smul, theta_single,
      opZ, isAlcoveAscent_iff]
    by_cases h : (E w + (i : ℕ)) % 2 = 1
    · simp only [h, if_true, theta_single, E_mul_simple]
    · simp only [h, if_false, map_add, map_smul, theta_single, E_mul_simple]
  exact LinearMap.congr_fun this u

/-- The star sum `e(m - 1) + e(m)` around the integer `m`, in alcove coordinates. -/
def star (m : ℤ) : ℤ →₀ ℤ[T;T⁻¹] := Finsupp.single (m - 1) 1 + Finsupp.single m 1

/-- `d ↦ Σ d_m (e(m - 1) + e(m))`. -/
def S0 : (ℤ →₀ ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] (ℤ →₀ ℤ[T;T⁻¹]) :=
  Finsupp.linearCombination ℤ[T;T⁻¹] star

/-- `T_s` on star coordinates: `T_s (e(m - 1) + e(m)) = q (e(m - 1) + e(m))` if the wall `m` has
the type of `s`, and `= q (star (m - 1)) - star m + star (m + 1)` otherwise. -/
def opS (i : Fin 2) : (ℤ →₀ ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] (ℤ →₀ ℤ[T;T⁻¹]) :=
  Finsupp.linearCombination ℤ[T;T⁻¹] fun m ↦
    if (m + (i : ℕ)) % 2 = 0 then (T 2 : ℤ[T;T⁻¹]) • Finsupp.single m 1
    else (T 2 : ℤ[T;T⁻¹]) • Finsupp.single (m - 1) 1 - Finsupp.single m 1 +
      Finsupp.single (m + 1) 1

theorem opZ_comp_S0 (i : Fin 2) : opZ i ∘ₗ S0 = S0 ∘ₗ opS i := by
  ext m : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, S0, opS, opZ, star,
    Finsupp.linearCombination_single, one_smul, map_add]
  by_cases h : (m + (i : ℕ)) % 2 = 0
  · have h1 : (m - 1 + (i : ℕ)) % 2 = 1 := by omega
    have h2 : ¬ (m + (i : ℕ)) % 2 = 1 := by omega
    simp only [if_pos h, if_pos h1, if_neg h2, map_smul, Finsupp.linearCombination_single,
      one_smul, sub_add_cancel, star]
    module
  · have h1 : ¬ (m - 1 + (i : ℕ)) % 2 = 1 := by omega
    have h2 : (m + (i : ℕ)) % 2 = 1 := by omega
    simp only [if_neg h, if_neg h1, if_pos h2, map_smul, Finsupp.linearCombination_single,
      one_smul, map_add, map_sub, add_sub_cancel_right, star]
    module

theorem S0_apply (d : ℤ →₀ ℤ[T;T⁻¹]) (a : ℤ) : S0 d a = d a + d (a + 1) := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply,
      Finsupp.add_apply]; ring
  | single m c =>
    simp only [S0, Finsupp.linearCombination_single, star, smul_add, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    split_ifs <;> first | omega | simp

theorem S0_injective : Function.Injective S0 := by
  rw [injective_iff_map_eq_zero]
  intro d hd
  by_contra hne
  have hs : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  have hM : d (d.support.max' hs) ≠ 0 := Finsupp.mem_support_iff.mp (d.support.max'_mem hs)
  have hM1 : d (d.support.max' hs + 1) = 0 := by
    by_contra h
    have := d.support.le_max' _ (Finsupp.mem_support_iff.mpr h)
    omega
  have := congrArg (fun f ↦ f (d.support.max' hs)) hd
  simp only [S0_apply, hM1, add_zero, Finsupp.coe_zero, Pi.zero_apply] at this
  exact hM this

/-- The star sums as elements of `𝔐`. -/
def Sfull : (ℤ →₀ ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] PMod := theta.symm.toLinearMap ∘ₗ S0

theorem Sfull_injective : Function.Injective Sfull :=
  theta.symm.injective.comp S0_injective

theorem periodicOperator_Sfull (i : Fin 2) (d : ℤ →₀ ℤ[T;T⁻¹]) :
    a1Base.periodicOperator a1Coxeter x0 i (Sfull d) = Sfull (opS i d) := by
  apply theta.injective
  rw [theta_periodicOperator]
  simp only [Sfull, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun (opZ_comp_S0 i) d

/-- The star sum of the integer `k` is `e(k - 1) + e(k)`. -/
theorem alcoveStarSum_int (k : ℤ) :
    a1.alcoveStarSum x0 (k : ℚ) = Sfull (Finsupp.single k 1) := by
  have hset : {w : a1.affineWeylGroup | (k : ℚ) ∈ a1.alcoveClosure ((w : ℚ ≃ᵃ[ℚ] ℚ) x0)} =
      {E.symm (k - 1), E.symm k} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      mem_alcoveClosure_apply_iff, Equiv.eq_symm_apply]
  have hne : E.symm (k - 1) ≠ E.symm k := by
    rw [Ne, E.symm.apply_eq_iff_eq]; omega
  rw [RootPairing.alcoveStarSum, hset, finsum_mem_pair hne]
  simp only [Sfull, S0, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Finsupp.linearCombination_single, one_smul, star, map_add, theta_symm_single]

theorem periodicSubmodule_eq :
    a1Base.periodicSubmodule a1Coxeter x0 = LinearMap.range Sfull := by
  apply le_antisymm
  · refine sInf_le ⟨fun μ hμ ↦ ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := (isSpecialPoint_iff μ).mp hμ
      rw [alcoveStarSum_int]; exact LinearMap.mem_range_self _ _
    · rintro i _ ⟨d, rfl⟩
      exact ⟨opS i d, (periodicOperator_Sfull i d).symm⟩
  · rintro _ ⟨d, rfl⟩
    induction d using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | single m c =>
      rw [← Finsupp.smul_single_one, map_smul, ← alcoveStarSum_int]
      exact Submodule.smul_mem _ _
        (Submodule.mem_sInf.mpr fun _ hN ↦ hN.1 _ ((isSpecialPoint_iff _).mpr ⟨m, rfl⟩))

/-- `𝔐°` is free on the star sums: `ℤ →₀ ℤ[t, t⁻¹] ≃ 𝔐°`. -/
def kappa : (ℤ →₀ ℤ[T;T⁻¹]) ≃ₗ[ℤ[T;T⁻¹]] a1Base.periodicSubmodule a1Coxeter x0 :=
  (LinearEquiv.ofInjective Sfull Sfull_injective).trans
    (LinearEquiv.ofEq _ _ periodicSubmodule_eq.symm)

theorem coe_kappa (d : ℤ →₀ ℤ[T;T⁻¹]) : (kappa d : PMod) = Sfull d := rfl

/-- `Φ` on star coordinates: `c · star(m) ↦ t^{-2m} c̄ · star(m)`. -/
def twist : (ℤ →₀ ℤ[T;T⁻¹]) →+ (ℤ →₀ ℤ[T;T⁻¹]) :=
  Finsupp.liftAddHom fun m ↦ (Finsupp.singleAddHom m).comp
    ((AddMonoidHom.mulLeft (T (-2 * m) : ℤ[T;T⁻¹])).comp
      (invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]).toRingEquiv.toAddEquiv.toAddMonoidHom)

theorem twist_single (m : ℤ) (c : ℤ[T;T⁻¹]) :
    twist (Finsupp.single m c) = Finsupp.single m (T (-2 * m) * invert c) := by
  simp [twist]

theorem twist_smul (a : ℤ[T;T⁻¹]) (d : ℤ →₀ ℤ[T;T⁻¹]) :
    twist (a • d) = invert a • twist d := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [smul_add, map_add, hf, hg, map_add, smul_add]
  | single m c =>
    rw [Finsupp.smul_single, twist_single, twist_single, Finsupp.smul_single, smul_eq_mul,
      smul_eq_mul, map_mul]
    ring_nf

theorem twist_twist (d : ℤ →₀ ℤ[T;T⁻¹]) : twist (twist d) = d := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single m c =>
    rw [twist_single, twist_single, map_mul, invert_T, RootPairing.PeriodicSanity.invert_invert,
      ← mul_assoc, ← T_add]
    simp

theorem T_neg_two_mul_two : (T (-2) : ℤ[T;T⁻¹]) * T 2 = 1 := by
  rw [← T_add]; simp [T_zero]

theorem twist_opS_single (i : Fin 2) (m : ℤ) :
    twist (opS i (Finsupp.single m 1)) =
      (T (-2) : ℤ[T;T⁻¹]) • opS i (twist (Finsupp.single m 1)) +
        (T (-2) - 1 : ℤ[T;T⁻¹]) • twist (Finsupp.single m 1) := by
  have hA : (T (-2 * (m - 1)) : ℤ[T;T⁻¹]) = T (-2 * m) * T 2 := by rw [← T_add]; ring_nf
  have hB : (T (-2 * (m + 1)) : ℤ[T;T⁻¹]) = T (-2 * m) * T (-2) := by rw [← T_add]; ring_nf
  have hT := T_neg_two_mul_two
  simp only [twist_single, map_one, mul_one]
  rw [← Finsupp.smul_single_one m (T (-2 * m)), map_smul]
  simp only [opS, Finsupp.linearCombination_single, one_smul]
  by_cases h : (m + (i : ℕ)) % 2 = 0
  · simp only [if_pos h, twist_smul, twist_single, map_one, mul_one, invert_T]
    ext n : 1
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_apply]
    split_ifs
    · linear_combination (-T (-2 * m) : ℤ[T;T⁻¹]) * hT
    · ring
  · simp only [if_neg h, map_add, map_sub, twist_smul, twist_single, map_one, mul_one, invert_T,
      hA, hB]
    ext n : 1
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
    split_ifs <;> first | (exfalso; omega) | ring

theorem twist_opS (i : Fin 2) (d : ℤ →₀ ℤ[T;T⁻¹]) :
    twist (opS i d) =
      (T (-2) : ℤ[T;T⁻¹]) • opS i (twist d) + (T (-2) - 1 : ℤ[T;T⁻¹]) • twist d := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]; module
  | single m c =>
    rw [← Finsupp.smul_single_one, map_smul, twist_smul, twist_smul, twist_opS_single, map_smul]
    module

/-- Lusztig's involution on `𝔐°` as an additive map. -/
def phiHom : a1Base.periodicSubmodule a1Coxeter x0 →+ a1Base.periodicSubmodule a1Coxeter x0 :=
  AddMonoidHom.mk' (fun u ↦ kappa (twist (kappa.symm u))) fun u v ↦ by simp

theorem phiHom_apply (u : a1Base.periodicSubmodule a1Coxeter x0) :
    phiHom u = kappa (twist (kappa.symm u)) := rfl

/-- Lusztig's length function `δ` for `A₁`: `δ(w) = a` for `w A₀ = (a, a + 1)` (`δ(A₀) = 0`, and
`δ` grows by one across each wall crossed upwards). -/
def delta : a1.affineWeylGroup → ℤ := E

/-- Lusztig's involution `Φ` of the periodic module of type `A₁` (`x₀ = 1/2`, `δ = delta`):
`Φ(c (e(m - 1) + e(m))) = t^{-2m} c̄ (e(m - 1) + e(m))` on the star-sum basis of `𝔐°`. -/
def lusztigInvolutionA1 : a1Base.LusztigInvolution a1Coxeter x0 delta where
  toAddMonoidHom := phiHom
  map_smul' a u := by
    rw [phiHom_apply, phiHom_apply, map_smul, twist_smul, map_smul]
  involutive' u := by
    rw [phiHom_apply, phiHom_apply, LinearEquiv.symm_apply_apply, twist_twist,
      LinearEquiv.apply_symm_apply]
  map_operator' i u v h := by
    obtain ⟨d, rfl⟩ := kappa.surjective u
    have hv : v = kappa (opS i d) :=
      Subtype.ext (by rw [h, coe_kappa, coe_kappa, periodicOperator_Sfull])
    subst hv
    simp only [phiHom_apply, LinearEquiv.symm_apply_apply, coe_kappa, periodicOperator_Sfull,
      twist_opS, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul]
  map_alcoveStarSum' μ hμ w hw hmin u hu := by
    obtain ⟨k, rfl⟩ := (isSpecialPoint_iff μ).mp hμ
    have hw' := (mem_alcoveClosure_apply_iff k w).mp hw
    have hlow := hmin (E.symm (k - 1))
      ((mem_alcoveClosure_apply_iff k _).mpr (Or.inl (E.apply_symm_apply _)))
    simp only [delta, Equiv.apply_symm_apply] at hlow
    have hEw : delta w = k - 1 := by simp only [delta]; omega
    rw [alcoveStarSum_int] at hu
    have hu' : u = kappa (Finsupp.single k 1) := Subtype.ext (by rw [hu, coe_kappa])
    subst hu'
    rw [phiHom_apply, LinearEquiv.symm_apply_apply, twist_single, map_one, mul_one, coe_kappa,
      alcoveStarSum_int, card_isPos, hEw, ← Finsupp.smul_single_one, map_smul]
    congr 2
    push_cast; ring
  isLengthFunction w i := by
    simp only [delta, E_mul_simple, isAlcoveAscent_iff]
    exact ⟨fun h ↦ if_pos h, fun h ↦ if_neg h⟩

theorem Sfull_apply (d : ℤ →₀ ℤ[T;T⁻¹]) (y : a1.affineWeylGroup) :
    Sfull d y = d (E y) + d (E y + 1) := by
  rw [← S0_apply]
  simp [Sfull, theta]

/-- Lusztig's `D(w) = t^{-a} (e(a - 1) + e(a))` for `w A₀ = (a, a + 1)`. -/
def dA1 (w : a1.affineWeylGroup) : a1Base.periodicSubmodule a1Coxeter x0 :=
  kappa (Finsupp.single (E w) (T (-E w)))

theorem coe_dA1_apply (w y : a1.affineWeylGroup) :
    (dA1 w : PMod) y = (if E w = E y then T (-E w) else 0) +
      (if E w = E y + 1 then T (-E w) else 0) := by
  rw [dA1, coe_kappa, Sfull_apply, Finsupp.single_apply, Finsupp.single_apply]

/-- The family `D` is Lusztig's periodic Kazhdan–Lusztig family for `Φ = lusztigInvolutionA1`. -/
theorem isPeriodicKazhdanLusztigFamilyA1 :
    a1Base.IsPeriodicKazhdanLusztigFamily a1Coxeter x0 lusztigInvolutionA1 dA1 where
  invariant w := by
    change phiHom (dA1 w) = dA1 w
    rw [phiHom_apply, dA1, LinearEquiv.symm_apply_apply, twist_single, invert_T, ← T_add]
    congr 3
    ring
  coeff_self w := by
    rw [coe_dA1_apply, if_pos rfl, if_neg (by omega), add_zero]; rfl
  dominanceLE_of_coeff_ne_zero w y hy h := by
    rw [coe_dA1_apply] at h
    have hEy : E y = E w - 1 := by
      have hne : E w ≠ E y := fun h' ↦ hy (E.injective h'.symm)
      rw [if_neg hne, zero_add] at h
      by_contra h''
      exact h (if_neg (by omega))
    refine RootPairing.PeriodicSanity.dominanceLE_of_sub_eq_smul_root a1 a1Base _ _ 0 (1 / 2)
      a1Base_isPos_zero (by norm_num) ?_
    rw [apply_x0, apply_x0, hEy, a1_root_zero]
    push_cast; ring
  coeff_eq_zero w y hy n hn := by
    rw [coe_dA1_apply]
    have hne : E w ≠ E y := fun h' ↦ hy (E.injective h'.symm)
    rw [if_neg hne, zero_add]
    split_ifs with h
    · rw [T_apply, if_neg]
      simp only [delta] at hn
      omega
    · rfl

end RT.Witnesses.RepresentationTheory.Hecke.Periodic
