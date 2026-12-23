import Canon.RepresentationTheory.Modular.AlcoveSign
import Mathlib.Algebra.Field.Rat


namespace AlcoveSignWideUnitY

open RootPairing

theorem units_int_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

theorem units_neg_one_ne_one : (-1 : ℤˣ) ≠ 1 := by decide

theorem isPerfPair_mul_int : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

def unitsScale (c : ℤ) (hc : c ≠ 0) : ℤˣ ↪ ℤ :=
  ⟨fun u => c * u, fun _ _ h => Units.ext (mul_left_cancel₀ hc h)⟩

@[simp] theorem unitsScale_apply (c : ℤ) (hc : c ≠ 0) (u : ℤˣ) : unitsScale c hc u = c * u := rfl

def sl2 : RootPairing ℤˣ ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := isPerfPair_mul_int
  root := unitsScale 2 two_ne_zero
  coroot := unitsScale 1 one_ne_zero
  root_coroot_two u := by rcases units_int_cases u with rfl | rfl <;> simp only [unitsScale_apply,
      Units.val_one, mul_one, LinearMap.mul_apply_apply, Units.val_neg, Int.reduceNeg, mul_neg,
      map_neg, LinearMap.neg_apply, neg_neg]
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;>
      simp only [unitsScale_apply, Units.val_one, mul_one, LinearMap.mul_apply_apply,
        Int.zsmul_eq_mul, Int.reduceMul, Int.reduceSub, Equiv.neg_apply, Units.val_neg,
        Int.reduceNeg, mul_neg, map_neg, LinearMap.neg_apply, neg_mul, sub_neg_eq_add,
        Int.reduceAdd, neg_neg]
  reflectionPerm_coroot u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;>
      simp only [unitsScale_apply, Units.val_one, mul_one, LinearMap.mul_apply_apply,
        Int.zsmul_eq_mul, Int.reduceSub, Equiv.neg_apply, Units.val_neg, Int.reduceNeg, mul_neg,
        sub_neg_eq_add, Int.reduceAdd, neg_neg, map_neg, LinearMap.neg_apply]

theorem sl2_coroot' (u : ℤˣ) (x : ℤ) : sl2.coroot' u x = x * u := by simp only [sl2,
    LinearMap.flip_apply, unitsScale_apply, one_mul, LinearMap.mul_apply_apply]

theorem sl2_pairing (u v : ℤˣ) : sl2.pairing u v = 2 * u * v := by
  rw [← root_coroot_eq_pairing]; simp only [sl2, unitsScale_apply, one_mul,
      LinearMap.mul_apply_apply, mul_assoc]

def sl2Base : sl2.Base where
  support := {1}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (by simp only [sl2, unitsScale_apply,
        Units.val_one, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true])
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (by simp only [sl2, unitsScale_apply,
        Units.val_one, mul_one, ne_eq, one_ne_zero, not_false_eq_true])
  root_mem_or_neg_mem u := by
    rcases units_int_cases u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], by simp only [sl2, unitsScale_apply, Units.val_one, mul_one,
        Units.val_neg, Int.reduceNeg, mul_neg, neg_neg]⟩)
  coroot_mem_or_neg_mem u := by
    rcases units_int_cases u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], by simp only [sl2, unitsScale_apply, Units.val_one, mul_one,
        Units.val_neg, Int.reduceNeg, mul_neg, neg_neg]⟩)

theorem sl2Base_isPos_one : sl2Base.IsPos 1 := by
  rw [Base.isPos_iff,
    Base.height_one_of_mem_support (b := sl2Base) (i := 1) (Finset.mem_singleton_self 1)]
  norm_num

theorem sl2Base_not_isPos_neg_one : ¬ sl2Base.IsPos (-1) := by
  rw [Base.isPos_iff, Base.height_eq_sum (b := sl2Base) (f := fun _ => -1) ?_] <;>
    simp only [sl2, sl2Base, Int.reduceNeg, Finset.sum_neg_distrib, Finset.sum_const,
        Finset.card_singleton, Int.nsmul_eq_mul, Nat.cast_one, mul_one, Int.neg_pos, Int.reduceLT,
        not_false_eq_true, unitsScale_apply, Units.val_neg, Units.val_one, mul_neg,
        Int.zsmul_eq_mul, neg_mul, one_mul, Finset.sum_singleton]

theorem sl2Base_isPos_iff (u : ℤˣ) : sl2Base.IsPos u ↔ u = 1 := by
  rcases units_int_cases u with rfl | rfl
  · exact iff_of_true sl2Base_isPos_one rfl
  · exact iff_of_false sl2Base_not_isPos_neg_one units_neg_one_ne_one

theorem sl2Base_filter_isPos {d : DecidablePred sl2Base.IsPos} :
    @Finset.filter ℤˣ sl2Base.IsPos d Finset.univ = {1} := by
  ext u
  rw [Finset.mem_filter, sl2Base_isPos_iff, Finset.mem_singleton]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem sl2_rhoPairing (u : ℤˣ) : sl2Base.rhoPairing u = u := by
  rw [Base.rhoPairing, sl2Base_filter_isPos, Finset.sum_singleton, sl2_pairing]
  rcases units_int_cases u with rfl | rfl <;> norm_num

theorem sl2_shiftedPairing (μ : ℤ) (u : ℤˣ) : sl2Base.shiftedPairing μ u = (μ + 1) * u := by
  rw [Base.shiftedPairing, sl2_coroot', sl2_rhoPairing]; ring

def sl2S : sl2.weylGroup := weylGroup.ofIdx sl2 1

theorem sl2_weylGroupToPerm_s_inv (u : ℤˣ) : sl2.weylGroupToPerm sl2S⁻¹ u = -u := by
  rw [map_inv]; rfl

theorem prod_filter_units_single {K : Type*} [CommMonoid K] (q : ℤˣ → Prop)
    {_ : DecidablePred q} (f : ℤˣ → K) (hq : ∀ u, q u ↔ u = 1) :
    ∏ u ∈ Finset.univ.filter q, f u = f 1 := by
  rw [Finset.prod_filter, Fintype.prod_eq_single 1 fun u hu => if_neg (by rwa [hq]),
    if_pos ((hq 1).2 rfl)]

theorem prod_filter_units_empty {K : Type*} [CommMonoid K] (q : ℤˣ → Prop)
    {_ : DecidablePred q} (f : ℤˣ → K) (hq : ∀ u, ¬ q u) :
    ∏ u ∈ Finset.univ.filter q, f u = 1 := by
  rw [Finset.prod_filter]; exact Finset.prod_eq_one fun u _ => if_neg (hq u)

theorem sl2_unitY_outside {K : Type*} [Field K] (z d : sl2.weylGroup → K) (h : ℤˣ → K) :
    sl2Base.unitY z d h (-3) sl2S = z sl2S * d sl2S := by
  rw [Base.unitY, prod_filter_units_empty, mul_one]
  intro u hu
  rw [sl2_weylGroupToPerm_s_inv, sl2_shiftedPairing] at hu
  rcases units_int_cases u with rfl | rfl <;> norm_num at hu

theorem sl2_unitY_outside_rat :
    sl2Base.unitY (fun _ => (1 : ℚ)) (fun _ => 1) (fun _ => 2) (-3) sl2S = 1 := by
  rw [sl2_unitY_outside, mul_one]

theorem sl2_outside_lower_closure :
    sl2Base.shiftedPairing (-3) 1 = -2 ∧ ∀ p : ℤ, ¬ (0 ≤ sl2Base.shiftedPairing (-3) 1 ∧
      sl2Base.shiftedPairing (-3) 1 < p) := by
  rw [sl2_shiftedPairing]
  refine ⟨by norm_num, fun p hp => ?_⟩
  norm_num at hp

theorem sl2_unitY_zero_h :
    sl2Base.unitY (fun _ => (1 : ℚ)) (fun _ => 1) (fun _ => 0) (-1) sl2S = 0 := by
  rw [Base.unitY, prod_filter_units_single]
  · simp
  · intro u
    rw [sl2_weylGroupToPerm_s_inv, sl2_shiftedPairing]
    rcases units_int_cases u with rfl | rfl <;>
      simp [sl2Base_isPos_iff, units_neg_one_ne_one, units_neg_one_ne_one.symm]

theorem sl2_h_zero : ¬ ∀ u : ℤˣ, (fun _ : ℤˣ => (0 : ℚ)) u ≠ 0 :=
  fun h => h 1 rfl

end AlcoveSignWideUnitY
