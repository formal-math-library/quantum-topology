import Canon.RepresentationTheory.Modular.Alcove


namespace AlcoveWideningFirstDotAlcove

open RootPairing

lemma units_int_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

lemma isPerfPair_mul : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply', mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply', mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_apply, LinearMap.mul_apply', one_mul] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_apply, LinearMap.mul_apply', one_mul])⟩⟩

def unitsScale (c : ℤ) (hc : c ≠ 0) : ℤˣ ↪ ℤ :=
  ⟨fun u => c * (u : ℤ), fun _ _ h => Units.ext (mul_left_cancel₀ hc h)⟩

@[simp] lemma unitsScale_apply (c : ℤ) (hc : c ≠ 0) (u : ℤˣ) : unitsScale c hc u = c * (u : ℤ) :=
  rfl

def sl2 : RootPairing ℤˣ ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := isPerfPair_mul
  root := unitsScale 2 two_ne_zero
  coroot := unitsScale 1 one_ne_zero
  root_coroot_two u := by rcases units_int_cases u with rfl | rfl <;> norm_num
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;> norm_num
  reflectionPerm_coroot u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;> norm_num

lemma sl2_coroot' (u : ℤˣ) (x : ℤ) : sl2.coroot' u x = x * (u : ℤ) := by
  show x * (1 * (u : ℤ)) = _
  ring

lemma sl2_pairing (u v : ℤˣ) : sl2.pairing u v = 2 * (u : ℤ) * (v : ℤ) := by
  rw [← root_coroot_eq_pairing]
  show (2 * (u : ℤ)) * (1 * (v : ℤ)) = _
  ring

def sl2Base : sl2.Base where
  support := {1}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (by simp [sl2])
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (by simp [sl2])
  root_mem_or_neg_mem u := by
    rcases units_int_cases u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp, by simp [sl2]⟩)
  coroot_mem_or_neg_mem u := by
    rcases units_int_cases u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp, by simp [sl2]⟩)

lemma sl2Base_height (u : ℤˣ) : sl2Base.height u = u := by
  rcases units_int_cases u with rfl | rfl
  · rw [Base.height_one_of_mem_support (b := sl2Base) (i := 1) (Finset.mem_singleton_self 1)]
    rfl
  · rw [Base.height_eq_sum (b := sl2Base) (f := fun _ => -1) ?_] <;> simp [sl2Base, sl2]

lemma sl2Base_isPos_iff (u : ℤˣ) : sl2Base.IsPos u ↔ u = 1 := by
  rw [Base.isPos_iff, sl2Base_height]
  rcases units_int_cases u with rfl | rfl <;> decide

lemma sl2Base_filter_isPos {d : DecidablePred sl2Base.IsPos} :
    @Finset.filter ℤˣ sl2Base.IsPos d Finset.univ = {1} := by
  ext u
  rw [Finset.mem_filter, sl2Base_isPos_iff, Finset.mem_singleton]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma sl2_rhoPairing (u : ℤˣ) : sl2Base.rhoPairing u = u := by
  rw [Base.rhoPairing, sl2Base_filter_isPos, Finset.sum_singleton, sl2_pairing]
  rcases units_int_cases u with rfl | rfl <;> norm_num

lemma sl2_shiftedPairing (ν : ℤ) (u : ℤˣ) : sl2Base.shiftedPairing ν u = (ν + 1) * u := by
  rw [Base.shiftedPairing, sl2_coroot', sl2_rhoPairing]
  ring

lemma mem_firstDotAlcove_sl2 (p : ℕ) (ν : ℤ) :
    ν ∈ sl2Base.firstDotAlcove p ↔ 0 < ν + 1 ∧ ν + 1 < p := by
  show (∀ u, _ → _) ↔ _
  refine ⟨fun h => ?_, fun h u hu => ?_⟩
  · have := h 1 ((sl2Base_isPos_iff 1).2 rfl)
    rwa [sl2_shiftedPairing, Units.val_one, mul_one] at this
  · rw [(sl2Base_isPos_iff u).1 hu, sl2_shiftedPairing, Units.val_one, mul_one]
    exact h

theorem firstDotAlcove_two_widening :
    sl2Base.firstDotAlcove 2 = {0} ∧ Nat.Prime 2 ∧
      ((∀ u, sl2Base.height u ≤ sl2Base.height 1) ∧ ¬ 1 + sl2Base.height 1 < 2) := by
  refine ⟨Set.ext fun ν => ?_, Nat.prime_two, fun u => ?_, ?_⟩
  · rw [mem_firstDotAlcove_sl2, Set.mem_singleton_iff]
    push_cast
    omega
  · rw [sl2Base_height, sl2Base_height]
    rcases units_int_cases u with rfl | rfl <;> decide
  · rw [sl2Base_height]
    decide

theorem firstDotAlcove_three_printed :
    sl2Base.firstDotAlcove 3 = {0, 1} ∧ Nat.Prime 3 ∧ 1 + sl2Base.height 1 < 3 := by
  refine ⟨Set.ext fun ν => ?_, Nat.prime_three, ?_⟩
  · rw [mem_firstDotAlcove_sl2, Set.mem_insert_iff, Set.mem_singleton_iff]
    push_cast
    omega
  · rw [sl2Base_height]
    decide

end AlcoveWideningFirstDotAlcove
