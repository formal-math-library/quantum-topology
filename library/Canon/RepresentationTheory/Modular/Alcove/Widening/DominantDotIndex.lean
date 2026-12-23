import Canon.RepresentationTheory.Modular.Alcove


namespace AlcoveWideningDominantDotIndex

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

lemma sl2_dotGen (p : ℕ) (u : ℤˣ) (m x : ℤ) :
    sl2.affineReflection u (m * (p : ℤ) - sl2Base.rhoPairing u) x = -x - 2 + 2 * (m * p * u) := by
  rw [affineReflection_apply, reflection_apply, sl2_rhoPairing, sl2_coroot']
  show (m * p - u) • (2 * (u : ℤ)) + (x - (x * u) • (2 * (u : ℤ))) = _
  rcases units_int_cases u with rfl | rfl <;> simp <;> ring

noncomputable def dotGen (p : ℕ) (m : ℤ) : sl2Base.dotAffineWeylGroup p :=
  ⟨sl2.affineReflection 1 (m * (p : ℤ) - sl2Base.rhoPairing 1),
    Subgroup.subset_closure ⟨(1, m), rfl⟩⟩

lemma mem_dominantDotIndex_sl2 {p : ℕ} (w : sl2Base.dotAffineWeylGroup p) :
    w ∈ sl2Base.dominantDotIndex p ↔ 0 ≤ (w : ℤ ≃ᵃ[ℤ] ℤ) 0 := by
  show (∀ u, _ → _) ↔ _
  refine ⟨fun h => ?_, fun h u hu => ?_⟩
  · have := h 1 ((sl2Base_isPos_iff 1).2 rfl)
    rwa [sl2_coroot', Units.val_one, mul_one] at this
  · rw [(sl2Base_isPos_iff u).1 hu, sl2_coroot', Units.val_one, mul_one]
    exact h

theorem dominantDotIndex_two_widening :
    (1 ∈ sl2Base.dominantDotIndex 2 ∧ dotGen 2 1 ∈ sl2Base.dominantDotIndex 2 ∧
        dotGen 2 1 ≠ 1 ∧ dotGen 2 0 ∉ sl2Base.dominantDotIndex 2) ∧
      ((∀ u, sl2Base.height u ≤ sl2Base.height 1) ∧ ¬ 1 + sl2Base.height 1 < 2) := by
  have h1 : ((dotGen 2 1 : sl2Base.dotAffineWeylGroup 2) : ℤ ≃ᵃ[ℤ] ℤ) 0 = 2 := by
    simp only [dotGen, sl2_dotGen]
    norm_num
  have h0 : ((dotGen 2 0 : sl2Base.dotAffineWeylGroup 2) : ℤ ≃ᵃ[ℤ] ℤ) 0 = -2 := by
    simp only [dotGen, sl2_dotGen]
    norm_num
  refine ⟨⟨?_, ?_, fun h => ?_, ?_⟩, fun u => ?_, ?_⟩
  · rw [mem_dominantDotIndex_sl2, OneMemClass.coe_one, AffineEquiv.coe_one, id_eq]
  · rw [mem_dominantDotIndex_sl2, h1]
    decide
  · rw [h, OneMemClass.coe_one, AffineEquiv.coe_one, id_eq] at h1
    exact absurd h1 (by decide)
  · rw [mem_dominantDotIndex_sl2, h0]
    decide
  · rw [sl2Base_height, sl2Base_height]
    rcases units_int_cases u with rfl | rfl <;> decide
  · rw [sl2Base_height]
    decide

theorem dominantDotIndex_three_printed :
    (dotGen 3 1 ∈ sl2Base.dominantDotIndex 3 ∧ dotGen 3 0 ∉ sl2Base.dominantDotIndex 3) ∧
      1 + sl2Base.height 1 < 3 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [mem_dominantDotIndex_sl2]
    simp only [dotGen, sl2_dotGen]
    norm_num
  · rw [mem_dominantDotIndex_sl2]
    simp only [dotGen, sl2_dotGen]
    norm_num
  · rw [sl2Base_height]
    decide

end AlcoveWideningDominantDotIndex
