import Canon.RepresentationTheory.Modular.SingularRoots.Subsystem


open RootPairing

namespace StabilizerRootsWidening

lemma units_int_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

lemma isPerfPair_mul_int : (LinearMap.mul ℤ ℤ).IsPerfPair where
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

@[simp] lemma unitsScale_apply (c : ℤ) (hc : c ≠ 0) (u : ℤˣ) : unitsScale c hc u = c * u := rfl

def sl2 : RootPairing ℤˣ ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := isPerfPair_mul_int
  root := unitsScale 2 two_ne_zero
  coroot := unitsScale 1 one_ne_zero
  root_coroot_two u := by rcases units_int_cases u with rfl | rfl <;> simp
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;> simp
  reflectionPerm_coroot u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;> simp

lemma sl2_coroot' (u : ℤˣ) (x : ℤ) : sl2.coroot' u x = x * u := by simp [sl2]

lemma sl2_pairing (u v : ℤˣ) : sl2.pairing u v = 2 * u * v := by
  rw [← root_coroot_eq_pairing]; simp [sl2, mul_assoc]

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

lemma sl2Base_isPos_one : sl2Base.IsPos 1 := by
  rw [Base.isPos_iff,
    Base.height_one_of_mem_support (b := sl2Base) (i := 1) (Finset.mem_singleton_self 1)]
  norm_num

lemma sl2Base_shiftedPairing (x : ℤ) (u : ℤˣ) : sl2Base.shiftedPairing x u = (x + 1) * u := by
  have h2 : ¬ sl2Base.IsPos (-1) := by
    rw [Base.isPos_iff, Base.height_eq_sum (b := sl2Base) (f := fun _ => -1) ?_] <;>
      simp [sl2Base, sl2]
  have hf : ∀ {d : DecidablePred sl2Base.IsPos},
      @Finset.filter ℤˣ sl2Base.IsPos d Finset.univ = {1} := by
    intro d
    ext v
    rcases units_int_cases v with rfl | rfl <;> simp [Finset.mem_filter, sl2Base_isPos_one, h2]
  have hρ : sl2Base.rhoPairing u = u := by
    rw [Base.rhoPairing, hf, Finset.sum_singleton, sl2_pairing, Units.val_one]
    omega
  rw [Base.shiftedPairing, sl2_coroot', hρ]
  ring

theorem stabilizerRoots_sl2_four : sl2Base.stabilizerRoots 5 4 = Set.univ := by
  ext u
  simp only [Base.stabilizerRoots, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  rw [sl2Base_shiftedPairing]
  exact ⟨u, by push_cast; ring⟩

theorem four_not_mem_lowerClosure_sl2 :
    ¬ ∀ α, sl2Base.IsPos α →
      0 ≤ sl2Base.shiftedPairing 4 α ∧ sl2Base.shiftedPairing 4 α < (5 : ℕ) := by
  intro h
  have h1 := (h 1 sl2Base_isPos_one).2
  rw [sl2Base_shiftedPairing, Units.val_one] at h1
  norm_num at h1

theorem printedFormula_sl2_four : {α | sl2Base.shiftedPairing 4 α = 0} = ∅ := by
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rw [sl2Base_shiftedPairing]
  rcases units_int_cases u with rfl | rfl <;> norm_num

theorem stabilizerRoots_sl2_zero :
    sl2Base.stabilizerRoots 5 0 = ∅ ∧ {α | sl2Base.shiftedPairing 0 α = 0} = ∅ := by
  constructor
  · ext u
    simp only [Base.stabilizerRoots, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rw [sl2Base_shiftedPairing]
    rcases units_int_cases u with rfl | rfl <;> norm_num
  · ext u
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rw [sl2Base_shiftedPairing]
    rcases units_int_cases u with rfl | rfl <;> norm_num

end StabilizerRootsWidening
