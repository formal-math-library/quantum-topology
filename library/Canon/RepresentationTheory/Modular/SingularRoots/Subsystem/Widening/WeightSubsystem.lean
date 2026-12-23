import Canon.RepresentationTheory.Modular.SingularRoots.Subsystem


open RootPairing

namespace WeightSubsystemWidening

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

lemma sl2_coroot (u : ℤˣ) : sl2.coroot u = u := by simp [sl2]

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

lemma sl2Base_filter_isPos {d : DecidablePred sl2Base.IsPos} :
    @Finset.filter ℤˣ sl2Base.IsPos d Finset.univ = {1} := by
  have h1 : sl2Base.IsPos 1 := by
    rw [Base.isPos_iff,
      Base.height_one_of_mem_support (b := sl2Base) (i := 1) (Finset.mem_singleton_self 1)]
    norm_num
  have h2 : ¬ sl2Base.IsPos (-1) := by
    rw [Base.isPos_iff, Base.height_eq_sum (b := sl2Base) (f := fun _ => -1) ?_] <;>
      simp [sl2Base, sl2]
  ext u
  rcases units_int_cases u with rfl | rfl <;> simp [Finset.mem_filter, h1, h2]

lemma sl2Base_shiftedPairing_one (x : ℤ) : sl2Base.shiftedPairing x 1 = x + 1 := by
  have hρ : sl2Base.rhoPairing 1 = 1 := by
    rw [Base.rhoPairing, sl2Base_filter_isPos, Finset.sum_singleton, sl2_pairing, Units.val_one]
    norm_num
  rw [Base.shiftedPairing, sl2_coroot', hρ, Units.val_one, mul_one]

theorem weightSubsystem_sl2_single : sl2Base.weightSubsystem 5 {1} 0 = {1} := by
  ext u
  constructor
  · rintro ⟨hu, -⟩
    exact hu
  · intro hu
    rw [Set.mem_singleton_iff] at hu
    subst hu
    exact ⟨rfl, 1, .refl, by rw [sl2Base_shiftedPairing_one]; norm_num⟩

theorem affineReflection_mem_weightAffineWeylGroup_sl2_single :
    sl2.affineReflection 1 5 ∈ sl2Base.weightAffineWeylGroup 5 {1} 0 := by
  rw [Base.weightAffineWeylGroup, weightSubsystem_sl2_single]
  exact Subgroup.subset_closure ⟨1, rfl, 1, by norm_num⟩

theorem sl2_singularRoots_ne_single (A : Type) [CommRing A] (π : ℤ →+ A) :
    sl2.singularRoots 5 π ≠ {1} := by
  intro h
  have h1 : (1 : ℤˣ) ∈ sl2.singularRoots 5 π := by rw [h]; exact Set.mem_singleton 1
  have hneg : (-1 : ℤˣ) ∈ sl2.singularRoots 5 π := by
    simp only [RootPairing.singularRoots, Set.mem_ofPred_eq, sl2_coroot, Units.val_one,
      Units.val_neg, map_neg] at h1 ⊢
    rwa [show (-π 1) ^ 5 - -π 1 = -(π 1 ^ 5 - π 1) by ring, IsUnit.neg_iff]
  rw [h, Set.mem_singleton_iff] at hneg
  exact absurd hneg (by decide)

end WeightSubsystemWidening
