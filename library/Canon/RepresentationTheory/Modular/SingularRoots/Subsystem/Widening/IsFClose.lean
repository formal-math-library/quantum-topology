import Canon.RepresentationTheory.Modular.SingularRoots.Subsystem


open RootPairing

namespace IsFCloseWidening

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

lemma sl2_root (u : ℤˣ) : sl2.root u = 2 * u := by simp [sl2]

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

lemma sl2Base_isPos_one : sl2Base.IsPos 1 := by
  rw [Base.isPos_iff,
    Base.height_one_of_mem_support (b := sl2Base) (i := 1) (Finset.mem_singleton_self 1)]
  norm_num

lemma sl2Base_not_isPos_neg_one : ¬ sl2Base.IsPos (-1) := by
  rw [Base.isPos_iff, Base.height_eq_sum (b := sl2Base) (f := fun _ => -1) ?_] <;>
    simp [sl2Base, sl2]

lemma sl2Base_rhoPairing_one : sl2Base.rhoPairing 1 = 1 := by
  have hf : ∀ {d : DecidablePred sl2Base.IsPos},
      @Finset.filter ℤˣ sl2Base.IsPos d Finset.univ = {1} := by
    intro d
    ext v
    rcases units_int_cases v with rfl | rfl <;>
      simp [Finset.mem_filter, sl2Base_isPos_one, sl2Base_not_isPos_neg_one]
  rw [Base.rhoPairing, hf, Finset.sum_singleton, sl2_pairing, Units.val_one]
  norm_num

lemma sl2_dotReflection (n x : ℤ) :
    sl2.affineReflection 1 (n * (5 : ℕ) - sl2Base.rhoPairing 1) x = 10 * n - 2 - x := by
  rw [affineReflection_apply, reflection_apply, sl2_coroot', sl2_root, sl2Base_rhoPairing_one,
    Units.val_one, smul_eq_mul, smul_eq_mul]
  push_cast
  ring

lemma sl2_step (x y n : ℤ) (hy : y = 10 * n - 2 - x) (k : ℕ) (hk : y - x = 2 * k) :
    sl2Base.ModifiedLinkage 5 {1} x y := by
  refine Relation.ReflTransGen.single
    ⟨⟨1, Set.mem_singleton 1, n, by rw [sl2_dotReflection, hy]⟩, ?_⟩
  rw [show (sl2Base.support : Set ℤˣ) = {1} from Finset.coe_singleton 1, Set.image_singleton,
    AddSubmonoid.mem_closure_singleton, sl2_root]
  exact ⟨k, by rw [hk, Units.val_one, nsmul_eq_mul]; ring⟩

lemma sl2_modifiedLinkage_le {S : Set ℤˣ} {x y : ℤ} (h : sl2Base.ModifiedLinkage 5 S x y) :
    x ≤ y := by
  unfold Base.ModifiedLinkage at h
  induction h with
  | refl => exact le_refl _
  | tail _ hst ih =>
    obtain ⟨-, hmem⟩ := hst
    rw [show (sl2Base.support : Set ℤˣ) = {1} from Finset.coe_singleton 1, Set.image_singleton,
      AddSubmonoid.mem_closure_singleton, sl2_root] at hmem
    obtain ⟨k, hk⟩ := hmem
    rw [Units.val_one, nsmul_eq_mul] at hk
    have : (0 : ℤ) ≤ k := Int.natCast_nonneg k
    linarith

theorem isFClose_sl2_single_neg_two : sl2Base.IsFClose 5 {1} (-2) 0 := by
  refine ⟨sl2_step (-2) 0 0 (by norm_num) 1 (by norm_num), ?_⟩
  rintro ⟨α, hα, h⟩
  have hle := sl2_modifiedLinkage_le h
  rcases units_int_cases α with rfl | rfl
  · rw [sl2_root] at hle; norm_num at hle
  · exact sl2Base_not_isPos_neg_one hα

theorem not_isFClose_sl2_single_neg_twelve : ¬ sl2Base.IsFClose 5 {1} (-12) 0 := by
  rintro ⟨-, h⟩
  refine h ⟨1, sl2Base_isPos_one, sl2_step (-12) _ (-2) ?_ 1 ?_⟩ <;>
    rw [sl2_root] <;> norm_num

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

theorem single_not_reflection_stable :
    ¬ ∀ α ∈ ({1} : Set ℤˣ), ∀ β ∈ ({1} : Set ℤˣ), sl2.reflectionPerm α β ∈ ({1} : Set ℤˣ) := by
  intro h
  have h1 := h 1 (Set.mem_singleton 1) 1 (Set.mem_singleton 1)
  rw [Set.mem_singleton_iff] at h1
  exact absurd h1 (by decide)

end IsFCloseWidening
