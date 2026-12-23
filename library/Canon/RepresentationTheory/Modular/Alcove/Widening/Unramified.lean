import Canon.RepresentationTheory.Modular.Alcove
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Defs


namespace AlcoveWideningUnramified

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

lemma sl2_coroot (u : ℤˣ) : sl2.coroot u = 1 * (u : ℤ) := rfl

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

lemma sl2Base_isPos_iff (u : ℤˣ) : sl2Base.IsPos u ↔ u = 1 := by
  rcases units_int_cases u with rfl | rfl
  · refine iff_of_true ?_ rfl
    rw [Base.isPos_iff,
      Base.height_one_of_mem_support (b := sl2Base) (i := 1) (Finset.mem_singleton_self 1)]
    norm_num
  · refine iff_of_false ?_ (by decide)
    rw [Base.isPos_iff, Base.height_eq_sum (b := sl2Base) (f := fun _ => -1) ?_] <;>
      simp [sl2Base, sl2]

lemma sl2Base_filter_isPos {d : DecidablePred sl2Base.IsPos} :
    @Finset.filter ℤˣ sl2Base.IsPos d Finset.univ = {1} := by
  ext u
  rw [Finset.mem_filter, sl2Base_isPos_iff, Finset.mem_singleton]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma sl2_rhoPairing (u : ℤˣ) : sl2Base.rhoPairing u = u := by
  rw [Base.rhoPairing, sl2Base_filter_isPos, Finset.sum_singleton, sl2_pairing]
  rcases units_int_cases u with rfl | rfl <;> norm_num

def halfChar : ℤ →+ ℚ where
  toFun m := (m : ℚ) / 2
  map_zero' := by simp
  map_add' a b := by push_cast; ring

theorem rat_no_prime_char : ¬ ∃ p : ℕ, p.Prime ∧ CharP ℚ p := by
  rintro ⟨p, hp, hc⟩
  exact hp.ne_zero (Nat.cast_eq_zero.1 (CharP.cast_eq_zero ℚ p))

theorem isUnramified_rat_widening :
    (sl2Base.IsUnramified halfChar ∧ ¬ sl2Base.IsUnramified (Int.castAddHom ℚ)) ∧
      ¬ ∃ p : ℕ, p.Prime ∧ CharP ℚ p := by
  refine ⟨⟨fun u => Or.inr ?_, fun h => ?_⟩, rat_no_prime_char⟩
  · rintro ⟨n, hn⟩
    rcases units_int_cases u with rfl | rfl
    · have h2 : ((2 * n : ℤ) : ℚ) = 1 := by
        simp [halfChar, sl2_coroot] at hn
        push_cast
        linarith
      have : 2 * n = 1 := by exact_mod_cast h2
      omega
    · have h2 : ((2 * n : ℤ) : ℚ) = -1 := by
        simp [halfChar, sl2_coroot] at hn
        push_cast
        linarith
      have : 2 * n = -1 := by exact_mod_cast h2
      omega
  · rcases h 1 with h | h
    · simp [sl2_rhoPairing, sl2_coroot] at h
    · exact h ⟨1, by simp [sl2_coroot]⟩

theorem isUnramified_zmod_three_printed :
    sl2Base.IsUnramified (k := ZMod 3) (-(Int.castAddHom (ZMod 3))) ∧
      ¬ sl2Base.IsUnramified (k := ZMod 3) 0 := by
  refine ⟨fun u => Or.inl ?_, fun h => ?_⟩
  · rcases units_int_cases u with rfl | rfl <;> simp [sl2_rhoPairing, sl2_coroot]
  · rcases h 1 with h | h
    · simp [sl2_rhoPairing] at h
    · exact h ⟨0, by simp⟩

end AlcoveWideningUnramified
