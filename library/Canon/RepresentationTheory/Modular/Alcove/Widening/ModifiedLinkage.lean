import Canon.RepresentationTheory.Modular.Alcove


namespace AlcoveWideningModifiedLinkage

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

lemma two_mem_closure :
    (2 : ℤ) ∈ AddSubmonoid.closure (sl2.root '' (sl2Base.support : Set ℤˣ)) :=
  AddSubmonoid.subset_closure ⟨1, by simp [sl2Base], by simp [sl2]⟩

lemma closure_root_nonneg {x : ℤ}
    (hx : x ∈ AddSubmonoid.closure (sl2.root '' (sl2Base.support : Set ℤˣ))) : 0 ≤ x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨u, hu, rfl⟩ := hy
    have : u = 1 := by simpa [sl2Base] using hu
    subst this
    simp [sl2]
  | zero => exact le_rfl
  | add y z _ _ hy hz => exact add_nonneg hy hz

lemma modifiedLinkage_sub_mem {p : ℕ} {S : Set ℤˣ} {μ ν : ℤ}
    (h : sl2Base.ModifiedLinkage p S μ ν) :
    ν - μ ∈ AddSubmonoid.closure (sl2.root '' (sl2Base.support : Set ℤˣ)) := by
  induction h with
  | refl => rw [sub_self]; exact zero_mem _
  | tail _ hstep ih =>
    have := add_mem hstep.2 ih
    rwa [sub_add_sub_cancel] at this

theorem modifiedLinkageClosed_four_widening :
    (sl2Base.ModifiedLinkageClosed 4 Set.univ (fun _ _ _ _ => trivial) 0 6 ∧
        ¬ sl2Base.ModifiedLinkageClosed 4 Set.univ (fun _ _ _ _ => trivial) 6 0) ∧
      ¬ Nat.Prime 4 ∧ ¬ IsCoprime (4 : ℤ) (sl2.pairing 1 1) := by
  refine ⟨⟨?_, fun h => ?_⟩, by decide, ?_⟩
  · show sl2Base.ModifiedLinkage 4 Set.univ 0 6
    refine Relation.ReflTransGen.single ⟨⟨1, trivial, 1, ?_⟩, ?_⟩
    · rw [sl2_dotGen]
      norm_num
    · rw [show (6 : ℤ) - 0 = 2 + 2 + 2 by norm_num]
      exact add_mem (add_mem two_mem_closure two_mem_closure) two_mem_closure
  · have := closure_root_nonneg (modifiedLinkage_sub_mem h)
    omega
  · rw [sl2_pairing, Units.val_one, mul_one, mul_one, Int.isCoprime_iff_gcd_eq_one]
    decide

theorem modifiedLinkageClosed_three_printed :
    sl2Base.ModifiedLinkageClosed 3 Set.univ (fun _ _ _ _ => trivial) (-2) 0 ∧ Nat.Prime 3 ∧
      IsCoprime (3 : ℤ) (sl2.pairing 1 1) := by
  refine ⟨?_, Nat.prime_three, ?_⟩
  · show sl2Base.ModifiedLinkage 3 Set.univ (-2) 0
    refine Relation.ReflTransGen.single ⟨⟨1, trivial, 0, ?_⟩, ?_⟩
    · rw [sl2_dotGen]
      norm_num
    · rw [show (0 : ℤ) - -2 = 2 by norm_num]
      exact two_mem_closure
  · rw [sl2_pairing, Units.val_one, mul_one, mul_one, Int.isCoprime_iff_gcd_eq_one]
    decide

end AlcoveWideningModifiedLinkage
