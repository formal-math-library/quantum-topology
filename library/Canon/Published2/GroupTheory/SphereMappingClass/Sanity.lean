import Canon.Published2.GroupTheory.SphereMappingClass
import Canon.Surface.SphereFour
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.List
import Mathlib.Tactic.FinCases

/-!
# Tests for half-twists of a punctured sphere

* For four punctures the families are the homomorphisms from the mapping class group of the sphere
  with four punctures.
* For six punctures the relations are written out.
* The exchanges of neighbouring punctures are such a family of permutations.
* In a cyclic group the constant families are determined by two divisibility conditions.
-/

namespace Published2.SphereMappingClass.Sanity

variable {G : Type} [Group G]

/-- For four punctures the families are the images of the half-twists under the homomorphisms from
the mapping class group. -/
theorem isHalfTwistFamily_iff_exists_hom (s : Fin 3 → G) : IsHalfTwistFamily s ↔
    ∃ f : Surface.SphereFour.Mod →* G, ∀ i, f (Surface.SphereFour.halfTwist i) = s i := by
  constructor
  · intro h
    refine ⟨PresentedGroup.toGroup (f := s) ?_, fun i => PresentedGroup.toGroup.of _⟩
    rintro r (rfl | rfl | rfl | rfl | rfl) <;>
      simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, mul_inv_eq_one]
    · exact h.braid 0 1 rfl
    · exact h.braid 1 2 rfl
    · exact h.commute 0 2 (by decide)
    · simpa [List.ofFn_succ, mul_assoc] using h.sphere
    · simpa [List.ofFn_succ, mul_assoc] using h.full_twist
  · rintro ⟨f, hf⟩
    have key (r : FreeGroup (Fin 3)) (hr : r ∈ Surface.SphereFour.relators) :
        FreeGroup.lift s r = 1 := by
      have h1 : FreeGroup.lift s = f.comp (PresentedGroup.mk _) :=
        FreeGroup.ext_hom _ _ fun i => (FreeGroup.lift_apply_of).trans (hf i).symm
      rw [h1]
      exact (congrArg f (PresentedGroup.one_of_mem hr)).trans (map_one f)
    have h0 := key _ (.inl rfl)
    have h1 := key _ (.inr (.inl rfl))
    have h2 := key _ (.inr (.inr (.inl rfl)))
    have h3 := key _ (.inr (.inr (.inr (.inl rfl))))
    have h4 := key _ (.inr (.inr (.inr (.inr rfl))))
    simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, mul_inv_eq_one] at h0 h1 h2 h3 h4
    refine ⟨fun i j hij => ?_, fun i j hij => ?_, ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption
    · fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption
    · simpa [List.ofFn_succ, mul_assoc] using h3
    · simpa [List.ofFn_succ, mul_assoc] using h4

/-- The relations for six punctures. -/
theorem isHalfTwistFamily_six_iff (a b c d e : G) : IsHalfTwistFamily ![a, b, c, d, e] ↔
    (Commute a c ∧ Commute a d ∧ Commute a e ∧ Commute b d ∧ Commute b e ∧ Commute c e) ∧
    (a * b * a = b * a * b ∧ b * c * b = c * b * c ∧ c * d * c = d * c * d ∧
      d * e * d = e * d * e) ∧
    a * b * c * d * e * e * d * c * b * a = 1 ∧ (a * b * c * d * e) ^ 6 = 1 := by
  constructor
  · intro h
    refine ⟨⟨h.commute 0 2 (by decide), h.commute 0 3 (by decide), h.commute 0 4 (by decide),
      h.commute 1 3 (by decide), h.commute 1 4 (by decide), h.commute 2 4 (by decide)⟩,
      ⟨h.braid 0 1 rfl, h.braid 1 2 rfl, h.braid 2 3 rfl, h.braid 3 4 rfl⟩, ?_, ?_⟩
    · simpa [List.ofFn_succ, mul_assoc] using h.sphere
    · simpa [List.ofFn_succ, mul_assoc] using h.full_twist
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6⟩, ⟨h7, h8, h9, h10⟩, h11, h12⟩
    refine ⟨fun i j hij => ?_, fun i j hij => ?_, ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption
    · fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption
    · simpa [List.ofFn_succ, mul_assoc] using h11
    · simpa [List.ofFn_succ, mul_assoc] using h12

/-- The exchanges of neighbouring punctures, as permutations. -/
theorem isHalfTwistFamily_swap (n : ℕ) :
    IsHalfTwistFamily fun i : Fin n => Equiv.swap i.castSucc i.succ where
  commute i j h := by
    refine (Equiv.Perm.disjoint_swap_swap ?_).commute
    simp [Fin.ext_iff, Fin.lt_def] at h ⊢
    omega
  braid i j h := by
    have hij : j.castSucc = i.succ := h.symm
    have h1 : i.castSucc ≠ i.succ := i.castSucc_lt_succ.ne
    have h2 : i.succ ≠ j.succ := hij ▸ j.castSucc_lt_succ.ne
    have h3 : i.castSucc ≠ j.succ := (i.castSucc_lt_succ.trans (hij ▸ j.castSucc_lt_succ)).ne
    rw [hij, Equiv.swap_mul_swap_mul_swap h1 h3, Equiv.swap_comm i.castSucc,
      Equiv.swap_comm i.succ j.succ, Equiv.swap_mul_swap_mul_swap h2.symm h3.symm,
      Equiv.swap_comm]
  sphere := by
    rw [mul_eq_one_iff_inv_eq, List.prod_inv_reverse, List.map_ofFn]
    simp [Function.comp_def]
  full_twist := by
    have : List.ofFn (fun i : Fin n => Equiv.swap i.castSucc i.succ) =
        List.zipWith Equiv.swap (List.finRange (n + 1)) (List.finRange (n + 1)).tail :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    rw [this]
    change (List.finRange (n + 1)).formPerm ^ (n + 1) = 1
    simpa using List.formPerm_pow_length_eq_one_of_nodup _ (List.nodup_finRange (n + 1))

/-- In the cyclic group of order `k` the constant family with value `1`. -/
theorem isHalfTwistFamily_const_iff (n k : ℕ) :
    IsHalfTwistFamily (fun _ : Fin n => Multiplicative.ofAdd (1 : ZMod k)) ↔
      k ∣ 2 * n ∧ k ∣ n * (n + 1) := by
  have h1 : (List.ofFn fun _ : Fin n => Multiplicative.ofAdd (1 : ZMod k)).prod =
      Multiplicative.ofAdd (n : ZMod k) := by
    simp [List.ofFn_const, ← ofAdd_nsmul]
  have h2 : (List.ofFn fun _ : Fin n => Multiplicative.ofAdd (1 : ZMod k)).prod *
      (List.ofFn fun _ : Fin n => Multiplicative.ofAdd (1 : ZMod k)).reverse.prod = 1 ↔
      k ∣ 2 * n := by
    rw [List.ofFn_const, List.reverse_replicate, ← List.ofFn_const, h1, ← ofAdd_add, ofAdd_eq_one,
      ← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_two, two_mul]
  have h3 : (List.ofFn fun _ : Fin n => Multiplicative.ofAdd (1 : ZMod k)).prod ^ (n + 1) = 1 ↔
      k ∣ n * (n + 1) := by
    rw [h1, ← ofAdd_nsmul, ofAdd_eq_one, ← ZMod.natCast_eq_zero_iff, Nat.cast_mul, nsmul_eq_mul,
      mul_comm]
  exact ⟨fun h => ⟨h2.1 h.sphere, h3.1 h.full_twist⟩,
    fun h => ⟨fun _ _ _ => .all _ _, fun _ _ _ => rfl, h2.2 h.1, h3.2 h.2⟩⟩

end Published2.SphereMappingClass.Sanity
