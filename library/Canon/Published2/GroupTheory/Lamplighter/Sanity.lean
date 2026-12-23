import Canon.Published2.GroupTheory.Lamplighter
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Finsupp.Basic
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Tests for the lamplighter group

* The group is isomorphic to the semidirect product of the finitely supported functions from the
  integers to `ZMod 2`, the states of the lamps, with the translations.
-/

namespace Published2.LamplighterSanity

open PresentedGroup
open scoped commutatorElement IsMulCommutative

/-- The involution `a` commutes with its conjugate by `t²`. -/
theorem commute_conj_sq : Commute (of 0 : LamplighterGroup) (of 1 ^ 2 * of 0 * (of 1 ^ 2)⁻¹) :=
  commutatorElement_eq_one_iff_commute.1 (one_of_mem (.inr ⟨2, one_le_two, rfl⟩))

/-- The states of the lamps at the integers, finitely many of which are lit. -/
abbrev Lamps : Type := Multiplicative (ℤ →₀ ZMod 2)

/-- The translations of the states. -/
noncomputable def translate : Multiplicative ℤ →* MulAut Lamps where
  toFun n := AddEquiv.toMultiplicative (Finsupp.domCongr (Equiv.addLeft n.toAdd))
  map_one' := by
    ext f i
    change f.toAdd (-0 + i) = f.toAdd i
    simp
  map_mul' m n := by
    ext f i
    change f.toAdd (-(m * n).toAdd + i) = f.toAdd (-n.toAdd + (-m.toAdd + i))
    rw [toAdd_mul, neg_add_rev, add_assoc]

/-- The state in which only the lamp at `i` is lit. -/
noncomputable def lamp (i : ℤ) : Lamps := .ofAdd (Finsupp.single i 1)

theorem lamp_sq (i : ℤ) : lamp i ^ 2 = 1 := by
  change Multiplicative.ofAdd (2 • Finsupp.single i (1 : ZMod 2)) = 1
  rw [Finsupp.smul_single, show 2 • (1 : ZMod 2) = 0 from rfl, Finsupp.single_zero, ofAdd_zero]

theorem translate_lamp (n i : ℤ) : translate (.ofAdd n) (lamp i) = lamp (n + i) :=
  congrArg Multiplicative.ofAdd (Finsupp.equivMapDomain_single _ _ _)

/-- Homomorphisms that agree on the states with one lit lamp are equal. -/
theorem hom_ext {P : Type} [Group P] {f g : Lamps →* P} (h : ∀ i, f (lamp i) = g (lamp i)) :
    f = g := by
  refine AddMonoidHom.toMultiplicativeLeft.symm.injective (Finsupp.addHom_ext fun i y => ?_)
  obtain rfl | rfl : y = 0 ∨ y = 1 := by
    revert y
    decide
  · simp
  · exact h i

/-- Elements `a` and `t` of a group that satisfy the relations give a homomorphism from the states
of the lamps. -/
theorem exists_hom {P : Type} [Group P] {a t : P} (ha : a ^ 2 = 1)
    (hc : ∀ n : ℕ, 1 ≤ n → Commute a (t ^ n * a * (t ^ n)⁻¹)) :
    ∃ f : Lamps →* P, ∀ i : ℤ, f (lamp i) = t ^ i * a * (t ^ i)⁻¹ := by
  let b (i : ℤ) : P := t ^ i * a * (t ^ i)⁻¹
  have hb (i : ℤ) (n : ℕ) : Commute (b i) (b (i + n)) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · have : b (i + n) = t ^ i * (t ^ n * a * (t ^ n)⁻¹) * (t ^ i)⁻¹ := by
        simp only [b, zpow_add, zpow_natCast]
        group
      rw [this]
      exact (Commute.conj_iff _).2 (hc n hn)
  let A := Subgroup.closure (Set.range b)
  have hA : IsMulCommutative A := Subgroup.isMulCommutative_closure <| by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rcases le_total i j with h | h
    · obtain ⟨n, rfl⟩ := Int.le.dest h
      exact hb i n
    · obtain ⟨n, rfl⟩ := Int.le.dest h
      exact (hb j n).symm
  let b' (i : ℤ) : A := ⟨b i, Subgroup.subset_closure ⟨i, rfl⟩⟩
  have hb' (i : ℤ) : b' i ^ 2 = 1 := Subtype.ext <| by
    change b i ^ 2 = 1
    rw [conj_pow, ha, mul_one, mul_inv_cancel]
  let f : (ℤ →₀ ZMod 2) →+ Additive A := Finsupp.liftAddHom fun i =>
    ZMod.lift 2 ⟨zmultiplesHom (Additive A) (.ofMul (b' i)), (natCast_zsmul _ 2).trans (hb' i)⟩
  refine ⟨A.subtype.comp (AddMonoidHom.toMultiplicativeLeft f), fun i => ?_⟩
  have : f (Finsupp.single i 1) = .ofMul (b' i) := by
    rw [Finsupp.liftAddHom_apply_single]
    exact (ZMod.lift_coe 2 _ 1).trans (one_zsmul _)
  exact congrArg (fun x : Additive A => (x.toMul : P)) this

/-- The restricted wreath product of a group of order two with the integers. -/
abbrev Wreath : Type := Lamps ⋊[translate] Multiplicative ℤ

/-- The translation by one, in the wreath product. -/
noncomputable def shift : Wreath := .inr (.ofAdd 1)

theorem shift_zpow (i : ℤ) : shift ^ i = .inr (.ofAdd i) := by
  rw [shift, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]

theorem conj_lamp (i j : ℤ) :
    shift ^ i * .inl (lamp j) * (shift ^ i)⁻¹ = .inl (lamp (i + j)) := by
  rw [shift_zpow, ← map_inv, ← SemidirectProduct.inl_aut, translate_lamp]

/-- The homomorphism to the wreath product: `a` switches the lamp at `0`, and `t` is the translation
by one. -/
noncomputable def toWreath : LamplighterGroup →* Wreath :=
  toGroup (f := ![.inl (lamp 0), shift]) <| by
    rintro r (rfl | ⟨n, -, rfl⟩)
    · rw [map_pow, FreeGroup.lift_apply_of]
      exact (map_pow _ _ _).symm.trans ((congrArg _ (lamp_sq 0)).trans (map_one _))
    · rw [map_commutatorElement, map_mul, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of,
        FreeGroup.lift_apply_of]
      change ⁅SemidirectProduct.inl (lamp 0), shift ^ n * .inl (lamp 0) * (shift ^ n)⁻¹⁆ = 1
      rw [← zpow_natCast, conj_lamp, ← map_commutatorElement,
        commutatorElement_eq_one_iff_commute.2 (.all _ _), map_one]

/-- The lamplighter group is the restricted wreath product of a group of order two with the
integers: `a` switches the lamp at `0`, and `t` is the translation by one. -/
theorem exists_mulEquiv :
    ∃ e : LamplighterGroup ≃* Wreath, e (of 0) = .inl (lamp 0) ∧ e (of 1) = shift := by
  let a : LamplighterGroup := of 0
  let t : LamplighterGroup := of 1
  have ha : a ^ 2 = 1 := one_of_mem (.inl rfl)
  have hc (n : ℕ) (hn : 1 ≤ n) : Commute a (t ^ n * a * (t ^ n)⁻¹) :=
    commutatorElement_eq_one_iff_commute.1 (one_of_mem (.inr ⟨n, hn, rfl⟩))
  obtain ⟨f, hf⟩ := exists_hom ha hc
  let g : Wreath →* LamplighterGroup :=
    SemidirectProduct.lift f (zpowersHom _ t) fun n => hom_ext fun i => by
      change f (translate n (lamp i)) = t ^ n.toAdd * f (lamp i) * (t ^ n.toAdd)⁻¹
      rw [show translate n (lamp i) = lamp (n.toAdd + i) from translate_lamp _ i, hf, hf, zpow_add]
      group
  have h0 : toWreath a = .inl (lamp 0) := toGroup.of _
  have h1 : toWreath t = shift := toGroup.of _
  have hga : g (.inl (lamp 0)) = a := by
    rw [SemidirectProduct.lift_inl, hf]
    simp
  have hgt : g shift = t := by
    rw [shift, SemidirectProduct.lift_inr]
    simp
  refine ⟨MonoidHom.toMulEquiv toWreath g (PresentedGroup.ext fun i => ?_)
    (SemidirectProduct.hom_ext (hom_ext fun i => ?_) (MonoidHom.ext_mint ?_)), h0, h1⟩
  · fin_cases i
    · exact (congrArg g h0).trans hga
    · exact (congrArg g h1).trans hgt
  · change toWreath (g (.inl (lamp i))) = .inl (lamp i)
    rw [← add_zero i, ← conj_lamp]
    simp only [map_mul, map_inv, map_zpow, hga, hgt, h0, h1]
  · exact (congrArg toWreath hgt).trans h1

end Published2.LamplighterSanity
