/-
Tests of the automorphisms that preserve the boundary of a surface.
-/
import Canon.Published3.Seifert.BoundaryAutomorphism
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Automorphisms that preserve the boundary, tested

For orientable surfaces the exponent is the same for all holes.  The automorphisms that preserve the
boundary also preserve the orientation character, and they are closed under composition.  Inner
automorphisms are of this kind, and so is the slide of a hole along the core of a crosscap, which
reverses the direction of the hole.
-/

namespace Published3.BoundaryAutomorphismSanity

open Published3.Seifert
open FreeGroup (ext_hom lift of)

variable {o : Bool} {g m : ℕ} {Θ Θ' : FreeGroup (Generator g m o) ≃* FreeGroup (Generator g m o)}
  {π π' : Equiv.Perm (Option (Fin m))} {ε ε' : ℤˣ}

/-- On an orientable surface no loop reverses the orientation. -/
theorem sign_eq_one (x : FreeGroup (Generator g m true)) : lift Generator.sign x = 1 := by
  have h : lift Generator.sign = (1 : FreeGroup (Generator g m true) →* ℤˣ) :=
    ext_hom _ _ fun x => by cases x <;> simp [Generator.sign]
  rw [h, MonoidHom.one_apply]

section Orientation

open DihedralGroup

/-- A homomorphism to the infinite dihedral group takes an element to a translation or to a
reflection according to its sign if it does so for the generators. -/
theorem dihedral_induction {X : Type*} {χ : FreeGroup X →* DihedralGroup 0} {s : FreeGroup X →* ℤˣ}
    (h : ∀ x, s (of x) = 1 ∧ (∃ k, χ (of x) = r k) ∨ s (of x) = -1 ∧ ∃ k, χ (of x) = sr k)
    (x : FreeGroup X) : s x = 1 ∧ (∃ k, χ x = r k) ∨ s x = -1 ∧ ∃ k, χ x = sr k := by
  induction x using FreeGroup.induction_on with
  | C1 => exact Or.inl ⟨map_one _, 0, by simp⟩
  | of x => exact h x
  | inv_of x h =>
    rcases h with ⟨h, k, h'⟩ | ⟨h, k, h'⟩
    · exact Or.inl ⟨by rw [map_inv, h, inv_one], -k, by rw [map_inv, h', inv_r]⟩
    · exact Or.inr ⟨by rw [map_inv, h]; rfl, k, by rw [map_inv, h', inv_sr]⟩
  | mul x y hx hy =>
    rcases hx with ⟨hx, k, hx'⟩ | ⟨hx, k, hx'⟩ <;> rcases hy with ⟨hy, l, hy'⟩ | ⟨hy, l, hy'⟩
    · exact Or.inl ⟨by rw [map_mul, hx, hy, one_mul], _, by rw [map_mul, hx', hy', r_mul_r]⟩
    · exact Or.inr ⟨by rw [map_mul, hx, hy, one_mul], _, by rw [map_mul, hx', hy', r_mul_sr]⟩
    · exact Or.inr ⟨by rw [map_mul, hx, hy, mul_one], _, by rw [map_mul, hx', hy', sr_mul_r]⟩
    · exact Or.inl ⟨by rw [map_mul, hx, hy]; rfl, _, by rw [map_mul, hx', hy', sr_mul_sr]⟩

/-- A product of translations is the translation by the sum. -/
theorem prod_ofFn_r {m : ℕ} (c : Fin m → ZMod 0) :
    (List.ofFn fun i => r (c i)).prod = r (∑ i, c i) := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.ofFn_succ, List.prod_cons, ih, r_mul_r, Fin.sum_univ_succ]

/-- The loops round the holes preserve the orientation. -/
theorem sign_boundaryWord (i : Option (Fin m)) :
    lift Generator.sign (boundaryWord i : FreeGroup (Generator g m o)) = 1 := by
  cases i with
  | none => rw [boundaryWord, map_inv, lift_sign_orbifoldWord, inv_one]
  | some i => cases o <;> simp [boundaryWord, Generator.sign]

/-- **The fundamental class**: a homomorphism to the infinite dihedral group that takes an element
to a translation or to a reflection according to the orientation character translates by numbers
with the sum zero along the loops round the holes. -/
theorem exists_sum_eq_zero {χ : FreeGroup (Generator g m false) →* DihedralGroup 0}
    (h : ∀ x, lift Generator.sign x = 1 ∧ (∃ k, χ x = r k) ∨
      lift Generator.sign x = -1 ∧ ∃ k, χ x = sr k) :
    ∃ c : Option (Fin m) → ZMod 0, (∀ i, χ (boundaryWord i) = r (c i)) ∧ ∑ i, c i = 0 := by
  have h1 (i) : ∃ k, χ (boundaryWord i) = r k := by
    rcases h (boundaryWord i) with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd ((sign_boundaryWord i).symm.trans h) (by decide)
  choose c hc using h1
  refine ⟨c, hc, ?_⟩
  have h2 (j) : χ (of (.v j)) ^ 2 = 1 := by
    rcases h (of (.v j)) with ⟨h, -⟩ | ⟨-, k, h⟩
    · exact absurd h (by simp [Generator.sign])
    · rw [h, pow_two, sr_mul_self]
  have h3 : χ (orbifoldWord g m false) = r (∑ i, c (some i)) := by
    rw [← prod_ofFn_r]
    simp only [← hc, boundaryWord]
    simp [orbifoldWord, map_list_prod, List.map_ofFn, Function.comp_def, h2]
  have h4 := hc none
  rw [boundaryWord, map_inv, h3, inv_r] at h4
  rw [Fintype.sum_option, ← r.inj h4, neg_add_cancel]

end Orientation

/-- **Orientable surfaces**: the loops round the holes go to conjugates of such loops, or all of
them to conjugates of inverses of such loops. -/
theorem preservesBoundary_iff_of_orientable
    {Θ : FreeGroup (Generator g m true) ≃* FreeGroup (Generator g m true)} :
    PreservesBoundary Θ π ε ↔
      ∀ i, ∃ l, Θ (boundaryWord i) = l * boundaryWord (π i) ^ (ε : ℤ) * l⁻¹ := by
  simp only [PreservesBoundary, sign_eq_one, mul_one]

/-- **The orientation character** is preserved by the automorphisms that preserve the boundary. -/
theorem sign_map (h : PreservesBoundary Θ π ε) (x : FreeGroup (Generator g m o)) :
    lift Generator.sign (Θ x) = lift Generator.sign x := by
  cases o
  · classical
    let w : FreeGroup (Generator g m false) →* ℤˣ := lift Generator.sign
    let δ : FreeGroup (Generator g m false) →* DihedralGroup 0 := lift fun x => match x with
      | .a _ => 1
      | .v j => if w (Θ (of (.v j))) = 1 then .r 1 else .sr 0
    have ha (i) : δ (of (.a i)) = 1 := FreeGroup.lift_apply_of
    have hv (j) : δ (of (.v j)) = if w (Θ (of (.v j))) = 1 then .r 1 else .sr 0 :=
      FreeGroup.lift_apply_of
    have h1 := dihedral_induction (χ := δ) (s := w.comp Θ.toMonoidHom) fun x => by
      change w (Θ (of x)) = 1 ∧ _ ∨ w (Θ (of x)) = -1 ∧ _
      cases x with
      | a i =>
        obtain ⟨l, h⟩ := h (some i)
        rw [boundaryWord] at h
        refine Or.inl ⟨?_, 0, ha i⟩
        rw [h, map_mul, map_mul, map_inv, map_zpow, sign_boundaryWord, one_zpow, mul_one,
          mul_inv_cancel]
      | v j =>
        by_cases h2 : w (Θ (of (.v j))) = 1
        · exact Or.inl ⟨h2, 1, by rw [hv, if_pos h2]⟩
        · exact Or.inr ⟨(Int.units_eq_one_or _).resolve_left h2, 0, by rw [hv, if_neg h2]⟩
    obtain ⟨c, hc, hs⟩ := exists_sum_eq_zero (χ := δ.comp Θ.symm.toMonoidHom) fun x => by
      have h2 := h1 (Θ.symm x)
      rwa [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Θ.apply_symm_apply] at h2
    have h3 (i) : δ (boundaryWord i) = 1 ↔ c (π i) = 0 := by
      obtain ⟨l, h⟩ := h i
      have h4 := congrArg (δ.comp Θ.symm.toMonoidHom) h
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Θ.symm_apply_apply, map_mul, map_mul,
        map_inv, map_zpow, hc] at h4
      rw [h4, conj_eq_one_iff]
      rcases Int.units_eq_one_or (ε * lift Generator.sign l) with h5 | h5 <;>
        simp [h5, ← DihedralGroup.r_zero]
    have h4 : c (π none) = 0 := by
      rw [← Equiv.sum_comp π, Fintype.sum_option,
        Finset.sum_eq_zero fun i _ => (h3 (some i)).1 (ha i), add_zero] at hs
      exact hs
    have h5 : δ (orbifoldWord g m false) = .r (∑ j, ((if w (Θ (of (.v j))) = 1 then 2 else 0 : ℕ) :
        ZMod 0)) := by
      rw [← prod_ofFn_r]
      have h6 (j) : δ (of (.v j)) ^ 2 = .r ((if w (Θ (of (.v j))) = 1 then 2 else 0 : ℕ) :
          ZMod 0) := by
        rw [hv]
        split_ifs <;> simp [pow_two, one_add_one_eq_two]
      simp only [← h6]
      simp [orbifoldWord, map_list_prod, List.map_ofFn, Function.comp_def, ha]
    have h6 := (h3 none).2 h4
    rw [boundaryWord, map_inv, inv_eq_one, h5, ← DihedralGroup.r_zero, DihedralGroup.r.injEq,
      ← Nat.cast_sum, ZMod.natCast_eq_zero_iff, zero_dvd_iff, Finset.sum_eq_zero_iff] at h6
    refine DFunLike.congr_fun (ext_hom (w.comp Θ.toMonoidHom) w fun x => ?_) x
    cases x with
    | a i =>
      rcases h1 (of (.a i)) with ⟨h, -⟩ | ⟨-, k, h⟩
      · exact h.trans FreeGroup.lift_apply_of.symm
      · exact absurd ((ha i).symm.trans h) nofun
    | v j =>
      have h7 := h6 j (Finset.mem_univ j)
      refine ((Int.units_eq_one_or _).resolve_left fun h => ?_).trans FreeGroup.lift_apply_of.symm
      exact absurd ((if_pos (show w (Θ _) = 1 from h)).symm.trans h7) two_ne_zero
  · rw [sign_eq_one, sign_eq_one]

/-- The composite of two automorphisms that preserve the boundary does so as well. -/
theorem trans (h : PreservesBoundary Θ π ε) (h' : PreservesBoundary Θ' π' ε') :
    PreservesBoundary (Θ.trans Θ') (π' * π) (ε * ε') := by
  intro i
  obtain ⟨l, hl⟩ := h i
  obtain ⟨l', hl'⟩ := h' (π i)
  refine ⟨Θ' l * l', ?_⟩
  rw [MulEquiv.trans_apply, hl, map_mul, map_mul, map_inv, map_zpow, hl', conj_zpow, ← zpow_mul,
    map_mul, sign_map h', ← Units.val_mul,
    show ε' * lift Generator.sign l' * (ε * lift Generator.sign l) =
      ε * ε' * (lift Generator.sign l * lift Generator.sign l') by
        rw [mul_mul_mul_comm, mul_comm ε', mul_comm (lift Generator.sign l')]]
  simp only [mul_inv_rev, mul_assoc]
  rfl

/-- Conjugation by `l` preserves every hole; it has the direction of `l`. -/
theorem preservesBoundary_conj (l : FreeGroup (Generator g m o)) :
    PreservesBoundary (MulAut.conj l) 1 (lift Generator.sign l) := by
  refine fun i => ⟨l, ?_⟩
  rw [Int.units_mul_self, Units.val_one, zpow_one]
  rfl

section Examples

/-- **The reflection of an annulus** that exchanges the two boundary circles and fixes the core
induces the identity of the fundamental group. -/
theorem preservesBoundary_annulus :
    PreservesBoundary (MulEquiv.refl (FreeGroup (Generator 0 1 true))) (Equiv.swap none (some 0))
      (-1) := by
  refine preservesBoundary_iff_of_orientable.2 fun i => ⟨1, ?_⟩
  match i with
  | none => simp [boundaryWord, orbifoldWord]
  | some 0 => simp [boundaryWord, orbifoldWord]

/-- **The slide of a hole** along the core of the crosscap of a Möbius band preserves the boundary
of the band and reverses the direction of the hole. -/
theorem exists_slide : ∃ Θ : FreeGroup (Generator 1 1 false) ≃* FreeGroup (Generator 1 1 false),
    PreservesBoundary Θ 1 1 ∧ Θ (boundaryWord none) = boundaryWord none ∧
      ∃ l, Θ (boundaryWord (some 0)) = l * (boundaryWord (some 0))⁻¹ * l⁻¹ := by
  let a : FreeGroup (Generator 1 1 false) := of (.a 0)
  let v : FreeGroup (Generator 1 1 false) := of (.v 0)
  let f := lift fun x : Generator 1 1 false => match x with
    | .a _ => a * v * a⁻¹ * (a * v)⁻¹
    | .v _ => a * v
  let k := lift fun x : Generator 1 1 false => match x with
    | .a _ => v⁻¹ * a⁻¹ * v
    | .v _ => v⁻¹ * a * v ^ 2
  have fa : f a = a * v * a⁻¹ * (a * v)⁻¹ := FreeGroup.lift_apply_of
  have fv : f v = a * v := FreeGroup.lift_apply_of
  have ka : k a = v⁻¹ * a⁻¹ * v := FreeGroup.lift_apply_of
  have kv : k v = v⁻¹ * a * v ^ 2 := FreeGroup.lift_apply_of
  have hkf : k.comp f = MonoidHom.id _ := ext_hom _ _ fun x => by
    cases x with
    | a i =>
      obtain rfl := Subsingleton.elim i 0
      change k (f a) = a
      rw [fa, map_mul, map_mul, map_inv, map_inv, map_mul, ka, kv]
      group
    | v j =>
      obtain rfl := Subsingleton.elim j 0
      change k (f v) = v
      rw [fv, map_mul, ka, kv]
      group
  have hfk : f.comp k = MonoidHom.id _ := ext_hom _ _ fun x => by
    cases x with
    | a i =>
      obtain rfl := Subsingleton.elim i 0
      change f (k a) = a
      rw [ka, map_mul, map_mul, map_inv, map_inv, fa, fv]
      group
    | v j =>
      obtain rfl := Subsingleton.elim j 0
      change f (k v) = v
      rw [kv, map_mul, map_mul, map_inv, map_pow, fa, fv, pow_two]
      group
  have hw : (boundaryWord none : FreeGroup (Generator 1 1 false)) = (a * v ^ 2)⁻¹ := by
    simp [boundaryWord, orbifoldWord, a, v]
  have h1 : f (boundaryWord none) = boundaryWord none := by
    rw [hw, map_inv, map_mul, map_pow, fa, fv, pow_two, pow_two]
    group
  refine ⟨MonoidHom.toMulEquiv f k hkf hfk, fun i => ?_, h1, a * v, fa⟩
  cases i with
  | none => exact ⟨1, by simpa using h1⟩
  | some i =>
    obtain rfl := Subsingleton.elim i 0
    exact ⟨a * v, by simpa [boundaryWord, a, v, Generator.sign] using fa⟩

/-- The automorphism of the group of a disc with two holes that fixes one loop `a₁` and sends the
other one, `a₂`, to `a₂ a₁` does not preserve the boundary. -/
theorem exists_not_preservesBoundary :
    ∃ Θ : FreeGroup (Generator 0 2 true) ≃* FreeGroup (Generator 0 2 true),
      Θ (of (.a 0)) = of (.a 0) ∧ Θ (of (.a 1)) = of (.a 1) * of (.a 0) ∧
        ∀ π ε, ¬ PreservesBoundary Θ π ε := by
  let a (i : Fin 2) : FreeGroup (Generator 0 2 true) := of (.a i)
  let f (n : ℤ) : FreeGroup (Generator 0 2 true) →* FreeGroup (Generator 0 2 true) :=
    lift fun x => match x with
      | .a i => ![a 0, a 1 * a 0 ^ n] i
      | .u j => j.elim0
      | .v j => j.elim0
  have f0 (n) : f n (a 0) = a 0 := FreeGroup.lift_apply_of
  have f1 (n) : f n (a 1) = a 1 * a 0 ^ n := FreeGroup.lift_apply_of
  have hf (n) : (f (-n)).comp (f n) = MonoidHom.id _ := ext_hom _ _ fun x => by
    rcases x with i | j | j
    · fin_cases i
      · exact (congrArg (f (-n)) (f0 n)).trans (f0 _)
      · refine (congrArg (f (-n)) (f1 n)).trans ?_
        rw [map_mul, map_zpow, f0, f1, zpow_neg, inv_mul_cancel_right]
        rfl
    · exact j.elim0
    · exact j.elim0
  have hf' : (f 1).comp (f (-1)) = MonoidHom.id _ := by
    have h := hf (-1)
    rwa [neg_neg] at h
  refine ⟨MonoidHom.toMulEquiv (f 1) (f (-1)) (hf 1) hf', f0 1, ?_, fun π ε h => ?_⟩
  · exact (f1 1).trans (by rw [zpow_one])
  · obtain ⟨l, hl⟩ := h none
    let c : FreeGroup (Generator 0 2 true) →* Multiplicative ℤ := lift fun x => match x with
      | .a i => ![.ofAdd 1, 1] i
      | .u j => j.elim0
      | .v j => j.elim0
    have c0 : c (a 0) = .ofAdd 1 := FreeGroup.lift_apply_of
    have c1 : c (a 1) = 1 := FreeGroup.lift_apply_of
    have hw : (boundaryWord none : FreeGroup (Generator 0 2 true)) = (a 0 * a 1)⁻¹ := by
      simp [boundaryWord, orbifoldWord, List.ofFn_succ, a]
    have h1 (i) : (c (boundaryWord i)).toAdd ∈ ({-1, 0, 1} : Set ℤ) := by
      match i with
      | none => simp [hw, c0, c1]
      | some 0 => exact Or.inr (Or.inr (congrArg Multiplicative.toAdd c0))
      | some 1 => exact Or.inr (Or.inl (congrArg Multiplicative.toAdd c1))
    have h2 : c (f 1 (boundaryWord none)) = .ofAdd (-2) := by
      rw [hw, map_inv, map_mul, f0, f1, map_inv, map_mul, map_mul, map_zpow, c0, c1]
      rfl
    have h3 := h2.symm.trans (congrArg c hl)
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, map_zpow] at h3
    have h4 := congrArg Multiplicative.toAdd h3
    rw [toAdd_zpow] at h4
    rcases Int.units_eq_one_or (ε * lift Generator.sign l) with h5 | h5 <;>
      rcases h1 (π none) with h6 | h6 | h6 <;> rw [h5, h6] at h4 <;> exact absurd h4 (by decide)

end Examples

section Holes

open DihedralGroup

/-- **A fixed last hole**: if there are other holes, the element by which the long word is
conjugated need not be compared with the orientation. -/
theorem preservesBoundary_of_last (hm : 0 < m) {σ : Equiv.Perm (Fin m)}
    (h1 : ∀ x, lift Generator.sign (Θ x) = lift Generator.sign x)
    (h2 : ∃ l, Θ (orbifoldWord g m o) = l * orbifoldWord g m o ^ (ε : ℤ) * l⁻¹)
    (h3 : ∀ i, ∃ l, Θ (of (.a i)) =
      l * of (.a (σ i)) ^ ((ε * lift Generator.sign l : ℤˣ) : ℤ) * l⁻¹) :
    PreservesBoundary Θ σ.optionCongr ε := by
  obtain ⟨l, hl⟩ := h2
  suffices h : lift Generator.sign l = 1 by
    intro i
    cases i with
    | some i => exact h3 i
    | none => exact ⟨l, by simp [boundaryWord, hl, h, mul_assoc]⟩
  cases o
  · let χ : FreeGroup (Generator g m false) →* DihedralGroup 0 := lift fun x => match x with
      | .a _ => r 1
      | .v _ => sr 0
    have ha (i) : χ (of (.a i)) = r 1 := FreeGroup.lift_apply_of
    have hv (j) : χ (of (.v j)) = sr 0 := FreeGroup.lift_apply_of
    have hχ := dihedral_induction (χ := χ) (s := lift Generator.sign) fun x => by
      cases x with
      | a i => exact Or.inl ⟨FreeGroup.lift_apply_of, 1, ha i⟩
      | v j => exact Or.inr ⟨FreeGroup.lift_apply_of, 0, hv j⟩
    have hc (x) (k : ℤ) :
        χ x * r (k : ZMod 0) * (χ x)⁻¹ = r ((lift Generator.sign x * k : ℤ) : ZMod 0) := by
      rcases hχ x with ⟨h, k, h'⟩ | ⟨h, k, h'⟩ <;> simp [h, h']
    have h4 (i) : χ (Θ (of (.a i))) = r ((ε : ℤ) : ZMod 0) := by
      obtain ⟨y, hy⟩ := h3 i
      rw [hy, map_mul, map_mul, map_inv, map_zpow, ha, r_one_zpow, hc, Units.val_mul, mul_left_comm,
        ← Units.val_mul (lift _ y), Int.units_mul_self, Units.val_one, mul_one]
    have h5 (j) : χ (Θ (of (.v j))) ^ 2 = 1 := by
      rcases hχ (Θ (of (.v j))) with ⟨h, -⟩ | ⟨-, k, h⟩
      · rw [h1, FreeGroup.lift_apply_of] at h
        exact absurd h (by simp [Generator.sign])
      · rw [h, pow_two, sr_mul_self]
    have h6 : χ (Θ (orbifoldWord g m false)) = r ((ε * m : ℤ) : ZMod 0) := by
      simp [orbifoldWord, map_list_prod, List.map_ofFn, Function.comp_def, h4, h5]
    have h7 : χ (orbifoldWord g m false) = r ((m : ℤ) : ZMod 0) := by
      simp [orbifoldWord, map_list_prod, List.map_ofFn, Function.comp_def, ha, hv, pow_two]
    rw [hl, map_mul, map_mul, map_inv, map_zpow, h7, r_zpow, ← Int.cast_mul, hc] at h6
    have h8 : (lift Generator.sign l : ℤ) * (m * ε) = ε * m := r.inj h6
    have h9 : (m * ε : ℤ) ≠ 0 := mul_ne_zero (by exact_mod_cast hm.ne') ε.ne_zero
    exact Units.ext (mul_right_cancel₀ h9 (by rw [h8, Units.val_one, one_mul, mul_comm]))
  · exact sign_eq_one l

end Holes

end Published3.BoundaryAutomorphismSanity
