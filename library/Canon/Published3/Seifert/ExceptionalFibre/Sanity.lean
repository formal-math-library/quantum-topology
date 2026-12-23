/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Links3.Seifert.EulerNumberMod
import Canon.Published3.Seifert.ExceptionalFibre
import Canon.Published3.Seifert.Group.Sanity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Tests of the exceptional fibres

The exceptional fibre is determined by the loop round its cone point and the regular fibre, and it
exists whenever these satisfy the relation of the Seifert invariants.  In the group of a fibred
solid torus, the integers, it is the core.  The Euler number modulo `N` is the reduction of the
rational one, and it tells whether the regular fibre survives in the homology modulo `N`.
-/

namespace Published3.ExceptionalFibreSanity

open Seifert Multiplicative

section Root

/-- The loop round the cone point and the regular fibre commute and satisfy the relation of the
standard presentation. -/
theorem isExceptionalFibre_relation {G : Type} [Group G] {α : ℕ} {β : ℤ} {a h c : G}
    (H : IsExceptionalFibre α β a h c) : a ^ α * h ^ β = 1 ∧ a * h = h * a := by
  obtain ⟨rfl, rfl⟩ := H
  exact ⟨by group, by group⟩

/-- The exceptional fibre exists and is unique. -/
theorem existsUnique_isExceptionalFibre {G : Type} [Group G] {α : ℕ} {β : ℤ} {a h : G}
    (hco : IsCoprime (α : ℤ) β) (hah : a * h = h * a) (hrel : a ^ α * h ^ β = 1) :
    ∃! c, IsExceptionalFibre α β a h c := by
  obtain ⟨u, v, huv⟩ := hco
  have hc : Commute h a := hah.symm
  have hp : a ^ (α : ℤ) = h ^ (-β) := by
    rw [zpow_natCast, zpow_neg]
    exact mul_eq_one_iff_eq_inv.1 hrel
  refine ⟨h ^ u * a ^ (-v), ⟨?_, ?_⟩, fun c hcc => ?_⟩
  · rw [← zpow_natCast, (hc.zpow_zpow _ _).mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm (-v),
      zpow_mul a, hp, ← zpow_mul, ← zpow_add, show u * α + -β * -v = 1 by linear_combination huv,
      zpow_one]
  · rw [(hc.zpow_zpow _ _).mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm u, zpow_mul h, ← hp,
      ← zpow_mul, ← zpow_add, show (α : ℤ) * u + -v * -β = 1 by linear_combination huv, zpow_one]
  · rw [← hcc.1, ← hcc.2, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add,
      show (α : ℤ) * u + -β * -v = 1 by linear_combination huv, zpow_one]

/-- In the group of the fibred solid torus whose core has the invariants `(5, 2)`, the integers, the
exceptional fibre is the generator `1`. -/
theorem isExceptionalFibre_core (c : Multiplicative ℤ) :
    IsExceptionalFibre 5 2 (ofAdd (-2)) (ofAdd 5) c ↔ c = ofAdd 1 := by
  constructor
  · intro h
    have h1 := congrArg toAdd h.1
    rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at h1
    exact toAdd.injective (by rw [toAdd_ofAdd]; push_cast at h1; linarith)
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- Every exceptional fibre of a closed Seifert fibre space is represented by exactly one root of
the regular fibre. -/
theorem existsUnique_seifertGroup {o : Bool} {g r : ℕ} (b : ℤ) (p : Fin r → ℕ × ℤ) (i : Fin r)
    (hco : IsCoprime ((p i).1 : ℤ) (p i).2) :
    ∃! c : SeifertGroup o g b p, IsExceptionalFibre (p i).1 (p i).2
      (PresentedGroup.of (some (.a i))) (PresentedGroup.of none) c := by
  refine existsUnique_isExceptionalFibre hco ?_ ?_
  · have h := SeifertGroupSanity.conj_of (o := o) (g := g) b p (.a i)
    rw [Generator.sign, Units.val_one, zpow_one, mul_assoc, inv_mul_eq_iff_eq_mul] at h
    exact h.symm
  · rw [SeifertGroupSanity.of_a_pow, zpow_neg, inv_mul_cancel]

end Root

section EulerNumber

open Manifold3

variable {N r : ℕ} {p : Fin r → ℕ × ℤ}

/-- A fraction in `ℤ/N`. -/
theorem mul_inv_cancel_of_coprime {a : ℕ} (h : a.Coprime N) (x : ZMod N) :
    (a : ZMod N) * (x * (a : ZMod N)⁻¹) = x := by
  rw [mul_left_comm, ZMod.coe_mul_inv_eq_one a h, mul_one]

/-- The Euler number modulo `N` is the reduction of the rational Euler number: if this is `m / d`,
then `d` times the Euler number modulo `N` is `m`. -/
theorem mul_eq_of_mul_eq {I : SeifertSymbol} (hN : (symbolEulerNumber I).den.Coprime N) {m d : ℤ}
    (h : symbolEulerNumber I * d = m) : eulerNumberMod N I * d = m :=
  eulerNumberMod_mul_eq hN h

/-- The formula for the Euler number holds in `ℤ/N`. -/
theorem eulerNumberMod_map (hN : ∀ i, (p i).1.Coprime N) (b : ℤ) (o : Bool) (g : ℕ) :
    eulerNumberMod N ⟨b, o, g, Finset.univ.val.map p⟩ =
      -(b + ∑ i, ((p i).2 : ZMod N) * ((p i).1 : ZMod N)⁻¹) := by
  rw [eulerNumberMod_eq fun q hq => ?_, Multiset.map_map]
  · rfl
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 (show q ∈ Finset.univ.val.map p from hq)
    exact hN i

/-- The Poincaré sphere, with the invariants `(-1; (2, 1), (3, 1), (5, 1))`, has the Euler number
`-1/30`, which is `3` modulo `7`. -/
theorem eulerNumberMod_poincare :
    eulerNumberMod 7 ⟨-1, true, 0, {(2, 1), (3, 1), (5, 1)}⟩ = 3 := by
  have h : symbolEulerNumber ⟨-1, true, 0, {(2, 1), (3, 1), (5, 1)}⟩ = -1 / 30 := by
    norm_num [symbolEulerNumber]
  have h30 : (30 : ZMod 7)⁻¹ = 4 := ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)
  have hn : (-1 / 30 : ℚ).num = -1 := by norm_num
  have hd : (-1 / 30 : ℚ).den = 30 := by norm_num
  rw [eulerNumberMod, h, hn, hd]
  push_cast
  rw [h30]
  decide

/-- A turn of the section round the exceptional fibres, which adds multiples of the `α_i` to the
`β_i` and takes these integers from `b`, does not change the Euler number. -/
theorem eulerNumberMod_turn (hN : ∀ i, (p i).1.Coprime N) (b : ℤ) (o : Bool) (g : ℕ)
    (k : Fin r → ℤ) :
    eulerNumberMod N ⟨b - ∑ i, k i, o, g,
      Finset.univ.val.map fun i => ((p i).1, (p i).2 + k i * (p i).1)⟩ =
        eulerNumberMod N ⟨b, o, g, Finset.univ.val.map p⟩ := by
  rw [eulerNumberMod_map (p := fun i => ((p i).1, (p i).2 + k i * (p i).1)) hN,
    eulerNumberMod_map hN]
  have h : ∑ i, (((p i).2 + k i * (p i).1 : ℤ) : ZMod N) * ((p i).1 : ZMod N)⁻¹ =
      ∑ i, ((p i).2 : ZMod N) * ((p i).1 : ZMod N)⁻¹ + ∑ i, (k i : ZMod N) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    rw [add_mul, mul_assoc, ZMod.coe_mul_inv_eq_one _ (hN i), mul_one]
  rw [h]
  push_cast
  ring

/-- The regular fibre of a closed Seifert fibre space over an orientable base has order `N` in the
homology modulo `N` exactly when the Euler number vanishes modulo `N`. -/
theorem exists_hom_iff (g : ℕ) (b : ℤ) (hN : ∀ i, (p i).1.Coprime N) :
    (∃ f : SeifertGroup true g b p →* Multiplicative (ZMod N),
      f (PresentedGroup.of none) = ofAdd 1) ↔
        eulerNumberMod N ⟨b, true, g, Finset.univ.val.map p⟩ = 0 := by
  rw [eulerNumberMod_map hN, neg_eq_zero]
  have hword (F : Generator g r true → Multiplicative (ZMod N)) :
      FreeGroup.lift F (orbifoldWord g r true) = ofAdd (∑ i, toAdd (F (.a i))) := by
    rw [orbifoldWord, map_mul, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn,
      Fin.prod_ofFn, Fin.prod_ofFn, ofAdd_sum]
    simp [mul_comm]
  constructor
  · rintro ⟨f, hf⟩
    have h1 (i : Fin r) : toAdd (f (PresentedGroup.of (some (.a i)))) =
        -((p i).2 * ((p i).1 : ZMod N)⁻¹) := by
      have h := congrArg (fun x => toAdd (f x))
        (SeifertGroupSanity.of_a_pow (o := true) (g := g) b p i)
      simp only [map_pow, map_zpow, hf, toAdd_pow, toAdd_zpow, toAdd_ofAdd, nsmul_eq_mul,
        zsmul_eq_mul, mul_one] at h
      have h2 := congrArg (· * ((p i).1 : ZMod N)⁻¹) h
      rw [mul_right_comm, ZMod.coe_mul_inv_eq_one _ (hN i), one_mul] at h2
      rw [h2]
      push_cast
      ring
    have h2 := congrArg f (SeifertGroupSanity.mk_orbifoldWord (o := true) (g := g) b p)
    have h3 : (f.comp (PresentedGroup.mk (seifertRelators true g b p))).comp (FreeGroup.map some) =
        FreeGroup.lift fun x => f (PresentedGroup.of (some x)) :=
      FreeGroup.ext_hom _ _ fun x => by simp [PresentedGroup.of]
    have h4 := DFunLike.congr_fun h3 (orbifoldWord g r true)
    rw [hword] at h4
    have h5 := h4.symm.trans h2
    rw [map_zpow, hf] at h5
    have h6 := congrArg toAdd h5
    simp only [toAdd_ofAdd, toAdd_zpow, h1, zsmul_eq_mul, mul_one, Finset.sum_neg_distrib] at h6
    rw [← h6, neg_add_cancel]
  · intro h
    let F : Option (Generator g r true) → Multiplicative (ZMod N) := fun x =>
      x.elim (ofAdd 1) fun
        | .a i => ofAdd (-((p i).2 * ((p i).1 : ZMod N)⁻¹))
        | .u _ => 1
        | .v _ => 1
    have hF : (FreeGroup.lift F).comp (FreeGroup.map some) = FreeGroup.lift fun x => F (some x) :=
      FreeGroup.ext_hom _ _ fun x => by simp
    refine ⟨PresentedGroup.toGroup (f := F) ?_, PresentedGroup.toGroup.of _⟩
    rintro w (rfl | ⟨x, rfl⟩ | ⟨i, rfl⟩)
    · have h1 := DFunLike.congr_fun hF (orbifoldWord g r true)
      rw [MonoidHom.comp_apply, hword] at h1
      rw [map_mul, h1, map_zpow, FreeGroup.lift_apply_of]
      refine toAdd.injective ?_
      simp only [F, Option.elim_some, Option.elim_none, toAdd_mul, toAdd_zpow, toAdd_ofAdd,
        zsmul_eq_mul, mul_one, toAdd_one, Finset.sum_neg_distrib]
      rw [← neg_eq_zero] at h
      rw [← h]
      push_cast
      ring
    · have hs : x.sign = 1 := by cases x <;> rfl
      simp [hs, F, mul_comm]
    · refine toAdd.injective ?_
      simp [F, mul_inv_cancel_of_coprime (hN i)]

end EulerNumber

end Published3.ExceptionalFibreSanity
