/-
The strands of a fundamental shadow link in their order along the components.
-/
import Canon.Lemmas.Topology.FloorGlue
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.ExteriorManifold
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.GroupAction.Period
import Mathlib.Topology.UnitInterval

/-!
# Strands along the components

A strand with a direction is a vertex with an even order of its corners, the first two being its
ends.  In these orders the neighbourhoods of the strands following each other along a component
of the link differ by a rotation by no or half a turn, as the gluing is odd or even.

## Main definitions

* `FundamentalShadowLink.Dart`, `nextDart`, `dartPerm` and `turnPerm`.
-/

noncomputable section

open Set Topology Equiv
open scoped unitInterval

namespace FundamentalShadowLink

/-- A strand with a direction: a vertex and an even order of its corners, the first two being the
ends of the strand. -/
abbrev Dart (g : ℕ) : Type :=
  Fin g × {π : Perm (Fin 4) // Perm.sign π = 1}

variable {g : ℕ}

/-- The same strand in the other direction. -/
def Dart.back (d : Dart g) : Dart g :=
  (d.1, ⟨d.2.1 * (swap 0 1 * swap 2 3), by simp [d.2.2]⟩)

theorem Dart.back_back (d : Dart g) : d.back.back = d := by
  have h : (swap 0 1 * swap 2 3 : Perm (Fin 4)) * (swap 0 1 * swap 2 3) = 1 := by decide
  refine Prod.ext rfl (Subtype.ext ?_)
  simp only [Dart.back, mul_assoc, h, mul_one]

theorem Dart.back_apply (d : Dart g) :
    d.back.2.1 0 = d.2.1 1 ∧ d.back.2.1 1 = d.2.1 0 := by
  simp [Dart.back, swap_apply_def]

/-- Strands with the same ends differ at most in direction. -/
theorem Dart.eq_or_eq_back {d d' : Dart g} (h : d'.1 = d.1)
    (h₀ : d'.2.1 0 = d.2.1 0 ∨ d'.2.1 0 = d.2.1 1)
    (h₁ : d'.2.1 1 = d.2.1 0 ∨ d'.2.1 1 = d.2.1 1) : d' = d ∨ d' = d.back := by
  have key : ∀ ρ : Perm (Fin 4), Perm.sign ρ = 1 → (ρ 0 = 0 ∨ ρ 0 = 1) →
      (ρ 1 = 0 ∨ ρ 1 = 1) → ρ = 1 ∨ ρ = swap 0 1 * swap 2 3 := by decide
  obtain hρ | hρ := key (d.2.1⁻¹ * d'.2.1) (by simp [d.2.2, d'.2.2])
    (by simpa [Perm.inv_def, symm_apply_eq] using h₀)
    (by simpa [Perm.inv_def, symm_apply_eq] using h₁)
  · exact Or.inl (Prod.ext h (Subtype.ext (inv_mul_eq_one.1 hρ).symm))
  · exact Or.inr (Prod.ext h (Subtype.ext (inv_mul_eq_iff_eq_mul.1 hρ)))

variable (D : FundamentalShadowLink g)

/-- The strand that follows past the second end. -/
def nextDart (d : Dart g) : Dart g :=
  ((D.partner (d.1, d.2.1 1)).1,
    ⟨D.gluing (d.1, d.2.1 1) * d.2.1 * swap 0 1 *
      (if Perm.sign (D.gluing (d.1, d.2.1 1)) = 1 then swap 2 3 else 1), by
    rcases Int.units_eq_one_or (Perm.sign (D.gluing (d.1, d.2.1 1))) with h | h <;>
      simp [h, d.2.2]⟩)

theorem nextDart_apply (d : Dart g) :
    (D.nextDart d).2.1 0 = D.gluing (d.1, d.2.1 1) (d.2.1 1) ∧
      (D.nextDart d).2.1 1 = D.gluing (d.1, d.2.1 1) (d.2.1 0) := by
  unfold nextDart
  split_ifs <;> simp [swap_apply_def]

/-- Coming back from the next strand gives the strand back. -/
theorem nextDart_back_nextDart (d : Dart g) : D.nextDart (D.nextDart d).back = d.back := by
  set e := (d.1, d.2.1 1) with he
  have he' : ((D.nextDart d).back.1, (D.nextDart d).back.2.1 1) = D.partner e :=
    Prod.ext rfl (((D.nextDart d).back_apply.2).trans
      ((D.nextDart_apply d).1.trans (D.gluing_apply e)))
  refine Prod.ext ?_ (Subtype.ext ?_)
  · show (D.partner (_, _)).1 = d.1
    rw [he', D.partner_partner]
  · show D.gluing ((D.nextDart d).back.1, (D.nextDart d).back.2.1 1) * _ * _ *
      (if Perm.sign (D.gluing ((D.nextDart d).back.1, (D.nextDart d).back.2.1 1)) = 1 then _
        else _) = _
    rw [he', D.gluing_partner, Perm.sign_inv]
    ext n
    simp only [Dart.back, nextDart, ← he, Perm.mul_apply]
    split_ifs <;> fin_cases n <;> simp [swap_apply_def]

/-- The passage to the following strand as a permutation. -/
def dartPerm : Perm (Dart g) where
  toFun := D.nextDart
  invFun d := (D.nextDart d.back).back
  left_inv d := (congrArg Dart.back (D.nextDart_back_nextDart d)).trans d.back_back
  right_inv d := by
    show D.nextDart (D.nextDart d.back).back = d
    rw [D.nextDart_back_nextDart, Dart.back_back]

theorem nextDart_zpow_back (k : ℤ) (d : Dart g) :
    ((D.dartPerm ^ k) d).back = (D.dartPerm ^ (-k)) d.back := by
  let b : Perm (Dart g) := Function.Involutive.toPerm Dart.back Dart.back_back
  have hc : b * D.dartPerm * b⁻¹ = D.dartPerm⁻¹ := Equiv.ext fun d => rfl
  rw [zpow_neg, ← inv_zpow, ← hc, conj_zpow]
  show _ = b ((D.dartPerm ^ k) (b.symm d.back))
  rw [show b.symm d.back = d from b.symm_apply_apply d]
  rfl

/-- No orbit contains a strand in both directions. -/
theorem zpow_ne_back (m : ℤ) (d : Dart g) : (D.dartPerm ^ m) d ≠ d.back := by
  intro h
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' m
  · have e := D.nextDart_zpow_back k d
    rw [← h, ← Perm.mul_apply, ← zpow_add, show -k + 2 * k = k by ring] at e
    have e0 := (congrArg (fun x : Dart g => x.2.1 0) e).symm.trans (Dart.back_apply _).1
    exact absurd (((D.dartPerm ^ k) d).2.1.injective e0) (by decide)
  · have e := D.nextDart_zpow_back (k + 1) d
    rw [← h, ← Perm.mul_apply, ← zpow_add, show -(k + 1) + (2 * k + 1) = k by ring] at e
    set d' := (D.dartPerm ^ k) d
    rw [add_comm, zpow_add, Perm.mul_apply, zpow_one] at e
    have e' : D.nextDart d' = d'.back := by
      have := congrArg Dart.back e
      rwa [Dart.back_back] at this
    have h1 : (D.partner (d'.1, d'.2.1 1)).1 = d'.1 := (congrArg Prod.fst e' :)
    refine D.partner_ne (d'.1, d'.2.1 1) (Prod.ext h1 ?_)
    rw [← D.gluing_apply, ← (D.nextDart_apply d').1, e', d'.back_apply.1]

/-- The passage to the following strand, counting the half turns. -/
def turnPerm : Perm (Dart g × ZMod 2) :=
  prodShear D.dartPerm fun d =>
    Equiv.addRight (if Perm.sign (D.gluing (d.1, d.2.1 1)) = 1 then 1 else 0)

theorem turnPerm_zpow_fst (m : ℤ) (x : Dart g × ZMod 2) :
    ((D.turnPerm ^ m) x).1 = (D.dartPerm ^ m) x.1 := by
  induction m using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    rw [add_comm, zpow_add, zpow_add, Perm.mul_apply, Perm.mul_apply, zpow_one, zpow_one, ← ih]
    rfl
  | pred k ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_add, Perm.mul_apply, Perm.mul_apply, ← ih]
    simp only [zpow_neg, zpow_one]
    rfl

theorem turnPerm_zpow_add (m : ℤ) (d : Dart g) (c : ZMod 2) :
    (D.turnPerm ^ m) (d, c) =
      (((D.turnPerm ^ m) (d, 0)).1, ((D.turnPerm ^ m) (d, 0)).2 + c) := by
  let T : Perm (Dart g × ZMod 2) := prodCongr (Equiv.refl _) (Equiv.addRight c)
  have h : Commute T D.turnPerm :=
    Equiv.ext fun x => Prod.ext rfl (by simp [T, turnPerm, add_right_comm])
  have e := Equiv.congr_fun (h.zpow_right m).eq (d, 0)
  simpa [T, Prod.map_def] using e.symm

end FundamentalShadowLink

end
