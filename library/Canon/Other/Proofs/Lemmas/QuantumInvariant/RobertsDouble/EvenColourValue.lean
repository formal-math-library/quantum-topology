import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyJonesBracket
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RankOneBridge.Kirby
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RankOneBridge.Value
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.QuantumSixJ

/-!
# The even colours of quantum `sl₂` on a closed word

The coloured invariants of a closed ascending word on Weyl modules of even highest weight up to
the level, weighted by the dimensions of their colours, sum to the even Kirby bracket of the
closed-up diagram.

## Main results

* `Canon.RankOneBridge.sum_colorWeight_mul_eq_bracketEval_evenKirbyBracket`
-/

noncomputable section

open Finset

namespace Canon.RankOneBridge

open BraidGroup BraidWord CartanDatum LinkDiagram
open LusztigSpecialisation (WeylModule IsColouredInvariant)

/-- The bracket of the unknot with an even colour is the weight of that colour. -/
theorem bracketEval_unknotColourValue_even (s : ℂˣ) (i : ℕ) :
    bracketEval s (unknotColourValue (2 * i)) = colorWeight (s ^ 2) (2 * i) := by
  rw [bracketEval_unknotColourValue, colorWeight,
    show -(s : ℂ) ^ (2 : ℤ) - (s : ℂ) ^ (-2 : ℤ) =
      -(((s ^ 2 : ℂˣ) : ℂ) + (((s ^ 2)⁻¹ : ℂˣ) : ℂ)) by simp [zpow_neg, zpow_ofNat]; ring,
    chebyshevS_eval_neg_eq_qInt]

/-- The coloured invariants in even weights, weighted by dimensions, sum to the even Kirby bracket
of the closed-up word. -/
theorem sum_colorWeight_mul_eq_bracketEval_evenKirbyBracket {k : ℕ} (hk : Odd k) {J : Type}
    [Fintype J] [DecidableEq J] {n : ℕ} {w : BraidWord n} (hn : 0 < n)
    {hw : ∀ p, IsTouched w p} (hasc : IsAscending w) {component : Fin n → J}
    (hsurj : Function.Surjective component)
    (hiff : ∀ p q, component p = component q ↔ (toPerm (ofWord w)).SameCycle p q)
    {s ζ : ℂˣ} (hs : s ^ 2 = ζ) (x : (J → Fin (k / 2 + 1)) → ℂ)
    (hx : ∀ b, IsColouredInvariant (typeA 1) ζ s
      (fun j => WeylModule (typeA 1) ζ fun _ => 2 * (b j : ℕ)) (ofWord w) component (x b)) :
    ∑ b, (∏ j, colorWeight ζ (2 * (b j : ℕ))) * x b =
      bracketEval s (w.closureDiagram.evenKirbyBracket (k + 2)) := by
  classical
  obtain ⟨e, he⟩ := exists_componentEquiv hn (hw := hw) hsurj hiff
  have hk2 : k / 2 + 1 = (k + 2 - 1) / 2 := by
    obtain ⟨m, rfl⟩ := hk
    omega
  have hcol : ∀ p, component (toPerm (ofWord w) p) = component p := fun p =>
    (hiff _ _).2 (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))
  have hval : ∀ b : J → Fin (k / 2 + 1), x b =
      bracketEval s (w.closureDiagram.coloredBracket fun i => 2 * ((b (e i) : ℕ) : ℤ)) := by
    intro b
    have h := (isColouredInvariant_iff_eval_framedColoredJones (g := fun j => 2 * (b j : ℕ)) hs hn
      (hw := hw) hasc hcol (nC := fun i => 2 * (b (e i) : ℕ) + 1)
      (fun p => by simp [he]) (x b)).1 (hx b)
    rw [h, framedColoredJones]
    simp only [bracketEval, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      add_sub_cancel_right]
    rw [Finset.prod_eq_one fun i _ => ?_, map_one, one_mul]
    rw [Int.negOnePow_even _ ((even_two_mul _).mul_right _), Units.val_one]
  simp_rw [hval, evenKirbyBracket, map_sum, map_mul, map_prod, bracketEval_unknotColourValue_even,
    hs]
  refine Fintype.sum_equiv ((Equiv.arrowCongr e.symm (finCongr hk2))) _ _ fun b => ?_
  rw [← e.prod_comp]
  simp [Equiv.arrowCongr]

end Canon.RankOneBridge

end
