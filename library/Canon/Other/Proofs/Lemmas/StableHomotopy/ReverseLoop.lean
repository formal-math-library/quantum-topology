import Canon.Other.Proofs.Lemmas.StableHomotopy.CubeSymmetry
import Canon.Other.Proofs.Lemmas.StableHomotopy.Shift
import Canon.Other.Proofs.StableHomotopy.HomotopyGroup

/-!
# Reversal of loops on stable homotopy

Reversing the loops of a loop spectrum negates every class of its stable homotopy.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace Spectrum

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

variable {E : Spectrum} {k : ℤ}

/-- Reading classes of loops one degree up respects the sum. -/
theorem loopHomotopyEquiv_add (a b : E.loop.StableHomotopyGroup k) :
    E.loopHomotopyEquiv k (a + b) = E.loopHomotopyEquiv k a + E.loopHomotopyEquiv k b := by
  obtain ⟨-, n, m, h, f, g, rfl, rfl, -⟩ := exists_concatenation a b
  rw [mk_add_mk]
  refine Eq.trans ?_ (mk_add_mk (by push_cast at h ⊢; omega) (E.deloop f) (E.deloop g)).symm
  refine congrArg (fun l => StableHomotopyGroup.mk (⟨n, m + 1 + 1, by push_cast at h ⊢; omega, l⟩ :
    E.Representative (k + 1))) (GenLoop.ext _ _ fun y => ?_)
  have hi : ∀ v, Fin.init (Function.update y (0 : Fin (m + 1 + 1)) v) =
      Function.update (Fin.init y) 0 v := fun v => funext fun i => by
    by_cases hi : i = 0
    · subst hi
      simp [Fin.init]
    · simp [Fin.init, Function.update_of_ne hi,
        Function.update_of_ne (show i.castSucc ≠ (0 : Fin (m + 1 + 1)) from
          fun e => hi (Fin.castSucc_injective _ e))]
  show asPath (GenLoop.transAt 0 f g (Fin.init y)) (y (Fin.last (m + 1))) =
    GenLoop.transAt 0 (E.deloop f) (E.deloop g) y
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  rw [show Fin.init y 0 = y 0 from rfl]
  have hl : ∀ v, Function.update y (0 : Fin (m + 1 + 1)) v (Fin.last (m + 1)) =
      y (Fin.last (m + 1)) := fun v => Function.update_of_ne (show Fin.last (m + 1) ≠ (0 : Fin (m + 1 + 1)) by simp) v y
  split_ifs <;>
  · show _ = asPath _ _
    rw [hi, hl]

/-- Reversal of loops negates stable homotopy. -/
theorem stableHomotopyMap_reverse (c : E.loop.StableHomotopyGroup k) :
    stableHomotopyMap E.reverse k c = -c := by
  obtain ⟨N₀, hN⟩ := exists_rep_at c
  have h : ((((N₀ + (1 - k).toNat : ℕ) : ℤ) + k - 1).toNat + 1 : ℕ) =
      ((N₀ + (1 - k).toNat : ℕ) : ℤ) + k := by omega
  obtain ⟨f, rfl⟩ := hN _ _ h (Nat.le_add_right _ _)
  generalize (((N₀ + (1 - k).toNat : ℕ) : ℤ) + k - 1).toNat = m at h f ⊢
  generalize N₀ + (1 - k).toNat = n at h f ⊢
  rw [eq_neg_iff_add_eq_zero]
  apply (E.loopHomotopyEquiv k).injective
  have h0 : E.loopHomotopyEquiv k 0 = 0 :=
    (AddMonoidHom.mk' (E.loopHomotopyEquiv k) loopHomotopyEquiv_add).map_zero
  rw [loopHomotopyEquiv_add, h0]
  have h' : ((m + 2 : ℕ) : ℤ) = n + (k + 1) := by push_cast at h ⊢; omega
  have e₁ : E.loopHomotopyEquiv k (stableHomotopyMap E.reverse k (.mk ⟨n, m + 1, h, f⟩)) =
      stageClass h' ((Quotient.mk _ (E.deloop f) : HomotopyGroup.Pi (m + 2) (E.space n) (E.base n))⁻¹) := by
    refine Eq.trans ?_ (congrArg (stageClass h') (HomotopyGroup.inv_spec (i := 0)).symm)
    refine Eq.trans ?_ (Quot.sound (Step.homotopic h'
      ((homotopic_flipLoop (Fin.last (m + 1)) 0 (E.deloop f)).trans (homotopic_of_eq
        (GenLoop.ext (flipLoop 0 (E.deloop f)) (GenLoop.symmAt 0 (E.deloop f)) fun y => ?_)))))
    · refine congrArg (fun l => StableHomotopyGroup.mk (⟨n, m + 1 + 1, h', l⟩ :
        E.Representative (k + 1))) (GenLoop.ext _ _ fun y => ?_)
      have hi : Fin.init (Function.update y (Fin.last (m + 1)) (σ (y (Fin.last (m + 1))))) =
          Fin.init y := Fin.init_update_last _ _
      show asPath (f (Fin.init y)) (σ (y (Fin.last (m + 1)))) =
        asPath (f (Fin.init (Function.update y (Fin.last (m + 1)) _))) _
      rw [hi]
      exact congrArg _ (Function.update_self _ _ y).symm
    · show E.deloop f _ = E.deloop f _
      refine congrArg _ (funext fun i => ?_)
      by_cases hi : i = 0
      · subst hi; simp [flipCoord]
      · simp [flipCoord, hi]
  have e₂ : E.loopHomotopyEquiv k (.mk ⟨n, m + 1, h, f⟩) =
      stageClass h' (Quotient.mk _ (E.deloop f) : HomotopyGroup.Pi (m + 2) (E.space n) (E.base n)) := rfl
  rw [e₁, e₂]
  exact (stageClass_mul h' _ _).symm.trans
    ((congrArg (stageClass h') (inv_mul_cancel _)).trans (stageClass_one h'))

end Spectrum

end StableHomotopy

end Canon

end
