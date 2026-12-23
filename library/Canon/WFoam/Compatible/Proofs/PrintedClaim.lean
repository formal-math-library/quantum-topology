/-
The printed claim on compatible expansions of w-foams, as we read and formalise it, fails in Lean.
-/
import Canon.Lemmas.FurtherProofs.Refutations.CompatibleFoamExpansions
import Canon.WFoam.Compatible.Statements

/-!
# Compatible expansions of w-foams: the claim, as we read and formalise it, fails in Lean

Theorem 4.27 of Bar-Natan and Dancso says which expansions of the orientable w-foams are compatible
with an expansion of the knotted trivalent graphs, in terms of the bijection of their Theorem 4.23
between the expansions and the solutions of the Kashiwara–Vergne problem.

**The witness.** There is no such bijection: a solution whose Duflo function is not even is attached
to no expansion that commutes with all the operations
(`WFoamB.expansions_wTFo_equiv_solutions_refuted`). For the operations that the proof of Theorem
4.23 uses, and solutions normalised in degree one, the theorem is true:
`FurtherProofs.exists_compatible_expansion_normalised`.

## Main results

* `WFoamB.exists_compatible_expansion_refuted`: **Theorem 4.27, as we read and formalise it, fails in Lean.**
-/

universe u

namespace WFoamB

/-- **The bijection that the claim uses, as we formalise it, fails in Lean.** This is the
negation of `WFoamB.exists_compatible_expansion`.

Route: the solution without an expansion (`FurtherProofs.exists_isSolution_forall_not_attached`).
-/
theorem exists_compatible_expansion_refuted :
    ¬ ∀ (K : Type u) [Field K] [CharZero K],
      ∃ e : {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m //
            IsHomomorphicExpansionO K Z ∧ (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧
              ArrowSpace.IsVSmall K true Z} ≃
          {p : KV.tder K 2 × PowerSeries K // KV.IsSolutionPair p.1 p.2},
        (∀ Z, IsExpansionAut K true Z.1 (e Z).1.1) ∧
          ∀ Zu : ∀ α : sKTGSig.1, sKTG.Obj α → (Au K).Obj α, IsHomomorphicExpansionU K Zu →
            ∀ Φ : KV.Ass K (Fin 3), IsHorizontalChordAssociator Φ →
              IsHorizontalSeries K
                (Zu (Sigma.fst (α := sKTGSig.1) (β := sKTG.Obj) sKTG.rightAssociator)
                  (Sigma.snd (α := sKTGSig.1) (β := sKTG.Obj) sKTG.rightAssociator)) Φ →
                IsNooseValue K Zu →
                  (∃ Zw : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
                      IsHomomorphicExpansionO K Zw ∧ IsSquareCompatible K Zu Zw) ∧
                    ∀ Z, IsSquareCompatible K Zu Z.1 ↔
                      IsTwistSolution (e Z).1.1 ∧ IsAssociatorSolution Φ (e Z).1.1 :=
  FurtherProofs.not_exists_compatible_expansion

end WFoamB

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
