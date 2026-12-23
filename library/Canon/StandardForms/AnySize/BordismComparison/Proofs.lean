import Canon.Bordism.Higher.FieldTheory.Proofs
import Canon.Lemmas.StandardForms.AnySize.BraidedFamily
import Canon.Lemmas.StandardForms.AnySize.LiftedHoCat
import Canon.StandardForms.AnySize.BordismComparison.Statements

/-!
# A fully extended field theory restricts to an ordinary one, targets of any size: proof

The bordism categories and the functors between their homotopy categories are those of the theorem
for small targets. A looped field theory with values in any universe gives functors of homotopy
categories that commute with the maps of Segal's category `Γ`, and such a family is symmetric
monoidal.

## Main results

* `StandardForms.AnySize.bordism_comparison_braided_proved`: the theorem.
-/

universe w

open CategoryTheory CobordismLurie HigherBord HigherCat Opposite Simplicial

namespace StandardForms.AnySize

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **A fully extended field theory restricts to an ordinary one, for targets of any size.**

Route: follows Calaque and Scheimbauer, Remark 10.2 with Corollary 7.7 and Section 8.3. What
concerns the bordisms alone, their two bordism categories, the equivalence `E` and the comparison
`G`, is `HigherBord.exists_isBordismComparison_braided_proved`, whose account names the lemmas.
Looping a symmetric monoidal Segal space and the structure on its homotopy category:
`HigherCat.IsSymmetricMonoidal.loopGamma` and `HigherCat.hoSymmMonoidal_nonempty_comparisons`. A
looped field theory is symmetric monoidal on homotopy categories: `nonempty_braided_of_natural`.
Departure: the source says nothing of the size of the target; the bordisms are small and are lifted
to its universe, and the functors induced by the looped theory commute with the maps of `Γ`
(`map_comp_liftedHoCatMap_app`). -/
theorem bordism_comparison_braided_proved (k : ℕ) :
    Nonempty (BordGamma (1 + k) (1 + 0)) ∧ Nonempty (BordGamma (1 + k) (1 + k)) ∧
    ∀ (A : BordGamma (1 + k) (1 + 0)) (a : (A.obj.obj (0 : ℕ)).Obj)
      (ha : ((A.incl.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
        (PBordGamma.empty (1 + k) (1 + 0) 0) = a)
      (B : BordGamma (1 + k) (1 + k)) (b : (B.obj.obj (0 : ℕ)).Obj)
      (hb : ((B.incl.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
        (PBordGamma.empty (1 + k) (1 + k) 0) = b),
      IsSymmetricMonoidal (loopGamma 0 A.obj a) ∧
      (∃ (_ : MonoidalCategory (hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ))))
          (_ : SymmetricCategory (hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)))),
        Nonempty (InducedComparisons (loopGamma 0 A.obj a))) ∧
      IsSymmetricMonoidal (loopGamma k B.obj b) ∧
      (∃ (_ : MonoidalCategory (hoCat ((loopGamma k B.obj b).obj (1 : ℕ))))
          (_ : SymmetricCategory (hoCat ((loopGamma k B.obj b).obj (1 : ℕ)))),
        Nonempty (InducedComparisons (loopGamma k B.obj b))) ∧
      ∃ (E : Unoriented.BordismB.ClosedManifold k ⥤ hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)))
        (G : hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)) ⥤
          hoCat ((loopGamma k B.obj b).obj (1 : ℕ))),
        IsBordismEquivalence A ha E ∧ E.IsEquivalence ∧
        IsBordismComparison A ha B hb E G ∧
        (∀ [MonoidalCategory (hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)))]
            [SymmetricCategory (hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)))],
          Nonempty (InducedComparisons (loopGamma 0 A.obj a)) →
            Nonempty E.Braided ∧
            ∀ [MonoidalCategory (hoCat ((loopGamma k B.obj b).obj (1 : ℕ)))]
                [SymmetricCategory (hoCat ((loopGamma k B.obj b).obj (1 : ℕ)))],
              Nonempty (InducedComparisons (loopGamma k B.obj b)) → Nonempty G.Braided) ∧
        ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + k)), IsSymmetricMonoidal C →
          (∀ m : SegalGamma, IsCompleteNFoldSegal (C.obj m)) →
          ∀ (Z : liftGamma.{w} B.obj ⟶ C) (c : (C.obj (0 : ℕ)).Obj)
            (hc : ((Z.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) (ULift.up b) = c),
            IsSymmetricMonoidal (loopGamma k C c) ∧
            (∃ (_ : MonoidalCategory (hoCat ((loopGamma k C c).obj (1 : ℕ))))
                (_ : SymmetricCategory (hoCat ((loopGamma k C c).obj (1 : ℕ)))),
              Nonempty (InducedComparisons (loopGamma k C c))) ∧
            ∀ [MonoidalCategory (hoCat ((loopGamma k C c).obj (1 : ℕ)))]
                [SymmetricCategory (hoCat ((loopGamma k C c).obj (1 : ℕ)))],
              Nonempty (InducedComparisons (loopGamma k C c)) →
                Nonempty (E ⋙ G ⋙
                  liftedHoCatMap ((liftedLoopGammaMap k Z hc).app (1 : ℕ))).Braided := by
  obtain ⟨hA₀, hB₀, h⟩ := exists_isBordismComparison_braided_proved k
  refine ⟨hA₀, hB₀, fun A a ha B b hb => ?_⟩
  obtain ⟨hA, eA, hB, eB, E, G, hE, hEe, hG, hs, -⟩ := h A a ha B b hb
  refine ⟨hA, eA, hB, eB, E, G, hE, hEe, hG, hs, fun C hC _ Z c hc => ?_⟩
  have hC' := hC.loopGamma (k := k) c
  refine ⟨hC', ⟨(hoSymmMonoidal hC').1, (hoSymmMonoidal hC').2,
    hoSymmMonoidal_nonempty_comparisons hC'⟩, fun hsC => ?_⟩
  obtain ⟨_, _, hsA⟩ := eA
  obtain ⟨_, _, hsB⟩ := eB
  obtain ⟨bE⟩ := (hs hsA).1
  obtain ⟨bG⟩ := (hs hsA).2 hsB
  obtain ⟨bZ⟩ := nonempty_braided_of_natural hsB (fun m => hB.isEquivalence_hoSegalFunctor m) hsC
    (fun m => liftedHoCatMap ((liftedLoopGammaMap k Z hc).app m))
    fun f => map_comp_liftedHoCatMap_app (liftedLoopGammaMap k Z hc) f
  exact ⟨inferInstance⟩

end StandardForms.AnySize
