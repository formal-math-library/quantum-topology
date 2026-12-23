import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.Geometry
import Canon.Other.Proofs.Lemmas.QuantumGroup.CharacterEvaluation
import Canon.Other.Proofs.Lemmas.QuantumGroup.HopfLinkTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ColourClasses
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.Root

/-!
# Coloured numbers at the root of a level factor through the alcove

At the root of a level a negligible module has weighted character sum zero at every weight of the
fundamental alcove plus `ρ`: the monodromy with the Weyl module of that weight traces to that sum
times a quantum dimension that is not zero. So the classes of Weyl modules reduce to those of the
alcove both in these sums and in each colour of a coloured number.

## Main results

* `Canon.LusztigSpecialisation.weightedCharacterSum_eq_zero_of_isNegligibleModule`
* `Canon.CartanDatum.IsNormalisedSimple.exists_alcoveReduction`
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct
open scoped TensorProduct

namespace Canon

namespace LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {k : Type} [Field k] [CharZero k] {ζ s : kˣ}

/-- The weighted character sum of a negligible module vanishes at `n + ρ` whenever the Weyl module
of weight `n` has non-zero quantum dimension. -/
theorem weightedCharacterSum_eq_zero_of_isNegligibleModule (hD : D.IsFiniteType)
    (hs : s ^ D.weightDenominator = ζ) {n : I → ℕ}
    (hn : LinearMap.trace k (WeylModule D ζ n)
      (Algebra.lsmul k k (WeylModule D ζ n) (pivotalElement D ζ)) ≠ 0)
    {X : FinDimModule k (LusztigSpecialisation D ζ)} (hX : IsTypeOne D ζ X)
    (hneg : IsNegligibleModule (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD) X) :
    weightedCharacterSum D ζ X s ((fun i => (n i : ℤ)) + D.weylVector) = 0 := by
  obtain ⟨word, hw⟩ := hD.exists_isLongestWord
  let V := weylFinDimModule D ζ hD n
  have hV : IsTypeOne D ζ V := isTypeOne_weylModule D ζ n
  let f := (rMatrixModuleIso (s := s) hD hw hV hX hs).hom ≫
    (rMatrixModuleIso (s := s) hD hw hX hV hs).hom
  set M := ((TensorProduct.comm k X V).toLinearMap ∘ₗ rMatrixOperator word s hX hV ∘ₗ
    (TensorProduct.comm k V X).toLinearMap ∘ₗ rMatrixOperator word s hV hX :
      Module.End k (V ⊗[k] X))
  have hf : (f.hom.hom.hom : V ⊗[k] X →ₗ[k] V ⊗[k] X) = M := LinearMap.comp_assoc _ _ _
  obtain ⟨v, hv, hgen, htop⟩ := exists_generator_of_equiv_weylModule hD
    (LinearEquiv.refl (LusztigSpecialisation D ζ) V)
  have h := trace_monodromy_eq hD (isRMatrixAction_rMatrixOperator hD hw hV hX hs)
    (isRMatrixAction_rMatrixOperator hD hw hX hV hs) (fun a => by
      show Commute M _
      rw [← hf]
      exact f.comm a) hv hgen htop
  have h0 := isNegligibleModule_tensor_left hD hw hs hneg hX hV
    { toFun := f.hom.hom.hom, map_add' := map_add _, map_smul' := FinDimModule.comm_apply f }
  refine (mul_eq_zero.1 (Eq.trans ?_ h0)).resolve_right hn
  refine h.symm.trans (congrArg (LinearMap.trace k (V ⊗[k] X)) ?_)
  exact congrArg₂ (fun p q => p ∘ₗ q)
    (TensorProduct.ext' fun x y => (tmul_smul_pivotal hD x y).symm) hf.symm

end LusztigSpecialisation

open LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {ℓ : ℕ}

/-- **At the root of a level the coloured numbers factor through the alcove.** One matrix reduces
the values of the Weyl characters at the weights of the fundamental alcove, and the numbers of
coloured closed braids, to the colours of the alcove, colour by colour. -/
theorem CartanDatum.IsNormalisedSimple.exists_alcoveReduction
    (hD : D.IsNormalisedSimple) (hℓd : D.lacingNumber ∣ ℓ)
    (hℓ : D.lacingNumber * D.dualCoxeterNumber ≤ ℓ)
    [Fintype {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}] :
    ∃ a : (I → ℕ) → {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} → ℂ,
      (∀ w, ∀ b : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ},
        D.levelCharacter ℓ w b.1 = ∑ n, a w n * D.levelCharacter ℓ n.1 b.1) ∧
      ∀ (m : ℕ) (J : Type) [Fintype J] [DecidableEq J] (β : BraidGroup m) (f : Fin m → J)
        (g : J → I → ℕ)
        (value : (J → {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}) → ℂ) (x : ℂ),
        Function.Surjective f →
        (∀ p q, f p = f q ↔ (BraidGroup.toPerm β).SameCycle p q) →
        IsColouredInvariant D (D.quantumParameter (D.kirbyLevelRoot ℓ))
          (D.rMatrixRoot (D.kirbyLevelRoot ℓ))
          (fun j => WeylModule D (D.quantumParameter (D.kirbyLevelRoot ℓ)) (g j)) β f x →
        (∀ h, IsColouredInvariant D (D.quantumParameter (D.kirbyLevelRoot ℓ))
          (D.rMatrixRoot (D.kirbyLevelRoot ℓ))
          (fun j => WeylModule D (D.quantumParameter (D.kirbyLevelRoot ℓ)) (h j).1) β f (value h)) →
        x = ∑ h, (∏ j, a (g j) (h j)) * value h := by
  have hfin := hD.1.1
  have hℓ0 : ℓ ≠ 0 :=
    (lt_of_lt_of_le (Nat.mul_pos hfin.lacingNumber_mem.1 (Nat.succ_pos _)) hℓ).ne'
  have hord : orderOf (D.quantumParameter (D.kirbyLevelRoot ℓ) ^ 2) = ℓ := by
    rw [CartanDatum.quantumParameter, ← pow_mul, mul_comm,
      CartanDatum.orderOf_kirbyLevelRoot_pow hfin.connectionIndex_pos.ne' hℓ0]
  obtain ⟨a, ha⟩ := exists_alcoveCoefficients hD hord (fun h => absurd hℓd h) fun _ => hℓ
  have hs := hfin.rMatrixRoot_pow (D.kirbyLevelRoot ℓ)
  refine ⟨a, fun w b => ?_, fun m J _ _ β f g value x hsurj hf hx hvalue =>
    hx.eq_sum_prod_of_classes hfin Subtype.val a ha hsurj hf hvalue⟩
  exact ha (fun X => weightedCharacterSum D _ X (D.rMatrixRoot (D.kirbyLevelRoot ℓ))
      ((fun i => (b.1 i : ℤ)) + D.weylVector))
    (fun A B C f g hB hf hg hfg => by
      simp only [weightedCharacterSum_eq_characterEval, formalCharacter_of_exact hB hf hg hfg,
        map_add])
    (fun X hX hneg => weightedCharacterSum_eq_zero_of_isNegligibleModule hfin hs
      (trace_pivotalElement_weylModule_ne_zero hD.1 hD.symmetriserGcd_eq_one
        (by rw [hord]; exact b.2)) hX hneg) w

end Canon

end
