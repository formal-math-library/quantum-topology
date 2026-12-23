/-
Tests for the action of pure braids on a free group.
-/
import Canon.Braid.ArtinRepresentation.Sanity
import Canon.Published2.PureBraid.LoopAction

/-!
# Tests for `Published2.PureBraid.loopAction`

The action is conjugation in the braid group with one more strand, it sends every letter to a
conjugate of this letter, it is faithful, and it is Artin's representation after the homomorphism
of the braid group that inverts every generator. The full twist of two strands is computed and acts
by a map that is not the identity.
-/

namespace Published2.PureBraid.LoopActionSanity

open Braid

variable {n : ℕ}

/-- The action is conjugation in the braid group with one more strand, where the letter `x_k` is
the braid in which this strand makes a full twist round the strand `k`. -/
theorem lift_loopAction (p : ↥(PureBraidGroup n)) (x : FreeGroup (Fin n)) :
    FreeGroup.lift (fun k => PureBraidGroup.A k.castSucc (Fin.last n)) (loopAction n p x) =
      BraidGroup.inclSucc n p *
        FreeGroup.lift (fun k => PureBraidGroup.A k.castSucc (Fin.last n)) x *
          (BraidGroup.inclSucc n p)⁻¹ := by
  have h : FreeGroup.lift (fun k => PureBraidGroup.A k.castSucc (Fin.last n)) =
      Combing.freeToBraid n := FreeGroup.ext_hom _ _ fun k => by
    rw [FreeGroup.lift_apply_of, ← combing_symm_inl_of, combing_symm_inl]
  rw [h]
  exact (Combing.inclSucc_mul_freeToBraid p.1 x).symm

/-- Every letter goes to a conjugate of this letter. -/
theorem isConj_loopAction_of (p : ↥(PureBraidGroup n)) (k : Fin n) :
    IsConj (FreeGroup.of k) (loopAction n p (FreeGroup.of k)) := by
  obtain ⟨w, hw⟩ := pureArtin_conj p k
  exact isConj_iff.2 ⟨w, hw.symm⟩

/-- The action is faithful. -/
theorem loopAction_injective (n : ℕ) : Function.Injective (loopAction n) :=
  (BraidGroup.artin_injective n).comp Subtype.val_injective

/-- The full twist of two strands acts by `x₀ ↦ x₁⁻¹ x₀ x₁`. -/
theorem loopAction_two :
    loopAction 2 ⟨PureBraidGroup.A 0 1, PureBraidGroup.A_mem 0 1⟩ (FreeGroup.of 0) =
      (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 := by
  have h : (PureBraidGroup.A 0 1 : BraidGroup 2) = BraidGroup.σ 0 ^ 2 :=
    PureBraidGroup.A_adjacent (n := 2) 0
  change BraidGroup.artin 2 (PureBraidGroup.A 0 1) (FreeGroup.of 0) = _
  rw [h, map_pow, BraidGroup.artin_σ, sq, MulAut.mul_apply]
  change Combing.swapAut (0 : Fin 2) 1 (Combing.swapAut (0 : Fin 2) 1 (FreeGroup.of 0)) = _
  rw [Combing.swapAut_of zero_ne_one, Combing.swapFun_left, Combing.swapAut_of zero_ne_one,
    Combing.swapFun_right zero_ne_one]

/-- The action is Artin's representation of the braid group after the homomorphism that sends each
generator to its inverse. -/
theorem loopAction_eq_artinRepresentation (n : ℕ) :
    ∃ μ : BraidGroup n →* BraidGroup n, (∀ i, μ (BraidGroup.σ i) = (BraidGroup.σ i)⁻¹) ∧
      ∀ p : ↥(PureBraidGroup n), loopAction n p = artinRepresentation n (μ p) := by
  refine ⟨BraidGroup.lift (fun i => (BraidGroup.σ i)⁻¹) (fun i j h => ?_) (fun i j h => ?_),
    BraidGroup.lift_σ _ _ _, fun p => ?_⟩
  · rw [← mul_inv_rev, ← mul_inv_rev, BraidGroup.σ_comm h]
  · simp only [← mul_inv_rev, ← mul_assoc, BraidGroup.σ_braid h]
  · refine DFunLike.congr_fun (f := BraidGroup.artin n) (g := (artinRepresentation n).comp _)
      (BraidGroup.hom_ext fun i => ?_) p.1
    rw [MonoidHom.comp_apply, BraidGroup.lift_σ, map_inv,
      ArtinRepresentationSanity.artin_σ_eq_inv]

end Published2.PureBraid.LoopActionSanity
