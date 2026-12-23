import Canon.Other.Proofs.Lemmas.QuantumInvariant.Handle.Moves
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ChordEigenvector
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HandleTorus

/-!
# The word of twists in the handles has infinite order at large levels

The torus of the first handle of the standard surface of genus at least two carries a common
eigenvector of the colours `r - 5` and `(r - 5) / 2`, so at large odd `r` every power of the word
of twists in the handles moves an operator that avoids marked points on the far side.

## Main results

* `Canon.QuantumRep.exists_forall_handleWord_moves`
-/

noncomputable section

open scoped Manifold ContDiff
open Function Set

namespace Canon.QuantumRep

open TwistMonodromy HandlebodyProfile RegularFunction StandardSurface Skein.Torus

variable {g : ℕ}

/-- In genus at least two and at large odd `r` every power of the word of twists in the handles
moves an operator that avoids marked points with second coordinate at least two. -/
theorem exists_forall_handleWord_moves (hg : 2 ≤ g) (k : ℕ → ℤ) (hk : 0 < k 0) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, Odd r → ∀ A : ℂˣ, IsPrimitiveRoot A (2 * r) →
      ∀ (P : Finset (Surface g)), (∀ q ∈ P, 2 ≤ incl q 1) →
      ∀ f : markedDiffeomorphismGroup (StandardCollar.orientation g) (∅ : Set (Surface g)),
        ⇑(f : Surface g ≃ₜ Surface g) = handleWord g k g → ∀ N : ℕ, 0 < N →
        ∃ x ∈ range (fillOperator (StandardCollar.orientation g) ℂ A (P := P)),
          (quantumRepresentation (StandardCollar.orientation g) ℂ A
            (MappingClassGroup.mk _ ∅ f) ^ N) x ≠ x := by
  have hg0 : 0 < g := by omega
  obtain ⟨r₀, h₀⟩ := exists_forall_moves_of_embedding hg0 k hk
  refine ⟨max r₀ 9, fun r hr hodd A hA P hP f hf N hN => ?_⟩
  have hr9 : 9 ≤ r := le_of_max_le_right hr
  have h4 : (A : ℂ) ^ 4 ≠ 1 := fun h => by
    have := Nat.le_of_dvd (by norm_num)
      (hA.dvd_of_pow_eq_one 4 (Units.ext (by simpa using h)))
    omega
  have hd := sub_inv_sq_ne_zero h4
  have hroot : (-A) ^ r = 1 := by
    rcases hA.pow (by omega) (show 2 * r = r * 2 by ring) with ⟨h1, -⟩
    have hsq : ((A : ℂ) ^ r) ^ 2 = 1 := by simpa using congrArg Units.val h1
    rcases sq_eq_one_iff.1 hsq with h | h
    · exact absurd (hA.dvd_of_pow_eq_one r (Units.ext (by simpa using h))) fun hdvd => by
        have := Nat.le_of_dvd (by omega) hdvd
        omega
    · exact Units.ext (by rw [hodd.neg_pow]; simp [h])
  obtain ⟨v, hv, hμ, hlam⟩ := BHMVPlanar.exists_chordEigenvector (A := A) hg hr9 hodd
    (IsPrimitiveRoot.coe_units_iff.2 hA)
  rw [inv_pow] at hμ
  rw [← Units.val_inv_eq_inv_val] at hlam
  obtain ⟨e, he, hei, heo, hrange, hfix, hbd, htu⟩ :=
    exists_handleTorus (R := ℂ) A (g := g) hg0
  have hother : ∀ j (hj : j < g), j ≠ 0 → ∀ n, ∀ z, handleTwists g hj n (e z) = e z :=
    fun j hj hj0 n z => by
    simp only [handleTwists, Diffeomorph.coe_trans, comp_apply]
    rw [(hfix j hj (Nat.pos_of_ne_zero hj0) (-n) z).2, (hfix j hj (Nat.pos_of_ne_zero hj0) n z).1]
  have hμ' := hbd r hodd hroot (isUnit_iff_ne_zero.2 hd)
  rw [← hμ'] at hμ
  have hbr : torusBracket A (SkeinAlgebra.inducedMap ℂ A he hei heo (puncturedClass A x₁))
      (SkeinAlgebra.inducedMap ℂ A he hei heo (puncturedClass A x₂)) =
      SkeinAlgebra.inducedMap ℂ A he hei heo (puncturedClass A x₃) := by
    rw [← map_torusBracket, torusBracket_puncturedClass hd]
  refine h₀ r (le_of_max_le_left hr) hodd A hA e he hei heo (fun z => (hrange z).2) hother _ rfl
    ?_ v hv hμ ?_ P hP f hf N hN
  · rcases htu with ⟨h1, h2, h3, h4, -⟩ | ⟨h1, h2, h3, h4, -⟩
    · exact .inl fun h h' => ⟨Prod.ext h1 (h2.trans hbr.symm), Prod.ext (h3.trans hbr.symm) h4⟩
    · exact .inr fun h h' => ⟨Prod.ext (h2.trans hbr.symm) h1, Prod.ext h4 (h3.trans hbr.symm)⟩
  · rcases htu with ⟨-, -, -, -, h5⟩ | ⟨-, -, -, -, h5⟩
    · exact .inr ((congrArg (fun x => bhmvRepresentation ℂ A _ x v) h5).trans hlam)
    · exact .inl ((congrArg (fun x => bhmvRepresentation ℂ A _ x v) h5).trans hlam)

end Canon.QuantumRep

end
