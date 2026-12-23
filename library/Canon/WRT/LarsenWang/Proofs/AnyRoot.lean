/-
The even Kirby bracket of a star of chains at every root of unity of order `2 r`.
-/
import Canon.Other.Proofs.Lemmas.Algebra.ComplexAutomorphism
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BracketEvalMap
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PairMirror
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.EvenBracket
import Canon.WRT.LarsenWang.Proofs.LevelBracket

/-!
# The even Kirby bracket of a star at every root of unity of order `2 r`

The value at the root of the level of `SU(2)` is carried by an automorphism of `ℂ` to every
primitive `2r`-th root of unity `A`, the bracket in even colours depending on `A ^ 4` alone.

## Main results

* `WRT.SO3Star.bracketEval_evenKirbyBracket`: the bracket at `A` is the sum of the character with
  the value `A²` at `1`.
* `WRT.SO3Star.norm_so3Eta`, `WRT.SO3Star.norm_bhmvKappa`: the moduli of the two constants.
-/

noncomputable section

open Canon Canon.CartanDatum
open scoped ComplexConjugate

namespace WRT.SO3Star

variable {r : ℕ} [Fact r.Prime] {A : ℂˣ}

/-- The square of a primitive `2r`-th root of unity is a primitive `r`-th root of unity. -/
theorem isPrimitiveRoot_sq (hA : IsPrimitiveRoot (A : ℂ) (2 * r)) :
    IsPrimitiveRoot ((A : ℂ) ^ 2) r :=
  hA.pow (Nat.mul_pos two_pos (Fact.out : r.Prime).pos) rfl

variable (h5 : 5 ≤ r) (hA : IsPrimitiveRoot (A : ℂ) (2 * r))

include h5 in
/-- **The bracket of a star in the even colours at every root.** -/
theorem bracketEval_evenKirbyBracket {L : SpatialFramedLink} {cs : List (List ℤ)}
    {e : Fin (seifertStrands cs 0) ≃ Fin L.numComponents} (hL : L.IsSeifertModel cs 0 e)
    {D : LinkDiagram} (hD : D.RepresentsFramed L) :
    bracketEval A (D.evenKirbyBracket r) = starSum (rootChar (isPrimitiveRoot_sq hA)) cs := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  have hk : Odd k := by
    rcases (Fact.out : (k + 2).Prime).eq_two_or_odd' with h | ⟨j, hj⟩
    · omega
    · exact ⟨j - 1, by omega⟩
  set z := suLevelRoot 2 k with hz
  obtain ⟨σ, hσ⟩ := exists_ringEquiv_apply_eq_of_isPrimitiveRoot (by omega : 0 < k + 2)
    (isPrimitiveRoot_neg_suLevelRoot_sq hk) (isPrimitiveRoot_sq hA)
  have h4 : A ^ 4 = Units.map (σ.toRingHom : ℂ →* ℂ) z ^ 4 := Units.ext <| by
    show (A : ℂ) ^ 4 = σ (z : ℂ) ^ 4
    rw [show (A : ℂ) ^ 4 = ((A : ℂ) ^ 2) ^ 2 by ring, ← hσ, ← map_pow, ← map_pow]
    exact congrArg σ (by ring)
  rw [D.bracketEval_evenKirbyBracket_congr _ h4, ← map_bracketEval σ.toRingHom,
    bracketEval_evenKirbyBracket_eq_starSum hk hL hD, map_starSum]
  congr 1
  refine DFunLike.ext _ _ fun x => ?_
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
  simp [MonoidHom.compAddChar, rootChar_intCast, hσ]

/-- The constant `η` has modulus `|s 1| / √r`. -/
theorem norm_so3Eta :
    ‖LinkDiagram.so3Eta r A‖ =
      ‖charSine (rootChar (isPrimitiveRoot_sq hA)) 1‖ / Real.sqrt r := by
  rw [LinkDiagram.so3Eta, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), charSine, show (1 : ZMod r) = ((1 : ℤ) : ZMod r) by
      norm_num, ← Int.cast_neg, rootChar_intCast, rootChar_intCast, zpow_one, zpow_neg_one]

omit [Fact r.Prime] in
include h5 hA in
/-- The constant `κ` has modulus one. -/
theorem norm_bhmvKappa : ‖LinkDiagram.bhmvKappa r A‖ = 1 := by
  have h := conj_bhmvKappa hA (by omega : 3 ≤ r)
  have h' := congrArg norm h
  rw [Complex.norm_conj, norm_inv] at h'
  have h0 : ‖LinkDiagram.bhmvKappa r A‖ ≠ 0 :=
    norm_ne_zero_iff.2 (LinkDiagram.bhmvKappa_ne_zero hA (by omega))
  have := norm_nonneg (LinkDiagram.bhmvKappa r A)
  field_simp at h'
  nlinarith

end WRT.SO3Star
