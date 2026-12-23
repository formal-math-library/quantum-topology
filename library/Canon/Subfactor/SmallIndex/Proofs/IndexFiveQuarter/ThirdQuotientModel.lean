/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.ConnectionSubfactor
import Canon.Lemmas.TopologicalTheories.Subfactor.ThirdQuotient.DualGraph
import Canon.Lemmas.TopologicalTheories.Subfactor.ThirdQuotient.Objects
import Canon.Subfactor.SmallIndex.Proofs.ExistingModels
import Canon.Subfactor.SmallIndex.Proofs.TenOfParts

/-!
# The third quotient of `A₃ * A₄`

A golden connection of the larger 2D2 graph followed by the folding by the exchange of its arms
gives an irreducible subfactor of index `3 + √5` whose principal graph has eighteen vertices and
whose dual principal graph has twelve. It has twelve classes of bimodules over `N` and `N` and at
most six over `M` and `M`, so it is not self-dual.

## Main statements

* `FarTopology.Subfactor.not_haveDual_self_thirdQuotient`
* `FarTopology.Subfactor.exists_thirdQuotient`
-/

open Subfactor SmallIndexSubfactors

universe u

namespace FarTopology.Subfactor

open ThirdQuotient

/-- **An inclusion with the pair of graphs of the third quotient is not self-dual.** -/
theorem not_haveDual_self_thirdQuotient {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} (hΓ : N.IsPrincipalGraph M principalPointed)
    (hΓ' : N.IsDualPrincipalGraph M dualPointed) : ¬ HaveDualStandardInvariants N M N M := by
  obtain ⟨hN, hM, hNM, hfin, -⟩ := id hΓ
  obtain ⟨𝔄, _, _, _, _, G, hG⟩ := exists_standardInvariant hN hM hNM hfin
  refine not_haveDual_self hG (n := 2) (m := 7)
    (card_le_finrank_center_alg hG hΓ ![0, 2, 9, 11, 8, 1, 4] (by decide) fun i => ?_)
    ((finrank_center_alg_one_le hG hΓ' 3 {0, 1, 2, 3, 4, 5} fun v hv => ?_).trans_lt (by decide))
  · obtain ⟨p, h0, hp, hl⟩ : ∃ p : Fin 7 → Fin 18, p 0 = principalPointed.base ∧
        (∀ j : Fin 6, principalPointed.adj (p j.succ) (p j.castSucc) ≠ 0) ∧
        p (Fin.last 6) = ![0, 2, 9, 11, 8, 1, 4] i := by
      refine ⟨![![0, 14, 0, 14, 0, 14, 0], ![0, 14, 0, 14, 0, 14, 2], ![0, 14, 0, 14, 0, 14, 9],
        ![0, 14, 0, 14, 2, 12, 11], ![0, 14, 0, 14, 9, 15, 8], ![0, 14, 0, 14, 9, 15, 1],
        ![0, 14, 2, 12, 11, 17, 4]] i, ?_⟩
      fin_cases i <;> decide
    exact hl ▸ walkCount_ne_zero_of_path p h0 hp
  · fin_cases v
    all_goals first | exact absurd (by decide) hv | skip
    · exact ⟨1, odd_one, walkCount_ne_zero_of_path ![0, 6] rfl (by decide)⟩
    · exact ⟨3, by decide, walkCount_ne_zero_of_path ![0, 6, 4, 7] rfl (by decide)⟩
    · exact ⟨3, by decide, walkCount_ne_zero_of_path ![0, 6, 4, 8] rfl (by decide)⟩
    · exact ⟨5, by decide, walkCount_ne_zero_of_path ![0, 6, 4, 8, 5, 9] rfl (by decide)⟩
    · exact ⟨5, by decide, walkCount_ne_zero_of_path ![0, 6, 4, 8, 5, 10] rfl (by decide)⟩
    · exact ⟨7, by decide,
        walkCount_ne_zero_of_path ![0, 6, 4, 8, 5, 9, 2, 11] rfl (by decide)⟩

/-- The square of the dimension of the connection of the third quotient is `3 + √5`. -/
theorem dim_crossedConn_mul_self : crossedConn.dim * crossedConn.dim = 3 + Real.sqrt 5 := by
  change TwoDTwo.value ⟨0, 0, 1, 0⟩ * Real.sqrt 2 * (TwoDTwo.value ⟨0, 0, 1, 0⟩ * Real.sqrt 2) =
    3 + Real.sqrt 5
  rw [TwoDTwo.value_golden, mul_mul_mul_comm, Real.mul_self_sqrt two_pos.le, ← sq,
    Real.goldenRatio_sq, Real.goldenRatio]
  ring

/-- **The third quotient of `A₃ * A₄`**: an irreducible inclusion of index `3 + √5` with graphs of
eighteen and twelve vertices, not Temperley–Lieb–Jones and not self-dual. -/
theorem exists_thirdQuotient :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (N M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧
        IsIrreducible N M ∧ VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (3 + √5) ∧
        ¬ IsTemperleyLiebJones N M ∧ N.IsPrincipalGraph M principalPointed ∧
        N.IsDualPrincipalGraph M dualPointed ∧ ¬ HaveDualStandardInvariants N M N M := by
  obtain ⟨H, _, _, _, N, R, hN, hR, hirr, hidx₀, hP, hD⟩ :=
    exists_subfactor_of_connection crossedConn TwoDTwo.isConnected_bigGraph TwoDTwo.one_lt_modulus
      (0 : Fin 10) (by decide +kernel) principalPointed dualPointed
    (fun hEN hEl hEr n b bs hb hbs hNN hNT hTN hTT hZ K' hK' Φ _ _ _ _ _ hΦ em _ => by
      obtain ⟨T, S, E, hT, hS, hE, hrules, horth⟩ := exists_rules Φ hK' hΦ em
      exact ⟨isPrincipalGraph_principalPointed hEN hEl hEr b bs hb hbs hNN hNT hK' hrules hT hS
          hE horth,
        isDualPrincipalGraph_dualPointed hEN hEl hEr b bs hb hbs hTN hTT hZ hK' hrules hT hS hE
          horth⟩)
  have hidx : VonNeumannAlgebra.jonesIndex N R = ENNReal.ofReal (3 + √5) :=
    hidx₀.trans (congrArg ENNReal.ofReal dim_crossedConn_mul_self)
  refine ⟨H, _, _, _, N, R, hN, hR, hirr, hidx,
    not_isTemperleyLiebJones_of_finite_principalGraph hP ?_, hP, hD,
    not_haveDual_self_thirdQuotient hP hD⟩
  rw [hidx, show (4 : ENNReal) = ENNReal.ofReal 4 by rw [ENNReal.ofReal_ofNat]]
  exact ENNReal.ofReal_le_ofReal
    (by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5])

end FarTopology.Subfactor
