/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.ConnectionSubfactor
import Canon.Lemmas.TopologicalTheories.Subfactor.TwoDTwo.DualGraph
import Canon.Lemmas.TopologicalTheories.Subfactor.TwoDTwo.Objects
import Canon.Subfactor.SmallIndex.Proofs.ExistingModels
import Canon.Subfactor.SmallIndex.Proofs.TenOfParts

/-!
# The 2D2 subfactor

The biunitary connection on the 2D2 pair of graphs gives an irreducible subfactor of index
`3 + √5` with these principal and dual principal graphs. It has six classes of bimodules over `N`
and `N` and at most four over `M` and `M`, so it is not self-dual.

## Main statements

* `FarTopology.Subfactor.not_haveDual_self_twoDTwo`
* `FarTopology.Subfactor.exists_twoDTwo`
-/

open Subfactor SmallIndexSubfactors

universe u

namespace FarTopology.Subfactor

open TwoDTwo

/-- **An inclusion with the 2D2 pair of graphs is not self-dual.** -/
theorem not_haveDual_self_twoDTwo {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} (hΓ : N.IsPrincipalGraph M bigPointed)
    (hΓ' : N.IsDualPrincipalGraph M smallPointed) : ¬ HaveDualStandardInvariants N M N M := by
  obtain ⟨hN, hM, hNM, hfin, -⟩ := id hΓ
  obtain ⟨𝔄, _, _, _, _, G, hG⟩ := exists_standardInvariant hN hM hNM hfin
  refine not_haveDual_self hG (n := 1) (m := 6)
    (card_le_finrank_center_alg hG hΓ ![0, 1, 2, 3, 4, 5] (by decide) fun i => ?_)
    ((finrank_center_alg_one_le hG hΓ' 2 {0, 1, 2, 3} fun v hv => ?_).trans_lt (by decide))
  · obtain ⟨p, h0, hp, hl⟩ : ∃ p : Fin 5 → Fin 10, p 0 = bigPointed.base ∧
        (∀ j : Fin 4, bigPointed.adj (p j.succ) (p j.castSucc) ≠ 0) ∧
        p (Fin.last 4) = ![0, 1, 2, 3, 4, 5] i := by
      refine ⟨![![0, 6, 0, 6, 0], ![0, 6, 0, 6, 1], ![0, 6, 1, 7, 2], ![0, 6, 1, 7, 3],
        ![0, 6, 1, 8, 4], ![0, 6, 1, 8, 5]] i, ?_⟩
      fin_cases i <;> decide
    exact hl ▸ walkCount_ne_zero_of_path p h0 hp
  · fin_cases v
    all_goals first | exact absurd (by decide) hv | skip
    · exact ⟨1, odd_one, walkCount_ne_zero_of_path ![0, 4] rfl (by decide)⟩
    · exact ⟨3, by decide, walkCount_ne_zero_of_path ![0, 4, 1, 5] rfl (by decide)⟩
    · exact ⟨3, by decide, walkCount_ne_zero_of_path ![0, 4, 1, 6] rfl (by decide)⟩
    · exact ⟨5, by decide, walkCount_ne_zero_of_path ![0, 4, 1, 5, 2, 7] rfl (by decide)⟩

/-- **The 2D2 subfactor**: an irreducible inclusion of index `3 + √5` with the 2D2 pair of
graphs, not Temperley–Lieb–Jones and not self-dual. -/
theorem exists_twoDTwo :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (N M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧
        IsIrreducible N M ∧ VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (3 + √5) ∧
        ¬ IsTemperleyLiebJones N M ∧ N.IsPrincipalGraph M bigPointed ∧
        N.IsDualPrincipalGraph M smallPointed ∧ ¬ HaveDualStandardInvariants N M N M := by
  obtain ⟨H, _, _, _, N, R, hN, hR, hirr, hidx₀, hP, hD⟩ :=
    exists_subfactor_of_connection conn isConnected_bigGraph one_lt_modulus (0 : Fin 10)
      (by decide +kernel) bigPointed smallPointed
    (fun hEN hEl hEr n b bs hb hbs hNN hNT hTN hTT hZ K' hK' Φ _ _ _ _ _ hΦ em h1 => by
      obtain ⟨T, S, hT, hS, hrules, horth⟩ :=
        exists_rules Φ hK' hΦ em (by rw [h1]; exact one_ne_zero)
      exact ⟨isPrincipalGraph_bigPointed hEN hEl hEr b bs hb hbs hNN hNT hK' hrules hT hS horth,
        isDualPrincipalGraph_smallPointed hEN hEl hEr b bs hb hbs hTN hTT hZ hK' hrules hT hS
          horth⟩)
  have hidx : VonNeumannAlgebra.jonesIndex N R = ENNReal.ofReal (3 + √5) :=
    hidx₀.trans (congrArg ENNReal.ofReal dim_conn_mul_self)
  refine ⟨H, _, _, _, N, R, hN, hR, hirr, hidx,
    not_isTemperleyLiebJones_of_finite_principalGraph hP ?_, hP, hD,
    not_haveDual_self_twoDTwo hP hD⟩
  rw [hidx, show (4 : ENNReal) = ENNReal.ofReal 4 by rw [ENNReal.ofReal_ofNat]]
  exact ENNReal.ofReal_le_ofReal
    (by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5])

end FarTopology.Subfactor
