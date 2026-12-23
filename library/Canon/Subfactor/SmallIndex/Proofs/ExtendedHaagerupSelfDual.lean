import Canon.PrincipalGraph.IndexBelowFive
import Canon.Subfactor.SmallIndex.Proofs.ExistingModels

/-!
# The extended Haagerup pair is not self-dual

An inclusion with the extended Haagerup pair of graphs has at least eight classes of bimodules
over `N` and `N` in the tenth box, and at most six over `M` and `M` one step up; so it is not
self-dual.

## Main result

* `SmallIndexSubfactors.not_haveDual_self_extendedHaagerup`
-/

namespace SmallIndexSubfactors

open Subfactor

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- **An inclusion with the extended Haagerup pair of graphs is not self-dual.** The centre of
`A 0 10` has dimension at least eight and that of `A 1 11` at most six. -/
theorem not_haveDual_self_extendedHaagerup
    (hΓ : N.IsPrincipalGraph M PointedGraph.extendedHaagerup)
    (hΓ' : N.IsDualPrincipalGraph M PointedGraph.extendedHaagerupDual) :
    ¬ HaveDualStandardInvariants N M N M := by
  obtain ⟨hN, hM, hNM, hfin, -⟩ := id hΓ
  obtain ⟨𝔄, _, _, _, _, G, hG⟩ := exists_standardInvariant hN hM hNM hfin
  refine not_haveDual_self hG (n := 4) (m := 8)
    (card_le_finrank_center_alg hG hΓ ![0, 2, 4, 6, 8, 10, 11, 13] (by decide) fun i => ?_)
    ((finrank_center_alg_one_le hG hΓ' 5 {0, 2, 4, 6, 8, 9} fun v hv => ?_).trans_lt (by decide))
  · obtain ⟨p, h0, hp, hl⟩ : ∃ p : Fin 11 → Fin 14, p 0 = PointedGraph.extendedHaagerup.base ∧
        (∀ j : Fin 10, PointedGraph.extendedHaagerup.adj (p j.succ) (p j.castSucc) ≠ 0) ∧
        p (Fin.last 10) = ![0, 2, 4, 6, 8, 10, 11, 13] i := by
      refine ⟨![![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0], ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2],
        ![0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 4], ![0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 6],
        ![0, 1, 0, 1, 2, 3, 4, 5, 6, 7, 8], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],
        ![0, 1, 0, 1, 2, 3, 4, 5, 6, 7, 11], ![0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13]] i, ?_⟩
      fin_cases i <;> decide
    exact hl ▸ walkCount_ne_zero_of_path p h0 hp
  · fin_cases v
    all_goals first | exact absurd (by decide) hv | skip
    · exact ⟨1, odd_one, walkCount_ne_zero_of_path ![0, 1] rfl (by decide)⟩
    · exact ⟨3, by decide, walkCount_ne_zero_of_path ![0, 1, 2, 3] rfl (by decide)⟩
    · exact ⟨5, by decide, walkCount_ne_zero_of_path ![0, 1, 2, 3, 4, 5] rfl (by decide)⟩
    · exact ⟨7, by decide, walkCount_ne_zero_of_path ![0, 1, 2, 3, 4, 5, 6, 7] rfl (by decide)⟩
    · exact ⟨9, by decide,
        walkCount_ne_zero_of_path ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10] rfl (by decide)⟩
    · exact ⟨9, by decide,
        walkCount_ne_zero_of_path ![0, 1, 2, 3, 4, 5, 6, 7, 8, 11] rfl (by decide)⟩

end SmallIndexSubfactors
