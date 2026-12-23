import Canon.PrincipalGraph.AsaedaHaagerup
import Canon.PrincipalGraph.Haagerup
import Canon.Subfactor.DualPrincipalGraph
import Canon.Subfactor.PrincipalGraph.Proofs.AsaedaHaagerup
import Canon.Subfactor.SmallIndex.Proofs.BimoduleCentres
import Canon.Subfactor.SmallIndex.Proofs.TemperleyLiebJones

/-!
# The Haagerup and Asaeda–Haagerup subfactors among the ten

The models of the Haagerup and of the Asaeda–Haagerup subfactor are irreducible, hence extremal,
and they are not self-dual: the principal graph has more `N`-`N` vertices than the dual graph has
`M`-`M` vertices, and the centres of the boxes count them.

## Main results

* `SmallIndexSubfactors.isIrreducible_of_walkCount_two`: one closed walk of length two at the
  base of the principal graph gives irreducibility.
* `SmallIndexSubfactors.not_haveDual_self_haagerup`,
  `SmallIndexSubfactors.not_haveDual_self_asaedaHaagerup`: neither pair of graphs is self-dual.
* `SmallIndexSubfactors.exists_haagerup_extremal_not_selfDual`,
  `SmallIndexSubfactors.exists_asaedaHaagerup_extremal_not_selfDual`: the two models as parts of
  the classification in index `(4, 5)`.
-/

open VonNeumannAlgebra (jonesIndex)

namespace SmallIndexSubfactors

open Subfactor

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- An inclusion is irreducible if its principal graph has one closed walk of length two at the
base. -/
theorem isIrreducible_of_walkCount_two {V : Type v} {Γ : PointedGraph V}
    (hΓ : N.IsPrincipalGraph M Γ) (h : Γ.walkCount 2 Γ.base = 1) : IsIrreducible N M := by
  obtain ⟨hN, hM, hNM, hfin, -⟩ := id hΓ
  obtain ⟨𝔄, i₁, i₂, i₃, i₄, G, hG⟩ := exists_standardInvariant hN hM hNM hfin
  have := G.alg_finite 0 1
  have h1 : Module.finrank ℂ (G.alg 0 1).toSubalgebra = 1 :=
    (finrank_alg_eq_walkCount hG hΓ 1).trans h
  exact (isIrreducible_iff hG).2
    (StarSubalgebra.toSubalgebra_injective (Subalgebra.eq_bot_of_finrank_one h1))

/-- The closed walk of length two at the base of the first Haagerup graph. -/
theorem walkCount_two_haagerup :
    PointedGraph.haagerup.walkCount 2 PointedGraph.haagerup.base = 1 := by
  rw [PointedGraph.walkCount_succ, finsum_eq_sum_of_fintype]
  simp only [PointedGraph.walkCount_one]
  decide

/-- The closed walk of length two at the base of the first Asaeda–Haagerup graph. -/
theorem walkCount_two_asaedaHaagerup :
    PointedGraph.asaedaHaagerup.walkCount 2 PointedGraph.asaedaHaagerup.base = 1 := by
  rw [PointedGraph.walkCount_succ, finsum_eq_sum_of_fintype]
  simp only [PointedGraph.walkCount_one]
  decide

/-- A centre of an even box that differs from that of the box one step up excludes self-duality. -/
theorem not_haveDual_self {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    {G : CommutingSquareLattice 𝔄} (hG : IsStandardInvariant N M G) {n m : ℕ}
    (hlow : m ≤ Module.finrank ℂ (Subalgebra.center ℂ (G.alg 0 (2 * (n + 1)))))
    (hup : Module.finrank ℂ (Subalgebra.center ℂ (G.alg 1 (1 + 2 * (n + 1)))) < m) :
    ¬ HaveDualStandardInvariants N M N M := fun h => by
  refine not_haveIsomorphic_dual_of_finrank_center_ne hG h (i := 0) (j := 2 * (n + 1)) ?_ ?_
  · rw [Nat.zero_add, Nat.add_comm (2 * (n + 1)) 1]
    exact ne_of_gt (hup.trans_le hlow)
  · obtain ⟨hN, hM, hNM, hfin⟩ := isIIOneFactor_of_standardInvariant hG
    exact haveIsomorphic_refl hN hM hNM hfin

/-- **An inclusion with the Haagerup pair of graphs is not self-dual.** The centre of `A 0 6` has
dimension at least six and that of `A 1 7` at most four. -/
theorem not_haveDual_self_haagerup (hΓ : N.IsPrincipalGraph M PointedGraph.haagerup)
    (hΓ' : N.IsDualPrincipalGraph M PointedGraph.haagerupDual) :
    ¬ HaveDualStandardInvariants N M N M := by
  obtain ⟨hN, hM, hNM, hfin, -⟩ := id hΓ
  obtain ⟨𝔄, _, _, _, _, G, hG⟩ := exists_standardInvariant hN hM hNM hfin
  refine not_haveDual_self hG (n := 2) (m := 6)
    (card_le_finrank_center_alg hG hΓ ![0, 2, 4, 6, 7, 9] (by decide) fun i => ?_)
    ((finrank_center_alg_one_le hG hΓ' 3 {0, 2, 4, 5} fun v hv => ?_).trans_lt (by decide))
  · obtain ⟨p, h0, hp, hl⟩ : ∃ p : Fin 7 → Fin 10, p 0 = PointedGraph.haagerup.base ∧
        (∀ j : Fin 6, PointedGraph.haagerup.adj (p j.succ) (p j.castSucc) ≠ 0) ∧
        p (Fin.last 6) = ![0, 2, 4, 6, 7, 9] i := by
      refine ⟨![![0, 1, 0, 1, 0, 1, 0], ![0, 1, 0, 1, 0, 1, 2], ![0, 1, 0, 1, 2, 3, 4],
        ![0, 1, 2, 3, 4, 5, 6], ![0, 1, 0, 1, 2, 3, 7], ![0, 1, 2, 3, 7, 8, 9]] i, ?_⟩
      fin_cases i <;> decide
    exact hl ▸ walkCount_ne_zero_of_path p h0 hp
  · fin_cases v
    all_goals first | exact absurd (by decide) hv | skip
    · exact ⟨1, odd_one, walkCount_ne_zero_of_path ![0, 1] rfl (by decide)⟩
    · exact ⟨3, by decide, walkCount_ne_zero_of_path ![0, 1, 2, 3] rfl (by decide)⟩
    · exact ⟨5, by decide, walkCount_ne_zero_of_path ![0, 1, 2, 3, 4, 6] rfl (by decide)⟩
    · exact ⟨5, by decide, walkCount_ne_zero_of_path ![0, 1, 2, 3, 4, 7] rfl (by decide)⟩

/-- **An inclusion with the Asaeda–Haagerup pair of graphs is not self-dual.** The centre of
`A 0 10` has dimension at least nine and that of `A 1 11` at most six. -/
theorem not_haveDual_self_asaedaHaagerup (hΓ : N.IsPrincipalGraph M PointedGraph.asaedaHaagerup)
    (hΓ' : N.IsDualPrincipalGraph M PointedGraph.asaedaHaagerupDual) :
    ¬ HaveDualStandardInvariants N M N M := by
  obtain ⟨hN, hM, hNM, hfin, -⟩ := id hΓ
  obtain ⟨𝔄, _, _, _, _, G, hG⟩ := exists_standardInvariant hN hM hNM hfin
  refine not_haveDual_self hG (n := 4) (m := 9)
    (card_le_finrank_center_alg hG hΓ ![0, 2, 4, 6, 8, 10, 11, 13, 14] (by decide) fun i => ?_)
    ((finrank_center_alg_one_le hG hΓ' 5 {0, 2, 4, 6, 8, 10} fun v hv => ?_).trans_lt
      (by decide))
  · obtain ⟨p, h0, hp, hl⟩ : ∃ p : Fin 11 → Fin 15, p 0 = PointedGraph.asaedaHaagerup.base ∧
        (∀ j : Fin 10, PointedGraph.asaedaHaagerup.adj (p j.succ) (p j.castSucc) ≠ 0) ∧
        p (Fin.last 10) = ![0, 2, 4, 6, 8, 10, 11, 13, 14] i := by
      refine ⟨![![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0], ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2],
        ![0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 4], ![0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 6],
        ![0, 1, 0, 1, 2, 3, 4, 5, 6, 7, 8], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],
        ![0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 11], ![0, 1, 0, 1, 2, 3, 4, 5, 11, 12, 13],
        ![0, 1, 0, 1, 2, 3, 4, 5, 11, 12, 14]] i, ?_⟩
      fin_cases i <;> decide
    exact hl ▸ walkCount_ne_zero_of_path p h0 hp
  · fin_cases v
    all_goals first | exact absurd (by decide) hv | skip
    · exact ⟨1, odd_one, walkCount_ne_zero_of_path ![0, 1] rfl (by decide)⟩
    · exact ⟨3, by decide, walkCount_ne_zero_of_path ![0, 1, 2, 3] rfl (by decide)⟩
    · exact ⟨5, by decide, walkCount_ne_zero_of_path ![0, 1, 2, 3, 4, 5] rfl (by decide)⟩
    · exact ⟨7, by decide, walkCount_ne_zero_of_path ![0, 1, 2, 3, 4, 5, 6, 7] rfl (by decide)⟩
    · exact ⟨9, by decide,
        walkCount_ne_zero_of_path ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9] rfl (by decide)⟩
    · exact ⟨7, by decide, walkCount_ne_zero_of_path ![0, 1, 2, 3, 4, 5, 6, 11] rfl (by decide)⟩

/-- **The Haagerup subfactor among the ten**: extremal, with its index and graphs, not
self-dual. -/
theorem exists_haagerup_extremal_not_selfDual :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), IsExtremal N M ∧
        jonesIndex N M = ENNReal.ofReal ((5 + √13) / 2) ∧
        N.IsPrincipalGraph M PointedGraph.haagerup ∧
        N.IsDualPrincipalGraph M PointedGraph.haagerupDual ∧
        ¬ HaveDualStandardInvariants N M N M := by
  obtain ⟨H, _, _, _, N, M, hle, hM, -, hN, hidx, hΓ, hΓ'⟩ := exists_haagerup_model.{u}
  have hfin : jonesIndex N M ≠ ⊤ := by rw [hidx]; exact ENNReal.ofReal_ne_top
  have hg : N.IsPrincipalGraph M PointedGraph.haagerup := ⟨hN, hM, hle, hfin, hΓ⟩
  have hg' : N.IsDualPrincipalGraph M PointedGraph.haagerupDual := ⟨hN, hM, hle, hfin, hΓ'⟩
  exact ⟨H, _, _, _, N, M,
    isExtremal_of_isIrreducible (isIrreducible_of_walkCount_two hg walkCount_two_haagerup) hN hM
      hfin,
    hidx, hg, hg', not_haveDual_self_haagerup hg hg'⟩

/-- **The Asaeda–Haagerup subfactor among the ten**: extremal, with its index and graphs, not
self-dual. -/
theorem exists_asaedaHaagerup_extremal_not_selfDual :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), IsExtremal N M ∧
        jonesIndex N M = ENNReal.ofReal ((5 + √17) / 2) ∧
        N.IsPrincipalGraph M PointedGraph.asaedaHaagerup ∧
        N.IsDualPrincipalGraph M PointedGraph.asaedaHaagerupDual ∧
        ¬ HaveDualStandardInvariants N M N M := by
  obtain ⟨H, _, _, _, N, M, hM, -, hN, hle, hidx, hΓ, hΓ'⟩ :=
    exists_isPrincipalGraph_asaedaHaagerup_proved.{u}
  have hfin : jonesIndex N M ≠ ⊤ := by rw [hidx]; exact ENNReal.ofReal_ne_top
  have hg : N.IsPrincipalGraph M PointedGraph.asaedaHaagerup := ⟨hN, hM, hle, hfin, hΓ⟩
  have hg' : N.IsDualPrincipalGraph M PointedGraph.asaedaHaagerupDual :=
    ⟨hN, hM, hle, hfin, hΓ'⟩
  exact ⟨H, _, _, _, N, M,
    isExtremal_of_isIrreducible (isIrreducible_of_walkCount_two hg walkCount_two_asaedaHaagerup)
      hN hM hfin,
    hidx, hg, hg', not_haveDual_self_asaedaHaagerup hg hg'⟩

end SmallIndexSubfactors
