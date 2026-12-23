import Canon.LambdaLattice.TemperleyLiebJones
import Canon.Lemmas.LambdaLattice.IndexTwo
import Canon.Lemmas.LambdaLattice.IndexTwoGenerated
import Canon.Lemmas.LambdaLattice.Tensor
import Canon.Lemmas.LambdaLattice.ToCommutingSquares
import Canon.Lemmas.Links2.LambdaLattice.Stable
import Canon.Published2.LambdaLattice.Stable

/-!
# Tests for the stability of λ-lattices

Temperley–Lieb–Jones λ-lattices are stable at every depth.  Where a tracial λ-lattice is stable, its
principal graph neither splits nor merges and has no multiple edges.
-/

namespace Published2.LambdaLattice.StableSanity

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- Example. Temperley–Lieb–Jones λ-lattices are stable at every depth. -/
theorem isStableAt_of_isTemperleyLiebJones {L : CommutingSquareLattice 𝔄}
    (h : L.IsTemperleyLiebJones) (k : ℕ) : IsStableAt L k := by
  intro i
  rw [h i (i + k + 1), h i (i + k)]
  refine StarAlgebra.adjoin_le ?_
  rintro _ ⟨m, hm, hmk, rfl⟩
  rcases (Nat.lt_succ_iff.1 hmk).lt_or_eq with hlt | rfl
  · exact StarSubalgebra.mem_sup_left (StarAlgebra.subset_adjoin _ _ ⟨m, hm, hlt, rfl⟩)
  · exact StarSubalgebra.mem_sup_right (StarAlgebra.subset_adjoin _ _ rfl)

/-- Example. The λ-lattice of a subfactor of index two is stable at every depth. -/
theorem isStableAt_indexTwo (k : ℕ) :
    IsStableAt LambdaLattice.indexTwo.toCommutingSquareLattice k :=
  isStableAt_of_isTemperleyLiebJones (L := LambdaLattice.indexTwo.toCommutingSquareLattice)
    IndexTwoAlg.block_eq_adjoin k

/-- Property. For positive `k` the larger algebra contains `e (i + k)`, so the two algebras are
equal. -/
theorem isStableAt_iff_eq {L : CommutingSquareLattice 𝔄} {k : ℕ} (hk : 0 < k) : IsStableAt L k ↔
    L.alg 0 (k + 1) = L.alg 0 k ⊔ StarAlgebra.adjoin ℂ {L.e k} ∧
      L.alg 1 (k + 2) = L.alg 1 (k + 1) ⊔ StarAlgebra.adjoin ℂ {L.e (k + 1)} := by
  have h (i l : ℕ) (hl : i < l) :
      L.alg i l ⊔ StarAlgebra.adjoin ℂ {L.e l} ≤ L.alg i (l + 1) :=
    sup_le (L.alg_mono _ _ _ _ le_rfl (Nat.le_succ _)) (StarAlgebra.adjoin_le (by
      rintro _ rfl
      exact L.e_mem_alg hl le_rfl))
  rw [IsStableAt, Fin.forall_fin_two, Fin.val_zero, Fin.val_one, zero_add, add_comm 1 k]
  exact and_congr ⟨fun h0 => h0.antisymm (h 0 k hk), fun h0 => h0.le⟩
    ⟨fun h1 => h1.antisymm (h 1 (k + 1) (by omega)), fun h1 => h1.le⟩

/-- Value. At depth `0` stability says that the first algebra is the scalars. -/
theorem isStableAt_zero_iff {L : CommutingSquareLattice 𝔄} :
    IsStableAt L 0 ↔ L.alg 0 1 = ⊥ := by
  refine ⟨fun h => le_bot_iff.1 ((h 0).trans (sup_le (L.alg_eq_bot 0 0 le_rfl).le
    (StarAlgebra.adjoin_le ?_))), fun h i => ?_⟩
  · rintro _ rfl
    rw [Fin.val_zero, zero_add, L.e_zero]
    exact zero_mem _
  · rw [add_zero, L.alg_succ_eq_bot_of_alg_zero_one h]
    exact bot_le

/-- Non-example. The tensor λ-lattice of modulus two, with `A 0 1` the two by two matrices, is not
stable at depth `0`; its principal graph begins with a double edge. -/
theorem not_isStableAt_tensorLattice :
    ¬ IsStableAt (LambdaLattice.tensorLattice 2).toCommutingSquareLattice 0 := by
  rw [isStableAt_zero_iff]
  intro h
  have h0 := (LambdaLattice.tensorLattice 2).toCommutingSquareLattice.alg_eq_bot 0 0 le_rfl
  have := congrArg (fun B : StarSubalgebra ℂ (TensorTower 2) => Module.finrank ℂ B) (h.trans h0.symm)
  refine absurd ((TensorTower.finrank_loc _).symm.trans (this.trans (TensorTower.finrank_loc _))) ?_
  simp

/-- Property. At a depth where a tracial λ-lattice is stable, so is its principal graph. -/
theorem isStableAt_principalGraph {L : LambdaLattice 𝔄} {k : ℕ}
    (h : IsStableAt L.toCommutingSquareLattice k) : PointedGraph.IsStableAt L.principalGraph k :=
  L.isStableAt_principalGraph (by simpa using h 0)

end Published2.LambdaLattice.StableSanity
