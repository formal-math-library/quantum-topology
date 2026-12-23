import Canon.Subfactor.PrincipalGraph.Proofs.Haagerup
import Canon.Subfactor.Witnesses.FiniteDepthExtremal
import Canon.Subfactor.Witnesses.GapGrowth
import Canon.Subfactor.Witnesses.GapLattice
import Canon.Lemmas.Subfactor.Gap.LatticeBound
import Canon.Lemmas.Subfactor.TowerLimit

/-!
# Haagerup's index gap

No subfactor of finite depth has its index strictly between `4` and `(5 + √13) / 2`, and the
bound is attained.

* `Subfactor.le_jonesIndex_of_isFiniteDepth_of_four_lt_aux`: a subfactor of finite depth with
  index more than `4` has index at least `(5 + √13) / 2`.
* `Subfactor.le_jonesIndex_of_isFiniteDepth_of_four_lt_proved`: the theorem.
-/

namespace Subfactor

universe u

/-- A subfactor of finite depth with index more than `4` has index at least `(5 + √13) / 2`.

If the index `r` were smaller, the inclusion would be extremal, because it has finite depth; the
higher relative commutants of its Jones tower would form a standard λ-lattice of modulus `√r`,
in which the algebra `A 0 k` has dimension at most `4 ^ k` for every `k`; but at finite depth and
index more than `4` some `A 0 k` has dimension more than `4 ^ k`. -/
theorem le_jonesIndex_of_isFiniteDepth_of_four_lt_aux {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N M : VonNeumannAlgebra H)
    (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hfd : IsFiniteDepth (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra))
    (h4 : 4 < VonNeumannAlgebra.jonesIndex N M) :
    ENNReal.ofReal ((5 + Real.sqrt 13) / 2) ≤ VonNeumannAlgebra.jonesIndex N M := by
  by_contra hlt
  rw [not_le] at hlt
  have htop : VonNeumannAlgebra.jonesIndex N M ≠ ⊤ := ne_top_of_lt hlt
  obtain ⟨r, hr⟩ : ∃ r : ℝ, VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal r :=
    ⟨_, (ENNReal.ofReal_toReal htop).symm⟩
  have h4r : 4 < r := by
    rw [hr] at h4
    by_contra h
    rw [not_lt] at h
    exact absurd h4 (not_lt.2 ((ENNReal.ofReal_le_ofReal h).trans (by simp)))
  have hr0 : 0 < r := by linarith
  have hr' : r < (5 + Real.sqrt 13) / 2 := by
    rw [hr] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hlt
  have hext := isExtremal_of_isFiniteDepth N M hN hM hNM htop hfd
  obtain ⟨B, _, _, _, _, T, e, tr, hJ⟩ :=
    exists_isJonesTower_of_jonesIndex_ne_top hN hM hNM htop
  obtain ⟨L, hL, -, hst, hmod⟩ :=
    Tower.exists_lambdaLattice_isStandard_of_isExtremal hJ hext hr0 hr
  obtain ⟨k, hk⟩ := Tower.exists_lt_finrank_lattice_alg hJ hN hM hNM hfd hr h4r
  have hle := L.finrank_alg_zero_le_of_lt hst (by rw [hmod]; exact h4r) (by rw [hmod]; exact hr') k
  have halg : L.alg = (Tower.lattice hJ).alg := congrArg CommutingSquareLattice.alg hL
  rw [halg] at hle
  omega

/-- **Haagerup's index gap**; proved.

Route: Haagerup's proof (Principal graphs of subfactors in the index range `4 < [M : N] < 3 + √2`)
lists the possible pairs of principal graphs in that range by their norm, by the associativity of
the fusion rules and by Ocneanu's triple point obstruction; no written source for the whole
argument was at hand, and this proof is our own arrangement of it.
(1) A subfactor of finite depth is extremal (`Subfactor.isExtremal_of_isFiniteDepth`), so the
higher relative commutants of its Jones tower are a standard λ-lattice whose modulus is the
square root of the index (`Subfactor.Tower.exists_lambdaLattice_isStandard_of_isExtremal`).
(2) In a standard λ-lattice with `4 < d² < (5 + √13) / 2` the principal graph is the half-line
and `A 0 k` has dimension at most `4 ^ k` (`LambdaLattice.finrank_alg_zero_le_of_lt`): the
principal graphs of the lattice, of its dual and of the dual of its dual carry the trace weights,
which are at least `1` (`LambdaLattice.isGraded_wgraph`), branch at the same depth
(`LambdaLattice.dimLink_wgraph_dual`) and satisfy the triple point obstruction
(`LambdaLattice.tpoLink_wgraph_dual`), and three graphs so linked are chains
(`Subfactor.Gap.isChain_of_links`). (3) At finite depth and index more than `4` some `A 0 k` has
dimension more than `4 ^ k` (`Subfactor.Tower.exists_lt_finrank_lattice_alg`): a contradiction.
(4) The bound is attained by the model of the Haagerup subfactor
(`Subfactor.exists_haagerup_model`), whose principal graph is finite.
Departures: the growth of the relative commutants takes the place of the norm of the principal
graph; of associativity only the equal dimensions of the algebras of the lattice and of its dual
are used, in `LambdaLattice.dimLink_wgraph_dual`; the Haagerup subfactor comes from Izumi's
endomorphism of a Cuntz algebra, not from the connections of Asaeda and Haagerup. -/
theorem le_jonesIndex_of_isFiniteDepth_of_four_lt_proved :
    (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (N M : VonNeumannAlgebra H), N.IsIIOneFactor → M.IsIIOneFactor → N ≤ M →
        IsFiniteDepth (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) →
        4 < VonNeumannAlgebra.jonesIndex N M →
        ENNReal.ofReal ((5 + Real.sqrt 13) / 2) ≤ VonNeumannAlgebra.jonesIndex N M) ∧
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H) (N M : VonNeumannAlgebra H),
        N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
          IsFiniteDepth (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ∧
          VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal ((5 + Real.sqrt 13) / 2) := by
  refine ⟨fun H _ _ _ N M hN hM hNM hfd h4 =>
    le_jonesIndex_of_isFiniteDepth_of_four_lt_aux N M hN hM hNM hfd h4, ?_⟩
  obtain ⟨H, _, _, _, N, M, hNM, hM, -, hN, hidx, hΓ, -⟩ := exists_haagerup_model.{u}
  exact ⟨H, _, _, _, N, M, hN, hM, hNM, ⟨_, inferInstance, _, hΓ⟩, hidx⟩

end Subfactor
