import Canon.Lemmas.LambdaLattice.SmallModulus
import Canon.Subfactor.ADE.Proofs.Lattice

/-!
# The base of the principal graph in index below `4`

In index below `4` the relative commutant `N' ∩ M` is `ℂ`, so one edge leaves the base vertex of
the principal graph.

## Main results

* `Subfactor.walkCount_two_base_eq_one`: one closed walk of length `2` at the base.
-/

universe u v

namespace Subfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {V : Type v} {Γ : PointedGraph V}

/-- In index below `4` there is one closed walk of length `2` at the base of the principal
graph: the base is the end of one edge. -/
theorem walkCount_two_base_eq_one (hΓ : VonNeumannAlgebra.IsPrincipalGraph N M Γ)
    (hlt : VonNeumannAlgebra.jonesIndex N M < 4) : Γ.walkCount 2 Γ.base = 1 := by
  obtain ⟨B, _, _, _, _, T, e, tr, L, -, hst, hd, -, hdim, -⟩ := exists_realised_lattice hΓ hlt
  exact (hdim 1).symm.trans (hst.finrank_alg_zero_one hd)

end Subfactor
