import Canon.Subfactor.PrincipalGraph
import Canon.Subfactor.Index
import Canon.PrincipalGraph.Haagerup
import Canon.PrincipalGraph.AsaedaHaagerup
import Canon.VonNeumann.Hyperfinite

/-!
# Statements on subfactors of finite depth with index just above `4`

Here a subfactor is an inclusion `N ≤ M` of von Neumann algebras on one Hilbert space, both
factors of type II₁; its principal graphs and its depth are those of `N` seen as a subalgebra of
the algebra `M`, which is written `Subalgebra.comap M.toSubalgebra.val N.toSubalgebra`.
-/

open scoped ENNReal

namespace Subfactor

universe u

/-- **Haagerup's index gap.** No subfactor of finite depth has its index strictly between `4`
and `(5 + √13) / 2`: a subfactor `N ≤ M` of finite depth with `[M : N] > 4` has
`[M : N] ≥ (5 + √13) / 2`. The bound is attained: some subfactor of finite depth has index
exactly `(5 + √13) / 2`.

Catalogue: qt-thm-haagerup-no-finite-depth-subfactor-between-4-and-5-sqrt13-over-2
First proved or stated (we believe): Haagerup (1994), Principal graphs of subfactors in the index range 4 < [M:N] < 3+√2; Asaeda, Haagerup (1998), Exotic subfactors of finite depth with Jones indices (5+√13)/2 and (5+√17)/2 [equality case]. -/
theorem le_jonesIndex_of_isFiniteDepth_of_four_lt :
    (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (N M : VonNeumannAlgebra H), N.IsIIOneFactor → M.IsIIOneFactor → N ≤ M →
        IsFiniteDepth (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) →
        4 < VonNeumannAlgebra.jonesIndex N M →
        ENNReal.ofReal ((5 + Real.sqrt 13) / 2) ≤ VonNeumannAlgebra.jonesIndex N M) ∧
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H) (N M : VonNeumannAlgebra H),
        N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
          IsFiniteDepth (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ∧
          VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal ((5 + Real.sqrt 13) / 2) := sorry

/-- **Existence of the Haagerup subfactor** (Asaeda and Haagerup, Theorem 1). Every hyperfinite
factor `M` of type II₁ has a subfactor `N ≤ M` of type II₁ with index `[M : N] = (5 + √13) / 2`
whose principal graph is the first graph of the Haagerup pair and whose dual principal graph is
the second one, both as pointed graphs up to isomorphism.

Catalogue: qt-thm-existence-of-the-haagerup-subfactor
First proved or stated (we believe): Asaeda, Haagerup (1998), Exotic subfactors of finite depth with Jones indices (5+√13)/2 and (5+√17)/2. -/
theorem exists_isPrincipalGraph_haagerup {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) (hM : M.IsIIOneFactor)
    (hyp : M.IsHyperfiniteB) :
    ∃ N : VonNeumannAlgebra H, N ≤ M ∧ N.IsIIOneFactor ∧
      VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal ((5 + Real.sqrt 13) / 2) ∧
      IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
        PointedGraph.haagerup ∧
      IsDualPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
        PointedGraph.haagerupDual := sorry

/-- **Existence of the Asaeda–Haagerup subfactor** (Asaeda and Haagerup, Theorem 2). There are a
hyperfinite factor `M` of type II₁ and a subfactor `N ≤ M` of type II₁ with index
`[M : N] = (5 + √17) / 2` whose principal graph is the first graph of the Asaeda–Haagerup pair
and whose dual principal graph is the second one, both as pointed graphs up to isomorphism.

Catalogue: qt-thm-existence-of-the-asaeda-haagerup-subfactor
First proved or stated (we believe): Asaeda, Haagerup (1998), Exotic subfactors of finite depth with Jones indices (5+√13)/2 and (5+√17)/2. -/
theorem exists_isPrincipalGraph_asaedaHaagerup :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (N M : VonNeumannAlgebra H),
      M.IsIIOneFactor ∧ M.IsHyperfiniteB ∧ N.IsIIOneFactor ∧ N ≤ M ∧
        VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal ((5 + Real.sqrt 17) / 2) ∧
        IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
          PointedGraph.asaedaHaagerup ∧
        IsDualPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
          PointedGraph.asaedaHaagerupDual := sorry

/-- **Subfactors of finite depth with index `(5 + √13) / 2` and `(5 + √17) / 2`** (Asaeda and
Haagerup). For `d = 13` and for `d = 17`, every hyperfinite factor `R` of type II₁ has a
subfactor `N ≤ R` of type II₁ that has finite depth and index `[R : N] = (5 + √d) / 2`.

Catalogue: qt-cor-finite-depth-subfactors-of-index-5-sqrt13-over-2-and-5-sqrt17-over-2
First proved or stated (we believe): Asaeda, Haagerup (1998), Exotic subfactors of finite depth with Jones indices (5+√13)/2 and (5+√17)/2. -/
theorem exists_isFiniteDepth_jonesIndex_eq {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (R : VonNeumannAlgebra H) (hR : R.IsIIOneFactor)
    (hyp : R.IsHyperfiniteB) (d : ℕ) (hd : d = 13 ∨ d = 17) :
    ∃ N : VonNeumannAlgebra H, N ≤ R ∧ N.IsIIOneFactor ∧
      IsFiniteDepth (Subalgebra.comap R.toSubalgebra.val N.toSubalgebra) ∧
      VonNeumannAlgebra.jonesIndex N R = ENNReal.ofReal ((5 + Real.sqrt d) / 2) := sorry

end Subfactor
