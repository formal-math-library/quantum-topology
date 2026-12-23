import Canon.Subfactor.PrincipalGraph.Statements
import Canon.Subfactor.PrincipalGraph.Proofs.HaagerupKey
import Canon.Lemmas.Subfactor.Haagerup.Fusion
import Canon.Lemmas.Subfactor.Transport.Hyperfinite
import Canon.Lemmas.Subfactor.Haagerup.Index
import Canon.Lemmas.Subfactor.Haagerup.Factor
import Canon.Lemmas.Subfactor.Haagerup.Trace
import Canon.Lemmas.Cuntz.IzumiSystem

/-!
# Existence of the Haagerup subfactor

Every hyperfinite factor of type II₁ has a subfactor of index `(5 + √13) / 2` whose principal
graphs are the two graphs of the Haagerup pair (Asaeda and Haagerup, Theorem 1).

* `Subfactor.exists_haagerup_model`: one such inclusion `N₀ ≤ M₀`, built from Izumi's
  endomorphism of the Cuntz algebra on the four generators `s, t₀, t₁, t₂`.
* `Subfactor.exists_isPrincipalGraph_haagerup_proved`: the theorem, by the uniqueness of the
  hyperfinite factor of type II₁.
-/

open scoped InnerProductSpace

namespace Subfactor

universe u

/-- **The model of the Haagerup subfactor.** Izumi's endomorphism of the Cuntz algebra on four
generators gives, in every universe, von Neumann algebras `N₀ ≤ M₀` on a Hilbert space, both
factors of type II₁, `M₀` hyperfinite, with index `(5 + √13) / 2` and with the two graphs of the
Haagerup pair as principal graph and dual principal graph. -/
theorem exists_haagerup_model :
    ∃ (H₀ : Type u) (_ : NormedAddCommGroup H₀) (_ : InnerProductSpace ℂ H₀)
      (_ : CompleteSpace H₀) (N₀ M₀ : VonNeumannAlgebra H₀),
      N₀ ≤ M₀ ∧ M₀.IsIIOneFactor ∧ M₀.IsHyperfiniteB ∧ N₀.IsIIOneFactor ∧
        VonNeumannAlgebra.jonesIndex N₀ M₀ = ENNReal.ofReal ((5 + Real.sqrt 13) / 2) ∧
        IsPrincipalGraph (Subalgebra.comap M₀.toSubalgebra.val N₀.toSubalgebra)
          PointedGraph.haagerup ∧
        IsDualPrincipalGraph (Subalgebra.comap M₀.toSubalgebra.val N₀.toSubalgebra)
          PointedGraph.haagerupDual := by
  obtain ⟨K, _, _, _, D, π, hsurj, hπ, -⟩ := Haagerup.izumiSystem.exists_tracialData.{u}
  have hNM := Haagerup.izumiSystem.subAlg_algN_le π
  have hN := Haagerup.izumiSystem.isIIOneFactor_subAlg_algN π hπ
  have hτ := TracialData.isTrace_subAlg (Haagerup.izumiSystem.algM π)
  have hb := Haagerup.izumiSystem.isQuasiBasis_op_qb π hπ
  have hbr := Haagerup.izumiSystem.sum_op_qb_mul_star π
  have hd : (1 + Haagerup.d : ℝ) ≠ 0 := by linarith [Haagerup.d_pos]
  obtain ⟨X, Y, h1, h2, h3, h4, h5⟩ := Haagerup.izumiSystem.exists_fusion π hπ hsurj
  have hb' : IsQuasiBasis (D.subAlg (Haagerup.izumiSystem.algM π))
      (VonNeumannAlgebra.traceExpectation (D.subAlg (Haagerup.izumiSystem.algN π))
        (fun x => ⟪D.Ω, x D.Ω⟫_ℂ))
      (fun i => Haagerup.izumiSystem.op π
        (Haagerup.izumiSystem.qb ((Fintype.equivFin (Option Haagerup.Letter)).symm i))) :=
    ⟨fun i => hb.1 _, fun x hx =>
      ((Fintype.equivFin (Option Haagerup.Letter)).symm.sum_comp
        (fun j => Haagerup.izumiSystem.op π (Haagerup.izumiSystem.qb j) *
          VonNeumannAlgebra.traceExpectation (D.subAlg (Haagerup.izumiSystem.algN π))
            (fun x => ⟪D.Ω, x D.Ω⟫_ℂ)
            (star (Haagerup.izumiSystem.op π (Haagerup.izumiSystem.qb j)) * x))).trans
        (hb.2 x hx)⟩
  have hbr' : ∑ i, Haagerup.izumiSystem.op π
        (Haagerup.izumiSystem.qb ((Fintype.equivFin (Option Haagerup.Letter)).symm i)) *
      star (Haagerup.izumiSystem.op π
        (Haagerup.izumiSystem.qb ((Fintype.equivFin (Option Haagerup.Letter)).symm i))) =
      ((1 + Haagerup.d : ℝ) : ℂ) • (1 : D.Space →L[ℂ] D.Space) :=
    ((Fintype.equivFin (Option Haagerup.Letter)).symm.sum_comp
      (fun j => Haagerup.izumiSystem.op π (Haagerup.izumiSystem.qb j) *
        star (Haagerup.izumiSystem.op π (Haagerup.izumiSystem.qb j)))).trans hbr
  obtain ⟨hMf, hΓ, hΓ'⟩ := isFactorB_and_isPrincipalGraph_haagerup _ _ hN.1 hτ
    (hτ.isExpectation_traceExpectation hNM) (fun x hx => hτ.traceExpectation_trace hNM hx)
    hb' hbr' hd X Y h1 h2 h3 h4 h5
  exact ⟨D.Space, _, _, _, _, _, hNM,
    ⟨hMf, Haagerup.izumiSystem.not_finiteDimensional_subAlg_algM π hπ, _, hτ⟩,
    Haagerup.izumiSystem.isHyperfiniteB_subAlg_algM π, hN,
    Haagerup.izumiSystem.jonesIndex_subAlg π hπ, hΓ, hΓ'⟩

/-- **Existence of the Haagerup subfactor** (Asaeda and Haagerup, Theorem 1); proved.

Route: the source proves the theorem in its Section 4 (Theorem 5) from Haagerup's key lemma, its
Lemma 2, after constructing the bimodules of that lemma from biunitary connections. Lemma 2 is
`Subfactor.isFactorB_and_isPrincipalGraph_haagerup`. Departures: (1) In the key lemma the
irreducibility and mutual inequivalence of the six bimodules over `N` and of the four `N`-`M`
bimodules (hypotheses 3 and 4 of Lemma 2) are not assumed, and `M` is not assumed to be a factor.
The hypotheses are the isomorphisms `M ≅ N ⊞ Y`, `S ⊗ S ⊗ S ≅ N`, `S ⊗ Y ≅ Y ⊗ S ⊗ S` and
`Y ⊗ Y ≅ N ⊞ Y ⊞ S ⊗ Y ⊞ S ⊗ S ⊗ Y` of bimodules over `N`, with `S ≇ N`; the irreducibility, the
factoriality of `M` and the two graphs follow by counting dimensions of spaces of bimodule maps.
Lemma 1 of the source (positivity of `X X̄ - 1`, quoted from de la Harpe and Wenzl) is not needed,
since `Y` is given; nor are Popa's theorems that `X` is extremal and that the square root of the
index is additive and multiplicative, by which the source excludes further summands, since the
isomorphism for `Y ⊗ Y` lists all of them.
(2) The bimodules are not the generalized open string bimodules of Section 3
(Theorem 3 with Corollaries 1 and 2, and Ocneanu's compactness argument, Theorem 4), and the
connection of Proposition 1 with its table and gauge computations is not used. The subfactor is
Izumi's model instead: the algebra generated by four isometries `s, t₀, t₁, t₂` with orthogonal
ranges summing to `1`, with the endomorphism `Haagerup.rho`, for which `s` intertwines the
identity with `ρ²` and `t_g` intertwines `α_g ρ` with `ρ²` (`Haagerup.rho_rho_mul_S`,
`Haagerup.rho_rho_mul_T`; the data are collected in `Haagerup.izumiSystem`). In the
representation of the trace (`Haagerup.IzumiSystem.exists_tracialData`), `N₀ ≤ M₀` are the
closures of the part of degree `0` and of its extension by the Q-system of `id ⊕ ρ`: `N₀` is a
factor of type II₁ (`Haagerup.IzumiSystem.isIIOneFactor_subAlg_algN`), `M₀` is hyperfinite
(`Haagerup.IzumiSystem.isHyperfiniteB_subAlg_algM`), the index is read off a quasi-basis
(`Haagerup.IzumiSystem.jonesIndex_subAlg`), and the bimodules `S`, `Y` with their isomorphisms
are `Haagerup.IzumiSystem.exists_fusion`; this is `Subfactor.exists_haagerup_model`. (3) The
source obtains a subfactor of the hyperfinite factor from its string algebras; here the model is
carried to the given hyperfinite factor of type II₁ by the uniqueness of that factor (Murray and
von Neumann), `VonNeumannAlgebra.nonempty_starAlgEquiv_of_isHyperfinite`, through
`Subfactor.exists_le_of_isHyperfinite`. -/
theorem exists_isPrincipalGraph_haagerup_proved {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) (hM : M.IsIIOneFactor)
    (hyp : M.IsHyperfiniteB) :
    ∃ N : VonNeumannAlgebra H, N ≤ M ∧ N.IsIIOneFactor ∧
      VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal ((5 + Real.sqrt 13) / 2) ∧
      IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
        PointedGraph.haagerup ∧
      IsDualPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
        PointedGraph.haagerupDual := by
  obtain ⟨H₀, _, _, _, N₀, M₀, hle, hM₀, hyp₀, hN₀, hidx, hΓ, hΓ'⟩ := exists_haagerup_model.{0}
  obtain ⟨N, hN, hNf, hidx', hΓN, hΓN'⟩ := exists_le_of_isHyperfinite hle hM₀ hyp₀ hN₀
    PointedGraph.haagerup PointedGraph.haagerupDual hΓ hΓ' M hM hyp
  exact ⟨N, hN, hNf, hidx'.trans hidx, hΓN, hΓN'⟩

end Subfactor
