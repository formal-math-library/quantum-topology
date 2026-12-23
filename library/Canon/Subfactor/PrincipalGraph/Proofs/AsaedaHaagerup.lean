/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.AsaedaHaagerup.Field
import Canon.Lemmas.Subfactor.Connection.CatTrace
import Canon.Lemmas.Subfactor.Connection.Model
import Canon.Lemmas.Subfactor.SectorModel.Subfactor
import Canon.Subfactor.PrincipalGraph.Proofs.AsaedaHaagerupKey
import Canon.Subfactor.PrincipalGraph.Proofs.Haagerup

/-!
# Existence of the Asaeda–Haagerup subfactor

There are a hyperfinite factor of type II₁ and a subfactor of index `(5 + √17) / 2` whose
principal graphs are the two graphs of the Asaeda–Haagerup pair (Asaeda and Haagerup,
Theorem 2), and every hyperfinite factor of type II₁ has subfactors of finite depth with index
`(5 + √13) / 2` and `(5 + √17) / 2`.

* `Subfactor.exists_isPrincipalGraph_asaedaHaagerup_proved`: the theorem, from the algebraic
  model of the Asaeda–Haagerup connection and the key lemma in its counting form.
* `Subfactor.exists_isFiniteDepth_jonesIndex_eq_proved`: the corollary, from the two existence
  theorems and the uniqueness of the hyperfinite factor of type II₁.
-/

open CategoryTheory MonoidalCategory

namespace Subfactor

universe u

open AsaedaHaagerup in
/-- **Existence of the Asaeda–Haagerup subfactor** (Asaeda and Haagerup, Theorem 2); proved.

Route: the source proves the theorem in its Section 5 (Theorem 6) from its key lemma for index
`(5 + √17) / 2`, Lemma 3, and its Proposition 2 on the biunitary connection `α` on the four graphs
and the connection `σ` of the flip of the first graph, through the generalized open string bimodules
of Section 3. Departures: (1) The key lemma is
`Subfactor.isFactorB_and_isPrincipalGraph_asaedaHaagerup`, in a counting form. The irreducibility
and mutual inequivalence of the eight bimodules over `N` and of the six `N`-`M` bimodules
(hypotheses 3 and 4 of Lemma 3) and the isomorphism of hypothesis 5 are not assumed, and `M` is not
assumed to be a factor. The hypotheses are a linear monoidal full faithful functor to the bimodules
over `N` from a category with finite-dimensional spaces of morphisms and a non-degenerate trace, an
object `m` over the bimodule `M`, an object `s` with `s ⊗ s ≅ 𝟙`, and
`CategoryTheory.AsaedaHaagerupCount.Bounds`: seventeen bounds for the dimensions of spaces of
morphisms between tensor words in `m` and `s`, and a non-zero morphism from `(s ⊗ m) ⊗ (s ⊗ m)` to
`m ⊗ s`. Lemma 1 (from de la Harpe and Wenzl), by which the differences in Lemma 3 are bimodules, is
replaced by the decompositions that the bounds give
(`Subfactor.exists_temperleyLieb_isEvenBimodule`). The square root of the index, which by results of
Popa is additive and multiplicative and shows in the source that no summand is missing, is replaced
by counts (`CategoryTheory.AsaedaHaagerupCount.nine_absorb`). (2) The category is
`Subfactor.ConnCat`, the biunitary connections of the first graph to itself with the flat fields as
morphisms (`Subfactor.Connection.flatEquivHom`), with the trace `Subfactor.ConnCat.trace`. The
connection `α` is `Subfactor.AsaedaHaagerup.conn`, given by tables over `ℤ[√17]` in a gauge of our
own, and biunitarity is checked by evaluation; its uniqueness is not used. The object `m` is `α ᾱ`,
and `s` is the connection `Subfactor.AsaedaHaagerup.flip` of the flip, the `σ` of the source. (3)
The bimodules are not the generalized open string bimodules of Section 3 (Theorem 3 with Corollaries
1 and 2). The subfactor comes from the algebraic model `Subfactor.Connection.nonempty_sectorModel`
of the connection: the string algebra of the first graph inside the large algebra of the connection,
on which the connections of the first graph act by their sectors.
`Subfactor.SectorModel.exists_subfactor` gives, in the representation of the trace, `N ≤ M`, both
factors of type II₁, `M` hyperfinite, with index `β²`, and the functor. Ocneanu's compactness
argument (Theorem 4) is replaced by a stability estimate for fields that are flat up to an error,
inside the model. (4) In place of the computations of Proposition 2, the seventeen bounds are counts
of vertical edges of products of connections (`Subfactor.Connection.finrank_hom_le_sum_count`,
`Subfactor.AsaedaHaagerup.bounds`), and the non-zero morphism is an explicit flat field from
`(σ α ᾱ) (σ α ᾱ)` to `α ᾱ σ` with entries in `ℤ[√17]`, whose flatness is checked by evaluation
(`Subfactor.AsaedaHaagerup.field_mem_flat`). -/
theorem exists_isPrincipalGraph_asaedaHaagerup_proved :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (N M : VonNeumannAlgebra H),
      M.IsIIOneFactor ∧ M.IsHyperfiniteB ∧ N.IsIIOneFactor ∧ N ≤ M ∧
        VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal ((5 + Real.sqrt 17) / 2) ∧
        IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
          PointedGraph.asaedaHaagerup ∧
        IsDualPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
          PointedGraph.asaedaHaagerupDual := by
  obtain ⟨S⟩ := conn.nonempty_sectorModel isConnected_graph one_lt_β
  have hfin : ∀ c d : ConnCat graph, Module.Finite ℂ (c ⟶ d) :=
    fun c d => Connection.finite_hom isConnected_graph c d
  obtain ⟨H, _, _, _, N, R, hNR, hN, hR, hyp, hidx, Φ, _, _, _, _, _, hm⟩ :=
    SectorModel.exists_subfactor.{u} S hfin bounds.hom_unit_G
  have hidx' : VonNeumannAlgebra.jonesIndex N R = ENNReal.ofReal ((5 + Real.sqrt 17) / 2) := by
    rw [hidx]
    exact congrArg ENNReal.ofReal dim_conn_mul_self
  obtain ⟨hRf, hRinf, τ, hτ⟩ := hR
  have hfinidx : VonNeumannAlgebra.jonesIndex N R ≠ ⊤ := by
    rw [hidx']
    exact ENNReal.ofReal_ne_top
  obtain ⟨n, b₀, hb⟩ :=
    VonNeumannAlgebra.exists_isQuasiBasis_of_jonesIndex_ne_top hRf hNR hτ hfinidx
  have hE : IsExpectation N R (VonNeumannAlgebra.traceExpectation N τ) :=
    hτ.isExpectation_traceExpectation hNR
  have hEτ : ∀ x ∈ R, τ (VonNeumannAlgebra.traceExpectation N τ x) = τ x := fun x hx =>
    hτ.traceExpectation_trace hNR hx
  have hH : Nontrivial H := nontrivial_of_isTrace hτ
  obtain ⟨r, hr⟩ := hb.exists_sum_eq_smul_one hRf hE
  have hr' : ∑ j, b₀ j * star (b₀ j) = (((r : ℝ) : ℂ)) • (1 : H →L[ℂ] H) := hr
  have hidx'' := jonesIndex_eq_of_isQuasiBasis_of_isFactor hN.1 hE hτ hEτ hb hr'
  have h17 : (0 : ℝ) < (5 + Real.sqrt 17) / 2 := by positivity
  have hreq : (r : ℝ) = (5 + Real.sqrt 17) / 2 := by
    have h1 : ENNReal.ofReal (r : ℝ) = ENNReal.ofReal ((5 + Real.sqrt 17) / 2) :=
      hidx''.symm.trans hidx'
    rwa [ENNReal.ofReal_eq_ofReal_iff r.coe_nonneg h17.le] at h1
  rw [hreq] at hr'
  obtain ⟨-, hΓ, hΓ'⟩ := isFactorB_and_isPrincipalGraph_asaedaHaagerup N R hN.1 hτ hE hEτ hb
    hr' Φ hfin (ConnCat.trace graph) (fun _ _ f g => ConnCat.trace_comp_comm graph f g)
    (fun _ _ f hf => ConnCat.exists_trace_comp_ne_zero graph f hf)
    algebraObj flipObj hm nonempty_flipObj_tensor_flipObj_iso bounds
  exact ⟨H, _, _, _, N, R, ⟨hRf, hRinf, τ, hτ⟩, hyp, hN, hNR, hidx', hΓ, hΓ'⟩

/-- **Subfactors of finite depth with index `(5 + √13) / 2` and `(5 + √17) / 2`** (Asaeda and
Haagerup); proved.

Route: the source states this in its abstract as the sum of its Theorems 1 and 2, whose
subfactors it builds inside the hyperfinite factor from string algebras. Here, for `d = 13` the
subfactor is the one of `Subfactor.exists_isPrincipalGraph_haagerup_proved` (Theorem 1). For
`d = 17` the inclusion of `Subfactor.exists_isPrincipalGraph_asaedaHaagerup_proved` (Theorem 2)
is carried to the given hyperfinite factor of type II₁ by the uniqueness of that factor (Murray
and von Neumann), through `Subfactor.exists_le_of_isHyperfinite`. In both cases the principal
graph is a graph on finitely many vertices, which is what finite depth asks. -/
theorem exists_isFiniteDepth_jonesIndex_eq_proved {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (R : VonNeumannAlgebra H) (hR : R.IsIIOneFactor)
    (hyp : R.IsHyperfiniteB) (d : ℕ) (hd : d = 13 ∨ d = 17) :
    ∃ N : VonNeumannAlgebra H, N ≤ R ∧ N.IsIIOneFactor ∧
      IsFiniteDepth (Subalgebra.comap R.toSubalgebra.val N.toSubalgebra) ∧
      VonNeumannAlgebra.jonesIndex N R = ENNReal.ofReal ((5 + Real.sqrt d) / 2) := by
  rcases hd with rfl | rfl
  · obtain ⟨N, hN, hNf, hidx, hΓ, -⟩ := exists_isPrincipalGraph_haagerup_proved R hR hyp
    exact ⟨N, hN, hNf, ⟨_, inferInstance, _, hΓ⟩, by simpa using hidx⟩
  · obtain ⟨H₀, _, _, _, N₀, M₀, hM₀, hyp₀, hN₀, hle, hidx, hΓ, hΓ'⟩ :=
      exists_isPrincipalGraph_asaedaHaagerup_proved.{0}
    obtain ⟨N, hN, hNf, hidx', hΓN, -⟩ := exists_le_of_isHyperfinite hle hM₀ hyp₀ hN₀
      PointedGraph.asaedaHaagerup PointedGraph.asaedaHaagerupDual hΓ hΓ' R hR hyp
    exact ⟨N, hN, hNf, ⟨_, inferInstance, _, hΓN⟩, by simpa using hidx'.trans hidx⟩

end Subfactor
