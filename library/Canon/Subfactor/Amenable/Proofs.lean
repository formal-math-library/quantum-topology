import Canon.Subfactor.Amenable.Statements
import Canon.Subfactor.Witnesses.GraphNormIndex
import Canon.Lemmas.Subfactor.PrincipalGraphUnique
import Canon.Lemmas.Subfactor.UnitBimodule
import Canon.Lemmas.VonNeumann.SimpleFactor
import Canon.Lemmas.LambdaLattice.PrincipalGraph
import Canon.Lemmas.Published5.LatticePrincipalGraph
import Canon.Lemmas.Subfactor.FiniteIndexModule
import Canon.Published5.LatticePrincipalGraph

/-!
# The norm of the principal graph and the index: proof

The source states the fact without proof. For a subfactor `N ≤ M` of finite index the proof here
is algebraic. The tensor powers `M ⊗_N ⋯ ⊗_N M` are semisimple `N`-`N` bimodules, and their
simple sub-bimodules have scalar endomorphisms and a positive rank as right modules over `N`;
the ranks of the `N`-`N` bimodules, and those of the `N`-`M` bimodules divided by `√[M : N]`,
form a positive vector `d` on the vertices of the principal graph with `A d ≤ √[M : N] d`, and
with equality when the graph is finite. For a λ-lattice the vector is given by the traces of the
minimal projections. The inequality also holds for a λ-lattice without a trace, and there the vector
is given by the growth of the dimensions of the irreducible representations; that is the last
theorem
of this file.
-/

open scoped ENNReal

namespace Subfactor

open scoped TensorProduct
open MulOpposite

universe u v w

/-- A subalgebra `N` of a complex algebra `M` that is a simple ring, over which `M` is finitely
generated projective, has a principal graph: the
unit bimodule `N` is then irreducible, the vertices are the isomorphism classes of the
irreducible `N`-`N` and `N`-`M` sub-bimodules of the tensor powers of `M` over `N`, each
labelled by a bimodule of its class, and the base vertex is the class of `N`. -/
theorem exists_isPrincipalGraph_of_isSimpleRing {M : Type u} [Ring M] [Algebra ℂ M]
    (N : Subalgebra ℂ M) (hN : IsSimpleRing N) (hfin : Module.Finite N M ∧ Module.Projective N M) :
    ∃ (V : Type u) (Γ : PointedGraph V), IsPrincipalGraph N Γ := by
  have h₀ : Label.IsIrreducible (Sum.inl (unitSubBimodule N N N) : Label N N) :=
    TensorPowerSucc.isSimpleModule_span_of_isSimpleRing N N hN
  let s : Setoid {L : Label N N // L.IsIrreducible} :=
    ⟨fun L L' => L.1.Iso L'.1, fun L => Label.iso_refl L.1, fun h => Label.iso_symm h,
      fun h h' => Label.iso_trans h h'⟩
  refine ⟨Quotient s,
    ⟨fun v w => (Quotient.out v).1.edges (Quotient.out w).1, fun v w => Label.edges_comm _ _,
      Quotient.mk s ⟨_, h₀⟩⟩,
    hfin, fun v => (Quotient.out v).1,
    ⟨fun v => (Quotient.out v).2, fun v w h => ?_, fun L hL => ?_,
      fun v w => rfl⟩, ?_⟩
  · rw [← Quotient.out_eq v, ← Quotient.out_eq w]
    exact Quotient.sound h
  · exact ⟨Quotient.mk s ⟨L, hL⟩, Label.iso_symm (Quotient.mk_out (s := s) ⟨L, hL⟩)⟩
  · exact Quotient.mk_out (s := s) ⟨_, h₀⟩

/-- **The squared norm of the principal graph and the index.** For a subfactor `N ≤ M` of
factors of type II₁ of finite index with principal graph `Γ`, `‖Γ‖² ≤ [M : N]`, with equality
and amenability at finite depth; likewise for a standard λ-lattice.

Route: the source states the fact without proof; the proof here is the usual one with the dimensions
of the bimodules as a Perron–Frobenius vector, in algebraic form. Existence of the principal graph:
a factor of type II₁ is a simple ring (`VonNeumannAlgebra.IsIIOneFactor.isSimpleRing_comap`), so the
bimodule `N` is irreducible and the classes of irreducible sub-bimodules of the tensor powers form a
principal graph (`Subfactor.exists_isPrincipalGraph_of_isSimpleRing`). Subfactor:
`Subfactor.exists_algebraic_data` gives the trace of `M`, the expectation `E` of `M` onto `N` that
preserves it, and a Pimsner–Popa basis `b` with `∑ b b⋆ = [M : N]`.
`Subfactor.isRankedSemisimple_tensorPowerSucc`: every tensor power `M ⊗_N ⋯ ⊗_N M` is a finite
direct sum of simple `N`-`N` sub-bimodules with scalar endomorphisms and a positive rank as right
`N`-modules; for this, `Subfactor.exists_model_tensorPowerSucc` gives the tensor power a finite
right dual basis over `N` in which left multiplication is a star-homomorphism of finite index of `N`
into matrices over `N`, `VonNeumannAlgebra.exists_simple_decomposition` (through
`MatrixAmplification.IsFiniteIndexHom.exists_simple_decomposition`) splits its unit into minimal
projections of the relative commutant, and
`MatrixAmplification.exists_simple_submodules_of_ofMatrix` (through
`Subfactor.exists_simple_decomposition_of_leftMatrix`) turns these into the simple sub-bimodules.
`Subfactor.TensorPowerSucc.isRankedSemisimple_top` passes to `N`-`M` bimodules by averaging over the
basis. `Subfactor.TensorPowerSucc.graphNorm_le_sqrt_of_isPrincipalGraph`: with the weights `rank T`
on `N`-`N` bimodules and `rank S / √[M : N]` on `N`-`M` bimodules, Frobenius reciprocity
(`Subfactor.TensorPowerSucc.finrank_restrictRight_eq_finrank_induce`) and
`rank (T ⊗_N M) = [M : N] rank T` (`Subfactor.TensorPowerSucc.hasRightRank_induce`) give
`A d ≤ √[M : N] d`, with equality on a finite graph; Schur's test `FinsuppOpNorm.le_ofReal_of_pos`
and `FinsuppOpNorm.eq_ofReal_of_pos_eigenvector` turn this into the norm. Two labellings of the
principal graph have the same vertices (`Subfactor.IsLabelling.exists_equiv`), so a principal graph
of a subfactor of finite depth is finite. λ-lattice: `LambdaLattice.graphNorm_principalGraph_sq_le`,
`LambdaLattice.graphNorm_principalGraph_of_hasFiniteDepth` and
`LambdaLattice.isAmenable_of_hasFiniteDepth`, with the traces of the minimal projections as weights.
Departures: the weights are algebraic ranks (traces of dual bases) of algebraic bimodules, not von
Neumann dimensions of Hilbert bimodules. -/
theorem sq_graphNorm_le_jonesIndex_proved :
    (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (N M : VonNeumannAlgebra H), N.IsIIOneFactor → M.IsIIOneFactor → N ≤ M →
        VonNeumannAlgebra.jonesIndex N M ≠ ⊤ →
        (∃ (V : Type u) (Γ : PointedGraph V),
          IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) Γ) ∧
        ∀ (V : Type v) (Γ : PointedGraph V),
          IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) Γ →
          Γ.graphNorm ^ 2 ≤ VonNeumannAlgebra.jonesIndex N M ∧
            (IsFiniteDepth (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) →
              Γ.graphNorm ^ 2 = VonNeumannAlgebra.jonesIndex N M ∧ IsAmenable N M)) ∧
      ∀ (𝔄 : Type w) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
        (L : LambdaLattice 𝔄), L.IsStandard →
        L.principalGraph.graphNorm ^ 2 ≤ ENNReal.ofReal (L.modulus ^ 2) ∧
          (L.HasFiniteDepth →
            L.principalGraph.graphNorm ^ 2 = ENNReal.ofReal (L.modulus ^ 2) ∧ L.IsAmenable) := by
  refine ⟨fun H _ _ _ N M hN hM hNM hidx =>
    ⟨exists_isPrincipalGraph_of_isSimpleRing _ (hN.isSimpleRing_comap hNM)
      (VonNeumannAlgebra.finite_and_projective_comap_of_jonesIndex_ne_top hNM hidx),
      fun V Γ hΓ => ?_⟩,
    fun 𝔄 _ _ _ _ L _ =>
    ⟨L.graphNorm_principalGraph_sq_le, fun h =>
      ⟨by rw [L.graphNorm_principalGraph_of_hasFiniteDepth h, ENNReal.ofReal_pow L.modulus_pos.le],
        L.isAmenable_of_hasFiniteDepth h⟩⟩⟩
  exact sq_graphNorm_le_jonesIndex_of_isPrincipalGraph hN hM hNM hidx hΓ

/-- **The squared norm of the principal graph of a λ-lattice without a trace.** The principal graph
`Γ` of a standard λ-lattice of commuting squares with `λ⁻¹ = d²` has `‖Γ‖² ≤ d²`, also when no trace
is preserved by its expectations, as for the standard invariant of a subfactor that is not extremal.
The weights that bound the norm are `∑ N, dim_v (A 0 N) / c ^ N` for `c > d`. -/
theorem sq_graphNorm_latticePrincipalGraph_le {𝔄 : Type w} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] (L : CommutingSquareLattice 𝔄) (hL : L.IsStandard) :
    (Published5.latticePrincipalGraph L).graphNorm ^ 2 ≤ ENNReal.ofReal (L.modulus ^ 2) :=
  Published5.LatticeGraph.sq_graphNorm_projectionGraph_le L hL _

end Subfactor
