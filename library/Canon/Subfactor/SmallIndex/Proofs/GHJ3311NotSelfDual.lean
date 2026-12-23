import Canon.Lemmas.LambdaLattice.CommutingSquaresTracial
import Canon.Lemmas.LambdaLattice.Dual
import Canon.Lemmas.SmallIndexSubfactors.GHJ.NotSelfDual.Graph
import Canon.Subfactor.SmallIndex.Proofs.Foundations.GraphTransport
import Canon.Subfactor.SmallIndex.Proofs.GHJ3311

/-!
# The 3311 subfactor is not self-dual

A standard invariant of an extremal inclusion with a dual isomorphic to itself comes from a
tracial λ-lattice isomorphic to its dual, and no such lattice has index `3 + √3` and principal
graph 3311.

## Main statements

* `SmallIndexSubfactors.isomorphic_dual_of_haveDual`: self-duality read on the lattice.
* `SmallIndexSubfactors.not_haveDual_of_isPrincipalGraph_ghj3311`: non-self-duality.
* `SmallIndexSubfactors.exists_ghj3311_not_selfDual`: the model with this property.
-/

open Subfactor

namespace SmallIndexSubfactors

universe u

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- The tracial λ-lattice of a self-dual inclusion is isomorphic to its dual. -/
theorem isomorphic_dual_of_haveDual {L : LambdaLattice 𝔄}
    (hL : IsStandardInvariant N M L.toCommutingSquareLattice)
    (h : HaveDualStandardInvariants N M N M) : L.Isomorphic L.dual := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, G, G', hG, hG', hd⟩ := h
  obtain ⟨ψ, hψ, hmem, hsurj, he, -⟩ := hd.congr (standardInvariant_isomorphic hG hL)
    (standardInvariant_isomorphic hG' hL)
  have hto : ∀ x, ψ x ∈ L.dualCarrier := fun x => by
    obtain ⟨n, hn⟩ := L.exists_mem_alg x
    exact ⟨n + 1, (hmem 0 n x).1 hn⟩
  let f : 𝔄 →⋆ₐ[ℂ] L.dualCarrier :=
    { toFun := fun x => ⟨ψ x, hto x⟩
      map_one' := Subtype.ext (map_one ψ)
      map_mul' := fun x y => Subtype.ext (map_mul ψ x y)
      map_zero' := Subtype.ext (map_zero ψ)
      map_add' := fun x y => Subtype.ext (map_add ψ x y)
      commutes' := fun c => Subtype.ext (AlgHomClass.commutes ψ c)
      map_star' := fun x => Subtype.ext (map_star ψ x) }
  have hbij : Function.Bijective f := by
    refine ⟨fun x y hxy => hψ (congrArg Subtype.val hxy), fun y => ?_⟩
    obtain ⟨n, hn⟩ := y.2
    obtain ⟨x, hx⟩ := hsurj 0 n _ (L.alg_mono 1 n 1 (n + 1) le_rfl (by omega) hn)
    exact ⟨x, Subtype.ext hx⟩
  let φ : 𝔄 ≃⋆ₐ[ℂ] L.dualCarrier := StarAlgEquiv.ofBijective f hbij
  have halg : ∀ i j x, x ∈ L.alg i j ↔ φ x ∈ L.dual.alg i j := fun i j x => hmem i j x
  refine LambdaLattice.map_eq_of_forall_mem_iff φ halg (fun j => ?_) ▸ L.isomorphic_map φ
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [L.e_zero, L.dual.e_zero, map_zero]
  · exact Subtype.ext ((he j hj).trans (L.dual_e hj).symm)

/-- **An inclusion of index `3 + √3` with principal graph 3311 is not self-dual.** -/
theorem not_haveDual_of_isPrincipalGraph_ghj3311 (hext : IsExtremal N M)
    (hidx : VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (3 + √3))
    (hΓ : VonNeumannAlgebra.IsPrincipalGraph N M PointedGraph.ghj3311) :
    ¬ HaveDualStandardInvariants N M N M := fun h => by
  obtain ⟨𝔅, i₁, i₂, i₃, i₄, L, hst, hL, heq⟩ := exists_lambdaLattice_of_isExtremal hext
  rw [hidx, ENNReal.ofReal_eq_ofReal_iff (by positivity) (sq_nonneg _)] at heq
  exact GHJ.not_isomorphic_dual_of_graph hst heq.symm ((isPrincipalGraph_iff_lattice hL).1 hΓ)
    (isomorphic_dual_of_haveDual hL h)

/-- **The 3311 subfactor, with both graphs and not self-dual.** -/
theorem exists_ghj3311_not_selfDual :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (N M : VonNeumannAlgebra H), IsExtremal N M ∧
        VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (3 + √3) ∧
        N.IsPrincipalGraph M PointedGraph.ghj3311 ∧
        N.IsDualPrincipalGraph M PointedGraph.ghj3311 ∧
        ¬ HaveDualStandardInvariants N M N M := by
  obtain ⟨H, i₁, i₂, i₃, N, M, -, -, -, -, hext, hidx, hP, hD⟩ := exists_ghj3311.{u}
  exact ⟨H, i₁, i₂, i₃, N, M, hext, hidx, hP, hD,
    not_haveDual_of_isPrincipalGraph_ghj3311 hext hidx hP⟩

end SmallIndexSubfactors
