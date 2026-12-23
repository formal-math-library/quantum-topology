import Canon.AlgebraicTopology.SimplicialComplex.ChainComplex
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The simplicial chain complex of a simplicial pair

For a simplicial complex `K` and a subcomplex `L` the relative simplicial chains are the chains of
`K` modulo those of `L`. For a triangulated surface, `L` its boundary and coefficients in the field
with two elements, the relative `q`-chains are the sets of interior `q`-simplices, and the
differential in degree `2` sends a triangle to the set of those of its edges that are interior.

## Main definitions

* `Published2.SimplicialPair.subcomplexChains K L R q`: the `q`-chains of `L` among those of `K`.
* `Published2.SimplicialPair.relativeChainComplex K L R`: the chain complex of the pair `(K, L)`.
-/

universe u v

open CategoryTheory

namespace Published2.SimplicialPair

variable {V : Type u} [LinearOrder V] (K : AbstractSimplicialComplex V)
  (L : PreAbstractSimplicialComplex V) (R : Type v) [Ring R]

/-- The module `C_q(L; R)` of the simplicial **`q`-chains of a subcomplex** `L` of `K`, as a
submodule of the module `C_q(K; R)` of all simplicial `q`-chains of `K`: the chains in which only
the simplices of `L` have a coefficient other than `0`.

Convention: if `L` is not contained in `K`, the simplices common to `L` and `K` are meant.

See more: standard textbooks -/
def subcomplexChains (q : ℕ) : Submodule R ((K.simplicialChainComplex R).X q) :=
  Finsupp.supported R R {s : K.Simplex q | s.vertices ∈ L}

/-- The boundary of a chain of `L` is a chain of `L`. -/
theorem subcomplexChains_le_comap (q : ℕ) : subcomplexChains K L R (q + 1) ≤
    (subcomplexChains K L R q).comap ((K.simplicialChainComplex R).d (q + 1) q).hom := by
  intro c hc
  have hd : ((K.simplicialChainComplex R).d (q + 1) q).hom = K.simplicialBoundaryMap R q :=
    congrArg ModuleCat.Hom.hom (ChainComplex.of_d (fun q => ModuleCat.of R (K.Simplex q →₀ R))
      (fun q => ModuleCat.ofHom (K.simplicialBoundaryMap R q)) q)
  have key (s : K.Simplex (q + 1)) (hs : s.vertices ∈ L) (m : Fin (q + 2)) :
      ((-1) ^ (m : ℕ) : ℤ) • Finsupp.single (s.deleteVertex m) (1 : R) ∈
        Finsupp.supported R R {s : K.Simplex q | s.vertices ∈ L} := by
    refine zsmul_mem (Finsupp.single_mem_supported R _ ?_) _
    exact (L.isRelLowerSet_faces hs).2 (Finset.erase_subset _ _)
      (K.isRelLowerSet_faces (s.deleteVertex m).mem).1
  rw [Submodule.mem_comap, hd]
  exact Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ <|
    Submodule.sum_mem _ fun m _ => key s (hc hs) m

/-- The **relative simplicial chain complex** `C_*(K, L; R) = C_*(K; R) / C_*(L; R)` of a simplicial
complex `K` and a subcomplex `L` with coefficients in a ring `R`: in every degree the simplicial
chains of `K` modulo those of `L`, with the differential induced by the boundary map of `K`.

See more: standard textbooks -/
noncomputable def relativeChainComplex : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of
    (fun q => ModuleCat.of R ((K.simplicialChainComplex R).X q ⧸ subcomplexChains K L R q))
    (fun q => ModuleCat.ofHom ((subcomplexChains K L R (q + 1)).mapQ (subcomplexChains K L R q)
      ((K.simplicialChainComplex R).d (q + 1) q).hom (subcomplexChains_le_comap K L R q)))
    (fun q => ModuleCat.hom_ext (LinearMap.ext fun x => by
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective (subcomplexChains K L R (q + 1 + 1)) x
      exact congrArg (Submodule.Quotient.mk (p := subcomplexChains K L R q)) (congrArg
        (fun f => f.hom c) ((K.simplicialChainComplex R).d_comp_d (q + 1 + 1) (q + 1) q))))

end Published2.SimplicialPair
