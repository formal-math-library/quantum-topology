/-
Classes of relative cocycles, and the connecting homomorphism of a pair of spaces.
-/
import Canon.AlgebraicTopology.RelativeSum

/-!
# The connecting homomorphism of a pair

For a pair `(X, S)` of a space and a subset, a relative cocycle has a class in the relative singular
cohomology, and a class of the subspace `S` has a coboundary, a class of the pair of the next
degree.  The homomorphisms induced by maps of pairs are in the file
`Canon.Published3.Topology.RelativeCohomologyMap`.

## Main definitions

* `Published2.RelativeCohomology.cocycleClass R X A S n`: the class of a relative cocycle.
* `Published2.RelativeCohomology.connecting R X A S n`: the connecting homomorphism
  `H^n(S; A) → H^(n+1)(X, S; A)`.
-/

universe u v w

open AlgebraicTopology

noncomputable section

namespace Published2.RelativeCohomology

variable (R : Type w) [CommRing R] (X : Type u) [TopologicalSpace X]
  (A : Type v) [AddCommGroup A] [Module R A]

/-- The **class of a relative cocycle**: the quotient homomorphism from the singular `n`-cocycles
of `X` that vanish on the singular simplices of the subset `S` to the relative cohomology
`H^n(X, S; A)`.  It is onto, and its kernel consists of the coboundaries of cochains that vanish
on the singular simplices of `S`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.29; Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.27.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §73.4, Definition and Observation after Lemma
73.12; Anschütz, Lecture notes on étale cohomology, Definition 2.14 -/
def cocycleClass (S : Set X) (n : ℕ) :
    relativeCocycles R X A S n →ₗ[R] relativeCohomology R X A S n :=
  Submodule.mkQ _

/-- The coboundary of the extension by zero of a cocycle of the subspace `S` is a relative
cocycle of `(X, S)`. -/
private theorem coboundary_extend_mem_cocycles (S : Set X) (n : ℕ)
    (ψ : singularCocyclesB R ↥S A n) :
    singularCoboundary R X A n
        (singularCochainExtend R A n ((ContinuousMap.id X).restrict S) ψ.1) ∈
      relativeCocycles R X A S (n + 1) := by
  refine ⟨LinearMap.mem_ker.2 ?_, singularCoboundary_sq_apply R X A n _⟩
  rw [singularCochainMap_singularCoboundary,
    singularCochainMap_singularCochainExtend n _ Subtype.val_injective]
  exact ψ.2

/-- The coboundary of the extension by zero of a coboundary of the subspace `S` is a relative
coboundary of `(X, S)`. -/
private theorem coboundary_extend_mem_coboundaries (S : Set X) (n : ℕ)
    {ψ : singularCochain ↥S A n} (hψ : ψ ∈ singularCoboundariesB R ↥S A n) :
    singularCoboundary R X A n
        (singularCochainExtend R A n ((ContinuousMap.id X).restrict S) ψ) ∈
      relativeCoboundaries R X A S (n + 1) := by
  cases n with
  | zero =>
    rw [show ψ = 0 from hψ, map_zero, map_zero]
    exact Submodule.zero_mem _
  | succ m =>
    obtain ⟨ζ, rfl⟩ := hψ
    refine ⟨singularCochainExtend R A (m + 1) ((ContinuousMap.id X).restrict S)
        (singularCoboundary R ↥S A m ζ) -
      singularCoboundary R X A m
        (singularCochainExtend R A m ((ContinuousMap.id X).restrict S) ζ),
      LinearMap.mem_ker.2 ?_, ?_⟩
    · rw [map_sub, singularCochainMap_singularCoboundary,
        singularCochainMap_singularCochainExtend (m + 1) _ Subtype.val_injective,
        singularCochainMap_singularCochainExtend m _ Subtype.val_injective, sub_self]
    · rw [map_sub, singularCoboundary_sq_apply, sub_zero]

/-- The **connecting homomorphism** `δ : H^n(S; A) → H^(n+1)(X, S; A)` in the long exact cohomology
sequence of the pair `(X, S)`: the class of a cocycle `ψ` of the subspace `S` goes to the class of
the coboundary of a cochain of `X` that extends `ψ`, here of the one that is zero on the singular
simplices of `X` outside `S`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.30; Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.32.
See more: Friedl, Algebraic Topology I–VI (lecture notes), Lemma 73.15(3) and Remark; Michor, Topics in
Differential Geometry, 11.16 -/
def connecting (S : Set X) (n : ℕ) :
    singularCohomologyB R ↥S A n →ₗ[R] relativeCohomology R X A S (n + 1) :=
  Submodule.mapQ _ _
    (((singularCoboundary R X A n).comp
      ((singularCochainExtend R A n ((ContinuousMap.id X).restrict S)).comp
        (singularCocyclesB R ↥S A n).subtype)).codRestrict _
          (coboundary_extend_mem_cocycles R X A S n))
    fun _ hψ => coboundary_extend_mem_coboundaries R X A S n hψ

end Published2.RelativeCohomology
