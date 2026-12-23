/-
Quantum representations of mapping class groups of coloured surfaces, in operator form.
-/
import Canon.QuantumRep.OperatorSpace
import Canon.Surface.MappingClassGroup
import Canon.Lemmas.QuantumRep.Induced

/-!
# Quantum representations of mapping class groups

Let `S` be an oriented surface with a set `P` of marked points, and let every boundary component
and every marked point carry a colour.  At a root of unity `A`, the Witten–Reshetikhin–Turaev
theory gives a finite-dimensional vector space `V` on which the mapping classes preserving the
colours act projectively.

This file records the projective action through the operators: a mapping class acts on
`QuantumRep.OperatorSpace` by moving links, and this is the conjugation by its projective
action on `V`.  The action by moving links is defined for every non-zero complex number `A`.

## Main definitions

* `QuantumRep.rep o P A c d φ`: the action on the operator space of a mapping class `φ` that
  preserves the colours of the marked points.
-/

open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The quantum representation of the mapping class group of the coloured marked surface
`(S, P)` at the parameter `A`, in operator form.  It sends a mapping class `φ` to the unique linear
automorphism of the operator space that maps the class of every framed link `L` to the class of its
image under `f × id`, for every representative `f` of `φ`
(`QuantumRep.existsUnique_linearEquiv_operatorSpace`).  By the hypothesis these `f` preserve the
colours `d` of the marked points; every `φ` is allowed when there are no marked points or all have
the same colour.  The other classes change the colouring, and with it the space of the theory.

This is the action of the theory on its vector space `V`, up to a scalar.  At a primitive `2p`-th
root of unity `A`, with `3 ≤ p`, this is a theorem for connected surfaces coloured by the theory:
the operator space is `End V`, and `φ` acts on it by the conjugation with its operator on `V`
(`FurtherNotions.QuantumAction.exists_equiv_end_rep_eq_conj`; with colours
`exists_equiv_end_rep_eq_conj` and `exists_equiv_end_rep_eq_conj_of_boundary` in
`FurtherNotions.PointAction`).

See more: freedman-walker-wang p.10
See more: freedman-walker-wang p.3
Convention: V_h up to its scalar (the source's action is projective), as C ↦ V_h C V_h⁻¹ on End(V(Y)) = V(Y ⊔ −Y): this is the source's action of h ⊔ h on V(Y ⊔ −Y), which moves its spanning set Z(Y × I, L) by L ↦ (h × id)(L); boundary: the summand l = (c, d), h preserving the colours l (the hypothesis). -/
def rep [T2Space S] (o : Manifold.Orientation I S) (P : Set S) (A : ℂˣ)
    (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ) (φ : Surface.Mod o P)
    (hφ : ∀ f : Surface.diffeoGroup o P, (QuotientGroup.mk f : Surface.Mod o P) = φ →
      ∀ p ∈ P, d ((↑f : S ≃ₜ S) p) = d p := by simp) :
    OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d :=
  Exists.choose (ExistsUnique.exists
    (show ∃! T : OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d,
        ∀ f : Surface.diffeoGroup o P, (QuotientGroup.mk f : Surface.Mod o P) = φ →
          ∀ L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
            shadow L' = Prod.map (f : S ≃ₜ S) id '' shadow L →
              T (OperatorSpace.mk o P A c d L) = OperatorSpace.mk o P A c d L'
      from existsUnique_linearEquiv_operatorSpace o P A c d φ hφ))

end QuantumRep
