import Canon.Other.Proofs.Lemmas.TQFT.Collar.Action
import Canon.Other.Proofs.TQFT.BHMV.StateSpace

/-!
# The representation of the skein algebra on a state space

A boundary collar of standard handlebodies makes the skein algebra of their boundary surface act on
the state space, a skein being added near the boundary.

## Main definitions

* `Canon.bhmvRepresentation`: the homomorphism from the skein algebra to the endomorphisms of the
  state space.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [CompactSpace F]
  {o : ManifoldOrientation I F} {genera : List ℕ}
  {c : F × openUnitInterval → standardHandlebodyUnion genera}
  (R : Type*) [CommRing R] (A : Rˣ)
  (hc : IsBoundaryCollar (Skein.thickeningOrientation o) (standardHandlebodyOrientation genera) c)

/-- Exactly one homomorphism sends every link to an operator that it induces through the
collar. -/
theorem existsUnique_algHom_isTQFTOperator :
    ∃! Φ : SkeinAlgebra o R A →ₐ[R] Module.End R (bhmvStateSpace R A genera),
      ∀ L, IsTQFTOperator hc L (Φ (SkeinAlgebra.mk o R A L)) := by
  obtain ⟨Φ, hΦ⟩ := exists_algHom_isTQFTOperator (R := R) (A := A) hc
  refine ⟨Φ, hΦ, fun Ψ hΨ => AlgHom.ext fun x => ?_⟩
  induction x using SkeinAlgebra.induction_on with
  | h0 => rw [map_zero, map_zero]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hmk r L => rw [map_smul, map_smul, (hΨ L).unique (hΦ L)]

/-- The homomorphism by which the skein algebra of a closed surface `F` acts on the state space of
the handlebodies that it bounds through the collar `c`: the class of a framed link `L` of
`F × (0, 1)` acts as the operator that `L` induces. It is the only one with this property
(`existsUnique_algHom_isTQFTOperator`). -/
def bhmvRepresentation : SkeinAlgebra o R A →ₐ[R] Module.End R (bhmvStateSpace R A genera) :=
  (existsUnique_algHom_isTQFTOperator R A hc).choose

/-- A link acts as the operator that it induces through the collar. -/
theorem isTQFTOperator_bhmvRepresentation
    (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :
    IsTQFTOperator hc L (bhmvRepresentation R A hc (SkeinAlgebra.mk o R A L)) :=
  (existsUnique_algHom_isTQFTOperator R A hc).choose_spec.1 L

variable {R A hc} in
/-- An operator induced by a link is the one of the representation. -/
theorem IsTQFTOperator.eq_bhmvRepresentation
    {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    {T : Module.End R (bhmvStateSpace R A genera)} (h : IsTQFTOperator hc L T) :
    T = bhmvRepresentation R A hc (SkeinAlgebra.mk o R A L) :=
  h.unique (isTQFTOperator_bhmvRepresentation R A hc L)

variable {R A} in
/-- The representation is the only homomorphism sending each link to an operator that it induces. -/
theorem eq_bhmvRepresentation_of_isTQFTOperator
    {Φ : SkeinAlgebra o R A →ₐ[R] Module.End R (bhmvStateSpace R A genera)}
    (hΦ : ∀ L, IsTQFTOperator hc L (Φ (SkeinAlgebra.mk o R A L))) :
    Φ = bhmvRepresentation R A hc :=
  (existsUnique_algHom_isTQFTOperator R A hc).choose_spec.2 Φ hΦ

end Canon

end
