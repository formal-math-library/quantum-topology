import Canon.Other.Proofs.Lemmas.LinearAlgebra.CommutingEigenvalues
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.SideAction

/-!
# An operator of a class of finite order has finite order

An operator of the state space that follows a diffeomorphism whose class is represented with finite
order has finite order on the invariant subspace, when it is a product there of operators of finite
order from the action and whatever commutes with the action is diagonal on one basis.

## Main results

* `Canon.QuantumRep.Intertwines.isOfFinOrder_restrict`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Fact (Module.finrank ℝ E = 2)]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {P : Finset M}
  {G : ClosedOrientedManifold 2} {genera : List ℕ}
  {d : G.carrier × openUnitInterval → standardHandlebodyUnion genera}
  {e : puncturedOpens P → G.carrier}
  {R : Type*} [Field R] {A : Rˣ}
  {hd : IsBoundaryCollar (Skein.thickeningOrientation G.orientation)
    (standardHandlebodyOrientation genera) d}
  {he : ContMDiff I (𝓡 2) ∞ e} {hei : Function.Injective e}
  {heo : IsOrientationPreserving (o.restrict (puncturedOpens P)) G.orientation e}
  {c : ↥(P : Set M) → suTwoColours (orderOf (A ^ 4))}
  {W : Submodule R (bhmvStateSpace R A genera)}
  {f : markedDiffeomorphismGroup o (P : Set M)} {U : Module.End R (bhmvStateSpace R A genera)}

/-- An operator following a diffeomorphism that is represented with finite order has finite order
on the invariant subspace, if it is there a product of operators of finite order from the action
and if whatever commutes with the action is diagonal on one basis. -/
theorem Intertwines.isOfFinOrder_restrict [FiniteDimensional R W]
    (h : Intertwines hd he hei heo W f U)
    (hW : ∀ y, ∀ v ∈ W, sideRepresentation R A hd he hei heo y v ∈ W)
    (hc : ∀ (p : ↥(P : Set M)) (γ : SimpleClosedCurve I (puncturedOpens P)),
      γ.IsPeripheralAt (p : M) → ∀ v ∈ W,
        sideRepresentation R A hd he hei heo (SkeinAlgebra.mk _ R A γ.flatLift) v =
          meridianEigenvalue A (c p) • v)
    (hf : MappingClassGroup.mk o _ f ∈ colourPreservingSubgroup o fun p => (c p : ℕ))
    (hρ : IsOfFinOrder (colouredQuantumRepresentation o R A c
      (⟨MappingClassGroup.mk o _ f, hf⟩ : colourPreservingSubgroup o fun p => (c p : ℕ))))
    {ι : Type*} [Finite ι] (b : Module.Basis ι R W)
    (hdiag : ∀ Z : Module.End R W, (∀ x, Commute Z (colouredSideAction hW hc x)) →
      ∀ i, ∃ z : R, Z (b i) = z • b i)
    {S : Set (Module.End R W)} (hS : ∀ T ∈ S, IsOfFinOrder T)
    (hSA : S ⊆ Set.range (colouredSideAction hW hc))
    (hU : U.restrict h.mapsTo ∈ Submonoid.closure S) :
    IsOfFinOrder (U.restrict h.mapsTo) := by
  obtain ⟨N, hN, hρN⟩ := isOfFinOrder_iff_pow_eq_one.1 hρ
  refine Module.End.isOfFinOrder_of_commute b (A := Set.range (colouredSideAction hW hc))
    (fun Z hZ => hdiag Z fun x => hZ _ ⟨x, rfl⟩) hSA hS
    hU hN ?_
  rintro _ ⟨x, rfl⟩
  exact h.commute_pow hW hc hf hρN x

end Canon.QuantumRep

end
