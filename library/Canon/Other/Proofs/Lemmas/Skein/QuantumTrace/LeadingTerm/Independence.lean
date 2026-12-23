import Canon.Other.Proofs.Lemmas.Algebra.LeadingTerm.UnitLead
import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.UnitLead
import Canon.Other.Proofs.Skein.Stated.Reduced

/-!
# Müller diagrams are independent in the reduced algebra

A linear map of the reduced stated skein algebra to a quantum torus that gives every diagram of
Müller's basis a unit lead, such that diagrams with one lead have one class, sends the basis to
linearly independent elements over any commutative ring.
-/

noncomputable section

namespace Canon.Skein.ReducedStatedSkeinAlgebra

open BasedQuantumTorus

variable {S : MarkedSurface} {R : Type*} [CommRing R] {u : Rˣ} {ι : Type*} [Fintype ι]
  {v : Rˣ} {L : Matrix ι ι ℤ}

/-- The images of Müller's basis under a linear map that gives its diagrams unit leads that
determine their classes are independent. -/
theorem linearIndepOn_map_signedMullerBasis
    (φ : ReducedStatedSkeinAlgebra S u →ₗ[R] BasedQuantumTorus v L)
    (expo : StatedTangle S.punctured → ι → ℤ)
    (hlead : ∀ α : StatedTangle S.punctured, α.IsMullerDiagram →
      HasUnitLead (φ (mk S u α)) (expo α))
    (hexpo : ∀ α α' : StatedTangle S.punctured, α.IsMullerDiagram → α'.IsMullerDiagram →
      expo α = expo α' → mk S u α = mk S u α') :
    LinearIndepOn R φ (signedMullerBasis S u) := by
  choose a ha he using fun x : signedMullerBasis S u => x.2
  refine (basis v L).linearIndependent_of_isUnit_lead (m := fun x => expo (a x)) (fun x y h => ?_)
    (fun x => ?_) fun x b hb => ?_
  · exact Subtype.ext ((he x).trans ((hexpo _ _ (ha x) (ha y) h).trans (he y).symm))
  · simpa only [he x] using (hlead _ (ha x)).1
  · exact (hlead _ (ha x)).2 b (by simpa only [he x] using hb)

end Canon.Skein.ReducedStatedSkeinAlgebra
