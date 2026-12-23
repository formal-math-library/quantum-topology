import Canon.Other.Proofs.Lemmas.Category.Modular.ConformedTrivialCentre
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Exists
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Signature
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BrodaValue
import Canon.Other.Proofs.Manifold.BordismSignature
import Canon.Other.Proofs.Manifold.IntegralForm
import Canon.Other.Proofs.QuantumInvariant.Broda

/-!
# Broda's invariant of a category with trivial Müger centre

For a ribbon fusion category with trivial Müger centre and a root `D` of its dimension, every
Kirby diagram of a closed connected oriented 4-manifold gives `(p⁺/D) ^ σ`, where `σ` is the
signature of the manifold.

## Main results

* `Canon.brodaFormula_eq_of_isKirbyDiagram`
* `Canon.exists_hasSignature_isBrodaValue_iff`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace Canon

universe w v u

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Finite (SimpleClass C)]
  (hC : HasTrivialMuegerCentre C) {D : k} (hD : D ^ 2 = sphericalDim k C)
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {o : ManifoldOrientation (𝓡 4) M}

include hC hD

/-- The number of Broda's formula at every Kirby diagram of a manifold of signature `n` is the
power of the central charge by `n`. -/
theorem brodaFormula_eq_of_isKirbyDiagram {L : SpatialFramedLink}
    {S : Finset (Fin L.numComponents)} (hL : L.IsKirbyDiagram S o) {m : ℕ}
    {d : SlicedTangle (Fin m) (SlicedTangle.NoCoupon (Fin m)) [] []} (hd : d.IsComponentLabelled)
    (hrep : d.linkDiagram.RepresentsFramed L) {n : ℤ} (hn : HasSignature o n) :
    brodaFormula k C D L d hd = (gaussSum k C / D) ^ n := by
  have : IsModularCategory k C := ⟨isUnit_sMatrix_of_hasTrivialMuegerCentre k C hC⟩
  obtain ⟨U, N, hU, hU0, hLN, hUN⟩ := hL.2.1
  rw [(hL.hasSignature_iff n).1 hn, brodaFormula_eq_zpow_signature hD hU hU0 hLN hUN hd hrep]
  rfl

/-- A closed connected oriented smooth 4-manifold has a signature `n`, and its only Broda value
is the power of the central charge by `n`. -/
theorem exists_hasSignature_isBrodaValue_iff [ConnectedSpace M]
    (o : ManifoldOrientation (𝓡 4) M) :
    ∃ n : ℤ, HasSignature o n ∧ ∀ x : k, IsBrodaValue k C D o x ↔ x = (gaussSum k C / D) ^ n := by
  obtain ⟨L, S, hL⟩ := exists_isKirbyDiagram o
  have hn := (hL.hasSignature_iff _).2 rfl
  refine ⟨_, hn, fun x => ⟨?_, fun hx => ?_⟩⟩
  · rintro ⟨-, -, L', S', m, d, hd, hL', hrep, rfl⟩
    exact brodaFormula_eq_of_isKirbyDiagram k C hC hD hL' hd hrep hn
  · obtain ⟨d, hd⟩ := L.exists_isNumberedDiagram
    exact ⟨hD.trans (kirbyHopfValue_eq_sphericalDim k C hC).symm,
      isFourConformed_of_hasTrivialMuegerCentre k C hC, L, S, _, d, hd.isComponentLabelled, hL,
      hd.representsFramed, hx.trans (brodaFormula_eq_of_isKirbyDiagram k C hC hD hL
        hd.isComponentLabelled hd.representsFramed hn).symm⟩

end Canon

end
