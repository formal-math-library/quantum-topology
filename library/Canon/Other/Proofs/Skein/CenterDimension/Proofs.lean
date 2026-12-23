import Canon.Other.Proofs.Lemmas.Skein.Center.DimensionOfCurves
import Canon.Other.Proofs.Lemmas.Skein.PantsSystem.Exists
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.EndLoops
import Canon.Other.Proofs.Lemmas.Skein.QuantumCommutation.Noncommuting
import Canon.Other.Proofs.Skein.SkeinAlgebra
import Canon.Other.Proofs.Algebra.CenterSpectrum
import Canon.Other.Proofs.Manifold.Surface.FiniteType
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Proof of the dimension formula over the centre

The loops round the punctures and a pants system of disjoint loops with partners give the
dimension.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

/-- On the surface `F_{g,p}` of negative Euler characteristic, at a root of unity `ζ` with `m` the
order of `ζ⁴`, the centre of the skein algebra is a domain and the dimension over it is
`m ^ (6g - 6 + 2p)`, times `2 ^ (2g)` when four divides the order of `ζ`.
Route: the basis of simple diagrams is
`Skein.BandModel.exists_basis_flatLift_of_isFiniteTypeSurface`, its coordinates and the filtration
with their lead terms `Skein.BandModel.exists_diagramData`, their number
`StandardFaces.Data.dim_eq_of_isPuncturedClosedSurface`, the central threading
`SkeinAlgebra.exists_isChebyshevThreading`, the count of lattice points
`StandardFaces.Data.rankOverCenter_eq_prod` and, when four divides the order,
`StandardFaces.Data.rankOverCenter_eq_prod_of_isGraded`. Departure: the centre is not determined
first, and closed surfaces are not treated apart by Dehn–Thurston coordinates; the lower bound
comes from a pants system (`IsPuncturedClosedSurface.exists_pantsSystem`), whose loops satisfy
cubic relations with their partners (`Skein.exists_cubic_partners`). When four divides the order,
the part of class zero for the parities of winding is twisted from `-1`
(`Skein.BandModel.IsBandGraph.exists_fourthRootTwist`). -/
theorem rankOverCenter_skeinAlgebra_proved (g p : ℕ) (hneg : (2 : ℤ) - 2 * g - p < 0)
    (F : Type*) [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] (hF : IsPuncturedClosedSurface g p F)
    (o : ManifoldOrientation (𝓡 2) F) (ζ : ℂˣ) (hζ : IsOfFinOrder ζ) :
    IsDomain (Subring.center (SkeinAlgebra o ℂ ζ)) ∧
    (¬4 ∣ orderOf ζ → rankOverCenter (SkeinAlgebra o ℂ ζ) =
        ((orderOf (ζ ^ 4) ^ (6 * g + 2 * p - 6) : ℕ) : Cardinal)) ∧
      (4 ∣ orderOf ζ → rankOverCenter (SkeinAlgebra o ℂ ζ) =
        ((2 ^ (2 * g) * orderOf (ζ ^ 4) ^ (6 * g + 2 * p - 6) : ℕ) : Cardinal)) := by
  have := hF.t2Space
  have := hF.connectedSpace
  obtain ⟨x⟩ : Nonempty F := inferInstance
  have := hF.pathConnectedSpace x
  obtain ⟨b, hb⟩ :=
    Skein.BandModel.exists_basis_flatLift_of_isFiniteTypeSurface o hF.isFiniteTypeSurface ℂ ζ
  have hind : LinearIndependent ℂ fun q : Multicurve (𝓡 2) F =>
      SkeinAlgebra.mk o ℂ ζ (Quot.out q).flatLift := by
    rw [show (fun q : Multicurve (𝓡 2) F => SkeinAlgebra.mk o ℂ ζ (Quot.out q).flatLift) = b from
      funext fun q => (hb (Quot.out q)).symm.trans (congrArg b (Quot.out_eq q))]
    exact b.linearIndependent
  obtain ⟨P, hPp, hP, hPloop, hPb⟩ :=
    hF.exists_peripheralLoops o (by simp only [surfaceEulerChar]; omega)
  obtain ⟨c, d, hc, hcb, hdb, hcd, honce, htwice⟩ :=
    hF.exists_pantsSystem o (by omega : 3 ≤ 2 * g + p)
  refine SkeinAlgebra.rankOverCenter_of_curves hneg hF hζ P hPp hP hPloop hPb c d hc hcb hdb hcd
    (fun i => ⟨(honce i).1, ncard_eq_one.1 (honce i).2⟩) fun i => ?_
  obtain ⟨ht, s₀, s₁, t₀, t₁, hs, htt, h₀, h₁, h, hsign, hw⟩ := htwice i
  exact QuantumCommutation.skein_mul_ne_and_exists_commute_quadratic o (y₀ := ⟨x, trivial⟩) hind ht
    hs htt h₀ h₁ h hsign (hw _)

end Canon

end
