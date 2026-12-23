import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.Code
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Planar

/-!
# Layouts of families containing cut systems are planar

## Main results

* `CodeValue.IsCurveLayout.isPlanarPair`: the code of a layout of two transverse families of
  curves, each containing a maximal cut system, cuts into planar pieces along either family.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.CodeValue

variable {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F] [ConnectedSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]

/-- The code of a layout of families containing cut systems is planar. -/
theorem IsCurveLayout.isPlanarPair {o : ManifoldOrientation (𝓡 2) F} {m m' n : ℕ}
    {a : Fin m → SimpleClosedCurve (𝓡 2) F} {b : Fin m' → SimpleClosedCurve (𝓡 2) F}
    {L : Layout m' m n} (h : IsCurveLayout o a b L)
    (ha : Pairwise fun i j => Disjoint (a i).range (a j).range)
    (hb : Pairwise fun i j => Disjoint (b i).range (b j).range)
    (hab : ∀ i j, (a j).IsTransverse (b i)) (hA : ContainsCutSystem a) (hB : ContainsCutSystem b) :
    L.code.IsPlanarPair := by
  obtain ⟨L', h', hI, hr, hr', hs⟩ := h.exists_normalised
  exact ((h'.isCrossingCode hI).isPlanarPair (c := L'.code) ha hb hab hA hB).of_isRotated
    (Layout.isSimple_code L') (fun i => (hr i).symm) (fun j => (hr' j).symm) hs.symm

end Canon.CodeValue

end
