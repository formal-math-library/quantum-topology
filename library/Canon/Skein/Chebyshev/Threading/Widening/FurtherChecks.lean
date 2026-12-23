import Canon.Skein.Chebyshev.Threading

noncomputable section

namespace ChebyshevThreadingFurtherChecks

open Set SurfaceFramedLink Kauffman
open scoped Manifold ContDiff

section Even

variable {X : Type*} [TopologicalSpace X]

/-- An even simple diagram has a finite geometric intersection number with every simple loop. -/
theorem geometricIntersection_ne_top_of_isEven {L : FramedLink (X × Ioo (-1 : ℝ) 1)}
    (h : Surface.IsEvenSimpleDiagram (⋃ k, range (core L k))) {β : Set X}
    (hβ : Surface.IsSimpleClosedCurve β) :
    geometricIntersection (⋃ k, range (core L k)) β ≠ ⊤ := by
  obtain ⟨n, hn, -⟩ := h.2 β hβ
  exact hn.trans_ne (ENat.natCast_ne_top n)

/-- An even simple diagram meets every simple loop evenly. -/
theorem geometricIntersection_toNat_cast_eq_zero_of_isEven {L : FramedLink (X × Ioo (-1 : ℝ) 1)}
    (h : Surface.IsEvenSimpleDiagram (⋃ k, range (core L k))) {β : Set X}
    (hβ : Surface.IsSimpleClosedCurve β) :
    ((geometricIntersection (⋃ k, range (core L k)) β).toNat : ZMod 2) = 0 := by
  obtain ⟨n, hn, h0⟩ := h.2 β hβ
  rw [show geometricIntersection (⋃ k, range (core L k)) β = n from hn, ENat.toNat_natCast, h0]

end Even

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H}
  (F : Type*) [TopologicalSpace F] [ChartedSpace H F] [IsManifold 𝓝 ∞ F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod 𝓘(ℝ, ℝ)) (F × Ioo (-1 : ℝ) 1)) (R : Type*)
  [CommRing R] (A : Rˣ)

end ChebyshevThreadingFurtherChecks
