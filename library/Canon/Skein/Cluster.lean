import Canon.RingTheory.ClusterAlgebra.QuantumSeed
import Canon.Skein.Stated.Diagram
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Spectrum.Maximal.Defs

noncomputable section

open LinearMap.BilinForm
open scoped Manifold

open Set unitInterval

variable {V B : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace B] {J : ModelWithCorners ℝ V B}

variable {M : Type*}
  [TopologicalSpace M] [ChartedSpace B M]

namespace ArcMarkedSurface

variable (X : ArcMarkedSurface J M) [FiniteDimensional ℝ V]
  [IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M] [SecondCountableTopology M]
  [Fact (Module.finrank ℝ V = 2)]

def IsCornerArcEnumeration
    (θ : ManifoldOrientation (J.prod (𝓡∂ 1)) (M × Icc (-1 : ℝ) 1)) {r : ℕ}
    (a : Fin r → X.Tangle) : Prop :=
  ∃ e : Fin r ≃ X.Edge, ∃ f : Fin r → X.Edge,
    ∀ i, (a i).IsCornerArc θ (f i) (e i)

variable {X} in
def Tangle.IsReducedFor (T : X.Tangle)
    (θ : ManifoldOrientation (J.prod (𝓡∂ 1)) (M × Icc (-1 : ℝ) 1)) {r : ℕ}
    (a : Fin r → X.Tangle) (w : Fin r → ℕ) : Prop :=
  X.IsCornerArcEnumeration θ a ∧ ∀ i, w i = 0 ∨
    ∀ (x y : X.Edge), (a i).IsCornerArc θ x y → ∀ j,
      ¬IsCornerCurve θ x y
        ⟨fun t =>
          (T.arc j
            ((⟨1 / 2, by norm_num, by norm_num⟩ : I),
              t, (⟨1 / 2, by norm_num, by norm_num⟩ : I))).1,
          by fun_prop⟩ ∧
      ¬IsCornerCurve θ x y
        ((⟨fun t =>
          (T.arc j
            ((⟨1 / 2, by norm_num, by norm_num⟩ : I),
              t, (⟨1 / 2, by norm_num, by norm_num⟩ : I))).1,
          by fun_prop⟩ :
            C(I, M)).comp ⟨σ, continuous_symm⟩)

end ArcMarkedSurface

namespace Kauffman

open ArcMarkedSurface

variable (X : ArcMarkedSurface J M)
  [FiniteDimensional ℝ V] [IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [SecondCountableTopology M]
  [Fact (Module.finrank ℝ V = 2)]

variable (θ : ManifoldOrientation (J.prod (𝓡∂ 1)) (M × Icc (-1 : ℝ) 1))
  (K : Type*) [CommRing K] (u : Kˣ)

def MullerSkeinAlgebra.cornerArcs :
    Set (MullerSkeinAlgebra X θ K u) :=
  {v | ∃ x : X.Edge, ∃ y : X.Edge, ∃ g : X.Tangle,
    g.IsCornerArc θ x y ∧ v = MullerSkeinAlgebra.of X θ K u g}

end Kauffman
