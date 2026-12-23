import Canon.Skein.Algebra.Stacking
import Canon.RingTheory.Filtration.AssociatedGraded
import Canon.Skein.Stated.Basic


noncomputable section

open Set
open scoped Manifold

local notation "𝕀" => Ioo (-1 : ℝ) 1

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)
local notation "D²" => Metric.closedBall (0 : ℂ) 1

namespace ArcMarkedSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {S : ArcMarkedSurface 𝓝 F}

def Tangle.arcDiagram (L : S.Tangle) (a : L.κ) : C(unitInterval, F) :=
  ⟨fun t => (L.arc a (½, t, ½)).1, by fun_prop⟩

def Tangle.diagram (L : S.Tangle) : Set F :=
  (⋃ k, range (L.link.coreProjection k)) ∪ ⋃ a, range (L.arcDiagram a)

def Tangle.IsSimpleDiagram (L : S.Tangle) : Prop :=
  L.link.HasVerticalBand ∧ (∀ a s t, (L.arc a (FramedLink.band s, t, ½)).1 = L.arcDiagram a t) ∧
    Function.Injective (Sum.elim (fun p : L.link.ι × Circle => L.link.coreProjection p.1 p.2)
      fun p : L.κ × unitInterval => L.arcDiagram p.1 p.2) ∧
    (∀ k, ¬Surface.BoundsDisk (range (L.link.coreProjection k))) ∧
    ∀ a b, ¬∃ e : D² → F, Topology.IsEmbedding e ∧
      range (L.arcDiagram a) ⊆ e '' {z | ‖(z : ℂ)‖ = 1} ∧
      e '' {z | ‖(z : ℂ)‖ = 1} ⊆ range (L.arcDiagram a) ∪ range (S.edge b)

def Tangle.intersectionWeight (C : Finset (Set F)) (L : S.Tangle) : ℕ∞ :=
  ∑ c ∈ C, ⨅ L' : S.Tangle, ⨅ _ : L.Isotopic L' ∧ L'.IsSimpleDiagram, (c ∩ L'.diagram).encard

end ArcMarkedSurface

namespace Kauffman

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  (S : ArcMarkedSurface 𝓝 F) [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)) (R : Type*) [CommRing R]
  (ω : Rˣ)

def StatedSkeinAlgebra.intersectionFiltration (C : Finset (Set F)) (n : ℕ) :
    Submodule R (StatedSkeinAlgebra S o R ω) :=
  Submodule.span R (StatedSkeinAlgebra.of S o R ω ''
    {L : S.StatedTangle | L.IsSimpleDiagram ∧ L.intersectionWeight C ≤ n})

end Kauffman

namespace Module.Basis

variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

def supPairing (b : Basis ι R M) (μ : ι → ι → ℕ) (x y : M) : ℕ :=
  (b.support x).sup fun i => (b.support y).sup fun j => μ i j

def supPairingFiltration (b : Basis ι R M) (μ : ι → ι → ℕ) (x : M) (i : ℕ) : Submodule R M where
  carrier := {y | b.supPairing μ x y ≤ i}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, supPairing, Finset.sup_le_iff]
    intro k _ j hj
    simp only [support, map_zero, Finsupp.support_zero, Finset.notMem_empty] at hj
  add_mem' {y z} hy hz := by
    simp only [Set.mem_ofPred_eq, supPairing, Finset.sup_le_iff] at hy hz ⊢
    intro k hk j hj
    simp only [support, map_add, Finsupp.mem_support_iff, Finsupp.add_apply] at hj
    by_cases hyj : b.repr y j = 0
    · rw [hyj, zero_add] at hj
      exact hz k hk j (Finsupp.mem_support_iff.2 hj)
    · exact hy k hk j (Finsupp.mem_support_iff.2 hyj)
  smul_mem' r {y} hy := by
    simp only [Set.mem_ofPred_eq, supPairing, Finset.sup_le_iff] at hy ⊢
    intro k hk j hj
    simp only [support, map_smul, Finsupp.mem_support_iff, Finsupp.smul_apply] at hj
    refine hy k hk j (Finsupp.mem_support_iff.2 fun h => hj ?_)
    rw [h, smul_zero]

end Module.Basis
