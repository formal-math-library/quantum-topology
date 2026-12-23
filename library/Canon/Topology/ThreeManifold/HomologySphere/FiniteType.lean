import Canon.Topology.ThreeManifold.HomologySphere.Surgery
import Canon.Topology.MappingClassGroup.Torelli
import Canon.Geometry.Manifold.Instances.OpenInterval


open Set Topology CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

variable {X : Type} [TopologicalSpace X]

def ContinuousMap.loopChain (γ : C(Circle, X)) : (TopCat.of X).SingularChain 1 :=
  Finsupp.single ((TopCat.toSSetObjEquiv (TopCat.of X) _).symm
    (γ.comp (Circle.exp.comp ⟨fun p => 2 * Real.pi * p.1 1,
      continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)⟩))) 1

namespace FramedLink

variable (L : FramedLink X)

def tubeComplement : Set X :=
  (⋃ k, L.toFun k '' {x | (x.2.1 : ℝ) ∈ Ioo 0 1 ∧ (x.2.2 : ℝ) ∈ Ioo 0 1})ᶜ

def SurgeryGlueIn (g : L.ι → Circle × Circle → Circle × Circle) :
    L.tubeComplement ⊕ (Σ _ : L.ι, Metric.closedBall (0 : ℂ) 1 × Circle) →
      L.tubeComplement ⊕ (Σ _ : L.ι, Metric.closedBall (0 : ℂ) 1 × Circle) → Prop :=
  fun a b => ∃ (k : L.ι) (ζ θ : Circle) (h : _),
    a = .inl ⟨L.toFun k ((g k (ζ, θ)).1, (g k (ζ, θ)).2.toUnitSquare), h⟩ ∧
      b = .inr ⟨k, ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩, θ⟩

def IsSurgeryResult {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [FiniteDimensional ℝ EX] [TopologicalSpace HX] {𝓧 : ModelWithCorners ℝ EX HX}
    [ChartedSpace HX X] [IsManifold 𝓧 ∞ X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ EX = 3)] (o : ManifoldOrientation 𝓧 X)
    (g : L.ι → Circle × Circle → Circle × Circle)
    {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
    [TopologicalSpace HY] {𝓨 : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y]
    [ChartedSpace HY Y] [IsManifold 𝓨 ∞ Y] [SecondCountableTopology Y]
    [Fact (Module.finrank ℝ EY = 3)] (o' : ManifoldOrientation 𝓨 Y) : Prop :=
  ∃ h : Quot (L.SurgeryGlueIn g) ≃ₜ Y, ∀ β ∈ SkeinCube.orientedCharts o,
    ∀ hβ : range β ⊆ L.tubeComplement,
    ∀ β' : C(SkeinCube, Y), (∀ p, h (Quot.mk _ (.inl ⟨β p, hβ (mem_range_self p)⟩)) = β' p) →
      ∃ β'' ∈ SkeinCube.orientedCharts o', β' ∈ isotopicBalls Y β''

end FramedLink

abbrev ContinuousMap.homologyMap {Y : Type} [TopologicalSpace Y] (n : ℕ) (f : C(X, Y)) :
    integralSingularHomology n X ⟶ integralSingularHomology n Y :=
  ((singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of (ULift ℤ))).map (TopCat.ofHom f)
theorem EuclideanHalfSpace.secondCountableTopology_of_compactSpace (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [CompactSpace M] :
    SecondCountableTopology M := by
  haveI : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  exact ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
