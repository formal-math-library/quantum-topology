import Canon.Skein.Torus.LoopClass

noncomputable section

open Set Topology LaurentPolynomial Real Manifold

local notation "𝕀" => Ioo (-1 : ℝ) 1
local notation "D²" => Metric.closedBall (0 : ℂ) 1

def laurentSquare {R : Type*} [CommRing R] : R[T;T⁻¹] →+* R[T;T⁻¹] := eval₂ C (isUnit_T 2).unit

namespace FourHoledSphere

def IsEncircling (v : Fin 4 ↪ ClosedSurface 0) (s : Finset (Fin 4))
    (K : FramedLink (FiniteTypeSurface 0 (Finset.univ.map v) × 𝕀)) : Prop :=
  SurfaceFramedLink.IsSimpleDiagram K ∧ Fintype.card K.ι = 1 ∧ ∀ k, ∃ e : D² → ClosedSurface 0,
    IsEmbedding e ∧ e '' {z | ‖(z : ℂ)‖ = 1} = Subtype.val '' range (SurfaceFramedLink.core K k) ∧
    ∀ j, v j ∈ range e ↔ j ∈ s

end FourHoledSphere

namespace Kauffman

variable {R : Type*} [CommRing R]

/-- `K` is a simple diagram whose only component runs along the `(a, b)` curve of the torus. -/
def IsCurveOnTorus (a b : ℤ) (K : FramedLink ((Circle × Circle) × 𝕀)) : Prop :=
  SurfaceFramedLink.IsSimpleDiagram K ∧ Fintype.card K.ι = 1 ∧
    ∀ k, range (SurfaceFramedLink.core K k) = range fun z : Circle ↦ (z ^ a, z ^ b)

structure TorusFourHoledSphereMono
    (o : ManifoldOrientation (SmoothTorus.model.prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × 𝕀))
    (v : Fin 4 ↪ ClosedSurface 0)
    {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [TopologicalSpace H₂] {IF : ModelWithCorners ℝ E₂ H₂}
    {F : Type*} [TopologicalSpace F] [ChartedSpace H₂ F]
    [IsManifold IF ((⊤ : ℕ∞) : WithTop ℕ∞) F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E₂ = 2)]
    (φ : F ≃ₜ FiniteTypeSurface 0 (Finset.univ.map v))
    (o' : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (F × 𝕀))
    (s : Fin 4 → R[T;T⁻¹]) where
  a : Fin 4 → FramedLink (F × 𝕀)
  isBoundaryKnot_a : ∀ i, FourHoledSphere.IsBoundaryKnot v i
    (SurfaceFramedLink.transport φ (a i))
  x : Fin 3 → FramedLink (F × 𝕀)
  isEncircling_x : ∀ j, FourHoledSphere.IsEncircling v (![{0, 1}, {1, 2}, {0, 2}] j)
    (SurfaceFramedLink.transport φ (x j))
  intersection_x : ∀ j k, j ≠ k → diagramIntersection (Quot.mk _ (x j)) (Quot.mk _ (x k)) = 2
  toRingHom : SkeinAlgebra (Circle × Circle) o R[T;T⁻¹] (isUnit_T (R := R) 1).unit →+*
    RingQuot fun b c : SkeinAlgebra F o' R[T;T⁻¹] (isUnit_T (R := R) 1).unit ↦
      ∃ i, b = SkeinAlgebra.of _ o' _ _ (a i) ∧ c = algebraMap _ _ (s i)
  map_algebraMap : ∀ r : R[T;T⁻¹], toRingHom (algebraMap _ _ r) = algebraMap _ _ (laurentSquare r)
  map_x : ∀ K, IsCurveOnTorus 1 0 K → toRingHom (SkeinAlgebra.of _ o _ _ K) =
    RingQuot.mkRingHom _ (SkeinAlgebra.of _ o' _ _ (x 0))
  map_y : ∀ K, IsCurveOnTorus 0 1 K → toRingHom (SkeinAlgebra.of _ o _ _ K) =
    RingQuot.mkRingHom _ (SkeinAlgebra.of _ o' _ _ (x 1))
  map_z : ∀ K, IsCurveOnTorus 1 1 K → toRingHom (SkeinAlgebra.of _ o _ _ K) =
    RingQuot.mkRingHom _ (SkeinAlgebra.of _ o' _ _ (x 2))
  injective : Function.Injective toRingHom

variable (R) in
abbrev valuesP : Fin 4 → R[T;T⁻¹] := FourHoledSphere.boundarySolution (isUnit_T (R := R) 1).unit

def valuesP' (i : {i : R // i * i = -1}) : Fin 4 → R[T;T⁻¹] := ![0, 0, 0, C i.1 * (T 2 - T (-2))]

end Kauffman
