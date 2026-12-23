import Canon.Skein.QuantumTrace.Basic
import Canon.Skein.Stated.Gluing
import Canon.Skein.Surface.Transport
import Canon.Topology.Knot.Khovanov.Basic
import Canon.NumberTheory.BernoulliPolynomials
import Canon.Topology.Knot.FiniteType.Vassiliev
import Canon.Topology.ThreeManifold.HomologySphere.Vogel


noncomputable section

open Set unitInterval CategoryTheory
open scoped Manifold

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)
local notation "𝔸" => Circle × Icc (-1 : ℝ) 1
local notation "ℳ" => ModelWithCorners.prod (ModelWithCorners.prod (𝓡 1) (𝓡∂ 1)) (𝓡∂ 1)

namespace CombinatorialTriangulation

variable (Δ : CombinatorialTriangulation)

def balancedKernel (N : ℕ) : AddSubgroup Δ.balancedMaps :=
  LinearMap.BilinForm.leftKernelMod
    (Δ.weilPetersson.compl₁₂ Δ.balancedMaps.subtype Δ.balancedMaps.subtype) N

end CombinatorialTriangulation

def annulusIOHandleFoot (outer : Bool) (w : I) : 𝔸 :=
  (Circle.exp (((w : ℝ) - 1 / 2) / 4), ⟨cond outer 1 (-1), by cases outer <;> norm_num⟩)

def annulusIOHandleGlue (x y : 𝔸 ⊕ (I × I)) : Prop :=
  ∃ (outer : Bool) (w : I), x = .inl (annulusIOHandleFoot outer w) ∧ y = .inr (cond outer 1 0, w)

def AnnulusIOPuncturedTorus : Type := Quot annulusIOHandleGlue

namespace AnnulusIOPuncturedTorus

instance : TopologicalSpace AnnulusIOPuncturedTorus :=
  inferInstanceAs (TopologicalSpace (Quot annulusIOHandleGlue))

def ofAnnulus : C(𝔸, AnnulusIOPuncturedTorus) :=
  ⟨fun p => Quot.mk _ (.inl p), continuous_quot_mk.comp continuous_inl⟩

def handle : C(I × I, AnnulusIOPuncturedTorus) :=
  ⟨fun p => Quot.mk _ (.inr p), continuous_quot_mk.comp continuous_inr⟩

def coreRibbon : Set (AnnulusIOPuncturedTorus × Icc (-1 : ℝ) 1) :=
  {x | ∃ s t : I, (handle (t, ½), ⟨(FramedLink.band s : ℝ) - 1 / 2, by
    constructor <;> linarith [(FramedLink.band s).2.1, (FramedLink.band s).2.2]⟩) = x}

def IsClosure (K : RelativeFramedLink ℳ (annulusIOEnd false) (annulusIOEnd true))
    (K' : FramedLink (AnnulusIOPuncturedTorus × Icc (-1 : ℝ) 1)) : Prop :=
  K'.ribbon = Prod.map ofAnnulus id '' K.ribbon ∪ coreRibbon

end AnnulusIOPuncturedTorus

namespace Kauffman

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {IT : ModelWithCorners ℝ E H} {T : Type*} [TopologicalSpace T]
  [ChartedSpace H T] [IsManifold IT ((⊤ : ℕ∞) : WithTop ℕ∞) T] [SecondCountableTopology T]
  [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation ℳ (𝔸 × Icc (-1 : ℝ) 1)) (φ : T ≃ₜ AnnulusIOPuncturedTorus)
  (oT : ManifoldOrientation (IT.prod (𝓡∂ 1)) (T × Icc (-1 : ℝ) 1)) (R : Type*) [CommRing R]
  (A : Rˣ)

structure AnnulusIOClosureMap where
  toLinearMap : annulusIOSkeinModule o R A →ₗ[R]
    skeinModule (T × Icc (-1 : ℝ) 1) oT R A
  compatible : ∀ β ∈ SkeinCube.orientedCharts o, ∃ β' ∈ SkeinCube.orientedCharts oT,
    (((φ.symm : C(AnnulusIOPuncturedTorus, T)).comp AnnulusIOPuncturedTorus.ofAnnulus).prodMap
      (ContinuousMap.id (Icc (-1 : ℝ) 1))).comp β ∈ isotopicBalls (T × Icc (-1 : ℝ) 1) β'
  map_closure : ∀ K (K' : FramedLink (T × Icc (-1 : ℝ) 1)),
    AnnulusIOPuncturedTorus.IsClosure K (K'.map (φ.prodCongr (Homeomorph.refl _))) →
    toLinearMap (Submodule.Quotient.mk (.single (Quot.mk _ K) 1)) =
      Submodule.Quotient.mk (.single (Quot.mk _ K') 1)

end Kauffman
