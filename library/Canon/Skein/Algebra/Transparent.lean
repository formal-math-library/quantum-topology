import Canon.Skein.TemperleyLieb.Basic
import Canon.Skein.Chebyshev.Threading
import Canon.Skein.Module.ThreeManifold
import Canon.Skein.SolidTorus.Smooth

import Mathlib.Algebra.Homology.BifunctorFlip
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Bicategory.EqToHom
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Lax
import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Action.Opposites
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Free.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Monoidal.Rigid.Functor
import Mathlib.CategoryTheory.Monoidal.Skeleton
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Subobject.ArtinianObject
import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.Quiver.Covering
import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Subpath
import Mathlib.Topology.VectorBundle.Riemannian

noncomputable section

open Set unitInterval Function Polynomial
open scoped Manifold ContDiff

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)
local notation "𝔸" => Circle × Icc (-1 : ℝ) 1
local notation "ℳ" => ModelWithCorners.prod (ModelWithCorners.prod (𝓡 1) (𝓡∂ 1)) (𝓡∂ 1)

def annulusOOEnd (j : Bool) (s : I) : 𝔸 × Icc (-1 : ℝ) 1 :=
  ((cond j (Circle.exp Real.pi) 1, ⟨1, by norm_num, le_rfl⟩),
    ⟨(FramedLink.band s : ℝ) - cond j 1 0, by
      constructor <;> cases j <;> simp only [cond_false, cond_true, sub_zero] <;>
        linarith [(FramedLink.band s).2.1, (FramedLink.band s).2.2]⟩)

def annulusOOArcRibbon (φ : ℝ) : Set (𝔸 × Icc (-1 : ℝ) 1) :=
  {p | ∃ t s : I, (p.1.1 : Circle) = Circle.exp (φ * t) ∧
    (p.1.2 : ℝ) = 1 - Real.sin (Real.pi * t) ∧ (p.2 : ℝ) = 1 / 2 - t + (|1 - 2 * (t : ℝ)| +
      (1 - |1 - 2 * (t : ℝ)|) / (1 + |φ|)) * (FramedLink.band s - 1 / 2)}

def annulusOOPsiRibbon : Set (𝔸 × Icc (-1 : ℝ) 1) :=
  {p | (p.1.1 = 1 ∧ -3 / 4 ≤ (p.1.2 : ℝ) ∧ 1 / 4 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 3 / 4) ∨
    ((p.1.2 : ℝ) = -3 / 4 ∧ ∃ a ∈ Icc 0 Real.pi, p.1.1 = Circle.exp a ∧
      1 / 4 - a / Real.pi ≤ p.2 ∧ (p.2 : ℝ) ≤ 3 / 4 - a / Real.pi) ∨
    (p.1.1 = Circle.exp Real.pi ∧ -3 / 4 ≤ (p.1.2 : ℝ) ∧ -3 / 4 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ -1 / 4)}

def annulusOOCoreSlab (p : (Circle × Ioo (-1 : ℝ) 1) × Ioo (-1 : ℝ) 1) : 𝔸 × Icc (-1 : ℝ) 1 :=
  ((p.1.1, ⟨p.1.2 / 2, by constructor <;> linarith [p.1.2.2.1, p.1.2.2.2]⟩),
    ⟨p.2 / 4, by constructor <;> linarith [p.2.2.1, p.2.2.2]⟩)

def annulusOOIncl (p : (Circle × Ioo (-1 : ℝ) 1) × Ioo (-1 : ℝ) 1) : 𝔸 × Icc (-1 : ℝ) 1 :=
  ((p.1.1, ⟨p.1.2, p.1.2.2.1.le, p.1.2.2.2.le⟩), ⟨p.2, p.2.2.1.le, p.2.2.2.le⟩)

def AnnulusOOCompatible (o : ManifoldOrientation ℳ (𝔸 × Icc (-1 : ℝ) 1))
    (oA : ManifoldOrientation (OpenAnnulus.model.prod 𝓘(ℝ, ℝ))
      ((Circle × Ioo (-1 : ℝ) 1) × Ioo (-1 : ℝ) 1)) : Prop :=
  ∀ β ∈ SkeinCube.orientedCharts oA, ∃ β' ∈ SkeinCube.orientedCharts o,
    ∃ γ ∈ isotopicBalls (𝔸 × Icc (-1 : ℝ) 1) β', ⇑γ = annulusOOIncl ∘ β

def AnnulusOOStandard (o : ManifoldOrientation ℳ (𝔸 × Icc (-1 : ℝ) 1)) : Prop :=
  ∃ β' ∈ SkeinCube.orientedCharts o,
  (⟨fun p : SkeinCube => ((Circle.exp (p.1.2.1 / 2), ⟨p.1.1 / 2, by
      obtain ⟨⟨h1, -⟩, h4, -⟩ := p.2
      simp only [Prod.fst_neg, Prod.fst_one] at h1 h4
      constructor <;> linarith⟩), ⟨p.1.2.2 / 2, by
      obtain ⟨⟨-, -, h3⟩, -, -, h6⟩ := p.2
      simp only [Prod.snd_neg, Prod.snd_one] at h3 h6
      constructor <;> linarith⟩), by fun_prop⟩ : C(SkeinCube, 𝔸 × Icc (-1 : ℝ) 1)) ∈
    isotopicBalls (𝔸 × Icc (-1 : ℝ) 1) β'

namespace Kauffman

variable (o : ManifoldOrientation ℳ (𝔸 × Icc (-1 : ℝ) 1))
  (oA : ManifoldOrientation (OpenAnnulus.model.prod 𝓘(ℝ, ℝ))
    ((Circle × Ioo (-1 : ℝ) 1) × Ioo (-1 : ℝ) 1)) (R : Type*) [CommRing R] (A : Rˣ)

abbrev annulusOOSkeinModule : Type _ :=
  relativeSkeinModule (𝔸 × Icc (-1 : ℝ) 1) o R A (annulusOOEnd false) (annulusOOEnd true)

open Classical in
def annulusOOArc (φ : ℝ) : annulusOOSkeinModule o R A :=
  if h : ∃ L : RelativeFramedLink ℳ (annulusOOEnd false) (annulusOOEnd true),
    L.ribbon = annulusOOArcRibbon φ then Submodule.Quotient.mk (.single (Quot.mk _ h.choose) 1)
  else 0

def annulusOOU (k : ℕ) : annulusOOSkeinModule o R A :=
  annulusOOArc o R A (if k = 0 then Real.pi else Real.pi - 2 * Real.pi * k)

def annulusOOV (k : ℕ) : annulusOOSkeinModule o R A :=
  annulusOOArc o R A (Real.pi + 2 * Real.pi * k)

open Classical in
def annulusOOAction (_ : AnnulusOOCompatible o oA) (top : Bool) :
    SkeinAlgebra (Circle × Ioo (-1 : ℝ) 1) oA R A →ₗ[R]
      annulusOOSkeinModule o R A →ₗ[R] annulusOOSkeinModule o R A :=
  if h : ∃ f : SkeinAlgebra (Circle × Ioo (-1 : ℝ) 1) oA R A →ₗ[R]
      annulusOOSkeinModule o R A →ₗ[R] annulusOOSkeinModule o R A,
    ∀ (L : FramedLink ((Circle × Ioo (-1 : ℝ) 1) × Ioo (-1 : ℝ) 1))
      (K K' : RelativeFramedLink ℳ (annulusOOEnd false) (annulusOOEnd true)),
      (∀ p ∈ K.ribbon, ∀ q ∈ annulusOOIncl '' L.ribbon, p.1 = q.1 →
        cond top (q.2 < p.2) (p.2 < q.2)) →
      K'.ribbon = K.ribbon ∪ annulusOOIncl '' L.ribbon →
      f (SkeinAlgebra.of _ oA R A L) (Submodule.Quotient.mk (.single (Quot.mk _ K) 1)) =
        Submodule.Quotient.mk (.single (Quot.mk _ K') 1) then h.choose else 0

open Classical in
def annulusOOPsi (_ : AnnulusOOCompatible o oA) :
    SkeinAlgebra (Circle × Ioo (-1 : ℝ) 1) oA R A →ₗ[R] annulusOOSkeinModule o R A :=
  if h : ∃ f : SkeinAlgebra (Circle × Ioo (-1 : ℝ) 1) oA R A →ₗ[R] annulusOOSkeinModule o R A,
    ∀ (L : FramedLink ((Circle × Ioo (-1 : ℝ) 1) × Ioo (-1 : ℝ) 1))
      (L' : RelativeFramedLink ℳ (annulusOOEnd false) (annulusOOEnd true)),
      L'.ribbon = annulusOOPsiRibbon ∪ annulusOOCoreSlab '' L.ribbon →
      f (SkeinAlgebra.of _ oA R A L) = Submodule.Quotient.mk (.single (Quot.mk _ L') 1)
  then h.choose else 0

end Kauffman
