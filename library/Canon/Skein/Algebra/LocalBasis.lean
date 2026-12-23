import Canon.Skein.Triangulation.Realization
import Canon.Skein.Torus.Basic
import Canon.Skein.Pants.Triangular
import Canon.Skein.Chebyshev.Threading
import Canon.Skein.Algebra.FillingDiagram
import Canon.Skein.Link.Basic
import Canon.Skein.Triangulation.LeadTerm
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Homology.BifunctorFlip
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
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
import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.Linear.FunctorCategory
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
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Quotient.Linear
import Mathlib.CategoryTheory.Quotient.Preadditive
import Mathlib.CategoryTheory.Subobject.ArtinianObject
import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Sets.Compacts


noncomputable section

open Set unitInterval SurfaceFramedLink CombinatorialTriangulation
open scoped Manifold ContDiff

local notation "𝕀" => Ioo (-1 : ℝ) 1
local notation "D²" => Metric.closedBall (0 : ℂ) 1

def CombinatorialTriangulation.residue (Δ : CombinatorialTriangulation) (N : ℕ)
    (f : Δ.Edge → ℕ) : Δ.Edge → ZMod N :=
  fun e => f e

namespace Kauffman

section

variable {Δ : CombinatorialTriangulation} {n : ℕ}
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold 𝓝 ∞ F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod 𝓘(ℝ, ℝ)) (F × 𝕀)) (R : Type*) [CommRing R] (A : Rˣ)

def leadTermFiltration (T : Δ.IdealRealization F) (idx : Δ.Edge ≃ Fin n) (D : simpleDiagrams F) :
    Submodule R (SkeinAlgebra F o R A) :=
  Submodule.span R {x | ∃ L, IsSimpleDiagram L ∧
    T.diagramKey idx (Quot.mk _ L) ≤ T.diagramKey idx D.1 ∧ SkeinAlgebra.of F o R A L = x}

def SkeinAlgebra.residue (T : Δ.IdealRealization F) (idx : Δ.Edge ≃ Fin n)
    (b : Module.Basis (simpleDiagrams F) R (SkeinAlgebra F o R A))
    (_hb : ∀ c, b c = SkeinAlgebra.of F o R A c.1.out) (x : SkeinAlgebra F o R A) (hx : x ≠ 0) :
    Δ.Edge → ZMod (orderOf (A ^ 4)) :=
  Δ.residue _ fun e => ofLex ((b.repr x).support.sup'
    (Finsupp.support_nonempty_iff.2 (b.repr.map_ne_zero_iff.2 hx)) (T.diagramKey idx ·.1)) (idx e)

open scoped Classical in
def SkeinAlgebra.trace (B : Module.Basis (simpleDiagrams F) R (SkeinAlgebra F o R A))
    (_hB : ∀ c K l, IsPrimitive K → (∀ k, 0 < l k) → Quot.mk _ (K.cable l) = c.1 →
      B c = SkeinAlgebra.ofSkeinModule F o R A
        (threadComponents _ o R A K fun k => Polynomial.Chebyshev.C R (l k : ℤ))) :
    SkeinAlgebra F o R A →ₗ[R] SkeinAlgebra F o R A :=
  let s := {c : simpleDiagrams F | ∃ K l, IsPrimitive K ∧ (∀ k, 0 < l k) ∧
    Quot.mk _ (K.cable l) = c.1 ∧ ∀ k, orderOf (A ^ 4) ∣ l k}
  Finsupp.linearCombination R B ∘ₗ (Finsupp.supported R R s).subtype ∘ₗ
    Finsupp.restrictDom R R s ∘ₗ B.repr.toLinearMap

def SkeinAlgebra.tracePairing (B : Module.Basis (simpleDiagrams F) R (SkeinAlgebra F o R A))
    (hB : ∀ c K l, IsPrimitive K → (∀ k, 0 < l k) → Quot.mk _ (K.cable l) = c.1 →
      B c = SkeinAlgebra.ofSkeinModule F o R A
        (threadComponents _ o R A K fun k => Polynomial.Chebyshev.C R (l k : ℤ))) :
    SkeinAlgebra F o R A →ₗ[R] SkeinAlgebra F o R A →ₗ[R] SkeinAlgebra F o R A :=
  (LinearMap.mul R (SkeinAlgebra F o R A)).compr₂ (SkeinAlgebra.trace o R A B hB)

def SkeinAlgebra.traceGramDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Module.Basis (simpleDiagrams F) R (SkeinAlgebra F o R A))
    (hB : ∀ c K l, IsPrimitive K → (∀ k, 0 < l k) → Quot.mk _ (K.cable l) = c.1 →
      B c = SkeinAlgebra.ofSkeinModule F o R A
        (threadComponents _ o R A K fun k => Polynomial.Chebyshev.C R (l k : ℤ)))
    (v : ι → SkeinAlgebra F o R A)
    (hv : ∀ i j, tracePairing o R A B hB (v i) (v j) ∈ Subring.center (SkeinAlgebra F o R A)) :
    Subring.center (SkeinAlgebra F o R A) :=
  (Matrix.of fun i j => (⟨_, hv i j⟩ : Subring.center (SkeinAlgebra F o R A))).det

section Pants

def pantsSubalgebra (P : PantsDecomposition 𝓝 F) : Subring (SkeinAlgebra F o R A) :=
  Subring.closure (Subring.center (SkeinAlgebra F o R A) ∪ {x | ∃ i, ∃ (K : FramedLink (F × 𝕀))
    (k : K.ι), (∀ j, j = k) ∧ IsVertical K ∧ (Function.uncurry (core K)).Injective ∧
      range (core K k) = range (P.toFun i) ∧ SkeinAlgebra.of F o R A K = x})

end Pants

end

end Kauffman

open scoped Classical in
def TwicePuncturedSphere.punctures : Finset (ClosedSurface 0) :=
  {Quotient.mk _ ⟨0, by simp only [Metric.mem_closedBall, dist_self, zero_le_one]⟩,
    Quotient.mk _ ⟨1, by simp only [Metric.mem_closedBall, dist_zero_right, norm_one, le_refl]⟩}

abbrev TwicePuncturedSphere : Type := FiniteTypeSurface 0 TwicePuncturedSphere.punctures

def TwicePuncturedSphere.core : C(Circle, TwicePuncturedSphere) :=
  have h₁ (θ : Circle) : (θ : ℂ) / 2 ∈ D² := by
    simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_div, Circle.norm_coe,
      Complex.norm_ofNat, half_le_self_iff, zero_le_one]
  have h₂ (θ : Circle) : (Quotient.mk _ ⟨(θ : ℂ) / 2, h₁ θ⟩ : ClosedSurface 0) ∉
      TwicePuncturedSphere.punctures := by
    simp only [TwicePuncturedSphere.punctures, Finset.mem_insert, Finset.mem_singleton,
      Canon.Skein.polygonCode, Canon.Skein.polygonEdgeCode,
      Quotient.eq, Setoid.ker_def, Circle.coe_ne_zero, Circle.norm_coe, Complex.arg_one,
      Complex.arg_zero, Complex.norm_div, Complex.norm_ofNat, Int.fract_zero, Nat.floor_zero,
      Nat.zero_div, Nat.zero_mod, Order.lt_two_iff, Sum.inl.injEq, div_eq_zero_iff, eq_self,
      half_lt_self_iff, ite_false, ite_true, lt_self_iff_false, mul_zero, norm_one, norm_zero,
      sub_zero, zero_div, zero_lt_one, two_ne_zero, reduceCtorEq, or_self, not_false_eq_true]
  have h₃ : Continuous fun θ : Circle => (Quotient.mk _ ⟨(θ : ℂ) / 2, h₁ θ⟩ : ClosedSurface 0) :=
    continuous_quot_mk.comp ((continuous_subtype_val.div_const 2).subtype_mk h₁)
  ⟨fun θ => ⟨_, h₂ θ⟩, h₃.subtype_mk h₂⟩
