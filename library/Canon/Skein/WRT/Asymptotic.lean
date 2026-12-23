import Canon.Skein.Algebra.Localization
import Canon.Skein.CharacterVariety.Specialization
import Canon.Skein.WRT.SolidTorus
import Canon.Skein.WRT.Representation
import Canon.Topology.ThreeManifold.NonSemisimple.DecoratedSurface
import Canon.Skein.WRT.Asymptotic.SphereHat
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.RingTheory.Nullstellensatz

noncomputable section

open Set Filter Polynomial QuantumSl2 unitInterval
open scoped Manifold ContDiff

universe u

namespace WRT

structure AdmissibleSequence where
  limit : ℚ
  shift : ℚ
  p : ℕ → ℕ
  even : ∀ n, Even (p n)
  strictMono : StrictMono p
  den_eq : ∀ n, (limit + shift / p n).den = p n

namespace AdmissibleSequence

variable (θ : AdmissibleSequence)

def theta (n : ℕ) : ℚ := θ.limit + θ.shift / θ.p n

def root (n : ℕ) : ℂˣ := Kauffman.expPiIUnit (θ.theta n)

def level (n : ℕ) : ℤ := (θ.p n : ℤ) / 2 - 2

end AdmissibleSequence

def asymptoticTrace {M : Type*} [TopologicalSpace M] (tr : (p : ℕ) → FramedLink M →
    AdjoinRoot (cyclotomic (2 * p) ℚ)) (s : ℤ) (L : FramedLink M) : ℂ :=
  limUnder (atTop ⊓ 𝓟 {p | Even p ∧ Nat.Coprime s.natAbs (2 * p)}) fun p =>
    if h : (cyclotomic (2 * p) ℚ).eval₂ (algebraMap ℚ ℂ)
        ((-Complex.exp (Real.pi * Complex.I / p)) ^ s) = 0 then
      AdjoinRoot.lift (algebraMap ℚ ℂ) _ h (tr p L)
    else 0

variable {V E : Type*} [Fintype E] (inc : V → E → ℕ)

def admissibleEdgeFunctions : AddSubgroup (E → ℤ) where
  carrier := {w | ∀ v, Even (∑ e, (inc v e : ℤ) * w e)}
  zero_mem' _ := by
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    exact ⟨0, (add_zero 0).symm⟩
  add_mem' ha hb v := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    exact (ha v).add (hb v)
  neg_mem' ha v := by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    exact (ha v).neg

abbrev AdmissibleEdgeQuotient (b : ℕ+) : Type _ := admissibleEdgeFunctions inc ⧸
  (AddSubgroup.pi univ fun _ => AddSubgroup.zmultiples (Nat.lcm b 2 : ℤ)).addSubgroupOf
    (admissibleEdgeFunctions inc)

end WRT

def FramedLink.IsSurfaceCirclePresentation (L : FramedLink (ℝ × ℝ × ℝ)) (g : ℕ) : Prop :=
  Nat.card L.ι = 2 * g + 1 ∧ L.IsLinkingMatrix 0 ∧ Nonempty (L.surgery ≃ₜ ClosedSurface g × Circle)

def FramedLink.suspension {F : Type*} [TopologicalSpace F] (b : C(Circle × I × I, F))
    (hb : ∀ t, Function.Injective fun y => b (t, y)) : FramedLink (F × Circle) where
  ι := Unit
  toFun _ := ⟨fun x => (b x, x.1), by fun_prop⟩
  injective := by
    rintro ⟨⟨⟩, t, y⟩ ⟨⟨⟩, t', y'⟩ h
    obtain ⟨h1, rfl⟩ := Prod.mk.inj h
    obtain rfl := hb t h1
    rfl

namespace Kauffman

variable {E₃ H₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃]
  [TopologicalSpace H₃] {𝓜 : ModelWithCorners ℝ E₃ H₃}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₃ M] [IsManifold 𝓜 ∞ M]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ E₃ = 3)] (o : ManifoldOrientation 𝓜 M)
  {K : Type*} [Field K] {A : Kˣ}

def coloredSuspension {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H}
    {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold 𝓝 ∞ F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation (𝓝.prod (𝓡 1)) (F × Circle))
    (R : Type*) [CommRing R] (A : Rˣ) (b : C(Circle × I × I, F))
    (hb : ∀ t, Function.Injective fun y => b (t, y)) (n : ℕ+) : skeinModule (F × Circle) o R A :=
  threadComponents _ o R A (FramedLink.suspension b hb) fun _ => Chebyshev.S R ((n : ℕ) - 1 : ℕ)

end Kauffman
variable {r : ℕ} [r.AtLeastTwo]
