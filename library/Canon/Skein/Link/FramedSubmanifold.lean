import Canon.Skein.Algebra.Surface
import Canon.Skein.Link.VerticalPicture
import Canon.Skein.Torus.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.Defs

noncomputable section

open Set unitInterval
open scoped Manifold ContDiff

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

local instance fact_zero_lt_one_real : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

attribute [local instance] SurfaceLink.fintype

variable {M : Type*} [TopologicalSpace M]

namespace SurfaceLink

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

def IsMulticurve (L : SurfaceLink 𝓝 F) : Prop :=
  (∀ k, ¬(L.toFun k).Nullhomotopic ∧ ¬L.IsBoundaryParallel k) ∧
  ∀ k k', k ≠ k' → ¬∃ A : C(Circle × I, F), Function.Injective A ∧
    range (fun θ => A (θ, 0)) = range (L.toFun k) ∧ range (fun θ => A (θ, 1)) = range (L.toFun k')

abbrev Weight (L : SurfaceLink 𝓝 F) : Type := L.ι → ℤ × ℤ

structure WeightedMulticurve (𝓝 : ModelWithCorners ℝ E H) (F : Type*) [TopologicalSpace F]
    [ChartedSpace H F] extends SurfaceLink 𝓝 F where
  isMulticurve : toSurfaceLink.IsMulticurve
  weight : toSurfaceLink.Weight

structure Collar (L : SurfaceLink 𝓝 F) where
  toFun : L.ι → C(Circle × I, F)
  injective : Function.Injective fun p : L.ι × (Circle × I) => toFun p.1 p.2
  core : ∀ j θ, toFun j (θ, ½) = L.toFun j θ

def Collar.torusMap {L : SurfaceLink 𝓝 F} (N : L.Collar) (j : L.ι) :
    C((Circle × Circle) × Ioo (-1 : ℝ) 1, F × Circle) :=
  ⟨fun x => (N.toFun j (x.1.1, ⟨((x.2 : ℝ) + 1) / 2, by linarith [x.2.2.1], by linarith [x.2.2.2]⟩),
    x.1.2), ((N.toFun j).continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      (Continuous.subtype_mk (by fun_prop) _))).prodMk (continuous_snd.comp continuous_fst)⟩

def torusChart : C(SkeinCube, (Circle × Circle) × Ioo (-1 : ℝ) 1) :=
  ⟨fun p => ((Circle.exp (p.1.1 / 8), Circle.exp (p.1.2.1 / 8)), ⟨p.1.2.2 / 8,
    by have := p.2.1.2.2; simp only [Prod.snd_neg, Prod.snd_one] at this; linarith,
    by have := p.2.2.2.2; simp only [Prod.snd_one] at this; linarith⟩),
    ((Circle.exp.continuous.comp (by fun_prop)).prodMk
      (Circle.exp.continuous.comp (by fun_prop))).prodMk (Continuous.subtype_mk (by fun_prop) _)⟩

structure OrientedCollar [FiniteDimensional ℝ E] [IsManifold 𝓝 ∞ F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)] (o : ManifoldOrientation (𝓝.prod (𝓡 1)) (F × Circle))
    (L : SurfaceLink 𝓝 F) where
  collar : L.Collar
  torusMap_mem : ∀ j, ∃ β ∈ SkeinCube.orientedCharts o,
    (collar.torusMap j).comp torusChart ∈ isotopicBalls (F × Circle) β

def Collar.push {L : SurfaceLink 𝓝 F} (N : L.Collar)
    (K : L.ι → FramedLink ((Circle × Circle) × Ioo (-1 : ℝ) 1)) : FramedLink (F × Circle) where
  ι := Σ j, (K j).ι
  toFun a := (N.torusMap a.1).comp ((K a.1).toFun a.2)
  injective := by
    rintro ⟨⟨j, k⟩, x⟩ ⟨⟨j', k'⟩, x'⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    obtain ⟨rfl, h₁⟩ := Prod.mk.inj (@N.injective (j, _) (j', _) h₁)
    obtain ⟨h₃, h₄⟩ := Prod.mk.inj h₁
    have h₅ : (K j).toFun k x = (K j).toFun k' x' := Prod.ext (Prod.ext h₃ h₂)
      (Subtype.ext (by have := congrArg Subtype.val h₄; dsimp only at this; linarith))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (@(K j).injective (k, x) (k', x') h₅)
    rfl

end SurfaceLink

namespace Kauffman

open scoped Classical in
def threadLinkRep {X : Type*} [TopologicalSpace X] (R : Type*) [CommRing R] (P : Polynomial R)
    (K : FramedLink X) : FramedLink X →₀ R :=
  ∑ f ∈ Fintype.piFinset fun _ : K.ι => P.support, Finsupp.single (K.cable f) (∏ k, P.coeff (f k))

def normalizedTorusSkeinRep (R : Type*) [CommRing R] (A : Rˣ) (a b : ℤ) :
    FramedLink ((Circle × Circle) × Ioo (-1 : ℝ) 1) →₀ R :=
  (((-1 : Rˣ) ^ (a + b) * A ^ (-(a * b)) : Rˣ) : R) •
    if Int.gcd a b = 0 then Finsupp.single (FramedLink.empty _) 2 else
      threadLinkRep R (Polynomial.Chebyshev.C R (Int.gcd a b))
        ((torusAnnuli (a / Int.gcd a b) (b / Int.gcd a b)).blackboard)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

def weightedSkein [FiniteDimensional ℝ E] [IsManifold 𝓝 ∞ F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)] (o : ManifoldOrientation (𝓝.prod (𝓡 1)) (F × Circle))
    (R : Type*) [CommRing R] (A : Rˣ)
    {L : SurfaceLink 𝓝 F} [DecidableEq L.ι] (w : L.Weight) (N : L.OrientedCollar o) :
    Kauffman.skeinModule (F × Circle) o R A :=
  ∑ f ∈ Fintype.piFinset fun j => (Kauffman.normalizedTorusSkeinRep R A (w j).1 (w j).2).support,
    (∏ j, Kauffman.normalizedTorusSkeinRep R A (w j).1 (w j).2 (f j)) •
      Submodule.Quotient.mk (Finsupp.single (Quot.mk _ (N.collar.push f)) 1)

end Kauffman

