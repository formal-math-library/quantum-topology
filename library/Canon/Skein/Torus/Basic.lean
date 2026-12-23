import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic
import Canon.Geometry.Manifold.Instances.TorusAnnulus
import Canon.Skein.Algebra.Kauffman
import Canon.Skein.Surface.SimpleDiagram
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Polynomial.Chebyshev


noncomputable section

open Set unitInterval LaurentPolynomial
open scoped Polynomial
open scoped Manifold ContDiff

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

structure AnnulusSystem (F : Type*) [TopologicalSpace F] where
  ι : Type
  [fintype : Fintype ι]
  toFun : ι → C(Circle × I, F)
  injective : Function.Injective fun p : ι × (Circle × I) => toFun p.1 p.2

attribute [instance] AnnulusSystem.fintype

namespace AnnulusSystem
variable {F : Type*} [TopologicalSpace F] (N : AnnulusSystem F)

def diagram : Set F := ⋃ k, range fun θ => N.toFun k (θ, ½)

def blackboard : FramedLink (F × Ioo (-1 : ℝ) 1) where
  ι := N.ι
  toFun k := ⟨fun x => (N.toFun k (x.1, x.2.1), ⟨(x.2.2 : ℝ) - 1 / 2,
      by linarith [x.2.2.2.1], by linarith [x.2.2.2.2]⟩),
    (N.toFun k).continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
      |>.prodMk (Continuous.subtype_mk (by fun_prop) _)⟩
  injective := by
    rintro ⟨k, θ, s, u⟩ ⟨k', θ', s', u'⟩ h
    have h₁ : N.toFun k (θ, s) = N.toFun k' (θ', s') := congrArg Prod.fst h
    have h₂ : (u : ℝ) - 1 / 2 = (u' : ℝ) - 1 / 2 := congrArg (fun x => (x.2 : ℝ)) h
    have hN := @N.injective (k, θ, s) (k', θ', s') h₁; simp only [Prod.mk.injEq] at hN ⊢
    exact ⟨hN.1, hN.2.1, hN.2.2, Subtype.ext (by linarith)⟩
end AnnulusSystem

def IsBlackboardFraming {F : Type*} [TopologicalSpace F] (D : Set F)
    (L : FramedLink (F × Ioo (-1 : ℝ) 1)) : Prop :=
  ∃ N : AnnulusSystem F, N.diagram = D ∧ N.blackboard = L

def torusCurve (p q : ℤ) : C(Circle, Circle × Circle) :=
  ⟨fun z => (z ^ p, z ^ q), (continuous_id.zpow p).prodMk (continuous_id.zpow q)⟩

def torusAnnuli (p q : ℤ) : AnnulusSystem (Circle × Circle) where
  ι := {_u : Unit // Int.gcd p q = 1}
  toFun _ := ⟨fun x => (x.1 ^ p * Circle.exp ((x.2 : ℝ) - 1 / 2) ^ (-Int.gcdB p q),
    x.1 ^ q * Circle.exp ((x.2 : ℝ) - 1 / 2) ^ Int.gcdA p q), by
    have := Circle.exp.continuous; fun_prop⟩
  injective := by
    rintro ⟨⟨u, h⟩, z, s⟩ ⟨⟨u', h'⟩, z', s'⟩ hzs
    have hb : p * Int.gcdA p q + q * Int.gcdB p q = 1 := by rw [← Int.gcd_eq_gcd_ab, h]; rfl
    have inv (z w : Circle) : (z ^ p * w ^ (-Int.gcdB p q)) ^ Int.gcdA p q *
        (z ^ q * w ^ Int.gcdA p q) ^ Int.gcdB p q = z ∧
        (z ^ p * w ^ (-Int.gcdB p q)) ^ (-q) * (z ^ q * w ^ Int.gcdA p q) ^ p = w := by
      simp only [mul_zpow, ← zpow_mul]
      rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, mul_mul_mul_comm, ← zpow_add, ← zpow_add,
        hb, show -Int.gcdB p q * Int.gcdA p q + Int.gcdA p q * Int.gcdB p q = 0 by ring,
        show p * -q + q * p = 0 by ring, show -Int.gcdB p q * -q + Int.gcdA p q * p = 1 by
          linear_combination hb]
      simp only [zpow_one, zpow_zero, mul_one, one_mul, and_self]
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj hzs
    have hz := ((inv z _).1.symm.trans (by rw [e₁, e₂])).trans (inv z' _).1
    have hw := ((inv z _).2.symm.trans (by rw [e₁, e₂])).trans (inv z' _).2
    have hs := Circle.exp_injOn_Icc (a := -1 / 2) (b := 1 / 2) (by linarith [Real.two_le_pi])
      ⟨by linarith [s.2.1], by linarith [s.2.2]⟩ ⟨by linarith [s'.2.1], by linarith [s'.2.2]⟩ hw
    obtain rfl : s = s' := Subtype.ext (by linarith); rw [hz]

def diagramIntersection {F : Type*} [TopologicalSpace F]
    (D D' : FramedLinkClass (F × Ioo (-1 : ℝ) 1)) : ℕ∞ :=
  ⨅ (L : FramedLink (F × Ioo (-1 : ℝ) 1))
    (_ : (Function.uncurry (SurfaceFramedLink.core L)).Injective ∧ Quot.mk _ L = D)
    (L' : FramedLink (F × Ioo (-1 : ℝ) 1))
    (_ : (Function.uncurry (SurfaceFramedLink.core L')).Injective ∧ Quot.mk _ L' = D'),
    (geometricIntersection (⋃ k, range (SurfaceFramedLink.core L k))
      (⋃ k, range (SurfaceFramedLink.core L' k)) : ℕ∞)

def skeinIntersection {F : Type*} [TopologicalSpace F] {R : Type*} [Zero R]
    (a b : FramedLinkClass (F × Ioo (-1 : ℝ) 1) →₀ R) : ℕ∞ :=
  ⨆ D ∈ a.support, ⨆ D' ∈ b.support, diagramIntersection D D'

namespace Kauffman

abbrev quantumInt {R : Type*} [CommRing R] (t : Rˣ) (m : ℕ) : R :=
  balancedInt (t ^ 2) m

end Kauffman
