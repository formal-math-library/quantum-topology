import Canon.Skein.Torus.Basic
import Canon.Skein.Torus.Presentation
import Canon.Skein.Bracelet.Basic
import Canon.Skein.Bracelet.Quantum
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Canon.Skein.Diagram.Taut
import Canon.Skein.Surface.SimpleDiagram
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section

open Set Topology LaurentPolynomial Real Manifold

local notation "𝕀" => Ioo (-1 : ℝ) 1
local notation "D²" => Metric.closedBall (0 : ℂ) 1
local notation "𝓣" => ModelWithCorners.prod (𝓡 1) (𝓡 1)


def FreelyHomotopicLoops {X : Type*} [TopologicalSpace X] (c c' : ℝ → X) : Prop :=
  ∃ F : ℝ × ℝ → X, Continuous F ∧ (∀ s, F (0, s) = c s) ∧ (∀ s, F (1, s) = c' s) ∧
    ∀ t, Function.Periodic (fun s ↦ F (t, s)) 1

instance fact_finrank_euclideanSpace_one_prod :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2) :=
  ⟨by rw [Module.finrank_prod, finrank_euclideanSpace_fin]⟩

def CurveDiagram.IsTautRepresentative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] (c : ℝ → S) (D : CurveDiagram I S ∅) :
    Prop :=
  D.IsLoop ∧ (∀ j, FreelyHomotopicLoops (D.path (.inr j)) c ∨
      FreelyHomotopicLoops (D.path (.inr j)) fun s ↦ c (-s)) ∧ D.IsTaut

open Classical in
def torusLoopDiagram (a b : ℤ) : CurveDiagram 𝓣 (Circle × Circle) ∅ :=
  if h : ∃ D : CurveDiagram 𝓣 (Circle × Circle) ∅,
      D.IsTautRepresentative fun s ↦ torusCurve a b (Circle.exp (2 * π * s))
  then h.choose else .empty _ _ _

open Classical in
def Kauffman.torusLoopClass (a b : ℤ) : Kauffman.DiagramSkeinAlgebra 𝓣 (Circle × Circle) ∅ :=
  if a = 0 ∧ b = 0 then 2 • 1 else Kauffman.diagramSkeinClass (torusLoopDiagram a b)

def puncturedTorusOpens : TopologicalSpace.Opens (Circle × Circle) :=
  ⟨{1}ᶜ, isOpen_compl_singleton⟩

abbrev PuncturedTorus : Type := puncturedTorusOpens

def puncturedTorusCurve (k l : ℤ) (h : Int.gcd k l = 1) : C(Circle, PuncturedTorus) where
  toFun z := ⟨(Circle.exp π ^ (-Int.gcdB k l) * z ^ k, Circle.exp π ^ Int.gcdA k l * z ^ l), by
    intro hz
    obtain ⟨h₁, h₂⟩ := Prod.mk_eq_one.mp hz
    have hb : k * Int.gcdA k l + l * Int.gcdB k l = 1 := by rw [← Int.gcd_eq_gcd_ab, h]; rfl
    have e₁ : z ^ k = Circle.exp π ^ Int.gcdB k l := by
      rw [eq_inv_of_mul_eq_one_right h₁, zpow_neg, inv_inv]
    have e₂ : z ^ l = Circle.exp π ^ (-Int.gcdA k l) := by
      rw [eq_inv_of_mul_eq_one_right h₂, zpow_neg]
    have hz1 : z = 1 := by
      rw [← zpow_one z, ← hb, zpow_add, zpow_mul, zpow_mul, e₁, e₂, ← zpow_mul, ← zpow_mul,
        ← zpow_add, show Int.gcdB k l * Int.gcdA k l + -Int.gcdA k l * Int.gcdB k l = 0 by ring,
        zpow_zero]
    subst hz1
    simp only [one_zpow, mul_one] at h₁ h₂
    apply Circle.exp_pi_ne_one
    rw [← zpow_one (Circle.exp π), ← hb, show k * Int.gcdA k l + l * Int.gcdB k l =
      Int.gcdA k l * k + -Int.gcdB k l * -l by ring, zpow_add, zpow_mul, zpow_mul, h₁, h₂,
      one_zpow, one_zpow, one_mul]⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

def puncturedTorusBoundary : C(Circle, PuncturedTorus) where
  toFun z := ⟨(Circle.exp (z : ℂ).re, Circle.exp (z : ℂ).im), by
    intro hz
    obtain ⟨h₁, h₂⟩ := Prod.mk_eq_one.mp hz
    have key (r : ℝ) (hr : |r| ≤ 1) (hr' : Circle.exp r = 1) : r = 0 := by
      obtain ⟨n, rfl⟩ := Circle.exp_eq_one.mp hr'
      rcases eq_or_ne n 0 with rfl | hn; · simp only [Int.cast_zero, zero_mul]
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hr
      nlinarith [two_le_pi]
    have hre := key _ ((Complex.abs_re_le_norm _).trans (Circle.norm_coe z).le) h₁
    have him := key _ ((Complex.abs_im_le_norm _).trans (Circle.norm_coe z).le) h₂
    exact Circle.coe_ne_zero z (Complex.ext hre him)⟩
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop

def LinearMap.BilinForm.polygonArea {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω : LinearMap.BilinForm ℝ E) {n : ℕ} (y : Fin n → E) : ℝ :=
  (∑ i, ∑ j, if i < j then ω (y i) (y j) else 0) / 2

def torusIntersectionForm : LinearMap.BilinForm ℝ (Fin 2 → ℝ) :=
  LinearMap.mk₂ ℝ (fun u v ↦ u 0 * v 1 - u 1 * v 0)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
