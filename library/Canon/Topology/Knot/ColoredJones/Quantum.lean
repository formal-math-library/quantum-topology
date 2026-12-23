import Canon.Topology.Knot.RibbonTangle.Functor
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.PowerSeries.Exp

open Set Topology CategoryTheory MonoidalCategory Limits LaurentPolynomial
open scoped TensorProduct unitInterval

noncomputable section

universe w w₁ w₂ w₃

namespace ChordDiagram

variable {A : Type*} [Ring A] [Algebra ℚ A] [TopologicalSpace A] [IsTopologicalRing A]

def rMatrix (t : A) : A := NormedSpace.exp ((2 : ℚ)⁻¹ • t)

def rMatrixOn {n : ℕ} (u : Fin n → Fin n → A) (i j : Fin n) : A := rMatrix (u i j)

end ChordDiagram

def PowerSeries.qPow (r : ℚ) : PowerSeries ℂ := PowerSeries.rescale (r : ℂ) (PowerSeries.exp ℂ)

abbrev RibbonTangle.ColoredLink {D : Type w} (V : D) : Type _ :=
  {K : RibbonTangle D // K.source = [] ∧ K.target = [] ∧ ∀ c, K.label c = V}

namespace TangleFunctor

variable {D : Type w} [Category.{w₂} D] [MonoidalCategory D] [RightRigidCategory D]
  [Preadditive D] [Linear (PowerSeries ℂ) D] [HasBinaryBiproducts D]
  {C : Type w₁} [Category.{w₃} C] [MonoidalCategory C]
  {Tang : RibbonTangleCategory D C} (Z : TangleFunctor Tang)
  (e : End (Z.toFunctor.obj (Tang.obj [])) ≃ₐ[PowerSeries ℂ] PowerSeries ℂ) {V : D}

def framedInvariant (K : RibbonTangle.ColoredLink V) : PowerSeries ℂ :=
  e (Z.toFunctor.map (eqToHom (congrArg Tang.obj K.2.1.symm) ≫ Tang.toHom K.1 ≫
    eqToHom (congrArg Tang.obj K.2.2.1)))

end TangleFunctor

namespace StatedSkein

abbrev RibbonDomain (a c : ℕ) : Type := (Fin a × I × I) ⊕ (Fin c × Circle × I)

def IsSquareTangleMap {a c : ℕ} (f : C(RibbonDomain a c, ℝ × ℝ × ℝ)) : Prop :=
  IsEmbedding f ∧ (∃ F : C(RibbonDomain a c × Icc (-1 : ℝ) 1, ℝ × ℝ × ℝ),
    IsEmbedding F ∧ ∀ x, F (x, ⟨0, by norm_num⟩) = f x) ∧
  (∀ x, f x ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ∧
  (∀ x, (f x).1 ∈ ({0, 1} : Set ℝ) ↔
    ∃ (b : Fin a) (e : Bool) (s : I), x = .inl (b, if e then 1 else 0, s)) ∧
  ∀ (b : Fin a) (e : Bool), ∃ (p : ℝ × ℝ) (ε : ℝ), 0 < ε ∧ ∀ s : I,
    f (.inl (b, if e then 1 else 0, s)) = (p.1, p.2, ε * ((s : ℝ) - 1 / 2))

structure SquareTangle where
  arcs : ℕ
  circles : ℕ
  toFun : C(RibbonDomain arcs circles, ℝ × ℝ × ℝ)
  isSquareTangleMap : IsSquareTangleMap toFun

namespace SquareTangle

def core (β : SquareTangle) (b : Fin β.arcs) (t : I) : ℝ × ℝ × ℝ :=
  β.toFun (.inl (b, t, ⟨1 / 2, by norm_num, by norm_num⟩))

def boundaryCount (β : SquareTangle) (x : ℝ) : ℕ :=
  Nat.card {p : Fin β.arcs × Bool // (β.core p.1 (if p.2 then 1 else 0)).1 = x}

def Isotopic (β β' : SquareTangle) : Prop :=
  ∃ (φ : C(I × (ℝ × ℝ × ℝ), ℝ × ℝ × ℝ))
    (ψ : RibbonDomain β.arcs β.circles ≃ₜ RibbonDomain β'.arcs β'.circles),
    (∀ t, ∃ e : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ), ⇑e = ⇑(φ.curry t)) ∧ (∀ p, φ (0, p) = p) ∧
    (∀ t, φ.curry t '' (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) =
      Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ∧
    (∀ t, ∀ x ∈ ({0, 1} : Set ℝ), φ.curry t '' ({x} ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) =
      {x} ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ∧
    (∀ t, IsSquareTangleMap ((φ.curry t).comp β.toFun)) ∧
    ∀ x, φ (1, β.toFun x) = β'.toFun (ψ x)

def IsComposite (β β' β'' : SquareTangle) : Prop :=
  range β''.toFun = (fun p : ℝ × ℝ × ℝ => ((1 + p.1) / 2, p.2)) '' range β.toFun ∪
    (fun p : ℝ × ℝ × ℝ => (p.1 / 2, p.2)) '' range β'.toFun

def IsTensor (β β' β'' : SquareTangle) : Prop :=
  range β''.toFun = (fun p : ℝ × ℝ × ℝ => (p.1, (1 + p.2.1) / 2, p.2.2)) '' range β.toFun ∪
    (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1 / 2, p.2.2)) '' range β'.toFun

def IsBlackboard (β : SquareTangle) : Prop := β.circles = 0 ∧ ∀ b t s,
  (β.toFun (.inl (b, t, s))).1 = (β.core b t).1 ∧
    (β.toFun (.inl (b, t, s))).2.1 = (β.core b t).2.1

def IsFlatArc (β : SquareTangle) : Prop :=
  β.IsBlackboard ∧ β.arcs = 1 ∧ ∀ b t, (β.core b t).2.2 = 0

def IsCrossing (pos : Bool) (β : SquareTangle) : Prop :=
  β.IsBlackboard ∧ β.arcs = 2 ∧ ∃ o u : Fin β.arcs, o ≠ u ∧
    (∀ t, 0 ≤ (β.core o t).2.2 ∧ (β.core u t).2.2 ≤ 0) ∧
    StrictMono (fun t => (β.core o t).1) ∧ StrictMono (fun t => (β.core u t).1) ∧
    (pos = true ↔ (β.core u 0).2.1 < (β.core o 0).2.1) ∧
    ((β.core u 0).2.1 < (β.core o 0).2.1 ↔ (β.core o 1).2.1 < (β.core u 1).2.1)

end SquareTangle

abbrev StateModule : Type := Bool → ℤ[T;T⁻¹]

def capMap : StateModule ⊗[ℤ[T;T⁻¹]] StateModule →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
  TensorProduct.lift (LinearMap.mk₂ ℤ[T;T⁻¹]
    (fun x y : StateModule => T (-1) * x true * y false - T (-5) * x false * y true)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring))

def cupMap : ℤ[T;T⁻¹] →ₗ[ℤ[T;T⁻¹]] StateModule ⊗[ℤ[T;T⁻¹]] StateModule :=
  LinearMap.toSpanSingleton _ _
    ((-T 5 : ℤ[T;T⁻¹]) •
        ((Pi.single true 1 : StateModule) ⊗ₜ (Pi.single false 1 : StateModule)) +
      (T 1 : ℤ[T;T⁻¹]) •
        ((Pi.single false 1 : StateModule) ⊗ₜ (Pi.single true 1 : StateModule)))

def crossingMap (pos : Bool) :
    Module.End ℤ[T;T⁻¹] (StateModule ⊗[ℤ[T;T⁻¹]] StateModule) :=
  (T (if pos then 2 else -2) : ℤ[T;T⁻¹]) • 1 +
    (T (if pos then -2 else 2) : ℤ[T;T⁻¹]) • (cupMap ∘ₗ capMap)

def matrixEntry {k l : ℕ}
    (f : ⨂[ℤ[T;T⁻¹]]^k StateModule →ₗ[ℤ[T;T⁻¹]] ⨂[ℤ[T;T⁻¹]]^l StateModule)
    (ν : Fin l → Bool) (μ : Fin k → Bool) : ℤ[T;T⁻¹] :=
  (Basis.piTensorProduct fun _ : Fin l => Pi.basisFun ℤ[T;T⁻¹] Bool).repr
    (f (PiTensorProduct.tprod ℤ[T;T⁻¹] fun i => (Pi.single (μ i) 1 : StateModule))) ν

end StatedSkein
