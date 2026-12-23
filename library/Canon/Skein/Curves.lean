import Canon.Skein.Surfaces
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits

open Complex Set
open Topology unitInterval
open scoped ComplexConjugate

namespace Canon.Skein

abbrev OneManifold (c l : ℕ) : Type :=
  (Fin c × Circle) ⊕ (Fin l × ℝ)

def ProperEmbedding (T : Type) [TopologicalSpace T]
    (c l : ℕ) : Type :=
  {f : OneManifold c l → T // IsClosedEmbedding f}

def CompactIsotopic {T U : Type} [TopologicalSpace T] [TopologicalSpace U]
    (f₀ f₁ : T → U) : Prop :=
  ∃ H : C(I × T, U),
    (∀ r, IsClosedEmbedding fun x => H (r, x)) ∧
      (∀ x, H (0, x) = f₀ x) ∧
        (∀ x, H (1, x) = f₁ x) ∧
          ∃ K : Set T, IsCompact K ∧ ∀ r, ∀ x ∉ K, H (r, x) = f₀ x

noncomputable def geometricIntersection
    {T : Type} [TopologicalSpace T] {c l c' l' : ℕ}
    (ξ : ProperEmbedding T c l)
    (η : ProperEmbedding T c' l') : ℕ∞ :=
  ⨅ (f) (g), ⨅ _ : CompactIsotopic ξ.1 f ∧ CompactIsotopic η.1 g,
    (range f ∩ range g).encard

noncomputable def geometricIntersectionMod2
    {T : Type} [TopologicalSpace T] {c l c' l' : ℕ}
    (ξ : ProperEmbedding T c l)
    (η : ProperEmbedding T c' l') : ZMod 2 :=
  ((geometricIntersection ξ η).toNat : ZMod 2)

def ProperEmbedding.component
    {T : Type} [TopologicalSpace T] {c l : ℕ}
    (ξ : ProperEmbedding T c l) (j : Fin c) :
    C(Circle, T) :=
  ⟨fun z => ξ.1 (.inl (j, z)), by
    have hpiece : Continuous fun z : Circle => (Sum.inl (j, z) : OneManifold c l) := by
      fun_prop
    exact Continuous.comp ξ.2.continuous hpiece⟩

noncomputable def cellChart (h : ℕ) (w : ℂ) : ClosedSurface h :=
  Quotient.mk _ (toDisc w)

def HasCellVelocity {S : FiniteTypeSurface}
    (ξ : Circle → S) (x : Circle) (ν : ℂ) : Prop :=
  ∃ z : ℝ → ℂ, HasDerivAt z ν 0 ∧
    ∀ᶠ t in 𝓝 0, ‖z t‖ < 1 ∧ (ξ (x * Circle.exp t)).1 = cellChart S.genus (z t)

noncomputable def edgeAngle (h i : ℕ) : ℝ :=
  Real.pi * ((2 * i + 1 : ℕ) : ℝ) / ((4 * h : ℕ) : ℝ)

noncomputable def edgeChart (h i : ℕ) (w : ℂ) :
    ClosedSurface h :=
  if 0 ≤ w.im then
    cellChart h (exp (Complex.I * ((edgeAngle h i : ℂ) + w)))
  else
    cellChart h (exp (Complex.I * ((edgeAngle h (i + 2) : ℂ) - w)))

def vertexCorner (h i : ℕ) : ℕ :=
  let e := (i + 4 * h - 1) % (4 * h)
  if e % 4 < 2 then e + 2 else e - 2

noncomputable def vertexChart (h : ℕ) (w : ℂ) :
    ClosedSurface h :=
  if h = 0 then
    (if w = 0 then cellChart h 1 else cellChart h ((1 - ‖w‖) * conj w / ‖w‖))
  else
    let i := ⌊((4 * h : ℕ) : ℝ) * Int.fract (arg w / (((2 : ℕ) : ℝ) * Real.pi))⌋₊
    let e : ℕ := (vertexCorner h)^[i] 0
    cellChart h (exp (Complex.I * ((((2 * e : ℕ) : ℝ) * Real.pi / ((4 * h : ℕ) : ℝ) : ℝ) +
      (w * exp (-(Complex.I * ((((2 * i : ℕ) : ℝ) * Real.pi / ((4 * h : ℕ) : ℝ) : ℝ) : ℂ)))) ^
        (2 * h))))

noncomputable def surfaceChart (h : ℕ) :
    Option (Option ℕ) → ℂ → ClosedSurface h
  | none => cellChart h
  | some none => vertexChart h
  | some (some i) => edgeChart h i

noncomputable def surfaceChartRadius (h : ℕ) :
    Option (Option ℕ) → ℝ
  | none => 1
  | some none =>
    if h = 0 then 1 else 1 / 4
  | some (some _) =>
    Real.pi / (4 * h)

noncomputable def surfaceChartAt (h : ℕ) (x : ClosedSurface h) :
    Option (Option ℕ) := by
  classical
  exact if ∃ z : ℂ, ‖z‖ < 1 ∧ cellChart h z = x then none
    else if hside : ∃ i, i < 4 * h ∧ i % 4 < 2 ∧
        ∃ t : ℝ, |t| < Real.pi / (4 * h) ∧ edgeChart h i t = x then
      some (some (Nat.find hside))
    else some none

variable {S : FiniteTypeSurface}

def HasChartVelocity (ξ : Circle → S) (x : Circle) (ν : ℂ) : Prop :=
  ∃ z : ℝ → ℂ, HasDerivAt z ν 0 ∧ ∀ᶠ t in 𝓝 0,
    ‖z t‖ < surfaceChartRadius S.genus (surfaceChartAt S.genus (ξ x).1) ∧
      (ξ (x * Circle.exp t)).1 = surfaceChart S.genus (surfaceChartAt S.genus (ξ x).1) (z t)

noncomputable def crossingSign (ξ η : Circle → S) (x y : Circle) : SignType := by
  classical
  exact if hdir : ∃ μ ν : ℂ,
      HasChartVelocity ξ x μ ∧ HasChartVelocity η y ν ∧ (conj μ * ν).im ≠ 0
    then SignType.sign (conj hdir.choose * hdir.choose_spec.choose).im
    else 0

def IsTransversePair (ξ η : Circle → S) : Prop :=
  {z : Circle × Circle | ξ z.1 = η z.2}.Finite ∧
    ∀ s t, ξ s = η t → crossingSign ξ η s t ≠ 0

noncomputable def signedCrossingCount (ξ η : Circle → S)
    (ht : IsTransversePair ξ η) : ℤ :=
  ∑ z ∈ ht.1.toFinset, ((crossingSign ξ η z.1 z.2 : SignType) : ℤ)

def IsAlgebraicIntersection (ξ η : C(Circle, S)) (N : ℤ) : Prop :=
  ∃ (ξ' η' : C(Circle, S)) (H K : C(I × Circle, S)),
    IsLoopIsotopy H ξ ξ' ∧ IsLoopIsotopy K η η' ∧
      ∃ ht : IsTransversePair ξ' η', signedCrossingCount ξ' η' ht = N

noncomputable def algebraicIntersection (ξ η : C(Circle, S))
    (hN : ∃! N, IsAlgebraicIntersection ξ η N) : ℤ :=
  hN.exists.choose

noncomputable def diagramAlgebraicIntersection {c d : ℕ}
    (ξ : ProperEmbedding S c 0)
    (η : ProperEmbedding S d 0)
    (hN : ∀ a b, ∃! N,
      IsAlgebraicIntersection (ξ.component a) (η.component b) N) : ℤ :=
  ∑ i, ∑ j, algebraicIntersection (ξ.component i) (η.component j) (hN i j)

abbrev H1 (T : Type) [TopologicalSpace T] : Type :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of T)

open CategoryTheory AlgebraicTopology
  Simplicial in
noncomputable def homologyClass {T : Type} [TopologicalSpace T]
    (γ : C(Circle, T)) : H1 T :=
  let K := TopCat.toSSet.obj (TopCat.of T)
  let path : TopCat.I ⟶ TopCat.of T :=
    TopCat.ofHom ⟨fun s => γ (Circle.exp (2 * Real.pi * s.down)), by fun_prop⟩
  have hloop : path 1 = path 0 := by
    suffices hexp : Circle.exp (2 * Real.pi * (1 : I).val) =
        Circle.exp (2 * Real.pi * (0 : I).val) from
      (congrArg (fun z : Circle => γ z) hexp :)
    rw [Set.Icc.coe_one, mul_one, Circle.exp_two_pi,
      Set.Icc.coe_zero, mul_zero, Circle.exp_zero]
  have hcycle :
      K.ιChainComplex (R := ModuleCat.of ℤ ℤ) (TopCat.toSSetObj₁Equiv.symm path) ≫
        (K.chainComplex (ModuleCat.of ℤ ℤ)).d 1 0 = 0 := by
    rw [SSet.ιChainComplex_d, Fin.sum_univ_two]
    rw [TopCat.δ_zero_toSSetObj₁Equiv.symm,
      TopCat.δ_one_toSSetObj₁Equiv.symm, hloop]
    simp only [pow_zero, pow_one, Fin.val_zero, Fin.val_one, neg_smul, one_smul,
      add_neg_cancel]
  (K.chainComplex (ModuleCat.of ℤ ℤ)).homologyπ 1
    ((K.chainComplex (ModuleCat.of ℤ ℤ)).cyclesMk
      (ModuleCat.Hom.hom
        (K.ιChainComplex (R := ModuleCat.of ℤ ℤ) (TopCat.toSSetObj₁Equiv.symm path)) (1 : ℤ))
      0 (ChainComplex.next_nat_succ 0)
      (by
        change
          (K.ιChainComplex (R := ModuleCat.of ℤ ℤ) (TopCat.toSSetObj₁Equiv.symm path) ≫
            (K.chainComplex (ModuleCat.of ℤ ℤ)).d 1 0).hom
              (1 : ℤ) = 0
        rw [hcycle]
        rfl))

def IsIntersectionForm (E : FiniteTypeSurface)
    (B : H1 E →+ H1 E →+ ℤ) : Prop :=
  ∀ ξ η : C(Circle, E), IsEmbedding ξ → IsEmbedding η →
    ∀ N, IsAlgebraicIntersection ξ η N → B (homologyClass ξ) (homologyClass η) = N

noncomputable def intersectionForm (E : FiniteTypeSurface)
    (hB : ∃! B, IsIntersectionForm E B) :
    H1 E →+ H1 E →+ ℤ :=
  hB.exists.choose

noncomputable def peripheralH1 (E : FiniteTypeSurface) :
    AddSubgroup (H1 E) :=
  AddSubgroup.closure {u | ∃ γ, FiniteTypeSurface.IsPeripheral γ ∧ u = homologyClass γ}

abbrev ReducedH1 (E : FiniteTypeSurface) : Type :=
  H1 E ⧸ peripheralH1 E

end Canon.Skein
