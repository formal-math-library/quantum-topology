import Canon.Skein.Cluster.QuantumEnsemble.Positive
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic


noncomputable section

open MeasureTheory

namespace LinearMap.BilinForm

variable {Λ : Type} [AddCommGroup Λ] (B : LinearMap.BilinForm ℤ Λ) (ħ : ℝ) (D : ℤ)

def HeisenbergAlgebra.Rel (x y : FreeAlgebra ℂ Λ) : Prop :=
  (∃ u v, x = FreeAlgebra.ι ℂ (u + v) ∧ y = FreeAlgebra.ι ℂ u + FreeAlgebra.ι ℂ v) ∨
  ∃ u v, x = FreeAlgebra.ι ℂ u * FreeAlgebra.ι ℂ v ∧ y = FreeAlgebra.ι ℂ v * FreeAlgebra.ι ℂ u +
    algebraMap ℂ _ (((2 * Real.pi * ħ * B u v / D : ℝ) : ℂ) * Complex.I)

abbrev HeisenbergAlgebra : Type := RingQuot (HeisenbergAlgebra.Rel B ħ D)

def HeisenbergAlgebra.x (v : Λ) : HeisenbergAlgebra B ħ D :=
  RingQuot.mkAlgHom ℂ _ (FreeAlgebra.ι ℂ v)

def HeisenbergAlgebra.star : HeisenbergAlgebra B ħ D →+* (HeisenbergAlgebra B ħ D)ᵐᵒᵖ :=
  letI : Algebra ℂ (HeisenbergAlgebra B ħ D)ᵐᵒᵖ := Algebra.compHom _ (starRingEnd ℂ)
  RingQuot.lift ⟨(FreeAlgebra.lift ℂ fun v => MulOpposite.op (x B ħ D v)).toRingHom, by
    rintro _ _ (⟨u, v, rfl, rfl⟩ | ⟨u, v, rfl, rfl⟩)
    · have h := RingQuot.mkAlgHom_rel ℂ (s := HeisenbergAlgebra.Rel B ħ D) (Or.inl ⟨u, v, rfl, rfl⟩)
      simp only [map_add] at h
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_add, FreeAlgebra.lift_ι_apply,
        x, h, MulOpposite.op_add]
    · have h : x B ħ D u * x B ħ D v = x B ħ D v * x B ħ D u +
          algebraMap ℂ _ (((2 * Real.pi * ħ * B u v / D : ℝ) : ℂ) * Complex.I) := by
        simpa only [x, map_add, map_mul, AlgHom.commutes] using
          RingQuot.mkAlgHom_rel ℂ (s := HeisenbergAlgebra.Rel B ħ D) (Or.inr ⟨u, v, rfl, rfl⟩)
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_add, map_mul,
        FreeAlgebra.lift_ι_apply, AlgHom.commutes]
      show MulOpposite.op (x B ħ D v * x B ħ D u) = MulOpposite.op (x B ħ D u * x B ħ D v) +
        MulOpposite.op (algebraMap ℂ _ (starRingEnd ℂ Complex.I) *
          algebraMap ℂ _ (starRingEnd ℂ ((2 * Real.pi * ħ * B u v / D : ℝ) : ℂ)))
      rw [← MulOpposite.op_add, MulOpposite.op_inj, h, add_assoc, left_eq_add, ← map_mul,
        ← map_add, Complex.conj_ofReal, Complex.conj_I, neg_mul, mul_comm Complex.I,
        add_neg_cancel, map_zero]⟩

end LinearMap.BilinForm

namespace ClusterAlgebra

def logCoordinatesEquiv (I : Type) [Fintype I] : (I → ℝ) ≃ positiveATorus I where
  toFun a := ⟨fun b => Real.exp (a b), show ∀ _, _ from fun _ => Real.exp_pos _⟩
  invFun A b := Real.log (A.1 b)
  left_inv _ := funext fun _ => Real.log_exp _
  right_inv A := Subtype.ext (funext fun b => Real.exp_log (A.2 b))

abbrev logFeedL2 (I : Type) [Fintype I] : Type := Lp ℂ 2 (volume : Measure (I → ℝ))

namespace Feed

variable {I : Type} [Fintype I] [DecidableEq I]

def logMutate (i : Feed I) (k : I) (a : I → ℝ) (b : I) : ℝ :=
  Real.log (i.mutateACluster k (fun c => Real.exp (a c)) b)

abbrev heisenbergAlgebra (i : Feed I) (ħ : ℝ) : Type :=
  LinearMap.BilinForm.HeisenbergAlgebra i.doubleQuantumForm ħ (Finset.univ.lcm i.d)

def heisenbergAlgebraGen (i : Feed I) (ħ : ℝ) (p : I ⊕ I) : i.heisenbergAlgebra ħ :=
  LinearMap.BilinForm.HeisenbergAlgebra.x _ _ _ (i.toFeedLattice.doubleBasis p)

def alphaPlus (i : Feed I) (p : I) {K : Type} [CommRing K] (a : I → K) : K :=
  ∑ j, ((max (i.ε p j) 0 : ℤ) : K) * a j

def alphaMinus (i : Feed I) (p : I) {K : Type} [CommRing K] (a : I → K) : K :=
  ∑ j, ((max (-i.ε p j) 0 : ℤ) : K) * a j

def heisenbergX (i : Feed I) (ħ : ℝ) (p : I) (f : (I → ℝ) → ℂ) (a : I → ℝ) : ℂ :=
  2 * Real.pi * Complex.I * ((ħ / i.d p : ℝ) : ℂ) * lineDeriv ℝ f a (Pi.single p 1) -
    ↑(i.alphaPlus p a) * f a

def heisenbergB (p : I) (f : (I → ℝ) → ℂ) (a : I → ℝ) : ℂ := ↑(a p) * f a

abbrev oppositeHeisenbergAlgebra (i : Feed I) (ħ : ℝ) : Type := i.chiralDual.heisenbergAlgebra ħ

def oppositeHeisenbergX (i : Feed I) (ħ : ℝ) (p : I) (f : (I → ℝ) → ℂ) (a : I → ℝ) : ℂ :=
  i.heisenbergX ħ p f a + ∑ q, (i.ε p q : ℂ) * heisenbergB q f a

def differenceX (i : Feed I) (ħ : ℝ) (p : I) (f : (I → ℂ) → ℂ) (a : I → ℂ) : ℂ :=
  Complex.exp (-i.alphaPlus p a) *
    f (a + Pi.single p (2 * Real.pi * Complex.I * ((ħ / i.d p : ℝ) : ℂ)))

def differenceB (p : I) (f : (I → ℂ) → ℂ) (a : I → ℂ) : ℂ := Complex.exp (a p) * f a

def altHeisenbergX (i : Feed I) (ħ : ℝ) (p : I) (f : (I → ℝ) → ℂ) (a : I → ℝ) : ℂ :=
  Real.pi * Complex.I * ((ħ / i.d p : ℝ) : ℂ) * lineDeriv ℝ f a (Pi.single p 1) -
    ↑(∑ q, (i.ε p q : ℝ) * a q) * f a

def altHeisenbergB (p : I) (f : (I → ℝ) → ℂ) (a : I → ℝ) : ℂ := 2 * ↑(a p) * f a

abbrev langlandsDualHeisenbergAlgebra (i : Feed I) (ħ : ℝ) : Type :=
  i.integralLanglandsDual.heisenbergAlgebra (Finset.univ.lcm i.d / ħ)

def langlandsDualX (i : Feed I) (ħ : ℝ) (p : I) (f : (I → ℝ) → ℂ) (a : I → ℝ) : ℂ :=
  (((ħ / i.d p : ℝ) : ℂ))⁻¹ * i.heisenbergX ħ p f a

def langlandsDualB (i : Feed I) (ħ : ℝ) (p : I) (f : (I → ℝ) → ℂ) (a : I → ℝ) : ℂ :=
  (((ħ / i.d p : ℝ) : ℂ))⁻¹ * heisenbergB p f a

def langlandsDualDifferenceX (i : Feed I) (ħ : ℝ) (p : I) (f : (I → ℂ) → ℂ) (a : I → ℂ) : ℂ :=
  Complex.exp (-i.alphaPlus p a / ((ħ / i.d p : ℝ) : ℂ)) *
    f (a + Pi.single p (2 * Real.pi * Complex.I))

def langlandsDualDifferenceB (i : Feed I) (ħ : ℝ) (p : I) (f : (I → ℂ) → ℂ) (a : I → ℂ) : ℂ :=
  Complex.exp (a p / ((ħ / i.d p : ℝ) : ℂ)) * f a

abbrev langlandsDualDoubleQuantumTorus (i : Feed I) (ħ : ℝ) : Type :=
  i.integralLanglandsDual.doubleQuantumTorus ℂ
    (modularParameter ((Finset.univ.lcm i.d / ħ : ℝ) : ℂ) (Finset.univ.lcm i.integralLanglandsDual.d))

end Feed
end ClusterAlgebra
