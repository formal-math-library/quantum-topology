import Canon.Skein.Cluster.FockGoncharov.Seed
import Canon.Skein.QuantumTorus.Based
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Circle
import Mathlib.RingTheory.OreLocalization.Ring


noncomputable section
open LaurentPolynomial
namespace LinearMap.BilinForm.QuantumTorus
variable {Λ : Type*} [AddCommGroup Λ]
def triangleForm : LinearMap.BilinForm ℤ (Fin 3 → ℤ) :=
  -∑ i : Fin 3, (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.proj i) (LinearMap.proj (i + 1))

variable (R : Type*) [CommRing R] in
abbrev Triangle (q : Rˣ) : Type _ := QuantumTorus R q triangleForm

def formalQ : (ℤ[T;T⁻¹])ˣ :=
  ⟨T 1, T (-1), by rw [← T_add, add_neg_cancel, T_zero], by rw [← T_add, neg_add_cancel, T_zero]⟩

abbrev Formal (B : LinearMap.BilinForm ℤ Λ) : Type _ := QuantumTorus ℤ[T;T⁻¹] formalQ B

namespace Formal
variable (B : LinearMap.BilinForm ℤ Λ)
def q : (Formal B)ˣ := Units.map (algebraMap ℤ[T;T⁻¹] (Formal B)).toMonoidHom formalQ

def X (v : Λ) : Formal B := monomial ℤ[T;T⁻¹] formalQ B v

def star (hB : ∀ a b, B b a = -B a b) : Formal B →+* (Formal B)ᵐᵒᵖ :=
  bar (invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]).toRingHom (invert_T 1) hB
end Formal

def baseChange {R S : Type*} [CommRing R] [CommRing S] {ω : Rˣ} (φ : R →+* S) (ω' : Sˣ)
    (hφ : φ ω = ω') (B : LinearMap.BilinForm ℤ Λ) :
    QuantumTorus R ω B →+* QuantumTorus S ω' B :=
  letI : Algebra R (QuantumTorus S ω' B) := Algebra.compHom _ φ
  (RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun a => monomial S ω' B a, by
    have hφn : ∀ n : ℤ, φ ↑(ω ^ n) = ↑(ω' ^ n) := fun n => by
      have hu : Units.map (φ : R →* S) ω = ω' := Units.ext hφ
      rw [← hu, ← map_zpow]; rfl
    rintro x y (⟨a, b, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp only [map_mul, AlgHom.commutes, FreeAlgebra.lift_ι_apply]
      show _ = algebraMap S _ (φ _) * _
      rw [hφn, monomial, monomial, monomial, ← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom S _),
        ← map_mul]
      exact RingQuot.mkAlgHom_rel S (Or.inl ⟨a, b, rfl, rfl⟩)
    · simp only [FreeAlgebra.lift_ι_apply, map_one]
      exact Eq.trans (RingQuot.mkAlgHom_rel S (Or.inr ⟨rfl, rfl⟩)) (map_one _)⟩).toRingHom

abbrev ComplexAt (c : Circle) (B : LinearMap.BilinForm ℤ Λ) : Type _ :=
  QuantumTorus ℂ (Circle.toUnits c) B

def ComplexAt.star (c : Circle) (B : LinearMap.BilinForm ℤ Λ) (hB : ∀ a b, B b a = -B a b) :
    ComplexAt c B →+* (ComplexAt c B)ᵐᵒᵖ :=
  bar (starRingEnd ℂ) (by simp only [Circle.toUnits_apply, Units.val_mk0, ← Circle.coe_inv_eq_conj,
    Circle.coe_inv, Units.val_inv_eq_inv_val]) hB

def specialise (c : Circle) (B : LinearMap.BilinForm ℤ Λ) : Formal B →+* ComplexAt c B :=
  baseChange (eval₂ (Int.castRingHom ℂ) (Circle.toUnits c)) (Circle.toUnits c)
    (by simp only [Circle.toUnits_apply, formalQ, eval₂_T, zpow_one, Units.val_mk0]) B

def casimirMap {R : Type*} [CommRing R] (ω : Rˣ) (B : LinearMap.BilinForm ℤ Λ) :
    QuantumTorus R ω (B.restrict (LinearMap.ker B)) →ₐ[R] QuantumTorus R ω B :=
  map (LinearMap.ker B).subtype.toAddMonoidHom fun _ _ => rfl
end LinearMap.BilinForm.QuantumTorus

namespace LinearMap.BilinForm
variable {Λ : Type*} [AddCommGroup Λ]
@[ext] structure HeisenbergGroup (B : LinearMap.BilinForm ℤ Λ) where
  vec : Λ
  center : ℤ

namespace HeisenbergGroup
variable {B : LinearMap.BilinForm ℤ Λ}
instance instGroup : Group (HeisenbergGroup B) where
  mul x y := ⟨x.vec + y.vec, x.center + y.center + B x.vec y.vec⟩
  one := ⟨0, 0⟩
  inv x := ⟨-x.vec, -x.center + B x.vec x.vec⟩
  mul_assoc x y z := HeisenbergGroup.ext (add_assoc _ _ _) (show x.center + y.center +
      B x.vec y.vec + z.center + B (x.vec + y.vec) z.vec = x.center + (y.center + z.center +
      B y.vec z.vec) + B x.vec (y.vec + z.vec) by simp only [map_add, LinearMap.add_apply]; ring)
  one_mul x := HeisenbergGroup.ext (zero_add _) (show 0 + x.center + B 0 x.vec = _ by
    simp only [zero_add, map_zero, LinearMap.zero_apply, add_zero])
  mul_one x := HeisenbergGroup.ext (add_zero _) (show x.center + 0 + B x.vec 0 = _ by
    simp only [add_zero, map_zero])
  inv_mul_cancel x := HeisenbergGroup.ext (neg_add_cancel _) (show -x.center + B x.vec x.vec +
      x.center + B (-x.vec) x.vec = 0 by simp only [map_neg, LinearMap.neg_apply]; ring)

def incl : Multiplicative ℤ →* HeisenbergGroup B where
  toFun n := ⟨0, n.toAdd⟩
  map_one' := rfl
  map_mul' m n := HeisenbergGroup.ext (add_zero 0).symm (by
    change m.toAdd + n.toAdd = m.toAdd + n.toAdd + B 0 0
    simp only [map_zero, add_zero])

def proj : HeisenbergGroup B →* Multiplicative Λ where
  toFun x := .ofAdd x.vec
  map_one' := rfl
  map_mul' _ _ := rfl
end HeisenbergGroup
end LinearMap.BilinForm

namespace ClusterEnsemble.LatticeSeed
variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] (s : LatticeSeed I Λ)
def scaledForm (D : ℕ) [NeZero D] (hD : ∀ v w, ∃ n : ℤ, (D : ℚ) * s.form v w = n) :
    LinearMap.BilinForm ℤ Λ :=
  have hc : ∀ v w, ((hD v w).choose : ℚ) = D * s.form v w := fun v w => (hD v w).choose_spec.symm
  LinearMap.mk₂ ℤ (fun v w => (hD v w).choose)
    (fun _ _ _ => Int.cast_injective (α := ℚ) (by
      simp only [Int.cast_add, hc]; simp only [map_add, LinearMap.add_apply]; ring))
    (fun _ _ _ => Int.cast_injective (α := ℚ) (by
      simp only [Int.cast_mul, hc, smul_eq_mul]
      simp only [map_smul, LinearMap.smul_apply, zsmul_eq_mul]; ring))
    (fun _ _ _ => Int.cast_injective (α := ℚ) (by
      simp only [Int.cast_add, hc]; simp only [map_add]; ring))
    (fun _ _ _ => Int.cast_injective (α := ℚ) (by
      simp only [Int.cast_mul, hc, smul_eq_mul]; simp only [map_smul, zsmul_eq_mul]; ring))

abbrev QuantumTorus (D : ℕ) [NeZero D] (hD : ∀ v w, ∃ n : ℤ, (D : ℚ) * s.form v w = n) : Type _ :=
  LinearMap.BilinForm.QuantumTorus.Formal (s.scaledForm D hD)

abbrev FractionField (D : ℕ) [NeZero D] (hD : ∀ v w, ∃ n : ℤ, (D : ℚ) * s.form v w = n)
    [OreLocalization.OreSet (nonZeroDivisors (s.QuantumTorus D hD))] : Type _ :=
  OreLocalization (nonZeroDivisors (s.QuantumTorus D hD)) (s.QuantumTorus D hD)
end ClusterEnsemble.LatticeSeed
