import Canon.RepresentationTheory.GeometricLanglands.Oper.HamiltonianReduction
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

noncomputable section

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.Oper.HamiltonianReduction

open Polynomial

variable (k : Type*) [CommRing k]

/-- The canonical bracket `{f, g} = ∂_ξ f ∂ₓ g - ∂ₓ f ∂_ξ g` on `k[x, ξ]`. -/
def planeBracket :
    MvPolynomial (Fin 2) k →+ MvPolynomial (Fin 2) k →+ MvPolynomial (Fin 2) k :=
  AddMonoidHom.mk' (fun f => AddMonoidHom.mk' (fun g =>
      MvPolynomial.pderiv 1 f * MvPolynomial.pderiv 0 g -
        MvPolynomial.pderiv 0 f * MvPolynomial.pderiv 1 g)
      (fun _ _ => by simp only [map_add]; ring))
    (fun _ _ => AddMonoidHom.ext fun _ => by
      simp only [map_add, AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]; ring)

variable {k}

theorem planeBracket_apply (f g : MvPolynomial (Fin 2) k) :
    planeBracket k f g = MvPolynomial.pderiv 1 f * MvPolynomial.pderiv 0 g -
      MvPolynomial.pderiv 0 f * MvPolynomial.pderiv 1 g := rfl

/-- Mixed partial derivatives commute. -/
theorem pderiv_zero_pderiv_one (f : MvPolynomial (Fin 2) k) :
    MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 f) =
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n h =>
    simp only [Derivation.leibniz, map_add, smul_eq_mul, MvPolynomial.pderiv_X, h]
    fin_cases n <;> simp <;> ring

theorem planeBracket_antisymm (f g : MvPolynomial (Fin 2) k) :
    planeBracket k f g = -planeBracket k g f := by
  simp only [planeBracket_apply]; ring

theorem planeBracket_leibniz (f g h : MvPolynomial (Fin 2) k) :
    planeBracket k f (g * h) = planeBracket k f g * h + g * planeBracket k f h := by
  simp only [planeBracket_apply, Derivation.leibniz, smul_eq_mul]; ring

theorem planeBracket_jacobi (f g h : MvPolynomial (Fin 2) k) :
    planeBracket k f (planeBracket k g h) =
      planeBracket k (planeBracket k f g) h + planeBracket k g (planeBracket k f h) := by
  simp only [planeBracket_apply, Derivation.leibniz, smul_eq_mul, map_sub, AddMonoidHom.sub_apply,
    pderiv_zero_pderiv_one]
  ring

/-- `∂ₓ` of a function of `x` alone. -/
theorem pderiv_zero_aeval (p : k[X]) :
    MvPolynomial.pderiv 0 (aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) p) =
      aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    rcases n with _ | n
    · simp
    · simp [Derivation.leibniz_pow, MvPolynomial.algebraMap_eq]
      ring

/-- `∂_ξ` of a function of `x` alone vanishes. -/
theorem pderiv_one_aeval (p : k[X]) :
    MvPolynomial.pderiv 1 (aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) p) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | monomial n c => simp [Derivation.leibniz_pow, MvPolynomial.algebraMap_eq]

/-- Every vector field on the line is `ξ(x) ∂ₓ`. -/
theorem derivation_apply_eq (ξ : Derivation k k[X] k[X]) (p : k[X]) :
    ξ p = ξ Polynomial.X * derivative p := by
  have : ξ = Polynomial.mkDerivation k (ξ Polynomial.X) :=
    Polynomial.derivation_ext (by rw [Polynomial.mkDerivation_X])
  conv_lhs => rw [this]
  rw [Polynomial.mkDerivation_apply, smul_eq_mul, mul_comm]

variable (k)

/-- `Θ_{k[x]} ≅ k[x]` over `k[x]`, `ξ ↦ ξ(x)`. -/
def derivEquiv : Derivation k k[X] k[X] ≃ₗ[k[X]] k[X] :=
  { (Polynomial.mkDerivationEquiv k).symm with
    map_smul' := fun _ _ => rfl }

/-- The basis `∂ₓ` of the free `k[x]`-module `Θ_{k[x]}`. -/
def derivBasis : Module.Basis Unit k[X] (Derivation k k[X] k[X]) :=
  (Module.Basis.singleton Unit k[X]).map (derivEquiv k).symm

theorem derivBasis_apply : derivBasis k () = Polynomial.mkDerivation k 1 := by
  rw [derivBasis, Module.Basis.map_apply, Module.Basis.singleton_apply]
  rfl

/-- `k[x][ξ] ≅ k[x, ξ]`. -/
def planeEquiv : MvPolynomial Unit k[X] ≃+* MvPolynomial (Fin 2) k :=
  RingEquiv.ofRingHom
    (MvPolynomial.eval₂Hom (aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)).toRingHom
      fun _ => MvPolynomial.X 1)
    (MvPolynomial.eval₂Hom ((MvPolynomial.C).comp Polynomial.C)
      ![MvPolynomial.C Polynomial.X, MvPolynomial.X ()])
    (MvPolynomial.ringHom_ext (fun c => by simp) (fun i => by fin_cases i <;> simp))
    (MvPolynomial.ringHom_ext (fun p => by
      have h := Polynomial.ringHom_ext
        (f := (MvPolynomial.eval₂Hom ((MvPolynomial.C).comp Polynomial.C)
          ![MvPolynomial.C Polynomial.X, MvPolynomial.X ()]).comp
          ((aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)).toRingHom))
        (g := (MvPolynomial.C : k[X] →+* MvPolynomial Unit k[X])) (fun c => by simp) (by simp)
      simpa using RingHom.congr_fun h p) (fun _ => by simp))

/-- `Sym Θ_{k[x]} ≅ k[x, ξ]`. -/
def symEquiv : SymmetricAlgebra k[X] (Derivation k k[X] k[X]) ≃+* MvPolynomial (Fin 2) k :=
  (SymmetricAlgebra.equivMvPolynomial (derivBasis k)).toRingEquiv.trans (planeEquiv k)

variable {k}

theorem symEquiv_algebraMap (a : k[X]) :
    symEquiv k (algebraMap k[X] _ a) = aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) a := by
  simp [symEquiv, planeEquiv, MvPolynomial.algebraMap_eq]

theorem symEquiv_ι (ξ : Derivation k k[X] k[X]) :
    symEquiv k (SymmetricAlgebra.ι _ _ ξ) =
      aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) (ξ Polynomial.X) * MvPolynomial.X 1 := by
  have hξ : ξ = ξ Polynomial.X • derivBasis k () :=
    Polynomial.derivation_ext (by simp [derivBasis_apply])
  conv_lhs => rw [hξ]
  simp [symEquiv, planeEquiv, MvPolynomial.smul_eq_C_mul]

variable (k)

/-- The usual bracket on `Sym Θ_S` of the line `S = Spec k[x]`, transported from
`{f, g} = ∂_ξ f ∂ₓ g - ∂ₓ f ∂_ξ g` on `k[x, ξ]`. -/
def lineBracket : SymmetricAlgebra k[X] (Derivation k k[X] k[X]) →+
    SymmetricAlgebra k[X] (Derivation k k[X] k[X]) →+
      SymmetricAlgebra k[X] (Derivation k k[X] k[X]) :=
  AddMonoidHom.mk' (fun f => AddMonoidHom.mk'
      (fun g => (symEquiv k).symm (planeBracket k (symEquiv k f) (symEquiv k g)))
      (fun _ _ => by simp only [map_add]))
    (fun _ _ => AddMonoidHom.ext fun _ => by
      simp only [map_add, AddMonoidHom.mk'_apply, AddMonoidHom.add_apply])

variable {k}

theorem lineBracket_apply (f g : SymmetricAlgebra k[X] (Derivation k k[X] k[X])) :
    lineBracket k f g = (symEquiv k).symm (planeBracket k (symEquiv k f) (symEquiv k g)) := rfl

variable (k)

/-- The usual Poisson bracket on `Sym Θ_S = k[x, ∂ₓ]` for the line `S = Spec k[x]` over any
commutative ring `k`. -/
def lineTangentPoissonBracket : Algebra.TangentPoissonBracket k k[X] where
  br := lineBracket k
  antisymm f g := by rw [lineBracket_apply, lineBracket_apply, planeBracket_antisymm, map_neg]
  leibniz f g h := by
    simp only [lineBracket_apply, map_mul, planeBracket_leibniz, map_add,
      RingEquiv.symm_apply_apply]
  jacobi f g h := by
    simp only [lineBracket_apply, RingEquiv.apply_symm_apply]
    rw [planeBracket_jacobi, map_add]
  fun_fun a b := by
    rw [lineBracket_apply, symEquiv_algebraMap, symEquiv_algebraMap, planeBracket_apply,
      pderiv_one_aeval, pderiv_one_aeval, zero_mul, mul_zero, sub_zero, map_zero]
  vec_fun ξ a := by
    rw [lineBracket_apply, RingEquiv.symm_apply_eq, symEquiv_ι, symEquiv_algebraMap,
      symEquiv_algebraMap, planeBracket_apply, pderiv_one_aeval, derivation_apply_eq ξ a]
    simp [Derivation.leibniz]
  vec_vec ξ η := by
    rw [lineBracket_apply, RingEquiv.symm_apply_eq, symEquiv_ι, symEquiv_ι, symEquiv_ι,
      planeBracket_apply, Derivation.commutator_apply, derivation_apply_eq ξ (η _),
      derivation_apply_eq η (ξ _)]
    simp [Derivation.leibniz]
    ring

/-- The usual Poisson bracket on `Sym Θ_S` (functions on `T*S`) for the affine line
`S = Spec ℚ[x]`: `Sym Θ_S = ℚ[x, ξ]` with `ξ = ∂ₓ` and
`{f, g} = ∂_ξ f ∂ₓ g - ∂ₓ f ∂_ξ g`, so `{ξ, x} = 1`, `{x, x} = 0`, `{ξ, ξ} = 0`.
See more: beilinson-drinfeld-hitchin, §1.1.2, pdf p. 7 (the bracket on `Sym Θ_S`), for `S = 𝔸¹`. Catalogue: rt-con-poisson-normalizer-p-i-cl -/
def affineLineTangentPoissonBracket : Algebra.TangentPoissonBracket ℚ ℚ[X] :=
  lineTangentPoissonBracket ℚ

end RT.Witnesses.RepresentationTheory.GeometricLanglands.Oper.HamiltonianReduction
