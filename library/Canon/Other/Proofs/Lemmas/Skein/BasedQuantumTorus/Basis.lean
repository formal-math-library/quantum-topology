import Canon.Other.Proofs.Skein.BasedQuantumTorus.Basic
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The monomial basis of a based quantum torus

The universal property of a based quantum torus, its regular representation on finitely supported
functions, and the basis of monomials that this yields.
-/

namespace Canon.BasedQuantumTorus

variable {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] (u : Rˣ) (L : Matrix ι ι ℤ)

@[simp]
theorem monomial_zero : monomial u L 0 = 1 := by
  simpa [monomial] using mk_rel u L (Or.inl ⟨rfl, rfl⟩)

theorem monomial_mul_monomial (a b : ι → ℤ) :
    monomial u L a * monomial u L b =
      ((u ^ (a ⬝ᵥ L.mulVec b) : Rˣ) : R) • monomial u L (a + b) := by
  simpa [monomial, map_mul, map_smul] using mk_rel u L (Or.inr ⟨a, b, rfl, rfl⟩)

section Lift

variable {u L} {A : Type*} [Semiring A] [Algebra R A]

/-- The algebra map out of a quantum torus given by a family that satisfies the relations of the
monomials. -/
noncomputable def lift (f : (ι → ℤ) → A) (h₀ : f 0 = 1)
    (h : ∀ a b, f a * f b = ((u ^ (a ⬝ᵥ L.mulVec b) : Rˣ) : R) • f (a + b)) :
    BasedQuantumTorus u L →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R f, by
    rintro x y (⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩) <;> simp [h₀, h]⟩

@[simp]
theorem lift_monomial (f : (ι → ℤ) → A) (h₀ : f 0 = 1)
    (h : ∀ a b, f a * f b = ((u ^ (a ⬝ᵥ L.mulVec b) : Rˣ) : R) • f (a + b)) (a : ι → ℤ) :
    lift f h₀ h (monomial u L a) = f a := by
  simp only [lift, monomial, mk]
  erw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp

/-- Two algebra maps out of a quantum torus that agree on monomials are equal. -/
@[ext]
theorem algHom_ext {f g : BasedQuantumTorus u L →ₐ[R] A}
    (h : ∀ a, f (monomial u L a) = g (monomial u L a)) : f = g :=
  RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext h))

end Lift

theorem induction_on {motive : BasedQuantumTorus u L → Prop} (x : BasedQuantumTorus u L)
    (algebraMap : ∀ r, motive (algebraMap R _ r)) (monomial : ∀ a, motive (monomial u L a))
    (mul : ∀ x y, motive x → motive y → motive (x * y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  obtain ⟨z, rfl⟩ := mk_surjective u L x
  induction z using FreeAlgebra.induction with
  | grade0 r => simpa using algebraMap r
  | grade1 a => exact monomial a
  | mul a b ha hb => simpa using mul _ _ ha hb
  | add a b ha hb => simpa using add _ _ ha hb

/-- Left multiplication by `M^a` on coordinates with respect to the monomials. -/
noncomputable def mulMonomialEnd (a : ι → ℤ) : Module.End R ((ι → ℤ) →₀ R) :=
  Finsupp.linearCombination R fun b =>
    Finsupp.single (a + b) ((u ^ (a ⬝ᵥ L.mulVec b) : Rˣ) : R)

theorem mulMonomialEnd_single (a b : ι → ℤ) (r : R) :
    mulMonomialEnd u L a (Finsupp.single b r) =
      Finsupp.single (a + b) (r * ((u ^ (a ⬝ᵥ L.mulVec b) : Rˣ) : R)) := by
  simp [mulMonomialEnd]

/-- The regular representation of a quantum torus on coordinates. -/
noncomputable def leftRegular : BasedQuantumTorus u L →ₐ[R] Module.End R ((ι → ℤ) →₀ R) :=
  lift (mulMonomialEnd u L)
    (by ext b; simp [mulMonomialEnd_single])
    (fun a c => by
      refine Finsupp.lhom_ext fun b r => ?_
      simp only [Module.End.mul_apply, LinearMap.smul_apply, mulMonomialEnd_single,
        Finsupp.smul_single, smul_eq_mul, add_assoc, Matrix.mulVec_add, add_dotProduct,
        dotProduct_add, zpow_add, Units.val_mul]
      congr 1
      ring)

/-- The element with given coordinates with respect to the monomials. -/
noncomputable def ofCoeff : ((ι → ℤ) →₀ R) →ₗ[R] BasedQuantumTorus u L :=
  Finsupp.linearCombination R (monomial u L)

theorem ofCoeff_leftRegular (x : BasedQuantumTorus u L) (v : (ι → ℤ) →₀ R) :
    ofCoeff u L (leftRegular u L x v) = x * ofCoeff u L v := by
  induction x using induction_on u L generalizing v with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | monomial a =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [map_add, hv, hw, mul_add]
    | single b r =>
      simp [leftRegular, mulMonomialEnd_single, ofCoeff, monomial_mul_monomial, smul_smul]
  | mul x y hx hy => simp [map_mul, Module.End.mul_apply, hx, hy, mul_assoc]
  | add x y hx hy => simp [map_add, LinearMap.add_apply, hx, hy, add_mul]

theorem linearIndependent_monomial : LinearIndependent R (monomial u L) := by
  have h : ∀ v : (ι → ℤ) →₀ R, leftRegular u L (ofCoeff u L v) (Finsupp.single 0 1) = v := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp_all
    | single b r => simp [ofCoeff, leftRegular, mulMonomialEnd_single]
  exact fun v w hvw => by rw [← h v, ← h w]; exact congrArg (fun x => leftRegular u L x _) hvw

theorem mem_span_monomial (x : BasedQuantumTorus u L) :
    x ∈ Submodule.span R (Set.range (monomial u L)) := by
  rw [Finsupp.mem_span_range_iff_exists_finsupp]
  refine ⟨leftRegular u L x (Finsupp.single 0 1), ?_⟩
  rw [← Finsupp.linearCombination_apply R]
  refine (ofCoeff_leftRegular u L x _).trans ?_
  simp [ofCoeff]

/-- The basis of a quantum torus formed by its monomials. -/
noncomputable def basis : Module.Basis (ι → ℤ) R (BasedQuantumTorus u L) :=
  Module.Basis.mk (linearIndependent_monomial u L) fun x _ => mem_span_monomial u L x

@[simp]
theorem basis_apply (a : ι → ℤ) : basis u L a = monomial u L a :=
  Module.Basis.mk_apply _ _ _

@[simp]
theorem basis_repr_monomial (a : ι → ℤ) :
    (basis u L).repr (monomial u L a) = Finsupp.single a 1 := by
  rw [← basis_apply, Module.Basis.repr_self]

theorem monomial_injective [Nontrivial R] : Function.Injective (monomial u L) :=
  (linearIndependent_monomial u L).injective

instance [Nontrivial R] : Nontrivial (BasedQuantumTorus u L) :=
  (basis u L).repr.toEquiv.nontrivial

/-- Two monomials commute up to the unit `u ^ (aᵀLb - bᵀLa)`. -/
theorem monomial_mul_monomial_comm (a b : ι → ℤ) :
    monomial u L a * monomial u L b =
      ((u ^ (a ⬝ᵥ L.mulVec b - b ⬝ᵥ L.mulVec a) : Rˣ) : R) •
        (monomial u L b * monomial u L a) := by
  rw [monomial_mul_monomial, monomial_mul_monomial, smul_smul, add_comm b, ← Units.val_mul,
    ← zpow_add, sub_add_cancel]

theorem monomial_mul_neg_smul (a : ι → ℤ) :
    monomial u L a * (((u ^ (a ⬝ᵥ L.mulVec a) : Rˣ) : R) • monomial u L (-a)) = 1 := by
  simp [monomial_mul_monomial, Matrix.mulVec_neg, smul_smul, ← Units.val_mul]

theorem neg_smul_mul_monomial (a : ι → ℤ) :
    (((u ^ (a ⬝ᵥ L.mulVec a) : Rˣ) : R) • monomial u L (-a)) * monomial u L a = 1 := by
  simp [monomial_mul_monomial, smul_smul, ← Units.val_mul]

theorem isUnit_monomial (a : ι → ℤ) : IsUnit (monomial u L a) :=
  ⟨⟨_, _, monomial_mul_neg_smul u L a, neg_smul_mul_monomial u L a⟩, rfl⟩

theorem gen_mul_gen [DecidableEq ι] (i j : ι) :
    gen u L i * gen u L j = ((u ^ (L i j - L j i) : Rˣ) : R) • (gen u L j * gen u L i) := by
  simp [gen, monomial_mul_monomial_comm u L (Pi.single i 1)]

end Canon.BasedQuantumTorus
