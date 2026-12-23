import Canon.Skein.QuantumTrace.ChekhovFock


noncomputable section

namespace LinearMap.BilinForm.QuantumTorus

variable {R : Type*} [CommRing R] {E F : Type*} [AddCommGroup E] [AddCommGroup F] {ω ω' : Rˣ}
  {B : LinearMap.BilinForm ℤ E} {B' : LinearMap.BilinForm ℤ F}

variable (ω B) in
def basis : Module.Basis E R (QuantumTorus R ω B) :=
  have hmul : ∀ a b, monomial R ω B a * monomial R ω B b =
      algebraMap R _ ↑(ω ^ B a b) * monomial R ω B (a + b) := fun a b => by
    simp only [monomial]
    rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
    exact RingQuot.mkAlgHom_rel R (Or.inl ⟨a, b, rfl, rfl⟩)
  have h0 : monomial R ω B 0 = 1 :=
    Eq.trans (RingQuot.mkAlgHom_rel R (Or.inr ⟨rfl, rfl⟩)) (map_one _)
  have hop : ∀ (a c : E) (r : R), (AddMonoidAlgebra.basis E R).constr R
      (fun c => AddMonoidAlgebra.single (a + c) (↑(ω ^ B a c) : R)) (.single c r) =
        .single (a + c) (r * ↑(ω ^ B a c)) := fun a c r => by
    rw [← mul_one r, ← AddMonoidAlgebra.smul_single', map_smul, ← AddMonoidAlgebra.basis_apply,
      Module.Basis.constr_basis, AddMonoidAlgebra.smul_single', mul_one]
  let ρ : QuantumTorus R ω B →ₐ[R] Module.End R (AddMonoidAlgebra R E) :=
    RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun a => (AddMonoidAlgebra.basis E R).constr R
      fun c => AddMonoidAlgebra.single (a + c) (↑(ω ^ B a c) : R), by
      rintro x y (⟨a, b, rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · simp only [map_mul, AlgHom.commutes, FreeAlgebra.lift_ι_apply]
        refine (AddMonoidAlgebra.basis E R).ext fun c => ?_
        rw [AddMonoidAlgebra.basis_apply, Module.End.mul_apply, Module.End.mul_apply,
          Module.algebraMap_end_apply, hop, hop, hop, AddMonoidAlgebra.smul_single', ← add_assoc]
        congr 1
        simp only [one_mul, ← Units.val_mul, ← zpow_add, map_add, LinearMap.add_apply]
        ring_nf
      · simp only [FreeAlgebra.lift_ι_apply, map_one]
        refine (AddMonoidAlgebra.basis E R).ext fun c => ?_
        rw [AddMonoidAlgebra.basis_apply, hop, zero_add, map_zero, LinearMap.zero_apply,
          zpow_zero, Units.val_one, mul_one, Module.End.one_apply]⟩
  .mk (v := monomial R ω B)
    (LinearIndependent.of_comp
      (LinearMap.applyₗ (AddMonoidAlgebra.single (0 : E) (1 : R)) ∘ₗ ρ.toLinearMap) (by
      convert (AddMonoidAlgebra.basis E R).linearIndependent using 1
      funext a
      rw [Function.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        LinearMap.applyₗ_apply_apply, monomial, RingQuot.liftAlgHom_mkAlgHom_apply,
        FreeAlgebra.lift_ι_apply, ← AddMonoidAlgebra.basis_apply, Module.Basis.constr_basis,
        add_zero, map_zero, zpow_zero, Units.val_one, AddMonoidAlgebra.basis_apply]))
    (by
      rintro x -
      obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R _ x
      induction x using FreeAlgebra.induction with
      | grade0 r =>
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, ← h0]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      | grade1 a => exact Submodule.subset_span ⟨a, rfl⟩
      | mul x y hx hy =>
        have h := Submodule.mul_mem_mul hx hy
        rw [Submodule.span_mul_span, ← map_mul] at h
        refine Submodule.span_le.2 ?_ h
        rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
        dsimp only
        rw [SetLike.mem_coe, hmul, ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
      | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy)

variable (ω ω' B B') in
/-- The monomial map of an additive map `f : E →+ F` between two quantum tori: the `R`-linear map
from `QuantumTorus R ω B` to `QuantumTorus R ω' B'` whose value on each basis monomial `x^a`
(`monomial R ω B a`, `a : E`) is the monomial `y^(f a)`. Nothing beyond `R`-linearity is asked of
it, and in general it does not respect products.

See more: le-quantum-teichmuller-trace-map p.5
Convention: a quantum torus is presented here by its Weyl-normalised monomials, with
`x^a * x^b = ω ^ (B a b) • x^(a + b)`, so that `ω` plays the part of the square root of the
commutation parameter; exponent vectors live in any abelian group `E`, and an integer matrix `H`
enters through the additive map `k ↦ k ᵥ* H`. The ring `R`, the units `ω`, `ω'` and the forms
`B`, `B'` are arbitrary. -/
def monomialMap (f : E →+ F) : QuantumTorus R ω B →ₗ[R] QuantumTorus R ω' B' :=
  (basis ω B).constr R fun a => monomial R ω' B' (f a)

def bar (σ : R →+* R) (hσ : σ ω = ↑ω⁻¹) (hB : ∀ a b, B b a = -B a b) :
    QuantumTorus R ω B →+* (QuantumTorus R ω B)ᵐᵒᵖ :=
  letI : Algebra R (QuantumTorus R ω B)ᵐᵒᵖ := Algebra.compHom _ σ
  RingQuot.lift ⟨(FreeAlgebra.lift R fun a => MulOpposite.op (monomial R ω B a)).toRingHom, by
    have hmul : ∀ a b, monomial R ω B a * monomial R ω B b =
        algebraMap R _ ↑(ω ^ B a b) * monomial R ω B (a + b) := fun a b => by
      simp only [monomial]
      rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
      exact RingQuot.mkAlgHom_rel R (Or.inl ⟨a, b, rfl, rfl⟩)
    have hσn : ∀ n : ℤ, σ ↑(ω ^ n) = ↑(ω ^ (-n)) := fun n => by
      have hu : Units.map (σ : R →* R) ω = ω⁻¹ := Units.ext hσ
      rw [zpow_neg, ← inv_zpow, ← hu, ← map_zpow]; rfl
    rintro x y (⟨a, b, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_mul, AlgHom.commutes,
        FreeAlgebra.lift_ι_apply]
      show MulOpposite.op _ * MulOpposite.op _ =
        MulOpposite.op (algebraMap R _ (σ ↑(ω ^ B a b))) * MulOpposite.op _
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, hmul, hσn, ← hB, add_comm b a,
        Algebra.commutes]
    · simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_one, FreeAlgebra.lift_ι_apply]
      have h0 : monomial R ω B 0 = 1 :=
        Eq.trans (RingQuot.mkAlgHom_rel R (Or.inr ⟨rfl, rfl⟩)) (map_one _)
      rw [h0, MulOpposite.op_one]⟩

def IsBarInvariant (σ : R →+* R) (hσ : σ ω = ↑ω⁻¹) (hB : ∀ a b, B b a = -B a b)
    (z : QuantumTorus R ω B) : Prop :=
  (bar σ hσ hB z).unop = z

def IsBarInvariantMap (σ : R →+* R) (hσ : σ ω = ↑ω⁻¹) (hB : ∀ a b, B b a = -B a b)
    (hσ' : σ ω' = ↑ω'⁻¹) (hB' : ∀ a b, B' b a = -B' a b)
    (f : QuantumTorus R ω B → QuantumTorus R ω' B') : Prop :=
  ∀ z, f (bar σ hσ hB z).unop = (bar σ hσ' hB' (f z)).unop

end LinearMap.BilinForm.QuantumTorus

namespace Module.Basis

variable {ι ι' R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

def IsBasedSubmodule (b : Basis ι R V) {V' : Submodule R V} (b' : Basis ι' R V') : Prop :=
  ∀ j, ∃ i, b i = b' j

open Classical in
def basedProjection (b : Basis ι R V) {V' : Submodule R V} (b' : Basis ι' R V') : V →ₗ[R] V' :=
  b.constr R fun i => if h : ∃ j, (b' j : V) = b i then b' h.choose else 0

end Module.Basis
