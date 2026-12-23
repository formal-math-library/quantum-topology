import Canon.RingTheory.ClusterAlgebra.SurfaceGrading.QuantumTori
import Canon.RingTheory.ClusterAlgebra.SurfaceGrading.QuantumTori.Widening.Agreement
import Canon.Skein.QuantumTorus.Based
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift

noncomputable section

open Matrix

namespace SurfaceGradingSanity

section QuantumTori

open LinearMap.BilinForm LinearMap.BilinForm.QuantumTorus

variable {R : Type*} [CommRing R]

theorem monomial_mul_monomial {E : Type*} [AddCommGroup E] (ω : Rˣ)
    (B : LinearMap.BilinForm ℤ E) (a b : E) :
    monomial R ω B a * monomial R ω B b = algebraMap R _ ↑(ω ^ B a b) * monomial R ω B (a + b) := by
  simp only [monomial]
  rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
  exact RingQuot.mkAlgHom_rel R (Or.inl ⟨a, b, rfl, rfl⟩)

theorem monomial_zero {E : Type*} [AddCommGroup E] (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) :
    monomial R ω B 0 = 1 :=
  Eq.trans (RingQuot.mkAlgHom_rel R (Or.inr ⟨rfl, rfl⟩)) (map_one _)

/-- Characterisation: the defining relation `XY = qYX` of `W_q`.
Catalogue: qt-def-quantum-2-torus. -/
theorem X_mul_Y (q : Rˣ) : QuantumTwoTorus.X R q * QuantumTwoTorus.Y R q =
    algebraMap R _ ↑q * (QuantumTwoTorus.Y R q * QuantumTwoTorus.X R q) := by
  simp only [QuantumTwoTorus.X, QuantumTwoTorus.Y]
  rw [monomial_mul_monomial, monomial_mul_monomial, add_comm (Pi.single 1 1 : Fin 2 → ℤ)]
  simp [QuantumTwoTorus.form_apply]

/-- The algebra map `W_1 → R[ℤ²]`, `Z_a ↦ e^a`. -/
def toLaurent (R : Type*) [CommRing R] :
    QuantumTwoTorus R 1 →ₐ[R] AddMonoidAlgebra R (Fin 2 → ℤ) :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun a => AddMonoidAlgebra.single a 1, by
    rintro x y (⟨a, b, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp [AddMonoidAlgebra.single_mul_single]
    · simp [AddMonoidAlgebra.one_def]⟩

/-- The algebra map `R[ℤ²] → W_1`, `e^a ↦ Z_a`. -/
def ofLaurent (R : Type*) [CommRing R] :
    AddMonoidAlgebra R (Fin 2 → ℤ) →ₐ[R] QuantumTwoTorus R 1 :=
  AddMonoidAlgebra.lift R (QuantumTwoTorus R 1) (Fin 2 → ℤ)
    ⟨⟨fun a => monomial R 1 QuantumTwoTorus.form (Multiplicative.toAdd a),
      monomial_zero 1 _⟩, fun a b => by simp [monomial_mul_monomial]⟩

theorem toLaurent_monomial (a : Fin 2 → ℤ) :
    toLaurent R (monomial R 1 QuantumTwoTorus.form a) =
      AddMonoidAlgebra.single a 1 := by
  rw [toLaurent, monomial, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

theorem ofLaurent_single (a : Fin 2 → ℤ) :
    ofLaurent R (AddMonoidAlgebra.single a 1) =
      monomial R 1 QuantumTwoTorus.form a := by
  rw [ofLaurent, AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- For `q = 1`, `W_q` is the commutative Laurent polynomial algebra `R[X^{±1}, Y^{±1}]`
(the group algebra of `ℤ²`), by an isomorphism with `X ↦ X`, `Y ↦ Y`.
Catalogue: qt-def-quantum-2-torus. -/
theorem quantumTwoTorus_one_equiv :
    ∃ e : QuantumTwoTorus R 1 ≃ₐ[R] AddMonoidAlgebra R (Fin 2 → ℤ),
      e (QuantumTwoTorus.X R 1) = AddMonoidAlgebra.single (Pi.single 0 1) 1 ∧
      e (QuantumTwoTorus.Y R 1) = AddMonoidAlgebra.single (Pi.single 1 1) 1 := by
  refine ⟨AlgEquiv.ofAlgHom (toLaurent R) (ofLaurent R)
    (AddMonoidAlgebra.algHom_ext (fun a => ?_) (Subsingleton.elim _ _))
    (RingQuot.ringQuot_ext' R _ _ (FreeAlgebra.hom_ext (funext fun a => ?_))), ?_, ?_⟩
  · rw [AlgHom.comp_apply, ofLaurent_single, toLaurent_monomial, AlgHom.id_apply]
  · simp only [Function.comp_apply, AlgHom.comp_apply, AlgHom.id_apply]
    exact (congrArg (ofLaurent R) (toLaurent_monomial a)).trans (ofLaurent_single a)
  · exact toLaurent_monomial _
  · exact toLaurent_monomial _

/-- For `q = 1`, the algebra map `W_1 → R[ℤ²]`, `Z_a ↦ e^a`, sends `Y` to `e^{e₁}` — not
the fallbacks `0` or `1`, and not the image `e^{e₀}` of `X`.
Catalogue: qt-def-quantum-2-torus. -/
theorem toLaurent_Y :
    toLaurent R (QuantumTwoTorus.Y R 1) = AddMonoidAlgebra.single (Pi.single 1 1) 1 :=
  toLaurent_monomial _

/-- Characterisation: in FG's torus for `ε = [[0, 1], [-1, 0]]` (`λ = ε⁻¹ = -ε`, `det ε = 1`),
`q^{-λ₀₁} A₀A₁ = q^{-λ₁₀} A₁A₀` reads `A₀A₁ = q^{-2} A₁A₀`.
Catalogue: qt-con-quantum-cluster-algebra-of-berenstein-zelevinsky. -/
theorem nondegenerateQuantumTorus_rel_two (ω : Rˣ) :
    letI hε : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det ≠ 0 := by
      simp [Matrix.det_fin_two_of]
    (monomial R ω _ (Pi.single 0 1) * monomial R ω _ (Pi.single 1 1) :
        ClusterAlgebra.nondegenerateQuantumTorus R ω !![0, 1; -1, 0] hε) =
      algebraMap R _ ↑(ω ^ (-2 : ℤ)) * (monomial R ω _ (Pi.single 1 1) *
        monomial R ω _ (Pi.single 0 1)) := by
  rw [monomial_mul_monomial, monomial_mul_monomial, add_comm (Pi.single 1 1 : Fin 2 → ℤ),
    ← mul_assoc, ← map_mul, ← Units.val_mul, ← zpow_add]
  simp [Matrix.adjugate_fin_two_of]

/-- Characterisation: for `ε = diag([[0, 1], [-1, 0]], 2)` (`det ε = 2`, `λ₀₁ = -1`, `λ₁₀ = 1`,
`ω = q^{1/2}`), `A₀A₁ = q^{-2} A₁A₀ = ω^{-4} A₁A₀`; this separates `λ = ε⁻¹` from `-ε`.
Catalogue: qt-con-quantum-cluster-algebra-of-berenstein-zelevinsky. -/
theorem nondegenerateQuantumTorus_rel_three (ω : Rˣ) :
    letI hε : (!![0, 1, 0; -1, 0, 0; 0, 0, 2] : Matrix (Fin 3) (Fin 3) ℤ).det ≠ 0 := by
      simp [Matrix.det_fin_three]
    (monomial R ω _ (Pi.single 0 1) * monomial R ω _ (Pi.single 1 1) :
        ClusterAlgebra.nondegenerateQuantumTorus R ω !![0, 1, 0; -1, 0, 0; 0, 0, 2] hε) =
      algebraMap R _ ↑(ω ^ (-4 : ℤ)) * (monomial R ω _ (Pi.single 1 1) *
        monomial R ω _ (Pi.single 0 1)) := by
  rw [monomial_mul_monomial, monomial_mul_monomial, add_comm (Pi.single 1 1 : Fin 3 → ℤ),
    ← mul_assoc, ← map_mul, ← Units.val_mul, ← zpow_add]
  simp [Matrix.adjugate_fin_three_of]

section Generic

variable (q : Rˣ)

/-- For every `q` the generator `X` is invertible in `W_q`. -/
theorem isUnit_X : IsUnit (QuantumTwoTorus.X R q) := ⟨QuantumTwoTorus.unitX, rfl⟩

/-- For every `q` the generator `Y` is invertible in `W_q`. -/
theorem isUnit_Y : IsUnit (QuantumTwoTorus.Y R q) := ⟨QuantumTwoTorus.unitY, rfl⟩

/-- The presentation, for every `q`: given units `x`, `y` of an `R`-algebra `A` with
`xy = q·yx`, exactly one `R`-algebra map `W_q → A` sends `X` to `x` and `Y` to `y`. -/
theorem existsUnique_algHom_X_Y {A : Type*} [Ring A] [Algebra R A] (x y : Aˣ)
    (h : (x : A) * y = algebraMap R A q * (y * x)) :
    ∃! φ : QuantumTwoTorus R q →ₐ[R] A,
      φ (QuantumTwoTorus.X R q) = x ∧ φ (QuantumTwoTorus.Y R q) = y :=
  QuantumTwoTorus.existsUnique_algHom x y h

/-- The monomial basis, for every `q`: the ordered products `Y^b X^a`, `(a, b) ∈ ℤ²`, of powers
of the units with values `Y` and `X` form a basis of `W_q` over `R`. So `W_q` is not the zero
ring, nor a quotient in which monomials collapse when `q ≠ 1`. -/
theorem exists_basis_Y_zpow_mul_X_zpow :
    ∃ (x y : (QuantumTwoTorus R q)ˣ) (b : Module.Basis (Fin 2 → ℤ) R (QuantumTwoTorus R q)),
      (x : QuantumTwoTorus R q) = QuantumTwoTorus.X R q ∧
      (y : QuantumTwoTorus R q) = QuantumTwoTorus.Y R q ∧
      ∀ a, b a = ((y ^ a 1 * x ^ a 0 : (QuantumTwoTorus R q)ˣ) : QuantumTwoTorus R q) :=
  ⟨QuantumTwoTorus.unitX, QuantumTwoTorus.unitY, basis q QuantumTwoTorus.form, rfl, rfl,
    fun a => by
      rw [← QuantumTwoTorus.monomial_eq]
      unfold basis
      exact Module.Basis.mk_apply _ _ a⟩

/-- For `q ≠ 1` over a nontrivial ring `X` and `Y` do not commute: `XY - YX = (q - 1) YX` and
`YX` is the basis monomial of weight `(1, 1)`. -/
theorem X_mul_Y_ne_Y_mul_X [Nontrivial R] (hq : q ≠ 1) :
    QuantumTwoTorus.X R q * QuantumTwoTorus.Y R q ≠
      QuantumTwoTorus.Y R q * QuantumTwoTorus.X R q := by
  intro h
  have hb : ∀ a, basis q QuantumTwoTorus.form a = monomial R q QuantumTwoTorus.form a := by
    intro a
    unfold basis
    exact Module.Basis.mk_apply _ _ a
  have hYX : QuantumTwoTorus.Y R q * QuantumTwoTorus.X R q =
      basis q QuantumTwoTorus.form (Pi.single 1 1 + Pi.single 0 1) := by
    rw [hb]
    simp only [QuantumTwoTorus.X, QuantumTwoTorus.Y]
    rw [monomial_mul_monomial]
    simp [QuantumTwoTorus.form_apply]
  rw [X_mul_Y, hYX, ← Algebra.smul_def] at h
  have h2 := congrArg (fun v => (basis q QuantumTwoTorus.form).repr v
    (Pi.single 1 1 + Pi.single 0 1)) h
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same] at h2
  exact hq (Units.ext h2)

end Generic

end QuantumTori

end SurfaceGradingSanity

