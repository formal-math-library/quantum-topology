import Canon.Skein.Cluster.FockGoncharov.ModularDouble

noncomputable section

namespace WeightSpaceWidening

open LinearMap.BilinForm LinearMap.BilinForm.QuantumTorus

/-- The monomial `Z_f` lies in the weight space `T_ξ` whenever `2 ξ(e) = B(e,f) − B(f,e)` for
every `e`, for any form `B`, skew or not. -/
theorem monomial_mem_weightSpace_of_sub {R : Type*} [CommRing R] {E : Type*} [AddCommGroup E]
    (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) (ξ : Module.Dual ℤ E) (f : E)
    (hξ : ∀ e, 2 * ξ e = B e f - B f e) :
    monomial R ω B f ∈ weightSpace ω B ξ := by
  have zMul : ∀ c d : E, monomial R ω B c * monomial R ω B d =
      algebraMap R _ ↑(ω ^ B c d) * monomial R ω B (c + d) := by
    intro c d
    simp only [monomial]
    rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
    exact RingQuot.mkAlgHom_rel R (Or.inl ⟨c, d, rfl, rfl⟩)
  rw [mem_weightSpace]
  intro e
  rw [zMul, zMul, Algebra.smul_def, ← mul_assoc, ← map_mul, ← Units.val_mul, ← zpow_add, hξ e,
    sub_add_cancel, add_comm f e]

/-- The form `B(e, f) = 2 e₀ f₁` on `ℤ²`: bilinear over `ℤ`, not skew. -/
def nonSkewForm : LinearMap.BilinForm ℤ (Fin 2 → ℤ) :=
  2 • (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 1)

/-- The value of `nonSkewForm`: `B(e, f) = 2 (e₀ f₁)`. -/
theorem nonSkewForm_apply (e f : Fin 2 → ℤ) : nonSkewForm e f = 2 * (e 0 * f 1) := by
  simp [nonSkewForm]

/-- The witness: for any commutative ring `R` and unit `ω`, in the quantum torus of the
non-skew form `B(e, f) = 2 e₀ f₁` on `ℤ²`, the monomial `Z_{e₁}` lies in the weight space of the
nonzero weight `ξ(e) = e₀`. -/
theorem monomial_single_one_mem_weightSpace {R : Type*} [CommRing R] (ω : Rˣ) :
    monomial R ω nonSkewForm (Pi.single 1 1) ∈
      weightSpace ω nonSkewForm (LinearMap.proj 0 : Module.Dual ℤ (Fin 2 → ℤ)) := by
  apply monomial_mem_weightSpace_of_sub
  intro e
  simp [nonSkewForm_apply]

/-- The source's standing assumption fails at this instance: `B(e, f) = 2 e₀ f₁` is not skew,
as `B(e₁, e₀) = 0` while `-B(e₀, e₁) = -2`. -/
theorem nonSkewForm_not_skew : ¬ ∀ a b : Fin 2 → ℤ, nonSkewForm b a = -nonSkewForm a b := by
  intro h
  have h01 := h (Pi.single 0 1) (Pi.single 1 1)
  simp [nonSkewForm_apply] at h01

/-- The printed case back: for skew `B`, `Z_f ∈ T_{B(·,f)}`. -/
theorem monomial_mem_weightSpace_skew {R : Type*} [CommRing R] {E : Type*} [AddCommGroup E]
    (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) (hB : ∀ a b, B b a = -B a b) (f : E) :
    monomial R ω B f ∈ weightSpace ω B (B.flip f) := by
  apply monomial_mem_weightSpace_of_sub
  intro e
  change 2 * B e f = B e f - B f e
  rw [hB e f]
  ring

end WeightSpaceWidening
