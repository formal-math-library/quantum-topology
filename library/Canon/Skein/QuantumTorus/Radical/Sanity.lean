import Canon.Skein.QuantumTorus.Radical
import Mathlib.Data.Complex.Basic

namespace LinearMap.BilinForm

/-- The symplectic form `⟨a, b⟩ = a₁ b₂ - a₂ b₁` on `ℤ²`, the smallest form with an odd value. -/
def twistedHomTestForm : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.fst ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ) -
    (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.snd ℤ ℤ ℤ) (LinearMap.fst ℤ ℤ ℤ)

/-- Evaluation of the helper form. -/
theorem twistedHomTestForm_apply (a b : ℤ × ℤ) :
    twistedHomTestForm a b = a.1 * b.2 - a.2 * b.1 := by
  simp [twistedHomTestForm]

/-- The constant map `ζ ≡ 1` into `ℂ*` is a twisted homomorphism for `B` exactly when
every value `B(α, β)` is even.
Catalogue: qt-def-twisted-homomorphism-twisted-by-a-bilinear-form. -/
theorem isTwistedHom_const_one_iff {E : Type*} [AddCommGroup E] (B : LinearMap.BilinForm ℤ E) :
    B.IsTwistedHom (fun _ => (1 : ℂˣ)) ↔ ∀ α β, Even (B α β) := by
  have h1 : (1 : ℂˣ) ≠ -1 := fun h => by
    have h2 : ((1 : ℂˣ) : ℂ) = ((-1 : ℂˣ) : ℂ) := congrArg Units.val h
    rw [Units.val_neg, Units.val_one, eq_neg_iff_add_eq_zero, one_add_one_eq_two] at h2
    exact two_ne_zero h2
  simp only [IsTwistedHom, mul_one]
  refine forall₂_congr fun α β => ?_
  rw [neg_one_zpow_eq_ite]
  split_ifs with h <;> simp [h, h1]

/-- Test, concretely: for the symplectic form on `ℤ²` (whose value on `(1,0), (0,1)` is `1`,
odd) the constant map `ζ ≡ 1` into `ℂ*` is not a twisted homomorphism.
Catalogue: qt-def-twisted-homomorphism-twisted-by-a-bilinear-form. -/
theorem not_isTwistedHom_const_one_testForm :
    ¬ twistedHomTestForm.IsTwistedHom (fun _ => (1 : ℂˣ)) := by
  rw [isTwistedHom_const_one_iff]
  intro h
  have h10 := h (1, 0) (0, 1)
  rw [twistedHomTestForm_apply] at h10
  simp at h10

/-- A genuine twisted homomorphism that is not a homomorphism: for the symplectic form on `ℤ²`,
`ζ(a) = (-1)^{a₁ a₂}` satisfies `ζ(a + b) = (-1)^{⟨a, b⟩} ζ(a) ζ(b)`, since
`(a₁ + b₁)(a₂ + b₂) ≡ a₁ a₂ + b₁ b₂ + (a₁ b₂ - a₂ b₁) mod 2`.
Catalogue: qt-def-twisted-homomorphism-twisted-by-a-bilinear-form. -/
theorem isTwistedHom_testForm_parity :
    twistedHomTestForm.IsTwistedHom fun a => (-1 : ℂˣ) ^ (a.1 * a.2) := by
  intro a b
  simp only [twistedHomTestForm_apply, Prod.fst_add, Prod.snd_add]
  have e : (a.1 + b.1) * (a.2 + b.2) =
      a.1 * b.2 - a.2 * b.1 + a.1 * a.2 + b.1 * b.2 + 2 * (a.2 * b.1) := by ring
  rw [← zpow_add, ← zpow_add, e, zpow_add _ _ (2 * (a.2 * b.1)),
    (even_two_mul (a.2 * b.1)).neg_one_zpow, mul_one]

/-- Degenerate case: twisted by the zero form, a twisted homomorphism is exactly a homomorphism
`ζ(α + β) = ζ(α) ζ(β)` (no sign).
Catalogue: qt-def-twisted-homomorphism-twisted-by-a-bilinear-form. -/
theorem isTwistedHom_zero_iff {E : Type*} [AddCommGroup E] (ζ : E → ℂˣ) :
    (0 : LinearMap.BilinForm ℤ E).IsTwistedHom ζ ↔ ∀ α β, ζ (α + β) = ζ α * ζ β := by
  simp only [IsTwistedHom, LinearMap.zero_apply, zpow_zero, one_mul]

/-- Mathlib agreement: the radical `Ker σ = {α | ∀ β, σ(α, β) = 0}` of an integer bilinear form
is Mathlib's `LinearMap.ker σ`, the form being read as a linear map `E →ₗ[ℤ] E →ₗ[ℤ] ℤ`.
Catalogue: qt-def-kernel-radical-of-a-bilinear-form. -/
theorem ker_eq_setOf_forall_eq_zero_agreement {E : Type*} [AddCommGroup E]
    (σ : LinearMap.BilinForm ℤ E) :
    (LinearMap.ker σ : Set E) = {α | ∀ β, σ α β = 0} := by
  ext α
  simp only [SetLike.mem_coe, LinearMap.mem_ker, Set.mem_ofPred_eq]
  exact LinearMap.ext_iff

/-- Mathlib agreement: the `N`-kernel `Ker_N σ = {α | ∀ β, σ(α, β) ∈ Nℤ}` of an integer bilinear
form is `LinearMap.BilinForm.leftKernelMod σ N` (for every `N`, in particular `N ≥ 1`).
Catalogue: qt-def-n-kernel-of-the-bilinear-form. -/
theorem leftKernelMod_eq_setOf_mem_zmultiples_agreement {E : Type*} [AddCommGroup E]
    (σ : LinearMap.BilinForm ℤ E) (N : ℕ) :
    (leftKernelMod σ N : Set E) = {α | ∀ β, σ α β ∈ AddSubgroup.zmultiples (N : ℤ)} := by
  ext α
  unfold leftKernelMod
  simp [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.mem_zmultiples_iff]

end LinearMap.BilinForm
