/-
The Maslov index of a Lagrangian subspace, its image under a shear and the directions of the shear.
-/
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Inertia.ToQuadraticForm
import Canon.LinearAlgebra.MaslovIndex
import Mathlib.LinearAlgebra.QuadraticForm.Isometry

/-!
# The Maslov index of a shear

Let `a j`, `q j` be vectors of a space with an alternating form `β` such that `β (a j) (q k)` is
`1` for `j = k` and `0` otherwise, and let the space have at most as many dimensions as there are
vectors.  Let three isotropic subspaces contain the `q j`, the sheared vectors
`q j + ∑ k, A j k • a k` and the `a j`.  Then `A` is symmetric and the Maslov index of the three
subspaces is minus the signature of `A`.

## Main results

* `FurtherProofs.BookValue.maslovIndexB_of_shear`.
-/

open Module Finset

noncomputable section

namespace FurtherProofs.BookValue

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {β : LinearMap.BilinForm ℝ V}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {a q : ι → V}

/-- The value of a combination of the vectors `a j` on the vector `q k`. -/
theorem apply_sum_smul (hβ : ∀ j k, β (a j) (q k) = if j = k then 1 else 0) (c : ι → ℝ) (k : ι) :
    β (∑ j, c j • a j) (q k) = c k := by
  simp [map_sum, hβ]

/-- The value of the vector `a k` on a combination of the vectors `q j`. -/
theorem apply_sum_smul' (hβ : ∀ j k, β (a j) (q k) = if j = k then 1 else 0) (c : ι → ℝ) (k : ι) :
    β (a k) (∑ j, c j • q j) = c k := by
  simp [map_sum, hβ]

/-- Vectors of two isotropic subspaces which are dual to each other span the space, and the
coordinates are values of the form. -/
theorem eq_sum_add_sum [FiniteDimensional ℝ V]
    (hβ : ∀ j k, β (a j) (q k) = if j = k then 1 else 0) (haa : ∀ j k, β (a j) (a k) = 0)
    (hqq : ∀ j k, β (q j) (q k) = 0) (hdim : finrank ℝ V ≤ 2 * Fintype.card ι) (x : V) :
    x = ∑ j, β x (q j) • a j + ∑ j, β (a j) x • q j := by
  have hl : LinearIndependent ℝ (Sum.elim a q) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    simp only [Sum.elim_inl, Sum.elim_inr] at hg
    rintro (k | k)
    · have h := congrArg (fun v => β v (q k)) hg
      simp only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply,
        apply_sum_smul hβ (fun j => g (.inl j))] at h
      simpa [map_sum, hqq] using h
    · have h := congrArg (fun v => β (a k) v) hg
      simp only [map_add, map_zero, apply_sum_smul' hβ (fun j => g (.inr j))] at h
      simpa [map_sum, haa] using h
  have hcard := hl.fintype_card_le_finrank
  rw [Fintype.card_sum, ← two_mul] at hcard
  have hs : Submodule.span ℝ (Set.range (Sum.elim a q)) = ⊤ :=
    hl.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_sum, ← two_mul]; omega)
  let F : V →ₗ[ℝ] V := ∑ j, (β.flip (q j)).smulRight (a j) + ∑ j, (β (a j)).smulRight (q j)
  have hF : ∀ v, F v = ∑ j, β v (q j) • a j + ∑ j, β (a j) v • q j := fun v => by
    simp [F, LinearMap.sum_apply]
  have key : F = LinearMap.id := by
    refine LinearMap.ext_on hs ?_
    rintro _ ⟨k | k, rfl⟩
    · rw [Sum.elim_inl, hF]
      simp [hβ, haa]
    · rw [Sum.elim_inr, hF]
      simp [hβ, hqq]
  rw [← hF, key, LinearMap.id_apply]

/-- **The Maslov index of a shear** is minus the signature of its matrix. -/
theorem maslovIndexB_of_shear [FiniteDimensional ℝ V] (hβ' : ∀ v w, β v w = -β w v)
    {L₁ L₂ L₃ : Submodule ℝ V} (h₁ : ∀ x ∈ L₁, ∀ y ∈ L₁, β x y = 0)
    (h₂ : ∀ x ∈ L₂, ∀ y ∈ L₂, β x y = 0) (h₃ : ∀ x ∈ L₃, ∀ y ∈ L₃, β x y = 0)
    (A : Matrix ι ι ℝ) (hq : ∀ j, q j ∈ L₁) (hqa : ∀ j, q j + ∑ k, A j k • a k ∈ L₂)
    (ha : ∀ j, a j ∈ L₃) (hβ : ∀ j k, β (a j) (q k) = if j = k then 1 else 0)
    (hdim : finrank ℝ V ≤ 2 * Fintype.card ι) :
    A.IsSymm ∧ β.maslovIndexB L₁ L₂ L₃ = -A.signature := by
  have haa : ∀ j k, β (a j) (a k) = 0 := fun j k => h₃ _ (ha j) _ (ha k)
  have hqq : ∀ j k, β (q j) (q k) = 0 := fun j k => h₁ _ (hq j) _ (hq k)
  have hqa' : ∀ j k, β (q j) (a k) = -(if k = j then 1 else 0) := fun j k => by
    rw [hβ', hβ]
  have hA : A.IsSymm := Matrix.IsSymm.ext fun j k => by
    have h := h₂ _ (hqa j) _ (hqa k)
    simp only [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, hqq, haa, hqa', hβ] at h
    simp at h
    linarith
  have hexp := eq_sum_add_sum hβ haa hqq hdim
  refine ⟨hA, ?_⟩
  -- the pairs of the domain are combinations of the vectors and of the sheared vectors
  let f₁ : (ι → ℝ) →ₗ[ℝ] V := -∑ j, (LinearMap.proj j).smulRight (q j)
  let f₂ : (ι → ℝ) →ₗ[ℝ] V := ∑ j, (LinearMap.proj j).smulRight (q j + ∑ k, A j k • a k)
  have hf₁ : ∀ c, f₁ c = -∑ j, c j • q j := fun c => by simp [f₁, LinearMap.sum_apply]
  have hf₂ : ∀ c, f₂ c = ∑ j, c j • (q j + ∑ k, A j k • a k) := fun c => by
    simp [f₂, LinearMap.sum_apply]
  have hf₁L : ∀ c, f₁ c ∈ L₁ := fun c => by
    rw [hf₁]
    exact L₁.neg_mem (sum_mem fun k _ => L₁.smul_mem _ (hq k))
  have hf₂L : ∀ c, f₂ c ∈ L₂ := fun c => by
    rw [hf₂]
    exact sum_mem fun k _ => L₂.smul_mem _ (hqa k)
  have hshear : ∀ c : ι → ℝ, ∑ j, c j • ∑ k, A j k • a k = ∑ k, (A.mulVec c) k • a k := fun c => by
    simp only [smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_smul]
    refine congrArg (· • a k) (sum_congr rfl fun j _ => ?_)
    rw [mul_comm, hA.apply]
  have hsum : ∀ c, f₁ c + f₂ c = ∑ k, (A.mulVec c) k • a k := fun c => by
    rw [hf₁, hf₂, ← hshear]
    simp only [smul_add, sum_add_distrib, neg_add_cancel_left]
  let F : (ι → ℝ) →ₗ[ℝ] LinearMap.BilinForm.maslovDomain L₁ L₂ L₃ :=
    (f₁.prod f₂).codRestrict _ fun c => by
      refine ⟨⟨hf₁L c, hf₂L c⟩, ?_⟩
      change f₁ c + f₂ c ∈ L₃
      rw [hsum]
      exact sum_mem fun k _ => L₃.smul_mem _ (ha k)
  have hF : ∀ c, (F c : V × V) = (f₁ c, f₂ c) := fun c => rfl
  have hbij : Function.Bijective F := by
    constructor
    · intro c d h
      have h' : f₁ c = f₁ d :=
        congrArg (fun p : LinearMap.BilinForm.maslovDomain L₁ L₂ L₃ => (p : V × V).1) h
      rw [hf₁, hf₁, neg_inj] at h'
      funext k
      rw [← apply_sum_smul' hβ c k, h', apply_sum_smul' hβ]
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, hz⟩
      change x ∈ L₁ at hx
      change y ∈ L₂ at hy
      change x + y ∈ L₃ at hz
      refine ⟨fun k => β (a k) y, Subtype.ext (Prod.ext ?_ ?_)⟩
      · change f₁ _ = x
        have hx0 : ∑ j, β x (q j) • a j = 0 :=
          sum_eq_zero fun j _ => by rw [h₁ x hx _ (hq j), zero_smul]
        rw [hf₁]
        conv_rhs => rw [hexp x, hx0, zero_add]
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun j _ => ?_
        have h := h₃ _ (ha j) _ hz
        rw [map_add] at h
        rw [← neg_smul]
        exact congrArg (· • q j) (by linarith)
      · change f₂ _ = y
        have hy0 : ∀ k, β y (q k) = ∑ j, A k j * β (a j) y := fun k => by
          have h := h₂ _ hy _ (hqa k)
          simp only [map_add, map_sum, map_smul, smul_eq_mul] at h
          rw [eq_neg_of_add_eq_zero_left h, ← sum_neg_distrib]
          exact sum_congr rfl fun j _ => by rw [hβ' y]; ring
        rw [hf₂]
        conv_rhs => rw [hexp y]
        simp only [smul_add, sum_add_distrib]
        rw [add_comm, hshear]
        refine congrArg (· + _) (sum_congr rfl fun k _ => ?_)
        rw [hy0]
        rfl
  have heq : QuadraticMap.Equivalent (-A).toQuadraticForm'
      (LinearMap.BilinForm.maslovForm β L₁ L₂ L₃) :=
    ⟨{ toLinearEquiv := LinearEquiv.ofBijective F hbij
       map_app' := fun c => by
        have hv : LinearMap.BilinForm.maslovForm β L₁ L₂ L₃ (F c) = β (f₂ c) (f₁ c + f₂ c) := rfl
        have hw : (-A).toQuadraticForm' c = dotProduct c ((-A).mulVec c) := by
          rw [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
            Matrix.toLinearMap₂'_apply']
        refine hv.trans (Eq.trans ?_ hw.symm)
        rw [hsum, hf₂, Matrix.neg_mulVec, dotProduct_neg]
        simp only [smul_add, sum_add_distrib, hshear, map_add, LinearMap.add_apply, map_sum,
          LinearMap.sum_apply, map_smul, LinearMap.smul_apply, haa, hqa', smul_eq_mul]
        simp [dotProduct, mul_comm] }⟩
  have hn : (-A).IsSymm := hA.neg
  obtain ⟨hp, hm⟩ := Matrix.posInertia_eq_sigPos_toQuadraticForm _ hn
  rw [← Matrix.signature_neg, Matrix.signature, hp, hm, LinearMap.BilinForm.maslovIndexB,
    heq.sigPos_eq, heq.sigNeg_eq]

end FurtherProofs.BookValue

end
