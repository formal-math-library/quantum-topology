/-
Tests for `Canon.Published2.LeafForm`.
-/
import Canon.Jacobi.ConfigurationIntegral
import Canon.Published2.LeafForm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Tests for the form of a graph with leaves

* For graphs without leaves it is the integrand of the configuration space integrals of the library.
* For the graph with one vertex and three leaves it is the product of three one-forms, which is a
  determinant; for the coordinate forms of space and the standard frame its value is one.
* For the graph with one vertex, an edge and a leaf it is the wedge product of the two forms.
* Exchanging two of the tangent vectors changes the sign.
-/

noncomputable section

namespace Published2.LeafForm.Sanity

open scoped Manifold ContDiff
open Jacobi

variable {m : ℕ} {L M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem pair_inl (D : Diagram (Fin m) Empty) (h : Fin m × Fin 3) :
    D.pair (Sum.inl h) = Sum.inl (D.slotPair h) := by
  simp only [Diagram.slotPair, Equiv.trans_apply, Equiv.sumEmpty_symm_apply]
  rcases D.pair (Sum.inl h) with h' | l
  · rfl
  · exact l.elim

/-- For a graph without leaves this is the product of the propagators of the library. -/
theorem product_eq_edgeWedge (D : Diagram (Fin m) Empty)
    (η : Fin m × Fin 3 → (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (β : Empty → (y : M) → TangentSpace (𝓡 3) y →L[ℝ] ℝ) (x : Fin m → M)
    (w : Fin m × Fin 3 → Fin m → EuclideanSpace ℝ (Fin 3)) :
    product D η β x w = D.edgeWedge η x w := by
  have h1 : tails D = D.tailSlots := by
    ext h
    simp [tails, Diagram.tailSlots, pair_inl]
  rw [product, Diagram.edgeWedge, h1]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [Diagram.tailSlots, Finset.prod_filter]
  refine Finset.prod_congr rfl fun h _ => ?_
  rw [factor, pair_inl]
  rfl

/-- The graph with one trivalent vertex and three leaves. -/
def tripod : Diagram (Fin 1) (Fin 3) where
  pair := (Equiv.sumCongr (Equiv.uniqueProd (Fin 3) (Fin 1)) (Equiv.refl _)).trans
    ((Equiv.sumComm _ _).trans
      (Equiv.sumCongr (Equiv.uniqueProd (Fin 3) (Fin 1)).symm (Equiv.refl _)))
  pair_pair := by
    rintro (⟨v, i⟩ | i)
    · simp [Subsingleton.elim v default]
    · simp
  pair_ne := by rintro (⟨v, i⟩ | i) <;> simp

/-- The form of the graph with one vertex and three leaves is the product of the three one-forms. -/
theorem product_tripod
    (η : Fin 1 × Fin 3 → (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (β : Fin 3 → (y : M) → TangentSpace (𝓡 3) y →L[ℝ] ℝ) (x : Fin 1 → M)
    (w : Fin 1 × Fin 3 → Fin 1 → EuclideanSpace ℝ (Fin 3)) :
    product tripod η β x w = (Matrix.of fun i j => β j (x 0) (w (0, i) 0)).det := by
  have h0 : tails tripod = ∅ := by
    ext h
    simp [tails, tripod]
  have h1 : ∀ (w : Fin 1 × Fin 3 → Fin 1 → EuclideanSpace ℝ (Fin 3)) (h : Fin 1 × Fin 3),
      factor tripod η β x w h = β h.2 (x 0) (w h 0) := by
    rintro w ⟨v, i⟩
    obtain rfl := Subsingleton.elim v 0
    rfl
  rw [product, h0, Finset.card_empty, pow_zero, inv_one, one_mul, Matrix.det_apply,
    ← (Equiv.permCongr (Equiv.uniqueProd (Fin 3) (Fin 1))).sum_comp]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Equiv.Perm.sign_permCongr, Units.smul_def, zsmul_eq_mul,
    ← (Equiv.uniqueProd (Fin 3) (Fin 1)).prod_comp]
  congr 1
  refine Finset.prod_congr rfl fun h _ => ?_
  have h2 : ((0 : Fin 1), (σ h).2) = σ h := Prod.ext (Subsingleton.elim _ _) rfl
  rw [h1, Matrix.of_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.uniqueProd_apply,
    Equiv.uniqueProd_apply, h2]
  rfl

/-- In space, the product of the three coordinate forms has the value one on the standard frame. -/
theorem product_tripod_space
    (η : Fin 1 × Fin 3 → (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →
      TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ) (x : Fin 1 → EuclideanSpace ℝ (Fin 3)) :
    product tripod η (fun i _ => EuclideanSpace.proj i) x
      (fun a _ => EuclideanSpace.single a.2 1) = 1 := by
  refine (product_tripod η _ x _).trans ((congrArg Matrix.det ?_).trans Matrix.det_one)
  ext i j
  rw [Matrix.one_apply, if_congr (eq_comm (a := i)) rfl rfl]
  exact PiLp.single_apply 2 ℝ i 1 j

theorem sum_perm_three (g : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ) * g (σ 0) (σ 1) (σ 2) =
      g 0 1 2 - g 1 0 2 - g 2 1 0 - g 0 2 1 + g 1 2 0 + g 2 0 1 := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1, Equiv.swap 0 2,
      Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by
    decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  have e1 : ∀ a b : Fin 3, a ≠ b → Equiv.Perm.sign (Equiv.swap a b) = -1 := fun _ _ =>
    Equiv.Perm.sign_swap
  simp [Equiv.Perm.sign_mul, e1, Equiv.swap_apply_def]
  ring

/-- For the graph with one vertex, an edge and a leaf it is the wedge product of the propagator,
pulled back to the diagonal, with the one-form on the leaf. -/
theorem product_tadpole (D : Diagram (Fin 1) (Fin 1))
    (hD : D.pair (Sum.inl (0, 0)) = Sum.inl (0, 1)) (hl : D.pair (Sum.inl (0, 2)) = Sum.inr 0)
    (η : Fin 1 × Fin 3 → (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (β : Fin 1 → (y : M) → TangentSpace (𝓡 3) y →L[ℝ] ℝ) (x : Fin 1 → M)
    (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    product D η β x (fun a _ => w a.2) =
      η (0, 0) (x 0, x 0) ![(w 0, w 0), (w 1, w 1)] * β 0 (x 0) (w 2) -
        η (0, 0) (x 0, x 0) ![(w 0, w 0), (w 2, w 2)] * β 0 (x 0) (w 1) +
          η (0, 0) (x 0, x 0) ![(w 1, w 1), (w 2, w 2)] * β 0 (x 0) (w 0) := by
  have h' : D.pair (Sum.inl (0, 1)) = Sum.inl (0, 0) := by rw [← hD, D.pair_pair]
  have h0 : tails D = {(0, 0)} := by
    ext ⟨v, i⟩
    obtain rfl := Subsingleton.elim v 0
    fin_cases i
    · simpa [tails, hD] using by decide
    · simpa [tails, h'] using by decide
    · simp [tails, hl]
  have h1 : ∀ σ : Equiv.Perm (Fin 1 × Fin 3),
      ∏ h, factor D η β x ((fun a _ => w a.2) ∘ σ) h =
        η (0, 0) (x 0, x 0) ![(w (σ (0, 0)).2, w (σ (0, 0)).2), (w (σ (0, 1)).2, w (σ (0, 1)).2)] *
          β 0 (x 0) (w (σ (0, 2)).2) := by
    intro σ
    rw [Fintype.prod_prod_type, Fin.prod_univ_one, Fin.prod_univ_three]
    simp only [factor, hD, h', hl]
    exact congrArg₂ _ (mul_one _) rfl
  have h2 : ∀ a b : Fin 3, η (0, 0) (x 0, x 0) ![(w a, w a), (w b, w b)] =
      -η (0, 0) (x 0, x 0) ![(w b, w b), (w a, w a)] := by
    intro a b
    refine Eq.trans (congrArg (η (0, 0) (x 0, x 0)) (funext fun i => ?_))
      ((η (0, 0) (x 0, x 0)).toAlternatingMap.map_swap ![(w b, w b), (w a, w a)] (i := 0) (j := 1)
        (by decide))
    fin_cases i <;> rfl
  have h3 := sum_perm_three fun a b c =>
    η (0, 0) (x 0, x 0) ![(w a, w a), (w b, w b)] * β 0 (x 0) (w c)
  rw [product, h0, Finset.card_singleton, pow_one,
    ← (Equiv.permCongr (Equiv.uniqueProd (Fin 3) (Fin 1)).symm).sum_comp]
  simp only [h1, Equiv.Perm.sign_permCongr]
  refine (congrArg _ h3).trans ?_
  rw [h2 1 0, h2 2 1, h2 2 0]
  ring

/-- Exchanging two of the tangent vectors changes the sign. -/
theorem product_swap (D : Diagram (Fin m) L)
    (η : Fin m × Fin 3 → (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (β : L → (y : M) → TangentSpace (𝓡 3) y →L[ℝ] ℝ) (x : Fin m → M)
    (w : Fin m × Fin 3 → Fin m → EuclideanSpace ℝ (Fin 3)) {a b : Fin m × Fin 3} (hab : a ≠ b) :
    product D η β x (w ∘ Equiv.swap a b) = -product D η β x w := by
  rw [product, product, ← mul_neg, ← Finset.sum_neg_distrib,
    ← Equiv.sum_comp (Equiv.mulLeft (Equiv.swap a b))]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h : (w ∘ Equiv.swap a b) ∘ (Equiv.mulLeft (Equiv.swap a b) σ) = w ∘ σ := by
    ext h v
    simp
  rw [h, Equiv.coe_mulLeft, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab]
  simp

end Published2.LeafForm.Sanity

end
