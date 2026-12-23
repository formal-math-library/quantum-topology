/-
Tests for the parity-check matrices of quantum Tanner codes.
-/
import Canon.Published.QuantumTanner.CheckMatrix
import Mathlib

/-!
# Tests for the check matrices of quantum Tanner codes

* A word satisfies the checks of one parity if and only if its local views at the vertices of this
  parity are orthogonal to the tensor product of the local codes.
* The checks of the two parities are orthogonal if the local codes are, so they give a quantum code.
* Entries of the check matrix for the cyclic group of order five with the generators `±1` and `±2`.
-/

namespace Published.QuantumTanner

namespace CheckMatrixSanity

open Matrix

section General

variable {G A B I J I' J' F : Type*} [Group G] (α : A → G) (β : B → G)

/-- The vertices of a square in two copies that differ in the first sign are joined by an edge with
its left label. -/
theorem corner_not_left (q : G × A × B) (s t : Bool) :
    corner α β q (!s, t) = (bif s then (α q.2.1)⁻¹ else α q.2.1) * corner α β q (s, t) := by
  cases s <;> cases t <;> simp [corner, mul_assoc]

/-- The vertices of a square in two copies that differ in the second sign are joined by an edge with
its right label. -/
theorem corner_not_right (q : G × A × B) (s t : Bool) :
    corner α β q (s, !t) = corner α β q (s, t) * bif t then (β q.2.2)⁻¹ else β q.2.2 := by
  cases s <;> cases t <;> simp [corner, mul_assoc]

variable [DecidableEq G] [CommRing F] [Fintype G] [Fintype A] [Fintype B]

/-- Property. A local check pairs the local view at its vertex with a product of two rows. -/
theorem vertexChecks_mulVec (H : Matrix I A F) (K : Matrix J B F) (s : Bool × Bool)
    (x : G × A × B → F) (g : G) (i : I) (j : J) :
    (vertexChecks α β H K s *ᵥ x) (g, i, j) =
      ∑ a, ∑ b, H i a * K j b * localView α β x s g (a, b) := by
  rw [← Fintype.sum_prod_type' (f := fun a b => H i a * K j b * localView α β x s g (a, b))]
  have h (f : G × A × B → F) : ∑ q, f q = ∑ p, f ((cornerEquiv α β s).symm p) :=
    (Equiv.sum_comp (cornerEquiv α β s).symm f).symm
  rw [mulVec, dotProduct, h, Fintype.sum_prod_type, Finset.sum_eq_single g]
  · refine Finset.sum_congr rfl fun e _ => ?_
    have h₁ : corner α β ((cornerEquiv α β s).symm (g, e)) s = g :=
      congrArg Prod.fst ((cornerEquiv α β s).apply_symm_apply (g, e))
    have h₂ : ((cornerEquiv α β s).symm (g, e)).2 = e := rfl
    simp [vertexChecks, h₁, h₂, localView]
  · intro h _ hg
    refine Finset.sum_eq_zero fun e _ => ?_
    have h₁ : corner α β ((cornerEquiv α β s).symm (h, e)) s = h :=
      congrArg Prod.fst ((cornerEquiv α β s).apply_symm_apply (h, e))
    simp [vertexChecks, h₁, hg]
  · simp

/-- Property. A word satisfies all checks of one parity if and only if its local view at each vertex
of this parity is orthogonal to every word of the tensor product of the local codes. -/
theorem checkMatrix_mulVec_eq_zero_iff (H : Matrix I A F) (K : Matrix J B F) (odd : Bool)
    (x : G × A × B → F) :
    checkMatrix α β H K odd *ᵥ x = 0 ↔ ∀ (s : Bool) (g : G),
      ∀ c ∈ Submodule.span F (Set.range fun p : I × J => fun e : A × B => H p.1 e.1 * K p.2 e.2),
        c ⬝ᵥ localView α β x (s, s ^^ odd) g = 0 := by
  have h (s : Bool) (g : G) (i : I) (j : J) : (checkMatrix α β H K odd *ᵥ x) (s, g, i, j) =
      (fun e : A × B => H i e.1 * K j e.2) ⬝ᵥ localView α β x (s, s ^^ odd) g := by
    rw [dotProduct, Fintype.sum_prod_type]
    exact vertexChecks_mulVec α β H K _ x g i j
  refine ⟨fun hx s g c hc => ?_, fun hx => ?_⟩
  · induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨p, rfl⟩ := hc
      rw [← h, hx]
      rfl
    | zero => exact zero_dotProduct _
    | add c d _ _ hc hd => rw [add_dotProduct, hc, hd, add_zero]
    | smul t c _ hc => rw [smul_dotProduct, hc, smul_zero]
  · funext ⟨s, g, i, j⟩
    rw [h]
    exact hx s g _ (Submodule.subset_span ⟨(i, j), rfl⟩)

/-- Property. If the local codes are orthogonal, then the checks at the vertices of even parity are
orthogonal to those at the vertices of odd parity. -/
theorem checkMatrix_mul_transpose {H : Matrix I A F} {K : Matrix J B F} {H' : Matrix I' A F}
    {K' : Matrix J' B F} (hH : H * H'ᵀ = 0) (hK : K * K'ᵀ = 0) :
    checkMatrix α β H K false * (checkMatrix α β H' K' true)ᵀ = 0 := by
  ext ⟨s, g, i, j⟩ ⟨s', g', i', j'⟩
  have hH' : ∑ a, H i a * H' i' a = 0 := congrFun (congrFun hH i) i'
  have hK' : ∑ b, K j b * K' j' b = 0 := congrFun (congrFun hK j) j'
  change (vertexChecks α β H K (s, s ^^ false) *ᵥ
    (vertexChecks α β H' K' (s', s' ^^ true) (g', i', j'))) (g, i, j) = 0
  rw [vertexChecks_mulVec, Bool.xor_false, Bool.xor_true]
  have hc (e : A × B) : corner α β ((cornerEquiv α β (s, s)).symm (g, e)) (s, s) = g :=
    congrArg Prod.fst ((cornerEquiv α β (s, s)).apply_symm_apply (g, e))
  have he (e : A × B) : ((cornerEquiv α β (s, s)).symm (g, e)).2 = e := rfl
  obtain rfl | rfl := Bool.eq_or_eq_not s' s
  · have h (a : A) (b : B) : H i a * K j b * localView α β
        (vertexChecks α β H' K' (s', !s') (g', i', j')) (s', s') g (a, b) =
        (if (g * bif s' then (β b)⁻¹ else β b) = g' then K j b * K' j' b else 0) *
          (H i a * H' i' a) := by
      simp only [localView, vertexChecks, of_apply, corner_not_right, hc, he, kroneckerMap_apply]
      split_ifs <;> ring
    simp_rw [h]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hH', mul_zero, Finset.sum_const_zero]
  · have h (a : A) (b : B) : H i a * K j b * localView α β
        (vertexChecks α β H' K' (!s, !(!s)) (g', i', j')) (s, s) g (a, b) =
        (if ((bif s then (α a)⁻¹ else α a) * g) = g' then H i a * H' i' a else 0) *
          (K j b * K' j' b) := by
      simp only [localView, vertexChecks, of_apply, Bool.not_not, corner_not_left, hc, he,
        kroneckerMap_apply]
      split_ifs <;> ring
    simp_rw [h, ← Finset.mul_sum, hK', mul_zero, Finset.sum_const_zero]

end General

/-- The symmetric set of generators `±1` of the cyclic group of order five. -/
def one : Fin 2 → Multiplicative (ZMod 5) := ![.ofAdd 1, .ofAdd (-1)]

/-- The symmetric set of generators `±2` of the cyclic group of order five. -/
def two : Fin 2 → Multiplicative (ZMod 5) := ![.ofAdd 2, .ofAdd (-2)]

/-- The matrix whose row spans the binary repetition code of length two, its own dual. -/
def repetition : Matrix (Fin 1) (Fin 2) (ZMod 2) := !![1, 1]

/-- Example. For the cyclic group of order five and repetition codes the even check at the neutral
element in the copy `(-, -)` is on the four squares that have this vertex. -/
theorem checkMatrix_cyclic_even (q : Multiplicative (ZMod 5) × Fin 2 × Fin 2) :
    checkMatrix one two repetition repetition false (true, 1, 0, 0) q = 1 ↔
      q = (.ofAdd 2, 0, 0) ∨ q = (.ofAdd 1, 0, 1) ∨ q = (.ofAdd 4, 1, 0) ∨
        q = (.ofAdd 3, 1, 1) := by
  revert q
  decide

/-- Example. The odd check at the neutral element in the copy `(-, +)` is on the four squares that
have this vertex. -/
theorem checkMatrix_cyclic_odd (q : Multiplicative (ZMod 5) × Fin 2 × Fin 2) :
    checkMatrix one two repetition repetition true (true, 1, 0, 0) q = 1 ↔
      q = (.ofAdd 4, 0, 0) ∨ q = (.ofAdd 4, 0, 1) ∨ q = (.ofAdd 1, 1, 0) ∨
        q = (.ofAdd 1, 1, 1) := by
  revert q
  decide

/-- Example. The checks of the two parities for the cyclic group of order five are orthogonal. -/
theorem checkMatrix_cyclic_orthogonal :
    checkMatrix one two repetition repetition false *
      (checkMatrix one two repetition repetition true)ᵀ = 0 :=
  checkMatrix_mul_transpose _ _ (by decide) (by decide)

end CheckMatrixSanity

end Published.QuantumTanner
