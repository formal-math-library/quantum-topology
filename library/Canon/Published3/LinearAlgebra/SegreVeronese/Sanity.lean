import Canon.Published3.LinearAlgebra.SegreVeronese
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.StdBasis

/-!
# Tests of the Segre–Veronese map

The Segre map of two vectors gives the products of their coordinates, the Veronese map of one vector
its products of two coordinates.  In general the values are the coordinates of a pure tensor.  The
map embeds the product of the projective spaces: the tensor is not zero and determines every factor
up to a scalar.
-/

namespace Published3.SegreVeroneseSanity

open scoped TensorProduct

/-- The Segre map of two vectors of the plane. -/
theorem segre_two (f : ∀ _ : Fin 2, Fin 1 → Fin 2) :
    segreVeronese (fun _ : Fin 2 => 1) ![![1, 2], ![3, 5]] f =
      (![1, 2] (f 0 0) * ![3, 5] (f 1 0) : ℕ) := by
  simp [segreVeronese]

/-- The quadratic Veronese map of the line `(2, 3)` has the coordinates `4`, `6`, `6`, `9`. -/
theorem veronese_two :
    (fun i j => segreVeronese (fun _ : Fin 1 => 2) ![![2, 3]] ![![i, j]]) =
      (![![4, 6], ![6, 9]] : Fin 2 → Fin 2 → ℕ) := by
  decide

variable {G : Type*} [Fintype G] {σ : G → Type*} {n : G → ℕ}

/-- The values are the coordinates of the tensor product of the powers of the vectors. -/
theorem repr_tprod {K : Type*} [CommRing K] [∀ g, Finite (σ g)] (v : ∀ g, σ g → K)
    (f : ∀ g, Fin (n g) → σ g) :
    (Basis.piTensorProduct fun p : Σ g, Fin (n g) => Pi.basisFun K (σ p.1)).repr
      (⨂ₜ[K] p, v p.1) (fun p => f p.1 p.2) = segreVeronese n v f := by
  rw [Basis.piTensorProduct_repr_tprod_apply, segreVeronese, Fintype.prod_sigma]
  simp

/-- The map is homogeneous of degree `n g` in the vector `v g`. -/
theorem segreVeronese_smul {K : Type*} [CommMonoid K] (c : G → K) (v : ∀ g, σ g → K)
    (f : ∀ g, Fin (n g) → σ g) :
    segreVeronese n (fun g i => c g * v g i) f = (∏ g, c g ^ n g) * segreVeronese n v f := by
  simp [segreVeronese, Finset.prod_mul_distrib]

/-- The sum of all coordinates is the product of the powers of the sums. -/
theorem sum_segreVeronese {K : Type*} [CommSemiring K] [∀ g, Fintype (σ g)] [DecidableEq G]
    (v : ∀ g, σ g → K) : ∑ f, segreVeronese n v f = ∏ g, (∑ i, v g i) ^ n g := by
  simp only [segreVeronese]
  rw [← Fintype.prod_sum fun g (w : Fin (n g) → σ g) => ∏ k, v g (w k)]
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [← Fintype.prod_sum fun (_ : Fin (n g)) i => v g i, Finset.prod_const, Finset.card_fin]

/-- The image of vectors which are not zero is not zero. -/
theorem segreVeronese_ne_zero {K : Type*} [CommRing K] [IsDomain K] {v : ∀ g, σ g → K}
    (h : ∀ g, v g ≠ 0) : segreVeronese n v ≠ 0 := by
  choose i hi using fun g => Function.ne_iff.1 (h g)
  exact Function.ne_iff.2 ⟨fun g _ => i g, Finset.prod_ne_zero_iff.2 fun g _ =>
    Finset.prod_ne_zero_iff.2 fun _ _ => hi g⟩

/-- The tensor determines each vector up to a scalar. -/
theorem exists_smul_eq {K : Type*} [Field K] {v w : ∀ g, σ g → K} (hw : ∀ g, w g ≠ 0) {c : K}
    (h : ∀ f, segreVeronese n w f = c * segreVeronese n v f) (g : G) (hg : n g ≠ 0) :
    ∃ a : K, ∀ i, w g i = a * v g i := by
  classical
  choose i hi using fun g => Function.ne_iff.1 (hw g)
  let k : Fin (n g) := ⟨0, Nat.pos_of_ne_zero hg⟩
  let f : σ g → ∀ g, Fin (n g) → σ g := fun j =>
    Function.update (fun g _ => i g) g (Function.update (fun _ => i g) k j)
  have key : ∀ (u : ∀ g, σ g → K) (j : σ g), segreVeronese n u (f j) =
      u g j * ((∏ l ∈ Finset.univ.erase k, u g (i g)) *
        ∏ g' ∈ Finset.univ.erase g, ∏ _l : Fin (n g'), u g' (i g')) := by
    intro u j
    rw [segreVeronese, ← Finset.mul_prod_erase _ _ (Finset.mem_univ g),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), mul_assoc]
    congr 1
    · simp [f]
    congr 1
    · refine Finset.prod_congr rfl fun l hl => ?_
      simp [f, Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    · refine Finset.prod_congr rfl fun g' hg' => ?_
      simp [f, Function.update_of_ne (Finset.ne_of_mem_erase hg')]
  set W := (∏ l ∈ Finset.univ.erase k, w g (i g)) *
    ∏ g' ∈ Finset.univ.erase g, ∏ _l : Fin (n g'), w g' (i g') with hW
  have hW0 : W ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => hi g)
    (Finset.prod_ne_zero_iff.2 fun g' _ => Finset.prod_ne_zero_iff.2 fun _ _ => hi g')
  refine ⟨c * ((∏ l ∈ Finset.univ.erase k, v g (i g)) *
    ∏ g' ∈ Finset.univ.erase g, ∏ _l : Fin (n g'), v g' (i g')) / W, fun j => ?_⟩
  have hj := h (f j)
  rw [key, key] at hj
  rw [div_mul_eq_mul_div, eq_div_iff hW0, hj]
  ring

end Published3.SegreVeroneseSanity
