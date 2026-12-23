import Canon.Lemmas.Hecke.Seminormal.Matrix
import Canon.Published2.HeckeSeminormal.StandardTableau
import Canon.Published2.HeckeTower.Presentation

/-!
# The seminormal representations of the Hecke algebra of type A

For every Young diagram `μ` with `n` cells the Hecke algebra on `n` strands has a representation
with a basis indexed by the standard tableaux of shape `μ`, the seminormal basis.  A generator
exchanges two consecutive entries of a tableau, up to multiples of the tableau itself.

## Main definition

* `Published2.HeckeSeminormal.representation ht n μ`: the representation, by matrices.
-/

namespace Published2.HeckeSeminormal

open HeckeAlgebraB HeckeAlgebraB.ContentRep

variable {R : Type*} [CommRing R] {t : Rˣ} {n : ℕ} {μ : YoungDiagram}

variable (t) in
/-- The matrix of the generator `T i` in the seminormal basis.  In the column of the tableau `V`,
with `d` the content of the entry `i + 1` minus the content of the entry `i`, it has `t ^ d / [d]`
in the row of `V`, and `[d + 1] / [d]` in the row of the tableau with these entries exchanged, if
that is standard. -/
noncomputable def generatorMatrix (i : Fin (n - 1)) :
    Matrix (StandardTableau n μ) (StandardTableau n μ) R := fun U V =>
  let d := V.1.content ⟨i + 1, by omega⟩ - V.1.content ⟨i, by omega⟩
  if U = V then ↑(t ^ d) * Ring.inverse (qnum t d)
  else if U.1.box = V.1.box ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩ then
    qnum t (d + 1) * Ring.inverse (qnum t d)
  else 0

/-- The transposed block of the seminormal matrices of the library. -/
private noncomputable def block (ht : Admissible t) (x : HeckeAlgebraB R ((t : R) - 1) t n) :
    Matrix (StandardTableau n μ) (StandardTableau n μ) R :=
  fun U V => seminormalRep ht n x V.1 U.1

private theorem block_mul (ht : Admissible t) (x y : HeckeAlgebraB R ((t : R) - 1) t n) :
    block (μ := μ) ht (x * y) = block ht y * block ht x := by
  ext U V
  rw [Matrix.mul_apply, block, map_mul, Matrix.mul_apply]
  refine (Fintype.sum_of_injective (ι := StandardTableau n μ) Subtype.val Subtype.val_injective
    (fun W => block ht y U W * block ht x W V)
    (fun W => seminormalRep ht n x V.1 W * seminormalRep ht n y W U.1) (fun W hW => ?_)
    fun W => mul_comm _ _).symm
  rw [seminormalRep_apply_of_shape_ne ht x _ _ fun h => hW ⟨⟨W, h.symm.trans V.2⟩, rfl⟩, zero_mul]

private theorem box_eq_comp_swap_iff (U V : StandardTableau n μ) (i : Fin n) (hi : (i : ℕ) + 1 < n)
    (h : 2 ≤ |U.1.content ⟨i + 1, hi⟩ - U.1.content i|) :
    U.1.content ∘ Equiv.swap i ⟨i + 1, hi⟩ = V.1.content ↔
      U.1.box = V.1.box ∘ Equiv.swap i ⟨i + 1, hi⟩ := by
  constructor
  · intro hc
    have hV : U.1.swap i hi h = V.1 := YoungDiagram.Std.content_injective hc
    rw [← hV]
    funext j
    exact congrArg U.1.box (Equiv.swap_apply_self _ _ j).symm
  · intro hb
    funext j
    have h1 := congrFun hb (Equiv.swap i ⟨i + 1, hi⟩ j)
    rw [Function.comp_apply, Equiv.swap_apply_self] at h1
    exact congrArg (fun c : ℕ × ℕ => (c.2 : ℤ) - c.1) h1

private theorem block_T (ht : Admissible t) (i : Fin (n - 1)) :
    block (μ := μ) ht (T ((t : R) - 1) t i) = generatorMatrix t i := by
  ext U V
  have hi' : (i : ℕ) < n := by omega
  have hi : (i : ℕ) + 1 < n := by omega
  have hd := U.1.content_succ_ne ⟨i, hi'⟩ hi
  have hV := sub_ne_zero.2 (V.1.content_succ_ne ⟨i, hi'⟩ hi)
  rw [block, seminormalRep_T_apply, generatorMatrix]
  by_cases h : U = V
  · subst h
    rw [if_pos rfl, if_pos rfl, if_neg, add_zero]
    · rfl
    · intro h
      have := congrFun h ⟨i, hi'⟩
      rw [Function.comp_apply] at this
      exact hd ((congrArg U.1.content (Equiv.swap_apply_left _ _)).symm.trans this)
  · have hsub (hb : U.1.box = V.1.box ∘ Equiv.swap ⟨i, hi'⟩ ⟨i + 1, hi⟩) :
        U.1.content ⟨i + 1, hi⟩ - U.1.content ⟨i, hi'⟩ =
          -(V.1.content ⟨i + 1, hi⟩ - V.1.content ⟨i, hi'⟩) := by
      have h1 : U.1.content ⟨i + 1, hi⟩ = V.1.content ⟨i, hi'⟩ := by
        rw [YoungDiagram.Std.content, hb, Function.comp_apply, Equiv.swap_apply_right]
        rfl
      have h2 : U.1.content ⟨i, hi'⟩ = V.1.content ⟨i + 1, hi⟩ := by
        rw [YoungDiagram.Std.content, hb, Function.comp_apply, Equiv.swap_apply_left]
        rfl
      rw [h1, h2, neg_sub]
    rw [if_neg h, if_neg fun h' => h (Subtype.ext h'), zero_add]
    change (if U.1.content ∘ Equiv.swap ⟨i, hi'⟩ ⟨i + 1, hi⟩ = V.1.content then
        offC t (U.1.content ⟨i + 1, hi⟩ - U.1.content ⟨i, hi'⟩) else 0) =
      if U.1.box = V.1.box ∘ Equiv.swap ⟨i, hi'⟩ ⟨i + 1, hi⟩ then
        qnum t (V.1.content ⟨i + 1, hi⟩ - V.1.content ⟨i, hi'⟩ + 1) *
          qinv t (V.1.content ⟨i + 1, hi⟩ - V.1.content ⟨i, hi'⟩) else 0
    by_cases h2 : 2 ≤ |U.1.content ⟨i + 1, hi⟩ - U.1.content ⟨i, hi'⟩|
    · refine ite_congr (propext (box_eq_comp_swap_iff U V ⟨i, hi'⟩ hi h2)) (fun hb => ?_)
        fun _ => rfl
      rw [offC_of_le t h2, hsub hb, ht.qinv_neg hV, qnum_add_one, add_mul, mul_comm (qnum t _),
        ht.qinv_mul hV, sub_neg_eq_add]
    · rw [offC_of_not_le t h2, ite_self, if_neg fun hb => h2 ?_]
      rw [hsub hb, abs_neg]
      exact (V.1.isStdSeq_comp_swap_iff ⟨i, hi'⟩ hi).1 (hb ▸ U.1.isStdSeq)

/-- The matrices of the generators are blocks of the transposed seminormal matrices of the
library. -/
theorem generatorMatrix_apply (ht : Admissible t) (i : Fin (n - 1)) (U V : StandardTableau n μ) :
    generatorMatrix t i U V = seminormalRep ht n (T ((t : R) - 1) t i) V.1 U.1 :=
  (congrFun (congrFun (block_T ht i) U) V).symm

/-- The matrices of the generators satisfy the relations of the Hecke algebra. -/
theorem isHeckeFamily_generatorMatrix (ht : Admissible t) :
    HeckeTower.IsHeckeFamily ((t : R) - 1) t n
      (generatorMatrix t : Fin (n - 1) → Matrix (StandardTableau n μ) (StandardTableau n μ) R) where
  quadratic i := by
    rw [← block_T ht, ← block_mul, T_mul_self]
    ext U V
    rw [block, map_add, map_smul, AlgHom.commutes, Matrix.add_apply, Matrix.smul_apply,
      Matrix.algebraMap_matrix_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.algebraMap_matrix_apply]
    simp only [Subtype.ext_iff, eq_comm, block]
  braid i j h := by
    rw [← block_T ht, ← block_T ht, ← block_mul, ← block_mul, ← block_mul, ← block_mul, ← mul_assoc,
      ← mul_assoc, T_braid _ _ i j h]
  comm i j h := by
    rw [← block_T ht, ← block_T ht, ← block_mul, ← block_mul, T_comm _ _ i j h]

/-- The **seminormal representation** `V_μ` of the Hecke algebra on `n` strands, for a Young diagram
`μ` with `n` cells, by matrices with respect to the seminormal basis, which is indexed by the
standard tableaux of shape `μ`.  If the entries `i` and `i + 1` of the tableau `V` have contents `c`
and `c + d`, then `T i` sends the basis vector `v_V` to `t ^ d / [d] • v_V + [d + 1] / [d] • v_V'`,
where `V'` is obtained from `V` by exchanging `i` and `i + 1`, the second summand being left out if
`V'` is not standard, and where `[d] = (t ^ d - 1) / (t - 1)`.

See more: crampe-d-andecy-fused-braids-centralisers p.30
Convention: `μ` is a Young diagram, where the source has skew shapes as well; generators and entries are counted from 0, so `T i = q σ_(i+1)` for the generators of the source, and `t = q ^ 2`; `t` is a unit of a commutative ring for which all quantum integers `[1], [2], …` are units; the representation is zero if `μ` does not have `n` cells. -/
noncomputable def representation (ht : Admissible t) (n : ℕ) (μ : YoungDiagram) :
    HeckeAlgebraB R ((t : R) - 1) t n →ₐ[R]
      Matrix (StandardTableau n μ) (StandardTableau n μ) R :=
  HeckeTower.lift (isHeckeFamily_generatorMatrix ht)

end Published2.HeckeSeminormal
