/-
Tests for the terms of the path sums.
-/
import Canon.QuantumGroup.ClusterRealisation.PathTerm
import Canon.QuantumGroup.ClusterRealisation.Sanity
import Canon.QuantumGroup.ClusterRealisation.Embedding.Rescaled.Sanity
import Canon.Lemmas.QuantumGroup.ClusterRealisation.RelationsCheck
import Mathlib.Data.Rat.Defs

/-!
# Tests: the terms of the paths

With `√(-1)` in front the terms are the ordered products of p.14 and add up to the images of the
generators; with other scalars they give the rescaled embeddings. For `n = 2` all of them are
written out on the figure of the quiver, and for every `n` they satisfy the relations of p.15 and
p.24, with the decompositions of `E` and `F` by the sign of these relations.
-/

namespace QuantumGroup.ClusterRealisation.PathTerm.Sanity

open Cluster Skein

variable {k : Type*} [Field k] (v : kˣ) {n : ℕ}

/-- The form of the quiver is skew. -/
theorem form_self (a : DiscVertex n → ℤ) : quiverForm (discMatrix n) a a = 0 := by
  have := form_discMatrix_swap a a
  omega

/-- The term on the exponent of the piece of the path. -/
theorem pathMonomial_eq (c : k) (s : Bool) (i : Fin n) (j : ℕ) :
    pathMonomial v c s i j = c • QuantumTorus.e v _ (pathExponent s i j) := rfl

/-! ### The terms `w` and `m` -/

/-- The definition of p.14: for `J = i' + r` the term is `c q ^ J` times the ordered product of the
variables of the path from the first to that of number `J`, and so `w_(i')^r`, `m_(i')^r` for a
square root `c` of `-1`. -/
theorem pathMonomial_ordered (c : k) (s : Bool) (i : Fin n) (J : ℕ) (hJ : J < 2 * (i : ℕ) + 3) :
    pathMonomial v c s i (J + 1) = (c * ((v ^ 2 : kˣ) : k) ^ J) •
      (((List.finRange (2 * (i : ℕ) + 3)).take (J + 1)).map
        fun l => DiscTorus.monomial v (Pi.single (pathVertex s i l) 1)).prod := by
  rw [pathMonomial_eq, mul_smul]
  congr 1
  induction J with
  | zero => simp [pathExponent_succ s i hJ, pathExponent_zero, DiscTorus.monomial]
  | succ J ih =>
    have hl : J + 1 < (List.finRange (2 * (i : ℕ) + 3)).length := by simp; omega
    have hf : quiverForm (discMatrix n) (pathExponent s i (J + 1))
        (Pi.single (pathVertex s i ⟨J + 1, by omega⟩) 1) = -2 := by
      have h := form_pathExponent_self s i (Nat.lt_succ_self J) (by omega)
      rwa [pathExponent_succ s i (J := J + 1) (by omega), map_add, form_self, zero_add] at h
    rw [List.take_succ_eq_append_getElem hl, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, pow_succ', mul_smul, ← smul_mul_assoc (((v ^ 2 : kˣ) : k) ^ J),
      ← ih (by omega), List.getElem_finRange, DiscTorus.monomial, QuantumTorus.e_mul_e, smul_smul]
    rw [show (Fin.cast _ ⟨J + 1, hl⟩ : Fin (2 * (i : ℕ) + 3)) = ⟨J + 1, by omega⟩ from rfl, hf,
      ← pathExponent_succ s i (J := J + 1) (by omega)]
    simp

/-- With `√(-1)` in front the terms add up to the images of `E i` and of `F (θ i)`, as in the
formulas of p.14. -/
theorem sum_pathMonomial (I : {I : k // I * I = -1}) (i : Fin n) :
    ∑ j ∈ Finset.Icc 1 (2 * (i : ℕ) + 2), pathMonomial v (I : k) false i j = imageE v I i ∧
      ∑ j ∈ Finset.Icc 1 (2 * (i : ℕ) + 2), pathMonomial v (I : k) true i j =
        imageF v I i.rev := by
  simp [pathMonomial_eq, pathImage, imageE, imageF, Finset.smul_sum]

/-- With a unit `c` in front on the `V`-paths and `-c⁻¹` on the `Λ`-paths the terms add up to the
images of `E i` and `F (θ i)` under the embedding rescaled by `c`, and those of `K i`, `K' i` are the
whole paths with no scalar. -/
theorem rescaledEmbedding_eq_sum (c : kˣ) (i : Fin n) :
    let ι := (FurtherTheory.ClusterRealisation.rescaledEmbedding v c).1
    ι (BorelDouble.E k (v ^ 2) n i) =
        ∑ j ∈ Finset.Icc 1 (2 * (i : ℕ) + 2), pathMonomial v (c : k) false i j ∧
      ι (BorelDouble.F k (v ^ 2) n i.rev) =
        ∑ j ∈ Finset.Icc 1 (2 * (i : ℕ) + 2), pathMonomial v (-((c⁻¹ : kˣ) : k)) true i j ∧
      ι (BorelDouble.K k (v ^ 2) n i) = pathMonomial v 1 false i (2 * (i : ℕ) + 3) ∧
      ι (BorelDouble.K' k (v ^ 2) n i) = pathMonomial v 1 true i.rev (2 * (i.rev : ℕ) + 3) := by
  intro ι
  obtain ⟨hE, hF, hK, hK'⟩ := RescaledSanity.rescaledEmbedding_values v c i
  simp only [pathMonomial_eq, one_smul, ← Finset.smul_sum]
  exact ⟨hE, hF, hK, hK'⟩

/-! ### The example for `n = 1` -/

/-- The example for `n = 1` on p.14, on the four-cycle `X₁, …, X₄` of its figure:
`E ↦ √(-1) X₁ (1 + q X₂)`, `F ↦ √(-1) X₃ (1 + q X₄)` and `K ↦ q² X₁ X₂ X₃`. -/
theorem images_one (I : {I : k // I * I = -1}) :
    let q : k := ((v ^ 2 : kˣ) : k)
    let Y : Fin 4 → DiscTorus k v 1 := fun l =>
      DiscTorus.monomial v (Pi.single (ClusterRealisation.Sanity.oneVertex l) 1)
    pathMonomial v (I : k) false 0 1 + pathMonomial v (I : k) false 0 2 =
        (I : k) • (Y 0 * (1 + q • Y 1)) ∧
      pathMonomial v (I : k) true 0 1 + pathMonomial v (I : k) true 0 2 =
        (I : k) • (Y 2 * (1 + q • Y 3)) ∧
      pathMonomial v 1 false 0 3 = q ^ 2 • (Y 0 * Y 1 * Y 2) := by
  intro q Y
  have h : ∀ (c : k) (s : Bool) (J : ℕ) (_ : J < 3), pathMonomial v c s 0 (J + 1) =
      (c * q ^ J) • (((cond s [2, 3, 0] [0, 1, 2]).take (J + 1)).map Y).prod := fun c s J hJ => by
    have key : ∀ s : Bool, (List.finRange 3).map (pathVertex (n := 1) s 0) =
        (cond s [2, 3, 0] [0, 1, 2]).map ClusterRealisation.Sanity.oneVertex := by
      decide +kernel
    have := congrArg (fun L => ((L.take (J + 1)).map
      fun a => DiscTorus.monomial v (Pi.single a 1)).prod) (key s)
    simp only [← List.map_take, List.map_map] at this
    exact (pathMonomial_ordered v c s 0 J (by simpa using hJ)).trans (congrArg ((c * q ^ J) • ·) this)
  refine ⟨?_, ?_, ?_⟩
  · rw [h _ _ 0 (by decide), h _ _ 1 (by decide)]
    simp [mul_add, smul_smul]
  · rw [h _ _ 0 (by decide), h _ _ 1 (by decide)]
    simp [mul_add, smul_smul]
  · rw [h _ _ 2 (by decide)]
    simp [mul_assoc]

/-! ### The example for `n = 2` -/

/-- The vertices of the `D_2`-quiver by the numbers `1, …, 10` of its figure, counted from `0`. -/
def figureVertex : Fin 10 → DiscVertex 2 :=
  ![⟨false, .of 0 2 1 (by decide), by decide⟩, ⟨false, .of 1 2 0 (by decide), by decide⟩,
    ⟨true, .of 0 1 2 (by decide), by decide⟩, ⟨false, .of 0 1 2 (by decide), by decide⟩,
    ⟨false, .of 1 1 1 (by decide), by decide⟩, ⟨false, .of 2 1 0 (by decide), by decide⟩,
    ⟨true, .of 1 1 1 (by decide), by decide⟩, ⟨true, .of 0 2 1 (by decide), by decide⟩,
    ⟨true, .of 1 2 0 (by decide), by decide⟩, ⟨true, .of 2 1 0 (by decide), by decide⟩]

/-- The numbering is the one of the figure of `D_2`. -/
theorem figureVertex_eq : figureVertex = ClusterRealisation.Sanity.twoVertex := rfl

/-- The variables `X₁, …, X₁₀` of the figure, counted from `0`. -/
noncomputable def X (l : Fin 10) : DiscTorus k v 2 :=
  DiscTorus.monomial v (Pi.single (figureVertex l) 1)

/-- All terms for `n = 2` on the figure: the paths are `X₁ X₂ X₃`, `X₄ X₅ X₆ X₇ X₈`, `X₈ X₉ X₄` and
`X₃ X₇ X₁₀ X₅ X₁`, and the term with `j + 1` vertices is `c q ^ j` times their ordered product. -/
theorem pathMonomial_two (c : k) (s : Bool) (i : Fin 2) (j : ℕ) (hj : j ≤ 2 * (i : ℕ) + 2) :
    let rows : List (List (Fin 10)) := [[0, 1, 2], [3, 4, 5, 6, 7], [7, 8, 3], [2, 6, 9, 4, 0]]
    pathMonomial v c s i (j + 1) = (c * ((v ^ 2 : kˣ) : k) ^ j) •
      (((rows.getD ((cond s 2 0) + i) []).take (j + 1)).map (X v)).prod := by
  intro rows
  rw [pathMonomial_ordered v c s i j (by omega)]
  have key : ∀ (s : Bool) (i : Fin 2) (j : Fin (2 * (i : ℕ) + 3)),
      ((List.finRange (2 * (i : ℕ) + 3)).take ((j : ℕ) + 1)).map (pathVertex s i) =
        ((([[0, 1, 2], [3, 4, 5, 6, 7], [7, 8, 3], [2, 6, 9, 4, 0]] : List (List (Fin 10))).getD
          ((cond s 2 0) + i) []).take ((j : ℕ) + 1)).map figureVertex := by
    decide +kernel
  have h := congrArg (List.map fun a => DiscTorus.monomial v (Pi.single a 1)) (key s i ⟨j, by omega⟩)
  rw [List.map_map, List.map_map] at h
  exact congrArg (fun l : List (DiscTorus k v 2) => (c * ((v ^ 2 : kˣ) : k) ^ j) • l.prod) h

/-- The images of the example for `n = 2` on p.14: `E₁ ↦ √(-1) X₁ (1 + q X₂)`,
`E₂ ↦ √(-1) X₄ (1 + q X₅ (1 + q X₆ (1 + q X₇)))`, `F₁ ↦ √(-1) X₃ (1 + q X₇ (1 + q X₁₀ (1 + q X₅)))`
and `F₂ ↦ √(-1) X₈ (1 + q X₉)`. -/
theorem images_two (I : {I : k // I * I = -1}) :
    let q : k := ((v ^ 2 : kˣ) : k)
    let Y := X v
    imageE v I 0 = (I : k) • (Y 0 * (1 + q • Y 1)) ∧
      imageE v I 1 = (I : k) • (Y 3 * (1 + q • (Y 4 * (1 + q • (Y 5 * (1 + q • Y 6)))))) ∧
      imageF v I 0 = (I : k) • (Y 2 * (1 + q • (Y 6 * (1 + q • (Y 9 * (1 + q • Y 4)))))) ∧
      imageF v I 1 = (I : k) • (Y 7 * (1 + q • Y 8)) := by
  intro q Y
  have h := pathMonomial_two v (I : k)
  have h1 := (sum_pathMonomial v I (0 : Fin 2))
  have h2 := (sum_pathMonomial v I (1 : Fin 2))
  refine ⟨h1.1.symm.trans ?_, h2.1.symm.trans ?_, h2.2.symm.trans ?_, h1.2.symm.trans ?_⟩
  all_goals
    simp only [Fin.val_zero, Fin.val_one, mul_zero, mul_one, zero_add, Nat.reduceAdd,
      show Finset.Icc 1 2 = {1, 2} from rfl, show Finset.Icc 1 4 = {1, 2, 3, 4} from rfl]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  · rw [h false 0 0 (by decide), h false 0 1 (by decide)]
    simp [mul_add, smul_smul, q, Y]
  · rw [h false 1 0 (by decide), h false 1 1 (by decide), h false 1 2 (by decide),
      h false 1 3 (by decide)]
    simp [mul_add, smul_smul, q, Y, mul_assoc, pow_succ]
  · rw [h true 1 0 (by decide), h true 1 1 (by decide), h true 1 2 (by decide),
      h true 1 3 (by decide)]
    simp [mul_add, smul_smul, q, Y, mul_assoc, pow_succ]
  · rw [h true 0 0 (by decide), h true 0 1 (by decide)]
    simp [mul_add, smul_smul, q, Y]

/-- The whole paths with no scalar are the images of `K` and `K'`; for `n = 2` these are
`q² X₁ X₂ X₃`, `q⁴ X₄ X₅ X₆ X₇ X₈` for `K₁`, `K₂` and `q⁴ X₃ X₇ X₁₀ X₅ X₁`, `q² X₈ X₉ X₄` for `K'₁`,
`K'₂`. -/
theorem images_K (i : Fin n) :
    (pathMonomial v 1 false i (2 * (i : ℕ) + 3) = imageK v i ∧
      pathMonomial v 1 true i.rev (2 * (i.rev : ℕ) + 3) = imageK' v i) ∧
    let q : k := ((v ^ 2 : kˣ) : k)
    let Y := X v
    imageK v 0 = q ^ 2 • (Y 0 * Y 1 * Y 2) ∧
      imageK v 1 = q ^ 4 • (Y 3 * Y 4 * Y 5 * Y 6 * Y 7) ∧
      imageK' v 0 = q ^ 4 • (Y 2 * Y 6 * Y 9 * Y 4 * Y 0) ∧
      imageK' v 1 = q ^ 2 • (Y 7 * Y 8 * Y 3) := by
  have hK : ∀ {m : ℕ} (i : Fin m), pathMonomial v 1 false i (2 * (i : ℕ) + 3) = imageK v i ∧
      pathMonomial v 1 true i.rev (2 * (i.rev : ℕ) + 3) = imageK' v i := fun i => by
    simp [pathMonomial_eq, imageK, imageK', exponentK, exponentK']
  refine ⟨hK i, ?_⟩
  intro q Y
  have h := pathMonomial_two v (1 : k)
  refine ⟨(hK (0 : Fin 2)).1.symm.trans ((h false 0 2 (by decide)).trans ?_),
    (hK (1 : Fin 2)).1.symm.trans ((h false 1 4 (by decide)).trans ?_),
    (hK (0 : Fin 2)).2.symm.trans ((h true 1 4 (by decide)).trans ?_),
    (hK (1 : Fin 2)).2.symm.trans ((h true 0 2 (by decide)).trans ?_)⟩ <;>
  simp [q, Y, mul_assoc]

/-! ### The relations of p.15 and p.24 -/

/-- Two terms commute up to `q` to the value of the form on the pieces of their paths. -/
theorem pathMonomial_mul (c d : k) (s t : Bool) (i j : Fin n) (J J' : ℕ) :
    pathMonomial v c s i J * pathMonomial v d t j J' =
      (((v ^ 2) ^ quiverForm (discMatrix n) (pathExponent s i J) (pathExponent t j J') : kˣ) : k) •
        (pathMonomial v d t j J' * pathMonomial v c s i J) := by
  simp only [pathMonomial_eq, smul_mul_assoc, mul_smul_comm]
  rw [e_mul_e_disc, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

/-- `w_i^r w_i^s = q ^ (-2) w_i^s w_i^r` for `r < s`, and the same for `m`. -/
theorem pathMonomial_mul_same (c d : k) (s : Bool) (i : Fin n) {J J' : ℕ} (h : J < J')
    (hJ' : J' ≤ 2 * (i : ℕ) + 1) :
    pathMonomial v c s i (J + 1) * pathMonomial v d s i (J' + 1) =
      (((v ^ 2) ^ (-2 : ℤ) : kˣ) : k) •
        (pathMonomial v d s i (J' + 1) * pathMonomial v c s i (J + 1)) := by
  rw [pathMonomial_mul, form_pathExponent_self s i h (by omega)]

/-- The relation of p.15: with `i' = i + 1`, `w_(i'+1)^r w_(i')^t = q^(∓1) w_(i')^t w_(i'+1)^r`,
the sign `-` exactly for `t ◁ r`, that is `t ≤ r` if `r < 0` and `t < r` if `r ≥ 0`. -/
theorem pathMonomial_mul_succ (c d : k) (s : Bool) (i i' : Fin n) (hii : (i' : ℕ) = i + 1)
    {J J' : ℕ} (hJ : J ≤ 2 * (i : ℕ) + 1) (hJ' : J' ≤ 2 * (i' : ℕ) + 1) :
    let t : ℤ := J - (i + 1)
    let r : ℤ := J' - (i' + 1)
    pathMonomial v d s i' (J' + 1) * pathMonomial v c s i (J + 1) =
      (((v ^ 2) ^ (if (r < 0 ∧ t ≤ r) ∨ (0 ≤ r ∧ t < r) then -1 else 1 : ℤ) : kˣ) : k) •
        (pathMonomial v c s i (J + 1) * pathMonomial v d s i' (J' + 1)) := by
  intro t r
  rw [pathMonomial_mul, form_pathExponent_succ s i i' hii (by omega) (by omega)]
  congr 3
  simp only [t, r]
  split_ifs <;> omega

/-- The relations of p.15 between `w_(i')^r` and `m_(j')^s`, `i' = i + 1`, `j' = j + 1`: they
commute for `i' < θ j'`; for `i' = θ j'` the exceptions are `(r, s) = (-i', j' - 1)` with `q²` and
`(i' - 1, -j')` with `q⁻²`; for `i' > θ j'` there are four. -/
theorem pathMonomial_mul_opposite (c d : k) (i j : Fin n) {J J' : ℕ}
    (hJ : J ≤ 2 * (i : ℕ) + 1) (hJ' : J' ≤ 2 * (j : ℕ) + 1) :
    let r : ℤ := J - (i + 1)
    let s : ℤ := J' - (j + 1)
    let θi : ℤ := n - (i : ℕ)
    let θj : ℤ := n - (j : ℕ)
    let e : ℤ :=
      if (i : ℤ) + 1 < θj then 0
      else if (i : ℤ) + 1 = θj then
        (if r = -((i : ℤ) + 1) ∧ s = j then 2
        else if r = i ∧ s = -((j : ℤ) + 1) then -2 else 0)
      else if (r = θj ∧ s = -θi - 1) ∨ (r = -θj ∧ s = θi - 1) then 2
      else if (s = θi ∧ r = -θj - 1) ∨ (s = -θi ∧ r = θj - 1) then -2 else 0
    pathMonomial v c false i (J + 1) * pathMonomial v d true j (J' + 1) =
      (((v ^ 2) ^ e : kˣ) : k) •
        (pathMonomial v d true j (J' + 1) * pathMonomial v c false i (J + 1)) := by
  intro r s θi θj e
  have hc := form_pathExponent_cross false i j (J := J) (J' := J') (by omega) (by omega)
  rw [Bool.not_false] at hc
  rw [pathMonomial_mul, hc]
  congr 3
  simp only [e, r, s, θi, θj]
  rcases (show (i : ℕ) + j + 2 < n ∨ (i : ℕ) + j + 2 = n ∨ (i : ℕ) + j + 1 = n ∨
      (i : ℕ) + j = n ∨ n < (i : ℕ) + j by omega) with h | h | h | h | h <;>
    simp (disch := omega) only [if_pos, if_neg] <;>
    (repeat' split) <;> omega

/-- Terms of paths of the same kind whose numbers differ by more than one commute, so that
`[E i, E j] = [F i, F j] = 0` for `|i - j| > 1`. -/
theorem pathMonomial_mul_far (c d : k) (s : Bool) (i i' : Fin n)
    (h : (i : ℕ) + 1 < i' ∨ (i' : ℕ) + 1 < i) {J J' : ℕ} (hJ : J ≤ 2 * (i : ℕ) + 1)
    (hJ' : J' ≤ 2 * (i' : ℕ) + 1) :
    pathMonomial v c s i (J + 1) * pathMonomial v d s i' (J' + 1) =
      pathMonomial v d s i' (J' + 1) * pathMonomial v c s i (J + 1) := by
  rw [pathMonomial_mul, form_pathExponent_far s i i' h (by omega) (by omega)]
  simp

/-- A term with a unit in front is a unit: its inverse is the monomial of the opposite exponent with
the inverse scalar. -/
theorem pathMonomial_mul_inverse (c : kˣ) (s : Bool) (i : Fin n) (J : ℕ) :
    pathMonomial v (c : k) s i J *
      ((c⁻¹ : kˣ) : k) • DiscTorus.monomial v (-pathExponent s i J) = 1 := by
  rw [pathMonomial_eq, DiscTorus.monomial, smul_mul_smul_comm, Units.mul_inv, one_smul,
    QuantumTorus.e_mul_e, map_neg, form_self]
  simp [QuantumTorus.e_zero]

/-- The whole path is `-q` times the last proper term on it times the first term on the opposite path
of `θ i`, for scalars of product `-1`; so `K i = -q w_(i')^(i' - 1) m_(θ i')^(-θ i')` and
`K' (θ i) = -q m_(i')^(i' - 1) w_(θ i')^(-θ i')`, as on p.14. -/
theorem pathMonomial_full (c d : k) (hcd : c * d = -1) (s : Bool) (i : Fin n) :
    pathMonomial v 1 s i (2 * (i : ℕ) + 3) = (-((v ^ 2 : kˣ) : k)) •
      (pathMonomial v c s i (2 * (i : ℕ) + 1 + 1) * pathMonomial v d (!s) i.rev 1) := by
  have hl : Pi.single (pathVertex s i ⟨2 * (i : ℕ) + 2, by omega⟩) (1 : ℤ) =
      pathExponent (!s) i.rev 1 := by
    rw [pathExponent_succ (!s) i.rev (J := 0) (by omega), pathExponent_zero, zero_add]
    congr 1
    have := i.isLt
    unfold pathVertex
    rw [dif_neg (by simp; omega), dif_pos (by simp)]
    ext <;> simp [Fin.val_rev] <;> omega
  have hf : quiverForm (discMatrix n) (pathExponent s i (2 * (i : ℕ) + 1 + 1))
      (pathExponent (!s) i.rev 1) = -2 := by
    have h := form_pathExponent_self s i (show 2 * (i : ℕ) + 1 < 2 * i + 1 + 1 by omega)
      (show 2 * (i : ℕ) + 1 + 1 ≤ 2 * i + 2 by omega)
    rw [pathExponent_succ s i (J := 2 * (i : ℕ) + 1 + 1) (by omega), map_add, form_self,
      zero_add] at h
    rwa [← hl]
  simp only [pathMonomial_eq, smul_mul_smul_comm, hcd, smul_smul]
  rw [QuantumTorus.e_mul_e, hf, ← hl,
    ← pathExponent_succ s i (J := 2 * (i : ℕ) + 1 + 1) (by omega), smul_smul]
  simp

/-- The constants of the source: the formulas `K i = -q w_(i')^(i' - 1) m_(θ i')^(-θ i')` and
`K' (θ i) = -q m_(i')^(i' - 1) w_(θ i')^(-θ i')` of p.14, with one constant `c` in front of `w` and of
`m`, hold exactly for the two values `c = √(-1)`. -/
theorem pathMonomial_full_iff (c : k) (s : Bool) (i : Fin n) :
    pathMonomial v 1 s i (2 * (i : ℕ) + 3) = (-((v ^ 2 : kˣ) : k)) •
      (pathMonomial v c s i (2 * (i : ℕ) + 1 + 1) * pathMonomial v c (!s) i.rev 1) ↔
      c * c = -1 := by
  refine ⟨fun h => ?_, fun h => pathMonomial_full v c c h s i⟩
  have h1 := pathMonomial_full v (1 : k) (-1) (by simp) s i
  have e : (-((v ^ 2 : kˣ) : k)) • (pathMonomial v c s i (2 * (i : ℕ) + 1 + 1) *
      pathMonomial v c (!s) i.rev 1) = (-(c * c)) • pathMonomial v 1 s i (2 * (i : ℕ) + 3) := by
    rw [h1]
    simp only [pathMonomial_eq, smul_mul_smul_comm, smul_smul]
    congr 1
    ring
  have h2 : (1 + c * c) • pathMonomial v (1 : k) s i (2 * (i : ℕ) + 3) = 0 := by
    rw [add_smul, one_smul]
    nth_rw 1 [h.trans e]
    rw [neg_smul, neg_add_cancel]
  have h3 := congrArg (· * ((1⁻¹ : kˣ) : k) •
    DiscTorus.monomial v (-pathExponent s i (2 * (i : ℕ) + 3))) h2
  have h4 := pathMonomial_mul_inverse v 1 s i (2 * (i : ℕ) + 3)
  rw [Units.val_one] at h4
  simp only [smul_mul_assoc, zero_mul, h4] at h3
  have h5 : (1 + c * c : k) = 0 := by
    have := congrArg (fun x => (QuantumTorus.basis v (quiverForm (discMatrix n))).repr x 0) h3
    simpa [← QuantumTorus.e_zero, ← QuantumTorus.basis_apply] using this
  exact eq_neg_of_add_eq_zero_right h5

/-- The decomposition `E_(i+1) = E_(i+1)^(↓t₊) + E_(i+1)^(↓t₋)` of p.24: for every term `w_i^t` the
terms `w_(i+1)^r` with `t ◁ r` add up to the part `P` with `w_i^t P = q P w_i^t`, the others to the
part `N` with `w_i^t N = q⁻¹ N w_i^t`, and there is no other decomposition with these relations. -/
theorem decomposition_down (hq : ((v ^ 2 : kˣ) : k) ^ 2 ≠ 1) (I : {I : k // I * I = -1})
    (i i' : Fin n) (hii : (i' : ℕ) = i + 1) {J : ℕ} (hJ : J ≤ 2 * (i : ℕ) + 1) :
    let q : k := ((v ^ 2 : kˣ) : k)
    let w := pathMonomial v (I : k) false i (J + 1)
    let before : ℕ → Prop := fun j => let t : ℤ := J - (i + 1); let r : ℤ := j - 1 - (i' + 1)
      (r < 0 ∧ t ≤ r) ∨ (0 ≤ r ∧ t < r)
    let P := ∑ j ∈ Finset.Icc 1 (2 * (i' : ℕ) + 2) with before j, pathMonomial v (I : k) false i' j
    let N := ∑ j ∈ Finset.Icc 1 (2 * (i' : ℕ) + 2) with ¬ before j,
      pathMonomial v (I : k) false i' j
    (P + N = imageE v I i' ∧ w * P = q • (P * w) ∧ w * N = q⁻¹ • (N * w)) ∧
      ∀ A B : DiscTorus k v n, A + B = imageE v I i' → w * A = q • (A * w) →
        w * B = q⁻¹ • (B * w) → A = P ∧ B = N := by
  intro q w before P N
  have hq0 : q ≠ 0 := (v ^ 2).ne_zero
  have hterm : ∀ j ∈ Finset.Icc 1 (2 * (i' : ℕ) + 2),
      (before j → w * pathMonomial v (I : k) false i' j =
        q • (pathMonomial v (I : k) false i' j * w)) ∧
      (¬ before j → w * pathMonomial v (I : k) false i' j =
        q⁻¹ • (pathMonomial v (I : k) false i' j * w)) := fun j hj => by
    rw [Finset.mem_Icc] at hj
    obtain ⟨j, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    have h := pathMonomial_mul_succ v (I : k) (I : k) false i i' hii hJ
      (show j ≤ 2 * (i' : ℕ) + 1 by omega)
    dsimp only at h
    have e : before (j + 1) ↔ ((j : ℤ) - ((i' : ℕ) + 1) < 0 ∧
          (J : ℤ) - ((i : ℕ) + 1) ≤ (j : ℤ) - ((i' : ℕ) + 1)) ∨
        (0 ≤ (j : ℤ) - ((i' : ℕ) + 1) ∧ (J : ℤ) - ((i : ℕ) + 1) < (j : ℤ) - ((i' : ℕ) + 1)) := by
      simp only [before, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · rw [if_pos (e.1 hb)] at h
      rw [h, smul_smul]
      simp [q, w]
    · rw [if_neg fun h' => hb (e.2 h')] at h
      rw [h, smul_smul]
      simp [q, w]
  have hsum : P + N = imageE v I i' :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).trans (sum_pathMonomial v I i').1
  have hP : w * P = q • (P * w) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j hj =>
      (hterm j (Finset.mem_filter.1 hj).1).1 (Finset.mem_filter.1 hj).2
  have hN : w * N = q⁻¹ • (N * w) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j hj =>
      (hterm j (Finset.mem_filter.1 hj).1).2 (Finset.mem_filter.1 hj).2
  refine ⟨⟨hsum, hP, hN⟩, fun A B hAB hA hB => ?_⟩
  have hD : A - P = N - B := sub_eq_sub_iff_add_eq_add.2 ((hAB.trans hsum.symm).trans (add_comm _ _))
  have h₁ : w * (A - P) = q • ((A - P) * w) := by rw [mul_sub, hA, hP, sub_mul, smul_sub]
  have h₂ : w * (A - P) = q⁻¹ • ((A - P) * w) := by
    rw [hD, mul_sub, hB, hN, sub_mul, smul_sub]
  have h₃ : (q - q⁻¹) • ((A - P) * w) = 0 := by rw [sub_smul, ← h₁, h₂, sub_self]
  have h₄ : q - q⁻¹ ≠ 0 := fun h => hq (by
    have := sub_eq_zero.1 h
    change q ^ 2 = 1
    rw [pow_two]
    nth_rw 2 [this]
    exact mul_inv_cancel₀ hq0)
  have hI : (I : k) ≠ 0 := fun h0 => by simpa [h0] using I.2
  have h₅ : A - P = 0 := by
    have h := congrArg (· * ((Units.mk0 (I : k) hI)⁻¹ : kˣ).val •
      DiscTorus.monomial v (-pathExponent false i (J + 1))) ((smul_eq_zero.1 h₃).resolve_left h₄)
    simp only [mul_assoc, zero_mul] at h
    have h' := pathMonomial_mul_inverse v (Units.mk0 (I : k) hI) false i (J + 1)
    rw [Units.val_mk0] at h'
    rwa [h', mul_one] at h
  exact ⟨sub_eq_zero.1 h₅, (sub_eq_zero.1 (hD.symm.trans h₅)).symm⟩

end QuantumGroup.ClusterRealisation.PathTerm.Sanity
