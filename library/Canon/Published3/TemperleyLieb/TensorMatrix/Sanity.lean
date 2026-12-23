import Canon.Lemmas.Links3.TemperleyLieb.TensorAction
import Canon.Lemmas.TemperleyLieb.StackMatrix
import Canon.Published3.TemperleyLieb.TensorMatrix
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Tests for Temperley–Lieb diagrams on tensor powers

The evaluation and the coevaluation of the natural module of quantum `sl₂`, and the generator on two
strands; the identity diagram, stacking, the circle, a bent strand, diagrams side by side and nested
arcs for any form; the skew-symmetric form, for which two diagrams add up to the exchange of two
factors; the form with an orthonormal basis, for which the entries count colourings; the
representation `Export.tlTensorAction` of the Temperley–Lieb algebra.
-/

namespace Published3.TemperleyLieb.TensorMatrixSanity

open TemperleyLiebB Sum

variable {R : Type*} [CommRing R]

/-- The diagram with one arc over two bottom points. -/
def cap : Diagram 2 0 :=
  ⟨Sum.map Fin.rev id, by decide⟩

/-- The diagram with one arc under two top points. -/
def cup : Diagram 0 2 :=
  ⟨Sum.map id Fin.rev, by decide⟩

/-! ### The natural module of quantum `sl₂` -/

/-- The cap is the evaluation of the source: `v₊ ⊗ v₋ ↦ q`, `v₋ ⊗ v₊ ↦ 1`, and the two other basis
vectors go to `0`. -/
theorem evaluation (q : Rˣ) (t : Fin 0 → Fin 2) :
    tensorMatrix (quantumForm q) cap t ![0, 0] = 0 ∧
      tensorMatrix (quantumForm q) cap t ![0, 1] = q ∧
      tensorMatrix (quantumForm q) cap t ![1, 0] = 1 ∧
      tensorMatrix (quantumForm q) cap t ![1, 1] = 0 := by
  simp [tensorMatrix, cap, arcFactor, quantumForm, Fin.prod_univ_two]

/-- The cup is the coevaluation of the source: `1 ↦ v₊ ⊗ v₋ + q⁻¹ v₋ ⊗ v₊`. -/
theorem coevaluation (q : Rˣ) (s : Fin 0 → Fin 2) :
    tensorMatrix (quantumForm q) cup ![0, 0] s = 0 ∧
      tensorMatrix (quantumForm q) cup ![0, 1] s = 1 ∧
      tensorMatrix (quantumForm q) cup ![1, 0] s = ((q⁻¹ : Rˣ) : R) ∧
      tensorMatrix (quantumForm q) cup ![1, 1] s = 0 := by
  simp [tensorMatrix, cup, arcFactor, quantumForm, Fin.prod_univ_two]

/-- The form of the second source, for `q = r ^ 2`: `g₊ ⊗ g₋ ↦ r⁻¹` and `g₋ ⊗ g₊ ↦ -r⁻⁵`. It is a
multiple of the form at `-q ^ 2`. -/
theorem second_source (r : Rˣ) : (-((r⁻¹ : Rˣ) : R) ^ 5) • (quantumForm (-(r ^ 2) ^ 2)).1 =
    !![0, ((r⁻¹ : Rˣ) : R); -((r⁻¹ : Rˣ) : R) ^ 5, 0] := by
  have h : (r : R) * ((r⁻¹ : Rˣ) : R) = 1 := r.mul_inv
  have h1 : ((r⁻¹ : Rˣ) : R) ^ 5 * (r : R) ^ 4 = ((r⁻¹ : Rˣ) : R) := by
    linear_combination ((r⁻¹ : Rˣ) : R) * ((r * ((r⁻¹ : Rˣ) : R)) ^ 3 + (r * ((r⁻¹ : Rˣ) : R)) ^ 2 +
      r * ((r⁻¹ : Rˣ) : R) + 1) * h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quantumForm, ← pow_mul]
  exact h1

/-- The value of a circle is `q + q⁻¹`, as in the Temperley–Lieb category of the source. -/
theorem loopValue_quantumForm (q : Rˣ) : loopValue (quantumForm q) = q + ((q⁻¹ : Rˣ) : R) := by
  simp [loopValue, quantumForm]

/-- The generator on two strands, for `q = 3` in the field with seven elements: it is `0` on
`v₊ ⊗ v₊` and `v₋ ⊗ v₋`, and has the matrix with the rows `3, 1` and `1, 5` on `v₊ ⊗ v₋` and
`v₋ ⊗ v₊`. -/
theorem generator_table :
    let q : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩
    ∀ a b c d : Fin 2, tensorMatrix (quantumForm q) (Diagram.cupCap 0 (by decide : 0 + 1 < 2))
        ![a, b] ![c, d] =
      if a = b ∨ c = d then 0 else if a = 0 ∧ c = 0 then 3 else if a = 1 ∧ c = 1 then 5 else 1 := by
  decide

/-- A vertical strand keeps its letter. -/
theorem strand_table :
    let q : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩
    ∀ a b : Fin 2, tensorMatrix (quantumForm q) (Diagram.id 1) ![a] ![b] =
      if a = b then 1 else 0 := by
  decide

/-! ### Stacking and juxtaposition, for any form -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (E : GL ι R) {l m n m' n' : ℕ}

/-- The cap is the form. -/
theorem cap_apply (t : Fin 0 → ι) (s : Fin 2 → ι) : tensorMatrix E cap t s = E (s 0) (s 1) := by
  simp [tensorMatrix, cap, arcFactor, Fin.prod_univ_two]

/-- The cup is the tensor of the inverse matrix. -/
theorem cup_apply (t : Fin 2 → ι) (s : Fin 0 → ι) : tensorMatrix E cup t s = E⁻¹ (t 0) (t 1) := by
  simp [tensorMatrix, cup, arcFactor, Fin.prod_univ_two]

/-- The identity diagram acts as the identity. -/
theorem identity : tensorMatrix E (Diagram.id n) = 1 :=
  tensorMatrix_id

/-- Stacking diagrams composes their maps, with a factor for every closed loop. -/
theorem stacking (a : Diagram l m) (b : Diagram m n) :
    tensorMatrix E b * tensorMatrix E a = loopValue E ^ a.loops b • tensorMatrix E (a.comp b) :=
  tensorMatrix_mul a b

/-- A cap above a cup is a circle: it multiplies by the loop value. -/
theorem circle : tensorMatrix E cap * tensorMatrix E cup = loopValue E • 1 := by
  have h1 : cup.loops cap = 1 := by decide
  have h2 : cup.comp cap = Diagram.id 0 := by decide
  rw [tensorMatrix_mul, h1, h2, pow_one, tensorMatrix_id]

/-- For `q = -1` the form is skew-symmetric, and the exchange of the two factors of `V ⊗ V` is the sum
of the maps of two strands and of a cup above a cap. -/
theorem exchange (t s : Fin 2 → Fin 2) :
    tensorMatrix (quantumForm (-1 : Rˣ)) (Diagram.id 2) t s +
      tensorMatrix (quantumForm (-1 : Rˣ)) (cap.comp cup) t s = if t = ![s 1, s 0] then 1 else 0 := by
  have h := tensorMatrix_mul (E := quantumForm (-1 : Rˣ)) cap cup
  have hi (i j) : (quantumForm (-1 : Rˣ))⁻¹ i j = !![0, 1; (((-1)⁻¹ : Rˣ) : R), 0] i j := rfl
  rw [show cap.loops cup = 0 by decide, pow_zero, one_smul] at h
  rw [← h, tensorMatrix_id, Matrix.mul_apply, Fintype.sum_unique, cap_apply, cup_apply, hi,
    Matrix.one_apply, show t = ![t 0, t 1] from List.ofFn_inj.1 rfl,
    show s = ![s 0, s 1] from List.ofFn_inj.1 rfl]
  generalize t 0 = i, t 1 = j, s 0 = k, s 1 = l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [quantumForm]

/-- A strand with a bend in it is straightened. -/
theorem zigzag : tensorMatrix E (cap.tensor (Diagram.id 1)) *
    tensorMatrix E ((Diagram.id 1).tensor cup) = 1 := by
  have h1 : ((Diagram.id 1).tensor cup).loops (cap.tensor (Diagram.id 1)) = 0 := by decide
  have h2 : ((Diagram.id 1).tensor cup).comp (cap.tensor (Diagram.id 1)) = Diagram.id 1 := by decide
  rw [tensorMatrix_mul, h1, h2, pow_zero, one_smul, tensorMatrix_id]

/-- Diagrams side by side act on the tensor product. -/
theorem juxtaposition (a : Diagram m n) (b : Diagram m' n') (s : Fin m → ι) (s' : Fin m' → ι)
    (t : Fin n → ι) (t' : Fin n' → ι) :
    tensorMatrix E (a.tensor b) (Fin.append t t') (Fin.append s s') =
      tensorMatrix E a t s * tensorMatrix E b t' s' :=
  tensorMatrix_tensor a b s s' t t'

/-- Two nested caps evaluate the form at the outer two and at the inner two factors. -/
theorem nested_caps (t : Fin 0 → ι) (s : Fin 4 → ι) :
    tensorMatrix E ⟨Sum.map ![3, 2, 1, 0] id, by decide⟩ t s = E (s 0) (s 3) * E (s 1) (s 2) := by
  simp [tensorMatrix, arcFactor, Fin.prod_univ_four]

/-- For an orthonormal basis the entries count colourings: an entry is `1` if the two ends of every
arc carry the same letter, and `0` if some arc has two different letters. -/
theorem orthonormal (d : Diagram m n) (s : Fin m → ι) (t : Fin n → ι) :
    tensorMatrix (1 : GL ι R) d t s = colMatrix ι d.1 s t := by
  have hd := d.2.1
  rw [colMatrix, wt, tensorMatrix]
  split_ifs with h
  · rw [Nat.cast_one]
    refine Finset.prod_eq_one fun x _ => ?_
    have h2 := h x
    rcases x with x | x <;> rcases hy : d.1 _ with y | y <;> rw [hy] at h2 <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h2 <;>
      simp [arcFactor, h2]
  · rw [Nat.cast_zero]
    obtain ⟨w, hw⟩ := not_forall.1 h
    have hfix := d.2.2.1 w
    rcases w with x | x <;> rcases hy : d.1 _ with y | y <;> rw [hy] at hw hfix <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at hw
    · rcases lt_or_gt_of_ne fun e : x = y => hfix (congrArg inl e.symm) with hxy | hxy
      · exact Finset.prod_eq_zero (Finset.mem_univ (inl x))
          (by simp [hy, arcFactor, hxy, Ne.symm hw])
      · have hy' : d.1 (inl y) = inl x := by rw [← hy, hd]
        exact Finset.prod_eq_zero (Finset.mem_univ (inl y)) (by simp [hy', arcFactor, hxy, hw])
    · exact Finset.prod_eq_zero (Finset.mem_univ (inl x)) (by simp [hy, arcFactor, Ne.symm hw])
    · exact Finset.prod_eq_zero (Finset.mem_univ (inr x)) (by simp [hy, arcFactor, hw])
    · rcases lt_or_gt_of_ne fun e : x = y => hfix (congrArg inr e.symm) with hxy | hxy
      · exact Finset.prod_eq_zero (Finset.mem_univ (inr x))
          (by simp [hy, arcFactor, hxy, Ne.symm hw])
      · have hy' : d.1 (inr y) = inr x := by rw [← hy, hd]
        exact Finset.prod_eq_zero (Finset.mem_univ (inr y)) (by simp [hy', arcFactor, hxy, hw])

/-! ### The Temperley–Lieb algebra -/

/-- The representation `Export.tlTensorAction` of the algebra with the loop value `-ζ - ζ⁻¹` sends
every generator to the map of its diagram, for the natural module at `q = -ζ`. -/
theorem generator_eq_tlTensorAction (ζ : Rˣ) (n : ℕ) (i : Fin (n - 1)) :
    Export.tlTensorAction ζ n (TemperleyLieb.e R (-(ζ : R) - ((ζ⁻¹ : Rˣ) : R)) n i) =
      Matrix.toLin' (tensorMatrix (quantumForm (-ζ))
        (Diagram.cupCap (n := n) i (Nat.add_lt_of_lt_sub i.isLt))) :=
  tlTensorAction_e ζ n i

end Published3.TemperleyLieb.TensorMatrixSanity
