import Canon.RepresentationTheory.Categorification.TwoKacMoody.QuiverHecke.Lemmas
import Mathlib.Tactic.FinCases

noncomputable section

namespace QuiverHecke.NilAffineHeckeSanity

open QuiverHecke QuiverHecke.NilAffineHecke

/-- Matrices for the generators of the nil affine Hecke algebra on two strands: the two dots are
`E₂₁` and `-E₂₁`, the crossing is `-E₁₂`. -/
def genMatrix : Gen Unit 2 → Matrix (Fin 2) (Fin 2) ℚ
  | .idem _ => 1
  | .dot a _ => if a = 0 then !![0, 0; 1, 0] else !![0, 0; -1, 0]
  | .cross _ _ => !![0, -1; 0, 0]

/-- The matrices of `genMatrix` satisfy the defining relations, so they give a representation of
the nil affine Hecke algebra on two strands on `ℚ²`. -/
def rho : NilAffineHecke ℚ 2 →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ genMatrix, by
    rintro x y (h | ⟨hx, rfl⟩)
    · cases h with
      | idem ν ν' =>
        rw [if_pos (Subsingleton.elim _ _)]
        simp [genMatrix]
      | dot a ν => simp [genMatrix]
      | cross i ν => simp [genMatrix]
      | dot_comm a b ν =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, genMatrix]
        fin_cases a <;> fin_cases b <;> simp
      | quad i ν =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, genMatrix, evalMul, Matrix.zero_apply,
          MvPolynomial.support_zero, Finset.sum_empty, map_zero]
        ext a b
        fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      | far i j ν h => omega
      | braid i j ν h => omega
      | mixed i a ν =>
        obtain rfl : i = 0 := Fin.ext (show (i : ℕ) = 0 by have := i.2; omega)
        rw [if_pos rfl]
        fin_cases a
        · have h1 : sw (0 : Fin (2 - 1)) (0 : Fin 2) = 1 := by decide
          have h2 : (0 : Fin 2) = lft (0 : Fin (2 - 1)) := by decide
          simp [genMatrix, h1, ← h2, Matrix.one_fin_two]
        · have h1 : sw (0 : Fin (2 - 1)) (1 : Fin 2) = 0 := by decide
          have h2 : (1 : Fin 2) ≠ lft (0 : Fin (2 - 1)) := by decide
          have h3 : (1 : Fin 2) = rgt (0 : Fin (2 - 1)) := by decide
          simp [genMatrix, h1, h2, ← h3, Matrix.one_fin_two]
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      simp [genMatrix]⟩

theorem rho_gen (g : Gen Unit 2) : rho (Hull.gen _ 2 _ g) = genMatrix g := by
  simp [rho, Hull.gen]

/-- The crossing acts on `ℚ²` by `-E₁₂`. -/
theorem rho_cross : rho (cross ℚ 2 0) = !![0, -1; 0, 0] := rho_gen _

/-- The dots act on `ℚ²` by `E₂₁` and `-E₂₁`. -/
theorem rho_dot : rho (dot ℚ 2 0) = !![0, 0; 1, 0] ∧ rho (dot ℚ 2 1) = !![0, 0; -1, 0] :=
  ⟨(rho_gen _).trans (by simp [genMatrix]), (rho_gen _).trans (by simp [genMatrix])⟩

/-- The crossing is not zero. -/
theorem cross_ne_zero : cross ℚ 2 0 ≠ 0 := fun h => by
  have := congrArg (fun M => rho M 0 1) h
  simp [rho_cross] at this

/-- The dots on the two strands are different elements. -/
theorem dot_zero_ne_dot_one : dot ℚ 2 0 ≠ dot ℚ 2 1 := fun h => by
  have := congrArg (fun M => rho M 1 0) h
  simp only [rho_dot.1, rho_dot.2] at this
  norm_num at this

/-- A crossing does not commute with the dot on one of its strands. -/
theorem not_commute_cross_dot : ¬ Commute (cross ℚ 2 0) (dot ℚ 2 0) := fun h => by
  have := congrArg (fun M => rho M 0 0) h.eq
  simp only [map_mul, rho_cross, rho_dot.1] at this
  norm_num [Matrix.mul_fin_two] at this

/-- Relation (ii): the square of a crossing is zero. -/
theorem cross_mul_cross (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    cross k n i * cross k n i = 0 := by
  have h := hull_rel k n (Rel.quad i fun _ => ())
  simpa [evalMul, cross, Hull.gen] using h

/-- Relation (vi), first half: `T_i X_{i+1} - X_i T_i = 1`. -/
theorem cross_mul_dot_rgt_sub (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    cross k n i * dot k n (rgt i) - dot k n (lft i) * cross k n i = 1 := by
  rw [cross_dot_rgt]
  abel

/-- Relation (vi), second half: `X_{i+1} T_i - T_i X_i = 1`. -/
theorem dot_rgt_mul_cross_sub (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    dot k n (rgt i) * cross k n i - cross k n i * dot k n (lft i) = 1 := by
  rw [cross_dot_lft]
  abel

/-- Relation (v): a crossing commutes with the dots on the other strands. -/
theorem commute_cross_dot (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) (a : Fin n)
    (h₁ : a ≠ lft i) (h₂ : a ≠ rgt i) : Commute (cross k n i) (dot k n a) :=
  cross_dot_other k n i a h₁ h₂

/-- Relation (iii): crossings at distant places commute, `T_i T_j = T_j T_i` for `|i - j| > 1`. -/
theorem commute_cross_cross (k : Type) [CommRing k] (n : ℕ) (i j : Fin (n - 1))
    (h : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) : Commute (cross k n i) (cross k n j) := by
  have := hull_rel k n (Rel.far i j (fun _ => ()) h)
  simpa [Commute, SemiconjBy, cross, Hull.gen] using this

/-- Relation (iv): the braid relation `T_{i+1} T_i T_{i+1} = T_i T_{i+1} T_i`, with no correction
term. -/
theorem cross_braid (k : Type) [CommRing k] (n : ℕ) (i j : Fin (n - 1)) (h : j.1 = i.1 + 1) :
    cross k n j * cross k n i * cross k n j = cross k n i * cross k n j * cross k n i := by
  have := hull_rel k n (Rel.braid i j (fun _ => ()) h)
  simpa [braidRHS, cross, Hull.gen, sub_eq_zero] using this

/-- The sign of relation (vi) on two strands: `T X₂ - X₁ T = 1`, with the strands counted from
`0` in the code. -/
theorem cross_mul_dot_sub_two : cross ℚ 2 0 * dot ℚ 2 1 - dot ℚ 2 0 * cross ℚ 2 0 = 1 :=
  cross_mul_dot_rgt_sub ℚ 2 0

/-- Substitution sends the variable `x_a` to the dot `X_a`. -/
theorem ev_X_two :
    (ev ℚ 2 (MvPolynomial.X 0) : NilAffineHecke ℚ 2) = dot ℚ 2 0 ∧
      (ev ℚ 2 (MvPolynomial.X 1) : NilAffineHecke ℚ 2) = dot ℚ 2 1 :=
  ⟨ev_X ℚ 2 0, ev_X ℚ 2 1⟩

/-- Substitution at a polynomial: `x_a x_b + r` goes to `X_a X_b + r`. -/
theorem ev_X_mul_X_add_C (k : Type) [CommRing k] (n : ℕ) (a b : Fin n) (r : k) :
    (ev k n (MvPolynomial.X a * MvPolynomial.X b + MvPolynomial.C r) : NilAffineHecke k n) =
      dot k n a * dot k n b + algebraMap k (NilAffineHecke k n) r := by
  rw [ev_add, ev_mul, ev_X, ev_X, ev_C]

/-- Substitution tells the variables apart: `x₁ - x₂` does not go to zero. -/
theorem ev_X_sub_X_ne_zero :
    (ev ℚ 2 (MvPolynomial.X 0 - MvPolynomial.X 1) : NilAffineHecke ℚ 2) ≠ 0 := fun h => by
  rw [ev_sub, ev_X, ev_X, sub_eq_zero] at h
  exact dot_zero_ne_dot_one h

/-- The values of the substitution commute with each other. -/
theorem commute_ev (k : Type) [CommRing k] (n : ℕ) (p q : MvPolynomial (Fin n) k) :
    Commute (ev k n p : NilAffineHecke k n) (ev k n q) := by
  have h := mul_comm (ev k n p) (ev k n q)
  exact congrArg Subtype.val h

/-- A crossing moves past a substituted polynomial by the Demazure rule, here at the variable of
its right strand: `T_i · x_{i+1} = x_i · T_i + 1`. -/
theorem cross_mul_ev_X_rgt (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    cross k n i * (ev k n (MvPolynomial.X (rgt i)) : NilAffineHecke k n) =
      (ev k n (MvPolynomial.X (lft i)) : NilAffineHecke k n) * cross k n i + 1 := by
  rw [ev_X, ev_X, cross_dot_rgt]

end QuiverHecke.NilAffineHeckeSanity

end
