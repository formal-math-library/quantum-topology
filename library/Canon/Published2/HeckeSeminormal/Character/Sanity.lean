import Canon.Lemmas.Young.Reading
import Canon.Published2.HeckeSeminormal.Character
import Canon.Published2.HeckeSeminormal.Representation.Sanity

/-!
# Tests for the irreducible characters

The character of `1` is the number of standard tableaux, rows and columns give the two characters of
degree one, and the character of the hook with three cells is computed.
-/

namespace Published2.HeckeSeminormal.CharacterSanity

open HeckeAlgebraB HeckeAlgebraB.ContentRep RepresentationSanity

variable {R : Type*} [CommRing R] {t : Rˣ} (ht : Admissible t) {n : ℕ} {μ : YoungDiagram}

/-- The character is the sum of the diagonal entries in the seminormal basis. -/
theorem character_apply (x : HeckeAlgebraB R ((t : R) - 1) t n) :
    character ht n μ x = ∑ V, representation ht n μ x V V :=
  rfl

/-- The value at `1` is the number of standard tableaux. -/
theorem character_one : character ht n μ 1 = Fintype.card (StandardTableau n μ) := by
  rw [character_apply, map_one]
  simp

/-- The character is a trace. -/
theorem character_mul_comm (x y : HeckeAlgebraB R ((t : R) - 1) t n) :
    character ht n μ (x * y) = character ht n μ (y * x) := by
  show Matrix.trace _ = Matrix.trace _
  rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul, map_mul, Matrix.trace_mul_comm]

/-- The character is zero for diagrams with another number of cells. -/
theorem character_eq_zero (h : μ.card ≠ n) : character ht n μ = 0 := by
  have := StandardTableauSanity.isEmpty_of_card_ne h
  ext x
  exact Fintype.sum_empty _

/-- The character of a diagram with one row has the value `t` at the generators. -/
theorem character_T_of_row (hμ : ∀ c ∈ μ, c.1 = 0) (hn : μ.card = n) (i : Fin (n - 1)) :
    character ht n μ (T _ _ i) = t := by
  obtain ⟨U, hU, -⟩ := YoungDiagram.exists_std_rowReading μ hn
  have : Subsingleton (StandardTableau n μ) := ⟨fun V W =>
    Subtype.ext (YoungDiagram.Std.ext fun j =>
      (box_of_row hμ V j).trans (box_of_row hμ W j).symm)⟩
  rw [character_apply, Fintype.sum_subsingleton _ (⟨U, hU⟩ : StandardTableau n μ),
    representation_T_of_row ht hμ, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

/-- For the hook with three cells the value at the first generator is `t - 1`, and the value at the
product of the generators is `-t`. -/
theorem character_hook (hμ : μ.cells = {(0, 0), (0, 1), (1, 0)}) :
    character ht 3 μ (T _ _ (0 : Fin 2)) = t - 1 ∧
      character ht 3 μ (T _ _ (0 : Fin 2) * T _ _ (1 : Fin 2)) = -t := by
  obtain ⟨U, hU⟩ := (StandardTableauSanity.exists_box_eq_iff_of_hook hμ _).2 (Or.inl rfl)
  obtain ⟨V, hV⟩ := (StandardTableauSanity.exists_box_eq_iff_of_hook hμ _).2 (Or.inr rfl)
  have hUV : U ≠ V := by
    rintro rfl
    exact absurd (congrFun (hU.symm.trans hV) 1) (by decide)
  have huniv (W : StandardTableau 3 μ) : W = U ∨ W = V :=
    ((StandardTableauSanity.exists_box_eq_iff_of_hook hμ _).1 ⟨W, rfl⟩).imp
      (fun h => Subtype.ext (YoungDiagram.Std.ext fun j => congrFun (h.trans hU.symm) j))
      fun h => Subtype.ext (YoungDiagram.Std.ext fun j => congrFun (h.trans hV.symm) j)
  have hsum (f : StandardTableau 3 μ → R) : ∑ W, f W = f U + f V :=
    Fintype.sum_eq_add U V hUV fun W hW => ((huniv W).elim hW.1 hW.2).elim
  have h0U : representation ht 3 μ (T _ _ (0 : Fin 2)) U U = t := by
    rw [representation_T, generatorMatrix, if_pos rfl, YoungDiagram.Std.content,
      YoungDiagram.Std.content, hU]
    simp
  have h0V : representation ht 3 μ (T _ _ (0 : Fin 2)) V V = -1 := by
    rw [representation_T, generatorMatrix, if_pos rfl, YoungDiagram.Std.content,
      YoungDiagram.Std.content, hV, ← diagC_neg_one ht]
    rfl
  have h1U : representation ht 3 μ (T _ _ (1 : Fin 2)) U U = diagC t (-2) := by
    rw [representation_T, generatorMatrix, if_pos rfl, YoungDiagram.Std.content,
      YoungDiagram.Std.content, hU]
    rfl
  have h1V : representation ht 3 μ (T _ _ (1 : Fin 2)) V V = diagC t 2 := by
    rw [representation_T, generatorMatrix, if_pos rfl, YoungDiagram.Std.content,
      YoungDiagram.Std.content, hV]
    rfl
  have hUV0 : representation ht 3 μ (T _ _ (0 : Fin 2)) U V = 0 :=
    representation_T_apply_eq_zero ht _ _ _ hUV (by rw [hU, hV]; decide)
  have hVU0 : representation ht 3 μ (T _ _ (0 : Fin 2)) V U = 0 :=
    representation_T_apply_eq_zero ht _ _ _ hUV.symm (by rw [hU, hV]; decide)
  rw [character_apply, character_apply, hsum, hsum, map_mul, Matrix.mul_apply, Matrix.mul_apply,
    hsum, hsum, h0U, h0V, h1U, h1V, hUV0, hVU0]
  refine ⟨(sub_eq_add_neg _ _).symm, ?_⟩
  have h2 := ht.qinv_mul (d := 2) two_ne_zero
  have h3 : qnum t 2 = 1 + t := by
    have := qnum_natCast t 2
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one] at this
    exact this
  have h4 : zp t (-2) * zp t 2 = 1 := zp_neg_mul t 2
  have h5 : zp t 2 = t ^ 2 := zp_natCast t 2
  rw [diagC, diagC, ht.qinv_neg two_ne_zero, h5]
  rw [h3] at h2
  rw [h5] at h4
  linear_combination (-(t : R)) * h2 - (t : R) * qinv t 2 * h4

end Published2.HeckeSeminormal.CharacterSanity
