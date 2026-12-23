import Canon.Lemmas.Hecke.Seminormal.MatUnitTower
import Canon.Lemmas.Hecke.Seminormal.PathElementMatrix
import Canon.Lemmas.Hecke.Seminormal.RevPathElement
import Canon.Lemmas.Links2.HeckeSeminormal.PathElement
import Canon.Lemmas.Links3.Hecke.AntisymmetriserUnique
import Canon.Lemmas.Links3.Hecke.QuantumInteger
import Canon.Published.Hecke.SeminormalIdempotent.Sanity
import Canon.Published2.HeckeSeminormal.PathIdempotent
import Canon.Published2.HeckeSeminormal.Representation.Sanity

/-!
# Tests for the path idempotents

For generic parameters the path idempotents are the diagonal matrix units of the seminormal
representations, and over a field they are the idempotents `Published.Hecke.seminormalIdempotent`.
They are minimal, each one is the sum of those of the tableaux that prolong its tableau, and the sums
over all tableaux of one shape are central.
-/

namespace Published2.HeckeSeminormal.PathIdempotentSanity

open HeckeAlgebraB HeckeAlgebraB.ContentRep

variable {R : Type*} [CommRing R] (t : Rˣ) {n : ℕ} {μ : YoungDiagram}

/-- For a generic parameter the path idempotent of `V` acts on the seminormal bases as the
projection to the basis vector of `V`. -/
theorem representation_pathIdempotent (ht : Admissible t) (V : YoungDiagram.Std n)
    (U W : StandardTableau n μ) :
    representation ht n μ (pathIdempotent t V) U W = if U = W ∧ U.1 = V then 1 else 0 := by
  have hN : n ≤ n + μ.colLen 0 := Nat.le_add_right _ _
  rw [RepresentationSanity.representation_apply, pathIdempotent_eq_stdElt t hN, rev_stdElt]
  by_cases h : U = W
  · subst h
    rw [seminormalRep_stdElt_apply_self ht _ n V U.1 (U.2.symm ▸ Nat.le_add_left _ _)]
    simp only [true_and]
  · rw [seminormalRep_stdElt_apply_of_ne ht _ n V _ _ fun h' => h (Subtype.ext h'.symm),
      if_neg fun h' => h h'.1]

/-- For a generic parameter the path idempotents are orthogonal idempotents. -/
theorem pathIdempotent_mul_pathIdempotent (ht : Admissible t)
    (V W : YoungDiagram.Std n) :
    pathIdempotent t V * pathIdempotent t W = if V = W then pathIdempotent t V else 0 := by
  rw [pathIdempotent_eq_matUnit ht, pathIdempotent_eq_matUnit ht,
    matUnit_mul_matUnit ht rfl rfl]
  split_ifs with h
  · rw [h]
  · rfl

/-- For a generic parameter the path idempotents add up to `1`. -/
theorem sum_pathIdempotent (ht : Admissible t) :
    ∑ V : YoungDiagram.Std n, pathIdempotent t V = 1 := by
  simp only [pathIdempotent_eq_matUnit ht, sum_matUnit_self]

open Classical in
/-- For a generic parameter the sum of the path idempotents of all tableaux of one shape is
central. -/
theorem sum_pathIdempotent_mul (ht : Admissible t) (x : HeckeAlgebraB R ((t : R) - 1) t n) :
    (∑ V : YoungDiagram.Std n with V.shape = μ, pathIdempotent t V) * x =
      x * ∑ V : YoungDiagram.Std n with V.shape = μ, pathIdempotent t V := by
  refine sub_eq_zero.1 (RepresentationSanity.eq_zero_of_representation_eq_zero ht _ fun ν => ?_)
  have h : representation ht n ν (∑ V : YoungDiagram.Std n with V.shape = μ, pathIdempotent t V) =
      if ν = μ then 1 else 0 := by
    ext U W
    rw [map_sum, Matrix.sum_apply]
    simp only [representation_pathIdempotent t ht]
    by_cases hUW : U = W
    · subst hUW
      simp only [true_and, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, U.2]
      split_ifs <;> simp
    · simp only [hUW, false_and, if_false, Finset.sum_const_zero]
      split_ifs <;> simp [hUW]
  rw [map_sub, map_mul, map_mul, h]
  split_ifs <;> simp

/-- For a generic parameter the path idempotents are minimal. -/
theorem exists_pathIdempotent_mul_mul (ht : Admissible t)
    (V : YoungDiagram.Std n) (x : HeckeAlgebraB R ((t : R) - 1) t n) :
    ∃ c : R, pathIdempotent t V * x * pathIdempotent t V = c • pathIdempotent t V := by
  rw [pathIdempotent_eq_matUnit ht]
  exact ⟨_, matUnit_mul_mul_matUnit ht rfl rfl x⟩

/-- For a generic parameter the path idempotent of a tableau is, with one more strand, the sum of
the path idempotents of the tableaux that prolong this tableau. -/
theorem incl_pathIdempotent (ht : Admissible t) (V : YoungDiagram.Std n) :
    incl _ _ n.le_succ (pathIdempotent t V) =
      ∑ W : YoungDiagram.Std (n + 1) with W.trunc = V, pathIdempotent t W := by
  simp only [pathIdempotent_eq_matUnit ht]
  exact incl_matUnit_self ht V

/-- For a generic parameter in a field the path idempotent of the tableau with one column is the
antisymmetriser. -/
theorem pathIdempotent_column {K : Type*} [Field K] {t : Kˣ} (ht : Admissible t)
    (V : YoungDiagram.Std n) (hV : ∀ c ∈ V.shape, c.2 = 0) :
    pathIdempotent t V = Published3.Hecke.antisymmetriser t n := by
  have hidem : IsIdempotentElem (pathIdempotent t V) :=
    (pathIdempotent_mul_pathIdempotent t ht V V).trans (if_pos rfl)
  refine Published3.Hecke.eq_antisymmetriser
    (Published3.Hecke.qFactorial_inv_ne_zero (fun m => ?_) n)
    hidem (fun h => ?_) fun i => eq_neg_of_add_eq_zero_left
      (RepresentationSanity.eq_zero_of_representation_eq_zero ht _ fun μ => ?_)
  · rw [Published3.Hecke.qInt_eq, Seminormal.qInt_eq_qnum]
    exact (ht m).ne_zero
  · have h1 := congrArg (fun x => seminormalRep ht n x V V) h
    simp only [pathIdempotent_eq_matUnit ht, seminormalRep_matUnit ht rfl] at h1
    simp at h1
  · rw [map_add, map_mul]
    by_cases hμ : μ = V.shape
    · rw [RepresentationSanity.representation_T_of_column ht (hμ ▸ hV), neg_one_mul, neg_add_cancel]
    · have h0 : representation ht n μ (pathIdempotent t V) = 0 := by
        ext U W
        exact (representation_pathIdempotent t ht V U W).trans
          (if_neg fun h => hμ (U.2.symm.trans (congrArg _ h.2)))
      rw [h0, mul_zero, add_zero]

/-- On one strand the path idempotent is `1`, for every parameter. -/
theorem pathIdempotent_one (V : YoungDiagram.Std 1) :
    pathIdempotent t V = (1 : HeckeAlgebraB R ((t : R) - 1) t 1) := by
  have h0 : V.box 0 = (0, 0) :=
    Prod.ext (Nat.le_zero.1 (V.isStdSeq.fst_le 0)) (Nat.le_zero.1 (V.isStdSeq.snd_le 0))
  have h2 : (addContents 1 V.trunc.shape).erase (V.content 0) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro c hc
    obtain ⟨hc, i, -, h3, rfl⟩ := Finset.mem_erase.1 hc |>.imp_right mem_addContents.1
    have h4 (i : ℕ) : V.trunc.shape.rowLen i = 0 := by
      rw [YoungDiagram.Std.shape_eq_bot]
      by_contra h
      exact YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h))
    rw [h4, h4] at h3
    rw [h4, h3.resolve_right (lt_irrefl _), YoungDiagram.Std.content, h0] at hc
    exact hc rfl
  have h3 : lagPoly t 1 V.trunc.shape (V.content 0) = 1 := by
    rw [lagPoly, h2, Finset.prod_empty]
  rw [pathIdempotent, pathIdempotent, map_one, one_mul]
  exact (congrArg (Polynomial.aeval _) h3).trans (map_one _)

/-- On two strands the path idempotents are `(T + 1) / (t + 1)` for the row and `(t - T) / (t + 1)`
for the column, if `t + 1` is a unit. -/
theorem pathIdempotent_two [Invertible ((t : R) + 1)] (V : YoungDiagram.Std 2) :
    pathIdempotent t V = ⅟((t : R) + 1) •
      if V.box 1 = (0, 1) then T ((t : R) - 1) (t : R) (n := 2) 0 + 1
      else algebraMap R _ t - T ((t : R) - 1) (t : R) (n := 2) 0 := by
  have h0 : V.trunc.box 0 = (0, 0) :=
    Prod.ext (Nat.le_zero.1 (V.trunc.isStdSeq.fst_le 0)) (Nat.le_zero.1 (V.trunc.isStdSeq.snd_le 0))
  have hmem (x : ℕ × ℕ) : x ∈ V.trunc.shape ↔ x = (0, 0) := by
    rw [YoungDiagram.Std.mem_shape]
    constructor
    · rintro ⟨j, rfl⟩
      rw [Subsingleton.elim j 0, h0]
    · rintro rfl
      exact ⟨0, h0⟩
  have hr0 : V.trunc.shape.rowLen 0 = 1 := by
    have h1 (j : ℕ) : j < V.trunc.shape.rowLen 0 ↔ j = 0 := by
      rw [← YoungDiagram.mem_iff_lt_rowLen, hmem, Prod.mk.injEq]
      simp
    have := h1 0
    have := h1 1
    omega
  have hr1 : V.trunc.shape.rowLen 1 = 0 := by
    by_contra h
    have := (hmem (1, 0)).1 (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h))
    simp at this
  have hadd : addContents 2 V.trunc.shape = {1, -1} := by
    ext c
    rw [mem_addContents, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, -, rfl⟩
      interval_cases i
      · left
        simp [hr0]
      · right
        simp [hr1]
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, Or.inl rfl, by simp [hr0]⟩
      · exact ⟨1, by omega, Or.inr (by simp [hr0, hr1]), by simp [hr1]⟩
  have hM : Published.Hecke.jucysMurphy ((t : R) - 1) (t : R) (1 : Fin 2) =
      ((t⁻¹ : Rˣ) : R) • T ((t : R) - 1) (t : R) (n := 2) 0 := by
    refine (Published.Hecke.jucysMurphy_succ (n := 1) ((t : R) - 1) (t : R) 0).trans ?_
    rw [Fin.castSucc_zero, Published.Hecke.jucysMurphy_zero, mul_zero, zero_mul, zero_add]
    rfl
  have hq : qnum t (-1) = -((t⁻¹ : Rˣ) : R) := by
    rw [qnum_neg, qnum_one, mul_one, zp, zpow_neg_one]
  have hu : (1 + ((t⁻¹ : Rˣ) : R)) * (t * ⅟((t : R) + 1)) = 1 := by
    linear_combination ⅟((t : R) + 1) * Units.mul_inv t + mul_invOf_self ((t : R) + 1)
  have hinv : Ring.inverse (1 + ((t⁻¹ : Rˣ) : R)) = t * ⅟((t : R) + 1) :=
    Ring.inverse_unit ⟨_, _, hu, (mul_comm _ _).trans hu⟩
  have hinv' : Ring.inverse (-((t⁻¹ : Rˣ) : R) - 1) = -(t * ⅟((t : R) + 1)) :=
    Ring.inverse_unit ⟨-((t⁻¹ : Rˣ) : R) - 1, -(t * ⅟((t : R) + 1)),
      by linear_combination hu, by linear_combination hu⟩
  have hbox : V.box 1 = (0, 1) ∨ V.box 1 = (1, 0) := by
    have h1 : (V.box 1).1 ≤ 1 := V.isStdSeq.fst_le 1
    have h2 : (V.box 1).2 ≤ 1 := V.isStdSeq.snd_le 1
    have h3 : V.box 0 = (0, 0) := h0
    have h4 : V.box 1 ≠ (0, 0) := fun h => absurd (V.isStdSeq.1 (h.trans h3.symm)) (by decide)
    obtain h5 | h5 := Nat.eq_zero_or_pos (V.box 1).1
    · exact Or.inl (Prod.ext h5
      (le_antisymm h2 (Nat.pos_of_ne_zero fun h6 => h4 (Prod.ext h5 h6))))
    · obtain ⟨i, hi, h6⟩ := V.isStdSeq.2.1 1 h5
      have h7 : i = 0 := by omega
      rw [h7, h3, Prod.mk.injEq] at h6
      exact Or.inr (Prod.ext (le_antisymm h1 h5) h6.2.symm)
  have hs : (t : R) * ⅟((t : R) + 1) * ((t⁻¹ : Rˣ) : R) = ⅟((t : R) + 1) := by
    linear_combination ⅟((t : R) + 1) * Units.mul_inv t
  rw [pathIdempotent, pathIdempotent_one, map_one, one_mul, lagPoly, hadd]
  rcases hbox with h | h
  · have hc : V.content (Fin.last 1) = 1 := by
      show ((V.box 1).2 : ℤ) - (V.box 1).1 = 1
      rw [h]
      rfl
    have he : ({1, -1} : Finset ℤ).erase 1 = {-1} := by decide
    rw [hc, he, Finset.prod_singleton, hq, qnum_one, sub_neg_eq_add, hinv, if_pos h, map_mul,
      Polynomial.aeval_C, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, ← Algebra.smul_def,
      map_neg, sub_neg_eq_add, Algebra.algebraMap_eq_smul_one, smul_add, smul_add, smul_smul, hs]
    exact congrArg (· + _) ((congrArg _ hM).trans ((smul_smul _ _ _).trans (congrArg (· • _) hs)))
  · have hc : V.content (Fin.last 1) = -1 := by
      show ((V.box 1).2 : ℤ) - (V.box 1).1 = -1
      rw [h]
      rfl
    have he : ({1, -1} : Finset ℤ).erase (-1) = {1} := by decide
    rw [hc, he, Finset.prod_singleton, hq, qnum_one, hinv', h, if_neg (by decide), map_mul,
      Polynomial.aeval_C, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, ← Algebra.smul_def,
      map_one, Algebra.algebraMap_eq_smul_one, smul_sub, smul_sub, smul_smul, neg_smul, neg_smul,
      sub_neg_eq_add, mul_comm (t : R), ← sub_eq_neg_add]
    exact congrArg (_ - ·) ((congrArg _ hM).trans ((smul_smul _ _ _).trans
      (congrArg (· • _) ((congrArg (· * _) (mul_comm _ _)).trans hs))))

open Published.Hecke Published.Young in
/-- For a generic parameter in a field they are the idempotents
`Published.Hecke.seminormalIdempotent`. -/
theorem pathIdempotent_eq_seminormalIdempotent {K : Type*} [Field K] {t : Kˣ} (ht : Admissible t)
    (hq : IsGeneric (t : K)) {n : ℕ} (V : YoungDiagram.Std n) (u : TableauOfSize n)
    (h : ∀ j, V.box j = u.filling.1.symm j) :
    pathIdempotent t V = seminormalIdempotent (t : K) u := by
  classical
  refine sub_eq_zero.1 (RepresentationSanity.eq_zero_of_representation_eq_zero ht _ fun μ => ?_)
  obtain ⟨e, he⟩ := StandardTableauSanity.exists_equiv_standardTableau n μ
  ext U W
  obtain ⟨U, rfl⟩ := e.surjective U
  obtain ⟨W, rfl⟩ := e.surjective W
  have hV : (e W).1 = V ↔ u = ⟨μ, W⟩ := by
    rw [← TableauOfSizeSanity.cell_injective.eq_iff, YoungDiagram.Std.ext_iff, funext_iff]
    exact forall_congr' fun j => by rw [he, h]; exact eq_comm
  rw [map_sub, Matrix.sub_apply, representation_pathIdempotent t ht,
    RepresentationSanity.representation_eq_seminormalRepresentation ht hq e he]
  refine sub_eq_zero.2 (Eq.trans ?_ (congrArg
    (fun f : Published.Young.StandardTableau μ.cells n →₀ K => f U)
    (SeminormalIdempotentSanity.seminormalRepresentation_seminormalIdempotent (t : K) hq u
      ⟨μ, W⟩)).symm)
  simp only [e.injective.eq_iff]
  by_cases hUW : U = W
  · subst hUW
    simp only [hV, true_and]
    split_ifs <;> simp
  · rw [if_neg fun h => hUW h.1]
    split_ifs <;> simp [Ne.symm hUW]

end Published2.HeckeSeminormal.PathIdempotentSanity
