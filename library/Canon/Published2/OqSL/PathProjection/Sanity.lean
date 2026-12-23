import Canon.Lemmas.KazhdanWenzl.WordBlocks
import Canon.Lemmas.KazhdanWenzl.WordPathIdempotent
import Canon.Published2.HeckeSeminormal.PathIdempotent.Sanity
import Canon.Published2.OqSL.PathProjection

/-!
# Tests for the path projections

For generic parameters they are orthogonal projections with sum `1`, and those of tableaux with more
than `N` rows vanish.  At a root of unity the projection of a regular tableau still has rank one
over the Hecke algebra.
-/

namespace Published2.OqSL.PathProjectionSanity

universe u

open CategoryTheory HeckeAlgebraB HeckeAlgebraB.ContentRep

section Generic

variable {k : Type u} [Field k] {q : kˣ} (ht : Admissible (q ^ 2)) (N : ℕ) {m : ℕ}

include ht

private theorem seminormalRep_apply (T U V : YoungDiagram.Std m) (hU : U.shape.colLen 0 ≤ N) :
    seminormalRep ht m (stdElt (q ^ 2) N m T) U V = if U = T ∧ V = T then 1 else 0 := by
  by_cases h : U = V
  · subst h
    rw [seminormalRep_stdElt_apply_self ht N m T U hU]
    simp only [and_self]
  · rw [seminormalRep_stdElt_apply_of_ne ht N m T _ _ h, if_neg]
    rintro ⟨rfl, rfl⟩
    exact h rfl

/-- The projection vanishes exactly for the tableaux with more than `N` rows. -/
theorem pathProjection_eq_zero_iff (T : YoungDiagram.Std m) :
    pathProjection q N T = 0 ↔ N < T.shape.colLen 0 := by
  rw [pathProjection]
  refine (QuantumGroup.OqSL.heckeEnd_eq_zero_iff q N ht _).trans ?_
  constructor
  · intro h
    by_contra hT
    have := h T T (not_lt.1 hT)
    rw [seminormalRep_apply ht N T T T (not_lt.1 hT), if_pos ⟨rfl, rfl⟩] at this
    exact one_ne_zero this
  · intro hT U V hU
    rw [seminormalRep_apply ht N T U V hU, if_neg]
    rintro ⟨rfl, -⟩
    exact absurd hU (not_le.2 hT)

/-- The projections are orthogonal idempotents. -/
theorem pathProjection_comp (T T' : YoungDiagram.Std m) :
    pathProjection q N T ≫ pathProjection q N T' = if T = T' then pathProjection q N T else 0 := by
  have h : QuantumGroup.OqSL.heckeEnd q N m
      (stdElt (q ^ 2) N m T' * stdElt (q ^ 2) N m T) = QuantumGroup.OqSL.heckeEnd q N m
        (if T = T' then stdElt (q ^ 2) N m T else 0) := by
    refine QuantumGroup.OqSL.heckeEnd_eq_of_seminormalRep q N ht _ _ fun U V hU => ?_
    rw [map_mul, Matrix.mul_apply, Finset.sum_eq_single U]
    · rw [seminormalRep_apply ht N _ _ _ hU, seminormalRep_apply ht N _ _ _ hU]
      split_ifs with h1 h2 h3 h3 <;> simp_all [seminormalRep_apply ht N]
    · intro W _ hW
      rw [seminormalRep_stdElt_apply_of_ne ht N m _ _ _ hW.symm, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  simp only [pathProjection]
  refine Eq.trans (map_mul (QuantumGroup.OqSL.heckeEnd q N m) _ _).symm (h.trans ?_)
  split_ifs
  · rfl
  · exact map_zero _

/-- The projections of all tableaux add up to the identity. -/
theorem sum_pathProjection : ∑ T : YoungDiagram.Std m, pathProjection q N T = 𝟙 _ := by
  have h : QuantumGroup.OqSL.heckeEnd q N m (∑ T, stdElt (q ^ 2) N m T) =
      QuantumGroup.OqSL.heckeEnd q N m 1 := by
    refine QuantumGroup.OqSL.heckeEnd_eq_of_seminormalRep q N ht _ _ fun U V hU => ?_
    rw [map_sum, Matrix.sum_apply, map_one, Matrix.one_apply]
    simp only [seminormalRep_apply ht N _ _ _ hU, ite_and, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, eq_comm]
  simp only [pathProjection]
  exact (map_sum (QuantumGroup.OqSL.heckeEnd q N m) _ _).symm.trans (h.trans (map_one _))

end Generic

/-- At a root of unity, and for every other parameter, the projection of a regular tableau generates
a one-dimensional corner of the image of the Hecke algebra. -/
theorem exists_pathProjection_comp_comp {q : ℂˣ} {N m : ℕ} {T : YoungDiagram.Std m}
    (hT : IsRegular (q ^ 2) N T) (h : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m) :
    ∃ c : ℂ, pathProjection q N T ≫ QuantumGroup.OqSL.heckeEnd q N m h ≫ pathProjection q N T =
      c • pathProjection q N T := by
  exact QuantumGroup.OqSL.exists_pathIdem_comp_comp _ _ hT h

end Published2.OqSL.PathProjectionSanity
