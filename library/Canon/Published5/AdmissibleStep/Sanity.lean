/-
Tests for admissible steps between diagrams of a link.
-/
import Canon.Lemmas.Published5.AdmissiblePair
import Canon.Lemmas.Published5.FreeAdmissible
import Canon.Published5.AdmissibleStep
import Canon.Published5.LinkDiagram.Sanity

/-!
# Tests for admissible steps

* A diagram goes to itself by an admissible step exactly when it is admissible.
* On the torus an isotopy joins an inadmissible and an admissible diagram of a knot: only in one
  direction is it an admissible step.
* Every admissible diagram has a free stabilisation that is admissible, next to every second
  basepoint, so chains of admissible steps reach every number of further pairs of basepoints.
* When the first diagram is admissible, the chains of admissible steps are the chains of steps on
  which every diagram is admissible.
-/

namespace Published5.LinkDiagram

open FloerAnalysis AdmissiblePair

variable {l : ℕ} {P Q : LinkDiagram l}

/-- A diagram goes to itself by an admissible step exactly when it is admissible. -/
theorem isAdmissibleStep_self_iff : P.IsAdmissibleStep P ↔ P.IsAdmissible :=
  and_iff_right (Or.inl P.isMove_self)

/-- **Only the result has to be admissible.**  The isotopy from the inadmissible diagram to the
admissible one is an admissible step, and its inverse is not. -/
theorem isAdmissibleStep_parallelLink :
    parallelLink.IsAdmissibleStep bigonLink ∧ ¬ bigonLink.IsAdmissibleStep parallelLink :=
  ⟨⟨Or.inl isMove_parallelLink, isAdmissible_bigonLink⟩, fun h =>
    not_isAdmissible_parallelLink h.2⟩

/-- **Free stabilisations.**  From every admissible diagram an admissible step leads to a free
stabilisation next to any second basepoint. -/
theorem exists_isAdmissibleStep (hP : P.IsAdmissible) (i : Fin P.k) :
    ∃ Q, P.IsAdmissibleStep Q ∧ P.IsFreeStabilisation Q i := by
  obtain ⟨ε, h⟩ := P.exists_isClearDisc_z i
  have hQ := P.isFreeStabilisation_freeStabilised i h
  exact ⟨_, ⟨Or.inr ⟨i, hQ⟩, FreeAdmissible.isAdmissible_addPair
    (h.mono Set.subset_union_left) hP⟩, hQ⟩

/-- Chains of admissible steps reach every number of further pairs of basepoints on a component. -/
theorem exists_chain (hP : P.IsAdmissible) (c : Fin l) (n : ℕ) :
    ∃ Q, Relation.ReflTransGen IsAdmissibleStep P Q ∧ Q.IsAdmissible ∧
      {j | Q.component j = c}.ncard = {j | P.component j = c}.ncard + n := by
  induction n with
  | zero => exact ⟨P, .refl, hP, rfl⟩
  | succ n ih =>
    obtain ⟨Q, hPQ, hQ, hk⟩ := ih
    obtain ⟨i, hi⟩ := Q.component_surjective c
    obtain ⟨R, hR, hf⟩ := exists_isAdmissibleStep hQ i
    exact ⟨R, hPQ.tail hR, hR.2, by rw [hf.pairs_eq, if_pos hi.symm, hk, add_assoc]⟩

/-- **Chains.**  From an admissible diagram the chains of admissible steps are the chains of steps
between admissible diagrams. -/
theorem reflTransGen_isAdmissibleStep_iff (hP : P.IsAdmissible) :
    Relation.ReflTransGen IsAdmissibleStep P Q ↔ Relation.ReflTransGen
      (fun R R' : LinkDiagram l => R.IsStep R' ∧ R.IsAdmissible ∧ R'.IsAdmissible) P Q := by
  constructor
  · intro h
    have : Q.IsAdmissible ∧ Relation.ReflTransGen
        (fun R R' : LinkDiagram l => R.IsStep R' ∧ R.IsAdmissible ∧ R'.IsAdmissible) P Q := by
      induction h with
      | refl => exact ⟨hP, .refl⟩
      | tail _ h ih => exact ⟨h.2, ih.2.tail ⟨h.1, ih.1, h.2⟩⟩
    exact this.2
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail ⟨h.1, h.2.2⟩

end Published5.LinkDiagram
