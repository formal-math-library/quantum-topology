import Canon.Lemmas.BorderedKnot.Invariance.CrossingCertificates
import Canon.Lemmas.BorderedKnot.Invariance.FarCrossings.Move
import Canon.Lemmas.Links2.DABimodule.Braid
import Canon.Published2.DABimodule.Braid

/-!
# Tests for the bimodule of a braid

* It is a type DA bimodule, adapted to the strands of the braid.
* One crossing has the generators and the operations of its bimodule.
* The braid relations hold up to equivalence: opposite crossings cancel, distant crossings commute,
  and `σ_i σ_{i+1} σ_i` and `σ_{i+1} σ_i σ_{i+1}` agree.
-/

namespace Published2.DABimodule.BraidSanity

open BorderedKnot DAOperations

variable {m k : ℕ} {S : Finset ℕ}

/-- The strands of a braid: the permutation which takes the upper end of a strand to the lower
one. -/
def strands (w : List (Bool × ℕ)) : Equiv.Perm ℕ :=
  (w.map fun x => Equiv.swap x.2 (x.2 + 1)).prod

/-- The one-manifold of the strands. -/
def arcs (w : List (Bool × ℕ)) : ℕ ⊕ ℕ → ℕ ⊕ ℕ :=
  Sum.elim (fun t => .inr ((strands w).symm t)) fun s => .inl (strands w s)

/-- The strands of a braid with one more crossing below. -/
theorem strands_cons (x : Bool × ℕ) (w : List (Bool × ℕ)) :
    strands (x :: w) = Equiv.swap x.2 (x.2 + 1) * strands w :=
  List.prod_cons

/-- The lower ends of the upward strands are the upward points below the braid. -/
theorem upwardPoints_eq_image (w : List (Bool × ℕ)) : upwardPoints S w = S.image (strands w) := by
  induction w with
  | nil => exact Finset.image_id.symm
  | cons x w ih =>
    refine (congrArg (Finset.image (Equiv.swap x.2 (x.2 + 1))) ih).trans ?_
    rw [Finset.image_image, strands_cons, Equiv.Perm.coe_mul]

/-- The strands in the form of the proofs. -/
theorem crossingWordPerm_eq (w : List (Bool × ℕ)) : crossingWordPerm w = (strands w).symm := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    refine Equiv.ext fun t => (Equiv.eq_symm_apply _).2 ?_
    rw [crossingWordPerm, ih, strands_cons, Equiv.Perm.mul_apply, Equiv.trans_apply,
      Equiv.apply_symm_apply, Equiv.swap_apply_self]

/-- The one-manifold in the form of the proofs. -/
theorem crossingWordArcs_eq_arcs (w : List (Bool × ℕ)) : crossingWordArcs w = arcs w := by
  rw [crossingWordArcs_eq, crossingWordPerm_eq]
  rfl

/-- The bimodule of a braid is a type DA bimodule. -/
theorem isDABimodule {w : List (Bool × ℕ)} (hw : ∀ x ∈ w, 1 ≤ x.2 ∧ x.2 + 1 ≤ m) :
    (braidBimodule m k S w).IsDABimodule := by
  have h : ∀ {T T' : Finset ℕ} (h : T = T') {X : DAOperations m k T m k S}, X.IsDABimodule →
      (X.retarget h).IsDABimodule := fun h _ hX => by
    subst h
    exact hX
  exact braidBimodule_eq (m := m) (k := k) (S := S) w ▸ h _ (crossingWord_isDABimodule hw)

/-- The bimodule of a braid is adapted to its strands. -/
theorem isAdapted {w : List (Bool × ℕ)} (hw : ∀ x ∈ w, 1 ≤ x.2 ∧ x.2 + 1 ≤ m) :
    (braidBimodule m k S w).IsAdapted (arcs w) := by
  have h : ∀ {T T' : Finset ℕ} (h : T = T') {X : DAOperations m k T m k S} {W}, X.IsGradedBy W →
      (X.retarget h).IsGradedBy W := fun h _ _ hX => by
    subst h
    exact hX
  refine ⟨?_, fun ⟨g⟩ => allowsOccupied_across.2
    ⟨rfl, ((braidBimodule m k S w).right g).le_add_one⟩⟩
  rw [← braidBimodule_eq, ← crossingWordArcs_eq_arcs]
  exact h _ (Duality.laws_of_hasDegree (crossingWordArcs_isOrientedMatching hw)
    (fun x p _ => crossingWordGrading_arc _ x p) (crossingWord_alexander hw)
    (crossingWord_hasDegree hw)).2.2

/-- A braid with one crossing has the bimodule of the crossing, up to the names of the
generators. -/
theorem isRelabelledTo_crossing (p : Bool) (i : ℕ) :
    (braidBimodule m k S [(p, i)]).IsRelabelledTo
      (if p then positiveCrossing m k S i else negativeCrossing m k S i) := by
  rw [← braidBimodule_eq]
  exact ⟨⟨fun g => g.1.1, fun X => ⟨(X, (crossingOf p m k S i).right X), rfl⟩,
    fun g => Subtype.ext (Prod.ext rfl g.2), fun _ => rfl⟩, fun _ => rfl, fun g => g.2,
    fun _ => (add_zero _).symm, fun _ => (add_zero _).symm, fun g as h =>
      (box_straight_op p g.1.1 h.1.1 g.1.2 h.1.2 g.2 h.2 as).symm⟩

/-- The bimodules of two braids with the same upward points are homotopy equivalent: there is a map
from one to the other whose cone has a null homotopy. -/
def AreEquivalent (m k : ℕ) (S : Finset ℕ) (w w' : List (Bool × ℕ)) : Prop :=
  ∃ h : upwardPoints S w' = upwardPoints S w,
    (braidBimodule m k S w).IsEquivalentAlong (arcs w) ((braidBimodule m k S w').retarget h)

/-- An equivalence of words of crossings gives one of braids. -/
theorem areEquivalent_of_crossingWord {w w' : List (Bool × ℕ)}
    (e : upwardBelow w' S = upwardBelow w S)
    (h : (crossingWord m k S w).IsEquivalentAlong (crossingWordArcs w)
      ((crossingWord m k S w').retarget e)) : AreEquivalent m k S w w' := by
  have key : ∀ {T T' T₁ T₁' : Finset ℕ} (h : T = T₁) (h' : T' = T₁') (e : T' = T) (e₁ : T₁' = T₁)
      {X : DAOperations m k T m k S} {X' : DAOperations m k T' m k S} {W},
      X.IsEquivalentAlong W (X'.retarget e) →
        (X.retarget h).IsEquivalentAlong W ((X'.retarget h').retarget e₁) := by
    intro T T' T₁ T₁' h h' e e₁ X X' W hX
    subst h h' e
    exact hX
  refine ⟨(upwardBelow_eq S w').symm.trans (e.trans (upwardBelow_eq S w)), ?_⟩
  rw [← braidBimodule_eq w, ← braidBimodule_eq w', ← crossingWordArcs_eq_arcs]
  exact key _ _ e _ h

/-- Braids with the same strands have the same upward points. -/
theorem upwardBelow_eq_of_strands {w w' : List (Bool × ℕ)} (h : ∀ t, strands w t = strands w' t) :
    upwardBelow w S = upwardBelow w' S := by
  rw [upwardBelow_eq, upwardBelow_eq, upwardPoints_eq_image, upwardPoints_eq_image, Equiv.ext h]

/-- Two opposite crossings cancel. -/
theorem areEquivalent_cancel (p : Bool) {i : ℕ} (hi : 1 ≤ i) (him : i + 1 ≤ m) :
    AreEquivalent m k S [(!p, i), (p, i)] [] := by
  obtain ⟨o, rfl⟩ : ∃ o, i = o + 1 := ⟨i - 1, by omega⟩
  obtain ⟨f, a, b, d, g, h⟩ := DDWindow.exists_isWordCertificate_cancel p _ (upAt_mem_allBits o 2 S)
  have e : upwardBelow ([] : List (Bool × ℕ)) S = upwardBelow [(!p, o + 1), (p, o + 1)] S :=
    upwardBelow_eq_of_strands fun t => by simp [strands]
  exact areEquivalent_of_crossingWord e (isEquivalentAlong_crossingWord (w := 2)
    (st := [(!p, 1), (p, 1)]) (st' := []) (by simp) (by simp) (by omega)
    (fun t _ _ => by interval_cases t <;> rfl) e h)

/-- Distant crossings commute. -/
theorem areEquivalent_commute (p q : Bool) {i j : ℕ} (hi : 1 ≤ i) (hij : i + 2 ≤ j)
    (hj : j + 1 ≤ m) : AreEquivalent m k S [(p, i), (q, j)] [(q, j), (p, i)] := by
  have e : upwardBelow [(q, j), (p, i)] S = upwardBelow [(p, i), (q, j)] S :=
    upwardBelow_eq_of_strands fun t => by
      simp only [strands, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      split_ifs <;> omega
  refine areEquivalent_of_crossingWord e (crossingWord_isEquivalentAlong_far (Or.inl hij) p q ?_ e)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  omega

/-- The braid relation. -/
theorem areEquivalent_braid {i : ℕ} (hi : 1 ≤ i) (him : i + 2 ≤ m) :
    AreEquivalent m k S [(true, i), (true, i + 1), (true, i)]
      [(true, i + 1), (true, i), (true, i + 1)] := by
  obtain ⟨o, rfl⟩ : ∃ o, i = o + 1 := ⟨i - 1, by omega⟩
  obtain ⟨f, a, b, d, g, h⟩ := DDWindow.exists_isWordCertificate_braid _ (upAt_mem_allBits o 3 S)
  have e : upwardBelow [(true, o + 2), (true, o + 1), (true, o + 2)] S =
      upwardBelow [(true, o + 1), (true, o + 2), (true, o + 1)] S :=
    upwardBelow_eq_of_strands fun t => by
      have h1 := Equiv.swap_mul_swap_mul_swap (x := o + 1) (y := o + 2) (z := o + 3) (by simp)
        (by simp)
      have h2 := Equiv.swap_mul_swap_mul_swap (x := o + 3) (y := o + 2) (z := o + 1) (by simp)
        (by simp)
      rw [Equiv.swap_comm (o + 2) (o + 1), Equiv.swap_comm (o + 3) (o + 2),
        Equiv.swap_comm (o + 1) (o + 3), ← h1, mul_assoc, mul_assoc] at h2
      simp only [strands, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact congrArg (fun π : Equiv.Perm ℕ => π t) h2.symm
  exact areEquivalent_of_crossingWord e (isEquivalentAlong_crossingWord (w := 3)
    (st := [(true, 1), (true, 2), (true, 1)]) (st' := [(true, 2), (true, 1), (true, 2)])
    (by simp) (by simp) (by omega) (fun t _ _ => by interval_cases t <;> rfl) e h)

end Published2.DABimodule.BraidSanity
