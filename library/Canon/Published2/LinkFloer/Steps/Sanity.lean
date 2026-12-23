/-
Tests for the steps between diagrams of one link.
-/
import Canon.Lemmas.Links2.LinkFloer.AdmissibleExamples
import Canon.Lemmas.Links2.LinkFloer.NewArcs
import Canon.Published2.LinkFloer.Moves.Sanity
import Canon.Published2.LinkFloer.Stabilisation.Sanity
import Canon.Published2.LinkFloer.Steps

/-!
# Tests for the steps between diagrams of one link

* Without the numbers of the basepoints, a stabilisation near a basepoint is one of the library.
* The new basepoint `w` is joined by arcs of the link to the two points into which `z i` is split,
  and to no other one.  So the basepoint that is split is determined, and labels that are constant
  along the link stay so.
* With one label only, a step is a move or a stabilisation.  A diagram leads to itself with the same
  labels only, and the label of the new pair is forced.
* The number of basepoints never becomes smaller, and every diagram leads to diagrams with as many
  basepoints as one likes.
* Admissible steps: on the torus an inadmissible diagram becomes admissible by an isotopy, and the
  reverse isotopy is no admissible step.
-/

namespace Published2.LinkFloer.StepsSanity

open Set Matrix FloerAnalysis LinkDiagram Published2.FreeStabilisation

variable {κ : Type*} {D D' : LinkDiagram} {i i' : Fin D.k} {p q r : Σ D : LinkDiagram, Fin D.k → κ}

/-! ### Stabilisations near a numbered basepoint -/

/-- Without the numbers the stabilisations near a basepoint are those of the library. -/
theorem isBasepointStabilisation_iff : IsBasepointStabilisation D D' ↔
    ∃ i σ τ, IsBasepointStabilisationAt D (D'.renumberBasepoints σ τ) i := by
  constructor
  · rintro ⟨i, P, x, y, h, h'⟩
    obtain ⟨σ, τ, h'⟩ := (MovesSanity.areDiffeomorphic_iff _ _).1 h'
    exact ⟨i, σ, τ, P, x, y, h, h'⟩
  · rintro ⟨i, σ, τ, P, x, y, h, h'⟩
    exact ⟨i, P, x, y, h, (MovesSanity.areDiffeomorphic_iff _ _).2 ⟨σ, τ, h'⟩⟩

section SplitsBasepoint

variable {P : NewPair D.toPointedDiagram} {x y : D.Surface}

/-- Property. The stabilised diagram is a stabilisation near the basepoint that is split. -/
theorem isBasepointStabilisationAt_diagram (h : SplitsBasepoint D i P x y) :
    IsBasepointStabilisationAt D h.diagram i :=
  ⟨P, x, y, h, MovesSanity.areDiffeomorphic_refl _⟩

/-- Property. If labels are constant along the link of `D`, then so are the labels of the stabilised
diagram, in which the new pair gets the label of the pair that it splits. -/
theorem label_eq_of_isJoined (h : SplitsBasepoint D i P x y) {c : Fin D.k → κ}
    (hc : ∀ a m, D.IsJoined a m → c a = c m) (a m : Fin (D.k + 1)) (hm : h.diagram.IsJoined a m) :
    vecCons (c i) c a = vecCons (c i) c m := by
  have key : ∀ m : Fin (D.k + 1), c (vecCons i id m) = vecCons (c i) c m := fun m => by
    cases m using Fin.cases <;> rfl
  cases a using Fin.cases with
  | zero =>
    rcases (h.isJoined_zero_iff m).1 hm with rfl | rfl
    exacts [rfl, rfl]
  | succ a => exact (hc _ _ (h.isJoined_of_isJoined_succ hm)).trans (key m)

end SplitsBasepoint

/-- Property. In a stabilisation near `z i` the new basepoint `w` is joined to the two points into
which `z i` is split, and to no other one. -/
theorem exists_isJoined_iff (h : IsBasepointStabilisationAt D D' i) :
    ∃ hk : D.k + 1 = D'.k, ∀ m, D'.IsJoined (Fin.cast hk 0) (Fin.cast hk m) ↔
      m = 0 ∨ m = i.succ := by
  obtain ⟨P, x, y, h, h'⟩ := h
  obtain ⟨hk, hj⟩ := MovesSanity.isJoined_iff_of_areDiffeomorphic h'
  exact ⟨hk, fun m => (hj _ _).symm.trans (h.isJoined_zero_iff m)⟩

/-- Property. The basepoint that is split is determined by the two diagrams. -/
theorem eq_of_isBasepointStabilisationAt (h : IsBasepointStabilisationAt D D' i)
    (h' : IsBasepointStabilisationAt D D' i') : i = i' := by
  obtain ⟨hk, h⟩ := exists_isJoined_iff h
  obtain ⟨_, h'⟩ := exists_isJoined_iff h'
  rcases (h' i.succ).1 ((h i.succ).2 (Or.inr rfl)) with h | h
  exacts [absurd h (Fin.succ_ne_zero i), Fin.succ_injective _ h]

/-! ### Steps -/

/-- With one label only, a step is a Heegaard move or a stabilisation near a basepoint. -/
theorem isStep_unit_iff : IsStep ⟨D, fun _ => ()⟩ ⟨D', fun _ => ()⟩ ↔
    IsMove D D' ∨ ∃ i, IsBasepointStabilisationAt D D' i := by
  constructor
  · rintro (h | ⟨i, _, h, _⟩)
    exacts [Or.inl h.1, Or.inr ⟨i, h⟩]
  · rintro (h | ⟨i, h⟩)
    · exact Or.inl ⟨h, MovesSanity.k_eq_of_isMove h, fun _ => rfl⟩
    · exact Or.inr ⟨i, (exists_isJoined_iff h).1, h, fun _ => rfl⟩

/-- Property. A step leads from a diagram to the same diagram only with the same labels. -/
theorem isStep_self_iff {c c' : Fin D.k → κ} : IsStep ⟨D, c⟩ ⟨D, c'⟩ ↔ c' = c := by
  constructor
  · rintro (⟨-, _, h⟩ | ⟨_, h, -⟩)
    exacts [funext h, absurd h (Nat.succ_ne_self _)]
  · rintro rfl
    exact Or.inl ⟨Or.inl (MovesSanity.areDiffeomorphic_refl D), rfl, fun _ => rfl⟩

/-- Property. The label of the new pair is that of the pair that it splits: no other label is
allowed. -/
theorem isStep_diagram_iff {P : NewPair D.toPointedDiagram} {x y : D.Surface}
    (h : SplitsBasepoint D i P x y) (c : Fin D.k → κ) (a : κ) :
    IsStep ⟨D, c⟩ ⟨h.diagram, (vecCons a c : Fin (D.k + 1) → κ)⟩ ↔ a = c i := by
  constructor
  · rintro (⟨-, h', -⟩ | ⟨i', _, h', hc⟩)
    · exact absurd h'.symm (Nat.succ_ne_self _)
    · rw [eq_of_isBasepointStabilisationAt (isBasepointStabilisationAt_diagram h) h']
      exact hc 0
  · rintro rfl
    exact Or.inr ⟨i, rfl, isBasepointStabilisationAt_diagram h, fun _ => rfl⟩

/-- Property. A step keeps the number of basepoints of each kind or raises it by one. -/
theorem k_eq_or_of_isStep (h : IsStep p q) : q.1.k = p.1.k ∨ q.1.k = p.1.k + 1 := by
  rcases h with ⟨-, h, -⟩ | ⟨_, h, -⟩
  exacts [Or.inl h.symm, Or.inr h.symm]

/-- Property. A step keeps the set of labels. -/
theorem range_eq_of_isStep (h : IsStep p q) : range q.2 = range p.2 := by
  rcases h with ⟨-, hk, h⟩ | ⟨i, hk, -, h⟩
  · rw [← (finCongr hk).surjective.range_comp q.2]
    exact congrArg range (funext h)
  · rw [← (finCongr hk).surjective.range_comp q.2]
    refine (congrArg range (funext h)).trans ?_
    rw [range_cons, singleton_union, insert_eq_of_mem (mem_range_self i)]

/-! ### Sequences of steps -/

/-- Property. The number of basepoints does not become smaller, and the set of labels stays. -/
theorem k_le_of_leadsTo (h : LeadsTo p q) : p.1.k ≤ q.1.k ∧ range q.2 = range p.2 := by
  induction h with
  | refl => exact ⟨le_rfl, rfl⟩
  | tail _ h ih =>
    refine ⟨ih.1.trans ?_, (range_eq_of_isStep h).trans ih.2⟩
    rcases k_eq_or_of_isStep h with h | h <;> omega

/-- Property. Sequences of steps can be put together. -/
theorem leadsTo_trans (h : LeadsTo p q) (h' : LeadsTo q r) : LeadsTo p r :=
  Relation.ReflTransGen.trans h h'

/-- Example. Every diagram leads to diagrams with as many basepoints as one likes. -/
theorem exists_leadsTo (p : Σ D : LinkDiagram, Fin D.k → κ) (i : Fin p.1.k) (n : ℕ) :
    ∃ q, LeadsTo p q ∧ q.1.k = p.1.k + n := by
  induction n with
  | zero => exact ⟨p, Relation.ReflTransGen.refl, rfl⟩
  | succ n ih =>
    obtain ⟨q, h, hk⟩ := ih
    obtain ⟨P, x, y, -, h'⟩ := StabilisationSanity.exists_splitsBasepoint q.1
      (Fin.cast hk.symm (Fin.castAdd n i))
    exact ⟨_, h.tail ((isStep_diagram_iff h' q.2 _).2 rfl), congrArg (· + 1) hk⟩

/-- Non-example. A stabilisation near a basepoint cannot be undone. -/
theorem not_leadsTo_of_splitsBasepoint {P : NewPair D.toPointedDiagram} {x y : D.Surface}
    (h : SplitsBasepoint D i P x y) (c : Fin D.k → κ) (c' : Fin (D.k + 1) → κ) :
    ¬ LeadsTo ⟨h.diagram, c'⟩ ⟨D, c⟩ := fun h' =>
  Nat.not_succ_le_self D.k (k_le_of_leadsTo h').1

/-! ### Admissible steps -/

/-- Property. Admissible steps lead from admissible diagrams to admissible diagrams. -/
theorem isAdmissible_of_reflTransGen (h : Relation.ReflTransGen IsAdmissibleStep p q)
    (hp : p.1.IsAdmissible) : q.1.IsAdmissible := by
  induction h with
  | refl => exact hp
  | tail _ h _ => exact h.2

open Moves GenusOneDiagrams in
/-- Example. On the torus an isotopy that makes two parallel circles meet is an admissible step.
The reverse isotopy is a step, but no admissible one. -/
theorem isAdmissibleStep_parallel (c : Fin 1 → κ) :
    IsAdmissibleStep ⟨parallel, c⟩ ⟨bigon, c⟩ ∧ IsStep ⟨bigon, c⟩ ⟨parallel, c⟩ ∧
      ¬ IsAdmissibleStep ⟨bigon, c⟩ ⟨parallel, c⟩ := by
  have h : IsIsotopic parallel bigon := by
    have h := (MovesSanity.isIsotopic_iff bigon parallel).2 ⟨1, 1, isIsotopic_bigon⟩
    obtain ⟨σ, τ, h⟩ := (MovesSanity.isIsotopic_iff parallel bigon).1 (h.symm _ _ _ _)
    rwa [Subsingleton.elim σ 1, Subsingleton.elim τ 1] at h
  exact ⟨⟨Or.inl ⟨Or.inr (Or.inl h), rfl, fun _ => rfl⟩, isAdmissible_bigonDiagram⟩,
    Or.inl ⟨Or.inr (Or.inl isIsotopic_bigon), rfl, fun _ => rfl⟩,
    fun h => not_isAdmissible_parallelDiagram h.2⟩

end Published2.LinkFloer.StepsSanity
