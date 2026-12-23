import Canon.Topology.Knot.Kontsevich.ConfigurationSpace

noncomputable section

namespace QT.Witnesses.Topology.Knot.Kontsevich.ConfigurationSpace

/-- The empty vacuum diagram. -/
def emptyVacuumDiagram : JacobiDiagram (TangleSkeleton.twist 0) Empty where
  ends := ∅
  pair := id
  pair_pair _ := rfl
  pair_eq_self _ := by simp
  inner_mem _ _ _ h := by simp at h

theorem degree_emptyVacuumDiagram : emptyVacuumDiagram.degree = 0 := by
  simp [JacobiDiagram.degree, emptyVacuumDiagram]

/-- `[∅] ∈ Â(∅;ℝ)`: the empty diagram in degree `0`, zero in every other degree. -/
def vacuumUnit : JacobiSpace.Completion ℝ (TangleSkeleton.twist 0) Empty := fun d =>
  if h : d = 0 then
    ⟨Submodule.Quotient.mk (.single emptyVacuumDiagram 1), Submodule.subset_span
      ⟨emptyVacuumDiagram, by rw [h]; exact degree_emptyVacuumDiagram, rfl⟩⟩
  else 0

/-- A degree-`0` vacuum diagram has no half-edges: a trivalent vertex cannot pair its three slots
among themselves, so it meets a second vertex, and `6` trivalent slots have degree `1`. -/
theorem ends_eq_empty_of_degree_eq_zero (D : JacobiDiagram (TangleSkeleton.twist 0) Empty)
    (hD : D.degree = 0) : D.ends = ∅ := by
  have hpair : ∀ e ∈ D.ends, D.pair e ∈ D.ends := fun e he => by
    by_contra h
    have h' := (D.pair_eq_self _).2 h
    rw [D.pair_pair] at h'
    exact (D.pair_eq_self e).1 h'.symm he
  have hin : ∀ e : JacobiDiagram.HalfEdge (TangleSkeleton.twist 0) Empty,
      ∃ v k, e = .inner v k := by
    rintro (⟨v, k⟩ | ⟨y, _⟩ | ⟨j, _⟩)
    · exact ⟨v, k, rfl⟩
    · exact y.elim
    · rcases j with j | j <;> exact j.elim0
  by_contra hne
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 hne
  obtain ⟨v, k, rfl⟩ := hin e
  unfold JacobiDiagram.degree at hD
  by_cases hw : ∃ k' w k'', D.pair (.inner v k') = .inner w k'' ∧ w ≠ v
  · obtain ⟨k', w, k'', hp, hwv⟩ := hw
    have hw' : JacobiDiagram.HalfEdge.inner w k'' ∈ D.ends :=
      hp ▸ hpair _ (D.inner_mem v k k' he)
    have hsub : ({.inner v 0, .inner v 1, .inner v 2, .inner w 0, .inner w 1, .inner w 2} :
        Finset (JacobiDiagram.HalfEdge (TangleSkeleton.twist 0) Empty)) ⊆
        D.ends.filter (·.isInner) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact Finset.mem_filter.2 ⟨D.inner_mem v k _ he, rfl⟩
        | exact Finset.mem_filter.2 ⟨D.inner_mem w k'' _ hw', rfl⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hwv.symm]),
      Finset.card_insert_of_notMem (by simp [hwv.symm]),
      Finset.card_insert_of_notMem (by simp [hwv.symm]),
      Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_singleton] at hcard
    omega
  · push Not at hw
    have hσ : ∀ k', ∃ k'', D.pair (.inner v k') = .inner v k'' := fun k' => by
      obtain ⟨w, k'', hp⟩ := hin (D.pair (.inner v k'))
      exact ⟨k'', hp.trans (by rw [hw k' w k'' hp])⟩
    choose σ hσ using hσ
    have h3 : ¬ ∃ σ : Fin 3 → Fin 3, ∀ k, σ (σ k) = k ∧ σ k ≠ k := by decide
    refine h3 ⟨σ, fun k' => ⟨?_, fun h => ?_⟩⟩
    · have h := D.pair_pair (.inner v k')
      rw [hσ, hσ] at h
      exact (JacobiDiagram.HalfEdge.inner.inj h).2
    · have h' := hσ k'
      rw [h] at h'
      exact (D.pair_eq_self _).1 h' (D.inner_mem v k k' he)

/-- The only degree-`0` vacuum diagram is the empty one. -/
theorem eq_emptyVacuumDiagram_of_degree_eq_zero (D : JacobiDiagram (TangleSkeleton.twist 0) Empty)
    (hD : D.degree = 0) : D = emptyVacuumDiagram := by
  have h := ends_eq_empty_of_degree_eq_zero D hD
  ext1
  · exact h
  · funext e
    exact (D.pair_eq_self e).2 (by simp [h])

/-- The class `[∅] ∈ A(∅;ℝ)` of the empty vacuum diagram. -/
def emptyVacuumClass : JacobiSpace ℝ (TangleSkeleton.twist 0) Empty :=
  Submodule.Quotient.mk (.single emptyVacuumDiagram 1)

/-- `A_0(∅;ℝ)` is spanned by `[∅]`. -/
theorem exists_smul_eq_of_mem_gradedPart_zero {x : JacobiSpace ℝ (TangleSkeleton.twist 0) Empty}
    (hx : x ∈ JacobiSpace.gradedPart ℝ (.twist 0) Empty 0) : ∃ c : ℝ, c • emptyVacuumClass = x := by
  refine Submodule.mem_span_singleton.1 (Submodule.span_le.2 ?_ hx)
  rintro _ ⟨D, hD, rfl⟩
  rw [eq_emptyVacuumDiagram_of_degree_eq_zero D hD]
  exact Submodule.subset_span rfl

/-- `[∅]` lies in every `A_k(∅;ℝ)`, `k : Fin 1`. -/
theorem emptyVacuumClass_mem (k : Fin 1) :
    emptyVacuumClass ∈ JacobiSpace.gradedPart ℝ (.twist 0) Empty k := by
  rw [Fin.val_eq_zero k]
  exact Submodule.subset_span ⟨emptyVacuumDiagram, degree_emptyVacuumDiagram, rfl⟩

end QT.Witnesses.Topology.Knot.Kontsevich.ConfigurationSpace