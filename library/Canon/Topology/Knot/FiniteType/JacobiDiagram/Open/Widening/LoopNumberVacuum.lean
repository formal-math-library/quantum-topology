import Canon.Topology.Knot.FiniteType.JacobiDiagram.Open


namespace JacobiDiagram.OpenWidening.LoopNumberVacuum

open JacobiDiagram

theorem reach_subset {D : JacobiDiagram (.twist 0) Unit} {e₀ b : HalfEdge (.twist 0) Unit}
    (h₀ : e₀ ∈ D.ends) (h : Relation.ReflTransGen D.Adj e₀ b) : b ∈ D.ends := by
  induction h with
  | refl => exact h₀
  | tail _ hab ih =>
    rcases hab with rfl | ⟨v, k, k', rfl, rfl⟩
    · by_contra hn
      exact (D.pair_eq_self _).1 (by rw [← (D.pair_eq_self _).2 hn, D.pair_pair]) ih
    · exact D.inner_mem v k k' ih

theorem components_eq {D : JacobiDiagram (.twist 0) Unit} {e₀ : HalfEdge (.twist 0) Unit}
    (h₀ : e₀ ∈ D.ends) (hc : ∀ e ∈ D.ends,
      Relation.ReflTransGen D.Adj e e₀ ∧ Relation.ReflTransGen D.Adj e₀ e) :
    D.components = {{b | Relation.ReflTransGen D.Adj e₀ b}} := by
  ext S
  simp only [components, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact Set.ext fun b => ⟨fun hb => (hc e he).2.trans hb, fun hb => (hc e he).1.trans hb⟩
  · rintro rfl; exact ⟨e₀, h₀, rfl⟩

def theta : JacobiDiagram (.twist 0) Unit where
  ends := {.inner 0 0, .inner 0 1, .inner 0 2, .inner 1 0, .inner 1 1, .inner 1 2}
  pair
    | .inner 0 k => .inner 1 k
    | .inner 1 k => .inner 0 k
    | e => e
  pair_pair := by rintro (⟨_ | _ | v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) <;> rfl
  pair_eq_self := by
    rintro (⟨_ | _ | v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩)
    · fin_cases k <;> decide
    · fin_cases k <;> decide
    · simp only [Finset.mem_insert, Finset.mem_singleton, HalfEdge.inner.injEq, true_iff]
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
        not_false_eq_true]
    · exact j.elim Fin.elim0 Fin.elim0
  inner_mem v k k' h := by
    simp only [Finset.mem_insert, HalfEdge.inner.injEq, Finset.mem_singleton] at h
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      fin_cases k' <;> decide

theorem theta_reach : ∀ e ∈ theta.ends, Relation.ReflTransGen theta.Adj e (.inner 0 0) ∧
    Relation.ReflTransGen theta.Adj (.inner 0 0) e := by
  intro e he
  simp only [theta, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.refl, .refl⟩
  · exact ⟨.single (Or.inr ⟨0, 1, 0, rfl, rfl⟩), .single (Or.inr ⟨0, 0, 1, rfl, rfl⟩)⟩
  · exact ⟨.single (Or.inr ⟨0, 2, 0, rfl, rfl⟩), .single (Or.inr ⟨0, 0, 2, rfl, rfl⟩)⟩
  · exact ⟨.single (Or.inl rfl), .single (Or.inl rfl)⟩
  · exact ⟨Relation.ReflTransGen.tail (b := .inner 0 1) (.single (Or.inl rfl))
        (Or.inr ⟨0, 1, 0, rfl, rfl⟩),
      Relation.ReflTransGen.tail (b := .inner 0 1) (.single (Or.inr ⟨0, 0, 1, rfl, rfl⟩))
        (Or.inl rfl)⟩
  · exact ⟨Relation.ReflTransGen.tail (b := .inner 0 2) (.single (Or.inl rfl))
        (Or.inr ⟨0, 2, 0, rfl, rfl⟩),
      Relation.ReflTransGen.tail (b := .inner 0 2) (.single (Or.inr ⟨0, 0, 2, rfl, rfl⟩))
        (Or.inl rfl)⟩

theorem theta_loopNumber : theta.loopNumber = 2 := by
  rw [loopNumber, components_eq (by decide) theta_reach, Set.ncard_singleton]; decide

theorem theta_not_open : theta.legs = ∅ ∧ ¬ theta.IsBoundaryConnected := by
  refine ⟨by decide, fun h => ?_⟩
  have hp : ∀ a : HalfEdge (.twist 0) Unit, a.isInner = true → (theta.pair a).isInner = true := by
    rintro (⟨_ | _ | v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) ha
    · rfl
    · rfl
    · rfl
    · exact absurd ha Bool.false_ne_true
    · exact j.elim Fin.elim0 Fin.elim0
  obtain ⟨e', he', hr⟩ := h (.inner 0 0) (by decide)
  have key : e'.isInner = true := by
    clear he'
    induction hr with
    | refl => rfl
    | tail _ hab ih =>
      rcases hab with rfl | ⟨v, k, k', rfl, rfl⟩
      · exact hp _ ih
      · rfl
  rw [key] at he'
  exact absurd he' (by decide)

theorem strut_mem_loopGradedPart : strut.loopNumber = 0 ∧
    RingQuot.mkAlgHom ℚ (AlgRel ℚ Unit) (FreeAlgebra.ι ℚ strut) ∈
      JacobiAlgebra.loopGradedPart ℚ Unit 1 2 0 := by
  have hr : ∀ e ∈ strut.ends, Relation.ReflTransGen strut.Adj e (.leg () 0) ∧
      Relation.ReflTransGen strut.Adj (.leg () 0) e := by
    intro e he
    simp only [strut, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact ⟨.refl, .refl⟩
    · exact ⟨.single (Or.inl rfl), .single (Or.inl rfl)⟩
  have hl : strut.loopNumber = 0 := by
    rw [loopNumber, components_eq (by decide) hr, Set.ncard_singleton]; decide
  have hbc : strut.IsBoundaryConnected := fun e he =>
    ⟨e, by simp only [strut, Finset.mem_insert, Finset.mem_singleton] at he
           rcases he with rfl | rfl <;> rfl, .refl⟩
  exact ⟨hl, Submodule.subset_span ⟨strut, ⟨hbc, by decide, by decide, hl⟩, rfl⟩⟩

end JacobiDiagram.OpenWidening.LoopNumberVacuum
