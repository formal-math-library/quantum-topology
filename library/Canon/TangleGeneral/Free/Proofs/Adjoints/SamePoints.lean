import Canon.TangleGeneral.Free.Proofs.Adjoints.Squeeze
import Canon.TangleGeneral.Free.Proofs.Adjoints.UpperChange

/-!
# Members made the same at related times

A member on wide bands is pulled back along squeezes of its times, one direction after the other
and at last in the free directions.  The squeezes are changes of the upper times, so each step
stays in the component, and the member reached has the same points at related times.

## Main results

* `TangleGeneral.Free.exists_squeezedMember`: a squeeze at full strength.
* `TangleGeneral.Free.exists_hasSamePoints`: **members with the same points at related times.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord Canon.Bordism Filter
open TangleGeneral.Continuous TangleGeneral.Excision
open TangleGeneral.Labels (PathSpace labelModel)
open scoped unitInterval ContDiff Topology
attribute [local instance] Canon.TopologicalSimplex.uniqueZero

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Free

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {K : Fin (k + n) → ℕ} {μ : TangMember π K} {q : ℝ} {m : Fin (k + n)} {a b : ℝ → ℝ} {C : Set ℝ}

/-- A member on wide bands is joined to its pullback along a squeeze at full strength. -/
theorem exists_squeezedMember (hμ : IsMember μ) (hI : IsWideMember q μ) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hw : ∀ x, 0 ≤ a x ∧ 0 ≤ b x ∧ a x + b x ≤ 1) (hC : IsClosed C)
    (hzero : ∀ x ∉ C, a x = 0 ∧ b x = 0)
    (hsurj : ∀ (t : Fin (k + n) → ℝ) (u : ℝ), (∀ i, t i ∈ Ioo (0 : ℝ) 1) → t m ∈ C →
      u ∈ Icc (0 : ℝ) 1 → ((0 : ℕ → ℝ), squeezeTime m a b u t) ∈ μ.base.union →
        SurjectsOntoTimesFrom (Submodule.span ℝ
          (tangentConeAt ℝ μ.base.union ((0 : ℕ → ℝ), squeezeTime m a b u t))) m) :
    ∃ τ, ∃ hτ : IsMember τ, SSet.π₀.mk (vertex τ hτ) = SSet.π₀.mk (vertex μ hμ) ∧
      IsWideMember q τ ∧ ∀ (x : ℕ → ℝ) t, (x, t) ∈ τ.base.union ↔
        (∀ i, t i ∈ Ioo (0 : ℝ) 1) ∧ (x, squeezeTime m a b 1 t) ∈ μ.base.union := by
  obtain ⟨τ, hτ, h, hlo, hhi, hmem⟩ := exists_isMember_changed hμ (constGrid hμ)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (isUpperChange_squeezeTime hμ hI ha hb hw hC hzero hsurj)
    fun t ↦ by simp [squeezeTime_zero]
  refine ⟨τ, hτ, h, ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩, fun x t ↦ ?_⟩
  · exact hlo ▸ hI.lo_zero i
  · exact hhi ▸ hI.hi_last i
  · exact hhi ▸ hI.le_hi_zero i
  · exact hlo ▸ hI.lo_last_le i
  rw [hmem, hI.mem_timesInside_iff, Set.Icc.coe_one]

/-- By squeezes in the directions below `m` a member is joined to one which has the same points at
the times related at the step `m`. -/
theorem exists_hasSamePoints_step {p : ℝ} (hp : 1 / 8 ≤ p) (hpq : p < q) (hq : q ≤ 1 / 2)
    (hμ : IsMember μ) (hI : IsWideMember q μ) (m : ℕ) (hm : m ≤ k + n) :
    ∃ τ, ∃ hτ : IsMember τ, SSet.π₀.mk (vertex τ hτ) = SSet.π₀.mk (vertex μ hμ) ∧
      IsWideMember q τ ∧ HasSamePoints (StepRel p m (k + n)) τ := by
  induction m with
  | zero => exact ⟨μ, hμ, rfl, hI, fun x t u h ht ↦ h.eq_of_zero le_rfl ▸ ht⟩
  | succ m ih =>
    obtain ⟨τ, hτ, h, hIτ, hsame⟩ := ih (Nat.le_of_succ_le hm)
    let i : Fin (k + n) := ⟨m, hm⟩
    have hw := bandWeight_spec hpq hq
    obtain ⟨τ', hτ', h', hI', hmem⟩ := exists_squeezedMember (m := i) (a := bandWeight p q)
      (b := fun x ↦ bandWeight p q (1 - x)) (C := {x | x ≤ q ∨ 1 - q ≤ x}) hτ hIτ
      (contDiff_bandWeight p q)
      ((contDiff_bandWeight p q).comp (contDiff_const.sub contDiff_id))
      (fun x ↦ ⟨(hw x).1, (hw x).2.1, (hw x).2.2.1⟩)
      ((isClosed_le continuous_id continuous_const).union
        (isClosed_le continuous_const continuous_id))
      (fun x hx ↦ ⟨not_not.1 fun h ↦ hx (Or.inl ((hw x).2.2.2.1 h).1.le),
        not_not.1 fun h ↦ hx (Or.inr ((hw x).2.2.2.2 h).1.le)⟩)
      fun t u ht hC hu hx ↦ by
        obtain ⟨j, hj⟩ := hIτ.exists_mem_Icc (i := i) (hIτ.mem_timesInside_iff.1
          (Labels.union_subset_timesInside hτ.isMemberFamily default hx) i) <| by
          show squeezeTime i (bandWeight p q) (fun x ↦ bandWeight p q (1 - x)) u t i ≤ q ∨
            1 - q ≤ squeezeTime i (bandWeight p q) (fun x ↦ bandWeight p q (1 - x)) u t i
          by_cases h : bandWeight p q (t i) = 0 ∧ bandWeight p q (1 - t i) = 0
          · rw [squeezeTime_of_weights_zero h.1 h.2]
            exact hC
          · exact (sameBand_squeezeTime (by linarith) hu (hw _).1 (hw _).2.1 (hw _).2.2.1
              (fun h ↦ ⟨((hw _).2.2.2.1 h).1.le, ((hw _).2.2.2.1 h).2⟩)
              (fun h ↦ ((hw _).2.2.2.2 h).1.le) (not_and_or.1 h)).imp (·.2) (·.2)
        exact surjectsOntoTimesFrom_of_mem_Icc hτ hx hj
    refine ⟨τ', hτ', h'.trans h, hI', fun x t u hR ht ↦ ?_⟩
    exact (hmem x u).2 ⟨fun j ↦ (hR.1 j).2,
      hsame x _ _ (hR.squeezeTime_band (m := i) le_rfl hpq hq) ((hmem x t).1 ht).2⟩

/-- **The same points at related times.**  With the free directions collapsed at last, a member on
wide bands is joined to one which has the same points at times related at level `L`. -/
theorem exists_hasSamePoints {p : ℝ} (hp : 1 / 8 ≤ p) (hpq : p < q) (hq : q ≤ 1 / 2) (L : ℕ)
    (hL : ∀ i : Fin (k + n), L ≤ (i : ℕ) → K i = 0) (hμ : IsMember μ) (hI : IsWideMember q μ) :
    ∃ τ, ∃ hτ : IsMember τ, SSet.π₀.mk (vertex τ hτ) = SSet.π₀.mk (vertex μ hμ) ∧
      IsWideMember q τ ∧ HasSamePoints (StepRel p L L) τ := by
  rcases lt_or_ge L (k + n) with hLn | hnL
  · obtain ⟨τ, hτ, h, hIτ, hsame⟩ := exists_hasSamePoints_step hp hpq hq hμ hI L hLn.le
    let i : Fin (k + n) := ⟨L, hLn⟩
    obtain ⟨τ', hτ', h', hI', hmem⟩ := exists_squeezedMember (m := i) (a := 1) (b := 0)
      (C := univ) hτ hIτ contDiff_const contDiff_const (fun _ ↦ by simp) isClosed_univ
      (fun x hx ↦ (hx trivial).elim) fun t u ht _ hu hx ↦
        surjectsOntoTimesFrom_of_mem_Icc hτ hx (hIτ.mem_Icc_of_eq_zero (hL i le_rfl)
          (squeezeTime_mem_Ioo hu (by simp) (by simp) (by simp) ht i))
    refine ⟨τ', hτ', h'.trans h, hI', fun x t u hR ht ↦ ?_⟩
    exact (hmem x u).2 ⟨fun j ↦ (hR.1 j).2,
      hsame x _ _ (StepRel.squeezeTime_collapse (L := i) hR) ((hmem x t).1 ht).2⟩
  · obtain ⟨τ, hτ, h, hIτ, hsame⟩ := exists_hasSamePoints_step hp hpq hq hμ hI (k + n) le_rfl
    exact ⟨τ, hτ, h, hIτ, fun x t u hR ht ↦ hsame x t u (hR.of_le hnL) ht⟩

end TangleGeneral.Free
