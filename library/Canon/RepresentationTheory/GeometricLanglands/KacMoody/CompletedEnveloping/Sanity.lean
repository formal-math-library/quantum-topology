import Canon.RepresentationTheory.GeometricLanglands.KacMoody.CompletedEnveloping

/-!
# Tests for completed enveloping algebras

The completed enveloping algebra is the limit of the quotients of `U(L)/(1 - 1)` by the left ideals
`J_n`: a compatible sequence of classes comes from exactly one element, and each element has classes.
If one of the subspaces is zero, nothing is completed, and if all are the whole Lie algebra, nothing is
left.
-/

namespace ComplementaryLemmas.LieFiltration

open Filter Topology UniformSpace

universe u v

variable {k : Type u} [Field k] {L : Type v} [LieRing L] [LieAlgebra k L] (F : LieFiltration k L)
  (one : LieAlgebra.center k L)

/-- The elements of the completion whose class modulo `J_n` is zero. -/
noncomputable def completedIdeal (n : ℕ) : AddSubgroup (F.CompletedEnveloping one) :=
  ((F.leftIdeal one n).toAddSubgroup.map (F.toCompleted one).toAddMonoidHom).topologicalClosure

theorem hasBasis_completedIdeal :
    (𝓝 (0 : F.CompletedEnveloping one)).HasBasis (fun _ => True) fun n => F.completedIdeal one n :=
  HasBasis.hasBasis_of_isDenseInducing (α := F.TopologicalEnveloping one)
    (F.ringSubgroupsBasis one).hasBasis_nhds_zero Completion.isDenseInducing_coe

/-- The classes modulo `J_n` of the elements of `U(L)/(1 - 1)` are as before. -/
theorem toCompleted_mem_completedIdeal_iff (n : ℕ) (u : NormalizedEnvelopingAlgebra k one) :
    F.toCompleted one u ∈ F.completedIdeal one n ↔ u ∈ F.leftIdeal one n := by
  let J : OpenAddSubgroup (F.TopologicalEnveloping one) := (F.ringSubgroupsBasis one).openAddSubgroup n
  have h := (Completion.isUniformInducing_coe
    (F.TopologicalEnveloping one)).isInducing.closure_eq_preimage_closure_image J
  rw [J.isClosed.closure_eq] at h
  exact (Set.ext_iff.1 h u).symm

/-- Each element of the completion has a class modulo each `J_n`. -/
theorem exists_sub_mem_completedIdeal (x : F.CompletedEnveloping one) (n : ℕ) :
    ∃ u, x - F.toCompleted one u ∈ F.completedIdeal one n := by
  have h := (F.hasBasis_completedIdeal one).mem_of_mem (i := n) trivial
  have h' : Tendsto (fun y => x - y) (𝓝 x) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := x)).sub (tendsto_id (x := 𝓝 x))
  obtain ⟨u, hu⟩ :=
    (Completion.denseRange_coe (α := F.TopologicalEnveloping one)).mem_nhds (h' h)
  exact ⟨u, hu⟩

/-- A compatible sequence of classes comes from exactly one element. -/
theorem existsUnique_of_sub_mem (u : ℕ → NormalizedEnvelopingAlgebra k one)
    (hu : ∀ n, u (n + 1) - u n ∈ F.leftIdeal one n) :
    ∃! x, ∀ n, x - F.toCompleted one (u n) ∈ F.completedIdeal one n := by
  have hm (n m : ℕ) (h : n ≤ m) : F.toCompleted one (u m) - F.toCompleted one (u n) ∈
      F.completedIdeal one n := by
    rw [← map_sub, toCompleted_mem_completedIdeal_iff]
    induction m, h using Nat.le_induction with
    | base => rw [sub_self]; exact zero_mem _
    | succ m h ih =>
      rw [← sub_add_sub_cancel]
      exact add_mem (F.leftIdeal_antitone one h (hu m)) ih
  have hc : CauchySeq fun n => F.toCompleted one (u n) := by
    rw [(F.hasBasis_completedIdeal one).uniformity_of_nhds_zero.cauchySeq_iff]
    refine fun n _ => ⟨n, fun i hi j hj => ?_⟩
    have := sub_mem (hm n j hj) (hm n i hi)
    rwa [sub_sub_sub_cancel_right] at this
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  have hxu (n : ℕ) : x - F.toCompleted one (u n) ∈ F.completedIdeal one n :=
    (AddSubgroup.isClosed_topologicalClosure _).mem_of_tendsto (hx.sub_const _)
      (eventually_atTop.2 ⟨n, hm n⟩)
  refine ⟨x, hxu, fun y hy => ?_⟩
  by_contra hne
  obtain ⟨n, -, hn⟩ := (F.hasBasis_completedIdeal one).mem_iff.1
    (isOpen_ne.mem_nhds (sub_ne_zero.2 hne).symm)
  refine hn ?_ rfl
  rw [← sub_sub_sub_cancel_right y x (F.toCompleted one (u n))]
  exact sub_mem (hy n) (hxu n)

/-- An element of the completion is determined by its classes modulo the `J_n`. -/
theorem eq_zero_of_mem_completedIdeal {x : F.CompletedEnveloping one}
    (h : ∀ n, x ∈ F.completedIdeal one n) : x = 0 :=
  (F.existsUnique_of_sub_mem one 0 fun _ => by simp).unique (fun n => by simpa using h n) fun _ => by simp

/-- If one of the subspaces is zero, nothing is completed. -/
theorem bijective_toCompleted {n : ℕ} (hn : F.space n = ⊥) : Function.Bijective (F.toCompleted one) := by
  have hJ : F.leftIdeal one n = ⊥ := by simp [leftIdeal, hn]
  refine ⟨(injective_iff_map_eq_zero _).2 fun u hu => ?_, fun x => ?_⟩
  · have h := (F.toCompleted_mem_completedIdeal_iff one n u).1 (hu ▸ zero_mem _)
    rwa [hJ] at h
  · obtain ⟨u, hu⟩ := F.exists_sub_mem_completedIdeal one x n
    rw [completedIdeal, hJ, Submodule.bot_toAddSubgroup, AddSubgroup.map_bot] at hu
    change _ ∈ closure {0} at hu
    rw [closure_singleton] at hu
    exact ⟨u, (sub_eq_zero.1 hu).symm⟩

/-- If all subspaces are the whole Lie algebra, nothing is left. -/
theorem subsingleton_completedEnveloping (h : ∀ n, F.space n = ⊤) :
    Subsingleton (F.CompletedEnveloping one) := by
  have hJ (n : ℕ) : F.leftIdeal one n = ⊤ := (Ideal.eq_top_iff_one _).2 <|
    Ideal.subset_span ⟨one.1, h n ▸ trivial, (RingQuot.mkAlgHom_rel k ⟨rfl, rfl⟩).trans (map_one _)⟩
  refine subsingleton_of_forall_eq 0 fun x => F.eq_zero_of_mem_completedIdeal one fun n => ?_
  obtain ⟨u, hu⟩ := F.exists_sub_mem_completedIdeal one x n
  have := add_mem hu ((F.toCompleted_mem_completedIdeal_iff one n u).2 (hJ n ▸ trivial))
  rwa [sub_add_cancel] at this

end ComplementaryLemmas.LieFiltration
