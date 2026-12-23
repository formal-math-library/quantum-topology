import Canon.Cluster.SemifieldSeed.Sanity
import Canon.Published.Cluster.MutationPath
import Canon.Published2.Cluster.SeedRun

/-!
# Tests for sequences of seed mutations

The seeds that some sequence of mutations reaches are the reachable ones, and the reversed sequence
leads back. In type `A₂` five mutations exchange the two cluster variables. In type `A₃` the order
of two mutations matters.
-/

namespace Published.Cluster.MutationPathSanity

open _root_.Cluster _root_.Cluster.SemifieldSeedTest ClusterAlgebra

section General

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The empty sequence leads from a seed to itself alone. -/
theorem isMutationPath_nil (S S' : SemifieldSeed P F ι) : IsMutationPath S [] S' ↔ S' = S :=
  Iff.rfl

/-- The first label of a sequence is the first one at which the seed is mutated. -/
theorem isMutationPath_cons (S S' : SemifieldSeed P F ι) (k : ι) (ks : List ι) :
    IsMutationPath S (k :: ks) S' ↔ IsMutationPath (S.mutate k) ks S' :=
  Iff.rfl

/-- Two sequences can be joined. -/
theorem isMutationPath_append (S S' : SemifieldSeed P F ι) (ks ls : List ι) :
    IsMutationPath S (ks ++ ls) S' ↔ ∃ T, IsMutationPath S ks T ∧ IsMutationPath T ls S' := by
  simp [IsMutationPath, List.foldl_append]

/-- A seed is reachable exactly when some sequence of mutations leads to it. -/
theorem reachable_iff_exists_isMutationPath (S S' : SemifieldSeed P F ι) :
    S.Reachable S' ↔ ∃ ks, IsMutationPath S ks S' := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | tail _ hk ih =>
      obtain ⟨k, rfl⟩ := hk
      obtain ⟨ks, hks⟩ := ih
      exact ⟨ks ++ [k], (isMutationPath_append _ _ _ _).2 ⟨_, hks, rfl⟩⟩
  · rintro ⟨ks, hks⟩
    induction ks generalizing S with
    | nil => exact hks ▸ .refl
    | cons k ks ih => exact .head ⟨k, rfl⟩ (ih _ hks)

/-- The reversed sequence leads back. -/
theorem IsMutationPath.reverse {S S' : SemifieldSeed P F ι} {ks : List ι}
    (h : IsMutationPath S ks S') : IsMutationPath S' ks.reverse S := by
  induction ks generalizing S with
  | nil => exact h.symm
  | cons k ks ih =>
    rw [List.reverse_cons, isMutationPath_append]
    exact ⟨_, ih h, (mutate_mutate S k).symm⟩

end General

/-- Without coefficients, and with numbers as labels, the sequences of mutations are those of pairs
of a family and a matrix, `Published2.SeedRun.mutateAlong`. -/
theorem mutateAlong_of_isMutationPath {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ Trivial) F]
    {m : ℕ} {S S' : SemifieldSeed Trivial F (Fin m)} {ks : List (Fin m)}
    (h : IsMutationPath S ks S') :
    Published2.SeedRun.mutateAlong (ex := Finset.univ) (ks.map fun k => ⟨k, Finset.mem_univ k⟩)
        (S.x, S.B.submatrix id Subtype.val) = (S'.x, S'.B.submatrix id Subtype.val) := by
  induction ks generalizing S with
  | nil => rw [(h : S' = S)]; rfl
  | cons k ks ih =>
    have h1 : ∀ p : Trivial, (SemifieldSeed.coeff p : F) = 1 :=
      fun p => by rw [Subsingleton.elim p 1, map_one]
    have h2 : SkewSymmetrizableSeed.mutationAt (ex := Finset.univ) ⟨k, Finset.mem_univ k⟩ S.x
          (S.B.submatrix id Subtype.val) =
        ((S.mutate k).x, (S.mutate k).B.submatrix id Subtype.val) := by
      refine Prod.ext ?_ ?_
      · simp [SkewSymmetrizableSeed.mutationAt, SemifieldSeed.mutate,
          SemifieldSeed.exchangeVariable, h1]
      · ext i j
        simp [SkewSymmetrizableSeed.mutationAt, SemifieldSeed.mutate, matrixMutation,
          Subtype.ext_iff]
    rw [← ih h, ← h2]
    rfl

/-- One exchange relation in type `A₂`: the new variable is the next one of the pentagon. -/
theorem mutate_x_eq_pentagonVar
    (T : SemifieldSeed Trivial (AmbientField Trivial (Fin 2)) (Fin 2)) {k l : Fin 2} (hkl : l ≠ k)
    (hB : T.B = !![0, 1; -1, 0] ∨ T.B = !![0, -1; 1, 0]) {m : Fin 5} (hk : T.x k = pentagonVar m)
    (hl : T.x l = pentagonVar (m + 1)) : (T.mutate k).x k = pentagonVar (m + 2) := by
  have h1 : ∀ p : Trivial, (SemifieldSeed.coeff p : AmbientField Trivial (Fin 2)) = 1 :=
    fun p => by rw [Subsingleton.elim p 1, map_one]
  have h : (T.mutate k).x k = (T.x l + 1) / T.x k := by
    simp only [SemifieldSeed.mutate, Function.update_self, SemifieldSeed.exchangeVariable, h1,
      one_mul]
    rcases hB with hB | hB <;> fin_cases k <;> fin_cases l <;>
      simp_all [Fin.prod_univ_two, add_comm]
  rw [h, hk, hl, pentagonVar_add_two]

/-- In type `A₂` five mutations exchange the two cluster variables. -/
theorem pentagon_isMutationPath
    (S' : SemifieldSeed Trivial (AmbientField Trivial (Fin 2)) (Fin 2))
    (h : IsMutationPath (rankTwoSeed 1 1 one_pos one_pos) [0, 1, 0, 1, 0] S') :
    S'.x = ![AmbientField.var 1, AmbientField.var 0] ∧ S'.B = !![0, -1; 1, 0] := by
  have step : ∀ (T : SemifieldSeed Trivial (AmbientField Trivial (Fin 2)) (Fin 2)) (k l : Fin 2),
      l ≠ k → ∀ m : Fin 5, (T.B = !![0, 1; -1, 0] ∨ T.B = !![0, -1; 1, 0]) ∧
        T.x k = pentagonVar m ∧ T.x l = pentagonVar (m + 1) →
      ((T.mutate k).B = -T.B ∧ ((T.mutate k).B = !![0, 1; -1, 0] ∨
        (T.mutate k).B = !![0, -1; 1, 0])) ∧
        (T.mutate k).x l = pentagonVar (m + 1) ∧ (T.mutate k).x k = pentagonVar (m + 1 + 1) := by
    rintro T k l hkl m ⟨hB, hk, hl⟩
    refine ⟨?_, (mutate_x_of_ne T hkl).trans hl, ?_⟩
    · rcases hB with hB | hB <;> fin_cases k <;> simp only [SemifieldSeed.mutate, hB] <;> decide
    · rw [mutate_x_eq_pentagonVar T hkl hB hk hl, add_assoc]
      rfl
  obtain ⟨⟨e1, b1⟩, x1⟩ := step (rankTwoSeed 1 1 one_pos one_pos) 0 1 (by decide) 0
    ⟨.inl rfl, rfl, rfl⟩
  obtain ⟨⟨e2, b2⟩, x2⟩ := step _ 1 0 (by decide) _ ⟨b1, x1⟩
  obtain ⟨⟨e3, b3⟩, x3⟩ := step _ 0 1 (by decide) _ ⟨b2, x2⟩
  obtain ⟨⟨e4, b4⟩, x4⟩ := step _ 1 0 (by decide) _ ⟨b3, x3⟩
  obtain ⟨⟨e5, b5⟩, x5⟩ := step _ 0 1 (by decide) _ ⟨b4, x4⟩
  obtain rfl := h
  constructor
  · funext i
    fin_cases i
    · exact x5.2
    · exact x5.1
  · change SemifieldSeed.B (SemifieldSeed.mutate _ 0) = _
    rw [e5, e4, e3, e2, e1]
    change - - - - -(!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) = _
    decide

/-- A seed of type `A₃`. -/
noncomputable def seedAThree :
    SemifieldSeed Trivial (AmbientField Trivial (Fin 3)) (Fin 3) :=
  initialSeed (fun _ => 1) !![0, 1, 0; -1, 0, 1; 0, -1, 0]
    ⟨fun _ => 1, fun _ => one_pos, by decide⟩

/-- The mutations are made in the order of the sequence. -/
theorem isMutationPath_seedAThree :
    IsMutationPath seedAThree [0, 1] ((seedAThree.mutate 0).mutate 1) := rfl

/-- In type `A₃` the order of two mutations matters. -/
theorem not_isMutationPath_swap :
    ¬ IsMutationPath seedAThree [0, 1] ((seedAThree.mutate 1).mutate 0) := by
  intro h
  have h1 := congrArg SemifieldSeed.B h
  revert h1
  change ¬ matrixMutation id (matrixMutation id
      (!![0, 1, 0; -1, 0, 1; 0, -1, 0] : Matrix (Fin 3) (Fin 3) ℤ) 1) 0 =
    matrixMutation id (matrixMutation id !![0, 1, 0; -1, 0, 1; 0, -1, 0] 0) 1
  decide

end Published.Cluster.MutationPathSanity
