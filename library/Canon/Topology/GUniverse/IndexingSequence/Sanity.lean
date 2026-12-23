import Canon.Topology.GUniverse.IndexingSequence
import Canon.Lemmas.Topology.DiagonalGUniverse
import Canon.Lemmas.Topology.UniverseComparison
import Canon.AlgebraicTopology.Spectrum.LMS.Universe

/-!
# Tests for indexing sequences

The terms of an indexing sequence increase, every finite-dimensional subspace of the universe
lies in one of them, and the colimit topology of the universe is the colimit topology of the
sequence. Every universe has an indexing sequence, and one whose first two terms are zero. The
example is the sequence of coordinate subspaces `ℝ^n` of a diagonal universe on `ℝ^∞`; a
sequence with a term that is not invariant, not finite-dimensional, or with a nonzero initial
term, is not an indexing sequence.
-/

namespace Topology.GUniverse.IndexingSequenceSanity

open EuclideanFinsupp

variable {G : Type*} [Group G] [TopologicalSpace G]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

/-! ### Properties -/

/-- The terms of an indexing sequence increase. -/
theorem monotone (A : 𝒰.IndexingSequence) : Monotone A.toFun :=
  monotone_nat_of_le_succ A.le_succ

/-- Every vector of the universe lies in a term of an indexing sequence. -/
theorem exists_mem (A : 𝒰.IndexingSequence) (u : U) : ∃ i, u ∈ A.toFun i :=
  Set.mem_iUnion.1 (A.iUnion_eq ▸ Set.mem_univ u)

/-- The terms of an indexing sequence are cofinal among the finite-dimensional subspaces of the
universe. -/
theorem exists_le (A : 𝒰.IndexingSequence) (W : Submodule ℝ U) [FiniteDimensional ℝ W] :
    ∃ i, W ≤ A.toFun i := by
  obtain ⟨S, hS⟩ := (Submodule.fg_iff_finiteDimensional W).2 inferInstance
  choose idx hidx using exists_mem A
  refine ⟨S.sup idx, ?_⟩
  rw [← hS, Submodule.span_le]
  exact fun s hs => monotone A (Finset.le_sup hs) (hidx s)

/-- The terms of an indexing sequence span the universe. -/
theorem iSup_eq_top (A : 𝒰.IndexingSequence) : ⨆ i, A.toFun i = ⊤ :=
  eq_top_iff.2 fun u _ => by
    obtain ⟨i, hi⟩ := exists_mem A u
    exact Submodule.mem_iSup_of_mem i hi

/-- No term of an indexing sequence is the whole universe. -/
theorem toFun_ne_top (A : 𝒰.IndexingSequence) (i : ℕ) : A.toFun i ≠ ⊤ := fun h => by
  have := A.finiteDimensional i
  have hU : FiniteDimensional ℝ U :=
    Module.Finite.equiv ((LinearEquiv.ofEq _ _ h).trans Submodule.topEquiv)
  exact (Module.rank_lt_aleph0 ℝ U).ne 𝒰.rank_eq

/-- Some term of an indexing sequence is not zero. -/
theorem exists_ne_bot (A : 𝒰.IndexingSequence) : ∃ i, A.toFun i ≠ ⊥ := by
  by_contra h
  have h0 : ⨆ i, A.toFun i = ⊥ := iSup_eq_bot.2 fun i => not_not.1 fun hi => h ⟨i, hi⟩
  have h1 : A.toFun 0 = ⊤ := by rw [A.zero_eq, ← h0, iSup_eq_top]
  exact toFun_ne_top A 0 h1

/-- A nonzero vector does not lie in the initial term of an indexing sequence. -/
theorem pos_of_mem (A : 𝒰.IndexingSequence) {u : U} (hu : u ≠ 0) {i : ℕ}
    (hi : u ∈ A.toFun i) : 0 < i := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · rw [A.zero_eq] at hi
    exact (hu ((Submodule.mem_bot ℝ).1 hi)).elim
  · exact h

/-- The colimit topology of a universe is the colimit topology over the terms of an indexing
sequence. -/
theorem topology_eq_iSup (A : 𝒰.IndexingSequence) :
    𝒰.topology = ⨆ i, TopologicalSpace.coinduced (A.toFun i).subtype
      (TopologicalSpace.induced (A.toFun i).subtype UniformSpace.toTopologicalSpace) := by
  rw [𝒰.topology_eq]
  refine le_antisymm (iSup_le fun V => iSup_le fun hV => iSup_le fun _ => ?_)
    (iSup_le fun i => le_iSup_of_le (A.toFun i)
      (le_iSup_of_le (A.finiteDimensional i) (le_iSup_of_le (A.act_mem i) le_rfl)))
  have := hV
  obtain ⟨i, hi⟩ := exists_le A V
  refine le_trans ?_ (le_iSup _ i)
  have hcont : Continuous (Submodule.inclusion hi) :=
    continuous_induced_rng.2 continuous_subtype_val
  exact (coinduced_compose (f := Submodule.inclusion hi) (g := (A.toFun i).subtype)).symm.trans_le
    (coinduced_mono (continuous_iff_coinduced_le.1 hcont))

/-! ### Existence -/

/-- Every universe has an indexing sequence. -/
theorem nonempty (𝒰 : GUniverse G U) : Nonempty 𝒰.IndexingSequence := by
  classical
  let b := Module.Basis.ofVectorSpace ℝ U
  have hι : Cardinal.mk (Module.Basis.ofVectorSpaceIndex ℝ U) = Cardinal.aleph0 := by
    simpa only [Cardinal.lift_id, 𝒰.rank_eq] using b.mk_eq_rank
  have : Countable (Module.Basis.ofVectorSpaceIndex ℝ U) := Cardinal.mk_le_aleph0_iff.1 hι.le
  have : Nonempty (Module.Basis.ofVectorSpaceIndex ℝ U) :=
    Cardinal.mk_ne_zero_iff.1 (hι ▸ Cardinal.aleph0_ne_zero)
  obtain ⟨f, hf⟩ := exists_surjective_nat (Module.Basis.ofVectorSpaceIndex ℝ U)
  choose V hVfd hVinv hVmem using fun n => 𝒰.exists_mem (b (f n))
  let A : ℕ → Submodule ℝ U := fun n => Nat.rec ⊥ (fun k S => S ⊔ V k) n
  have hmono : Monotone A := monotone_nat_of_le_succ fun n => le_sup_left
  refine ⟨{ toFun := A
            finiteDimensional := fun n => ?_
            act_mem := fun n => ?_
            le_succ := fun n => le_sup_left
            zero_eq := rfl
            iUnion_eq := Set.eq_univ_of_forall fun u => ?_ }⟩
  · induction n with
    | zero => exact inferInstanceAs (FiniteDimensional ℝ (⊥ : Submodule ℝ U))
    | succ n ih =>
      have := ih
      have := hVfd n
      exact Submodule.finiteDimensional_sup _ _
  · induction n with
    | zero =>
      intro g v hv
      rw [(Submodule.mem_bot ℝ).1 hv, map_zero]
      exact zero_mem _
    | succ n ih =>
      intro g v hv
      obtain ⟨a, ha, w, hw, rfl⟩ := Submodule.mem_sup.1 hv
      rw [map_add]
      exact Submodule.mem_sup.2 ⟨_, ih g a ha, _, hVinv n g w hw, rfl⟩
  · have hspan : Submodule.span ℝ (Set.range (b ∘ f)) ≤ ⨆ n, A n :=
      Submodule.span_le.2 (Set.range_subset_iff.2 fun n =>
        Submodule.mem_iSup_of_mem (n + 1) (Submodule.mem_sup_right (hVmem n)))
    rw [hf.range_comp, b.span_eq] at hspan
    exact Set.mem_iUnion.2
      ((Submodule.mem_iSup_of_directed _ hmono.directed_le).1 (hspan Submodule.mem_top))

/-- The expansion of an indexing sequence need not be strict: every universe has an indexing
sequence whose first two terms are zero. -/
theorem exists_toFun_one_eq_bot (𝒰 : GUniverse G U) :
    ∃ A : 𝒰.IndexingSequence, A.toFun 1 = ⊥ := by
  obtain ⟨A⟩ := nonempty 𝒰
  exact ⟨{ toFun := fun n => A.toFun (n - 1)
           finiteDimensional := fun n => A.finiteDimensional (n - 1)
           act_mem := fun n => A.act_mem (n - 1)
           le_succ := fun n => monotone A (Nat.sub_le_sub_right n.le_succ 1)
           zero_eq := A.zero_eq
           iUnion_eq := Set.eq_univ_of_forall fun u => by
             obtain ⟨i, hi⟩ := exists_mem A u
             exact Set.mem_iUnion.2 ⟨i + 1, hi⟩ }, A.zero_eq⟩

/-! ### The coordinate sequence of a diagonal universe -/

/-- The coordinate sequence of a diagonal universe on `ℝ^∞`: its `n`-th term is the subspace
`ℝ^n` of the sequences that vanish from the index `n` on. -/
noncomputable def coordinate (χ : ℕ → G →* ℤˣ) (hχ : ∀ i, Continuous (χ i)) {p : ℕ} (hp : 0 < p)
    (hper : ∀ i, χ (i + p) = χ i) {i : ℕ} (hi : χ i = 1) :
    (GUniverse.diagonal χ hχ hp hper hi).IndexingSequence where
  toFun n := supportedOn (Finset.range n)
  finiteDimensional _ := inferInstance
  act_mem n g _ hv := diagAct_mem_supportedOn χ (Finset.range n) g hv
  le_succ n := supportedOn_mono (Finset.range_subset_range.2 n.le_succ)
  zero_eq := by rw [Finset.range_zero, supportedOn_empty]
  iUnion_eq := Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 (exists_mem_supportedOn_range x)

/-- The `i`-th basis vector lies in the `n`-th term of the coordinate sequence exactly when
`i < n`. -/
theorem single_mem_coordinate (χ : ℕ → G →* ℤˣ) (hχ : ∀ i, Continuous (χ i)) {p : ℕ}
    (hp : 0 < p) (hper : ∀ i, χ (i + p) = χ i) {i : ℕ} (hi : χ i = 1) (j n : ℕ) :
    single j 1 ∈ (coordinate χ hχ hp hper hi).toFun n ↔ j < n :=
  (single_mem_supportedOn one_ne_zero).trans Finset.mem_range

/-! ### Sequences that are not indexing sequences -/

/-- In the sum of countably many copies of the regular representation of the group `ℤˣ` of
order two, the line spanned by the sum of the first two basis vectors is not invariant, so it is
not a term of an indexing sequence. -/
theorem toFun_ne_span (A : GUniverse.regular.IndexingSequence) (i : ℕ) :
    A.toFun i ≠ ℝ ∙ (single 0 1 + single 1 1 : EuclideanFinsupp ℕ) := fun h => by
  have h1 : GUniverse.regular.act (-1) (single 0 1 + single 1 1) ∈
      ℝ ∙ (single 0 1 + single 1 1 : EuclideanFinsupp ℕ) :=
    h ▸ A.act_mem i (-1) _ (h ▸ Submodule.mem_span_singleton_self _)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
  have hact : ∀ x : EuclideanFinsupp ℕ, ∀ j, GUniverse.regular.act (-1) x j =
      ((GUniverse.regularCharacter j (-1) : ℤ) : ℝ) * x j := fun x j => rfl
  have h0 := congrArg (fun x : EuclideanFinsupp ℕ => x 0) hc
  have h1 := congrArg (fun x : EuclideanFinsupp ℕ => x 1) hc
  simp only [hact, smul_apply, add_apply, single_apply_self,
    single_apply_of_ne (show (0 : ℕ) ≠ 1 from zero_ne_one),
    single_apply_of_ne (show (1 : ℕ) ≠ 0 from one_ne_zero), GUniverse.regularCharacter] at h0 h1
  norm_num at h0 h1
  linarith

/-! ### Coordinate-free universes -/

/-- The indexing sequences of a coordinate-free universe are the indexing sequences of the
universe with the same action. -/
def equivCoordinateFree (𝒰 : CoordinateFree.GUniverse G U) :
    (GUniverse.ofCoordinateFree 𝒰).IndexingSequence ≃ 𝒰.IndexingSequence where
  toFun A :=
    { space := A.toFun
      space_mem := fun n => ⟨A.finiteDimensional n, A.act_mem n⟩
      monotone_space := monotone A
      space_zero := A.zero_eq
      exists_mem := exists_mem A }
  invFun B :=
    { toFun := B.space
      finiteDimensional := fun n => (B.space_mem n).1
      act_mem := fun n => (B.space_mem n).2
      le_succ := fun n => B.monotone_space n.le_succ
      zero_eq := B.space_zero
      iUnion_eq := Set.eq_univ_of_forall fun u => Set.mem_iUnion.2 (B.exists_mem u) }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The correspondence with the indexing sequences of a coordinate-free universe keeps the
terms. -/
theorem equivCoordinateFree_space (𝒰 : CoordinateFree.GUniverse G U)
    (A : (GUniverse.ofCoordinateFree 𝒰).IndexingSequence) :
    (equivCoordinateFree 𝒰 A).space = A.toFun :=
  rfl

end Topology.GUniverse.IndexingSequenceSanity
