import Canon.Topology.GUniverse
import Canon.Lemmas.Topology.DiagonalGUniverse
import Canon.Lemmas.Topology.UniverseComparison
import Canon.Lemmas.Analysis.NullSequenceTrace

/-!
# Tests for `G`-universes

The colimit topology of a universe is characterised by its universal property, restricts to the
usual topology on every finite-dimensional invariant subspace and is strictly finer than the
norm topology. Every universe contains infinitely many pairwise orthogonal fixed vectors. The
examples are the trivial universe `ℝ^∞` of any topological group and the sum of countably many
copies of the regular representation of the group of order two; the representations
`sign^∞`, `sign^∞ ⊕ ℝ`, `sign ⊕ ℝ^∞` and the finite-dimensional ones are not universes.
-/

namespace Topology.GUniverseSanity

open EuclideanFinsupp

open scoped RealInnerProductSpace

variable {G : Type*} [Group G] [TopologicalSpace G]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-! ### The colimit topology -/

/-- A universe is not finite-dimensional. -/
theorem not_finiteDimensional (𝒰 : GUniverse G U) : ¬ FiniteDimensional ℝ U := fun _ =>
  (Module.rank_lt_aleph0 ℝ U).ne 𝒰.rank_eq

/-- No finite-dimensional inner product space is a universe. -/
theorem isEmpty_of_finiteDimensional [FiniteDimensional ℝ U] : IsEmpty (GUniverse G U) :=
  ⟨fun 𝒰 => not_finiteDimensional 𝒰 inferInstance⟩

/-- The universal property of the colimit topology: a map out of a universe is continuous when
its restrictions to the finite-dimensional invariant subspaces are. -/
theorem continuous_iff (𝒰 : GUniverse G U) {X : Type*} [TopologicalSpace X] (f : U → X) :
    Continuous[𝒰.topology, _] f ↔ ∀ V : Submodule ℝ U, FiniteDimensional ℝ V →
      (∀ g, ∀ v ∈ V, 𝒰.act g v ∈ V) → Continuous fun v : V => f v := by
  rw [𝒰.topology_eq]
  simp only [continuous_iSup_dom, continuous_coinduced_dom]
  rfl

/-- A subset of a universe is open when its traces on the finite-dimensional invariant
subspaces are. -/
theorem isOpen_iff (𝒰 : GUniverse G U) (s : Set U) :
    IsOpen[𝒰.topology] s ↔ ∀ V : Submodule ℝ U, FiniteDimensional ℝ V →
      (∀ g, ∀ v ∈ V, 𝒰.act g v ∈ V) → IsOpen ((↑) ⁻¹' s : Set V) := by
  rw [𝒰.topology_eq]
  simp only [isOpen_iSup_iff, isOpen_coinduced]
  rfl

/-- The colimit topology is finer than the norm topology. -/
theorem topology_le (𝒰 : GUniverse G U) : 𝒰.topology ≤ UniformSpace.toTopologicalSpace := by
  rw [𝒰.topology_eq]
  exact iSup_le fun V => iSup_le fun _ => iSup_le fun _ =>
    continuous_iff_coinduced_le.1 continuous_subtype_val

/-- The colimit topology is not the norm topology. -/
theorem topology_ne (𝒰 : GUniverse G U) : 𝒰.topology ≠ UniformSpace.toTopologicalSpace := by
  obtain ⟨S, hS, hcl⟩ := exists_finite_preimage_subtype_not_isClosed (not_finiteDimensional 𝒰)
  intro h
  have hS' : IsClosed[𝒰.topology] S := by
    rw [𝒰.topology_eq]
    simp only [isClosed_iSup_iff, isClosed_coinduced]
    exact fun V hV _ => (hS V hV).isClosed
  rw [h] at hS'
  exact hcl hS'

/-- On a finite-dimensional invariant subspace the colimit topology induces the usual
topology. -/
theorem induced_topology (𝒰 : GUniverse G U) (V : Submodule ℝ U) [FiniteDimensional ℝ V]
    (hV : ∀ g, ∀ v ∈ V, 𝒰.act g v ∈ V) :
    TopologicalSpace.induced V.subtype 𝒰.topology = instTopologicalSpaceSubtype := by
  refine le_antisymm (induced_mono (topology_le 𝒰)) (continuous_iff_le_induced.1 ?_)
  refine continuous_iff_coinduced_le.2 ?_
  rw [𝒰.topology_eq]
  exact le_iSup_of_le V (le_iSup_of_le inferInstance (le_iSup_of_le hV le_rfl))

/-! ### Fixed vectors -/

/-- A universe has a nonzero fixed vector. -/
theorem exists_ne_zero_fixed (𝒰 : GUniverse G U) : ∃ u : U, u ≠ 0 ∧ ∀ g, 𝒰.act g u = u := by
  obtain ⟨V, hV, hfix⟩ := 𝒰.exists_trivial
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff V).1 hV
  exact ⟨u, hu0, fun g => hfix g u hu⟩

/-- A universe contains the trivial representation infinitely often: it has infinitely many
pairwise orthogonal nonzero fixed vectors. -/
theorem exists_orthogonal_fixed (𝒰 : GUniverse G U) :
    ∃ w : ℕ → U, (∀ n, w n ≠ 0) ∧ Pairwise (fun m n => ⟪w m, w n⟫ = 0) ∧
      ∀ n g, 𝒰.act g (w n) = w n := by
  obtain ⟨u, hu0, hu⟩ := exists_ne_zero_fixed 𝒰
  have hmem : u ∈ Submodule.span ℝ {u} := Submodule.mem_span_singleton_self u
  have hfix : ∀ g, ∀ v ∈ Submodule.span ℝ {u}, 𝒰.act g v = v := fun g v hv => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [map_smul, hu]
  have hinv : ∀ g, ∀ v ∈ Submodule.span ℝ {u}, 𝒰.act g v ∈ Submodule.span ℝ {u} :=
    fun g v hv => (hfix g v hv).symm ▸ hv
  obtain ⟨W, -, hW, he⟩ := 𝒰.exists_copies (Submodule.span ℝ {u})
    (fun h => hu0 ((Submodule.eq_bot_iff _).1 h u hmem)) inferInstance hinv
  choose e he using he
  refine ⟨fun n => e n ⟨u, hmem⟩, fun n h => hu0 ?_, fun m n hmn => ?_, fun n g => ?_⟩
  · have h0 : e n ⟨u, hmem⟩ = 0 := Subtype.ext h
    exact congrArg Subtype.val ((e n).map_eq_zero_iff.1 h0)
  · exact Submodule.isOrtho_iff_inner_eq.1 (hW hmn) _ (e m ⟨u, hmem⟩).2 _ (e n ⟨u, hmem⟩).2
  · rw [← he n g ⟨u, hmem⟩ (hinv g u hmem)]
    exact congrArg (fun v => ((e n v : W n) : U)) (Subtype.ext (hu g))

/-- A universe contains a trivial representation of infinite dimension, the subspace `ℝ^∞` that
the source distinguishes for sphere spectra: asking for it is no further condition. -/
theorem exists_not_finiteDimensional_fixed (𝒰 : GUniverse G U) :
    ∃ V : Submodule ℝ U, ¬FiniteDimensional ℝ V ∧ ∀ g, ∀ v ∈ V, 𝒰.act g v = v := by
  obtain ⟨w, hw0, hw, hfix⟩ := exists_orthogonal_fixed 𝒰
  refine ⟨Submodule.span ℝ (Set.range w), fun hfd => ?_, fun g v hv => ?_⟩
  · have hli : LinearIndependent ℝ fun n =>
        (⟨w n, Submodule.subset_span ⟨n, rfl⟩⟩ : Submodule.span ℝ (Set.range w)) :=
      LinearIndependent.of_comp (Submodule.span ℝ (Set.range w)).subtype
        (linearIndependent_of_ne_zero_of_inner_eq_zero hw0 hw)
    have := hli.finite
    exact not_finite ℕ
  · induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨n, rfl⟩ := hv
      exact hfix n g
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | smul c x _ hx => rw [map_smul, hx]

/-- The group acts continuously on a universe with its norm topology, hence on every
finite-dimensional invariant subspace: these are continuous orthogonal representations. -/
theorem continuous_act_prod (𝒰 : GUniverse G U) : Continuous fun p : G × U => 𝒰.act p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨g₀, u₀⟩ => Metric.tendsto_nhds.2 fun ε hε => ?_
  have h1 : ∀ᶠ p : G × U in nhds (g₀, u₀), dist (𝒰.act p.1 u₀) (𝒰.act g₀ u₀) < ε / 2 :=
    ((𝒰.continuous_act u₀).continuousAt.comp continuousAt_fst).eventually
      (Metric.ball_mem_nhds _ (half_pos hε))
  have h2 : ∀ᶠ p : G × U in nhds (g₀, u₀), dist p.2 u₀ < ε / 2 :=
    continuousAt_snd.eventually (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [h1, h2] with p hp1 hp2
  calc dist (𝒰.act p.1 p.2) (𝒰.act g₀ u₀)
      ≤ dist (𝒰.act p.1 p.2) (𝒰.act p.1 u₀) + dist (𝒰.act p.1 u₀) (𝒰.act g₀ u₀) :=
        dist_triangle _ _ _
    _ = dist p.2 u₀ + dist (𝒰.act p.1 u₀) (𝒰.act g₀ u₀) := by
        rw [(𝒰.act p.1).dist_map]
    _ < ε := by linarith

/-- The copies of a nonzero subrepresentation are distinct subspaces, so they are infinitely
many. -/
theorem exists_injective_copies (𝒰 : GUniverse G U) (V : Submodule ℝ U) (hV : V ≠ ⊥)
    [FiniteDimensional ℝ V] (hinv : ∀ g, ∀ v ∈ V, 𝒰.act g v ∈ V) :
    ∃ W : ℕ → Submodule ℝ U, Function.Injective W ∧ (∀ n g, ∀ w ∈ W n, 𝒰.act g w ∈ W n) ∧
      ∀ n, Nonempty (V ≃ₗ[ℝ] W n) := by
  obtain ⟨W, hWinv, hW, he⟩ := 𝒰.exists_copies V hV inferInstance hinv
  refine ⟨W, fun m n hmn => ?_, hWinv, fun n => ⟨(he n).choose⟩⟩
  by_contra hne
  have hbot : W m = ⊥ := Submodule.isOrtho_self.1 (by
    have h : W m ⟂ W n := hW hne
    rwa [← hmn] at h)
  obtain ⟨e, -⟩ := he m
  refine hV ((Submodule.eq_bot_iff V).2 fun v hv => ?_)
  have h0 : e ⟨v, hv⟩ = 0 := Subtype.ext ((Submodule.eq_bot_iff _).1 hbot _ (e ⟨v, hv⟩).2)
  exact congrArg Subtype.val (e.map_eq_zero_iff.1 h0)

/-- A group with the indiscrete topology acts trivially on each of its universes, because the
orbit maps are continuous. -/
theorem act_eq_of_indiscrete (ht : ‹TopologicalSpace G› = ⊤) (𝒰 : GUniverse G U) (g : G)
    (u : U) : 𝒰.act g u = u := by
  have key : ∀ s : Set G, IsOpen s → s = ∅ ∨ s = Set.univ := fun s hs =>
    (TopologicalSpace.isOpen_top_iff s).1 (ht ▸ hs)
  by_contra h
  rcases key _ (isOpen_compl_singleton.preimage (𝒰.continuous_act u)) with h' | h'
  · exact (h'.subset (show g ∈ (fun g => 𝒰.act g u) ⁻¹' {u}ᶜ from h)).elim
  · have h1 : (1 : G) ∈ (fun g => 𝒰.act g u) ⁻¹' {u}ᶜ := h' ▸ Set.mem_univ _
    exact h1 (show 𝒰.act 1 u = u by rw [map_one]; rfl)

/-! ### Examples -/

/-- The group acts trivially on the trivial universe. -/
theorem trivial_act (g : G) (x : EuclideanFinsupp ℕ) : (GUniverse.trivial G).act g x = x :=
  EuclideanFinsupp.ext fun i => by
    change diagAct (fun _ => 1) g x i = x i
    rw [diagAct_apply, MonoidHom.one_apply, Units.val_one, Int.cast_one, one_mul]

/-- In the sum of the copies of the regular representation the element `-1` changes the sign of
the coordinates of odd index. -/
theorem regular_act_neg_one (x : EuclideanFinsupp ℕ) (i : ℕ) :
    GUniverse.regular.act (-1) x i = if Even i then x i else -x i := by
  change diagAct GUniverse.regularCharacter (-1) x i = _
  rw [diagAct_apply]
  unfold GUniverse.regularCharacter
  split_ifs
  · rw [MonoidHom.one_apply, Units.val_one, Int.cast_one, one_mul]
  · rw [MonoidHom.id_apply, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]

/-- The sum of the copies of the regular representation of `ℤˣ` has a vector that is not
fixed. -/
theorem regular_act_neg_one_single : GUniverse.regular.act (-1) (single 1 1) = -single 1 1 :=
  EuclideanFinsupp.ext fun i => by
    rw [regular_act_neg_one, neg_apply]
    split_ifs with h
    · rw [single_apply_of_ne (fun h' => by simp [h'] at h), neg_zero]
    · rfl

/-! ### Representations that are not universes -/

/-- The representation on which `-1` acts by `-1` is not a universe: it contains no trivial
representation. -/
theorem not_act_neg_one_eq_neg (𝒰 : GUniverse ℤˣ U) : ¬ ∀ x, 𝒰.act (-1) x = -x := fun h => by
  obtain ⟨u, hu0, hu⟩ := exists_ne_zero_fixed 𝒰
  have h2 : (2 : ℝ) • u = 0 := by
    rw [two_smul]
    nth_rewrite 2 [(hu (-1)).symm.trans (h u)]
    exact add_neg_cancel u
  exact hu0 ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- The representation `sign^∞ ⊕ ℝ` of `ℤˣ` on `ℝ^∞`, on which `-1` changes the sign of all the
coordinates but the first, is not a universe: it contains the trivial representation only
once. -/
theorem not_act_neg_one_eq (𝒰 : GUniverse ℤˣ (EuclideanFinsupp ℕ)) :
    ¬ ∀ x i, 𝒰.act (-1) x i = if i = 0 then x i else -x i := fun h => by
  obtain ⟨w, hw0, hw, hfix⟩ := exists_orthogonal_fixed 𝒰
  have hzero : ∀ n i, i ≠ 0 → w n i = 0 := fun n i hi => by
    have h1 := h (w n) i
    rw [hfix n (-1), if_neg hi] at h1
    exact self_eq_neg.1 h1
  exact inner_ne_zero_of_forall_ne (hw0 0) (hw0 1) (hzero 0) (hzero 1)
    (hw (show (0 : ℕ) ≠ 1 from zero_ne_one))

/-- The representation `sign ⊕ ℝ^∞` of `ℤˣ` on `ℝ^∞`, on which `-1` changes the sign of the
first coordinate only, is not a universe: it contains the sign representation only once, since
the isomorphisms onto the copies of a subrepresentation are equivariant. -/
theorem not_act_neg_one_eq_update (𝒰 : GUniverse ℤˣ (EuclideanFinsupp ℕ)) :
    ¬ ∀ x i, 𝒰.act (-1) x i = if i = 0 then -x i else x i := fun h => by
  have hneg : 𝒰.act (-1) (single 0 1) = -single 0 1 := EuclideanFinsupp.ext fun i => by
    rw [h, neg_apply]
    split_ifs with hi
    · rfl
    · rw [single_apply_of_ne hi, neg_zero]
  have hmem : single 0 1 ∈ Submodule.span ℝ {(single 0 1 : EuclideanFinsupp ℕ)} :=
    Submodule.mem_span_singleton_self _
  have hinv : ∀ g, ∀ v ∈ Submodule.span ℝ {(single 0 1 : EuclideanFinsupp ℕ)},
      𝒰.act g v ∈ Submodule.span ℝ {(single 0 1 : EuclideanFinsupp ℕ)} := fun g v hv => by
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [map_one]
      exact hv
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
      rw [map_smul, hneg]
      exact Submodule.smul_mem _ _ (Submodule.neg_mem _ hmem)
  obtain ⟨W, -, hW, he⟩ := 𝒰.exists_copies (Submodule.span ℝ {(single 0 1 : EuclideanFinsupp ℕ)})
    (fun h0 => single_ne_zero 0 one_ne_zero ((Submodule.eq_bot_iff _).1 h0 _ hmem))
    inferInstance hinv
  choose e he using he
  have hne : ∀ n, (e n ⟨single 0 1, hmem⟩ : EuclideanFinsupp ℕ) ≠ 0 := fun n h0 =>
    single_ne_zero 0 one_ne_zero
      (congrArg Subtype.val ((e n).map_eq_zero_iff.1 (Subtype.ext h0)))
  have hzero : ∀ n i, i ≠ 0 → (e n ⟨single 0 1, hmem⟩ : EuclideanFinsupp ℕ) i = 0 :=
    fun n i hi => by
      have h1 := he n (-1) ⟨single 0 1, hmem⟩ (hinv (-1) _ hmem)
      have h2 : (⟨𝒰.act (-1) (single 0 1), hinv (-1) _ hmem⟩ :
          Submodule.span ℝ {(single 0 1 : EuclideanFinsupp ℕ)}) = -⟨single 0 1, hmem⟩ :=
        Subtype.ext hneg
      rw [h2, map_neg] at h1
      have h3 := congrArg (fun x : EuclideanFinsupp ℕ => x i) h1
      simp only [Submodule.coe_neg, neg_apply] at h3
      rw [h, if_neg hi] at h3
      exact neg_eq_self.1 h3
  exact inner_ne_zero_of_forall_ne (hne 0) (hne 1) (hzero 0) (hzero 1)
    (Submodule.isOrtho_iff_inner_eq.1 (hW (show (0 : ℕ) ≠ 1 from zero_ne_one)) _
      (e 0 ⟨single 0 1, hmem⟩).2 _ (e 1 ⟨single 0 1, hmem⟩).2)

/-! ### Coordinate-free universes -/

/-- A coordinate-free universe `CoordinateFree.GUniverse G U`, which has an equivariant isometric
copy of every finite-dimensional invariant subspace in the orthogonal complement of any
finite-dimensional subspace, is a universe with the same action. -/
theorem ofCoordinateFree_act (𝒰 : CoordinateFree.GUniverse G U) (g : G) (u : U) :
    (GUniverse.ofCoordinateFree 𝒰).act g u = 𝒰.act g u :=
  rfl

end Topology.GUniverseSanity
