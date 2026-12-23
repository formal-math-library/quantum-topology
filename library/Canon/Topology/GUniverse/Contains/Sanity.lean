import Canon.Topology.GUniverse.Contains
import Canon.Lemmas.Topology.DiagonalGUniverse
import Canon.Lemmas.Topology.UniverseComparison
import Canon.Lemmas.Topology.UniverseRestrict
import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.Universe
import Mathlib.Analysis.Normed.Module.Span

/-!
# Tests for the representations contained in a universe

A representation contained in a universe has finite dimension and a continuous action; the
indexing spaces with their restricted actions are contained, and so is every representation
isomorphic to a contained one. A diagonal universe on `ℝ^∞` contains the lines of its
characters. The trivial universe contains exactly the finite-dimensional trivial
representations: it does not contain the sign representation of the group of order two, which
the sum of the copies of the regular representation contains.
-/

namespace Topology.GUniverse.ContainsSanity

open EuclideanFinsupp

variable {G : Type*} [Group G] [TopologicalSpace G]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ρ : G →* (V ≃ₗᵢ[ℝ] V)}

/-! ### Properties -/

/-- A representation contained in a universe has finite dimension. -/
theorem finiteDimensional (h : 𝒰.Contains ρ) : FiniteDimensional ℝ V := by
  obtain ⟨W, hW, -, e, -⟩ := h
  exact Module.Finite.equiv e.symm.toLinearEquiv

/-- The group acts continuously on a representation contained in a universe. -/
theorem continuous (h : 𝒰.Contains ρ) (v : V) : Continuous fun g => ρ g v := by
  obtain ⟨W, -, -, e, he⟩ := h
  have h1 : Continuous fun g => e (ρ g v) :=
    continuous_induced_rng.2 ((𝒰.continuous_act (e v)).congr fun g => (he g v).symm)
  exact (e.symm.continuous.comp h1).congr fun g => e.symm_apply_apply _

/-- A universe does not contain its own representation. -/
theorem not_contains_act (𝒰 : GUniverse G U) : ¬𝒰.Contains 𝒰.act := fun h => by
  have := finiteDimensional h
  exact (Module.rank_lt_aleph0 ℝ U).ne 𝒰.rank_eq

/-- A universe contains its indexing spaces, the finite-dimensional invariant subspaces with
the restricted action. -/
theorem contains_restrict (W : Submodule ℝ U) [FiniteDimensional ℝ W]
    (hW : ∀ g, ∀ w ∈ W, 𝒰.act g w ∈ W) : 𝒰.Contains (𝒰.restrict W hW) :=
  ⟨W, inferInstance, hW, LinearIsometryEquiv.refl ℝ W, fun _ _ => rfl⟩

/-- A universe contains a representation exactly when the representation is isomorphic to an
indexing space with its restricted action. -/
theorem contains_iff : 𝒰.Contains ρ ↔ ∃ (W : Submodule ℝ U) (_ : FiniteDimensional ℝ W)
    (hW : ∀ g, ∀ w ∈ W, 𝒰.act g w ∈ W), ∃ e : V ≃ₗᵢ[ℝ] W,
      ∀ g v, e (ρ g v) = 𝒰.restrict W hW g (e v) :=
  ⟨fun ⟨W, hfd, hW, e, he⟩ => ⟨W, hfd, hW, e, fun g v => Subtype.ext (he g v)⟩,
    fun ⟨W, hfd, hW, e, he⟩ => ⟨W, hfd, hW, e, fun g v => congrArg Subtype.val (he g v)⟩⟩

/-- A representation isomorphic to one contained in a universe is contained in it. -/
theorem contains_of_equiv {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    {ρ' : G →* (V' ≃ₗᵢ[ℝ] V')} (h : 𝒰.Contains ρ) (f : V' ≃ₗᵢ[ℝ] V)
    (hf : ∀ g v, f (ρ' g v) = ρ g (f v)) : 𝒰.Contains ρ' := by
  obtain ⟨W, hfd, hW, e, he⟩ := h
  refine ⟨W, hfd, hW, f.trans e, fun g v => ?_⟩
  rw [LinearIsometryEquiv.trans_apply, hf, he]
  rfl

/-- A universe contains the zero representation. -/
theorem contains_of_subsingleton [Subsingleton V] (ρ : G →* (V ≃ₗᵢ[ℝ] V)) : 𝒰.Contains ρ := by
  refine ⟨⊥, inferInstance, fun g w hw => ?_,
    { toFun := fun _ => 0
      invFun := fun _ => 0
      map_add' := fun _ _ => (add_zero 0).symm
      map_smul' := fun c _ => (smul_zero c).symm
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      norm_map' := fun v => by
        rw [Subsingleton.elim v 0, norm_zero]
        exact norm_zero },
    fun g v => ?_⟩
  · rw [(Submodule.mem_bot ℝ).1 hw, map_zero]
    exact zero_mem _
  · exact (map_zero (𝒰.act g)).symm

/-! ### Examples -/

/-- A diagonal universe on `ℝ^∞` contains the representation of each of its characters on the
real line. -/
theorem diagonal_contains_lineRep (χ : ℕ → G →* ℤˣ) (hχ : ∀ i, Continuous (χ i)) {p : ℕ}
    (hp : 0 < p) (hper : ∀ i, χ (i + p) = χ i) {i : ℕ} (hi : χ i = 1) (j : ℕ) :
    (GUniverse.diagonal χ hχ hp hper hi).Contains (GUniverse.lineRep (χ j)) := by
  have hact : ∀ g (c : ℝ), diagAct χ g (c • single j 1) =
      (((χ j g : ℤ) : ℝ) * c) • (single j 1 : EuclideanFinsupp ℕ) := fun g c => by
    rw [map_smul, diagAct_single, mul_one, ← mul_one ((χ j g : ℤ) : ℝ), single_smul, mul_one,
      smul_smul, mul_comm]
  refine ⟨ℝ ∙ (single j 1 : EuclideanFinsupp ℕ), inferInstance, fun g w hw => ?_,
    LinearIsometryEquiv.toSpanUnitSingleton (single j 1) (norm_single_one j), fun g x => ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    exact (hact g c).symm ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [LinearIsometryEquiv.toSpanUnitSingleton_apply,
      LinearIsometryEquiv.toSpanUnitSingleton_apply, GUniverse.lineRep_apply]
    exact (hact g x).symm

/-- The sum of countably many copies of the regular representation of the group `ℤˣ` of order
two contains the sign representation. -/
theorem regular_contains_sign :
    GUniverse.regular.Contains (GUniverse.lineRep (MonoidHom.id ℤˣ)) := by
  have h := diagonal_contains_lineRep GUniverse.regularCharacter
    (fun _ => continuous_of_discreteTopology) (p := 2) two_pos
    (fun i => by
      have h : Even (i + 2) ↔ Even i := by rw [Nat.even_add, iff_true_right even_two]
      simp only [GUniverse.regularCharacter, h])
    (i := 0) (if_pos Even.zero) 1
  rwa [show GUniverse.regularCharacter 1 = MonoidHom.id ℤˣ from if_neg (by decide)] at h

/-- The trivial universe `ℝ^∞` of a topological group contains exactly the trivial
representations of finite dimension. -/
theorem trivial_contains_iff :
    (GUniverse.trivial G).Contains ρ ↔ FiniteDimensional ℝ V ∧ ∀ g v, ρ g v = v := by
  refine ⟨fun h => ⟨finiteDimensional h, fun g v => ?_⟩, fun ⟨hfd, hρ⟩ => ?_⟩
  · obtain ⟨W, -, -, e, he⟩ := h
    have h1 := he g v
    rw [GUniverse.trivial_act] at h1
    exact e.injective (Subtype.ext h1)
  · obtain ⟨f⟩ := nonempty_linearIsometry V
    refine ⟨LinearMap.range f.toLinearMap, inferInstance,
      fun g w hw => (GUniverse.trivial_act g w).symm ▸ hw,
      { LinearEquiv.ofInjective f.toLinearMap f.injective with
        norm_map' := fun v => f.norm_map v }, fun g v => ?_⟩
    rw [hρ, GUniverse.trivial_act]

/-- The trivial universe of the group `ℤˣ` of order two does not contain the sign
representation. -/
theorem not_trivial_contains_sign :
    ¬(GUniverse.trivial ℤˣ).Contains (GUniverse.lineRep (MonoidHom.id ℤˣ)) := fun h => by
  have h1 := (trivial_contains_iff.1 h).2 (-1) 1
  rw [GUniverse.lineRep_apply, MonoidHom.id_apply, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one] at h1
  norm_num at h1

/-! ### Coordinate-free universes -/

/-- For a coordinate-free universe the collection `CoordinateFree.GUniverse.reps` consists of
the representations that the universe with the same action contains. -/
theorem contains_ofCoordinateFree_iff {G : Type*} [Group G] [TopologicalSpace G]
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (𝒰 : CoordinateFree.GUniverse G U)
    (V : GInnerProductSpace G) : (GUniverse.ofCoordinateFree 𝒰).Contains V.act ↔ V ∈ 𝒰.reps :=
  ⟨fun ⟨W, hfd, hW, e, he⟩ => ⟨W, ⟨hfd, hW⟩, e, he⟩,
    fun ⟨W, ⟨hfd, hW⟩, e, he⟩ => ⟨W, hfd, hW, e, he⟩⟩

end Topology.GUniverse.ContainsSanity
