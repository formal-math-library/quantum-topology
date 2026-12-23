import Canon.Topology.GUniverse.IndexingSpace
import Canon.Topology.GUniverse.Contains
import Canon.Lemmas.Topology.DiagonalGUniverse
import Canon.Lemmas.Topology.UniverseComparison
import Canon.Lemmas.Topology.UniverseRestrict
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Tests for indexing spaces

The subspaces that underlie the indexing spaces of a universe are its finite-dimensional
invariant subspaces, and an indexing space is determined by its subspace. The group acts
continuously on an indexing space, which belongs to the collection `V(U)`. The zero subspace,
sums and the orthogonal complement `W - V` of an indexing space in a larger one are indexing
spaces. The examples are the coordinate subspaces of a diagonal universe on `ℝ^∞`; the whole
universe and a line that the group does not preserve are not indexing spaces.
-/

namespace Topology.GUniverse.IndexingSpaceSanity

open EuclideanFinsupp

open scoped RealInnerProductSpace

variable {G : Type*} [Group G] [TopologicalSpace G]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

/-! ### Properties -/

/-- The subspace of an indexing space is invariant. -/
theorem act_mem (V : 𝒰.IndexingSpace) (g : G) {v : U} (hv : v ∈ V.toSubmodule) :
    𝒰.act g v ∈ V.toSubmodule :=
  V.act_coe g ⟨v, hv⟩ ▸ (V.act g ⟨v, hv⟩).2

/-- The action on an indexing space is the action restricted from the universe. -/
theorem act_eq_restrict (V : 𝒰.IndexingSpace) :
    V.act = 𝒰.restrict V.toSubmodule fun g _ hv => act_mem V g hv :=
  MonoidHom.ext fun g => LinearIsometryEquiv.ext fun v => Subtype.ext (V.act_coe g v)

/-- An indexing space is determined by its subspace. -/
theorem toSubmodule_injective :
    Function.Injective (IndexingSpace.toSubmodule : 𝒰.IndexingSpace → Submodule ℝ U) := by
  rintro ⟨V, hV, a, ha⟩ ⟨W, hW, b, hb⟩ (h : V = W)
  subst h
  have hab : a = b := MonoidHom.ext fun g => LinearIsometryEquiv.ext fun v =>
    Subtype.ext ((ha g v).trans (hb g v).symm)
  subst hab
  rfl

/-- The indexing space on a finite-dimensional invariant subspace of a universe. -/
def ofInvariant (𝒰 : GUniverse G U) (W : Submodule ℝ U) [FiniteDimensional ℝ W]
    (hW : ∀ g, ∀ w ∈ W, 𝒰.act g w ∈ W) : 𝒰.IndexingSpace where
  toSubmodule := W
  finiteDimensional := inferInstance
  act := 𝒰.restrict W hW
  act_coe _ _ := rfl

/-- The subspaces that underlie indexing spaces are the finite-dimensional invariant
subspaces. -/
theorem exists_toSubmodule_eq_iff (W : Submodule ℝ U) :
    (∃ V : 𝒰.IndexingSpace, V.toSubmodule = W) ↔
      FiniteDimensional ℝ W ∧ ∀ g, ∀ w ∈ W, 𝒰.act g w ∈ W := by
  refine ⟨?_, fun ⟨hfd, hW⟩ => ?_⟩
  · rintro ⟨V, rfl⟩
    exact ⟨V.finiteDimensional, fun g _ hv => act_mem V g hv⟩
  · have := hfd
    exact ⟨ofInvariant 𝒰 W hW, rfl⟩

/-- The group acts continuously on an indexing space. -/
theorem continuous_act (V : 𝒰.IndexingSpace) (v : V.toSubmodule) :
    Continuous fun g => V.act g v :=
  continuous_induced_rng.2 ((𝒰.continuous_act v).congr fun g => (V.act_coe g v).symm)

/-- An indexing space belongs to the collection `V(U)` of the universe. -/
theorem contains_act (V : 𝒰.IndexingSpace) : 𝒰.Contains V.act :=
  ⟨V.toSubmodule, V.finiteDimensional, fun g _ hv => act_mem V g hv,
    LinearIsometryEquiv.refl ℝ _, fun g v => V.act_coe g v⟩

/-- The whole universe is not an indexing space. -/
theorem toSubmodule_ne_top (V : 𝒰.IndexingSpace) : V.toSubmodule ≠ ⊤ := fun h => by
  have := V.finiteDimensional
  have hU : FiniteDimensional ℝ U :=
    Module.Finite.equiv ((LinearEquiv.ofEq _ _ h).trans Submodule.topEquiv)
  exact (Module.rank_lt_aleph0 ℝ U).ne 𝒰.rank_eq

/-- Every vector of a universe lies in an indexing space. -/
theorem exists_mem (𝒰 : GUniverse G U) (u : U) : ∃ V : 𝒰.IndexingSpace, u ∈ V.toSubmodule := by
  obtain ⟨W, hfd, hW, hu⟩ := 𝒰.exists_mem u
  have := hfd
  exact ⟨ofInvariant 𝒰 W hW, hu⟩

/-! ### Zero, sums and orthogonal complements -/

/-- The zero subspace is an indexing space. -/
theorem exists_toSubmodule_eq_bot (𝒰 : GUniverse G U) :
    ∃ V : 𝒰.IndexingSpace, V.toSubmodule = ⊥ :=
  (exists_toSubmodule_eq_iff ⊥).2 ⟨inferInstance, fun g w hw => by
    rw [(Submodule.mem_bot ℝ).1 hw, map_zero]
    exact zero_mem _⟩

/-- The sum of two indexing spaces is an indexing space. -/
theorem exists_toSubmodule_eq_sup (V W : 𝒰.IndexingSpace) :
    ∃ X : 𝒰.IndexingSpace, X.toSubmodule = V.toSubmodule ⊔ W.toSubmodule := by
  have := V.finiteDimensional
  have := W.finiteDimensional
  refine (exists_toSubmodule_eq_iff _).2 ⟨inferInstance, fun g x hx => ?_⟩
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  exact Submodule.add_mem_sup (act_mem V g hv) (act_mem W g hw)

/-- The orthogonal complement `W - V` of an indexing space `V` in an indexing space `W`. -/
noncomputable def sdiff (W V : 𝒰.IndexingSpace) : 𝒰.IndexingSpace :=
  have := W.finiteDimensional
  ofInvariant 𝒰 (W.toSubmodule ⊓ V.toSubmoduleᗮ) fun g x hx => by
    refine ⟨act_mem W g hx.1, fun v hv => ?_⟩
    have h1 : 𝒰.act g⁻¹ (𝒰.act g x) = x := by
      change (𝒰.act g⁻¹ * 𝒰.act g) x = x
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [← (𝒰.act g⁻¹).inner_map_map, h1]
    exact hx.2 _ (act_mem V g⁻¹ hv)

/-- The complement `W - V` consists of the vectors of `W` that are orthogonal to `V`. -/
theorem mem_sdiff (W V : 𝒰.IndexingSpace) (x : U) :
    x ∈ (sdiff W V).toSubmodule ↔ x ∈ W.toSubmodule ∧ ∀ v ∈ V.toSubmodule, ⟪v, x⟫ = 0 :=
  Iff.rfl

/-- An indexing space `W` is the orthogonal sum of an indexing space `V` inside it and the
complement `W - V`. -/
theorem sup_sdiff (W V : 𝒰.IndexingSpace) (h : V.toSubmodule ≤ W.toSubmodule) :
    V.toSubmodule ⊔ (sdiff W V).toSubmodule = W.toSubmodule ∧
      V.toSubmodule ⟂ (sdiff W V).toSubmodule := by
  have := V.finiteDimensional
  refine ⟨?_, (Submodule.isOrtho_orthogonal_right V.toSubmodule).mono_right inf_le_right⟩
  change V.toSubmodule ⊔ W.toSubmodule ⊓ V.toSubmoduleᗮ = W.toSubmodule
  rw [inf_comm]
  exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection h

/-! ### Examples -/

/-- The coordinate subspace `ℝ^n` of a diagonal universe on `ℝ^∞` is an indexing space. -/
noncomputable def coordinate (χ : ℕ → G →* ℤˣ) (hχ : ∀ i, Continuous (χ i)) {p : ℕ} (hp : 0 < p)
    (hper : ∀ i, χ (i + p) = χ i) {i : ℕ} (hi : χ i = 1) (n : ℕ) :
    (GUniverse.diagonal χ hχ hp hper hi).IndexingSpace :=
  ofInvariant _ (supportedOn (Finset.range n)) fun g _ hv =>
    diagAct_mem_supportedOn χ (Finset.range n) g hv

/-- On a coordinate subspace the group multiplies the `j`-th basis vector by the sign of the
`j`-th character. -/
theorem coordinate_act_single (χ : ℕ → G →* ℤˣ) (hχ : ∀ i, Continuous (χ i)) {p : ℕ}
    (hp : 0 < p) (hper : ∀ i, χ (i + p) = χ i) {i : ℕ} (hi : χ i = 1) {n j : ℕ} (hj : j < n)
    (g : G) :
    ((coordinate χ hχ hp hper hi n).act g
      ⟨single j 1, (single_mem_supportedOn one_ne_zero).2 (Finset.mem_range.2 hj)⟩ :
        EuclideanFinsupp ℕ) = single j ((χ j g : ℤ) : ℝ) := by
  change diagAct χ g (single j 1) = _
  rw [diagAct_single, mul_one]

/-- In the sum of countably many copies of the regular representation of the group `ℤˣ` of
order two some indexing space has a vector that the group moves. -/
theorem exists_act_ne :
    ∃ (V : GUniverse.regular.IndexingSpace) (v : V.toSubmodule), V.act (-1) v ≠ v := by
  have hmem : (single 1 1 : EuclideanFinsupp ℕ) ∈ supportedOn (Finset.range 2) :=
    (single_mem_supportedOn one_ne_zero).2 (Finset.mem_range.2 one_lt_two)
  refine ⟨ofInvariant GUniverse.regular (supportedOn (Finset.range 2)) fun g _ hv =>
    diagAct_mem_supportedOn GUniverse.regularCharacter (Finset.range 2) g hv,
    ⟨single 1 1, hmem⟩, fun h => ?_⟩
  have h1 : diagAct GUniverse.regularCharacter (-1) (single 1 1) = single 1 1 :=
    congrArg Subtype.val h
  have h2 := congrArg (fun x : EuclideanFinsupp ℕ => x 1) h1
  simp only [diagAct_apply, single_apply_self, GUniverse.regularCharacter] at h2
  norm_num at h2

/-- In the sum of countably many copies of the regular representation of the group `ℤˣ` of
order two, the line spanned by the sum of the first two basis vectors is not an indexing
space: the group does not preserve it. -/
theorem toSubmodule_ne_span (V : GUniverse.regular.IndexingSpace) :
    V.toSubmodule ≠ ℝ ∙ (single 0 1 + single 1 1 : EuclideanFinsupp ℕ) := fun h => by
  have h1 : GUniverse.regular.act (-1) (single 0 1 + single 1 1) ∈
      ℝ ∙ (single 0 1 + single 1 1 : EuclideanFinsupp ℕ) :=
    h ▸ act_mem V (-1) (h ▸ Submodule.mem_span_singleton_self _)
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

/-- The subspaces in the indexing set `CoordinateFree.GUniverse.indexingSet` of a
coordinate-free universe are the subspaces of the indexing spaces of the universe with the
same action. -/
theorem exists_toSubmodule_eq_ofCoordinateFree_iff (𝒰 : CoordinateFree.GUniverse G U)
    (W : Submodule ℝ U) :
    (∃ V : (GUniverse.ofCoordinateFree 𝒰).IndexingSpace, V.toSubmodule = W) ↔
      W ∈ 𝒰.indexingSet.carrier :=
  exists_toSubmodule_eq_iff W

end Topology.GUniverse.IndexingSpaceSanity
