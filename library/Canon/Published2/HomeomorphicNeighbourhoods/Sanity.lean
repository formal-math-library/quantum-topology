/-
Tests for homeomorphic neighbourhoods of subsets.
-/
import Canon.Published2.HomeomorphicNeighbourhoods
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.Separation.Hausdorff

/-!
# Tests for homeomorphic neighbourhoods of subsets

The relation is an equivalence relation, which for whole spaces is homeomorphism.  A point of the
real line and an isolated point have no homeomorphic neighbourhoods.
-/

namespace Published2.HomeomorphicNeighbourhoodsSanity

open HomeomorphicNeighbourhoods Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A : Set X} {B : Set Y} {C : Set Z}

/-- Property. Every subset has homeomorphic neighbourhoods with itself. -/
theorem haveHomeomorphicNhds_refl (A : Set X) : HaveHomeomorphicNhds A A :=
  ⟨.refl X, Set.subset_univ A, Set.image_id A⟩

/-- Property. The relation is symmetric. -/
theorem haveHomeomorphicNhds_symm (h : HaveHomeomorphicNhds A B) : HaveHomeomorphicNhds B A := by
  obtain ⟨e, he, rfl⟩ := h
  refine ⟨e.symm, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (he hx)
  · rw [Set.image_image]
    exact (Set.image_congr fun x hx => e.left_inv (he hx)).trans (Set.image_id A)

/-- Property. The relation is transitive. -/
theorem haveHomeomorphicNhds_trans (h : HaveHomeomorphicNhds A B) (h' : HaveHomeomorphicNhds B C) :
    HaveHomeomorphicNhds A C := by
  obtain ⟨e, he, rfl⟩ := h
  obtain ⟨f, hf, rfl⟩ := h'
  refine ⟨e.trans f, fun x hx => ?_, by rw [e.coe_trans, Set.image_comp]⟩
  rw [e.trans_source]
  exact ⟨he hx, hf (Set.mem_image_of_mem e hx)⟩

/-- Property. The whole spaces have homeomorphic neighbourhoods exactly when they are
homeomorphic. -/
theorem haveHomeomorphicNhds_univ_iff :
    HaveHomeomorphicNhds (Set.univ : Set X) (Set.univ : Set Y) ↔ Nonempty (X ≃ₜ Y) := by
  constructor
  · rintro ⟨e, he, h⟩
    have h1 : e.source = Set.univ := Set.univ_subset_iff.1 he
    refine ⟨e.toHomeomorphOfSourceEqUnivTargetEqUniv h1 ?_⟩
    rw [← e.image_source_eq_target, h1, h]
  · rintro ⟨e⟩
    exact ⟨e.toOpenPartialHomeomorph, le_rfl, by simp⟩

/-- Property. For a nonempty compact set `A` in a locally compact space and a Hausdorff space `Y` it
suffices to embed a compact neighbourhood of `A` in `Y` so that it covers a neighbourhood of `B`. -/
theorem haveHomeomorphicNhds_iff_compact [LocallyCompactSpace X] [T2Space Y] (hA : IsCompact A)
    (h0 : A.Nonempty) :
    HaveHomeomorphicNhds A B ↔ ∃ (N : Set X) (f : X → Y), IsCompact N ∧ N ∈ 𝓝ˢ A ∧
      ContinuousOn f N ∧ N.InjOn f ∧ f '' A = B ∧ f '' N ∈ 𝓝ˢ B := by
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨N, hN, hAN, hNe⟩ := exists_compact_between hA e.open_source he
    refine ⟨N, e, hN, mem_nhdsSet_iff_exists.2 ⟨_, isOpen_interior, hAN, interior_subset⟩,
      e.continuousOn.mono hNe, e.injOn.mono hNe, rfl, mem_nhdsSet_iff_exists.2
      ⟨e '' interior N, e.isOpen_image_of_subset_source isOpen_interior
        (interior_subset.trans hNe), Set.image_mono hAN, Set.image_mono interior_subset⟩⟩
  · rintro ⟨N, f, hN, hAN, hf, hi, rfl, hfN⟩
    obtain ⟨V, hV, hAV, hVN⟩ := mem_nhdsSet_iff_exists.1 hfN
    obtain ⟨a, -⟩ := h0
    have : Nonempty X := ⟨a⟩
    -- the open neighbourhood of `A` whose image is open
    let U := interior N ∩ f ⁻¹' V
    have hUN : U ⊆ N := Set.inter_subset_left.trans interior_subset
    have hU : IsOpen U := (hf.mono interior_subset).isOpen_inter_preimage isOpen_interior hV
    have key (W : Set X) (hW : IsOpen W) (hWU : W ⊆ U) : IsOpen (f '' W) := by
      have h1 : f '' W = V ∩ (f '' (N \ W))ᶜ := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨(hWU hx).2, ?_⟩
          rintro ⟨z, hz, he⟩
          exact hz.2 (hi hz.1 (hUN (hWU hx)) he ▸ hx)
        · rintro ⟨hy, hy'⟩
          obtain ⟨x, hx, rfl⟩ := hVN hy
          exact ⟨x, by_contra fun h => hy' ⟨x, ⟨hx, h⟩, rfl⟩, rfl⟩
      rw [h1]
      exact hV.inter ((hN.diff hW).image_of_continuousOn
        (hf.mono Set.sdiff_subset)).isClosed.isOpen_compl
    refine ⟨.ofContinuousOpenRestrict ((hi.mono hUN).bijOn_image.toPartialEquiv f U (f '' U))
      (hf.mono hUN) ?_ hU, ?_, rfl⟩
    · intro W hW
      obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.1 hW
      exact (Set.image_domRestrict f U W').symm ▸ key _ (hW'.inter hU) Set.inter_subset_right
    · exact fun x hx => ⟨subset_interior_iff_mem_nhdsSet.2 hAN hx, hAV ⟨x, hx, rfl⟩⟩

/-- Example and non-example. Two points of the real line have homeomorphic neighbourhoods; a point
of the real line and an isolated point have none. -/
theorem haveHomeomorphicNhds_point (x y : ℝ) :
    HaveHomeomorphicNhds {x} {y} ∧ ¬HaveHomeomorphicNhds {x} {PUnit.unit} := by
  constructor
  · exact ⟨(Homeomorph.addRight (y - x)).toOpenPartialHomeomorph, Set.subset_univ _, by simp⟩
  · rintro ⟨e, he, -⟩
    have h1 : e.source ⊆ {x} := fun z hz =>
      e.injOn hz (he rfl) (Subsingleton.elim (e z) (e x))
    have h2 : IsOpen {x} := h1.antisymm he ▸ e.open_source
    exact not_isOpen_singleton x h2

end Published2.HomeomorphicNeighbourhoodsSanity
