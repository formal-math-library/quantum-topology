import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.FiniteVolumeQuotient
import Canon.Lemmas.Links.Hyperbolic.CuspVolume
import Canon.Lemmas.Links.Hyperbolic.Dilations
import Canon.Lemmas.Links.Hyperbolic.ModularGroup
import Canon.Lemmas.Links.Hyperbolic.TorsionFreeLattice
import Canon.Published.Hyperbolic.TorsionFreeLattice

/-!
# Tests for torsion-free lattices

In dimension three the torsion-free lattices are the groups of the complete hyperbolic manifolds of
finite volume. The trivial group has infinite covolume, the modular group has torsion, and the group
of the translations of the hyperbolic line is not discrete.
-/

noncomputable section

open Hyperbolic Metric Set Topology
open scoped ENNReal MatrixGroups UpperHalfPlane

namespace Published.Hyperbolic

namespace TorsionFreeLatticeSanity

variable {n k : ℕ}

/-- A group of isometries of hyperbolic space is a torsion-free lattice if and only if it acts
freely and properly discontinuously and a set of finite volume meets each orbit. -/
theorem isTorsionFreeLattice_iff_volume (Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) :
    IsTorsionFreeLattice Γ ↔ ProperlyDiscontinuousSMul Γ (HalfSpaceModel n) ∧
      (∀ γ ∈ Γ, ∀ x, γ x = x → γ = 1) ∧
      ∃ D, hyperbolicVolume D < ∞ ∧ ∀ x, ∃ γ ∈ Γ, γ x ∈ D :=
  isTorsionFreeLattice_iff Γ

/-- The hyperbolic volume in dimension three. -/
theorem hyperbolicVolume_image_upperHalfSpaceIsometryEquiv (D : Set Hyperbolic.UpperHalfSpace) :
    hyperbolicVolume (upperHalfSpaceIsometryEquiv '' D) = MeasureTheory.volume D := by
  rw [hyperbolicVolume_eq]
  exact Hyperbolic.UpperHalfSpace.withDensity_coord_image D

/-- The torsion-free lattices of dimension three are the groups of the complete hyperbolic manifolds
of finite volume. -/
theorem isTorsionFreeLattice_map_iff {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) :
    IsTorsionFreeLattice (S.Γ.map conjUpperHalfSpace) ↔ S.volume < ⊤ := by
  let e := upperHalfSpaceIsometryEquiv
  rw [isTorsionFreeLattice_iff]
  constructor
  · rintro ⟨-, -, D, hD, hcov⟩
    have h1 : MeasureTheory.volume (e ⁻¹' D) < ⊤ := by
      rwa [← hyperbolicVolume_image_upperHalfSpaceIsometryEquiv, image_preimage_eq _ e.surjective]
    refine (S.volume_le_of_forall_exists_mem (MeasureTheory.measurableSet_toMeasurable
      MeasureTheory.volume (e ⁻¹' D)) fun p => ?_).trans_lt
      ((MeasureTheory.measure_toMeasurable _).trans_lt h1)
    obtain ⟨_, ⟨g, hg, rfl⟩, hx⟩ := hcov (e p)
    refine ⟨g, hg, MeasureTheory.subset_toMeasurable _ _ ?_⟩
    rwa [conjUpperHalfSpace_apply] at hx
  · intro hv
    refine ⟨?_, ?_, ?_⟩
    · rw [Subgroup.properlyDiscontinuousSMul_iff]
      intro K L hK hL
      obtain ⟨r, hr⟩ := ((hK.union hL).image e.symm.continuous).isBounded.subset_closedBall
        (e.symm (point 0 1 one_pos))
      refine ((S.properlyDiscontinuous (e.symm (point 0 1 one_pos)) r).image
        conjUpperHalfSpace).subset ?_
      rintro _ ⟨⟨g, hg, rfl⟩, _, ⟨x, hx, rfl⟩, hy⟩
      exact ⟨g, ⟨hg, g (e.symm x), ⟨e.symm x, hr ⟨x, Or.inl hx, rfl⟩, rfl⟩,
        hr ⟨_, Or.inr hy, e.symm_apply_apply _⟩⟩, rfl⟩
    · rintro _ ⟨g, hg, rfl⟩ x hx
      rw [S.free g hg (e.symm x) ((IsometryEquiv.eq_symm_apply _).2 hx), map_one]
    · obtain ⟨F, hFm, hF, -, -⟩ := S.exists_fundamentalDomain MeasurableSet.univ
        fun p => ⟨1, S.Γ.one_mem, trivial⟩
      refine ⟨e '' F, ?_, fun x => ?_⟩
      · rw [hyperbolicVolume_image_upperHalfSpaceIsometryEquiv]
        refine lt_of_le_of_lt (le_iSup₂ (f := fun B _ => MeasureTheory.volume B) F
          ⟨hFm, fun g hg hg1 => disjoint_left.2 ?_⟩) hv
        rintro _ ⟨p, hp, rfl⟩ hgp
        have h1 := (hF p).unique (y₁ := ⟨g, hg⟩) (y₂ := 1) hgp (by rwa [one_smul])
        exact hg1 (congrArg Subtype.val h1)
      · obtain ⟨g, hg, -⟩ := hF (e.symm x)
        exact ⟨_, ⟨g, g.2, rfl⟩, g.1 (e.symm x), hg, rfl⟩

/-- A congruence subgroup of the Picard group is a torsion-free lattice of dimension three. -/
theorem exists_isTorsionFreeLattice :
    ∃ Γ : Subgroup (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2), IsTorsionFreeLattice Γ := by
  obtain ⟨X, t, S, D, hD, hfin, hcov⟩ := exists_completeStructure_of_picard
  exact ⟨_, (isTorsionFreeLattice_map_iff S).2
    ((S.volume_le_of_forall_exists_mem hD hcov).trans_lt hfin)⟩

/-- The trivial group is not a lattice, as hyperbolic space has infinite volume. -/
theorem not_isTorsionFreeLattice_bot :
    ¬ IsTorsionFreeLattice (⊥ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) := by
  rw [isTorsionFreeLattice_iff]
  rintro ⟨-, -, D, hD, hcov⟩
  have h : D = univ := eq_univ_of_forall fun x => by
    obtain ⟨γ, hγ, hx⟩ := hcov x
    rwa [Subgroup.mem_bot.1 hγ] at hx
  rw [h, hyperbolicVolume_univ] at hD
  exact lt_irrefl _ hD

/-- The modular group has torsion. -/
theorem not_isTorsionFreeLattice_modularIsometry :
    ¬ IsTorsionFreeLattice modularIsometry.range := by
  intro h
  have h1 : IsOfFinOrder ModularGroup.S :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, by decide⟩
  have h2 := h.eq_one_of_isOfFinOrder _ ⟨_, rfl⟩ (modularIsometry.isOfFinOrder h1)
  have h3 := height_modularIsometry ModularGroup.S ⟨⟨0, 2⟩, two_pos⟩
  rw [h2] at h3
  change (2 : ℝ) = 2 / (((ModularGroup.S 1 0 : ℤ) * 0 + (ModularGroup.S 1 1 : ℤ)) ^ 2 +
    ((ModularGroup.S 1 0 : ℤ) * 2) ^ 2) at h3
  norm_num [ModularGroup.S] at h3

/-- The translations of the hyperbolic line do not form a discrete group. -/
theorem not_isTorsionFreeLattice_stabilizerAtInfinity :
    ¬ IsTorsionFreeLattice (stabilizerAtInfinity
      (⊤ : Subgroup (HalfSpaceModel 0 ≃ᵢ HalfSpaceModel 0)) OnePoint.infty) := by
  intro h
  refine not_properlyDiscontinuousSMul_of_forall_mem ?_
    ((discreteTopology_iff _).1 h.discreteTopology)
  exact fun s hs => ⟨trivial, boundaryMap_similarity_infty hs _ _⟩

/-- A torsion-free group with a cusp system is a lattice. -/
theorem isTorsionFreeLattice_of_isCuspSystem (hn : n ≠ 0)
    {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
    {p : Fin k → OnePoint (EuclideanSpace ℝ (Fin n))} {o : Fin k → HalfSpaceModel n}
    (h : IsCuspSystem Γ p o) (hΓ : ∀ γ ∈ Γ, IsOfFinOrder γ → γ = 1) : IsTorsionFreeLattice Γ := by
  have := h.properlyDiscontinuous
  exact (isTorsionFreeLattice_iff Γ).2 ⟨this, fun γ hγ x hx => eq_one_of_apply_eq hΓ hγ hx,
    h.exists_hyperbolicVolume_lt_top hn⟩

end TorsionFreeLatticeSanity

end Published.Hyperbolic

end
