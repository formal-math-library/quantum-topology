/-
Kernels of the quantum representations along diffeomorphisms and along sets of parameters.
-/
import Canon.Bridge.Proofs.Surface.MappingClass
import Canon.Lemmas.QuantumRep.RepTransport
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Kernels along diffeomorphisms and along sets of parameters

The condition that a mapping class acts as the identity on the operator space is carried by an
orientation preserving diffeomorphism of surfaces, and so is the centre of the mapping class
group.  An infinite set of primitive roots of unity of orders `4 r` contains roots with `r` as
large as one likes, so kernels that contain the centre and eventually miss every other class meet
in the centre along such a set.

## Main results

* `QuantumRep.AsymptoticFaithfulness.rep_modCongr_eq_one_iff`
* `QuantumRep.AsymptoticFaithfulness.mem_center_iff_map_mem_center`
* `QuantumRep.AsymptoticFaithfulness.forall_mem_iff_mem_center`
-/

open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep.AsymptoticFaithfulness

section Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  [BoundarylessManifold I S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {T : Type*} [TopologicalSpace T] [ChartedSpace H' T] [IsManifold I' ∞ T] [T2Space T]
  [BoundarylessManifold I' T]
  {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' T}

/-- A diffeomorphism of surfaces carries the classes acting as the identity to the classes acting
as the identity. -/
theorem rep_modCongr_eq_one_iff (Φ : S ≃ₘ^∞⟮I, I'⟯ T) (hΦ : o.Preserves o' Φ) (A : ℂˣ)
    {c : ConnectedComponents (I.boundary S) → ℕ} {d : S → ℕ}
    {c' : ConnectedComponents (I'.boundary T) → ℕ} {d' : T → ℕ} (φ : Surface.Mod o (∅ : Set S)) :
    rep o' ∅ A c' d' (Surface.modCongr Φ hΦ φ) (preservesColours_empty d' _) = 1 ↔
      rep o ∅ A c d φ (preservesColours_empty d _) = 1 := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  refine (rep_mk_eq_one_iff_of_diffeomorph (Diffeomorph.refl I' T ∞)
    (Manifold.Orientation.Preserves.id o') A (Surface.diffeoGroupCongr Φ hΦ f)
    (Surface.diffeoGroupCongr Φ hΦ f : T ≃ₜ T) (Surface.diffeoGroupCongr Φ hΦ f).2
    fun _ => rfl).trans
    (rep_mk_eq_one_iff_of_diffeomorph Φ hΦ A f _ (Surface.diffeoGroupCongr Φ hΦ f).2
      fun x => ?_).symm
  rw [Surface.diffeoGroupCongr_apply, Φ.symm_apply_apply]

end Transport

/-- An isomorphism of groups carries the centre onto the centre. -/
theorem mem_center_iff_map_mem_center {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') (x : G) :
    e x ∈ Subgroup.center G' ↔ x ∈ Subgroup.center G :=
  MulEquivClass.apply_mem_center_iff e

/-- An infinite set of primitive roots of unity of orders `4 r` has roots of arbitrarily large
order. -/
theorem exists_le_isPrimitiveRoot {𝒜 : Set ℂˣ} (hinf : 𝒜.Infinite)
    (hroot : ∀ A ∈ 𝒜, ∃ r : ℕ, 3 ≤ r ∧ IsPrimitiveRoot A (4 * r)) (r₀ : ℕ) :
    ∃ A ∈ 𝒜, ∃ r, r₀ ≤ r ∧ IsPrimitiveRoot A (4 * r) := by
  by_contra! h
  refine hinf (((Set.finite_Iio r₀).biUnion fun r _ =>
    ((primitiveRoots (4 * r) ℂ).finite_toSet.preimage Units.val_injective.injOn)).subset
      fun A hA => ?_)
  obtain ⟨r, hr, hAr⟩ := hroot A hA
  refine Set.mem_biUnion (Set.mem_Iio.2 (not_le.1 fun hle => h A hA r hle hAr)) ?_
  exact (mem_primitiveRoots (by omega)).2 (IsPrimitiveRoot.coe_units_iff.2 hAr)

/-- Kernels that contain the centre and that eventually miss every other element meet in the
centre along every infinite set of parameters. -/
theorem forall_mem_iff_mem_center {G : Type*} [Group G] (K : ℂˣ → Set G)
    (hcentre : ∀ r : ℕ, 3 ≤ r → ∀ A : ℂˣ, IsPrimitiveRoot A (4 * r) →
      ∀ φ ∈ Subgroup.center G, φ ∈ K A)
    (hother : ∀ h, h ∉ Subgroup.center G → ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ A : ℂˣ,
      IsPrimitiveRoot A (4 * r) → h ∉ K A)
    (𝒜 : Set ℂˣ) (hinf : 𝒜.Infinite)
    (hroot : ∀ A ∈ 𝒜, ∃ r : ℕ, 3 ≤ r ∧ IsPrimitiveRoot A (4 * r)) (φ : G) :
    (∀ A ∈ 𝒜, φ ∈ K A) ↔ φ ∈ Subgroup.center G := by
  refine ⟨fun h => by_contra fun hφ => ?_, fun hφ A hA => ?_⟩
  · obtain ⟨r₀, hr₀⟩ := hother φ hφ
    obtain ⟨A, hA, r, hr, hAr⟩ := exists_le_isPrimitiveRoot hinf hroot r₀
    exact hr₀ r hr A hAr (h A hA)
  · obtain ⟨r, hr, hAr⟩ := hroot A hA
    exact hcentre r hr A hAr φ hφ

end QuantumRep.AsymptoticFaithfulness

end
