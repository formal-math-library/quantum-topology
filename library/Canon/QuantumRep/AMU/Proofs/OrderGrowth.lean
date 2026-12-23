/-
The order of a pseudo-Anosov class in the quantum representations grows with the level.
-/
import Canon.Lemmas.QuantumRep.Homomorphism
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.NielsenThurston
import Canon.QuantumRep.AMU.Statements
import Canon.QuantumRep.AsymptoticFaithfulness.Proofs.Global
import Canon.QuantumRep.AsymptoticFaithfulness.Proofs.ThickeningHom

/-!
# The order of a pseudo-Anosov class grows with the level

The conjecture of Andersen, Masbaum and Ueno (`QuantumRep.andersen_masbaum_ueno_conjecture`) says
that at each large level a pseudo-Anosov class has infinite order in the quantum representation.
It is open for closed surfaces.  Here is what asymptotic faithfulness gives for them: the order,
if it is finite at all, exceeds every given number at all large levels of the SU(2) theory.

## Main results

* `QuantumRep.OrderGrowth.isOfFinOrder_of_mem_center`: on a closed surface the central mapping
  classes have finite order.
* `QuantumRep.OrderGrowth.exists_forall_rep_pow_ne_one`: the order of the image of a
  pseudo-Anosov class exceeds every given number at all large levels.
-/

open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep.OrderGrowth

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A surface of genus `g` without boundary circles and punctures has no boundary points. -/
theorem boundarylessManifold_of_isOfType {g : ℕ} (hS : Surface.IsOfType S g 0 0) :
    BoundarylessManifold (𝓡∂ 2) S where
  isInteriorPoint' x := by
    rw [← Surface.isPlanarAt_iff_isInteriorPoint (𝓡∂ 2) finrank_euclideanSpace_fin]
    obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := hS
    rw [Finset.card_eq_zero] at hP
    subst hP
    have hopen : IsOpen ((⋃ j, D j '' Metric.ball 0 1) ∪
        ((∅ : Finset (Surface.standard g)) : Set (Surface.standard g)))ᶜ := by simp
    rw [← Surface.isPlanarAt_homeomorph_iff e, ← Surface.isPlanarAt_subtype_iff hopen]
    exact Surface.StandardModel.exists_chart g _

variable [T2Space S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- On a closed surface the central mapping classes have finite order. -/
theorem isOfFinOrder_of_mem_center {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    {φ : Surface.Mod o (∅ : Set S)} (hφ : φ ∈ Subgroup.center (Surface.Mod o (∅ : Set S))) :
    IsOfFinOrder φ := by
  have := boundarylessManifold_of_isOfType hS
  have := hS.compactSpace
  obtain ⟨T, Φ, hΦ⟩ := o.exists_closedOrientedManifold_other finrank_euclideanSpace_fin
  let Tg : Surface.ClosedOriented T.carrier g :=
    ⟨Manifold.Orientation.ofOther T.orientation, hS.of_homeomorph Φ.toHomeomorph⟩
  have hφ' : Surface.modCongr Φ hΦ φ ∈ Subgroup.center (Surface.Mod Tg.orientation ∅) :=
    (AsymptoticFaithfulness.mem_center_iff_map_mem_center (Surface.modCongr Φ hΦ) φ).2 hφ
  refine (Function.Injective.isOfFinOrder_iff (f := (Surface.modCongr Φ hΦ).toMonoidHom)
    (Surface.modCongr Φ hΦ).injective).1 ?_
  rcases (by omega : (g = 0 ∨ 3 ≤ g) ∨ (g = 1 ∨ g = 2)) with h | h
  · rw [Tg.center_mod.1 h, Subgroup.mem_bot] at hφ'
    exact hφ' ▸ IsOfFinOrder.one
  · obtain ⟨⟨ι, hι⟩, hcent⟩ := Tg.center_mod.2 h
    obtain ⟨hord, hz⟩ := hcent ι hι
    rw [hz] at hφ'
    obtain ⟨k, hk⟩ := hφ'
    have hι2 : IsOfFinOrder ι := orderOf_pos_iff.1 (by rw [hord]; norm_num)
    exact hk ▸ hι2.zpow

/-- **The order grows with the level.**  Let `φ` be a pseudo-Anosov mapping class of a closed
oriented surface.  For every `N` there is a level from which on none of the powers
`φ, φ ^ 2, …, φ ^ N` acts trivially in the SU(2) theory: the image of `φ` has infinite order or
an order above `N`.

Departure: `QuantumRep.andersen_masbaum_ueno_conjecture` asks for infinite order at each large
level, which is open for closed surfaces; this is the part that follows from asymptotic
faithfulness, applied to `φ ^ N!`, which is not central because central classes have finite
order. -/
theorem exists_forall_rep_pow_ne_one {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (φ : Surface.Mod o (∅ : Set S)) (hφ : Surface.Mod.IsPseudoAnosov φ) (N : ℕ) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ A : ℂˣ, IsPrimitiveRoot A (4 * r) →
      ∀ (c : ConnectedComponents ((𝓡∂ 2).boundary S) → ℕ) (m : ℕ), 0 < m → m ≤ N →
        rep o ∅ A c 0 φ ^ m ≠ 1 := by
  have := boundarylessManifold_of_isOfType hS
  have := hS.compactSpace
  obtain ⟨T, Φ, hΦ⟩ := o.exists_closedOrientedManifold_other finrank_euclideanSpace_fin
  have := (hS.of_homeomorph Φ.toHomeomorph).connectedSpace
  choose hom hhom using fun a : ℂˣ => exists_thickening_hom T ℂ a
  have hmem : φ ^ N.factorial ∉ Subgroup.center (Surface.Mod o (∅ : Set S)) := fun h =>
    hφ.not_isOfFinOrder (IsOfFinOrder.of_pow (isOfFinOrder_of_mem_center hS h) N.factorial_ne_zero)
  obtain ⟨r₀, hr₀⟩ := AsymptoticFaithfulness.exists_forall_rep_ne_one_of_notMem_center
    hom hhom Φ hΦ _ hmem
  refine ⟨r₀, fun r hr A hA c m hm hmN h => hr₀ r hr A hA ?_⟩
  have hc : c = 0 := funext fun b => by
    obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe b
    exact absurd x.2 (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty])
  subst hc
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hm hmN
  refine (map_pow (repHom o ∅ A 0 0 (preservesColours_empty 0)) φ N.factorial).trans ?_
  rw [repHom_apply, hk, pow_mul, h, one_pow]

end QuantumRep.OrderGrowth
