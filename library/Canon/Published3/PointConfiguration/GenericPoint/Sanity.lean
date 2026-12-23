/-
Tests of the generic points of a configuration.
-/
import Canon.Lemmas.Links3.PointConfiguration.AffineBasis
import Canon.Published3.PointConfiguration.GenericPoint
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Tests of the generic points of a configuration

* A point is generic for a configuration that spans the space exactly when none of its barycentric
  coordinates vanishes, for all affine bases made of points of the configuration.
* The points of a configuration are not generic, unless the configuration has only one point.
* On a line the generic points are those that are not in the configuration.
-/

namespace Published3.PointConfigurationSanity

open PointConfiguration

variable {J E : Type*} [AddCommGroup E] [Module ℝ E] {p : J → E} {x : E}

/-- A point is generic exactly when none of its barycentric coordinates vanishes, for all affine
bases made of points of the configuration. -/
theorem isGenericPoint_iff_coord_ne_zero [FiniteDimensional ℝ E]
    (hp : affineSpan ℝ (Set.range p) = ⊤) : IsGenericPoint p x ↔
      ∀ u ⊆ Set.range p, ∀ b : AffineBasis u ℝ E, ⇑b = (↑) → ∀ i, b.coord i x ≠ 0 := by
  constructor
  · intro h u hu b hb i hi
    have := b.finite
    have := Fintype.ofFinite u
    have hC : p '' (p ⁻¹' (b '' {i}ᶜ)) = b '' {i}ᶜ := Set.image_preimage_eq_of_subset fun q hq => by
      obtain ⟨j, -, rfl⟩ := hq
      exact hu (by rw [hb]; exact j.2)
    refine h (p ⁻¹' (b '' {i}ᶜ)) ?_ ?_ <;> rw [hC]
    · rw [hp]
      intro htop
      have := b.ind.notMem_affineSpan_sdiff i Set.univ
      rw [← Set.compl_eq_univ_sdiff, htop] at this
      exact this (AffineSubspace.mem_top ℝ E _)
    · rw [← b.affineCombination_coord_eq_self x]
      exact affineCombination_mem_affineSpan_image (b.sum_coord_apply_eq_one x)
        (fun j _ hj => by rw [Set.notMem_compl_iff.1 hj, hi]) b
  · intro h C hC hx
    obtain ⟨s, hsC, hs, hind⟩ := exists_affineIndependent ℝ E (p '' C)
    obtain ⟨u, hsu, hu, b, hb⟩ :=
      exists_affineBasis_of_subset hind (hsC.trans (Set.image_subset_range p C)) hp
    obtain ⟨q, hqu, hqs⟩ : ∃ q ∈ u, q ∉ s := by
      by_contra! hus
      have hb' := b.tot
      rw [hb, Subtype.range_coe, Set.Subset.antisymm hus hsu, hs, ← hp] at hb'
      exact hC hb'
    refine h u hu b hb ⟨q, hqu⟩ (AffineMap.eqOn_affineSpan (f := b.coord ⟨q, hqu⟩) (g := 0) (s := s)
      (fun r hr => ?_) (hs.symm ▸ hx))
    have hr' : b ⟨r, hsu hr⟩ = r := congrFun hb _
    rw [← hr']
    refine b.coord_apply_ne fun e => hqs ?_
    rwa [show q = r from congrArg Subtype.val e]

/-- A point of a configuration with other points is not generic. -/
theorem not_isGenericPoint_self {i j : J} (h : p i ≠ p j) : ¬IsGenericPoint p (p i) := by
  intro hg
  refine hg {i} (fun hs => h ?_) (by simp)
  have hj : p j ∈ affineSpan ℝ (p '' {i}) := hs ▸ mem_affineSpan ℝ ⟨j, rfl⟩
  rw [Set.image_singleton, AffineSubspace.mem_affineSpan_singleton] at hj
  exact hj.symm

/-- On a line the generic points for a configuration of at least two points are the points that are
not in the configuration. -/
theorem isGenericPoint_real_iff {p : J → ℝ} {i j : J} (h : p i ≠ p j) {x : ℝ} :
    IsGenericPoint p x ↔ ∀ l, p l ≠ x := by
  constructor
  · rintro hg l rfl
    by_cases hl : p l = p i
    · exact not_isGenericPoint_self (hl ▸ h) hg
    · exact not_isGenericPoint_self hl hg
  · intro hx C hC hxC
    obtain ⟨_, l, hl, rfl⟩ := (affineSpan_nonempty ℝ).1 ⟨x, hxC⟩
    have hlC : p l ∈ affineSpan ℝ (p '' C) := mem_affineSpan ℝ ⟨l, hl, rfl⟩
    rcases eq_bot_or_eq_top (affineSpan ℝ (p '' C)).direction with hd | hd
    · have := AffineSubspace.vsub_mem_direction hxC hlC
      rw [hd, Submodule.mem_bot, vsub_eq_sub, sub_eq_zero] at this
      exact hx l this.symm
    · rw [AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x, hxC⟩] at hd
      exact hC (le_antisymm (affineSpan_mono ℝ (Set.image_subset_range p C)) (hd ▸ le_top))

end Published3.PointConfigurationSanity
