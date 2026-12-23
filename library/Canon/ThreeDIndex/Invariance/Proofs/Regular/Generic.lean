/-
Bases, generic heights and generic points of a configuration.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Regular.Facets
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Generic heights

An affinely independent subset extends to a basis, linear forms in finitely many variables can be
avoided by arbitrarily small changes, and so there are generic heights, whose facets are all
simplices.
-/

noncomputable section

open Finset Filter
open scoped Classical Topology

namespace SpineCalculus.Regular

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Finset E}

/-- An affinely independent subset of `A` extends to a basis. -/
theorem exists_isBasisIn_superset {t : Finset E} (ht : t ⊆ A)
    (hi : AffineIndependent ℝ ((↑) : t → E)) : ∃ G, t ⊆ G ∧ IsBasisIn A G := by
  obtain ⟨G, hG, hmax⟩ := exists_max_image
    (A.powerset.filter fun s : Finset E => t ⊆ s ∧ AffineIndependent ℝ ((↑) : s → E)) card
    ⟨t, mem_filter.2 ⟨mem_powerset.2 ht, Subset.rfl, hi⟩⟩
  rw [mem_filter, mem_powerset] at hG
  refine ⟨G, hG.2.1, hG.1, hG.2.2, le_antisymm (affineSpan_mono ℝ (by simpa using hG.1))
    (affineSpan_le.2 fun p hp => ?_)⟩
  by_contra hpG
  have hpG' : p ∉ G := fun h => hpG (subset_affineSpan ℝ _ (mem_coe.2 h))
  have := hmax (insert p G) (mem_filter.2 ⟨mem_powerset.2 (insert_subset (mem_coe.1 hp) hG.1),
    hG.2.1.trans (subset_insert _ _), affineIndependent_iff_dependence.2 fun w hw => ?_⟩)
  · rw [card_insert_of_notMem hpG'] at this
    omega
  · have hwp : w p = 0 := by
      by_contra hwp
      exact hpG (by simpa [erase_insert hpG'] using hw.mem_affineSpan_erase hwp)
    exact affineIndependent_iff_dependence.1 hG.2.2 w
      (hw.restrict (subset_insert _ _) fun q hq hqG => by
        rcases mem_insert.1 hq with rfl | hq
        · exact hwp
        · exact absurd hq hqG)

/-- A point exchanged for a point of non-zero weight in its dependence with a basis gives a
basis. -/
theorem IsBasisIn.exchange {G : Finset E} (hG : IsBasisIn A G) {p z : E} (hp : p ∈ A)
    (hpG : p ∉ G) {w : E → ℝ} (hw : IsDependence (insert p G) w) (hwp : w p = 1)
    (hz : w z ≠ 0) : IsBasisIn A ((insert p G).erase z) := by
  refine ⟨(erase_subset _ _).trans (insert_subset hp hG.subset),
    affineIndependent_iff_dependence.2 fun v hv => ?_, le_antisymm
    (affineSpan_mono ℝ (coe_subset.2 ((erase_subset _ _).trans (insert_subset hp hG.subset))))
    (hG.span.ge.trans (affineSpan_le.2 fun q hq => ?_))⟩
  · have hd := ((hv.mono (erase_subset _ _)).smul_sub_smul hw 1 (v p)).restrict
      (subset_insert _ _) (fun q hq hqG => by
        rcases mem_insert.1 hq with rfl | hq
        · simp [hwp]
        · exact absurd hq hqG)
    have h0 := affineIndependent_iff_dependence.1 hG.indep _ hd
    have hvp : v p = 0 := by
      have e : (1 : ℝ) * v z - v p * w z = 0 := congrFun h0 z
      rw [hv.1 z (notMem_erase z _), mul_zero, zero_sub, neg_eq_zero] at e
      exact (mul_eq_zero.1 e).resolve_right hz
    funext q
    simpa [hvp] using congrFun h0 q
  · by_cases hqz : q = z
    · subst hqz; exact hw.mem_affineSpan_erase hz
    · exact subset_affineSpan ℝ _
        (mem_coe.2 (mem_erase.2 ⟨hqz, mem_insert_of_mem (mem_coe.1 hq)⟩))

/-- A set with a facet that is no simplex has a basis inside it and a dependence, of weight one
off the basis, that pairs to zero with the heights. -/
theorem IsFacet.exists_basisDependence {C : Finset E} {h : E → ℝ} (hC : IsFacet A h C)
    (hd : ¬ AffineIndependent ℝ ((↑) : C → E)) :
    ∃ G p, IsBasisIn A G ∧ G ⊆ C ∧ p ∈ C ∧ p ∉ G ∧ pairing A h (basisDependence G p) = 0 := by
  obtain ⟨G, -, hG⟩ := exists_isBasisIn_superset (A := C) (t := ∅) (empty_subset _)
    (affineIndependent_iff_dependence.2 fun w hw => funext fun p => hw.1 p (notMem_empty p))
  obtain ⟨p, hp, hpG⟩ : ∃ p ∈ C, p ∉ G := by
    by_contra hne
    push Not at hne
    exact hd (subset_antisymm hG.subset hne ▸ hG.indep)
  have hGA : IsBasisIn A G := ⟨hG.subset.trans hC.subset, hG.indep, hG.span.trans hC.span⟩
  obtain ⟨hw, -⟩ := hGA.basisDependence_spec (hC.subset hp) hpG
  obtain ⟨f, -, rfl, -⟩ := hC
  exact ⟨G, p, hGA, hG.subset, hp, hpG, pairing_eq_zero contact_subset
    (hw.mono (insert_subset hp hG.subset)) fun q hq => (mem_contact.1 hq).2⟩

/-- The dependences of one point and a basis, over all such pairs. -/
def basisDependences (A : Finset E) : Finset (E → ℝ) :=
  ((A.powerset ×ˢ A).filter fun x => IsBasisIn A x.1 ∧ x.2 ∉ x.1).image
    fun x => basisDependence x.1 x.2

/-- The dependence of a point and a basis is listed. -/
theorem mem_basisDependences {G : Finset E} {p : E} (hG : IsBasisIn A G) (hp : p ∈ A)
    (hpG : p ∉ G) : basisDependence G p ∈ basisDependences A :=
  mem_image.2 ⟨(G, p), mem_filter.2
    ⟨mem_product.2 ⟨mem_powerset.2 hG.subset, hp⟩, hG, hpG⟩, rfl⟩

/-- The listed weights are dependences that are not zero on the configuration. -/
theorem isDependence_of_mem_basisDependences {w : E → ℝ} (hw : w ∈ basisDependences A) :
    IsDependence A w ∧ ∃ p ∈ A, w p ≠ 0 := by
  obtain ⟨⟨G, p⟩, hx, rfl⟩ := mem_image.1 hw
  simp only [mem_filter, mem_product, mem_powerset] at hx
  obtain ⟨h1, h2⟩ := hx.2.1.basisDependence_spec hx.1.2 hx.2.2
  exact ⟨h1.mono (insert_subset hx.1.2 hx.1.1), p, hx.1.2, by simp [h2]⟩

/-- Heights that pair to zero with no dependence of a point and a basis are simplicial. -/
theorem isSimplicial_of_pairing_ne_zero {h : E → ℝ}
    (hne : ∀ w ∈ basisDependences A, pairing A h w ≠ 0) : IsSimplicial A h := fun C hC => by
  by_contra hd
  obtain ⟨G, p, hG, -, hp, hpG, h0⟩ := hC.exists_basisDependence hd
  exact hne _ (mem_basisDependences hG (hC.subset hp) hpG) h0

/-- A small positive parameter keeps an affine function of it away from zero, unless it vanishes
identically. -/
theorem eventually_add_mul_ne_zero {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), a + s * b ≠ 0 := by
  by_cases ha : a = 0
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    simp [ha, hs.ne', h.resolve_left (not_not.2 ha)]
  · exact (((continuous_id.mul continuous_const).const_add a).tendsto' 0 a
      (by simp)).mono_left nhdsWithin_le_nhds |>.eventually_ne ha

/-- A small parameter keeps a positive affine function of it positive. -/
theorem eventually_add_mul_pos {a b : ℝ} (ha : 0 < a) : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < a + s * b :=
  (((continuous_id.mul continuous_const).const_add a).tendsto' 0 a
    (by simp)).mono_left nhdsWithin_le_nhds |>.eventually_const_lt ha

omit [AddCommGroup E] [Module ℝ E] in
/-- The pairing is affine in the heights. -/
@[simp]
theorem pairing_add_smul (h v w : E → ℝ) (s : ℝ) :
    pairing A (h + s • v) w = pairing A h w + s * pairing A v w := by
  simp [pairing, mul_add, sum_add_distrib, mul_sum, mul_left_comm]

omit [AddCommGroup E] [Module ℝ E] in
/-- Finitely many non-zero forms in the values on `A` can be avoided. -/
theorem exists_forall_pairing_ne_zero {W : Finset (E → ℝ)} (hW : ∀ w ∈ W, ∃ p ∈ A, w p ≠ 0) :
    ∃ v, ∀ w ∈ W, pairing A v w ≠ 0 := by
  induction W using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert w W hw ih =>
    obtain ⟨v, hv⟩ := ih fun u hu => hW u (mem_insert_of_mem hu)
    obtain ⟨p, hp, hwp⟩ := hW w (mem_insert_self _ _)
    have he : ∀ u : E → ℝ, pairing A (Pi.single p 1) u = u p := fun u => by
      simp [pairing, Pi.single_apply, hp]
    obtain ⟨s, h1, h2⟩ := ((eventually_add_mul_ne_zero (a := pairing A v w) (b := w p)
      (Or.inr hwp)).and ((Filter.eventually_all_finset W).2 fun u hu =>
        eventually_add_mul_ne_zero (b := u p) (Or.inl (hv u hu)))).exists
    refine ⟨v + s • Pi.single p 1, fun u hu => ?_⟩
    rw [pairing_add_smul, he]
    rcases mem_insert.1 hu with rfl | hu
    exacts [h1, h2 u hu]

omit [AddCommGroup E] [Module ℝ E] in
/-- Finitely many non-zero forms can be avoided next to any given point. -/
theorem exists_small_change {W : Finset (E → ℝ)} (hW : ∀ w ∈ W, ∃ p ∈ A, w p ≠ 0)
    (h : E → ℝ) : ∃ v, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ w ∈ W, pairing A (h + s • v) w ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_forall_pairing_ne_zero hW
  refine ⟨v, (Filter.eventually_all_finset W).2 fun w hw => ?_⟩
  simpa using eventually_add_mul_ne_zero (Or.inr (hv w hw))

/-- **Every configuration has simplicial heights.** -/
theorem exists_isSimplicial (A : Finset E) : ∃ h, IsSimplicial A h := by
  obtain ⟨v, hv⟩ := exists_forall_pairing_ne_zero (A := A)
    fun w hw => (isDependence_of_mem_basisDependences hw).2
  exact ⟨v, isSimplicial_of_pairing_ne_zero hv⟩

end SpineCalculus.Regular

end
