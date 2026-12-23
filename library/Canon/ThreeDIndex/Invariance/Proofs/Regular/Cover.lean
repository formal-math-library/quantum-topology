/-
The facets cover the convex hull.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Regular.Covering
import Canon.ThreeDIndex.Invariance.Proofs.Regular.Generic
import Mathlib.Analysis.Convex.Caratheodory

/-!
# The facets cover the hull

Among the bases whose hull contains a generic point take one with the least interpolated height
there: exchanging it with a point below its interpolation would lower that height, so it lies in a
facet.  Every point of the hull is a limit of generic ones.
-/

noncomputable section

open Finset Filter
open scoped Classical Topology

namespace SpineCalculus.Regular

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Finset E} {h : E → ℝ}

/-- A point lies in the hull of independent points whose span contains it when its coordinates
are non-negative. -/
theorem mem_convexHull_of_coord {G : Finset E} (hG : AffineIndependent ℝ ((↑) : G → E)) {x : E}
    (hx : x ∈ affineSpan ℝ (G : Set E)) (hc : ∀ z ∈ G, 0 ≤ coord G z x) :
    x ∈ convexHull ℝ (G : Set E) := by
  obtain ⟨u, -, h1, h2⟩ := exists_weights_of_mem_affineSpan hx
  exact Finset.mem_convexHull'.2 ⟨u, fun z hz => coord_eq_weight hG h1 h2 hz ▸ hc z hz, h1, h2⟩

/-- All coordinates of the point with respect to all bases are non-zero. -/
def IsGenericPoint (A : Finset E) (x : E) : Prop :=
  ∀ G, IsBasisIn A G → ∀ z ∈ G, coord G z x ≠ 0

/-- A generic point lies in the hull of a basis inside a facet. -/
theorem exists_facet_of_isGenericPoint {x : E} (hgen : IsGenericPoint A x)
    (hx : x ∈ convexHull ℝ (A : Set E)) :
    ∃ F G, IsFacet A h F ∧ IsBasisIn A G ∧ G ⊆ F ∧ x ∈ convexHull ℝ (G : Set E) := by
  have hne : ((A.powerset.filter fun G : Finset E => IsBasisIn A G ∧
      x ∈ convexHull ℝ (G : Set E))).Nonempty := by
    rw [convexHull_eq_union, Set.mem_iUnion₂] at hx
    obtain ⟨t, ht, hx⟩ := hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨hi, hx⟩ := hx
    obtain ⟨G, htG, hG⟩ := exists_isBasisIn_superset (A := A) (by exact_mod_cast ht) hi
    exact ⟨G, mem_filter.2 ⟨mem_powerset.2 hG.subset, hG,
      convexHull_mono (coe_subset.2 htG) hx⟩⟩
  have hval : ∀ G : Finset E, ∃ m : ℝ, IsBasisIn A G → ∀ f : E →ᵃ[ℝ] ℝ,
      (∀ p ∈ G, f p = h p) → f x = m := fun G => by
    by_cases hG : IsBasisIn A G
    · obtain ⟨f₀, hf₀⟩ := exists_affine_eqOn hG.indep h
      refine ⟨f₀ x, fun _ f hf => eqOn_affineSpan (fun p hp => (hf p hp).trans (hf₀ p hp).symm) ?_⟩
      exact hG.span ▸ convexHull_subset_affineSpan _ hx
    · exact ⟨0, fun h => absurd h hG⟩
  choose m hm using hval
  obtain ⟨G, hGmem, hmin⟩ := exists_min_image _ m hne
  obtain ⟨-, hG, hxG⟩ := mem_filter.1 hGmem
  obtain ⟨u, hu, hu1, hux⟩ := Finset.mem_convexHull'.1 hxG
  have hupos : ∀ z ∈ G, 0 < u z := fun z hz => lt_of_le_of_ne (hu z hz)
    fun e => hgen G hG z hz ((coord_eq_weight hG.indep hu1 hux hz).trans e.symm)
  obtain ⟨f, hf⟩ := exists_affine_eqOn hG.indep h
  by_cases hle : ∀ p ∈ A, f p ≤ h p
  · obtain ⟨f', -, h2, h3, -⟩ := exists_facet_superset f hle
    exact ⟨_, G, h2, hG, fun z hz => h3 (mem_contact.2 ⟨hG.subset hz, hf z hz⟩), hxG⟩
  exfalso
  push Not at hle
  obtain ⟨p, hp, hpf⟩ := hle
  have hpG : p ∉ G := fun e => hpf.ne (hf p e).symm
  obtain ⟨hw, hwp⟩ := hG.basisDependence_spec hp hpG
  set w := basisDependence G p with hwdef
  have hw1 := hw.2.1
  rw [sum_insert hpG, hwp] at hw1
  obtain ⟨z₀, hz₀, hw₀⟩ : ∃ z ∈ G, w z < 0 := by
    by_contra hne'
    push Not at hne'
    linarith [sum_nonneg hne']
  obtain ⟨z, hz, hzmin⟩ := exists_min_image (G.filter fun q => w q < 0) (fun q => u q / -w q)
    ⟨z₀, mem_filter.2 ⟨hz₀, hw₀⟩⟩
  rw [mem_filter] at hz
  set c := u z / -w z
  have hc : 0 < c := div_pos (hupos z hz.1) (neg_pos.2 hz.2)
  let u' : E → ℝ := fun q => (if q ∈ G then u q else 0) + c * w q
  have hsum : ∀ (φ : E → ℝ), ∑ q ∈ insert p G, u' q * φ q =
      (∑ q ∈ G, u q * φ q) + c * ∑ q ∈ insert p G, w q * φ q := fun φ => by
    simp only [u', add_mul, ite_mul, zero_mul, sum_add_distrib, mul_sum, mul_assoc]
    rw [sum_ite_mem, inter_eq_right.2 (subset_insert p G)]
  have hzeq : u' z = 0 := by
    have : c * -w z = u z := div_mul_cancel₀ _ (neg_ne_zero.2 hz.2.ne)
    simp [u', hz.1]; linarith
  have hpos : ∀ q ∈ insert p G, 0 ≤ u' q := fun q hq => by
    rcases mem_insert.1 hq with rfl | hq
    · simp [u', hpG, hwp, hc.le]
    · rcases le_or_gt 0 (w q) with h0 | h0
      · simpa [u', hq] using add_nonneg (hu q hq) (mul_nonneg hc.le h0)
      · have := (le_div_iff₀ (neg_pos.2 h0)).1 (hzmin q (mem_filter.2 ⟨hq, h0⟩))
        simp [u', hq]; linarith
  have hs1 : ∑ q ∈ (insert p G).erase z, u' q = 1 := by
    rw [sum_erase _ hzeq]
    simpa [hu1, hw.2.1] using hsum fun _ => 1
  have hs2 : ∑ q ∈ (insert p G).erase z, u' q • q = x := by
    rw [sum_erase _ (by simp [hzeq])]
    simp only [u', add_smul, mul_smul, ite_smul, zero_smul, sum_add_distrib, ← smul_sum]
    rw [sum_ite_mem, inter_eq_right.2 (subset_insert p G), hw.2.2, smul_zero, add_zero, hux]
  set G' := (insert p G).erase z
  have hG' : IsBasisIn A G' := hG.exchange hp hpG hw hwp hz.2.ne
  obtain ⟨f', hf'⟩ := exists_affine_eqOn hG'.indep h
  have hlow : f' x < f x := by
    rw [← sum_mul_affine_eq hs1 hs2 f', sum_congr rfl fun q hq => by rw [hf' q hq],
      sum_erase _ (by simp [hzeq]), hsum, sum_congr rfl fun q hq => by rw [← hf q hq],
      sum_mul_affine_eq hu1 hux f]
    have e : ∑ q ∈ insert p G, w q * h q = h p - f p := by
      have hz' : ∑ q ∈ insert p G, w q * h q = ∑ q ∈ insert p G, w q * (h q - f q) := by
        simp [mul_sub, sum_sub_distrib, hw.sum_mul_affine f]
      rw [hz', sum_insert hpG, hwp, sum_eq_zero fun q hq => by rw [hf q hq, sub_self, mul_zero]]
      simp
    rw [e]
    linarith [mul_neg_of_pos_of_neg hc (sub_neg.2 hpf)]
  have hmem : G' ∈ A.powerset.filter fun G : Finset E => IsBasisIn A G ∧
      x ∈ convexHull ℝ (G : Set E) :=
    mem_filter.2 ⟨mem_powerset.2 hG'.subset, hG',
      Finset.mem_convexHull'.2 ⟨u', fun q hq => hpos q (mem_of_mem_erase hq), hs1, hs2⟩⟩
  linarith [hmin G' hmem, hm G hG f hf, hm G' hG' f' hf']

/-- **The facets cover the hull**: every point of the hull lies in the hull of a basis inside a
facet. -/
theorem exists_facet_mem_convexHull (h : E → ℝ) {x : E} (hx : x ∈ convexHull ℝ (A : Set E)) :
    ∃ F G, IsFacet A h F ∧ IsBasisIn A G ∧ G ⊆ F ∧ x ∈ convexHull ℝ (G : Set E) := by
  -- positive weights whose barycentre is generic
  let W : Finset (E → ℝ) := ((A.powerset ×ˢ A).filter fun y => IsBasisIn A y.1 ∧ y.2 ∈ y.1).image
    fun y p => coord y.1 y.2 p
  have hW : ∀ w ∈ W, ∃ p ∈ A, w p ≠ 0 := fun w hw => by
    obtain ⟨⟨G, z⟩, hy, rfl⟩ := mem_image.1 hw
    simp only [mem_filter, mem_product, mem_powerset] at hy
    exact ⟨z, hy.1.2, by simp [coord_apply hy.2.1.indep hy.2.2]⟩
  obtain ⟨v, hv⟩ := exists_small_change hW (fun _ => (1 : ℝ))
  obtain ⟨ε, hεgen, hεpos⟩ := (hv.and ((eventually_all_finset A).2 fun p _ =>
    eventually_add_mul_pos (b := v p) one_pos)).exists
  set u : E → ℝ := (fun _ => (1 : ℝ)) + ε • v with hu
  have hupos : ∀ p ∈ A, 0 < u p := fun p hp => by simpa [hu] using hεpos p hp
  have hAne : A.Nonempty := by
    by_contra hA
    simp [not_nonempty_iff_eq_empty.1 hA] at hx
  have hU : 0 < ∑ p ∈ A, u p := sum_pos hupos hAne
  set x₀ := (∑ p ∈ A, u p)⁻¹ • ∑ p ∈ A, u p • p
  have h01 : ∑ p ∈ A, (∑ p ∈ A, u p)⁻¹ * u p = 1 := by rw [← mul_sum, inv_mul_cancel₀ hU.ne']
  have h02 : ∑ p ∈ A, ((∑ p ∈ A, u p)⁻¹ * u p) • p = x₀ := by
    simp only [x₀, smul_sum, mul_smul]
  have hx₀ : x₀ ∈ convexHull ℝ (A : Set E) := Finset.mem_convexHull'.2
    ⟨_, fun p hp => mul_nonneg (inv_nonneg.2 hU.le) (hupos p hp).le, h01, h02⟩
  have hx₀gen : IsGenericPoint A x₀ := fun G hG z hz => by
    have := hεgen (fun p => coord G z p) (mem_image.2 ⟨(G, z), by simp [hG, hz, hG.subset hz,
        hG.subset], rfl⟩)
    rw [← sum_mul_affine_eq h01 h02 (coord G z)]
    simp only [mul_assoc, ← mul_sum]
    refine mul_ne_zero (inv_ne_zero hU.ne') ?_
    simpa [pairing, mul_comm, hu] using this
  -- the segment from `x` towards `x₀`
  set y : ℝ → E := fun s => (1 - s) • x + s • x₀
  have hy : ∀ (g : E →ᵃ[ℝ] ℝ) (s : ℝ), g (y s) = g x + s * (g x₀ - g x) := fun g s => by
    rw [show y s = AffineMap.lineMap x x₀ s from (AffineMap.lineMap_apply_module x x₀ s).symm,
      AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring']
    ring
  have hygen : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsGenericPoint A (y s) := by
    have : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ G ∈ A.powerset, IsBasisIn A G → ∀ z ∈ G,
        coord G z (y s) ≠ 0 := (eventually_all_finset _).2 fun G _ => by
      by_cases hG : IsBasisIn A G
      · filter_upwards [(eventually_all_finset G).2 fun z hz => eventually_add_mul_ne_zero
          (a := coord G z x) (b := coord G z x₀ - coord G z x) (by
            by_contra hne
            push Not at hne
            exact hx₀gen G hG z hz (by linarith [hne.1, hne.2]))] with s hs _ z hz
        rw [hy]
        exact hs z hz
      · exact Eventually.of_forall fun s hG' => absurd hG' hG
    filter_upwards [this] with s hs G hG using hs G (mem_powerset.2 hG.subset) hG
  have hex : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ P ∈ (A.powerset ×ˢ A.powerset),
      IsFacet A h P.1 ∧ IsBasisIn A P.2 ∧ P.2 ⊆ P.1 ∧ y s ∈ convexHull ℝ (P.2 : Set E) := by
    filter_upwards [hygen, Ioo_mem_nhdsGT one_pos] with s hs hs01
    have hys : y s ∈ convexHull ℝ (A : Set E) :=
      convex_convexHull ℝ _ hx hx₀ (by linarith [hs01.2]) hs01.1.le (by ring)
    obtain ⟨F, G, h1, h2, h3, h4⟩ := exists_facet_of_isGenericPoint hs hys
    exact ⟨(F, G), mem_product.2 ⟨mem_powerset.2 h1.subset, mem_powerset.2 h2.subset⟩,
      h1, h2, h3, h4⟩
  obtain ⟨⟨F, G⟩, -, hfr⟩ : ∃ P ∈ (A.powerset ×ˢ A.powerset), ∃ᶠ s in 𝓝[>] (0 : ℝ),
      IsFacet A h P.1 ∧ IsBasisIn A P.2 ∧ P.2 ⊆ P.1 ∧ y s ∈ convexHull ℝ (P.2 : Set E) := by
    by_contra hne
    push Not at hne
    obtain ⟨s, ⟨P, hP, hPs⟩, hnot⟩ := (hex.and ((eventually_all_finset _).2 hne)).exists
    exact hnot P hP hPs.1 hPs.2.1 hPs.2.2.1 hPs.2.2.2
  obtain ⟨s, hF, hG, hGF, -⟩ := hfr.exists
  refine ⟨F, G, hF, hG, hGF,
    mem_convexHull_of_coord hG.indep (hG.span ▸ convexHull_subset_affineSpan _ hx) fun z hz => ?_⟩
  refine ge_of_tendsto_of_frequently (x := 𝓝[>] (0 : ℝ))
    (f := fun s => coord G z x + s * (coord G z x₀ - coord G z x))
    ((((continuous_id.mul continuous_const).const_add _).tendsto' 0 _ (by simp)).mono_left
      nhdsWithin_le_nhds) (hfr.mono fun s hs => ?_)
  obtain ⟨w, hw, hw1, hwx⟩ := Finset.mem_convexHull'.1 hs.2.2.2
  rw [← hy, coord_eq_weight hG.indep hw1 hwx hz]
  exact hw z hz

/-- Every point of the hull lies in the hull of a facet. -/
theorem exists_isFacet_mem_convexHull (h : E → ℝ) {x : E}
    (hx : x ∈ convexHull ℝ (A : Set E)) :
    ∃ F, IsFacet A h F ∧ x ∈ convexHull ℝ (F : Set E) := by
  obtain ⟨F, G, hF, -, hGF, hxG⟩ := exists_facet_mem_convexHull h hx
  exact ⟨F, hF, convexHull_mono (coe_subset.2 hGF) hxG⟩

end SpineCalculus.Regular

end
