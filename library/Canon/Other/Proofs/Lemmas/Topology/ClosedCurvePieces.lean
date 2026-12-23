import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Connected pieces of a simple closed curve beside a point

A connected part of a simple closed curve that misses a point of it fills one side next to that
point when it comes arbitrarily close to it from that side. If it fills both sides it is all the
rest of the curve.

## Main results

* `Canon.eventually_nhdsGT_mem_of_frequently`, `Canon.eventually_nhdsLT_mem_of_frequently`
* `Canon.frequently_nhdsGT_or_nhdsLT_mem`
* `Canon.range_diff_singleton_subset_of_sides`
-/

open Set Filter Topology Function

namespace Canon

variable {X : Type*} [TopologicalSpace X] [T2Space X] {G : ℝ → X} {A : Set X} {t₀ : ℝ}

/-- The times of a connected part of a simple closed curve form an interval within one turn from a
point off the part. -/
theorem ordConnected_times_of_isPreconnected (hG : Continuous G) (hper : Periodic G 1)
    (hinj : ∀ s t, G s = G t → ∃ k : ℤ, t = s + k) (hA : IsPreconnected A) (hsub : A ⊆ range G)
    (ht : G t₀ ∉ A) : OrdConnected (G ⁻¹' A ∩ Ioo t₀ (t₀ + 1)) := by
  refine ordConnected_iff.2 fun x hx z hz _ y hy => ⟨?_, hx.2.1.trans_le hy.1, hy.2.trans_lt hz.2.2⟩
  by_contra hyA
  have hcover : range G ⊆ G '' Icc t₀ y ∪ G '' Icc y (t₀ + 1) := by
    rw [← image_union, Icc_union_Icc_eq_Icc (hx.2.1.le.trans hy.1) (hy.2.trans hz.2.2.le),
      hper.image_Icc one_pos]
  obtain ⟨q, hqA, ⟨s, hs, rfl⟩, s', hs', he⟩ := isPreconnected_closed_iff.1 hA (G '' Icc t₀ y)
    (G '' Icc y (t₀ + 1)) (isCompact_Icc.image hG).isClosed (isCompact_Icc.image hG).isClosed
    (hsub.trans hcover) ⟨G x, hx.1, x, ⟨hx.2.1.le, hy.1⟩, rfl⟩
    ⟨G z, hz.1, z, ⟨hy.2, hz.2.2.le⟩, rfl⟩
  obtain ⟨k, hk⟩ := hinj _ _ he.symm
  have hk0 : (0 : ℝ) ≤ k := by linarith [hs.2, hs'.1]
  have hk1 : (k : ℝ) ≤ 1 := by linarith [hs.1, hs'.2]
  obtain rfl | rfl : k = 0 ∨ k = 1 := by
    have : 0 ≤ k := by exact_mod_cast hk0
    have : k ≤ 1 := by exact_mod_cast hk1
    omega
  · obtain rfl : s = y := by push_cast at hk; linarith [hs.2, hs'.1]
    exact hyA hqA
  · obtain rfl : s = t₀ := by push_cast at hk; linarith [hs.1, hs'.2]
    exact ht hqA

/-- A connected part of a simple closed curve that comes close to a point off it from the right
fills the right side next to it. -/
theorem eventually_nhdsGT_mem_of_frequently (hG : Continuous G) (hper : Periodic G 1)
    (hinj : ∀ s t, G s = G t → ∃ k : ℤ, t = s + k) (hA : IsPreconnected A) (hsub : A ⊆ range G)
    (ht : G t₀ ∉ A) (h : ∃ᶠ t in 𝓝[>] t₀, G t ∈ A) : ∀ᶠ t in 𝓝[>] t₀, G t ∈ A := by
  obtain ⟨x, hxA, hx⟩ := (h.and_eventually (Ioo_mem_nhdsGT (lt_add_one t₀))).exists
  filter_upwards [Ioo_mem_nhdsGT hx.1] with t ht'
  obtain ⟨y, hyA, hy⟩ := (h.and_eventually (Ioo_mem_nhdsGT ht'.1)).exists
  exact ((ordConnected_times_of_isPreconnected hG hper hinj hA hsub ht).out
    ⟨hyA, hy.1, hy.2.trans (ht'.2.trans hx.2)⟩ ⟨hxA, hx⟩ ⟨hy.2.le, ht'.2.le⟩).1

/-- A connected part of a simple closed curve that comes close to a point off it from the left
fills the left side next to it. -/
theorem eventually_nhdsLT_mem_of_frequently (hG : Continuous G) (hper : Periodic G 1)
    (hinj : ∀ s t, G s = G t → ∃ k : ℤ, t = s + k) (hA : IsPreconnected A) (hsub : A ⊆ range G)
    (ht : G t₀ ∉ A) (h : ∃ᶠ t in 𝓝[<] t₀, G t ∈ A) : ∀ᶠ t in 𝓝[<] t₀, G t ∈ A := by
  have hoc := ordConnected_times_of_isPreconnected hG hper hinj hA hsub (t₀ := t₀ - 1)
    (by rwa [hper.sub_eq])
  rw [sub_add_cancel] at hoc
  obtain ⟨x, hxA, hx⟩ := (h.and_eventually (Ioo_mem_nhdsLT (sub_one_lt t₀))).exists
  filter_upwards [Ioo_mem_nhdsLT hx.2] with t ht'
  obtain ⟨y, hyA, hy⟩ := (h.and_eventually (Ioo_mem_nhdsLT ht'.2)).exists
  exact (hoc.out ⟨hxA, hx⟩ ⟨hyA, hx.1.trans (ht'.1.trans hy.1), hy.2⟩ ⟨ht'.1.le, hy.1.le⟩).1

/-- A part of a simple closed curve with a point of it in the closure comes close to the point
from one of the sides. -/
theorem frequently_nhdsGT_or_nhdsLT_mem (hG : Continuous G) (hper : Periodic G 1)
    (hinj : ∀ s t, G s = G t → ∃ k : ℤ, t = s + k) (hsub : A ⊆ range G) (ht : G t₀ ∉ A)
    (h : G t₀ ∈ closure A) :
    (∃ᶠ t in 𝓝[>] t₀, G t ∈ A) ∨ ∃ᶠ t in 𝓝[<] t₀, G t ∈ A := by
  by_contra! hcon
  obtain ⟨hR, hL⟩ := hcon
  obtain ⟨a, ha, haR⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one t₀)).1 hR
  obtain ⟨b, hb, hbL⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (sub_one_lt t₀)).1 hL
  have hout : A ⊆ G '' Icc a (b + 1) := fun q hq => by
    obtain ⟨u, hu, rfl⟩ := (hper.image_Ioc one_pos t₀).symm.subset (hsub hq)
    refine ⟨u, ⟨?_, ?_⟩, rfl⟩
    · by_contra! h'
      exact haR ⟨hu.1, h'⟩ hq
    · rcases hu.2.eq_or_lt with rfl | h'
      · exact absurd ((hper t₀) ▸ hq) ht
      by_contra! h''
      exact hbL (show u - 1 ∈ Ioo b t₀ from ⟨by linarith, by linarith⟩)
        (show G (u - 1) ∈ A by rwa [hper.sub_eq])
  obtain ⟨u, hu, he⟩ := (isCompact_Icc.image hG).isClosed.closure_subset_iff.2 hout h
  obtain ⟨k, hk⟩ := hinj _ _ he.symm
  have hk0 : (0 : ℝ) < k := by linarith [hu.1, show t₀ < a from ha]
  have hk1 : (k : ℝ) < 1 := by linarith [hu.2, show b < t₀ from hb]
  norm_cast at hk0 hk1
  omega

/-- A connected part of a simple closed curve that fills both sides next to a point off it is all
the rest of the curve. -/
theorem range_diff_singleton_subset_of_sides (hG : Continuous G) (hper : Periodic G 1)
    (hinj : ∀ s t, G s = G t → ∃ k : ℤ, t = s + k) (hA : IsPreconnected A) (hsub : A ⊆ range G)
    (ht : G t₀ ∉ A) (hR : ∀ᶠ t in 𝓝[>] t₀, G t ∈ A) (hL : ∀ᶠ t in 𝓝[<] t₀, G t ∈ A) :
    range G \ {G t₀} ⊆ A := by
  rintro q ⟨hq, hne⟩
  obtain ⟨u, hu, rfl⟩ := (hper.image_Ioc one_pos t₀).symm.subset hq
  have hu' : u < t₀ + 1 := hu.2.lt_of_ne fun h => hne (by rw [h, hper]; rfl)
  obtain ⟨x, hxA, hx⟩ := (hR.and (Ioo_mem_nhdsGT hu.1)).exists
  obtain ⟨z, hzA, hz⟩ := (hL.and (Ioo_mem_nhdsLT (sub_right_lt_of_lt_add hu'))).exists
  exact ((ordConnected_times_of_isPreconnected hG hper hinj hA hsub ht).out
    ⟨hxA, hx.1, hx.2.trans hu'⟩
    ⟨show G (z + 1) ∈ A by rwa [hper], by linarith [hz.1, hu.1], by linarith [hz.2]⟩
    ⟨hx.2.le, by linarith [hz.1]⟩).1

end Canon
