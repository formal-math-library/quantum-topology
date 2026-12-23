/-
Tests for the maxima of a link.
-/
import Canon.Knot.LinkBridgeNumber
import Canon.Lemmas.Knot.BridgeNumberInvariance
import Canon.Lemmas.Links2.Knot.HeightMaxima
import Canon.Published2.HeightMaxima

/-!
# Tests for `Published2.HeightMaxima.maxima`

* The maxima of a parametrized link are the local maxima along its components; so the bridge number
  of a link is the least number of maxima of a Morse link that is isotopic to it.
* The maxima of two disjoint links are those of the one and those of the other.
* A vertical circle has one maximum, its highest point.
* A circle in a horizontal plane is no Morse knot: all its points are maxima.
-/

namespace Published2.HeightMaximaSanity

open Set Filter Topology HeightMaxima
open scoped Manifold

section Links

variable {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)

/-- The maxima of a parametrized link are the local maxima of the height along its components. -/
theorem maxima_carrier : maxima L.carrier = ⋃ i, Knot.heightMaxima (L.component i) :=
  HeightMaxima.maxima_carrier L

/-- The bridge number of a link is the least number of maxima of a Morse link that is isotopic to
it. -/
theorem linkBridgeNumber_eq : Knot.linkBridgeNumber L =
    sInf {b : ℕ | ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB L' ∧ L'.IsMorse ∧ (maxima L'.carrier).encard = b} := by
  simp only [maxima_carrier]
  rfl

end Links

/-- The maxima of two disjoint closed sets are those of the one and those of the other. -/
theorem maxima_union {K K' : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsClosed K) (hK' : IsClosed K')
    (h : Disjoint K K') : maxima (K ∪ K') = maxima K ∪ maxima K' := by
  have key : ∀ {A B : Set (EuclideanSpace ℝ (Fin 3))}, IsClosed B → Disjoint A B → ∀ p ∈ A,
      𝓝[A ∪ B] p = 𝓝[A] p := fun {A B} hB hAB p hp => by
    have h1 : p ∉ closure B := by
      rw [hB.closure_eq]
      exact disjoint_left.1 hAB hp
    rw [nhdsWithin_union, notMem_closure_iff_nhdsWithin_eq_bot.1 h1, sup_bot_eq]
  ext p
  constructor
  · rintro ⟨hp | hp, hmax⟩
    · exact Or.inl ⟨hp, by rwa [IsLocalMaxOn, key hK' h p hp] at hmax⟩
    · exact Or.inr ⟨hp, by rwa [IsLocalMaxOn, union_comm, key hK h.symm p hp] at hmax⟩
  · rintro (⟨hp, hmax⟩ | ⟨hp, hmax⟩)
    · exact ⟨Or.inl hp, by rwa [IsLocalMaxOn, key hK' h p hp]⟩
    · exact ⟨Or.inr hp, by rwa [IsLocalMaxOn, union_comm, key hK h.symm p hp]⟩

/-- The vertical unit circle has one maximum, its highest point. -/
theorem maxima_verticalCircle :
    maxima {q | q 1 = 0 ∧ q 0 ^ 2 + q 2 ^ 2 = 1} = {!₂[0, 0, 1]} := by
  have h : (Knot.unknot.mapEquiv (Knot.rotX (Real.pi / 2))).carrier =
      {q | q 1 = 0 ∧ q 0 ^ 2 + q 2 ^ 2 = 1} := by
    ext q
    constructor
    · intro hq
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
      rw [Subsingleton.elim i 0, Knot.mapEquiv_rotX_unknot_apply]
      exact ⟨rfl, Real.cos_sq_add_sin_sq t⟩
    · rintro ⟨h1, h2⟩
      refine mem_iUnion.2 ⟨0, Complex.arg ⟨q 0, q 2⟩, ?_⟩
      have h3 : ‖(⟨q 0, q 2⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, h2, Real.sqrt_one]
      rw [Knot.mapEquiv_rotX_unknot_apply, Complex.cos_arg (norm_ne_zero_iff.1 (h3 ▸ one_ne_zero)),
        Complex.sin_arg, h3]
      ext j
      fin_cases j <;> simp [h1]
  rw [← h, maxima_carrier, ← Knot.heightMaxima_rotX_unknot]
  refine Subset.antisymm (iUnion_subset fun i => ?_) (subset_iUnion_of_subset 0 fun _ hp => hp)
  rw [Subsingleton.elim i 0]
  exact fun _ hp => hp

/-- All points of a horizontal circle are maxima. -/
theorem maxima_horizontalCircle :
    maxima {q | q 2 = 0 ∧ q 0 ^ 2 + q 1 ^ 2 = 1} = {q | q 2 = 0 ∧ q 0 ^ 2 + q 1 ^ 2 = 1} :=
  sep_eq_self_iff_mem_true.2 fun _ hp => eventually_nhdsWithin_of_forall fun _ hq =>
    (hq.1.trans hp.1.symm).le

end Published2.HeightMaximaSanity
