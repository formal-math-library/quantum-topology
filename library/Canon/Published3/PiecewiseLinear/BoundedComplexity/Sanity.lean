import Canon.PL.Groupoid
import Canon.Published3.PiecewiseLinear.BoundedComplexity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Sign

/-!
# Tests of piecewise linear homeomorphisms of bounded complexity

* In finite dimension, the homeomorphisms that have complexity at most `N` for some `N` are the
  piecewise linear ones with bounded support.
* With no functional only the identity is left, and more functionals do no harm.
* A homeomorphism of the line that bends at three points has complexity at most `3`; a translation
  has no complexity, as its support is not bounded.
-/

namespace Published3

open Set Filter Topology
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E ≃ₜ E} {N : ℕ}

/-- If a homeomorphism agrees with an affine map on a cell of an arrangement of hyperplanes, then
its inverse agrees with an affine map on the image of the cell. -/
theorem exists_affineMap_symm {l : Fin N → E →ᵃ[ℝ] ℝ} {s : Fin N → SignType} {a : E →ᵃ[ℝ] E}
    (h : ∀ x, (∀ i, SignType.sign (l i x) = s i) → f x = a x) :
    ∃ b : E →ᵃ[ℝ] E, ∀ x, (∀ i, SignType.sign (l i x) = s i) → b (f x) = x := by
  by_cases hx₀ : ∃ x₀, ∀ i, SignType.sign (l i x₀) = s i
  swap
  · exact ⟨AffineMap.id ℝ E, fun x hx => absurd ⟨x, hx⟩ hx₀⟩
  obtain ⟨x₀, hx₀⟩ := hx₀
  let W : Submodule ℝ E := ⨅ (i) (_ : s i = 0), LinearMap.ker (l i).linear
  have hW (w : E) : w ∈ W ↔ ∀ i, s i = 0 → (l i).linear w = 0 := by
    simp [W, Submodule.mem_iInf]
  have hinj : LinearMap.ker (a.linear.domRestrict W) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨w, hw⟩ h0
    rw [hW] at hw
    have h0' : a.linear w = 0 := h0
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ i, SignType.sign (l i (t • w +ᵥ x₀)) = s i := by
      refine eventually_all.2 fun i => ?_
      by_cases hi : s i = 0
      · refine Eventually.of_forall fun t => ?_
        rw [AffineMap.map_vadd, map_smul, hw i hi, smul_zero, zero_vadd, hx₀ i]
      · have hne : l i x₀ ≠ 0 := fun h1 => hi (by rw [← hx₀ i, h1, sign_zero])
        have hc : ContinuousAt (fun t : ℝ => SignType.sign (l i (t • w +ᵥ x₀))) 0 := by
          have h2 : ContinuousAt (fun t : ℝ => l i (t • w +ᵥ x₀)) 0 := by
            simp only [AffineMap.map_vadd, map_smul]
            fun_prop
          refine ContinuousAt.comp (g := SignType.sign) ?_ h2
          simpa using continuousAt_sign_of_ne_zero hne
        have h3 := hc.eventually (isOpen_discrete {s i} |>.mem_nhds (by simp [hx₀ i]))
        exact (h3.filter_mono nhdsWithin_le_nhds)
    obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
    have h4 : f (t • w +ᵥ x₀) = f x₀ := by
      rw [h _ ht, h _ hx₀, AffineMap.map_vadd, map_smul, h0', smul_zero, zero_vadd]
    have h5 := f.injective h4
    have h6 : t • w = 0 := by simpa using h5
    exact Subtype.ext ((smul_eq_zero.1 h6).resolve_left ht0)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  refine ⟨(W.subtype ∘ₗ g).toAffineMap.comp (AffineMap.id ℝ E - AffineMap.const ℝ E (a x₀)) +
    AffineMap.const ℝ E x₀, fun x hx => ?_⟩
  have hxW : x - x₀ ∈ W := (hW _).2 fun i hi => by
    have h1 : l i x = 0 := sign_eq_zero_iff.1 ((hx i).trans hi)
    have h2 : l i x₀ = 0 := sign_eq_zero_iff.1 ((hx₀ i).trans hi)
    have := (l i).linearMap_vsub x x₀
    rw [h1, h2] at this
    simpa using this
  have h7 : g (a.linear (x - x₀)) = ⟨x - x₀, hxW⟩ := LinearMap.congr_fun hg ⟨x - x₀, hxW⟩
  have h8 : a x - a x₀ = a.linear (x - x₀) := (a.linearMap_vsub x x₀).symm
  rw [h x hx]
  show ((g (a x - a x₀) : W) : E) + x₀ = x
  rw [h8, h7]
  exact sub_add_cancel x x₀

/-- The cells of an arrangement of hyperplanes are convex. -/
theorem convex_signCell (l : Fin N → E →ᵃ[ℝ] ℝ) (s : Fin N → SignType) :
    Convex ℝ {x | ∀ i, SignType.sign (l i x) = s i} := by
  have h (i : Fin N) : Convex ℝ {x | SignType.sign (l i x) = s i} := by
    have h1 : Convex ℝ {y : ℝ | SignType.sign y = s i} := by
      rcases SignType.trichotomy (s i) with hi | hi | hi
      · rw [show {y : ℝ | SignType.sign y = s i} = Iio 0 from
          Set.ext fun y => by simp [hi, sign_eq_neg_one_iff]]
        exact convex_Iio 0
      · rw [show {y : ℝ | SignType.sign y = s i} = {0} from
          Set.ext fun y => by simp [hi, sign_eq_zero_iff]]
        exact convex_singleton 0
      · rw [show {y : ℝ | SignType.sign y = s i} = Ioi 0 from
          Set.ext fun y => by simp [hi, sign_eq_one_iff]]
        exact convex_Ioi 0
    exact h1.affine_preimage (l i)
  rw [Set.ofPred_forall]
  exact convex_iInter h

/-- Property. The piecewise linear homeomorphisms with bounded support are those of complexity at
most `N` for some `N`. -/
theorem exists_isPLOfComplexityLE_iff [FiniteDimensional ℝ E] :
    (∃ N, IsPLOfComplexityLE N f) ↔
      Bornology.IsBounded {x | f x ≠ x} ∧ f.toOpenPartialHomeomorph ∈ PL.plGroupoid 𝓘(ℝ, E) := by
  classical
  constructor
  · rintro ⟨N, hb, l, hl⟩
    choose a ha using hl
    choose b hb' using fun s => exists_affineMap_symm (f := f) (ha s)
    refine ⟨hb, PL.mem_plGroupoid.2 ⟨fun x _ => ?_, fun x _ => ?_⟩⟩
    · exact ⟨univ, univ_mem, Finset.univ.image a, fun y _ =>
        ⟨a fun i => SignType.sign (l i y), Finset.mem_image_of_mem a (Finset.mem_univ _),
          ha _ y fun i => rfl⟩⟩
    · refine ⟨univ, univ_mem, Finset.univ.image b, fun y _ =>
        ⟨b fun i => SignType.sign (l i (f.symm y)), Finset.mem_image_of_mem b (Finset.mem_univ _),
          ?_⟩⟩
      have := hb' (fun i => SignType.sign (l i (f.symm y))) (f.symm y) fun i => rfl
      rw [f.apply_symm_apply] at this
      exact this.symm
  · rintro ⟨hb, hf⟩
    obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    have hsel : ∃ A : Finset (E →ᵃ[ℝ] E),
        ∀ y ∈ Metric.closedBall (0 : E) R, ∃ a ∈ A, f y = a y := by
      have := FiniteDimensional.proper_real E
      refine (isCompact_closedBall (0 : E) R).induction_on ⟨∅, by simp⟩ ?_ ?_ fun x _ => ?_
      · exact fun s t hst ⟨A, hA⟩ => ⟨A, fun y hy => hA y (hst hy)⟩
      · rintro s t ⟨A, hA⟩ ⟨B, hB⟩
        refine ⟨A ∪ B, fun y hy => hy.elim (fun h => ?_) fun h => ?_⟩
        · obtain ⟨a, ha, h'⟩ := hA y h
          exact ⟨a, Finset.mem_union_left B ha, h'⟩
        · obtain ⟨a, ha, h'⟩ := hB y h
          exact ⟨a, Finset.mem_union_right A ha, h'⟩
      · obtain ⟨u, hu, A, hA⟩ := (PL.mem_plGroupoid.1 hf).1 x (mem_univ x)
        exact ⟨u, nhdsWithin_le_nhds hu, A, hA⟩
    obtain ⟨A, hA⟩ := hsel
    let B := insert (AffineMap.id ℝ E) A
    have hB (y : E) : ∃ a ∈ B, f y = a y := by
      by_cases hy : f y = y
      · exact ⟨AffineMap.id ℝ E, Finset.mem_insert_self _ _, hy⟩
      · obtain ⟨a, ha, h⟩ := hA y (hR hy)
        exact ⟨a, Finset.mem_insert_of_mem ha, h⟩
    let e := Fintype.equivFin (B × B × Fin (Module.finrank ℝ E))
    let l (k : Fin (Fintype.card (B × B × Fin (Module.finrank ℝ E)))) : E →ᵃ[ℝ] ℝ :=
      ((Module.finBasis ℝ E).coord (e.symm k).2.2).toAffineMap.comp
        ((e.symm k).1.1 - (e.symm k).2.1.1)
    refine ⟨_, hb, l, fun s => ?_⟩
    by_cases hx₀ : ∃ x₀, ∀ i, SignType.sign (l i x₀) = s i
    swap
    · exact ⟨AffineMap.id ℝ E, fun x hx => absurd ⟨x, hx⟩ hx₀⟩
    obtain ⟨x₀, hx₀⟩ := hx₀
    obtain ⟨a₀, ha₀, h₀⟩ := hB x₀
    have hsame {a : E →ᵃ[ℝ] E} (ha : a ∈ B) {x y : E} (hx : ∀ i, SignType.sign (l i x) = s i)
        (hy : ∀ i, SignType.sign (l i y) = s i) (h : a x = a₀ x) : a y = a₀ y := by
      refine (Module.finBasis ℝ E).ext_elem fun c => ?_
      have h1 := (hx (e (⟨a, ha⟩, ⟨a₀, ha₀⟩, c))).trans (hy (e (⟨a, ha⟩, ⟨a₀, ha₀⟩, c))).symm
      simp only [l, e.symm_apply_apply, AffineMap.coe_comp, Function.comp_apply,
        AffineMap.coe_sub, Pi.sub_apply, LinearMap.coe_toAffineMap, h, sub_self, map_zero,
        sign_zero] at h1
      have h2 := sign_eq_zero_iff.1 h1.symm
      rw [map_sub, sub_eq_zero] at h2
      exact h2
    refine ⟨a₀, fun x hx => ?_⟩
    by_contra hne
    obtain ⟨a, ha, hax⟩ := hB x
    have hcover : {x | ∀ i, SignType.sign (l i x) = s i} ⊆
        {y | f y = a₀ y} ∪ ⋃ b ∈ B.filter fun b => b x ≠ a₀ x, {y | f y = b y} := fun y hy => by
      obtain ⟨b, hb, hby⟩ := hB y
      by_cases h : b x = a₀ x
      · exact .inl (hby.trans (hsame hb hx hy h))
      · exact .inr (mem_iUnion₂.2 ⟨b, Finset.mem_filter.2 ⟨hb, h⟩, hby⟩)
    obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_closed_iff.1 (convex_signCell l s).isPreconnected
      _ _ (isClosed_eq f.continuous a₀.continuous_of_finiteDimensional)
      ((Finset.finite_toSet _).isClosed_biUnion fun b _ =>
        isClosed_eq f.continuous b.continuous_of_finiteDimensional) hcover ⟨x₀, hx₀, h₀⟩
      ⟨x, hx, mem_iUnion₂.2 ⟨a, Finset.mem_filter.2 ⟨ha, fun h => hne (hax.trans h)⟩, hax⟩⟩
    obtain ⟨b, hb, hbz⟩ := mem_iUnion₂.1 hz2
    rw [Finset.mem_coe, Finset.mem_filter] at hb
    exact hb.2 (hsame hb.1 hz hx (hbz.symm.trans hz1))

/-- Property. The complexity is a bound: a larger number of functionals does as well. -/
theorem IsPLOfComplexityLE.mono {M : ℕ} (h : IsPLOfComplexityLE M f) (hMN : M ≤ N) :
    IsPLOfComplexityLE N f := by
  obtain ⟨hb, l, hl⟩ := h
  refine ⟨hb, fun i => if hi : (i : ℕ) < M then l ⟨i, hi⟩ else 0, fun s => ?_⟩
  obtain ⟨a, ha⟩ := hl fun i => s (i.castLE hMN)
  exact ⟨a, fun x hx => ha x fun i => by simpa using hx (i.castLE hMN)⟩

/-- Value. Without functionals there is only the identity. -/
theorem isPLOfComplexityLE_zero_iff : IsPLOfComplexityLE 0 f ↔ f = Homeomorph.refl E := by
  constructor
  · rintro ⟨hb, l, hl⟩
    obtain ⟨a, ha⟩ := hl fun i => i.elim0
    replace ha (x : E) : f x = a x := ha x fun i => i.elim0
    obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    ext x
    by_contra hne
    change f x ≠ x at hne
    set v := f x - x with hv
    have hv0 : 0 < ‖v‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hfix (t : ℝ) (ht : (|R| + ‖x‖ + 1) / ‖v‖ ≤ t) : t • a.linear v + a x = t • v + x := by
      have h1 : f (t • v + x) = t • v + x := by
        by_contra h
        have h2 := mem_closedBall_zero_iff.1 (hR h)
        have h3 : ‖t • v‖ ≤ ‖t • v + x‖ + ‖x‖ := by
          simpa using norm_sub_le (t • v + x) x
        rw [norm_smul, Real.norm_eq_abs] at h3
        rw [div_le_iff₀ hv0] at ht
        have h4 := mul_le_mul_of_nonneg_right (le_abs_self t) hv0.le
        linarith [le_abs_self R]
      rw [← h1, ha, ← vadd_eq_add, ← vadd_eq_add, AffineMap.map_vadd, map_smul]
    have h1 := hfix _ le_rfl
    have h2 := hfix _ (le_add_of_nonneg_right zero_le_one)
    rw [add_smul, add_smul, one_smul, one_smul] at h2
    have h3 : a.linear v = v := by linear_combination (norm := module) h2 - h1
    rw [h3, add_right_inj] at h1
    exact hne ((ha x).trans h1)
  · rintro rfl
    exact ⟨by simp, fun i => i.elim0, fun _ => ⟨AffineMap.id ℝ E, fun _ _ => rfl⟩⟩

/-- The homeomorphism of the line that stretches `[0, 1]` to `[0, 2]`, compresses `[1, 3]` to
`[2, 3]` and fixes all other points. -/
noncomputable def threeBends : ℝ ≃ₜ ℝ where
  toFun x := max x (min (2 * x) ((x + 3) / 2))
  invFun y := min y (max (y / 2) (2 * y - 3))
  left_inv x := by
    simp only [max_def, min_def]
    split_ifs <;> linarith
  right_inv y := by
    simp only [max_def, min_def]
    split_ifs <;> linarith
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Example. It has complexity at most `3`: it bends at `0`, `1` and `3`. -/
theorem isPLOfComplexityLE_threeBends : IsPLOfComplexityLE 3 threeBends := by
  refine ⟨(Metric.isBounded_Icc 0 3).subset fun x hx => ?_,
    fun i => AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ (![0, 1, 3] i), fun s => ?_⟩
  · change max x (min (2 * x) ((x + 3) / 2)) ≠ x at hx
    rw [Ne, max_eq_left_iff, min_le_iff, not_or, not_le, not_le] at hx
    constructor <;> linarith [hx.1, hx.2]
  · have hs (x : ℝ) (hx : ∀ i, SignType.sign
        ((AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ (![0, 1, 3] i) : ℝ →ᵃ[ℝ] ℝ) x) = s i) :
        (s 0 = 1 ↔ 0 < x) ∧ (s 1 = 1 ↔ 1 < x) ∧ (s 2 = 1 ↔ 3 < x) := by
      simp [← hx, sign_eq_one_iff]
    let m (c d : ℝ) : ℝ →ᵃ[ℝ] ℝ := c • AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ d
    refine ⟨if s 0 = 1 then if s 1 = 1 then if s 2 = 1 then m 1 0 else m (1 / 2) (3 / 2) else
      m 2 0 else m 1 0, fun x hx => ?_⟩
    obtain ⟨h0, h1, h2⟩ := hs x hx
    simp only [h0, h1, h2]
    change max x (min (2 * x) ((x + 3) / 2)) = _
    simp only [max_def, min_def]
    split_ifs <;> simp [m] <;> linarith

/-- Non-example. A translation by a vector that is not zero moves all points. -/
theorem not_isPLOfComplexityLE_addRight {v : E} (hv : v ≠ 0) :
    ¬ IsPLOfComplexityLE N (Homeomorph.addRight v) := by
  rintro ⟨hb, -⟩
  have := nontrivial_of_ne v 0 hv
  refine NormedSpace.unbounded_univ ℝ E (hb.subset fun x _ => ?_)
  simpa using hv

end Published3
