/-
Moving a side of a triangle across the triangle.
-/
import Canon.Other.Proofs.Lemmas.Manifold.PL.PointPush
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Convex.Hull

/-!
# Triangle moves

A PL homeomorphism of space, the identity outside a given neighbourhood of a triangle, carries one
side of the triangle to the other two and leaves fixed finitely many segments that meet the
triangle in the ends of that side only.  It is the push of the midpoint of the side to the opposite
vertex in a thin double pyramid.

## Main results

* `HandleCalculus.Shadow.exists_triangleMove`: the homeomorphism.
-/

noncomputable section

open Set Filter Topology
open Canon (IsPiecewiseAffineOn)

namespace HandleCalculus.Shadow

/-- The rules of the thin double pyramid over a triangle, in the coordinates along the side, along
the median and across the plane: a choice of two signs and of an end of the median. -/
def pyramidRule (η : ℝ) (i : Fin 2 × Fin 2 × Fin 2) (x : Fin 3 → ℝ) : ℝ :=
  ![1, -1] i.1 * x 0 + ![1 / η, -(1 / η)] i.2.1 * x 2 + ![1 / (1 + η), -(1 / η)] i.2.2 * x 1

/-- Below one in all rules means close to the standard triangle. -/
theorem mem_of_forall_pyramidRule_lt {η : ℝ} (hη : 0 < η) {x : Fin 3 → ℝ}
    (h : ∀ i, pyramidRule η i x < 1) :
    |x 2| < η ∧ -η < x 1 ∧ |x 0| + x 1 < 1 + η := by
  have key : ∀ e f g, ![1, -1] e * x 0 + ![1 / η, -(1 / η)] f * x 2 +
      ![1 / (1 + η), -(1 / η)] g * x 1 < 1 := fun e f g => h (e, f, g)
  have h1 : 0 < 1 / η := by positivity
  have h2 : 0 < 1 / (1 + η) := by positivity
  have hmid : |x 0| + |x 2| / η + max (x 1 / (1 + η)) (-(x 1) / η) < 1 := by
    have a := key 0 0 0
    have b := key 0 0 1
    have c := key 0 1 0
    have d := key 0 1 1
    have a' := key 1 0 0
    have b' := key 1 0 1
    have c' := key 1 1 0
    have d' := key 1 1 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at a b c d a' b' c' d'
    rcases abs_choice (x 0) with e | e <;> rcases abs_choice (x 2) with f | f <;>
      rcases max_choice (x 1 / (1 + η)) (-(x 1) / η) with g | g <;>
      rw [e, f, g] <;> ring_nf at a b c d a' b' c' d' ⊢ <;> linarith
  have hw : 0 ≤ |x 2| / η := by positivity
  have hm : 0 ≤ max (x 1 / (1 + η)) (-(x 1) / η) := by
    rcases le_total 0 (x 1) with e | e
    · exact le_max_of_le_left (div_nonneg e (by linarith))
    · exact le_max_of_le_right (div_nonneg (by linarith) hη.le)
  refine ⟨?_, ?_, ?_⟩
  · have : |x 2| / η < 1 := by linarith [abs_nonneg (x 0)]
    rwa [div_lt_one hη] at this
  · have : -(x 1) / η < 1 := (le_max_right _ _).trans_lt (by linarith [abs_nonneg (x 0)])
    rw [div_lt_one hη] at this
    linarith
  · have hB : x 1 / (1 + η) < 1 - |x 0| := by
      linarith [le_max_left (x 1 / (1 + η)) (-(x 1) / η)]
    rw [div_lt_iff₀ (by linarith)] at hB
    nlinarith [abs_nonneg (x 0)]

/-- A compact set off the standard triangle is off the thin pyramid. -/
theorem eventually_exists_pyramidRule_of_disjoint {K : Set (Fin 3 → ℝ)} (hK : IsCompact K)
    (h : ∀ x ∈ K, ¬(x 2 = 0 ∧ 0 ≤ x 1 ∧ |x 0| + x 1 ≤ 1)) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x ∈ K, ∃ i, 1 ≤ pyramidRule η i x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  let G : (Fin 3 → ℝ) → ℝ := fun x => max (max |x 2| (-(x 1))) (|x 0| + x 1 - 1)
  have hG : Continuous G := by fun_prop
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne hG.continuousOn
  have hpos : 0 < G z := by
    by_contra hle
    rw [not_lt, max_le_iff, max_le_iff] at hle
    exact h z hz ⟨abs_nonpos_iff.1 hle.1.1, by linarith [hle.1.2], by linarith [hle.2]⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hpos)] with η hη hηG x hx
  by_contra! hall
  obtain ⟨h1, h2, h3⟩ := mem_of_forall_pyramidRule_lt hη hall
  have : G x < G z :=
    (max_lt (max_lt h1 (by linarith)) (by linarith) : G x < η).trans hηG
  exact not_le_of_gt this (hmin hx)

/-- A half line from an end of the side that leaves the standard triangle is off the thin
pyramid. -/
theorem eventually_exists_pyramidRule_of_ray {e : Fin 2} {d : Fin 3 → ℝ}
    (h : ¬(d 2 = 0 ∧ 0 ≤ d 1 ∧ ![1, -1] e * d 0 + d 1 ≤ 0)) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ r : ℝ, 0 ≤ r → ∀ x : Fin 3 → ℝ,
      x = Pi.single 0 (![1, -1] e) + r • d → ∃ i, 1 ≤ pyramidRule η i x := by
  have hval : ∀ η : ℝ, ∀ f g, ∀ r : ℝ, ∀ x : Fin 3 → ℝ,
      x = Pi.single 0 (![1, -1] e) + r • d →
      pyramidRule η (e, f, g) x = 1 + r * pyramidRule η (e, f, g) d := by
    rintro η f g r x rfl
    fin_cases e <;> simp [pyramidRule] <;> ring
  suffices ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ f g, 0 ≤ pyramidRule η (e, f, g) d by
    filter_upwards [this] with η ⟨f, g, hfg⟩ r hr x hx
    exact ⟨(e, f, g), by rw [hval η f g r x hx]; nlinarith⟩
  set α := ![1, -1] e * d 0 with hα
  have hinv : ∀ c : ℝ, 0 < c → ∀ b : ℝ, ∀ᶠ η in 𝓝[>] (0 : ℝ), b ≤ c / η := fun c hc b =>
    ((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop hc).eventually (eventually_ge_atTop b)
      |>.mono fun η hη => by rwa [div_eq_mul_inv]
  by_cases h2 : d 2 = 0
  · by_cases h1 : d 1 < 0
    · filter_upwards [hinv (-(d 1)) (by linarith) (-α)] with η hη
      refine ⟨0, 1, ?_⟩
      simp only [pyramidRule, Matrix.cons_val_zero, Matrix.cons_val_one, h2, mul_zero, add_zero,
        ← hα]
      have : -(1 / η) * d 1 = -(d 1) / η := by ring
      linarith
    · have hgt : 0 < α + d 1 := by
        by_contra hle
        exact h ⟨h2, not_lt.1 h1, not_lt.1 hle⟩
      have hcont : ContinuousAt (fun η : ℝ => α + 1 / (1 + η) * d 1) 0 :=
        by fun_prop (disch := norm_num)
      have hpos : (0 : ℝ) < (fun η : ℝ => α + 1 / (1 + η) * d 1) 0 := by simpa using hgt
      filter_upwards [nhdsWithin_le_nhds (hcont.tendsto.eventually_const_lt hpos)] with η hη
      exact ⟨0, 0, by simp [pyramidRule, h2, ← hα] at hη ⊢; linarith⟩
  · filter_upwards [hinv |d 2| (abs_pos.2 h2) (|α| + |d 1|), self_mem_nhdsWithin] with η hη hpos
    rcases lt_or_gt_of_ne h2 with hn | hn
    · refine ⟨1, 0, ?_⟩
      simp only [pyramidRule, Matrix.cons_val_zero, Matrix.cons_val_one, ← hα]
      have h3 : -(1 / η) * d 2 = |d 2| / η := by rw [abs_of_neg hn]; ring
      have h4 : -|d 1| ≤ 1 / (1 + η) * d 1 := by
        have h0 : 0 < η := hpos
        have : 1 / (1 + η) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        have : 0 < 1 / (1 + η) := by positivity
        nlinarith [abs_nonneg (d 1), neg_abs_le (d 1)]
      linarith [neg_abs_le α]
    · refine ⟨0, 0, ?_⟩
      simp only [pyramidRule, Matrix.cons_val_zero, ← hα]
      have h3 : 1 / η * d 2 = |d 2| / η := by rw [abs_of_pos hn]; ring
      have h4 : -|d 1| ≤ 1 / (1 + η) * d 1 := by
        have h0 : 0 < η := hpos
        have : 1 / (1 + η) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        have : 0 < 1 / (1 + η) := by positivity
        nlinarith [abs_nonneg (d 1), neg_abs_le (d 1)]
      linarith [neg_abs_le α]

/-- A segment that meets the standard triangle in the ends of its base only is off the thin
pyramid. -/
theorem eventually_exists_pyramidRule_of_segment {p q : Fin 3 → ℝ}
    (h : ∀ x ∈ segment ℝ p q, x 2 = 0 → 0 ≤ x 1 → |x 0| + x 1 ≤ 1 →
      x = Pi.single 0 1 ∨ x = Pi.single 0 (-1)) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x ∈ segment ℝ p q, ∃ i, 1 ≤ pyramidRule η i x := by
  have hend : ∀ e : Fin 2, Pi.single 0 (![1, -1] e) ∈ segment ℝ p q → ∀ z ∈ segment ℝ p q,
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ r ∈ Icc (0 : ℝ) 1, ∀ x : Fin 3 → ℝ,
        x = Pi.single 0 (![1, -1] e) + r • (z - Pi.single 0 (![1, -1] e)) →
          ∃ i, 1 ≤ pyramidRule η i x := by
    intro e he z hz
    set a : Fin 3 → ℝ := Pi.single 0 (![1, -1] e) with ha
    by_cases hza : z = a
    · filter_upwards [self_mem_nhdsWithin] with η hη r _ x hx
      refine ⟨(e, 0, 0), ?_⟩
      rw [hx, hza, sub_self, smul_zero, add_zero, ha]
      fin_cases e <;> simp [pyramidRule]
    have hs : ∀ r ∈ Icc (0 : ℝ) 1, a + r • (z - a) ∈ segment ℝ p q := fun r hr => by
      refine (convex_segment p q).segment_subset he hz ?_
      rw [segment_eq_image']
      exact ⟨r, hr, rfl⟩
    refine (eventually_exists_pyramidRule_of_ray (e := e) (d := z - a) ?_).mono
      fun η hη r hr x hx => hη r hr.1 x hx
    rintro ⟨h2, h1, h0⟩
    -- a short piece lies in the triangle
    have hsign : ![1, -1] e = (1 : ℝ) ∨ ![1, -1] e = (-1 : ℝ) := by fin_cases e <;> simp
    have hc : Continuous fun r : ℝ => (a + r • (z - a)) 0 := by fun_prop
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ ![1, -1] e * (a + r • (z - a)) 0 := by
      refine nhdsWithin_le_nhds ?_
      refine ((continuous_const.mul hc).tendsto 0).eventually (Ici_mem_nhds ?_)
      rcases hsign with e' | e' <;> simp [ha, e']
    obtain ⟨r, hr0, hr1, hr2⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      ((eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds one_pos)).and hev)).exists
    have hr0' : (0 : ℝ) < r := hr0
    have hz2 : z 2 = 0 := by simpa [ha] using h2
    have hz1 : 0 ≤ z 1 := by simpa [ha] using h1
    have habs : |(a + r • (z - a)) 0| + (a + r • (z - a)) 1 ≤ 1 := by
      have hrew : |(a + r • (z - a)) 0| = ![1, -1] e * (a + r • (z - a)) 0 := by
        rcases hsign with hσ | hσ <;> simp only [hσ, one_mul, neg_mul] at hr2 ⊢
        · exact abs_of_nonneg hr2
        · exact abs_of_nonpos (by linarith)
      rw [hrew]
      rcases hsign with hσ | hσ <;> simp [ha, hσ] at h0 ⊢ <;> nlinarith
    have hx := h _ (hs r ⟨hr0'.le, hr1⟩) (by simp [ha, hz2])
      (by simp [ha]; nlinarith) habs
    have hne : a + r • (z - a) ≠ a := fun e' => hza (sub_eq_zero.1
      ((smul_eq_zero.1 (add_eq_left.1 e')).resolve_left hr0'.ne'))
    rcases hsign with hσ | hσ <;> rcases hx with e' | e'
    · exact hne (e'.trans (by rw [ha, hσ]))
    · rw [e', hσ] at hr2; simp at hr2; linarith
    · rw [e', hσ] at hr2; simp at hr2; linarith
    · exact hne (e'.trans (by rw [ha, hσ]))
  by_cases hA : ∃ e : Fin 2, Pi.single 0 (![1, -1] e) ∈ segment ℝ p q
  · obtain ⟨e, he⟩ := hA
    filter_upwards [hend e he p (left_mem_segment ℝ p q), hend e he q (right_mem_segment ℝ p q)]
      with η hp hq x hx
    set a : Fin 3 → ℝ := Pi.single 0 (![1, -1] e)
    have hx' : x ∈ segment ℝ a p ∪ segment ℝ a q := by
      rw [← convexHull_pair] at hx
      rw [segment_symm ℝ a p]
      obtain ⟨α', β', hα', hβ', hab, e1⟩ := he
      obtain rfl : α' = 1 - β' := by linarith
      rw [convexHull_pair, segment_eq_image] at hx
      obtain ⟨r, ⟨hr0, hr1⟩, rfl⟩ := hx
      rcases le_total r β' with hr | hr
      · refine Or.inl ?_
        rw [segment_eq_image]
        rcases eq_or_lt_of_le hβ' with hb | hb
        · exact ⟨0, by simp, by simp [show r = 0 by linarith]⟩
        refine ⟨r / β', ⟨by positivity, (div_le_one hb).2 hr⟩, ?_⟩
        rw [← e1, ← sub_eq_zero]
        match_scalars <;> field_simp <;> ring
      · refine Or.inr ?_
        rw [segment_eq_image]
        rcases eq_or_lt_of_le hα' with hb | hb
        · exact ⟨1, by simp, by simp [show r = 1 by linarith]⟩
        refine ⟨(r - β') / (1 - β'), ⟨div_nonneg (by linarith) hα',
          (div_le_one hb).2 (by linarith)⟩, ?_⟩
        rw [← e1, ← sub_eq_zero]
        match_scalars <;> field_simp <;> ring
    rcases hx' with hx' | hx' <;> rw [segment_eq_image'] at hx' <;> obtain ⟨r, hr, rfl⟩ := hx'
    exacts [hp r hr _ rfl, hq r hr _ rfl]
  · refine eventually_exists_pyramidRule_of_disjoint ?_ fun x hx ⟨h2, h1, h0⟩ => hA ?_
    · rw [← convexHull_pair]
      exact (toFinite {p, q}).isCompact_convexHull (𝕜 := ℝ)
    · rcases h x hx h2 h1 h0 with rfl | rfl
      exacts [⟨0, by simpa using hx⟩, ⟨1, by simpa using hx⟩]

/-- **A triangle move.**  Near a triangle `a b c` a PL homeomorphism of space carries the halves of
the side `a b` onto the other sides, and fixes given segments that meet the triangle in `a` and
`b` only. -/
theorem exists_triangleMove {a b c : Fin 3 → ℝ} (hind : LinearIndependent ℝ ![b - a, c - a])
    {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) (htri : convexHull ℝ {a, b, c} ⊆ U) {ι : Type*}
    [Finite ι] (p q : ι → Fin 3 → ℝ)
    (hmeet : ∀ i, segment ℝ (p i) (q i) ∩ convexHull ℝ {a, b, c} ⊆ {a, b}) :
    ∃ G : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsPiecewiseAffineOn G univ ∧
      IsPiecewiseAffineOn G.symm univ ∧ (∀ x ∉ U, G x = x) ∧
      (∀ i, ∀ x ∈ segment ℝ (p i) (q i), G x = x) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, G (AffineMap.lineMap a ((1 / 2 : ℝ) • (a + b)) r) =
          AffineMap.lineMap a c r ∧
        G (AffineMap.lineMap ((1 / 2 : ℝ) • (a + b)) b r) = AffineMap.lineMap c b r := by
  classical
  set m : Fin 3 → ℝ := (1 / 2 : ℝ) • (a + b) with hm
  -- coordinates
  have hind' : LinearIndependent ℝ ![b - m, c - m] := by
    rw [LinearIndependent.pair_iff] at hind ⊢
    intro s t hst
    obtain ⟨e1, e2⟩ := hind (s / 2 - t / 2) t (by
      rw [← hst, hm]; module)
    exact ⟨by linarith, e2⟩
  obtain ⟨n, hn⟩ := exists_linearIndependent_snoc_of_lt_finrank hind'
    (by simp : 2 < Module.finrank ℝ (Fin 3 → ℝ))
  let B := basisOfLinearIndependentOfCardEqFinrank hn (by simp)
  let L : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) := B.equivFun.toContinuousLinearEquiv
  have hB : ∀ x : Fin 3 → ℝ, L.symm x = x 0 • (b - m) + x 1 • (c - m) + x 2 • n := fun x => by
    change B.equivFun.symm x = _
    rw [B.equivFun_symm_apply, Fin.sum_univ_three]
    simp [B]
  let φ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) := (Homeomorph.addRight (-m)).trans L.toHomeomorph
  have hφs : ∀ y, φ.symm y = m + (y 0 • (b - m) + y 1 • (c - m) + y 2 • n) := fun y => by
    rw [← hB]
    apply φ.injective
    simp [φ]
  have hφ : ∀ x (y : Fin 3 → ℝ), x = m + (y 0 • (b - m) + y 1 • (c - m) + y 2 • n) → φ x = y :=
    fun x y e => by rw [e, ← hφs, φ.apply_symm_apply]
  have hφa : φ a = Pi.single 0 (-1) := hφ _ _ (by simp [hm]; module)
  have hφb : φ b = Pi.single 0 1 := hφ _ _ (by simp [hm])
  -- the triangle in coordinates
  have htr : ∀ y : Fin 3 → ℝ, y 2 = 0 → 0 ≤ y 1 → |y 0| + y 1 ≤ 1 →
      φ.symm y ∈ convexHull ℝ {a, b, c} := by
    intro y h2 h1 h0
    have := abs_le.1 (show |y 0| ≤ 1 - y 1 by linarith)
    have key := (convex_convexHull ℝ {a, b, c}).sum_mem (t := Finset.univ)
      (w := ![(1 - y 1 - y 0) / 2, (1 - y 1 + y 0) / 2, y 1]) (z := ![a, b, c])
      (fun i _ => by fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three]; ring)
      (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp))
    convert key using 1
    rw [hφs, Fin.sum_univ_three, h2]
    simp [hm]
    module
  have hseg : ∀ x y : Fin 3 → ℝ, φ '' segment ℝ x y = segment ℝ (φ x) (φ y) := fun x y => by
    have e : ⇑φ = ⇑((L.toLinearEquiv.toLinearMap.toAffineMap).comp
        (AffineEquiv.constVAdd ℝ (Fin 3 → ℝ) (-m)).toAffineMap) := by
      funext z
      simp [φ, add_comm]
    rw [e]
    exact image_segment ℝ _ x y
  -- the height of the pyramid
  obtain ⟨R, hR⟩ : ∃ R, ∀ y : Fin 3 → ℝ, |y 2| < 1 → -1 < y 1 → |y 0| + y 1 < 2 → ‖y‖ ≤ R :=
    ⟨3, fun y h2 h1 h0 => (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => by
      have := abs_lt.1 h2; have := abs_nonneg (y 0)
      rw [Real.norm_eq_abs, abs_le]
      fin_cases i <;> simp <;> constructor <;>
        linarith [neg_abs_le (y 0), le_abs_self (y 0)]⟩
  have hK : IsCompact (Metric.closedBall (0 : Fin 3 → ℝ) R ∩ φ.symm ⁻¹' Uᶜ) :=
    (isCompact_closedBall _ _).inter_right ((hU.isClosed_compl).preimage φ.symm.continuous)
  have hev1 := eventually_exists_pyramidRule_of_disjoint hK
    fun y hy ⟨h2, h1, h0⟩ => hy.2 (htri (htr y h2 h1 h0))
  have hev2 : ∀ i, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ x ∈ segment ℝ (φ (p i)) (φ (q i)), ∃ j, 1 ≤ pyramidRule η j x := by
    refine fun i => eventually_exists_pyramidRule_of_segment fun y hy h2 h1 h0 => ?_
    rw [← hseg] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hx' := htr _ h2 h1 h0
    rw [φ.symm_apply_apply] at hx'
    rcases hmeet i ⟨hx, hx'⟩ with rfl | rfl
    exacts [Or.inr hφa, Or.inl hφb]
  obtain ⟨η, hηK, hηseg, hη0, hη1⟩ := (hev1.and ((eventually_all.2 hev2).and
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds one_pos))))).exists
  have hη : 0 < η := hη0
  -- the pyramid
  let ρ : Fin 2 × Fin 2 × Fin 2 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun i =>
    (![1, -1] : Fin 2 → ℝ) i.1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 +
      ![1 / η, -(1 / η)] i.2.1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2 +
      ![1 / (1 + η), -(1 / η)] i.2.2 •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1
  let l : Fin 2 × Fin 2 × Fin 2 → (Fin 3 → ℝ) →ᴬ[ℝ] ℝ := fun i =>
    ContinuousAffineMap.const ℝ (Fin 3 → ℝ) (1 : ℝ) -
      ((ρ i).comp (L : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ)).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ (Fin 3 → ℝ) (ρ i (L m))
  have hl : ∀ i x, l i x = 1 - pyramidRule η i (φ x) := fun i x => by
    have : L (x + -m) = L x - L m := by rw [map_add, map_neg, sub_eq_add_neg]
    simp [l, ρ, φ, pyramidRule, this]
    ring
  have hcell : ∀ x, (∀ i, 0 < l i x) → x ∈ U ∧ ‖φ x‖ ≤ R := fun x hx => by
    have h := mem_of_forall_pyramidRule_lt hη (x := φ x) fun i => by linarith [hx i, hl i x]
    have hnorm := hR _ (h.1.trans hη1) (by linarith) (by linarith)
    refine ⟨?_, hnorm⟩
    by_contra hxU
    obtain ⟨i, hi⟩ := hηK (φ x) ⟨mem_closedBall_zero_iff.2 hnorm, by simpa using hxU⟩
    linarith [hx i, hl i x]
  have hφm : φ m = 0 := hφ _ _ (by simp)
  have hφc : φ c = Pi.single 1 1 := hφ _ _ (by simp)
  have hlm : ∀ i, l i m = 1 := fun i => by simp [hl, hφm, pyramidRule]
  have hlc : ∀ i, l i c = 1 - ![1 / (1 + η), -(1 / η)] i.2.2 := fun i => by
    simp [hl, hφc, pyramidRule]
  have hlc0 : ∀ i, 0 < l i c := fun i => by
    rw [hlc]
    have : 1 / (1 + η) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have : 0 < 1 / η := by positivity
    obtain ⟨_, _, g⟩ := i
    fin_cases g <;> simp at * <;> linarith [inv_pos.2 hη]
  obtain ⟨G, hG, -, hPA, hPA', hfix, -⟩ := Canon.exists_pointPushes (κ := Unit)
    (l := fun _ => l) (q := fun _ => m) (q' := fun _ => c) (fun _ i => by rw [hlm]; exact one_pos)
    (fun _ i => hlc0 i) (fun _ _ _ _ _ => rfl) fun _ => by
      refine ((isCompact_closedBall (0 : Fin 3 → ℝ) R).image φ.symm.continuous).isBounded.subset
        fun x hx => ⟨φ x, mem_closedBall_zero_iff.2 (hcell x hx).2, φ.symm_apply_apply x⟩
  refine ⟨G, hPA, hPA', fun x hx => hfix x fun _ => ?_, fun i x hx => hfix x fun _ => ?_,
    fun r hr => ?_⟩
  · by_contra! h
    exact hx (hcell x h).1
  · obtain ⟨j, hj⟩ := hηseg i (φ x) (hseg _ _ ▸ mem_image_of_mem φ hx)
    exact ⟨j, by rw [hl]; linarith⟩
  -- the side is carried to the other two
  have hpush : ∀ x, φ x = Pi.single 0 (φ x 0) → |φ x 0| ≤ 1 →
      G x = x + (1 - |φ x 0|) • (c - m) := by
    intro x hx habs
    rw [hG, Canon.pushes]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    have hval : ∀ i, l i x = 1 - ![1, -1] i.1 * φ x 0 := fun i => by
      rw [hl, hx]; simp [pyramidRule]
    rw [Canon.pushWeight_eq (t := 1 - |φ x 0|) (fun i => by rw [hlm]; exact one_pos) (by linarith)
      (fun i => ?_) ?_]
    · rcases abs_choice (φ x 0) with e | e
      · exact ⟨(0, 0, 0), by rw [hlm, mul_one, hval, e]; simp⟩
      · exact ⟨(1, 0, 0), by rw [hlm, mul_one, hval, e]; simp⟩
    · rw [hlm, mul_one, hval]
      obtain ⟨e, _, _⟩ := i
      fin_cases e <;> simp <;> linarith [le_abs_self (φ x 0), neg_abs_le (φ x 0)]
  constructor
  · have hφx : φ (AffineMap.lineMap a m r) = Pi.single 0 (r - 1) :=
      hφ _ _ (by simp [AffineMap.lineMap_apply_module, hm]; module)
    rw [hpush _ (by rw [hφx]; simp) (by rw [hφx]; simp [abs_le]; constructor <;> linarith [hr.1, hr.2])]
    rw [hφx, Pi.single_eq_same, abs_of_nonpos (by linarith [hr.2]),
      AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
    module
  · have hφx : φ (AffineMap.lineMap m b r) = Pi.single 0 r :=
      hφ _ _ (by simp [AffineMap.lineMap_apply_module, hm]; module)
    rw [hpush _ (by rw [hφx]; simp) (by rw [hφx]; simp [abs_le]; constructor <;> linarith [hr.1, hr.2])]
    rw [hφx, Pi.single_eq_same, abs_of_nonneg hr.1,
      AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
    module

end HandleCalculus.Shadow
