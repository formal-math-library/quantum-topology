import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.LeftRight
import Mathlib.Data.Finset.Max

/-!
# Jumps of square roots on the line

A map to the circle with continuous square, continuous near a point apart from the point itself,
has limits from both sides; the sign of the jump is `1` when they agree and `-1` when they are
opposite. For a map with square `1` the signs of the jumps between two parameters multiply to
the product of the values at the two.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon

variable {X : Type*}

open Classical in
/-- The sign of the jump of a map along a filter: `1` if it has a limit, `-1` if it has none. -/
def jumpSign (f : X → Circle) (l : Filter X) : Circle := if ∃ b, Tendsto f l (𝓝 b) then 1 else -1

lemma neg_one_ne_one_circle : (-1 : Circle) ≠ 1 := fun h => by
  have := congrArg (fun z : Circle => (z : ℂ).re) h
  norm_num at this

lemma jumpSign_of_tendsto {f : X → Circle} {l : Filter X} {b : Circle} (h : Tendsto f l (𝓝 b)) :
    jumpSign f l = 1 :=
  if_pos ⟨b, h⟩

lemma jumpSign_eq_one_iff {f : X → Circle} {l : Filter X} :
    jumpSign f l = 1 ↔ ∃ b, Tendsto f l (𝓝 b) := by
  refine ⟨fun h => ?_, fun ⟨b, hb⟩ => jumpSign_of_tendsto hb⟩
  by_contra hn
  rw [jumpSign, if_neg hn] at h
  exact neg_one_ne_one_circle h

lemma jumpSign_eq_one_or (f : X → Circle) (l : Filter X) :
    jumpSign f l = 1 ∨ jumpSign f l = -1 := by
  rw [jumpSign]; split <;> simp

lemma jumpSign_map {Y : Type*} (f : X → Circle) (g : Y → X) (l : Filter Y) :
    jumpSign f (map g l) = jumpSign (f ∘ g) l := by
  simp only [jumpSign, tendsto_map'_iff]
  congr

/-- A point of the circle with square one is `1` or `-1`. -/
lemma circle_eq_one_or_eq_neg_one {u : Circle} (h : u ^ 2 = 1) : u = 1 ∨ u = -1 := by
  rcases sq_eq_one_iff.1 (by rw [← Circle.coe_pow, h, Circle.coe_one] : (u : ℂ) ^ 2 = 1) with e | e
  · exact Or.inl (Circle.ext e)
  · exact Or.inr (Circle.ext (by rw [e, Circle.coe_neg, Circle.coe_one]))

/-- On a preconnected set a continuous map to the circle with square one is constant. -/
lemma eq_of_isPreconnected_of_sq_eq_one [TopologicalSpace X] {f : X → Circle} {S : Set X}
    (hS : IsPreconnected S) (hf : ContinuousOn f S) (hsq : ∀ x ∈ S, f x ^ 2 = 1) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) : f x = f y := by
  have : DiscreteTopology ↥({1, -1} : Set Circle) := inferInstance
  exact hS.constant_of_mapsTo (T := {1, -1}) (isDiscrete_iff_discreteTopology.2 this) hf
    (fun u hu => circle_eq_one_or_eq_neg_one (hsq u hu)) hx hy

variable {f : ℝ → Circle} {t : ℝ}

/-- A map with square continuous at a point, continuous on a side of it, has a limit from that
side, a square root of its square at the point. -/
lemma exists_tendsto_side (hsq : ContinuousAt (fun u => f u ^ 2) t) {s : Set ℝ}
    (hs : ∀ δ > 0, IsPreconnected (s ∩ Metric.ball t δ))
    (hev : ∀ᶠ u in 𝓝[s] t, ContinuousAt f u) :
    ∃ σ : Circle, σ ^ 2 = 1 ∧ Tendsto f (𝓝[s] t) (𝓝 (σ * f t)) := by
  rcases (𝓝[s] t).eq_or_neBot with h | _
  · exact ⟨1, one_pow 2, by rw [h]; exact tendsto_bot⟩
  let h : ℝ → Circle := fun u => Circle.exp (((f u ^ 2 / f t ^ 2 : Circle) : ℂ).arg / 2)
  have hquot : ContinuousAt (fun u => ((f u ^ 2 / f t ^ 2 : Circle) : ℂ)) t :=
    continuous_subtype_val.continuousAt.comp (hsq.div_const' (f t ^ 2))
  have hone : ((f t ^ 2 / f t ^ 2 : Circle) : ℂ) = 1 := by rw [div_self', Circle.coe_one]
  have hslit : ∀ᶠ u in 𝓝 t, ((f u ^ 2 / f t ^ 2 : Circle) : ℂ) ∈ Complex.slitPlane :=
    hquot.eventually_mem (Complex.isOpen_slitPlane.mem_nhds
      (by rw [hone]; exact Complex.one_mem_slitPlane))
  have hh : Tendsto h (𝓝[s] t) (𝓝 1) := by
    have h1 : ContinuousAt h t := Circle.exp.continuous.continuousAt.comp
      ((ContinuousAt.comp (Complex.continuousAt_arg
        (by rw [hone]; exact Complex.one_mem_slitPlane)) hquot).div_const 2)
    have e : h t = 1 := by simp [h]
    exact e ▸ h1.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hev.and
    (hslit.filter_mono nhdsWithin_le_nhds))
  have hsqg : ∀ u, (f u / (f t * h u)) ^ 2 = 1 := fun u => by
    have e : h u ^ 2 = f u ^ 2 / f t ^ 2 := by
      simp only [h, sq, ← Circle.exp_add, add_halves, Circle.exp_arg]
    rw [div_pow, mul_pow, e, mul_div_cancel, div_self']
  have hne : (s ∩ Metric.ball t δ).Nonempty :=
    Filter.nonempty_of_mem (inter_mem_nhdsWithin s (Metric.ball_mem_nhds t hδ))
  obtain ⟨u₀, hu₀⟩ := hne
  have hcont : ContinuousOn (fun u => f u / (f t * h u)) (s ∩ Metric.ball t δ) := fun u hu => by
    obtain ⟨hfu, hsl⟩ := hball ⟨hu.2, hu.1⟩
    refine (hfu.div' (continuousAt_const.mul (Circle.exp.continuous.continuousAt.comp
      ((ContinuousAt.comp (f := fun v => ((f v ^ 2 / f t ^ 2 : Circle) : ℂ))
        (Complex.continuousAt_arg hsl) ?_).div_const 2)))).continuousWithinAt
    exact continuous_subtype_val.continuousAt.comp ((hfu.pow 2).div_const' (f t ^ 2))
  refine ⟨f u₀ / (f t * h u₀), hsqg u₀, ?_⟩
  have hlim : Tendsto (fun u => f u₀ / (f t * h u₀) * (f t * h u)) (𝓝[s] t)
      (𝓝 (f u₀ / (f t * h u₀) * f t)) := by
    simpa using (hh.const_mul (f t)).const_mul (f u₀ / (f t * h u₀))
  refine hlim.congr' ?_
  filter_upwards [inter_mem_nhdsWithin s (Metric.ball_mem_nhds t hδ)] with u hu
  rw [eq_of_isPreconnected_of_sq_eq_one (hs δ hδ) hcont (fun v _ => hsqg v) hu₀ hu,
    div_mul_cancel]

lemma isPreconnected_Iio_inter_ball (t δ : ℝ) : IsPreconnected (Iio t ∩ Metric.ball t δ) :=
  ((convex_Iio t).inter (Real.ball_eq_Ioo t δ ▸ convex_Ioo _ _)).isPreconnected

lemma isPreconnected_Ioi_inter_ball (t δ : ℝ) : IsPreconnected (Ioi t ∩ Metric.ball t δ) :=
  ((convex_Ioi t).inter (Real.ball_eq_Ioo t δ ▸ convex_Ioo _ _)).isPreconnected

/-- The limits from the two sides, and the sign of the jump in terms of them. -/
lemma exists_tendsto_sides (hsq : ContinuousAt (fun u => f u ^ 2) t)
    (hev : ∀ᶠ u in 𝓝[≠] t, ContinuousAt f u) :
    ∃ σ ρ : Circle, σ ^ 2 = 1 ∧ ρ ^ 2 = 1 ∧ Tendsto f (𝓝[<] t) (𝓝 (σ * f t)) ∧
      Tendsto f (𝓝[>] t) (𝓝 (ρ * f t)) ∧ jumpSign f (𝓝[≠] t) = σ * ρ := by
  rw [← nhdsLT_sup_nhdsGT, eventually_sup] at hev
  obtain ⟨σ, hσ, hl⟩ := exists_tendsto_side hsq (fun δ _ => isPreconnected_Iio_inter_ball t δ) hev.1
  obtain ⟨ρ, hρ, hr⟩ := exists_tendsto_side hsq (fun δ _ => isPreconnected_Ioi_inter_ball t δ) hev.2
  refine ⟨σ, ρ, hσ, hρ, hl, hr, ?_⟩
  rcases eq_or_ne σ ρ with rfl | hne
  · rw [← sq, hσ]
    exact jumpSign_of_tendsto (nhdsLT_sup_nhdsGT t ▸ hl.sup hr)
  · have hno : ¬∃ b, Tendsto f (𝓝[≠] t) (𝓝 b) := fun ⟨b, hb⟩ => by
      rw [← nhdsLT_sup_nhdsGT, tendsto_sup] at hb
      exact hne (mul_right_cancel ((tendsto_nhds_unique hl hb.1).trans
        (tendsto_nhds_unique hr hb.2).symm))
    rw [jumpSign, if_neg hno]
    rcases circle_eq_one_or_eq_neg_one hσ with rfl | rfl <;>
      rcases circle_eq_one_or_eq_neg_one hρ with rfl | rfl <;> simp_all

/-- Signs of jumps multiply. -/
lemma jumpSign_mul {e : ℝ → Circle} (he : ∀ u, e u ^ 2 = 1)
    (hec : ∀ᶠ u in 𝓝[≠] t, ContinuousAt e u) (hsq : ContinuousAt (fun u => f u ^ 2) t)
    (hev : ∀ᶠ u in 𝓝[≠] t, ContinuousAt f u) :
    jumpSign (fun u => e u * f u) (𝓝[≠] t) = jumpSign e (𝓝[≠] t) * jumpSign f (𝓝[≠] t) := by
  obtain ⟨σ, ρ, -, -, hl, hr, hj⟩ := exists_tendsto_sides hsq hev
  obtain ⟨σ', ρ', -, -, hl', hr', hj'⟩ :=
    exists_tendsto_sides (f := e) (t := t) (by simp only [he]; exact continuousAt_const) hec
  obtain ⟨α, β, -, -, hl₂, hr₂, hj₂⟩ := exists_tendsto_sides (f := fun u => e u * f u) (t := t)
    (by simp only [mul_pow, he, one_mul]; exact hsq)
    (by filter_upwards [hec, hev] with u h1 h2 using h1.mul h2)
  have ha : α = σ' * σ := by
    have := tendsto_nhds_unique hl₂ (hl'.mul hl)
    rwa [show σ' * e t * (σ * f t) = σ' * σ * (e t * f t) by ac_rfl, mul_right_cancel_iff] at this
  have hb : β = ρ' * ρ := by
    have := tendsto_nhds_unique hr₂ (hr'.mul hr)
    rwa [show ρ' * e t * (ρ * f t) = ρ' * ρ * (e t * f t) by ac_rfl, mul_right_cancel_iff] at this
  rw [hj, hj', hj₂, ha, hb]
  ac_rfl

/-- The signs of the jumps of a map with square one between two parameters multiply to the
product of its values at the two. -/
theorem prod_jumpSign {e : ℝ → Circle} (he : ∀ u, e u ^ 2 = 1) (D : Finset ℝ) :
    ∀ a b : ℝ, a ≤ b → (∀ u ∈ D, u ∈ Ioo a b) →
      (∀ u ∈ Icc a b, u ∉ D → ContinuousAt e u) →
        ∏ u ∈ D, jumpSign e (𝓝[≠] u) = e a * e b := by
  refine Finset.induction_on_max D ?_ ?_
  · intro a b hab _ hc
    rw [Finset.prod_empty, eq_of_isPreconnected_of_sq_eq_one isPreconnected_Icc
      (fun u hu => (hc u hu (Finset.notMem_empty u)).continuousWithinAt) (fun u _ => he u)
      (left_mem_Icc.2 hab) (right_mem_Icc.2 hab), ← sq, he]
  · intro t D hlt ih a b hab hD hc
    obtain ⟨hat, htb⟩ := hD t (Finset.mem_insert_self t D)
    obtain ⟨c, hac, hDc, hct⟩ : ∃ c, a ≤ c ∧ (∀ u ∈ D, u < c) ∧ c < t := by
      have hne : (insert a D).Nonempty := Finset.insert_nonempty a D
      have hm : (insert a D).max' hne < t := (Finset.max'_lt_iff _ hne).2 fun u hu => by
        rcases Finset.mem_insert.1 hu with rfl | h
        exacts [hat, hlt u h]
      obtain ⟨c, hc₁, hc₂⟩ := exists_between hm
      exact ⟨c, (Finset.le_max' _ a (Finset.mem_insert_self a D)).trans hc₁.le,
        fun u hu => (Finset.le_max' _ u (Finset.mem_insert_of_mem hu)).trans_lt hc₁, hc₂⟩
    have hnot : t ∉ D := fun h => lt_irrefl t (hlt t h)
    have hcont : ∀ u ∈ Icc c b, u ≠ t → ContinuousAt e u := fun u hu hne =>
      hc u ⟨hac.trans hu.1, hu.2⟩ fun h => by
        rcases Finset.mem_insert.1 h with rfl | h
        · exact hne rfl
        · exact (hDc u h).not_ge hu.1
    have hl : Tendsto e (𝓝[<] t) (𝓝 (e c)) := tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsLT hct] with u hu
      exact eq_of_isPreconnected_of_sq_eq_one (S := Ico c t) isPreconnected_Ico
        (fun v hv => (hcont v ⟨hv.1, hv.2.le.trans htb.le⟩ hv.2.ne).continuousWithinAt)
        (fun v _ => he v) ⟨le_rfl, hct⟩ ⟨hu.1.le, hu.2⟩)
    have hr : Tendsto e (𝓝[>] t) (𝓝 (e b)) := tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT htb] with u hu
      exact eq_of_isPreconnected_of_sq_eq_one (S := Ioc t b) isPreconnected_Ioc
        (fun v hv => (hcont v ⟨hct.le.trans hv.1.le, hv.2⟩ hv.1.ne').continuousWithinAt)
        (fun v _ => he v) ⟨htb, le_rfl⟩ ⟨hu.1, hu.2.le⟩)
    have hjump : jumpSign e (𝓝[≠] t) = e c * e b := by
      obtain ⟨σ, ρ, -, -, hl', hr', hj⟩ := exists_tendsto_sides (f := e) (t := t)
        (by simp only [he]; exact continuousAt_const) (by
          filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hct htb)] with u hne hu using hcont u hu hne)
      rw [hj, tendsto_nhds_unique hl hl', tendsto_nhds_unique hr hr',
        show σ * e t * (ρ * e t) = σ * ρ * (e t * e t) by ac_rfl, ← sq (e t), he, mul_one]
    rw [Finset.prod_insert hnot, hjump, ih a c hac
      (fun u hu => ⟨(hD u (Finset.mem_insert_of_mem hu)).1, hDc u hu⟩)
      (fun u hu hu' => hc u ⟨hu.1, hu.2.trans (hct.le.trans htb.le)⟩ fun h => by
        rcases Finset.mem_insert.1 h with rfl | h
        · exact hu.2.not_gt hct
        · exact hu' h),
      show e c * e b * (e a * e c) = e a * e b * (e c * e c) by ac_rfl, ← sq (e c), he, mul_one]

end Canon
