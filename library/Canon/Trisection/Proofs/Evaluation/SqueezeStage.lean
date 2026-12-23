/-
A stage of the squeeze at which all crossings are as at its end.
-/
import Canon.Trisection.Proofs.Evaluation.CrossingCompleteness
import Canon.Trisection.Proofs.Evaluation.CrossingOrder

/-!
# A stage near the end of the squeeze

At some stage of the squeeze every crossing is near its pair of places on the arcs, has the sign
and the order along the strands found at the end, and there are no others.

## Main definitions

* `HandleCalculus.IsArcPoints.IsSqueezeStage`: the properties of such a stage.

## Main results

* `HandleCalculus.IsArcPoints.exists_squeezeStage`: there is one.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology Real

namespace HandleCalculus

open Canon.Link (planeCross)

/-- An offset below one is taken once on either half circle. -/
theorem exists_dotPlaces {x : ℝ} (hx : |x| < 1) : ∃ θ : Bool → ℝ,
    (∀ o, dotOffset (2 * π * θ o) = x) ∧
      θ false ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ θ true ∈ Ioo (3 / 4 : ℝ) (5 / 4) ∧
      Real.cos (2 * π * θ false) < 0 ∧ 0 < Real.cos (2 * π * θ true) ∧
      ∀ t, dotOffset (2 * π * t) = x → ∃ o, ∃ z : ℤ, t = θ o + z := by
  obtain ⟨⟨s, hs, hs'⟩, u, hu, hu'⟩ := exists_dotOffset_eq hx
  refine ⟨fun o => bif o then u else s, by rintro (_ | _) <;> assumption, hs, hu, ?_, ?_,
    fun t ht => ?_⟩
  · rcases mem_dotHalf_of_abs_lt ⟨hs.1, by linarith [hs.2]⟩ (hs'.symm ▸ hx) with ⟨-, hc⟩ | ⟨hc, -⟩
    · show Real.cos (2 * π * s) < 0
      linarith
    · linarith [hc.1.1, hs.2]
  · rcases mem_dotHalf_of_abs_lt ⟨by linarith [hu.1], hu.2.le⟩ (hu'.symm ▸ hx) with
      ⟨hc, -⟩ | ⟨-, hc⟩
    · linarith [hc.1.2, hu.1]
    · show 0 < Real.cos (2 * π * u)
      linarith
  · set z : ℤ := ⌈t - 5 / 4⌉
    have h1 : t - z ∈ Ioc (1 / 4 : ℝ) (5 / 4) :=
      ⟨by linarith [Int.ceil_lt_add_one (t - 5 / 4)], by linarith [Int.le_ceil (t - 5 / 4)]⟩
    have h2 : dotOffset (2 * π * (t - z)) = x := by
      rw [← ht]
      simp [dotOffset, mul_sub, mul_comm (2 * π) (z : ℝ), Real.sin_sub_int_mul_two_pi,
        Real.cos_sub_int_mul_two_pi]
    rcases mem_dotHalf_of_abs_lt h1 (h2.symm ▸ hx) with ⟨hm, -⟩ | ⟨hm, -⟩
    · refine ⟨false, z, ?_⟩
      have := strictAntiOn_dotOffset.injOn hm
        ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hs'.symm ▸ hx⟩ (h2.trans hs'.symm)
      show t = s + z
      linarith
    · refine ⟨true, z, ?_⟩
      have := strictMonoOn_dotOffset.injOn hm
        ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, hu'.symm ▸ hx⟩ (h2.trans hu'.symm)
      show t = u + z
      linarith

namespace IsArcPoints

variable {n : ℕ} {P : PlumbingCharts n} {M : Canon.Link} {A B : Type*}
  {pa : A → Fin M.numComponents × ℝ} {ha : A → Fin n}
  {pb : B → Fin M.numComponents × ℝ} {hb : B → Fin n}

/-- At the stage `e`, counted from the end, the crossings at the parameters `tp` and `td` of the
pairs and of the places `θ` of the circles are as at the end, each within `η` of its places. -/
structure IsSqueezeStage (h : IsArcPoints P M pa ha pb hb) (θ : A → Bool → ℝ)
    (tp : A → B → ℝ × ℝ) (td : A → Bool → ℝ × ℝ) (e η : ℝ) : Prop where
  mem : e ∈ Ioo (0 : ℝ) (1 / 4)
  offset_eq : ∀ a o, dotOffset (2 * π * θ a o) = (belowCoord P M pa ha a (pa a).2).1
  mem_false : ∀ a, θ a false ∈ Ioo (1 / 4 : ℝ) (3 / 4)
  mem_true : ∀ a, θ a true ∈ Ioo (3 / 4 : ℝ) (5 / 4)
  pair : ∀ a b, ha a = hb b →
    shadowPoint (P.squeeze (1 - e) (M.curve (pb b).1 (tp a b).2)) =
      shadowPoint (P.squeeze (1 - e) (M.curve (pa a).1 (tp a b).1)) ∧
    M.curve (pa a).1 (tp a b).1 2 < M.curve (pb b).1 (tp a b).2 2 ∧
    planeCross (deriv (fun s => shadowPoint (P.squeeze (1 - e) (M.curve (pb b).1 s))) (tp a b).2)
      (deriv (fun t => shadowPoint (P.squeeze (1 - e) (M.curve (pa a).1 t))) (tp a b).1) ≠ 0 ∧
    (0 < planeCross
        (deriv (fun s => shadowPoint (P.squeeze (1 - e) (M.curve (pb b).1 s))) (tp a b).2)
        (deriv (fun t => shadowPoint (P.squeeze (1 - e) (M.curve (pa a).1 t))) (tp a b).1) ↔
      0 < belowSlope P M pa ha a * aboveSlope P M pb hb b)
  dot : ∀ a o,
    shadowPoint (P.dot (1 - e) (ha a) (td a o).2) =
      shadowPoint (P.squeeze (1 - e) (M.curve (pa a).1 (td a o).1)) ∧
    (if o then P.dot (1 - e) (ha a) (td a o).2 2 < M.curve (pa a).1 (td a o).1 2
      else M.curve (pa a).1 (td a o).1 2 < P.dot (1 - e) (ha a) (td a o).2 2) ∧
    planeCross (deriv (fun s => shadowPoint (P.dot (1 - e) (ha a) s)) (td a o).2)
      (deriv (fun t => shadowPoint (P.squeeze (1 - e) (M.curve (pa a).1 t))) (td a o).1) ≠ 0 ∧
    (0 < planeCross (deriv (fun s => shadowPoint (P.dot (1 - e) (ha a) s)) (td a o).2)
      (deriv (fun t => shadowPoint (P.squeeze (1 - e) (M.curve (pa a).1 t))) (td a o).1) ↔
      (o = false ↔ belowSlope P M pa ha a < 0))
  complete_pair : ∀ i j j' t s, M.curve j t ∈ P.over i 2 → M.curve j' s ∈ P.over i 2 →
    M.curve j t 2 < P.level i → P.level i < M.curve j' s 2 →
    shadowPoint (P.squeeze (1 - e) (M.curve j t)) =
      shadowPoint (P.squeeze (1 - e) (M.curve j' s)) →
    ∃ a b, ha a = i ∧ hb b = i ∧ (pa a).1 = j ∧ (pb b).1 = j' ∧
      ∃ z z' : ℤ, t = (tp a b).1 + z ∧ s = (tp a b).2 + z'
  complete_dot : ∀ i j t s, M.curve j t ∈ P.over i 2 → M.curve j t 2 < P.level i →
    shadowPoint (P.squeeze (1 - e) (M.curve j t)) = shadowPoint (P.dot (1 - e) i s) →
    ∃ a o, ha a = i ∧ (pa a).1 = j ∧ ∃ z z' : ℤ, t = (td a o).1 + z ∧ s = (td a o).2 + z'
  lt_below : ∀ a b b', ha a = hb b → ha a = hb b' →
    belowSlope P M pa ha a * (aboveCoord P M pb hb b (pb b).2).2 <
      belowSlope P M pa ha a * (aboveCoord P M pb hb b' (pb b').2).2 →
    (tp a b).1 < (tp a b').1
  lt_above : ∀ b a a', ha a = hb b → ha a' = hb b →
    aboveSlope P M pb hb b * (belowCoord P M pa ha a (pa a).2).1 <
      aboveSlope P M pb hb b * (belowCoord P M pa ha a' (pa a').2).1 →
    (tp a b).2 < (tp a' b).2
  pair_lt_dot : ∀ a b o, ha a = hb b →
    (0 < belowSlope P M pa ha a → (tp a b).1 < (td a o).1) ∧
      (belowSlope P M pa ha a < 0 → (td a o).1 < (tp a b).1)
  dot_lt_dot : ∀ a, (0 < belowSlope P M pa ha a → (td a false).1 < (td a true).1) ∧
    (belowSlope P M pa ha a < 0 → (td a true).1 < (td a false).1)
  near_pair : ∀ a b, ha a = hb b → |(tp a b).1 - (pa a).2| < η ∧ |(tp a b).2 - (pb b).2| < η
  near_dot : ∀ a o, |(td a o).1 - (pa a).2| < η ∧ |(td a o).2 - θ a o| < η
  margin : ∀ x, (Sum.elim pa pb x).2 < 1 - 2 * η
  apart : ∀ x y, (Sum.elim pa pb x).1 = (Sum.elim pa pb y).1 →
    (Sum.elim pa pb x).2 < (Sum.elim pa pb y).2 →
      (Sum.elim pa pb x).2 + 2 * η < (Sum.elim pa pb y).2
  margin_dot : ∀ a o, θ a o ∈ Ioo (1 / 4 + η) (5 / 4 - η)
  apart_dot : ∀ a o a' o', θ a o < θ a' o' → θ a o + 2 * η < θ a' o'

/-- Some stage near the end of the squeeze has all these properties. -/
theorem exists_squeezeStage [Finite A] [Finite B] (h : IsArcPoints P M pa ha pb hb) :
    ∃ θ tp td e η, 0 < η ∧ h.IsSqueezeStage θ tp td e η := by
  classical
  have hθex : ∀ a, ∃ θ : Bool → ℝ,
      (∀ o, dotOffset (2 * π * θ o) = (belowCoord P M pa ha a (pa a).2).1) ∧
        θ false ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ θ true ∈ Ioo (3 / 4 : ℝ) (5 / 4) ∧
        Real.cos (2 * π * θ false) < 0 ∧ 0 < Real.cos (2 * π * θ true) ∧
        ∀ t, dotOffset (2 * π * t) = (belowCoord P M pa ha a (pa a).2).1 →
          ∃ o, ∃ z : ℤ, t = θ o + z := fun a => exists_dotPlaces (h.below_spec a).2.2.2
  choose θ hoff hfalse htrue hcf hct hroots using hθex
  have hp := fun a b => h.exists_pairBranch a b
  choose φ hφ0 hφ hφz hφu using hp
  have hdt := fun a o => h.exists_dotBranch a (hoff a o)
  choose ψ hψ0 hψ hψz hψu using hdt
  -- a radius separating the places
  have hzero : ∀ r : ℝ, Tendsto (fun η : ℝ => r + 2 * η) (𝓝 0) (𝓝 r) := fun r =>
    (continuous_const.add (continuous_const.mul continuous_id)).tendsto' _ _ (by simp)
  have hη : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧
      (∀ x, (Sum.elim pa pb x).2 < 1 - 2 * η) ∧
      (∀ x y, (Sum.elim pa pb x).1 = (Sum.elim pa pb y).1 →
        (Sum.elim pa pb x).2 < (Sum.elim pa pb y).2 →
          (Sum.elim pa pb x).2 + 2 * η < (Sum.elim pa pb y).2) ∧
      (∀ a o, θ a o ∈ Ioo (1 / 4 + η) (5 / 4 - η)) ∧
      ∀ a o a' o', θ a o < θ a' o' → θ a o + 2 * η < θ a' o' := by
    refine eventually_and.2 ⟨self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds ?_⟩
    refine eventually_and.2 ⟨eventually_all.2 fun x => ?_, eventually_and.2 ⟨eventually_all.2 fun x =>
      eventually_all.2 fun y => ?_, eventually_and.2 ⟨eventually_all.2 fun a =>
        eventually_all.2 fun o => ?_, eventually_all.2 fun a => eventually_all.2 fun o =>
          eventually_all.2 fun a' => eventually_all.2 fun o' => ?_⟩⟩⟩
    · filter_upwards [(hzero _).eventually (eventually_lt_nhds (h.mem_Ico x).2)] with η hη
      linarith
    · by_cases hlt : (Sum.elim pa pb x).2 < (Sum.elim pa pb y).2
      · filter_upwards [(hzero _).eventually (eventually_lt_nhds hlt)] with η hη _ _ using hη
      · exact .of_forall fun η _ h' => absurd h' hlt
    · have hm : θ a o ∈ Ioo (1 / 4 : ℝ) (5 / 4) := by
        cases o
        · exact ⟨(hfalse a).1, by linarith [(hfalse a).2]⟩
        · exact ⟨by linarith [(htrue a).1], (htrue a).2⟩
      filter_upwards [eventually_lt_nhds (show (0 : ℝ) < θ a o - 1 / 4 by linarith [hm.1]),
        eventually_lt_nhds (show (0 : ℝ) < 5 / 4 - θ a o by linarith [hm.2])] with η h1 h2
      exact ⟨by linarith, by linarith⟩
    · by_cases hlt : θ a o < θ a' o'
      · filter_upwards [(hzero _).eventually (eventually_lt_nhds hlt)] with η hη _ using hη
      · exact .of_forall fun η h' => absurd h' hlt
  obtain ⟨η, hη0, hm, hap, hmd, hapd⟩ := hη.exists
  -- values along a strand below
  have hvalB : ∀ a b, ∀ᶠ e in 𝓝 0, (belowCoord P M pa ha a (φ a b e).1).2 =
      e * (aboveCoord P M pb hb b (φ a b e).2).2 := fun a b => (hφz a b).mono fun e he => by
    simp only [pairEquation, Prod.mk_eq_zero, sub_eq_zero] at he
    exact he.1
  have hlimB : ∀ a b, Tendsto (fun e => (aboveCoord P M pb hb b (φ a b e).2).2) (𝓝 0)
      (𝓝 (aboveCoord P M pb hb b (pb b).2).2) := fun a b =>
    (Tendsto.comp (g := aboveCoord P M pb hb b) (y := 𝓝 (pb b).2)
      (IsPlumbed.contDiffAt_coord (h.above_spec b).1).continuousAt (hφ a b).snd_nhds).snd_nhds
  have hvalD : ∀ a o, ∀ᶠ e in 𝓝 0, (belowCoord P M pa ha a (ψ a o e).1).2 =
      e * (3 / 2 * (1 - e) + Real.cos (2 * π * (ψ a o e).2) / 8) := fun a o =>
    (hψz a o).mono fun e he => by
      simp only [dotEquation, Prod.mk_eq_zero, sub_eq_zero] at he
      rw [he.1, dotShape]
      simp
  have hlimD : ∀ a o, Tendsto (fun e => 3 / 2 * (1 - e) + Real.cos (2 * π * (ψ a o e).2) / 8)
      (𝓝 0) (𝓝 (3 / 2 + Real.cos (2 * π * θ a o) / 8)) := fun a o => by
    have h1 : Tendsto (fun e : ℝ => 3 / 2 * (1 - e)) (𝓝 0) (𝓝 (3 / 2)) :=
      (continuous_const.mul (continuous_const.sub continuous_id)).tendsto' _ _ (by simp)
    exact h1.add (((show Continuous fun s => Real.cos (2 * π * s) / 8 by fun_prop).tendsto _).comp
      (hψ a o).snd_nhds)
  have hv1 : ∀ b, (aboveCoord P M pb hb b (pb b).2).2 < 1 := fun b =>
    (abs_lt.1 (h.above_spec b).2.2.2).2
  have hw : ∀ a o, 1 < 3 / 2 + Real.cos (2 * π * θ a o) / 8 := fun a o => by
    linarith [Real.neg_one_le_cos (2 * π * θ a o)]
  have hdot : ∀ a o, ∀ᶠ e in 𝓝[>] (0 : ℝ), _ := fun a o =>
    h.eventually_dotCrossing a (hoff a o) (hψ a o) (hψz a o)
  have hev : ∀ᶠ e in 𝓝[>] (0 : ℝ),
      h.IsSqueezeStage θ (fun a b => φ a b e) (fun a o => ψ a o e) e η := by
    have e1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Ioo (0 : ℝ) (1 / 4) := Ioo_mem_nhdsGT (by norm_num)
    have e2 := eventually_all.2 fun a => eventually_all.2 fun b =>
      eventually_imp_distrib_left.2 fun hab : ha a = hb b =>
        h.eventually_pairCrossing hab (hφ a b) (hφz a b)
    have e3 := eventually_all.2 fun a => eventually_all.2 fun o => hdot a o
    have e4 := eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun j' =>
      h.eventually_complete_pair φ (fun a b _ => hφu a b) i j j'
    have e5 := eventually_all.2 fun i => eventually_all.2 fun j =>
      h.eventually_complete_dot θ ψ hψu hroots i j
    have e6 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ a b b', belowSlope P M pa ha a *
          (aboveCoord P M pb hb b (pb b).2).2 <
        belowSlope P M pa ha a * (aboveCoord P M pb hb b' (pb b').2).2 →
          (φ a b e).1 < (φ a b' e).1 :=
      eventually_all.2 fun a => eventually_all.2 fun b => eventually_all.2 fun b' =>
        eventually_imp_distrib_left.2 fun hlt => h.eventually_lt_below a (hφ a b).fst_nhds
          (hφ a b').fst_nhds (hvalB a b) (hvalB a b') (hlimB a b) (hlimB a b') hlt
    have e7 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ b a a', aboveSlope P M pb hb b *
          (belowCoord P M pa ha a (pa a).2).1 <
        aboveSlope P M pb hb b * (belowCoord P M pa ha a' (pa a').2).1 →
          (φ a b e).2 < (φ a' b e).2 :=
      eventually_all.2 fun b => eventually_all.2 fun a => eventually_all.2 fun a' =>
        eventually_imp_distrib_left.2 fun hlt => h.eventually_lt_above b (hφ a b).snd_nhds
          (hφ a' b).snd_nhds ((hφz a b).mono fun e he => by
            simp only [pairEquation, Prod.mk_eq_zero, sub_eq_zero] at he
            exact he.2) ((hφz a' b).mono fun e he => by
            simp only [pairEquation, Prod.mk_eq_zero, sub_eq_zero] at he
            exact he.2)
          (Tendsto.comp (g := belowCoord P M pa ha a) (y := 𝓝 (pa a).2)
            (IsPlumbed.contDiffAt_coord (h.below_spec a).1).continuousAt
            (hφ a b).fst_nhds).fst_nhds
          (Tendsto.comp (g := belowCoord P M pa ha a') (y := 𝓝 (pa a').2)
            (IsPlumbed.contDiffAt_coord (h.below_spec a').1).continuousAt
            (hφ a' b).fst_nhds).fst_nhds hlt
    have e8 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ a b o,
        (0 < belowSlope P M pa ha a → (φ a b e).1 < (ψ a o e).1) ∧
          (belowSlope P M pa ha a < 0 → (ψ a o e).1 < (φ a b e).1) :=
      eventually_all.2 fun a => eventually_all.2 fun b => eventually_all.2 fun o =>
        eventually_and.2 ⟨eventually_imp_distrib_left.2 fun hs => h.eventually_lt_below a
            (hφ a b).fst_nhds (hψ a o).fst_nhds (hvalB a b) (hvalD a o) (hlimB a b) (hlimD a o)
            (mul_lt_mul_of_pos_left (by linarith [hv1 b, hw a o]) hs),
          eventually_imp_distrib_left.2 fun hs => h.eventually_lt_below a (hψ a o).fst_nhds
            (hφ a b).fst_nhds (hvalD a o) (hvalB a b) (hlimD a o) (hlimB a b)
            (mul_lt_mul_of_neg_left (by linarith [hv1 b, hw a o]) hs)⟩
    have e9 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ a,
        (0 < belowSlope P M pa ha a → (ψ a false e).1 < (ψ a true e).1) ∧
          (belowSlope P M pa ha a < 0 → (ψ a true e).1 < (ψ a false e).1) :=
      eventually_all.2 fun a =>
        eventually_and.2 ⟨eventually_imp_distrib_left.2 fun hs => h.eventually_lt_below a
            (hψ a false).fst_nhds (hψ a true).fst_nhds (hvalD a false) (hvalD a true)
            (hlimD a false) (hlimD a true)
            (mul_lt_mul_of_pos_left (by linarith [hcf a, hct a]) hs),
          eventually_imp_distrib_left.2 fun hs => h.eventually_lt_below a
            (hψ a true).fst_nhds (hψ a false).fst_nhds (hvalD a true) (hvalD a false)
            (hlimD a true) (hlimD a false)
            (mul_lt_mul_of_neg_left (by linarith [hcf a, hct a]) hs)⟩
    have near : ∀ {f : ℝ → ℝ} {r : ℝ}, Tendsto f (𝓝 0) (𝓝 r) →
        ∀ᶠ e in 𝓝[>] (0 : ℝ), |f e - r| < η := fun hf =>
      eventually_nhdsWithin_of_eventually_nhds
        ((Metric.tendsto_nhds.1 hf η hη0).mono fun e he => by rwa [Real.dist_eq] at he)
    have e10 := eventually_all.2 fun a => eventually_all.2 fun b =>
      (near (hφ a b).fst_nhds).and (near (hφ a b).snd_nhds)
    have e11 := eventually_all.2 fun a => eventually_all.2 fun o =>
      (near (hψ a o).fst_nhds).and (near (hψ a o).snd_nhds)
    filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
      with e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    refine ⟨h1, hoff, hfalse, htrue, h2, fun a o => ?_, h4, h5, fun a b b' _ _ => h6 a b b',
      fun b a a' _ _ => h7 b a a', fun a b o _ => h8 a b o, h9, fun a b _ => h10 a b, h11, hm, hap,
      hmd, hapd⟩
    obtain ⟨d1, d2, d3, d4⟩ := h3 a o
    refine ⟨d1, ?_, d3, d4.trans ?_⟩
    · cases o
      · rw [if_pos (hcf a)] at d2
        simpa using d2
      · rw [if_neg (hct a).asymm] at d2
        simpa using d2
    · cases o
      · simp [hcf a]
      · simp [(hct a).asymm]
  obtain ⟨e, he⟩ := hev.exists
  exact ⟨θ, _, _, e, η, hη0, he⟩

end IsArcPoints

end HandleCalculus
