import Canon.Other.Proofs.Lemmas.Knot.Chain.Flux
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.CubeCrossings
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.CubePush
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.FlowSet
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.OutsideFlux

/-!
# Cutting the flow at the cube

The flow of a graph that agrees with a drawing in a cube has the integrals of a chain off the open
cube plus the image of a family of arcs in the drawing, which has one rising arc at each of the
points over and under the crossings. The strands are cut at the finitely many parameters at which
they pass the top or the bottom of the cube and just before and after these points.

## Main statements

* `Canon.Skein.RibbonLinking.exists_cut`.
-/

noncomputable section

open Set Filter Function MeasureTheory CategoryTheory
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonLinking

open ChainLinking RibbonTangle

universe u v

/-- An interval is cut into finitely many at the points of a finite set inside it. -/
lemma exists_chain {A B : ℝ} (hAB : A < B) (C : Finset ℝ) :
    ∃ (n : ℕ) (c : ℕ → ℝ), StrictMono c ∧ c 0 = A ∧ c n = B ∧
      (∀ j < n, ∀ x ∈ C, x ∉ Ioo (c j) (c (j + 1))) ∧
      ∀ t ∈ Ioo A B, t ∉ C → ∃ j < n, t ∈ Ioo (c j) (c (j + 1)) := by
  classical
  set D := insert A (insert B (C.filter fun x => x ∈ Ioo A B)) with hDdef
  have hD : ∀ x ∈ D, x ∈ Icc A B := fun x hx => by
    simp only [hDdef, Finset.mem_insert, Finset.mem_filter] at hx
    rcases hx with rfl | rfl | ⟨-, h⟩
    exacts [left_mem_Icc.2 hAB.le, right_mem_Icc.2 hAB.le, Ioo_subset_Icc_self h]
  obtain ⟨n, hn⟩ : ∃ n, D.card = n + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Finset.card_pos.2 ⟨A, Finset.mem_insert_self _ _⟩)).symm⟩
  set emb := D.orderEmbOfFin hn
  have hmem : ∀ i, emb i ∈ Icc A B := fun i => hD _ (D.orderEmbOfFin_mem hn i)
  set c : ℕ → ℝ := fun j => if h : j < n + 1 then emb ⟨j, h⟩ else B + j with hcdef
  have hc : ∀ i : Fin (n + 1), c i = emb i := fun i => by
    simp only [hcdef]
    rw [dif_pos i.2]
  have hmono : StrictMono c := strictMono_nat_of_lt_succ fun j => by
    by_cases h : j + 1 < n + 1
    · simp only [hcdef, dif_pos h, dif_pos (show j < n + 1 by omega)]
      exact emb.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self j))
    · simp only [hcdef, dif_neg h]
      by_cases h' : j < n + 1
      · simp only [dif_pos h']
        have hj : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        linarith [(hmem ⟨j, h'⟩).2]
      · simp only [dif_neg h']
        push_cast
        linarith
  have hsurj : ∀ x ∈ D, ∃ i ≤ n, c i = x := fun x hx => by
    obtain ⟨i, rfl⟩ := (D.range_orderEmbOfFin hn).symm.le (Finset.mem_coe.2 hx)
    exact ⟨i, Nat.lt_succ_iff.1 i.2, hc i⟩
  have hcI : ∀ i ≤ n, c i ∈ Icc A B ∧ c i ∈ D := fun i hi => by
    rw [show c i = emb ⟨i, Nat.lt_succ_iff.2 hi⟩ from hc ⟨i, _⟩]
    exact ⟨hmem _, D.orderEmbOfFin_mem hn _⟩
  have h0 : c 0 = A := by
    obtain ⟨i, hi, e⟩ := hsurj A (Finset.mem_insert_self _ _)
    exact le_antisymm (e ▸ hmono.monotone (Nat.zero_le i)) (hcI 0 (Nat.zero_le n)).1.1
  have hlast : c n = B := by
    obtain ⟨i, hi, e⟩ := hsurj B (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    exact le_antisymm (hcI n le_rfl).1.2 (e ▸ hmono.monotone hi)
  refine ⟨n, c, hmono, h0, hlast, fun j hj x hx hx' => ?_, fun t ht htC => ?_⟩
  · obtain ⟨i, -, rfl⟩ := hsurj x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_filter.2 ⟨hx, (hcI j hj.le).1.1.trans_lt hx'.1,
        hx'.2.trans_le (hcI (j + 1) hj).1.2⟩)))
    have h1 := hmono.lt_iff_lt.1 hx'.1
    have h2 := hmono.lt_iff_lt.1 hx'.2
    omega
  · have key : ∀ i ≤ n, t < c i → ∃ j < i, t ∈ Ioo (c j) (c (j + 1)) := by
      intro i
      induction i with
      | zero => exact fun _ h => absurd (h0 ▸ h) ht.1.not_gt
      | succ i ih =>
        intro hi hlt
        rcases lt_trichotomy t (c i) with h | h | h
        · obtain ⟨j, hj, hjt⟩ := ih (by omega) h
          exact ⟨j, by omega, hjt⟩
        · have hmemD := (hcI i (by omega)).2
          simp only [hDdef, Finset.mem_insert, Finset.mem_filter] at hmemD
          rcases hmemD with h' | h' | ⟨h', -⟩
          · exact absurd (h.trans h') ht.1.ne'
          · exact absurd (h.trans h') ht.2.ne
          · exact absurd (h ▸ h') htC
        · exact ⟨i, Nat.lt_succ_self i, h, hlt⟩
    exact key n le_rfl (hlast.symm ▸ ht.2)

section Strand

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {T : Tangle κ Coupon}

/-- In the coordinates of a chart a strand has a velocity, which the chart carries to its speed. -/
lemma hasDerivWithinAt_chart {φ : V → V} {o : ManifoldOrientation (𝓡 3) V}
    (hφ : IsPositiveEmbedding o φ) (T : Tangle κ Coupon) {e : T.Strand} {t : ℝ}
    (ht : t ∈ T.domain e) (hx : T.curve e t ∈ range φ) :
    ∃ v, HasDerivWithinAt (invFun φ ∘ T.curve e) v (T.domain e) t ∧
      fderiv ℝ φ (invFun φ (T.curve e t)) v = speed T e t := by
  have h1 := ((contDiffAt_invFun hφ hx).differentiableAt (by simp)).comp_differentiableWithinAt t
    (differentiableWithinAt_curve T e ht)
  refine ⟨_, h1.hasDerivWithinAt, ?_⟩
  have h2 := ((FrameParity.contDiff_of_isPositiveEmbedding hφ).differentiable (by simp)
    (invFun φ (T.curve e t))).hasFDerivAt.comp_hasDerivWithinAt t h1.hasDerivWithinAt
  refine (uniqueDiffOn_domain T e t ht).eq_deriv _ (h2.congr_of_eventuallyEq ?_
    (invFun_eq hx).symm) (hasDerivWithinAt_curve T e ht)
  exact ((continuousOn_curve T e t ht).eventually (hφ.1.isOpen_range.mem_nhds hx)).mono
    fun s hs => (invFun_eq hs).symm

/-- The integral along a part of a strand. -/
lemma flux_arc_curve (T : Tangle κ Coupon) (e : T.Strand) {A B a b : ℝ}
    (hAB : A < B) (hI : Icc A B ⊆ T.domain e) (h : uIcc a b ⊆ Icc A B) {F : V → V →L[ℝ] ℝ}
    (hF : ContinuousOn F (T.curve e '' uIcc a b)) (m : ℤ) :
    flux F (Finsupp.single (arc (T.curve e) a b) m) =
      m * ∫ t in a..b, F (T.curve e t) (speed T e t) := by
  rw [flux_arc (((contDiffOn_curve T e).of_le (by simp)).mono hI) hAB h hF m]
  refine congrArg _ (intervalIntegral.integral_congr fun t ht => ?_)
  rw [((hasDerivWithinAt_curve T e (hI (h ht))).mono hI).derivWithin
    (uniqueDiffOn_Icc hAB t (h ht))]

/-- One period of a strand can begin off a finite set that meets no coupon. -/
lemma exists_start (hT : T.numEnds = 0) {Q : Set V} (hQ : Q.Finite)
    (hoff : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, T.coupon c q ∉ Q) (e : T.Strand) :
    ∃ τ, Icc τ (τ + 1) ⊆ T.domain e ∧ (τ = 0 ∨ ∃ i, e = Sum.inl i) ∧ T.curve e τ ∉ Q ∧
      T.curve e (τ + 1) ∉ Q := by
  rcases e with i | i
  · obtain ⟨τ, hτ, hτQ⟩ : ∃ τ ∈ Ico (0 : ℝ) 1, T.curve (.inl i) τ ∉ Q := by
      have hfin : (Ico (0 : ℝ) 1 ∩ T.curve (.inl i) ⁻¹' Q).Finite :=
        Finite.of_finite_image (hQ.subset (image_subset_iff.2 inter_subset_right))
          fun x hx y hy h => (curve_injOn T (e := .inl i) (e' := .inl i) hx.1 hy.1 h).2
      obtain ⟨τ, hτ, hn⟩ := ((Ico_infinite zero_lt_one).sdiff hfin).nonempty
      exact ⟨τ, hτ, fun h => hn ⟨hτ, h⟩⟩
    refine ⟨τ, subset_univ _, .inr ⟨i, rfl⟩, hτQ, ?_⟩
    rw [periodic_curve T i τ]
    exact hτQ
  · have hend : ∀ b : Fin 2, T.curve (.inr i) ((b : ℕ) : ℝ) ∉ Q := fun b h =>
      hoff _ _ (portPoint_mem _ _)
        (Eq.subst (motive := (· ∈ Q))
          (ownPlacement_isAttached i b _ (endpoint_eq hT i b)).position h)
    refine ⟨0, by rw [zero_add]; exact subset_rfl, .inl rfl, ?_, ?_⟩
    · simpa using hend 0
    · simpa using hend 1

/-- A point of a strand off `Q` at the ends of a period lies inside it. -/
lemma exists_Ioo_param {e : T.Strand} {τ t : ℝ} (hτ : τ = 0 ∨ ∃ i, e = Sum.inl i)
    (ht : t ∈ T.domain e) (h0 : T.curve e t ≠ T.curve e τ)
    (h1 : T.curve e t ≠ T.curve e (τ + 1)) :
    ∃ t' ∈ Ioo τ (τ + 1), T.curve e t' = T.curve e t ∧ speed T e t' = speed T e t := by
  obtain ⟨t', ht', hc, hs⟩ : ∃ t' ∈ Icc τ (τ + 1),
      T.curve e t' = T.curve e t ∧ speed T e t' = speed T e t := by
    rcases e with i | i
    · refine ⟨t + ((-⌊t - τ⌋ : ℤ) : ℝ), ?_, curve_add_int T i t _, speed_add_int T i t _⟩
      have ha := Int.floor_le (t - τ)
      have hb := Int.lt_floor_add_one (t - τ)
      constructor <;> push_cast <;> linarith
    · obtain rfl : τ = 0 := hτ.resolve_right fun ⟨j, hj⟩ => Sum.inr_ne_inl hj
      exact ⟨t, by rw [zero_add]; exact ht, rfl, rfl⟩
  exact ⟨t', ⟨ht'.1.lt_of_ne fun h => h0 (h ▸ hc.symm :),
    ht'.2.lt_of_ne fun h => h1 (h ▸ hc.symm :)⟩, hc, hs⟩

/-- A point inside a period of a strand has one parameter. -/
lemma eq_of_curve_eq_Ioo {τ : T.Strand → ℝ} (hI : ∀ e, Icc (τ e) (τ e + 1) ⊆ T.domain e)
    {e e' : T.Strand} {t t' : ℝ} (ht : t ∈ Ioo (τ e) (τ e + 1))
    (ht' : t' ∈ Ioo (τ e') (τ e' + 1)) (h : T.curve e t = T.curve e' t') : e = e' ∧ t = t' := by
  obtain ⟨he, hk⟩ := sameParam_of_curve_eq T (a := (e, t)) (b := (e', t'))
    (hI e (Ioo_subset_Icc_self ht)) (hI e' (Ioo_subset_Icc_self ht')) h
  dsimp only at he
  subst he
  refine ⟨rfl, hk.elim id ?_⟩
  rintro ⟨i, -, k, hk⟩
  dsimp only at hk
  have h1 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [ht.2, ht'.1]
  have h2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.1, ht'.2]
  rw [Int.cast_lt] at h1 h2
  obtain rfl : k = 0 := by omega
  simpa using hk.symm

/-- The integrands along the strands are continuous. -/
lemma continuousOn_integrand (T : Tangle κ Coupon) {S : Set V}
    (hS : ∀ e, ∀ y ∈ T.domain e, T.curve e y ∈ S) {F : V → V →L[ℝ] ℝ} (hF : ContinuousOn F S)
    (e : T.Strand) : ContinuousOn (fun y => F (T.curve e y) (speed T e y)) (T.domain e) :=
  (hF.comp (continuousOn_curve T e) fun y hy => hS e y hy).clm_apply (continuousOn_speed T e)

/-- Where a strand passes a point transversally to the levels, small parts of it rise or fall
monotonically and stay near the point. -/
lemma eventually_monotone {φ : V → V} {o : ManifoldOrientation (𝓡 3) V}
    (hφ : IsPositiveEmbedding o φ) (T : Tangle κ Coupon) {e : T.Strand} {t : ℝ}
    (hdom : T.domain e ∈ 𝓝 t) {z v : V} (hz : T.curve e t = φ z) {ρ : ℝ} (hρ : 0 < ρ)
    (hv : ρ • speed T e t = fderiv ℝ φ z v) (hv1 : v 1 ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x ∈ Icc (t - η) (t + η), dist (invFun φ (T.curve e x)) z < r ∧
      ∀ y ∈ Icc (t - η) (t + η), x < y →
        0 < v 1 * (invFun φ (T.curve e y) 1 - invFun φ (T.curve e x) 1) := by
  have hrange : T.curve e t ∈ range φ := ⟨z, hz.symm⟩
  have hgz : invFun φ (T.curve e t) = z := by rw [hz, leftInverse_invFun hφ.1.injective z]
  obtain ⟨u, hu, hDu⟩ := hasDerivWithinAt_chart hφ T (mem_of_mem_nhds hdom) hrange
  have huv : ρ • u = v := FrameParity.injective_fderiv hφ z (by
    rw [map_smul, ← hv, ← hDu, hgz])
  have hv' : v 1 = ρ * u 1 := by rw [← huv]; rfl
  have hC : ContDiffAt ℝ ∞ (invFun φ ∘ T.curve e) t :=
    (contDiffAt_invFun hφ hrange).comp _ ((contDiffOn_curve T e).contDiffAt hdom)
  have hstrict : HasStrictDerivAt (fun x => invFun φ (T.curve e x) 1) (u 1) t :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.comp _ hC).hasStrictDerivAt'
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt _
        (hu.hasDerivAt hdom)) (by simp)
  have hu0 : 0 < |u 1| := abs_pos.2 fun h => hv1 (hv'.trans (by rw [h, mul_zero]))
  obtain ⟨ε₁, hε₁, hεU⟩ := Metric.eventually_nhds_iff.1
    (hstrict.hasStrictFDerivAt.isLittleO.bound (half_pos hu0))
  obtain ⟨ε₂, hε₂, hεb⟩ := Metric.eventually_nhds_iff.1
    (hC.continuousAt.eventually (Metric.ball_mem_nhds _ hr))
  filter_upwards [(eventually_lt_nhds (lt_min hε₁ hε₂)).filter_mono nhdsWithin_le_nhds] with η hη
  rw [lt_min_iff] at hη
  have hball : ∀ x ∈ Icc (t - η) (t + η), dist x t ≤ η := fun x hx => by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  refine fun x hx => ⟨?_, fun y hy hxy => ?_⟩
  · rw [← hgz]
    exact hεb ((hball x hx).trans_lt hη.2)
  · have hb := hεU (y := (y, x)) (max_lt ((hball y hy).trans_lt hη.1) ((hball x hx).trans_lt hη.1))
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Real.norm_eq_abs,
      abs_of_pos (sub_pos.2 hxy)] at hb
    obtain ⟨hb1, hb2⟩ := abs_le.1 hb
    rw [hv', mul_assoc]
    refine mul_pos hρ ?_
    rcases lt_or_gt_of_ne (abs_pos.1 hu0) with h | h
    · rw [abs_of_neg h] at hb1 hb2
      exact mul_pos_of_neg_of_neg h (by nlinarith)
    · rw [abs_of_pos h] at hb1 hb2
      exact mul_pos h (by nlinarith)

/-- A part of a curve that rises or falls monotonically through a point, run upwards, is an arc
through it. -/
lemma isArcThrough_arc {g : ℝ → V} {lo hi t r D : ℝ} (ht : t ∈ Ioo lo hi) (hD : D ≠ 0)
    (h : ∀ x ∈ Icc lo hi, dist (g x) (g t) < r ∧
      ∀ y ∈ Icc lo hi, x < y → 0 < D * (g y 1 - g x 1)) :
    (0 < D ↔ ¬ g hi 1 < g lo 1) ∧ IsArcThrough (g t) r
      (arc g (if g hi 1 < g lo 1 then hi else lo) (if g hi 1 < g lo 1 then lo else hi)) := by
  have htI := Ioo_subset_Icc_self ht
  have hle : lo ≤ hi := (ht.1.trans ht.2).le
  have h1 := (h _ (left_mem_Icc.2 hle)).2 _ htI ht.1
  have h2 := (h _ htI).2 _ (right_mem_Icc.2 hle) ht.2
  set a := if g hi 1 < g lo 1 then hi else lo with ha
  set b := if g hi 1 < g lo 1 then lo else hi with hb
  have hab : uIcc a b ⊆ Icc lo hi := by
    simp only [ha, hb]
    split_ifs
    exacts [(uIcc_of_ge hle).le, (uIcc_of_le hle).le]
  have hends : (0 < D ↔ ¬ g hi 1 < g lo 1) ∧ g a 1 < g t 1 ∧ g t 1 < g b 1 := by
    rcases lt_or_gt_of_ne hD with hneg | hpos
    · have e1 := neg_of_mul_pos_right h1 hneg.le
      have e2 := neg_of_mul_pos_right h2 hneg.le
      have hdesc : g hi 1 < g lo 1 := by linarith
      simp only [ha, hb, if_pos hdesc]
      exact ⟨iff_of_false hneg.not_gt (not_not.2 hdesc), by linarith, by linarith⟩
    · have e1 := pos_of_mul_pos_right h1 hpos.le
      have e2 := pos_of_mul_pos_right h2 hpos.le
      have hasc : ¬ g hi 1 < g lo 1 := fun hlt => by linarith
      simp only [ha, hb, if_neg hasc]
      exact ⟨iff_of_true hpos hasc, by linarith, by linarith⟩
  refine ⟨hends.1, by simpa using hends.2, fun s => (h _ (hab (arc_time_mem a b s))).1,
    fun s hs => ?_⟩
  have hx := hab (arc_time_mem a b s)
  rcases lt_trichotomy (a + flat s * (b - a)) t with h' | h' | h'
  · have := (h _ hx).2 _ htI h'
    rw [show g (a + flat s * (b - a)) 1 = g t 1 from hs, sub_self, mul_zero] at this
    exact absurd this (lt_irrefl _)
  · exact congrArg g h'
  · have := (h _ htI).2 _ hx h'
    rw [show g (a + flat s * (b - a)) 1 = g t 1 from hs, sub_self, mul_zero] at this
    exact absurd this (lt_irrefl _)

/-- The integrals along the strands are sums over the parts into which their periods are cut. -/
lemma sum_integral_pieces {τ : T.Strand → ℝ} (hτ : ∀ e, τ e = 0 ∨ ∃ i, e = Sum.inl i)
    {n : T.Strand → ℕ} {c : T.Strand → ℕ → ℝ} (hc0 : ∀ e, c e 0 = τ e)
    (hcn : ∀ e, c e (n e) = τ e + 1) (w : T.Strand → ℝ) (f : T.Strand → ℝ → ℝ)
    (hf : ∀ p : Σ e, Fin (n e), IntervalIntegrable (f p.1) volume (c p.1 p.2) (c p.1 (p.2 + 1)))
    (hper : ∀ i, Periodic (f (Sum.inl i)) 1) :
    ∑ e, w e * ∫ y in (0 : ℝ)..1, f e y =
      ∑ p : Σ e, Fin (n e), w p.1 * ∫ y in c p.1 p.2..c p.1 (p.2 + 1), f p.1 y := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hperiod : ∫ y in (τ e)..(τ e + 1), f e y = ∫ y in (0 : ℝ)..1, f e y := by
    rcases hτ e with h | ⟨i, rfl⟩
    · rw [h, zero_add]
    · rw [(hper i).intervalIntegral_add_eq (τ _) 0, zero_add]
  show _ = ∑ j : Fin (n e), w e * ∫ y in c e j..c e (j + 1), f e y
  rw [← hperiod, ← Finset.mul_sum, ← hcn e, ← hc0 e,
    ← intervalIntegral.sum_integral_adjacent_intervals (a := c e) (n := n e)
      fun j hj => hf ⟨e, ⟨j, hj⟩⟩, Finset.sum_range]

/-- If every part lies inside a closed set or off it, the parts off it carry the integral outside
the set. -/
lemma sum_outer_pieces {τ : T.Strand → ℝ} (hI : ∀ e, Icc (τ e) (τ e + 1) ⊆ T.domain e)
    (hτ : ∀ e, τ e = 0 ∨ ∃ i, e = Sum.inl i) {n : T.Strand → ℕ} {c : T.Strand → ℕ → ℝ}
    (hmono : ∀ e, StrictMono (c e)) (hc0 : ∀ e, c e 0 = τ e) (hcn : ∀ e, c e (n e) = τ e + 1)
    {B : Set V} (hB : IsClosed B) (In : (Σ e, Fin (n e)) → Prop) [DecidablePred In]
    (hin : ∀ p, In p → T.curve p.1 '' Ioo (c p.1 p.2) (c p.1 (p.2 + 1)) ⊆ B)
    (hout : ∀ p, ¬ In p → T.curve p.1 '' Ioo (c p.1 p.2) (c p.1 (p.2 + 1)) ⊆ Bᶜ)
    (deg : κ → ℤ) {F : V → V →L[ℝ] ℝ} (hF : Continuous F) :
    ∑ p : {p : Σ e, Fin (n e) // ¬ In p}, (deg (T.strandColour p.1.1) : ℝ) *
        ∫ y in c p.1.1 p.1.2..c p.1.1 (p.1.2 + 1), F (T.curve p.1.1 y) (speed T p.1.1 y) =
      outerFlux T deg B F := by
  have hsub : ∀ p : Σ e, Fin (n e), Icc (c p.1 p.2) (c p.1 (p.2 + 1)) ⊆ T.domain p.1 := fun p =>
    (Icc_subset_Icc ((hc0 p.1).ge.trans ((hmono p.1).monotone (Nat.zero_le _)))
      (((hmono p.1).monotone p.2.2).trans (hcn p.1).le)).trans (hI p.1)
  have hle : ∀ p : Σ e, Fin (n e), c p.1 p.2 ≤ c p.1 (p.2 + 1) := fun p =>
    (hmono p.1).monotone (Nat.le_succ _)
  set f : T.Strand → ℝ → ℝ := fun e =>
    (T.domain e ∩ T.curve e ⁻¹' Bᶜ).indicator fun y => F (T.curve e y) (speed T e y) with hf
  have hzero : ∀ p, In p → ∀ y ∈ Ioo (c p.1 p.2) (c p.1 (p.2 + 1)), f p.1 y = 0 := fun p hp y hy =>
    indicator_of_notMem (fun h => h.2 (hin p hp (mem_image_of_mem _ hy))) _
  have hsame : ∀ p, ¬ In p → ∀ y ∈ Ioo (c p.1 p.2) (c p.1 (p.2 + 1)),
      f p.1 y = F (T.curve p.1 y) (speed T p.1 y) := fun p hp y hy =>
    indicator_of_mem (show y ∈ T.domain p.1 ∩ T.curve p.1 ⁻¹' Bᶜ from
      ⟨hsub p (Ioo_subset_Icc_self hy), hout p hp (mem_image_of_mem _ hy)⟩)
      fun y => F (T.curve p.1 y) (speed T p.1 y)
  have hae : ∀ (p : Σ e, Fin (n e)) (k k' : ℝ → ℝ),
      (∀ y ∈ Ioo (c p.1 p.2) (c p.1 (p.2 + 1)), k y = k' y) →
      ∀ᵐ y, y ∈ uIoc (c p.1 p.2) (c p.1 (p.2 + 1)) → k y = k' y := fun p k k' h => by
    filter_upwards [Measure.ae_ne volume (c p.1 (p.2 + 1))] with y hy hy'
    rw [uIoc_of_le (hle p)] at hy'
    exact h y ⟨hy'.1, hy'.2.lt_of_ne hy⟩
  have hfint : ∀ p : Σ e, Fin (n e),
      IntervalIntegrable (f p.1) volume (c p.1 p.2) (c p.1 (p.2 + 1)) := fun p => by
    by_cases hp : In p
    · exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ((ae_restrict_iff'
        measurableSet_uIoc).2 (hae p _ _ fun y hy => (hzero p hp y hy).symm))
    · exact ((continuousOn_integrand T (fun _ _ _ => mem_univ _) hF.continuousOn p.1).mono (by
        rw [uIcc_of_le (hle p)]; exact hsub p)).intervalIntegrable.congr_ae
          ((ae_restrict_iff' measurableSet_uIoc).2
            (hae p _ _ fun y hy => (hsame p hp y hy).symm))
  have hfper : ∀ i, Periodic (f (Sum.inl i)) 1 := fun i y => by
    classical
    simp [hf, indicator, EmbeddedRibbonGraph.domain, periodic_curve T i y, periodic_speed T i y]
  have houter : outerFlux T deg B F =
      ∑ e, (deg (T.strandColour e) : ℝ) * ∫ y in (0 : ℝ)..1, f e y := by
    refine Finset.sum_congr rfl fun e _ => congrArg _ ?_
    have hdom : IsClosed (T.domain e) := by
      rcases e with i | i
      exacts [isClosed_univ, isClosed_Icc]
    have hmeas : MeasurableSet (T.domain e ∩ T.curve e ⁻¹' Bᶜ) := by
      rw [preimage_compl, ← Set.sdiff_eq, ← Set.sdiff_self_inter]
      exact hdom.measurableSet.diff
        ((continuousOn_curve T e).preimage_isClosed_of_isClosed hdom hB).measurableSet
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator hmeas, ← inter_assoc, inter_eq_left.2 (Icc_subset_domain T e)]
  rw [houter, sum_integral_pieces hτ hc0 hcn _ f hfint hfper,
    ← Fintype.sum_subtype_add_sum_subtype In,
    Finset.sum_eq_zero (s := (Finset.univ : Finset {p : Σ e, Fin (n e) // In p})) fun p _ => by
      rw [intervalIntegral.integral_congr_ae (hae p.1 _ (fun _ => 0) (hzero p.1 p.2))]
      simp, zero_add]
  exact Finset.sum_congr rfl fun p _ => congrArg _
    (intervalIntegral.integral_congr_ae (hae p.1 _ _ (hsame p.1 p.2))).symm

/-- The integral along the flow: the strands and the segments in the coupons. -/
lemma flux_flowChain (T : Tangle κ Coupon) (deg : κ → ℤ) {F : V → V →L[ℝ] ℝ}
    (hF : ContinuousOn F (flowSet T)) :
    flux F ((ownPlacement T).flowChain deg) =
      (∑ e, (deg (T.strandColour e) : ℝ) *
        ∫ y in (0 : ℝ)..1, F (T.curve e y) (speed T e y)) +
      ∑ c, ∑ p, flux F (Finsupp.single (fun s => (ownPlacement T).curve (.inr ⟨c, p⟩) (flat s))
        (outWeight deg (T.label c) p)) := by
  rw [Placement.flowChain, family, map_sum, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun e _ => ?_) (Fintype.sum_sigma _)
  rw [show (fun s => (ownPlacement T).curve (.inl e) (flat s)) = arc (T.curve e) 0 1 from
    funext fun y => by simp [arc, Placement.curve, ownPlacement]]
  exact flux_arc_curve T e zero_lt_one (Icc_subset_domain T e) (uIcc_of_le zero_le_one).le
    (hF.mono (image_subset_iff.2 fun y hy =>
      curve_mem_flowSet T e (uIcc_of_le (zero_le_one' ℝ) ▸ hy))) _

end Strand

variable {W : Type u} [Category.{v} W] [MonoidalCategory W] [RightRigidCategory W]
  {φ : V → V} {K : RibbonPicture W (CouponColour W) (𝓡 3) V}
  {P : SpacePicture W (CouponColour W)}
  {T : ClosedEmbeddedRibbonGraph W (CouponColour W) (𝓡 3) V}

/-- A ribbon point of the drawing comes from a strand of the graph. -/
lemma exists_strand_param (hT : GraphAgreesWith φ K P T) {x : RibbonPoint W (𝓡 3) V}
    (hx : x ∈ P.ribbons) :
    ∃ e, ∃ t ∈ T.1.domain e, ∃ r : ℝ, 0 < r ∧ T.1.curve e t = φ x.framed.proj ∧
      r • speed T.1 e t = fderiv ℝ φ x.direction.proj x.direction.2 ∧
      T.1.curve e t = φ x.direction.proj ∧ T.1.strandColour e = x.colour := by
  have hm : (tangentMap (𝓡 3) (𝓡 3) φ x.framed, tangentMap (𝓡 3) (𝓡 3) φ x.direction, x.colour) ∈
      (RibbonPicture.ofGraph T.1).ribbons := by
    rw [hT.2.1]
    exact Or.inr ⟨x, hx, rfl⟩
  obtain ⟨e, t, ht, r, hr, he⟩ := hm
  have h1 := congrArg RibbonPoint.framed he
  have h2 := congrArg RibbonPoint.direction he
  refine ⟨e, t, ht, r, hr, (congrArg Bundle.TotalSpace.proj h1).symm, ?_,
    (congrArg Bundle.TotalSpace.proj h2).symm, (congrArg RibbonPoint.colour he).symm⟩
  have := congrArg (fun z : TangentBundle (𝓡 3) V => (z.2 : V)) h2
  simp only [tangentMap, mfderiv_eq_fderiv] at this
  exact this.symm

/-- A strand passes the top and the bottom of the cube finitely often. -/
lemma finite_levelTimes (hφ : IsPositiveEmbedding (standardOrientation 3) φ)
    (hT : GraphAgreesWith φ K P T) {e : T.1.Strand} {A B : ℝ} (hI : Icc A B ⊆ T.1.domain e) :
    (Icc A B ∩ T.1.curve e ⁻¹' (φ '' (closedBox ∩ {z | |z 1| = 1}))).Finite := by
  set L := Icc A B ∩ T.1.curve e ⁻¹' (φ '' (closedBox ∩ {z | |z 1| = 1}))
  have hsides : IsClosed (φ '' (closedBox ∩ {z | |z 1| = 1})) :=
    (((isCompact_box 1).inter_right (isClosed_eq (by fun_prop) continuous_const)).image
      hφ.1.continuous).isClosed
  have hcpt : IsCompact L := isCompact_Icc.of_isClosed_subset
    (((continuousOn_curve T.1 e).mono hI).preimage_isClosed_of_isClosed isClosed_Icc hsides)
    inter_subset_left
  by_contra hinf
  obtain ⟨t, ⟨htI, z, ⟨hz, hzl⟩, hzt⟩, hacc⟩ :=
    (Set.not_finite.1 hinf).exists_accPt_of_subset_isCompact hcpt subset_rfl
  obtain ⟨v, hv, hDv⟩ := hasDerivWithinAt_chart hφ T.1 (hI htI) ⟨z, hzt⟩
  obtain ⟨x, hx, hc, -, hs, -⟩ :=
    exists_drawn hT hφ.1.injective (hI htI) ⟨z, hz, hzt⟩
  have hxz : x.framed.proj = z := hφ.1.injective (hc.symm.trans hzt.symm)
  have hgz : invFun φ (T.1.curve e t) = z := by rw [← hzt, leftInverse_invFun hφ.1.injective z]
  have hvx : v = x.direction.2 :=
    FrameParity.injective_fderiv hφ z ((hgz ▸ hDv).trans (hxz ▸ hs))
  have hne : v 1 ≠ 0 := by
    have := hT.2.2 x hx (by rw [hxz]; exact hzl)
    rw [hvx]
    exact this
  have h1 : HasDerivWithinAt (fun s => invFun φ (T.1.curve e s) 1) (v 1) (T.1.domain e) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt t hv
  obtain ⟨s, hsne, hsL, hs1, hs2⟩ := ((accPt_iff_frequently.1 hacc).and_eventually
    ((eventually_nhdsWithin_iff.1 (h1.eventually_ne hne (c := 1))).and
      (eventually_nhdsWithin_iff.1 (h1.eventually_ne hne (c := -1))))).exists.imp
        fun s h => (⟨h.1.1, h.1.2, h.2.1, h.2.2⟩ :
          _ ∧ _ ∧ _ ∧ _)
  obtain ⟨w, ⟨-, hwl⟩, hws⟩ := hsL.2
  have hgw : invFun φ (T.1.curve e s) = w := by rw [← hws, leftInverse_invFun hφ.1.injective w]
  have hd : s ∈ T.1.domain e \ {t} := ⟨hI hsL.1, hsne⟩
  rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.1 hwl with h | h
  · exact hs1 hd (by rw [hgw, h])
  · exact hs2 hd (by rw [hgw, h])

/-- A period of a strand is cut finitely often, at given parameters and where it passes the top
or the bottom of the cube, so that each part is in the cube or off it. -/
lemma exists_pieces (hφ : IsPositiveEmbedding (standardOrientation 3) φ)
    {s t : List (TangleEnd W)} {d : SlicedTangle W (CouponColour W) s t} (hd : IsDrawing P d)
    (hT : GraphAgreesWith φ K P T) {e : T.1.Strand} {τ : ℝ} (hI : Icc τ (τ + 1) ⊆ T.1.domain e)
    {X : Set ℝ} (hX : X.Finite) :
    ∃ (n : ℕ) (c : ℕ → ℝ), StrictMono c ∧ c 0 = τ ∧ c n = τ + 1 ∧
      (∀ j < n, ∀ x ∈ X, x ∉ Ioo (c j) (c (j + 1))) ∧
      (∀ y ∈ Ioo τ (τ + 1), y ∉ X → T.1.curve e y ∈ φ '' modelBox →
        ∃ j < n, y ∈ Ioo (c j) (c (j + 1))) ∧
      ∀ j < n,
        (T.1.curve e '' Ioo (c j) (c (j + 1)) ⊆ φ '' modelBox ∧
          T.1.curve e '' Icc (c j) (c (j + 1)) ⊆ φ '' closedBox) ∨
        (T.1.curve e '' Ioo (c j) (c (j + 1)) ⊆ (φ '' closedBox)ᶜ ∧
          T.1.curve e '' Icc (c j) (c (j + 1)) ⊆ (φ '' modelBox)ᶜ) := by
  obtain ⟨n, c, hmono, hc0, hcn, havoid, hfind⟩ :=
    exists_chain (lt_add_one τ) ((finite_levelTimes hφ hT hI).union hX).toFinset
  simp only [Set.Finite.mem_toFinset] at havoid hfind
  refine ⟨n, c, hmono, hc0, hcn, fun j hj x hx => havoid j hj x (.inr hx),
    fun y hy hyX hyM => hfind y hy fun h => h.elim (fun hL => ?_) hyX, fun j hj => ?_⟩
  · obtain ⟨z, hz, hze⟩ := hyM
    obtain ⟨-, w, ⟨-, hw⟩, hwe⟩ := hL
    obtain rfl := hφ.1.injective (hwe.trans hze.symm)
    exact (hz 1).ne hw
  have hlt : c j < c (j + 1) := hmono (Nat.lt_succ_self j)
  have hsub : Icc (c j) (c (j + 1)) ⊆ Icc τ (τ + 1) :=
    Icc_subset_Icc (hc0.ge.trans (hmono.monotone (Nat.zero_le _)))
      ((hmono.monotone hj).trans hcn.le)
  have hcont : ContinuousOn (T.1.curve e) (Icc (c j) (c (j + 1))) :=
    (continuousOn_curve T.1 e).mono (hsub.trans hI)
  have hM : IsOpen (φ '' modelBox) := hφ.1.isOpenMap _ isOpen_modelBox
  have hB : IsClosed (φ '' closedBox) := ((isCompact_box 1).image hφ.1.continuous).isClosed
  have hMB : φ '' modelBox ⊆ φ '' closedBox := image_mono fun z hz i => (hz i).le
  have hcov : T.1.curve e '' Ioo (c j) (c (j + 1)) ⊆ φ '' modelBox ∪ (φ '' closedBox)ᶜ := by
    rintro _ ⟨y, hy, rfl⟩
    by_contra hn
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hn
    have hyI := hsub (Ioo_subset_Icc_self hy)
    obtain ⟨x, hx, hc, -⟩ := exists_drawn hT hφ.1.injective (hI hyI) hn.2
    have hxP : x.framed.proj ∈ P.points := .inl ⟨x, hx, rfl⟩
    obtain ⟨h0, h1, h2⟩ := hd.1 _ hxP
    refine havoid j hj y (.inl ⟨hyI, _, ⟨points_subset_closedBox hd hxP,
      h1.antisymm (not_lt.1 fun h => hn.1 ⟨_, fun i => ?_, hc.symm⟩)⟩, hc.symm⟩) hy
    fin_cases i
    exacts [h0, h, h2]
  have hclos : T.1.curve e '' Icc (c j) (c (j + 1)) ⊆
      closure (T.1.curve e '' Ioo (c j) (c (j + 1))) := by
    rw [← closure_Ioo hlt.ne]
    exact (hcont.mono (closure_Ioo hlt.ne).le).image_closure
  refine ((isPreconnected_Ioo.image _ (hcont.mono Ioo_subset_Icc_self)).subset_or_subset hM
    hB.isOpen_compl (disjoint_compl_right.mono_left hMB) hcov).imp
    (fun h => ⟨h, ?_⟩) fun h => ⟨h, ?_⟩
  · exact hclos.trans (closure_minimal (h.trans hMB) hB)
  · exact hclos.trans (closure_minimal (h.trans (compl_subset_compl.2 hMB)) hM.isClosed_compl)

/-- The coupons outside are those of the picture outside. -/
lemma exists_outerSpokes (hT : GraphAgreesWith φ K P T) (deg : W → ℤ) :
    ∃ C : Finset (Fin T.1.numCoupons),
      (∀ c ∈ C, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c q ∉ φ '' closedBox) ∧
      (∀ c ∉ C, ∃ x ∈ P.coupons,
        ∀ (q : ℝ × ℝ) (hq : q ∈ Icc (0 : ℝ × ℝ) 1), T.1.coupon c q = φ (x.1 ⟨q, hq⟩)) ∧
      outerSpokes deg K = family
        (fun x : Σ c : C, (T.1.label c).Port => outWeight deg (T.1.label x.1) x.2)
        (fun x s => (ownPlacement T.1).curve (.inr ⟨x.1, x.2⟩) (flat s)) ∧
      IsSmooth (outerSpokes deg K) ∧ points (outerSpokes deg K) ⊆ outerSet φ T.1 := by
  classical
  set key : Fin T.1.numCoupons → (Icc (0 : ℝ × ℝ) 1 → V) × CouponLabel W (CouponColour W) :=
    fun c => (fun p : Icc (0 : ℝ × ℝ) 1 => T.1.coupon c p, T.1.label c)
  have hinj : Injective key := fun a b h => by
    have h0 := congrFun (congrArg Prod.fst h) ⟨0, by simp⟩
    exact congrArg Prod.fst (T.1.injOn_coupon (x₁ := (a, (0 : ℝ × ℝ))) (x₂ := (b, (0 : ℝ × ℝ)))
      (by simp) (by simp) h0)
  set C := Finset.univ.filter fun c => key c ∈ K.coupons
  have hK : K.coupons = key '' (C : Set (Fin T.1.numCoupons)) := by
    ext x
    refine ⟨fun hx => ?_, fun ⟨c, hc, e⟩ => e ▸ (Finset.mem_filter.1 hc).2⟩
    obtain ⟨c, rfl⟩ : x ∈ (RibbonPicture.ofGraph T.1).coupons := by
      rw [hT.2.1]
      exact Or.inl hx
    exact ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ c, hx⟩, rfl⟩
  have hout : ∀ c ∈ C, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c q ∉ φ '' closedBox := fun c hc q hq =>
    Set.disjoint_left.1 hT.1 (.inr (mem_iUnion₂.2
      ⟨key c, (Finset.mem_filter.1 hc).2, ⟨q, hq⟩, rfl⟩))
  have heq : outerSpokes deg K = family
      (fun x : Σ c : C, (T.1.label c).Port => outWeight deg (T.1.label x.1) x.2)
      fun x s => (ownPlacement T.1).curve (.inr ⟨x.1, x.2⟩) (flat s) := by
    rw [outerSpokes, hK, finsum_mem_image hinj.injOn, finsum_mem_coe_finset, family,
      Fintype.sum_sigma, ← Finset.sum_coe_sort]
    rfl
  refine ⟨C, hout, fun c hc => ?_, heq, ?_, ?_⟩
  · rcases coupon_cases hT c with ⟨x, hx, -, hxe⟩ | ⟨hk, -⟩
    · exact ⟨x, hx, hxe⟩
    · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ c, hk⟩) hc
  · rw [heq]
    refine isSmooth_family fun x => ?_
    rw [show (fun y => (ownPlacement T.1).curve (.inr ⟨x.1, x.2⟩) (flat y)) =
      arc ((ownPlacement T.1).curve (.inr ⟨x.1, x.2⟩)) 0 1 from funext fun y => by simp [arc]]
    exact ⟨contDiff_arc ((ownPlacement_isEmbedded.smooth_square _).comp
        (by unfold spoke; fun_prop) fun y hy => spoke_mem _ (portPoint_mem _ _) hy)
      (uIcc_of_le zero_le_one).le, range_arc_subset_image _ _ _⟩
  · rw [heq]
    refine (points_family_subset _ _).trans (iUnion_subset fun x => ?_)
    rintro _ ⟨y, rfl⟩
    exact ⟨mem_iUnion.2 ⟨.inr ⟨x.1, x.2⟩, flat y, flat_mem_Icc y, rfl⟩, fun h =>
      hout x.1 x.1.2 _ (spoke_mem _ (portPoint_mem _ _) (flat_mem_Icc y))
        (image_mono (show modelBox ⊆ closedBox from fun z hz i => (hz i).le) h)⟩

/-- A segment in a coupon of the drawing is, in the coordinates of the chart, an arc in it. -/
lemma exists_innerSpoke (hφ : IsPositiveEmbedding (standardOrientation 3) φ)
    {c : Fin T.1.numCoupons} {x : (Icc (0 : ℝ × ℝ) 1 → V) × CouponLabel W (CouponColour W)}
    (hx : x ∈ P.coupons)
    (hxe : ∀ (q : ℝ × ℝ) (hq : q ∈ Icc (0 : ℝ × ℝ) 1), T.1.coupon c q = φ (x.1 ⟨q, hq⟩))
    (p : (T.1.label c).Port) :
    ∃ γ : ℝ → V, IsSmooth (Finsupp.single γ (1 : ℤ)) ∧ range γ ⊆ range x.1 ∧ range γ ⊆ P.points ∧
      φ ∘ γ = fun s => (ownPlacement T.1).curve (.inr ⟨c, p⟩) (flat s) := by
  set f : ℝ → V := fun y => invFun φ (T.1.coupon c (spoke ((T.1.label c).portPoint p) y))
  have hq : ∀ y ∈ Icc (0 : ℝ) 1, spoke ((T.1.label c).portPoint p) y ∈ Icc (0 : ℝ × ℝ) 1 :=
    fun y hy => spoke_mem _ (portPoint_mem _ _) hy
  have hf : ∀ y (hy : y ∈ Icc (0 : ℝ) 1), f y = x.1 ⟨_, hq y hy⟩ := fun y hy =>
    (congrArg (invFun φ) (hxe _ (hq y hy))).trans (leftInverse_invFun hφ.1.injective _)
  have hsm : ContDiffOn ℝ 1 f (Icc 0 1) := fun y hy => by
    have hc : ContDiffWithinAt ℝ 1
        (fun y => T.1.coupon c (spoke ((T.1.label c).portPoint p) y)) (Icc 0 1) y :=
      (((contMDiff_iff_contDiff.1 (T.1.smooth_coupon c)).of_le (by simp)).comp
        (by unfold spoke; fun_prop)).contDiffAt.contDiffWithinAt
    exact ((contDiffAt_invFun hφ ⟨_, (hxe _ (hq y hy)).symm⟩).of_le (m := 1)
      (by simp)).comp_contDiffWithinAt y hc
  have hrange : range (arc f 0 1) ⊆ range x.1 := by
    refine (range_arc_subset _ _ _).trans ?_
    rw [uIcc_of_le zero_le_one]
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, (hf y hy).symm⟩
  refine ⟨arc f 0 1, isSmooth_arc hsm (uIcc_of_le zero_le_one).le 1, hrange,
    hrange.trans fun z hz => .inr (mem_iUnion₂.2 ⟨x, hx, hz⟩), funext fun s => ?_⟩
  show φ (arc f 0 1 s) = T.1.coupon c _
  rw [show arc f 0 1 s = f (flat s) by simp [arc], hf _ (flat_mem_Icc s)]
  exact (hxe _ (hq _ (flat_mem_Icc s))).symm

/-- One period of each strand can begin off given points of the drawing that are on no coupon, and
small parts of the strands around these points rise or fall monotonically and separate them. -/
lemma exists_crossingTimes (hφ : IsPositiveEmbedding (standardOrientation 3) φ)
    {s t : List (TangleEnd W)} {d : SlicedTangle W (CouponColour W) s t} (hd : IsDrawing P d)
    (hT : GraphAgreesWith φ K P T) {A : Type*} [Finite A] (pt : A → RibbonPoint W (𝓡 3) V)
    (hpt : ∀ a, pt a ∈ P.ribbons ∧ (pt a).framed.proj ∈ modelBox ∧
      coord 1 (pt a).direction ≠ 0 ∧ ∀ x ∈ P.coupons, (pt a).framed.proj ∉ range x.1)
    (hptinj : ∀ a b, (pt a).framed.proj = (pt b).framed.proj → a = b) (r : A → ℝ)
    (hr : ∀ a, 0 < r a) :
    ∃ (τ : T.1.Strand → ℝ) (ea : A → T.1.Strand) (ta : A → ℝ) (η : ℝ),
      (∀ e, Icc (τ e) (τ e + 1) ⊆ T.1.domain e) ∧ (∀ e, τ e = 0 ∨ ∃ i, e = Sum.inl i) ∧ 0 < η ∧
      (∀ a, ta a ∈ Ioo (τ (ea a)) (τ (ea a) + 1) ∧
        T.1.curve (ea a) (ta a) = φ (pt a).framed.proj ∧
        T.1.strandColour (ea a) = (pt a).colour ∧
        (∀ b, ea b = ea a → b ≠ a → η < |ta b - ta a|) ∧
        ∀ x ∈ Icc (ta a - η) (ta a + η),
          dist (invFun φ (T.1.curve (ea a) x)) (pt a).framed.proj < r a ∧
          ∀ y ∈ Icc (ta a - η) (ta a + η), x < y → 0 < coord 1 (pt a).direction *
            (invFun φ (T.1.curve (ea a) y) 1 - invFun φ (T.1.curve (ea a) x) 1)) ∧
      ∀ a e, ∀ y ∈ Icc (τ e) (τ e + 1), T.1.curve e y = φ (pt a).framed.proj →
        e = ea a ∧ y = ta a := by
  have hinj := hφ.1.injective
  have hbox := points_subset_closedBox hd
  have hptC : ∀ a, ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c q ≠ φ (pt a).framed.proj := by
    intro a c q hq he
    rcases coupon_cases hT c with ⟨x, hx, -, hxe⟩ | ⟨-, hK⟩
    · exact (hpt a).2.2.2 x hx ⟨⟨q, hq⟩, hinj ((hxe q hq).symm.trans he)⟩
    · exact hK q hq (he ▸ mem_image_of_mem φ (hbox (.inl ⟨_, (hpt a).1, rfl⟩)))
  -- one period of each strand, and the parameters of the points
  choose τ hI hτ hτ0 hτ1 using exists_start T.2
    (Set.finite_range fun a => φ (pt a).framed.proj)
    (fun c q hq ⟨a, ha⟩ => hptC a c q hq ha.symm)
  have hparam : ∀ a, ∃ e, ∃ y ∈ Ioo (τ e) (τ e + 1), ∃ ρ : ℝ, 0 < ρ ∧
      T.1.curve e y = φ (pt a).framed.proj ∧ T.1.strandColour e = (pt a).colour ∧
      ρ • speed T.1 e y = fderiv ℝ φ (pt a).framed.proj (pt a).direction.2 := fun a => by
    obtain ⟨e, y, hy, ρ, hρ, hc, hs, hc', hcol⟩ := exists_strand_param hT (hpt a).1
    obtain ⟨y', hy', hc'', hs'⟩ := exists_Ioo_param (hτ e) hy
      (fun h => hτ0 e ⟨a, hc.symm.trans h⟩) fun h => hτ1 e ⟨a, hc.symm.trans h⟩
    exact ⟨e, y', hy', ρ, hρ, hc''.trans hc, hcol,
      by rw [hs', hs, hinj (hc'.symm.trans hc)]⟩
  choose ea ta hta ρ hρ hca hcol hsa using hparam
  have huniq : ∀ a e, ∀ y ∈ Icc (τ e) (τ e + 1), T.1.curve e y = φ (pt a).framed.proj →
      e = ea a ∧ y = ta a := fun a e y hy h =>
    eq_of_curve_eq_Ioo hI ⟨hy.1.lt_of_ne fun h' => hτ0 e ⟨a, by rw [h', h]⟩,
      hy.2.lt_of_ne fun h' => hτ1 e ⟨a, by rw [← h', h]⟩⟩ (hta a) (h.trans (hca a).symm)
  have hsame : ∀ a b, ea a = ea b → ta a = ta b → a = b := fun a b h1 h2 =>
    hptinj a b (hinj ((hca a).symm.trans (by rw [h1, h2, hca b])))
  have key : ∀ a, ∀ᶠ η in 𝓝[>] (0 : ℝ), (∀ b, ea b = ea a → b ≠ a → η < |ta b - ta a|) ∧
      ∀ x ∈ Icc (ta a - η) (ta a + η),
        dist (invFun φ (T.1.curve (ea a) x)) (pt a).framed.proj < r a ∧
        ∀ y ∈ Icc (ta a - η) (ta a + η), x < y → 0 < coord 1 (pt a).direction *
          (invFun φ (T.1.curve (ea a) y) 1 - invFun φ (T.1.curve (ea a) x) 1) := fun a => by
    refine (eventually_all.2 fun b => ?_).and (eventually_monotone hφ T.1
      (mem_of_superset (Icc_mem_nhds (hta a).1 (hta a).2) (hI _)) (hca a) (hρ a) (hsa a)
      (hpt a).2.2.1 (hr a))
    by_cases h : ea b = ea a ∧ b ≠ a
    · have h0 : 0 < |ta b - ta a| :=
        abs_pos.2 (sub_ne_zero.2 fun e => h.2 (hsame b a h.1 e))
      exact ((eventually_lt_nhds h0).filter_mono nhdsWithin_le_nhds).mono fun _ h _ _ => h
    · exact Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ h
  obtain ⟨η, h1, h2⟩ := ((eventually_all.2 key).and self_mem_nhdsWithin).exists
  exact ⟨τ, ea, ta, η, hI, hτ, h2,
    fun a => ⟨hta a, hca a, hcol a, (h1 a).1, (h1 a).2⟩, huniq⟩

open scoped Classical in
/-- The flow of a graph that agrees with a drawing in a cube is cut at the cube. -/
theorem exists_cut (hφ : IsPositiveEmbedding (standardOrientation 3) φ) (deg : W → ℤ)
    {s t : List (TangleEnd W)} {d : SlicedTangle W (CouponColour W) s t} (hd : IsDrawing P d)
    (hT : GraphAgreesWith φ K P T) (S : Finset (CrossingPoint W)) (r : CrossingPoint W → ℝ)
    (hS : ∀ k ∈ S, IsCrossingAt P (-1) 1 k ∧ 0 < r k)
    (hne : ∀ k ∈ S, ∀ l ∈ S, k.under.framed.proj 1 = l.under.framed.proj 1 → k = l) :
    ∃ (ι : Type) (_ : Fintype ι) (m : ι → ℤ) (β : ι → ℝ → V) (O : Chain) (u o : S → ι),
      IsSmooth O ∧ points O ⊆ outerSet φ T.1 ∧
      (∀ i, IsSmooth (Finsupp.single (β i) (1 : ℤ))) ∧
      (∀ i, range (β i) ⊆ P.points ∧ φ '' range (β i) ⊆ flowSet T.1) ∧
      SameFlux (flowSet T.1) ((ownPlacement T.1).flowChain deg)
        (O + mapChain φ (family m β)) ∧
      (∀ F : V → V →L[ℝ] ℝ, Continuous F →
        flux F O = outerFlux T.1 deg (φ '' closedBox) F + flux F (outerSpokes deg K)) ∧
      (∀ k : S, IsArcThrough k.1.under.framed.proj (r k) (β (u k)) ∧
        IsArcThrough k.1.over.framed.proj (r k) (β (o k)) ∧
        m (u k) = pointWeight deg k.1.under ∧ m (o k) = pointWeight deg k.1.over) ∧
      (∀ (k : S) (i : ι), (k.1.under.framed.proj ∈ range (β i) → i = u k) ∧
        (k.1.over.framed.proj ∈ range (β i) → i = o k)) ∧
      Function.Injective u := by
  have hinj := hφ.1.injective
  have hbox := points_subset_closedBox hd
  have hgφ : ∀ z, invFun φ (φ z) = z := leftInverse_invFun hinj
  set g : T.1.Strand → ℝ → V := fun e => invFun φ ∘ T.1.curve e with hgdef
  have hflow : ∀ e, ∀ y ∈ T.1.domain e, T.1.curve e y ∈ flowSet T.1 := fun e y hy => by
    obtain ⟨y', hy', -, hc, -⟩ := exists_unit_param T.1 e hy
    exact hc ▸ curve_mem_flowSet T.1 e hy'
  -- the points under and over the crossings
  set pt : S × Bool → RibbonPoint W (𝓡 3) V := fun a => bif a.2 then a.1.1.over else a.1.1.under
  have hpt : ∀ a, pt a ∈ P.ribbons ∧ coord 1 (pt a).direction ≠ 0 ∧
      (pt a).framed.proj 1 = a.1.1.under.framed.proj 1 ∧
      ∀ x ∈ P.coupons, (pt a).framed.proj ∉ range x.1 := by
    rintro ⟨k, b⟩
    have h := (hS k.1 k.2).1
    cases b
    exacts [⟨h.under_mem, h.rising.1, rfl, fun x hx => (h.off_coupons x hx).1⟩,
      ⟨h.over_mem, h.rising.2, h.shadow.2, fun x hx => (h.off_coupons x hx).2⟩]
  have hptP : ∀ a, (pt a).framed.proj ∈ P.points := fun a => .inl ⟨_, (hpt a).1, rfl⟩
  have hptM : ∀ a, (pt a).framed.proj ∈ modelBox := fun a i => by
    obtain ⟨h0, -, h2⟩ := hd.1 _ (hptP a)
    fin_cases i
    exacts [h0, (hpt a).2.2.1 ▸ abs_lt.2 (hS _ a.1.2).1.height, h2]
  have hptinj : ∀ a b, (pt a).framed.proj = (pt b).framed.proj → a = b := by
    rintro ⟨k, b⟩ ⟨l, b'⟩ e
    have e1 := congrArg (· 1) e
    simp only [(hpt _).2.2.1] at e1
    obtain rfl : k = l := Subtype.ext (hne _ k.2 _ l.2 e1)
    have h2 := (hS k.1 k.2).1.depth
    cases b <;> cases b'
    exacts [rfl, absurd (congrArg (· 2) e) h2.ne, absurd (congrArg (· 2) e) h2.ne', rfl]
  obtain ⟨τ, ea, ta, η, hI, hτ, hη0, hη, huniq⟩ := exists_crossingTimes hφ hd hT pt
    (fun a => ⟨(hpt a).1, hptM a, (hpt a).2.1, (hpt a).2.2.2⟩) hptinj (fun a => r a.1)
    fun a => (hS _ a.1.2).2
  choose hta hca hcol hgap hD using hη
  set D : S × Bool → ℝ := fun a => coord 1 (pt a).direction
  -- the cuts
  choose n c hmono hc0 hcn havoid hfind hside using fun e =>
    exists_pieces hφ hd hT (hI e) (X := (fun a => ta a - η) '' {a | ea a = e} ∪
      (fun a => ta a + η) '' {a | ea a = e}) (((Set.toFinite _).image _).union
        ((Set.toFinite _).image _))
  let J := Σ e : T.1.Strand, Fin (n e)
  set lo : J → ℝ := fun p => c p.1 p.2
  set hi : J → ℝ := fun p => c p.1 (p.2 + 1)
  have hlohi : ∀ p, lo p < hi p := fun p => hmono p.1 (Nat.lt_succ_self _)
  have hsub : ∀ p, Icc (lo p) (hi p) ⊆ Icc (τ p.1) (τ p.1 + 1) := fun p =>
    Icc_subset_Icc ((hc0 p.1).ge.trans ((hmono p.1).monotone (Nat.zero_le _)))
      (((hmono p.1).monotone p.2.2).trans (hcn p.1).le)
  let In : J → Prop := fun p => T.1.curve p.1 '' Ioo (lo p) (hi p) ⊆ φ '' modelBox
  have hMB : φ '' modelBox ⊆ φ '' closedBox := image_mono fun z hz i => (hz i).le
  have hne' : ∀ p, (T.1.curve p.1 '' Ioo (lo p) (hi p)).Nonempty := fun p =>
    (nonempty_Ioo.2 (hlohi p)).image _
  have hin : ∀ p, In p → T.1.curve p.1 '' Icc (lo p) (hi p) ⊆ φ '' closedBox := fun p hp => by
    rcases hside p.1 p.2 p.2.2 with h | h
    · exact h.2
    · obtain ⟨z, hz⟩ := hne' p
      exact absurd (hMB (hp hz)) (h.1 hz)
  have hout : ∀ p, ¬ In p → T.1.curve p.1 '' Ioo (lo p) (hi p) ⊆ (φ '' closedBox)ᶜ ∧
      T.1.curve p.1 '' Icc (lo p) (hi p) ⊆ (φ '' modelBox)ᶜ := fun p hp =>
    (hside p.1 p.2 p.2.2).resolve_left fun h => hp h.1
  -- the arcs in the drawing
  obtain ⟨C, -, hCin, hCspokes, hspokes, hspokesO⟩ := exists_outerSpokes hT deg
  choose x hx hxe using fun c : ↥(Cᶜ : Finset (Fin T.1.numCoupons)) =>
    hCin c (Finset.mem_compl.1 c.2)
  choose γI hγIs hγIx hγIP hγIe using
    fun q : Σ c : ↥(Cᶜ : Finset (Fin T.1.numCoupons)), (T.1.label c).Port =>
      exists_innerSpoke hφ (hx q.1) (hxe q.1) q.2
  let src : J → ℝ := fun p => if g p.1 (hi p) 1 < g p.1 (lo p) 1 then hi p else lo p
  let dst : J → ℝ := fun p => if g p.1 (hi p) 1 < g p.1 (lo p) 1 then lo p else hi p
  let w : J → ℤ := fun p => if g p.1 (hi p) 1 < g p.1 (lo p) 1 then -deg (T.1.strandColour p.1)
    else deg (T.1.strandColour p.1)
  let ι := {p : J // In p} ⊕ Σ c : ↥(Cᶜ : Finset (Fin T.1.numCoupons)), (T.1.label c).Port
  let β : ι → ℝ → V := Sum.elim (fun p => arc (g p.1.1) (src p) (dst p)) γI
  let m : ι → ℤ := Sum.elim (fun p => w p) fun x => outWeight deg (T.1.label x.1) x.2
  have hdir : ∀ p, uIcc (src p) (dst p) = Icc (lo p) (hi p) := fun p => by
    simp only [src, dst]
    split_ifs
    exacts [uIcc_of_ge (hlohi p).le, uIcc_of_le (hlohi p).le]
  have hgin : ∀ p, In p → ∀ y ∈ Icc (lo p) (hi p),
      g p.1 y ∈ P.points ∧ φ (g p.1 y) = T.1.curve p.1 y := fun p hp y hy => by
    obtain ⟨x, hx, hc, -⟩ :=
      exists_drawn hT hinj (hI _ (hsub p hy)) (hin p hp (mem_image_of_mem _ hy))
    simp only [hgdef, Function.comp_apply, hc, hgφ]
    exact ⟨.inl ⟨x, hx, rfl⟩, trivial⟩
  have hgsm : ∀ p, In p → ContDiffOn ℝ 1 (g p.1) (Icc (lo p) (hi p)) := fun p hp y hy =>
    ((contDiffAt_invFun hφ (image_subset_range _ _ (hin p hp (mem_image_of_mem _ hy)))).of_le
      (by simp)).comp_contDiffWithinAt y
      ((((contDiffOn_curve T.1 p.1).of_le (by simp)).mono ((hsub p).trans (hI p.1))) y hy)
  -- the arcs at the crossings
  have hp : ∀ a, ∃ p : J, p.1 = ea a ∧ ta a ∈ Ioo (lo p) (hi p) ∧
      Icc (lo p) (hi p) ⊆ Icc (ta a - η) (ta a + η) ∧ In p := fun a => by
    have hta' : ta a ∉ (fun b => ta b - η) '' {b | ea b = ea a} ∪
        (fun b => ta b + η) '' {b | ea b = ea a} := by
      rintro (⟨b, hb, hbe⟩ | ⟨b, hb, hbe⟩) <;>
      · simp only at hbe
        have h1 := hgap a b hb fun h => by subst h; linarith
        rw [show |ta b - ta a| = η by rw [← hbe]; simp [abs_of_pos hη0]] at h1
        exact lt_irrefl _ h1
    obtain ⟨j, hj, hjt⟩ := hfind (ea a) (ta a) (hta a) hta'
      (hca a ▸ mem_image_of_mem φ (hptM a))
    refine ⟨⟨ea a, ⟨j, hj⟩⟩, rfl, hjt, Icc_subset_Icc ?_ ?_, ?_⟩
    · refine not_lt.1 fun h => havoid (ea a) j hj (ta a - η) (.inl ⟨a, rfl, rfl⟩)
        ⟨h, by linarith [hjt.2]⟩
    · refine not_lt.1 fun h => havoid (ea a) j hj (ta a + η) (.inr ⟨a, rfl, rfl⟩)
        ⟨by linarith [hjt.1], h⟩
    · exact ((hside (ea a) j hj).resolve_right fun h => h.1 (mem_image_of_mem _ hjt)
        (hca a ▸ mem_image_of_mem φ (hbox (hptP a)))).1
  choose pa hpe hpt' hpsub hpIn using hp
  let I : S × Bool → ι := fun a => .inl ⟨pa a, hpIn a⟩
  have harc : ∀ a, IsArcThrough (pt a).framed.proj (r a.1) (β (I a)) ∧
      m (I a) = pointWeight deg (pt a) := fun a => by
    have hga : g (pa a).1 (ta a) = (pt a).framed.proj := by
      simp only [hgdef, Function.comp_apply, hpe, hca, hgφ]
    obtain ⟨hsign, harc'⟩ := isArcThrough_arc (g := g (pa a).1) (r := r a.1) (D := D a)
      (hpt' a) (hpt a).2.1 fun x hx => by
        rw [hga, hpe a]
        exact ⟨(hD a x (hpsub a hx)).1, fun y hy => (hD a x (hpsub a hx)).2 y (hpsub a hy)⟩
    refine ⟨hga ▸ harc', ?_⟩
    have hcol' : T.1.strandColour (pa a).1 = (pt a).colour := (hpe a).symm ▸ hcol a
    show w (pa a) = _
    simp only [w, pointWeight, hcol']
    split_ifs with h1 h2 h2
    · exact absurd h1 (hsign.1 h2)
    · ring
    · ring
    · exact absurd (hsign.2 h1) h2
  have honly : ∀ a i, (pt a).framed.proj ∈ range (β i) → i = I a := fun a i hi' => by
    rcases i with ⟨p, hp'⟩ | x
    · obtain ⟨y, hy, hye⟩ := range_arc_subset _ _ _ hi'
      rw [hdir] at hy
      obtain ⟨he, rfl⟩ := huniq a p.1 y (hsub p hy)
        (by rw [← (hgin p hp' y hy).2, hye])
      obtain ⟨e, j⟩ := p
      dsimp only [lo, hi] at hy he
      subst he
      obtain ⟨j', hj'⟩ : ∃ j' : Fin (n (ea a)), pa a = ⟨ea a, j'⟩ := by
        have := hpe a
        generalize pa a = q at this ⊢
        obtain ⟨e', j'⟩ := q
        dsimp only at this
        subst this
        exact ⟨j', rfl⟩
      have h := hpt' a
      rw [hj'] at h
      dsimp only [lo, hi] at h
      have e1 := (hmono (ea a)).lt_iff_lt.1 (hy.1.trans_lt h.2)
      have e2 := (hmono (ea a)).lt_iff_lt.1 (h.1.trans_le hy.2)
      obtain rfl : j = j' := Fin.ext (by omega)
      exact congrArg Sum.inl (Subtype.ext hj'.symm)
    · exact absurd (hγIx x hi') ((hpt a).2.2.2 _ (hx x.1))
  have hIinj : Injective I := fun a b h => by
    have hp' : pa a = pa b := congrArg Subtype.val (Sum.inl_injective h)
    have he : ea a = ea b := by rw [← hpe a, ← hpe b, hp']
    by_contra hne'
    have h1 := hgap a b he.symm (Ne.symm hne')
    have h2 := hpsub a (hp' ▸ Ioo_subset_Icc_self (hpt' b))
    rw [lt_abs] at h1
    rcases h1 with h1 | h1 <;> linarith [h2.1, h2.2]
  -- the chain outside
  let mA : {p : J // ¬ In p} → ℤ := fun p => deg (T.1.strandColour p.1.1)
  let γA : {p : J // ¬ In p} → ℝ → V := fun p => arc (T.1.curve p.1.1) (lo p) (hi p)
  have hγ : ∀ p : J, ContDiffOn ℝ 1 (T.1.curve p.1) (Icc (lo p) (hi p)) := fun p =>
    ((contDiffOn_curve T.1 p.1).of_le (by simp)).mono ((hsub p).trans (hI p.1))
  have hA : IsSmooth (family mA γA) := isSmooth_family fun p =>
    ⟨contDiff_arc (hγ p.1) (uIcc_of_le (hlohi p.1).le).le, range_arc_subset_image _ _ _⟩
  have hOpts : points (family mA γA + outerSpokes deg K) ⊆ outerSet φ T.1 := by
    refine points_add_subset.trans (union_subset ?_ ?_)
    · refine (points_family_subset _ _).trans (iUnion_subset fun p => ?_)
      refine (range_arc_subset _ _ _).trans ?_
      rw [uIcc_of_le (hlohi p.1).le]
      exact fun z hz => ⟨by obtain ⟨y, hy, rfl⟩ := hz; exact hflow _ _ (hI _ (hsub _ hy)),
        (hout p.1 p.2).2 hz⟩
    · exact hspokesO
  have hloA : ∀ {F : V → V →L[ℝ] ℝ}, ContinuousOn F (flowSet T.1) → ∀ p : {p : J // ¬ In p},
      flux F (Finsupp.single (γA p) (mA p)) = (deg (T.1.strandColour p.1.1) : ℝ) *
        ∫ y in lo p..hi p, F (T.1.curve p.1.1 y) (speed T.1 p.1.1 y) := fun {F} hF p =>
    flux_arc_curve T.1 p.1.1 (hlohi p.1) ((hsub _).trans (hI _)) (uIcc_of_le (hlohi p.1).le).le
      (hF.mono fun z hz => by
        obtain ⟨y, hy, rfl⟩ := hz
        exact hflow _ _ (hI _ (hsub _ (uIcc_of_le (hlohi p.1).le ▸ hy)))) _
  refine ⟨ι, inferInstance, m, β, family mA γA + outerSpokes deg K,
    fun k => I (k, false), fun k => I (k, true), hA.add hspokes, hOpts, ?_, ?_, ?_, ?_,
    fun k => ⟨(harc (k, false)).1, (harc (k, true)).1, (harc (k, false)).2, (harc (k, true)).2⟩,
    fun k i => ⟨honly (k, false) i, honly (k, true) i⟩,
    fun k l h => congrArg Prod.fst (hIinj h)⟩
  · rintro (⟨p, hp'⟩ | x)
    · exact isSmooth_arc (hgsm p hp') (hdir p).le 1
    · exact hγIs x
  · rintro (⟨p, hp'⟩ | x)
    · refine ⟨(range_arc_subset _ _ _).trans ?_, ?_⟩
      · rw [hdir]
        rintro _ ⟨y, hy, rfl⟩
        exact (hgin p hp' y hy).1
      · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
        have hy := hdir p ▸ arc_time_mem (src p) (dst p) y
        exact ((hgin p hp' _ hy).2.symm ▸ hflow _ _ (hI _ (hsub p hy)) :)
    · refine ⟨hγIP x, ?_⟩
      rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      exact mem_iUnion.2 ⟨.inr ⟨x.1, x.2⟩, flat y, flat_mem_Icc y, (congrFun (hγIe x) y).symm⟩
  · intro F hF
    have hin' : ∀ p : {p : J // In p},
        flux F (Finsupp.single (φ ∘ β (.inl p)) (m (.inl p))) =
          (deg (T.1.strandColour p.1.1) : ℝ) *
            ∫ y in lo p..hi p, F (T.1.curve p.1.1 y) (speed T.1 p.1.1 y) := by
      rintro ⟨p, hp'⟩
      have e : φ ∘ β (.inl ⟨p, hp'⟩) = arc (T.1.curve p.1) (src p) (dst p) := funext fun y =>
        (hgin p hp' _ (hdir p ▸ arc_time_mem (src p) (dst p) y)).2
      rw [e, flux_arc_curve T.1 p.1 (hlohi p) ((hsub p).trans (hI _)) (hdir p).le
        (hF.mono fun z hz => by
          obtain ⟨y, hy, rfl⟩ := hz
          exact hflow _ _ (hI _ (hsub _ (hdir p ▸ hy))))]
      show ((w p : ℤ) : ℝ) * _ = _
      simp only [src, dst, w]
      split_ifs
      · rw [intervalIntegral.integral_symm]
        push_cast
        ring
      · rfl
    have hstr := sum_integral_pieces hτ hc0 hcn (fun e => (deg (T.1.strandColour e) : ℝ))
      (fun e y => F (T.1.curve e y) (speed T.1 e y))
      (fun p => ((continuousOn_integrand T.1 hflow hF p.1).mono (by
        rw [uIcc_of_le (hlohi p).le]; exact (hsub p).trans (hI _))).intervalIntegrable)
      (fun i y => by simp only [periodic_curve T.1 i y, periodic_speed T.1 i y])
    rw [flux_flowChain T.1 deg hF, hstr, ← Fintype.sum_subtype_add_sum_subtype In,
      ← Finset.sum_add_sum_compl C, ← Finset.sum_coe_sort C, ← Finset.sum_coe_sort Cᶜ, map_add,
      map_add, mapChain_family, hCspokes]
    simp only [family, map_sum]
    have key : ∀ f : ι → ℝ, ∑ i, f i = (∑ p, f (.inl p)) + ∑ x, f (.inr x) := fun f =>
      Fintype.sum_sum_type f
    rw [key]
    simp only [hin', hloA hF, m, β, Sum.elim_inr, hγIe, Fintype.sum_sigma]
    ring
  · intro F hF
    have hB : IsClosed (φ '' closedBox) := ((isCompact_box 1).image hφ.1.continuous).isClosed
    rw [map_add, ← sum_outer_pieces hI hτ hmono hc0 hcn hB In (fun p hp => hp.trans hMB)
      (fun p hp => (hout p hp).1) deg hF]
    simp only [family, map_sum, hloA hF.continuousOn]
    rfl

end Canon.Skein.RibbonLinking
