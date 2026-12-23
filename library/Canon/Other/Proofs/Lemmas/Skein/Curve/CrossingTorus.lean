import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.FibredBands
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.Angles
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.Squeeze
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedSymmetry

/-!
# The punctured torus of two curves that cross once

Two bands of a surface that agree near one point with the coordinates exchanged, and whose cores
meet nowhere else, are plumbed to an embedding of the punctured torus. So two simple closed curves
that cross transversely in one point are the longitude and the meridian, possibly reversed, of an
orientation preserving embedding.

## Main results

* `Skein.Torus.exists_embedding_of_transverse`
-/

noncomputable section

open Real Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Torus

open Plumbing

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- The two bands read in the angles: along the longitude the second, else the first. -/
def plumbBands (e e' : ℝ × ℝ → F) (ε : ℝ) (z : Torus) : F :=
  if |angle z.2| < ε then e' (angle z.1 / (2 * π), angle z.2 / (2 * π))
  else e (angle z.2 / (2 * π), angle z.1 / (2 * π))

/-- The points with an angle less than `ε`. -/
def axesRegion (ε : ℝ) : Set punctured :=
  {p | |angle (p : Torus).1| < ε ∨ |angle (p : Torus).2| < ε}

lemma isOpen_axesRegion {ε : ℝ} (hε : ε ≤ π) : IsOpen (axesRegion ε) := by
  have h : IsOpen (angle ⁻¹' Ioo (-ε) ε) :=
    isOpen_angle_preimage isOpen_Ioo fun h => by linarith [h.2]
  have : axesRegion ε = Subtype.val ⁻¹' ((Prod.fst ⁻¹' (angle ⁻¹' Ioo (-ε) ε)) ∪
      (Prod.snd ⁻¹' (angle ⁻¹' Ioo (-ε) ε))) := by
    ext p
    simp [axesRegion, abs_lt]
  rw [this]
  exact ((h.preimage continuous_fst).union (h.preimage continuous_snd)).preimage
    continuous_subtype_val

/-- An angle of a circle point differs from its parameter by whole turns. -/
lemma exists_angle_eq_add (θ : ℝ) : ∃ m : ℤ, angle (Circle.exp θ) / (2 * π) = θ / (2 * π) + m := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (exp_angle (Circle.exp θ))
  exact ⟨m, by rw [hm]; field_simp⟩

variable {e e' : ℝ × ℝ → F} {ε δ : ℝ}

omit [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] in
/-- Near the longitude the plumbing is the second band. -/
lemma plumbBands_eventuallyEq_right (hper : ∀ x s, e' (x + 1, s) = e' (x, s)) (hε : ε ≤ π)
    {v : ℝ × ℝ} (hv : |v.2| < ε) :
    plumbBands e e' ε ∘ angleMap 1 =ᶠ[𝓝 v] fun u => e' (u.1 / (2 * π), u.2 / (2 * π)) := by
  filter_upwards [(isOpen_lt (continuous_snd.abs) continuous_const).mem_nhds hv] with u hu
  have hu' : |u.2| < ε := hu
  have h2 : angle (angleMap 1 u).2 = u.2 := by
    simpa [angleMap] using angle_exp (lt_of_lt_of_le hu' hε)
  obtain ⟨m, hm⟩ := exists_angle_eq_add u.1
  simp only [comp_apply, plumbBands, h2, if_pos hu']
  rw [show angle (angleMap 1 u).1 / (2 * π) = u.1 / (2 * π) + m by simpa [angleMap] using hm,
    apply_add_int_of_periodic hper]

omit [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] in
/-- Near the meridian the plumbing is the first band. -/
lemma plumbBands_eventuallyEq_left (hper : ∀ x s, e (x + 1, s) = e (x, s))
    (hswap : ∀ x y, |x| < δ → |y| < δ → e' (x, y) = e (y, x)) (hεδ : ε ≤ 2 * π * δ) (hε : ε ≤ π)
    {v : ℝ × ℝ} (hv : |v.1| < ε) :
    plumbBands e e' ε ∘ angleMap 1 =ᶠ[𝓝 v] fun u => e (u.2 / (2 * π), u.1 / (2 * π)) := by
  filter_upwards [(isOpen_lt (continuous_fst.abs) continuous_const).mem_nhds hv] with u hu
  have hu' : |u.1| < ε := hu
  have h1 : angle (angleMap 1 u).1 = u.1 := by
    simpa [angleMap] using angle_exp (lt_of_lt_of_le hu' hε)
  have hsmall : ∀ t : ℝ, |t| < ε → |t / (2 * π)| < δ := fun t ht => by
    rw [abs_div, abs_of_pos two_pi_pos, div_lt_iff₀ two_pi_pos]
    linarith
  obtain ⟨m, hm⟩ := exists_angle_eq_add u.2
  have hm' : angle (angleMap 1 u).2 / (2 * π) = u.2 / (2 * π) + m := by
    simpa [angleMap] using hm
  simp only [comp_apply, plumbBands, h1]
  split_ifs with h
  · rw [hswap _ _ (hsmall _ hu') (hsmall _ h), hm', apply_add_int_of_periodic hper]
  · rw [hm', apply_add_int_of_periodic hper]

/-- The plumbing of two bands on the punctured torus. -/
def plumbMap (e e' : ℝ × ℝ → F) (ε : ℝ) (p : punctured) : F :=
  plumbBands e e' ε p

variable {w : ℝ}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- On the region of the axes the plumbing is smooth with bijective differentials. -/
lemma contMDiffAt_plumbBands (he : _root_.Canon.IsBandOn (EuclideanSpace ℝ (Fin 2)) e w)
    (he' : _root_.Canon.IsBandOn (EuclideanSpace ℝ (Fin 2)) e' w)
    (hswap : ∀ x y, |x| < δ → |y| < δ → e' (x, y) = e (y, x)) (hεδ : ε ≤ 2 * π * δ) (hε : ε ≤ π)
    (hεw : ε ≤ 2 * π * w) {z : Torus} (hz : |angle z.1| < ε ∨ |angle z.2| < ε) :
    ContMDiffAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ (plumbBands e e' ε) z ∧
      Bijective (differential ((𝓡 1).prod (𝓡 1)) (𝓡 2) (plumbBands e e' ε) z) := by
  set v : ℝ × ℝ := (angle z.1, angle z.2)
  have hzv : angleMap 1 v = z := Prod.ext (by simp [angleMap, v, exp_angle])
    (by simp [angleMap, v, exp_angle])
  have hstrip : ∀ x t : ℝ, |t| < ε → ((x, t / (2 * π)) : ℝ × ℝ) ∈ strip w := fun x t ht => by
    show |t / (2 * π)| < w
    rw [abs_div, abs_of_pos two_pi_pos, div_lt_iff₀ two_pi_pos]
    linarith
  obtain ⟨g, hg, hgb, hge⟩ : ∃ g : ℝ × ℝ → F, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g v ∧
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g v) ∧ plumbBands e e' ε ∘ angleMap 1 =ᶠ[𝓝 v] g := by
    rcases hz with h | h
    · let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := ((2 * π)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((2 * π)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ)
      have hL : Bijective L := ⟨fun a b hab => by
          simp [L, pi_ne_zero] at hab; exact Prod.ext hab.2 hab.1,
        fun a => ⟨(2 * π * a.2, 2 * π * a.1), by
          simp [L]; exact Prod.ext (by field_simp) (by field_simp)⟩⟩
      have hval : ∀ u, L u = (u.2 / (2 * π), u.1 / (2 * π)) := fun u => by simp [L]; ring_nf; simp
      have hmem : L v ∈ strip w := by rw [hval]; exact hstrip _ _ h
      refine ⟨e ∘ L, (he.contMDiffAt _ hmem).comp v L.contMDiff.contMDiffAt, ?_, ?_⟩
      · rw [mfderiv_comp v ((he.contMDiffAt _ hmem).mdifferentiableAt (by simp))
          L.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, L.fderiv]
        exact (he.bijective_mfderiv _ hmem).comp hL
      · exact (plumbBands_eventuallyEq_left he.periodic hswap hεδ hε h).trans
          (.of_forall fun u => congrArg e (hval u).symm)
    · let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := ((2 * π)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((2 * π)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      have hL : Bijective L := ⟨fun a b hab => by
          simp [L, pi_ne_zero] at hab; exact Prod.ext hab.1 hab.2,
        fun a => ⟨(2 * π * a.1, 2 * π * a.2), by
          simp [L]; exact Prod.ext (by field_simp) (by field_simp)⟩⟩
      have hval : ∀ u, L u = (u.1 / (2 * π), u.2 / (2 * π)) := fun u => by simp [L]; ring_nf; simp
      have hmem : L v ∈ strip w := by rw [hval]; exact hstrip _ _ h
      refine ⟨e' ∘ L, (he'.contMDiffAt _ hmem).comp v L.contMDiff.contMDiffAt, ?_, ?_⟩
      · rw [mfderiv_comp v ((he'.contMDiffAt _ hmem).mdifferentiableAt (by simp))
          L.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, L.fderiv]
        exact (he'.bijective_mfderiv _ hmem).comp hL
      · exact (plumbBands_eventuallyEq_right he'.periodic hε h).trans
          (.of_forall fun u => congrArg e' (hval u).symm)
  -- a section of the angles near `z`
  set s : Torus → ℝ × ℝ := fun y => (v.1 + angle (y.1 * Circle.exp (-v.1)),
    v.2 + angle (y.2 * Circle.exp (-v.2))) with hs_def
  have h1 : ∀ a : ℝ, Circle.exp a * Circle.exp (-a) = 1 := fun a => by
    rw [← Circle.exp_add, add_neg_cancel, Circle.exp_zero]
  have hsz : s z = v := by
    rw [← hzv]
    simp [hs_def, angleMap, angle_one]
  have hsec : ∀ y, angleMap 1 (s y) = y := fun y => by
    have h : ∀ (a : Circle) (x : ℝ), Circle.exp (x + angle (a * Circle.exp (-x))) = a := fun a x => by
      rw [Circle.exp_add, exp_angle, mul_left_comm, h1, mul_one]
    refine Prod.ext ?_ ?_ <;> simp only [hs_def, angleMap, Prod.fst_one, Prod.snd_one, one_mul] <;>
      exact h _ _
  have hs : ContMDiffAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℝ) ∞ s z := by
    have h : ∀ (c : Circle) (x : ℝ), c * Circle.exp (-x) = 1 → ContMDiffAt (𝓡 1) 𝓘(ℝ) ∞
        (fun a : Circle => x + angle (a * Circle.exp (-x))) c := fun c x hc => by
      refine contMDiffAt_const.add (ContMDiffAt.comp c (g := angle)
        (f := fun a : Circle => a * Circle.exp (-x)) ?_ contMDiff_mul_right.contMDiffAt)
      exact contMDiffAt_angle (by rw [hc, angle_one]; exact pi_pos)
    rw [← hzv]
    exact ((h _ _ (by simp [angleMap])).comp _ contMDiffAt_fst).prodMk_space
      ((h _ _ (by simp [angleMap])).comp _ contMDiffAt_snd)
  have hcs : plumbBands e e' ε = (plumbBands e e' ε ∘ angleMap 1) ∘ s :=
    funext fun y => (congrArg (plumbBands e e' ε) (hsec y)).symm
  have hsm : ContMDiffAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ (plumbBands e e' ε) z := by
    rw [hcs]
    exact ContMDiffAt.comp z (hsz ▸ hg.congr_of_eventuallyEq hge) hs
  refine ⟨hsm, ?_⟩
  have hA := (contMDiff_angleMap 1).mdifferentiableAt (x := v) (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hAb : Bijective (differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) v) :=
    (isOrientationPreserving_angleMap v).bijective
  have hcomp : differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (plumbBands e e' ε ∘ angleMap 1) v =
      (differential ((𝓡 1).prod (𝓡 1)) (𝓡 2) (plumbBands e e' ε) (angleMap 1 v)).comp
        (differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) v) :=
    differential_comp (hzv ▸ hsm.mdifferentiableAt (by simp)) hA
  have hb : Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (plumbBands e e' ε ∘ angleMap 1) v) := by
    show Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (plumbBands e e' ε ∘ angleMap 1) v)
    rw [hge.mfderiv_eq]
    exact hgb
  rw [hcomp, hzv] at hb
  exact ((Bijective.of_comp_iff _ hAb).1 hb)

omit [IsManifold (𝓡 2) ∞ F] in
/-- The plumbing is injective on a narrow region of the axes. -/
lemma exists_injOn_plumbMap (he : _root_.Canon.IsBandOn (EuclideanSpace ℝ (Fin 2)) e w)
    (he' : _root_.Canon.IsBandOn (EuclideanSpace ℝ (Fin 2)) e' w) (hδ : 0 < δ)
    (hswap : ∀ x y, |x| < δ → |y| < δ → e' (x, y) = e (y, x))
    (h1 : ∀ s t, e' (s, 0) = e (t, 0) → ∃ m : ℤ, s = m) :
    ∃ ε, 0 < ε ∧ ε ≤ π ∧ ε ≤ 2 * π * δ ∧ ε ≤ 2 * π * w ∧
      InjOn (plumbMap e e' ε) (axesRegion ε) := by
  have hw := he.pos
  obtain ⟨r, hr, hrδ, hrw, hr2⟩ : ∃ r, 0 < r ∧ r ≤ δ ∧ r ≤ w ∧ r < 1 / 2 :=
    ⟨min (min δ w) (1 / 4), lt_min (lt_min hδ hw) (by norm_num),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans_lt (by norm_num)⟩
  -- away from the crossing narrow bands are apart
  have hK : IsCompact (Icc r (1 - r) ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hev : ∀ᶠ st in 𝓝 ((0, 0) : ℝ × ℝ), ∀ q ∈ Icc r (1 - r) ×ˢ Icc (0 : ℝ) 1,
      e' (q.1, st.1) ≠ e (q.2, st.2) := by
    refine hK.eventually_forall_of_forall_eventually fun q hq => ?_
    have hne : e' (q.1, 0) ≠ e (q.2, 0) := fun h => by
      obtain ⟨m, hm⟩ := h1 _ _ h
      have h0 : (0 : ℝ) < m ∧ (m : ℝ) < 1 := ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
      have : 0 < m ∧ m < 1 := ⟨by exact_mod_cast h0.1, by exact_mod_cast h0.2⟩
      omega
    have c1 : ContinuousAt (fun x : (ℝ × ℝ) × (ℝ × ℝ) => e' (x.2.1, x.1.1)) ((0, 0), q) :=
      (he'.contMDiffAt (q.1, 0) (mk_zero_mem_strip hw _)).continuousAt.comp_of_eq
        (by fun_prop : ContinuousAt (fun x : (ℝ × ℝ) × (ℝ × ℝ) => ((x.2.1, x.1.1) : ℝ × ℝ)) ((0, 0), q)) rfl
    have c2 : ContinuousAt (fun x : (ℝ × ℝ) × (ℝ × ℝ) => e (x.2.2, x.1.2)) ((0, 0), q) :=
      (he.contMDiffAt (q.2, 0) (mk_zero_mem_strip hw _)).continuousAt.comp_of_eq
        (by fun_prop : ContinuousAt (fun x : (ℝ × ℝ) × (ℝ × ℝ) => ((x.2.2, x.1.2) : ℝ × ℝ)) ((0, 0), q)) rfl
    exact (c1.prodMk c2).eventually (isClosed_diagonal.isOpen_compl.mem_nhds hne)
  obtain ⟨η, hη, hηd⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨κ, hκ, hκη, hκr⟩ : ∃ κ, 0 < κ ∧ κ ≤ η ∧ κ ≤ r :=
    ⟨min η r, lt_min hη hr, min_le_left _ _, min_le_right _ _⟩
  have hπ := two_pi_pos
  refine ⟨2 * π * κ, by positivity, by nlinarith [pi_pos],
    mul_le_mul_of_nonneg_left (hκr.trans hrδ) hπ.le, mul_le_mul_of_nonneg_left (hκr.trans hrw) hπ.le,
    ?_⟩
  have hsmall : ∀ t : ℝ, |t| < 2 * π * κ → |t / (2 * π)| < κ := fun t ht => by
    rw [abs_div, abs_of_pos hπ, div_lt_iff₀ hπ]
    linarith
  -- a point of the second band on the first one is near the crossing
  have hkey : ∀ a b : ℝ × ℝ, |a.2| < κ → |b.2| < κ → e' a = e b →
      ∃ m n : ℤ, b.2 = a.1 - m ∧ b.1 = a.2 + n := by
    intro a b ha hb hab
    have hred : ∀ {f : ℝ × ℝ → F}, (∀ x s, f (x + 1, s) = f (x, s)) → ∀ c : ℝ × ℝ,
        f c = f (Int.fract c.1, c.2) := fun hf c => by
      conv_lhs => rw [show c = (Int.fract c.1 + ⌊c.1⌋, c.2) by rw [Int.fract_add_floor]]
      exact apply_add_int_of_periodic hf _ _ _
    have hout : Int.fract a.1 ∉ Icc r (1 - r) := fun hin => by
      refine hηd (y := (a.2, b.2)) ?_ (Int.fract a.1, Int.fract b.1)
        ⟨hin, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ ?_
      · simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
        exact max_lt (ha.trans_le hκη) (hb.trans_le hκη)
      · show e' (Int.fract a.1, a.2) = e (Int.fract b.1, b.2)
        rw [← hred he'.periodic, ← hred he.periodic, hab]
    obtain ⟨m, hm⟩ : ∃ m : ℤ, |a.1 - m| < r := by
      simp only [mem_Icc, not_and_or, not_le] at hout
      rcases hout with h | h
      · exact ⟨⌊a.1⌋, by rw [Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg _)]; exact h⟩
      · refine ⟨⌊a.1⌋ + 1, ?_⟩
        have e1 : a.1 - ((⌊a.1⌋ + 1 : ℤ) : ℝ) = Int.fract a.1 - 1 := by
          rw [← Int.self_sub_floor]; push_cast; ring
        rw [e1, abs_lt]
        constructor <;> linarith [Int.fract_lt_one a.1]
    have heq : e (a.2, a.1 - m) = e b := by
      rw [← hab, ← hswap _ _ (hm.trans_le hrδ) (ha.trans_le (hκr.trans hrδ)),
        show ((a.1 - m, a.2) : ℝ × ℝ) = (a.1 + ((-m : ℤ) : ℝ), a.2) by push_cast; rw [sub_eq_add_neg],
        apply_add_int_of_periodic he'.periodic]
    obtain ⟨e2, n, hn⟩ := he.injective_mod _ (show |a.1 - m| < w from hm.trans_le hrw) b
      (show |b.2| < w from hb.trans_le (hκr.trans hrw)) heq
    exact ⟨m, n, e2.symm, hn⟩
  -- angles that agree up to whole turns give the same point
  have hext : ∀ p q : punctured, (∃ m : ℤ, angle (q : Torus).1 / (2 * π) = angle (p : Torus).1 / (2 * π) + m) →
      (∃ m : ℤ, angle (q : Torus).2 / (2 * π) = angle (p : Torus).2 / (2 * π) + m) → p = q := by
    rintro p q ⟨m, hm⟩ ⟨n, hn⟩
    have h : ∀ (a b : Circle) (k : ℤ), angle b / (2 * π) = angle a / (2 * π) + k → a = b := fun a b k hk => by
      rw [← exp_angle a, ← exp_angle b, Circle.exp_eq_exp]
      exact ⟨-k, by field_simp at hk; push_cast; linarith⟩
    exact Subtype.ext (Prod.ext (h _ _ m hm) (h _ _ n hn))
  intro p hp q hq hpq
  simp only [plumbMap, plumbBands] at hpq
  have hw' : ∀ t : ℝ, |t| < 2 * π * κ → |t / (2 * π)| < w := fun t ht =>
    (hsmall t ht).trans_le (hκr.trans hrw)
  split_ifs at hpq with h h'
  · obtain ⟨e2, m, hm⟩ := he'.injective_mod _ (hw' _ h) _ (hw' _ h') hpq
    exact hext p q ⟨m, hm⟩ ⟨0, by simpa using e2.symm⟩
  · have hq1 := hq.resolve_right h'
    obtain ⟨m, n, hm, hn⟩ := hkey _ _ (hsmall _ h) (hsmall _ hq1) hpq
    exact hext p q ⟨-m, by simpa [sub_eq_add_neg] using hm⟩ ⟨n, hn⟩
  · have hp1 := hp.resolve_right h
    obtain ⟨m, n, hm, hn⟩ := hkey _ _ (hsmall _ ‹|angle (q : Torus).2| < 2 * π * κ›) (hsmall _ hp1)
      hpq.symm
    exact (hext q p ⟨-m, by simpa [sub_eq_add_neg] using hm⟩ ⟨n, hn⟩).symm
  · obtain ⟨e2, m, hm⟩ := he.injective_mod _ (hw' _ (hp.resolve_right h)) _
      (hw' _ (hq.resolve_right ‹_›)) hpq
    exact hext p q ⟨0, by simpa using e2.symm⟩ ⟨m, hm⟩

/-- The punctured torus is connected. -/
lemma isPreconnected_punctured : IsPreconnected (univ : Set punctured) := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, image_univ, Subtype.range_coe]
  have h0 : (0 : ℝ) ∈ Ioo (-π) π := ⟨neg_lt_zero.2 pi_pos, pi_pos⟩
  have h := (IsPreconnected.union ((0, 0) : ℝ × ℝ) (s := Ioo (-π) π ×ˢ univ) (t := univ ×ˢ Ioo (-π) π)
    ⟨h0, trivial⟩ ⟨trivial, h0⟩ ((convex_Ioo (-π) π).prod convex_univ).isPreconnected
    ((convex_univ (𝕜 := ℝ)).prod (convex_Ioo (-π) π)).isPreconnected).image (angleMap 1)
      (contMDiff_angleMap 1).continuous.continuousOn
  convert h using 1
  ext z
  constructor
  · intro hz
    have hz' : z ≠ puncture := hz
    refine ⟨(angle z.1, angle z.2), ?_, Prod.ext (by simp [angleMap, exp_angle])
      (by simp [angleMap, exp_angle])⟩
    rcases (angle_mem z.1).2.lt_or_eq with h1 | h1
    · exact Or.inl ⟨⟨(angle_mem _).1, h1⟩, trivial⟩
    · refine Or.inr ⟨trivial, (angle_mem _).1, (angle_mem z.2).2.lt_of_ne fun h2 => hz' ?_⟩
      exact Prod.ext (by rw [puncture, ← exp_angle z.1, h1]) (by rw [puncture, ← exp_angle z.2, h2])
  · rintro ⟨v, hv, rfl⟩
    show angleMap 1 v ≠ puncture
    rw [puncture_eq_angleMap]
    intro hp
    obtain ⟨⟨m, hm⟩, n, hn⟩ := angleMap_one_eq_iff.1 hp
    have key : ∀ (x : ℝ) (k : ℤ), x = π + k * (2 * π) → x ∈ Ioo (-π) π → False := fun x k hx hi => by
      have hk : (-1 : ℝ) < k ∧ (k : ℝ) < 0 :=
        ⟨by nlinarith [hi.1, pi_pos], by nlinarith [hi.2, pi_pos]⟩
      have : -1 < k ∧ k < 0 := ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
      omega
    rcases hv with hv | hv
    · exact key _ m hm hv.1
    · exact key _ n hn hv.2

/-- The reflection of the punctured torus in the meridian direction. -/
def mirror (p : punctured) : punctured :=
  ⟨((p : Torus).1, (p : Torus).2⁻¹), fun h => p.2 <| by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [puncture] at h1 h2
    refine Prod.ext h1 ?_
    rw [← inv_inv (p : Torus).2, h2, ← Circle.exp_neg]
    exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩⟩

lemma contMDiff_mirror : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ mirror :=
  (ContMDiff.subtypeVal_comp_iff punctured _).1
    ((contMDiff_fst.prodMk contMDiff_snd.inv).comp contMDiff_subtype_val)

lemma mirror_injective : Injective mirror := fun p q h => by
  have h1 := congrArg (fun x : punctured => (x : Torus).1) h
  have h2 := congrArg (fun x : punctured => (x : Torus).2) h
  exact Subtype.ext (Prod.ext h1 (inv_injective h2))

/-- The reflection reverses the orientation. -/
lemma preservesOrientationAt_mirror (p : punctured) :
    PreservesOrientationAt puncturedOrientation (-puncturedOrientation) mirror p := by
  set f : Torus → Torus := fun z => (z.1, z.2⁻¹)
  have hf : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ f :=
    contMDiff_fst.prodMk contMDiff_snd.inv
  have hA : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ (angleMap 1) := contMDiff_angleMap 1
  have hT : ∀ z, PreservesOrientationAt orientation (-orientation) f z := fun z => by
    obtain ⟨v, rfl⟩ : ∃ v, angleMap 1 v = z := ⟨(angle z.1, angle z.2),
      Prod.ext (by simp [angleMap, exp_angle]) (by simp [angleMap, exp_angle])⟩
    let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hL : PreservesOrientationAt planeManifoldOrientation (-planeManifoldOrientation) L v := by
      show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) L v).toLinearMap
        planeOrientation (-planeOrientation)
      rw [show differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) L v = L from
        (mfderiv_eq_fderiv (𝕜 := ℝ)).trans L.fderiv]
      refine (preservesOrientation_or_neg (A := L.toLinearMap) ⟨fun a b h => ?_, fun a =>
        ⟨(a.1, -a.2), by simp [L]⟩⟩ _ _).resolve_left fun h => ?_
      · simpa [L, Prod.ext_iff] using h
      · have h' := (preservesOrientation_self_iff_det_pos _ _).1 h
        rw [show (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = LinearMap.prodMap LinearMap.id (-LinearMap.id) by
          ext <;> simp [L], LinearMap.det_prodMap] at h'
        simp at h'
        linarith
    refine PreservesOrientationAt.of_comp_right (isOrientationPreserving_angleMap v) ?_
      (hf.mdifferentiableAt (by simp)) (hA.mdifferentiableAt (by simp))
    rw [show f ∘ angleMap 1 = angleMap 1 ∘ L from funext fun u => by
      simp [f, L, angleMap, Circle.exp_neg]]
    exact PreservesOrientationAt.comp
      (preservesOrientationAt_neg_neg_iff.2 (isOrientationPreserving_angleMap (L v))) hL
      (hA.mdifferentiableAt (by simp)) L.differentiableAt.mdifferentiableAt
  have hv : ∀ w : punctured, PreservesOrientationAt puncturedOrientation orientation
      (Subtype.val : punctured → Torus) w :=
    fun w => orientation.isOrientationPreserving_comap _ _ _ w
  refine (preservesOrientationAt_neg_neg_iff.2 (hv _)).of_comp_left ?_
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (contMDiff_mirror.mdifferentiableAt (by simp))
  exact PreservesOrientationAt.comp (g := f) (f := (Subtype.val : punctured → Torus)) (hT _) (hv p)
    (hf.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))

/-- Two simple closed curves that cross transversely at parameter zero and meet nowhere else are
the longitude and the meridian, perhaps reversed, of an embedded punctured torus. -/
theorem exists_embedding_of_transverse (o : ManifoldOrientation (𝓡 2) F)
    {a b : SimpleClosedCurve (𝓡 2) F} (h0 : a 0 = b 0) (ht : a.IsTransverse b)
    (h1 : ∀ s t, a s = b t → ∃ m : ℤ, s = m) :
    ∃ Φ : punctured → F, ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ Φ ∧ Injective Φ ∧
      IsOrientationPreserving puncturedOrientation o Φ ∧ (∀ t, Φ (x₁ t) = a t) ∧
      ((∀ t, Φ (x₂ t) = b t) ∨ ∀ t, Φ (x₂ t) = b (-t)) := by
  have h1' : ∀ s t, b s = a t → ∃ m : ℤ, s = m := fun s t h => by
    obtain ⟨m, rfl⟩ := h1 t s h.symm
    obtain ⟨n, hn⟩ := b.injective_mod 0 s (by
      rw [h, ← h0]
      simpa using (a.periodic.int_mul m 0).symm)
    exact ⟨n, by simpa using hn⟩
  obtain ⟨e, w, hes, hb, hcore, -⟩ := exists_isFibredBand o h0 ht h1 isOpen_univ (subset_univ _)
  obtain ⟨e', w', δ, hδ, hb', hcore', -, hswap⟩ :=
    exists_isFibredBand_swap o hes hb hcore h1' isOpen_univ (subset_univ _)
  have hw : 0 < min w w' := lt_min hb.band.pos hb'.band.pos
  have he := hb.band.mono hw (min_le_left _ _)
  have he' := hb'.band.mono hw (min_le_right _ _)
  obtain ⟨ε, hε, hεπ, hεδ, hεw, hinjOn⟩ := exists_injOn_plumbMap he he' hδ hswap fun s t h =>
    h1 s t (by rwa [hcore', hcore] at h)
  obtain ⟨P, hP⟩ := exists_push_into (isOpen_axesRegion hεπ) fun p hp => by
    rcases hp with h | h
    · exact Or.inl (by simp [h, angle_one, hε])
    · exact Or.inr (by simp [h, angle_one, hε])
  set Ψ := plumbMap e e' ε ∘ P.onPunctured 1 with hΨ
  have hv : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ (Subtype.val : punctured → Torus) :=
    contMDiff_subtype_val
  have hloc := fun p => contMDiffAt_plumbBands he he' hswap hεδ hεπ hεw (hP p)
  have hsm : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ Ψ := fun p =>
    ContMDiffAt.comp p (g := plumbMap e e' ε)
      ((hloc p).1.comp _ hv.contMDiffAt) (P.contMDiff_onPunctured_time 1).contMDiffAt
  have hbij : ∀ p, Bijective (differential ((𝓡 1).prod (𝓡 1)) (𝓡 2) Ψ p) := fun p => by
    rw [show Ψ = plumbBands e e' ε ∘ (Subtype.val ∘ P.onPunctured 1) from rfl,
      differential_comp (f := Subtype.val ∘ P.onPunctured 1) (g := plumbBands e e' ε)
        ((hloc p).1.mdifferentiableAt (by simp))
        ((hv.comp (P.contMDiff_onPunctured_time 1)).mdifferentiableAt (by simp)),
      differential_comp (hv.mdifferentiableAt (by simp))
        ((P.contMDiff_onPunctured_time 1).mdifferentiableAt (by simp))]
    exact (hloc p).2.comp
      ((show PreservesOrientationAt puncturedOrientation orientation Subtype.val
        (P.onPunctured 1 p) from orientation.isOrientationPreserving_comap _ _ _ _).bijective.comp
        (P.isOrientationPreserving_onPunctured 1 p).bijective)
  have hinj : Injective Ψ := fun p q h => P.onPunctured_injective 1 (hinjOn (hP p) (hP q) h)
  have hfix : ∀ p ∈ axes, P.onPunctured 1 p = p := fun p hp => Subtype.ext <|
    P.onTorus_of_notMem (fun h => (mem_range_squareChart.1 h).elim fun h1 h2 => hp.elim h1 h2) 1
  have hx₁ : ∀ t, Ψ (x₁ t) = a t := fun t => by
    have hm : (x₁ t : punctured) ∈ axes := Or.inr (by simp [coe_x₁, angleMap])
    rw [hΨ, comp_apply, hfix _ hm, plumbMap, coe_x₁]
    refine ((plumbBands_eventuallyEq_right (e := e) he'.periodic hεπ
      (v := (2 * π * t, 0)) (by simpa using hε)).self_of_nhds).trans ?_
    simp only [zero_div, hcore']
    congr 1
    field_simp
  have hx₂ : ∀ t, Ψ (x₂ t) = b t := fun t => by
    have hm : (x₂ t : punctured) ∈ axes := Or.inl (by simp [coe_x₂, angleMap])
    rw [hΨ, comp_apply, hfix _ hm, plumbMap, coe_x₂]
    refine ((plumbBands_eventuallyEq_left he.periodic hswap hεδ hεπ
      (v := (0, 2 * π * t)) (by simpa using hε)).self_of_nhds).trans ?_
    simp only [zero_div, hcore]
    congr 1
    field_simp
  have hpd : ∀ p, p ∈ univ → ContMDiffAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) 1 Ψ p :=
    fun p _ => (hsm p).of_le (by simp)
  rcases preservesOrientationAt_or_neg (o := puncturedOrientation) (o' := o) (hbij (x₁ 0)) with h | h
  · exact ⟨Ψ, hsm, hinj, fun p => PreservesOrientationAt.of_isPreconnected isPreconnected_punctured
      hpd (fun q _ => hbij q) (mem_univ _) h (mem_univ p), hx₁, Or.inl hx₂⟩
  · refine ⟨Ψ ∘ mirror, hsm.comp contMDiff_mirror, hinj.comp mirror_injective, fun p => ?_,
      fun t => ?_, Or.inr fun t => ?_⟩
    · refine PreservesOrientationAt.comp ?_ (preservesOrientationAt_mirror p)
        (hsm.mdifferentiableAt (by simp)) (contMDiff_mirror.mdifferentiableAt (by simp))
      exact preservesOrientationAt_neg_left_iff.2 (PreservesOrientationAt.of_isPreconnected
        isPreconnected_punctured hpd (fun q _ => hbij q) (mem_univ _) h (mem_univ _))
    · rw [comp_apply, show mirror (x₁ t) = x₁ t from Subtype.ext (by
        simp [mirror, coe_x₁, angleMap]), hx₁]
    · rw [comp_apply, show mirror (x₂ t) = x₂ (-t) from Subtype.ext (by
        simp [mirror, coe_x₂, angleMap, ← Circle.exp_neg]), hx₂]

end Canon.Skein.Torus

end
