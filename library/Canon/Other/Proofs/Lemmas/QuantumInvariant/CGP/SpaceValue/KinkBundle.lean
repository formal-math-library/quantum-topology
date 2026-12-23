import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.CylinderMoves
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.KinkProfile
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.KinkScale
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.TwistedBundle
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Loops

/-!
# A change of framing is a full twist of one strand

Two framings of a loop on the wall that differ by turns are those of graphs that, seen in a thin
stretched cylinder round a vertical piece of the loop, are a bundle of one strand and the same
bundle given as many full twists.

## Main results

* `Canon.CylinderProfile.exists_kink_bundle`
-/

noncomputable section

open Set Real Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

open Skein.Encircled (side side_mul_self)
open Skein.RibbonExamples (Space)

/-- On the axis the differential of the full twist turns horizontal vectors. -/
lemma fderiv_fullTwist_axis (k : ℤ) (z : ℝ) {w : Space} (hw : w 2 = 0) :
    fderiv ℝ (fullTwist k) !₂[0, 0, z] w =
      rotateVertical (2 * π * k * smoothTransition ((z + 1) / 2)) w := by
  set x : Space := !₂[0, 0, z]
  set a := 2 * π * k * smoothTransition ((z + 1) / 2)
  have hx : x ∉ twistWall := fun h => by simpa [x] using h.1
  have hline : HasDerivAt (fun τ : ℝ => x + τ • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have hd := ((contDiffAt_fullTwist k hx).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasDerivAt (fun τ : ℝ => fullTwist k (x + τ • w)) (fderiv ℝ (fullTwist k) x w) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := fullTwist k) (0 : ℝ) (by simpa using hd) hline
  have h2 : HasDerivAt (fun τ : ℝ => fullTwist k (x + τ • w)) (rotateVertical a w) 0 := by
    have e : (fun τ : ℝ => fullTwist k (x + τ • w)) =ᶠ[𝓝 0]
        fun τ => x + τ • rotateVertical a w := by
      have hc : Continuous fun τ : ℝ => (τ * w 0) ^ 2 + (τ * w 1) ^ 2 := by fun_prop
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds
        (show (0 * w 0) ^ 2 + (0 * w 1) ^ 2 < (1 : ℝ) by simp)] with τ hτ
      rw [fullTwist, if_pos (by simpa [x] using hτ)]
      ext i
      fin_cases i <;> simp [x, a, rotateVertical, hw] <;> ring
    refine HasDerivAt.congr_of_eventuallyEq ?_ e
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (rotateVertical a w)).const_add x
  exact h1.unique h2

namespace CylinderProfile

variable {r : ℕ} [r.AtLeastTwo]

/-- A loop on the wall misses a graph that avoids it. -/
lemma disjoint_of_wall (o : Bool) (P : CylinderProfile) (hP : ∀ t, |P.height t| ≤ 1)
    {G : SpaceRibbonGraph r} (hG : Disjoint G.1.image twistWall) :
    Disjoint (P.toLink o).toFramedLink.image G.1.image := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ hm
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
  refine disjoint_left.1 hG hm ⟨?_, ?_⟩
  · show (P.curve o t) 0 ^ 2 + (P.curve o t) 1 ^ 2 = 1
    simp only [curve, point, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination sin (P.angle t) ^ 2 * side_mul_self o + cos_sq_add_sin_sq (P.angle t)
  · show |(P.curve o t) 2| ≤ 1
    simpa [curve, point] using hP t

lemma abs_height_kink (m : ℤ) (t : ℝ) : |(kink m).height t| ≤ 1 := abs_sin_le_one _

/-- On the piece the loop is vertical over `(1, 0, 0)`. -/
lemma curve_kink_piece (m : ℤ) (o : Bool) {t : ℝ} (n : ℤ) (h : |t - n| ≤ 1 / 6) :
    (kink m).curve o t = !₂[1, 0, sin (2 * π * t)] ∧
      deriv ((kink m).curve o) t = !₂[0, 0, deriv (kink m).height t] := by
  obtain ⟨ha, hd, -, -⟩ := kink_piece m n h
  have hh : (kink m).height t = sin (2 * π * t) := rfl
  constructor
  · simp only [curve, point, ha, hh, cos_int_mul_two_pi]
    rw [show sin ((n : ℝ) * (2 * π)) = 0 by simpa using sin_add_int_mul_two_pi 0 n]
    simp
  · rw [deriv_curve, hd]
    simp

/-- On the piece the framing is horizontal and turns with the twist. -/
lemma field_kink_piece (m : ℤ) (o : Bool) {t : ℝ} (n : ℤ) (h : |t - n| ≤ 1 / 6) :
    (kink m).field o t =
      !₂[-cos (m * (2 * π) * smoothTransition ((3 * sin (2 * π * t) + 1) / 2)),
        side o * sin (m * (2 * π) * smoothTransition ((3 * sin (2 * π * t) + 1) / 2)), 0] := by
  obtain ⟨ha, hd, hθ, hz⟩ := kink_piece m n h
  have hsp : (kink m).speed t = deriv (kink m).height t := by
    simp [speed, hd, Real.sqrt_sq hz.le]
  simp only [field, normal, radial, hsp, hd, ha, hθ, cos_add_int_mul_two_pi,
    sin_add_int_mul_two_pi, cos_int_mul_two_pi]
  rw [show sin ((n : ℝ) * (2 * π)) = 0 by simpa using sin_add_int_mul_two_pi 0 n]
  ext i
  fin_cases i <;> simp
  field_simp

/-- Off the pieces the turns do not show. -/
lemma field_kink_off (m : ℤ) (o : Bool) {t : ℝ} (h : ∀ n : ℤ, 1 / 6 ≤ |t - n|) :
    (kink m).field o t = (kink 0).field o t := by
  obtain ⟨j, hj⟩ : ∃ j : ℤ, kinkShare t = j := by
    rcases le_abs'.1 (h ⌊t + 1 / 2⌋) with h' | h'
    · exact ⟨⌊t + 1 / 2⌋, by rw [kinkShare, kinkStep_eq_zero (by linarith), add_zero]⟩
    · refine ⟨⌊t + 1 / 2⌋ + 1, ?_⟩
      rw [kinkShare, kinkStep_eq_one (by linarith)]
      push_cast; rfl
  simp only [field, normal, speed, kink, hj]
  rw [show (m : ℝ) * (2 * π) * (j : ℝ) = ((m * j : ℤ) : ℝ) * (2 * π) by push_cast; ring,
    cos_int_mul_two_pi,
    show sin (((m * j : ℤ) : ℝ) * (2 * π)) = 0 by simpa using sin_add_int_mul_two_pi 0 (m * j)]
  simp

/-- A stretched thin cylinder round the vertical piece misses a graph off the wall and the rest of
the loop. -/
lemma exists_clear_stretch (o : Bool) (G : SpaceRibbonGraph r)
    (hG : Disjoint G.1.image twistWall) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ x, kinkStretch ε x ∈ bundleCylinder 2 → x ∉ G.1.image) ∧
      ∀ t, kinkStretch ε ((kink 0).curve o t) ∈ bundleCylinder 2 → ∃ n : ℤ, |t - n| < 1 / 6 := by
  set S : Set Space := (fun z : ℝ => !₂[1, 0, z]) '' Icc (-(2 / 3)) (2 / 3)
  set Z : Set Space := G.1.image ∪ (kink 0).curve o '' Icc (1 / 6) (5 / 6)
  have hS : IsCompact S := isCompact_Icc.image
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop))
  have hZ : IsClosed Z := G.1.isCompact_image.isClosed.union
    (isCompact_Icc.image ((kink 0).contDiff_curve o).continuous).isClosed
  have hSZ : S ⊆ Zᶜ := by
    rintro _ ⟨z, hz, rfl⟩ (hx | ⟨t, ht, e⟩)
    · exact disjoint_left.1 hG hx ⟨by simp, abs_le.2
        ⟨by simp; linarith [hz.1], by simp; linarith [hz.2]⟩⟩
    · have e0 := congrArg (fun x : Space => x 0) e
      have e2 := congrArg (fun x : Space => x 2) e
      simp [curve, point] at e0 e2
      obtain ⟨n, hn⟩ := kink_piece_of_mem 0 (by rw [e2]; exact abs_le.2 hz) e0
      obtain ⟨h1, h2⟩ := abs_lt.1 hn
      have a : (0 : ℤ) < n := Int.cast_lt.1 (show ((0 : ℤ) : ℝ) < n by push_cast; linarith [ht.1])
      have b : n < 1 := Int.cast_lt.1 (show (n : ℝ) < ((1 : ℤ) : ℝ) by push_cast; linarith [ht.2])
      omega
  obtain ⟨δ, hδ, hsub⟩ := hS.exists_cthickening_subset_open hZ.isOpen_compl hSZ
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  have key : ∀ x, kinkStretch (δ / 2) x ∈ bundleCylinder 2 → x ∉ Z := fun x hx => by
    obtain ⟨h0, h2⟩ := hx
    simp [kinkStretch, kinkLinear_apply, kinkCentre] at h0 h2
    have hz : |x 2| ≤ 2 / 3 := by
      linarith
    refine fun hxZ => hsub (Metric.mem_cthickening_of_dist_le x _ δ S
      ⟨x 2, abs_le.1 hz, rfl⟩ ?_) hxZ
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
    refine Real.sqrt_le_iff.2 ⟨hδ.le, ?_⟩
    simp [Real.dist_eq]
    have e : (2 / δ * (x 0 - 1)) ^ 2 + (2 / δ * x 1) ^ 2 =
        (2 / δ) ^ 2 * ((x 0 - 1) ^ 2 + x 1 ^ 2) := by ring
    rw [e] at h0
    field_simp at h0
    nlinarith
  refine ⟨fun x hx hm => key x hx (.inl hm), fun t ht => ?_⟩
  by_contra! h
  have hfr : Int.fract t ∈ Icc (1 / 6 : ℝ) (5 / 6) := by
    have hf := Int.fract_add_floor t
    have h0 := Int.fract_nonneg t
    have h1 := Int.fract_lt_one t
    constructor
    · have := h ⌊t⌋
      rw [abs_of_nonneg (by linarith)] at this
      linarith
    · have := h (⌊t⌋ + 1)
      push_cast at this
      rw [abs_of_nonpos (by linarith)] at this
      linarith
  refine key _ ht (.inr ⟨Int.fract t, hfr, ?_⟩)
  have e := (show Periodic ((kink 0).curve o) 1 from
    ((kink 0).toLink o).periodic ⟨0, Nat.one_pos⟩).sub_int_mul_eq (x := t) ⌊t⌋
  rw [mul_one] at e
  exact e

/-- **A change of framing is a twist.** Off the wall, a loop of degree zero with a graph is
isotopic to a bundle of one strand, and the loop of degree `-σ k`, `σ` the sign of its direction,
with the graph to that bundle given `k` full twists. -/
theorem exists_kink_bundle (o : Bool) (G : SpaceRibbonGraph r) (hG : Disjoint G.1.image twistWall)
    (U : UnrolledWeightModule r) (k : ℤ) (P Q : CylinderProfile)
    (hP : ∀ t, 0 < deriv P.angle t) (hQ : ∀ t, 0 < deriv Q.angle t) (hPd : P.degree = 0)
    (hQd : Q.degree = bif o then -k else k) (hPh : ∀ t, |P.height t| ≤ 1)
    (hQh : ∀ t, |Q.height t| ≤ 1) :
    ∃ T T' : SpaceRibbonGraph r, T.1.IsDiscBundle 2 [(U, true)] ∧
      (∀ a, ∀ u ∈ T.1.domain a, T.1.curve a u ∈ bundleCylinder 2 →
        ∃ b : ℝ, |b| = 1 ∧ ((T.1.band a u).2 : Space) = b • EuclideanSpace.single 0 1) ∧
      EmbeddedRibbonGraph.IsCarriedBy (fullTwist k) T.1 T'.1 ∧
      (G.withLoops (P.toLink o).toFramedLink (fun _ => U)
        (disjoint_of_wall o P hPh hG)).IsIsotopic T ∧
      (G.withLoops (Q.toLink o).toFramedLink (fun _ => U)
        (disjoint_of_wall o Q hQh hG)).IsIsotopic T' := by
  obtain ⟨ε, hε, hclear, hpiece⟩ := exists_clear_stretch o G hG
  set m : ℤ := bif o then -k else k
  have hd := fun j : ℤ => disjoint_of_wall o (kink j) (abs_height_kink j) hG
  set L := fun j : ℤ => ((kink j).toLink o).stretch ε hε
  let T := fun j : ℤ => (G.stretched ε hε).withLoops (L j).toFramedLink (fun _ => U)
    (G.disjoint_stretch ε hε _ (hd j))
  have hiso : ∀ (j : ℤ) (R : CylinderProfile) (hR : ∀ t, 0 < deriv R.angle t)
      (hRh : ∀ t, |R.height t| ≤ 1), R.degree = j →
      (G.withLoops (R.toLink o).toFramedLink (fun _ => U)
        (disjoint_of_wall o R hRh hG)).IsIsotopic (T j) := fun j R hR hRh hRd =>
    Relation.EqvGen.trans _ _ _
      (withLoops_isIsotopic o G hG R (kink j) hR hRd hRh (abs_height_kink j) U _ (hd j))
      (G.withLoops_isIsotopic_stretched ε hε _ _ _)
  -- where the stretched loop is in the cylinder, and where the stretched graph is
  have hGout : ∀ y ∈ (G.stretched ε hε).1.image, y ∉ bundleCylinder 2 := fun y hy hc => by
    rw [show (G.stretched ε hε).1.image = kinkStretch ε '' G.1.image from
      G.1.image_map (contDiff_kinkStretch ε).contMDiff (kinkStretch_injective hε.ne')
        (injective_mfderiv_kinkStretch hε.ne')] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hclear x hc hx
  have hloop : ∀ (j : ℤ) {u : ℝ} (n : ℤ), |u - n| ≤ 1 / 6 →
      kinkStretch ε ((kink j).curve o u) = !₂[0, 0, 3 * sin (2 * π * u)] ∧
      deriv (fun t => kinkStretch ε ((kink j).curve o t)) u =
        !₂[0, 0, 3 * deriv (kink j).height u] ∧
      ε • kinkLinear ε ((kink j).field o u) =
        !₂[-cos (j * (2 * π) * smoothTransition ((3 * sin (2 * π * u) + 1) / 2)),
          side o * sin (j * (2 * π) * smoothTransition ((3 * sin (2 * π * u) + 1) / 2)), 0] :=
    fun j u n hn => by
      obtain ⟨hc, hv⟩ := curve_kink_piece j o n hn
      refine ⟨?_, ?_, ?_⟩
      · rw [hc]; ext i; fin_cases i <;> simp [kinkStretch, kinkLinear_apply, kinkCentre]
      · refine (((kink j).toLink o).deriv_curve_stretch ε hε ⟨0, Nat.one_pos⟩ u).trans ?_
        show kinkLinear ε (deriv ((kink j).curve o) u) = _
        rw [hv]; ext i; fin_cases i <;> simp [kinkLinear_apply]
      · rw [field_kink_piece j o n hn]
        ext i; fin_cases i <;> simp [kinkLinear_apply, hε.ne']
  refine ⟨T 0, T m, ⟨one_lt_two, ?_, ?_, ?_⟩, ?_, ?_, hiso 0 P hP hPh hPd, hiso m Q hQ hQh hQd⟩
  · intro c p hp hc
    obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective c
    rcases c with c | c
    · exact c.elim0
    · refine hGout _ ((G.stretched ε hε).1.coupon_mem_image c hp) ?_
      simpa [T, SpaceRibbonGraph.withLoops, EmbeddedRibbonGraph.union] using hc
  · rintro (a | a) u hu hc
    · induction a using Fin.addCases with
      | left a =>
        have hc' : kinkStretch ε ((kink 0).curve o u) ∈ bundleCylinder 2 := by
          rwa [show (T 0).1.curve (.inl (Fin.castAdd _ a)) u = kinkStretch ε ((kink 0).curve o u)
            from congrArg (fun b : ℝ → TangentBundle (𝓡 3) Space => (b u).proj)
              (Fin.append_left _ _ a)] at hc
        obtain ⟨n, hn⟩ := hpiece u hc'
        obtain ⟨hcu, hv, hf⟩ := hloop 0 n hn.le
        have hcurve : (T 0).1.curve (.inl (Fin.castAdd _ a)) =
            fun t => kinkStretch ε ((kink 0).curve o t) := funext fun t =>
          congrArg (fun b : ℝ → TangentBundle (𝓡 3) Space => (b t).proj) (Fin.append_left _ _ a)
        refine ⟨0, ?_, ?_, ?_, 3 * deriv (kink 0).height u, -1, ?_, ?_, ?_, ?_⟩
        · rw [congrFun hcurve u, hcu]; norm_num [Skein.lanePlace]
        · rw [congrFun hcurve u, hcu]; simp
        · exact Fin.append_left _ _ a
        · nlinarith [(kink_piece 0 n hn.le).2.2.2]
        · simpa using (kink_piece 0 n hn.le).2.2.2
        · show mfderivWithin 𝓘(ℝ) (𝓡 3) ((T 0).1.curve _) univ u (1 : ℝ) = _
          rw [mfderivWithin_univ, mfderiv_eq_fderiv, hcurve]
          show fderiv ℝ (fun t => kinkStretch ε ((kink 0).curve o t)) u 1 = _
          rw [fderiv_apply_one_eq_deriv, hv]
          ext i; fin_cases i <;> simp
        · refine (congrArg (fun b : ℝ → TangentBundle (𝓡 3) Space => ((b u).2 : Space))
            (Fin.append_left _ _ a)).trans (hf.trans ?_)
          show _ = ((-1 : ℝ) • EuclideanSpace.single 0 1 : Space)
          ext i; fin_cases i <;> simp
      | right a =>
        refine absurd hc (hGout _ ?_)
        have e : (T 0).1.curve (.inl (Fin.natAdd _ a)) u = (G.stretched ε hε).1.curve (.inl a) u :=
          congrArg (fun b : ℝ → TangentBundle (𝓡 3) Space => (b u).proj) (Fin.append_right _ _ a)
        rw [e]
        exact .inl (mem_iUnion.2 ⟨.inl a, u, hu, rfl⟩)
    · obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
      rcases a with a | a
      · exact a.elim0
      · refine absurd hc (hGout _ ?_)
        have e : (T 0).1.curve (.inr (finSumFinEquiv (.inr a))) u =
            (G.stretched ε hε).1.curve (.inr a) u := by
          simp [T, SpaceRibbonGraph.withLoops, EmbeddedRibbonGraph.union,
            EmbeddedRibbonGraph.curve, EmbeddedRibbonGraph.band]
        rw [e]
        exact .inl (mem_iUnion.2 ⟨.inr a, u, hu, rfl⟩)
  · intro j z hz
    obtain ⟨a⟩ : Nonempty (Fin ((L 0).toFramedLink.toRibbonGraph fun _ => U :
        SpaceRibbonGraph r).1.numLoops) := ⟨⟨0, Nat.one_pos⟩⟩
    refine ⟨.inl (Fin.castAdd _ a), arcsin (z / 3) / (2 * π), mem_univ _, ?_⟩
    have h3 : (2 : ℝ) / 3 ≤ sin (π / 3) := by
      rw [sin_pi_div_three]
      have : (4 : ℝ) / 3 < √3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
      linarith
    have hp := pi_pos
    have hb : |arcsin (z / 3) / (2 * π) - ((0 : ℤ) : ℝ)| ≤ 1 / 6 := by
      rw [Int.cast_zero, sub_zero, abs_div, abs_of_pos two_pi_pos, div_le_iff₀ two_pi_pos, abs_le]
      have hlo : -(π / 3) ≤ arcsin (z / 3) := by
        refine (le_arcsin_iff_sin_le ⟨by linarith, by linarith⟩
          ⟨by linarith [hz.1], by linarith [hz.2]⟩).2 ?_
        rw [sin_neg]; linarith [hz.1]
      have hhi : arcsin (z / 3) ≤ π / 3 := by
        refine (arcsin_le_iff_le_sin ⟨by linarith [hz.1], by linarith [hz.2]⟩
          ⟨by linarith, by linarith⟩).2 ?_
        linarith [hz.2]
      constructor <;> linarith
    have e : (T 0).1.curve (.inl (Fin.castAdd _ a)) (arcsin (z / 3) / (2 * π)) =
        kinkStretch ε ((kink 0).curve o (arcsin (z / 3) / (2 * π))) :=
      congrArg (fun b : ℝ → TangentBundle (𝓡 3) Space => (b (arcsin (z / 3) / (2 * π))).proj)
        (Fin.append_left _ _ a)
    rw [e, (hloop 0 0 hb).1]
    have hj : j = 0 := Fin.ext (by have := j.2; simp at this ⊢)
    subst hj
    have hs : sin (2 * π * (arcsin (z / 3) / (2 * π))) = z / 3 := by
      rw [mul_div_cancel₀ _ two_pi_pos.ne',
        sin_arcsin (by linarith [hz.1]) (by linarith [hz.2])]
    rw [hs]
    ext i
    fin_cases i <;> simp [Skein.lanePlace] <;> ring
  · rintro (a | a) u hu hc
    · induction a using Fin.addCases with
      | left a =>
        have hc' : kinkStretch ε ((kink 0).curve o u) ∈ bundleCylinder 2 := by
          rwa [show (T 0).1.curve (.inl (Fin.castAdd _ a)) u = kinkStretch ε ((kink 0).curve o u)
            from congrArg (fun b : ℝ → TangentBundle (𝓡 3) Space => (b u).proj)
              (Fin.append_left _ _ a)] at hc
        obtain ⟨n, hn⟩ := hpiece u hc'
        refine ⟨-1, by simp, (congrArg (fun b : ℝ → TangentBundle (𝓡 3) Space =>
          ((b u).2 : Space)) (Fin.append_left _ _ a)).trans ((hloop 0 n hn.le).2.2.trans ?_)⟩
        show _ = ((-1 : ℝ) • EuclideanSpace.single 0 1 : Space)
        ext i; fin_cases i <;> simp
      | right a =>
        refine absurd hc (hGout _ ?_)
        have e : (T 0).1.curve (.inl (Fin.natAdd _ a)) u = (G.stretched ε hε).1.curve (.inl a) u :=
          congrArg (fun b : ℝ → TangentBundle (𝓡 3) Space => (b u).proj) (Fin.append_right _ _ a)
        rw [e]
        exact .inl (mem_iUnion.2 ⟨.inl a, u, hu, rfl⟩)
    · obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
      rcases a with a | a
      · exact a.elim0
      · refine absurd hc (hGout _ ?_)
        have e : (T 0).1.curve (.inr (finSumFinEquiv (.inr a))) u =
            (G.stretched ε hε).1.curve (.inr a) u := by
          simp [T, SpaceRibbonGraph.withLoops, EmbeddedRibbonGraph.union,
            EmbeddedRibbonGraph.curve, EmbeddedRibbonGraph.band]
        rw [e]
        exact .inl (mem_iUnion.2 ⟨.inr a, u, hu, rfl⟩)
  · -- the twist carries the one onto the other
    have hev : ∀ y, y ∉ bundleCylinder 2 → fullTwist k =ᶠ[𝓝 y] id := fun y hy =>
      fullTwist_eventuallyEq_id_of_lt k (by
        by_contra! hn
        exact hy ⟨hn.1.trans (by norm_num), hn.2.trans one_le_two⟩)
    have hfix : ∀ y ∈ (G.stretched ε hε).1.image, ∀ b : TangentBundle (𝓡 3) Space, b.proj = y →
        tangentMap (𝓡 3) (𝓡 3) (fullTwist k) b = b := fun y hy b hb => by
      have e := hev b.proj (hb ▸ hGout y hy)
      refine Bundle.TotalSpace.ext e.self_of_nhds (heq_of_eq ?_)
      show mfderiv (𝓡 3) (𝓡 3) (fullTwist k) b.proj b.2 = b.2
      rw [e.mfderiv_eq, mfderiv_id]
      rfl
    refine EmbeddedRibbonGraph.IsCarriedBy.union
      ((L 0).isCarriedBy_toRibbonGraph (L m) (Equiv.refl _) (fullTwist k)
        (fun i => ⟨.id, fun t => ?_, ?_⟩) _)
      (.of_tangentMap_eq (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl)
        (fun i t => hfix _ ((G.stretched ε hε).1.loop_mem_image i t) _ rfl)
        (fun i t ht => hfix _ ((G.stretched ε hε).1.edge_mem_image i ht) _ rfl)
        fun c p hp => (hev _ (hGout _ ((G.stretched ε hε).1.coupon_mem_image c hp))).self_of_nhds)
      ((G.disjoint_stretch ε hε _ (hd 0)).mono_left
        (FramedLink.image_toRibbonGraph (L 0).toFramedLink _).le)
      ((G.disjoint_stretch ε hε _ (hd m)).mono_left
        (FramedLink.image_toRibbonGraph (L m).toFramedLink _).le)
    · show fullTwist k (kinkStretch ε ((kink 0).curve o t)) =
        kinkStretch ε ((kink 0).curve o t)
      by_cases hc : kinkStretch ε ((kink 0).curve o t) ∈ bundleCylinder 2
      · obtain ⟨n, hn⟩ := hpiece t hc
        rw [(hloop 0 n hn.le).1, fullTwist, if_pos (by simp)]
        ext i
        fin_cases i <;> simp [rotateVertical]
      · exact (hev _ hc).self_of_nhds
    · have e : (fun t => fderiv ℝ (fullTwist k) ((L 0).curve i t) ((L 0).framing i t)) =
          fun t => (L m).framing i (CircleReparam.id.toFun t) := funext fun t => by
        show fderiv ℝ (fullTwist k) (kinkStretch ε ((kink 0).curve o t))
          (ε • kinkLinear ε ((kink 0).field o t)) = ε • kinkLinear ε ((kink m).field o t)
        by_cases hn : ∃ n : ℤ, |t - n| < 1 / 6
        · obtain ⟨n, hn⟩ := hn
          rw [(hloop 0 n hn.le).1, (hloop 0 n hn.le).2.2, (hloop m n hn.le).2.2,
            fderiv_fullTwist_axis k _ (by simp)]
          ext i
          cases o <;> fin_cases i <;> simp [rotateVertical, m, side] <;> ring_nf
        · rw [(hev _ fun hc => hn (hpiece t hc)).fderiv_eq]
          push Not at hn
          simp [field_kink_off m o hn]
      rw [e]
      exact ((L m).isFraming i).homotopic_refl

end CylinderProfile

end Canon

end
