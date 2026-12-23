import Canon.Other.Proofs.Lemmas.Skein.Encircling.Turn
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.TipPaths

/-!
# A turn on the leg of a tip

One full turn of the framing on the second leg of a straight tip multiplies the class by `-A³`:
in a box round a piece of that leg the tip is a straight strand with vertical framing.

## Main results

* `Canon.Skein.ShellTip.mk_legTurn`
-/

noncomputable section

open Real Set Filter Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein.ShellTip

open LineKink (Space framed axis oneTurn)
open Torus (squash Window toHeight angleMap)
open Encircling (axisSet lineSet graphPt IsStrand HoldsInBox framedGraph angleFrame IsTurning inBox)

/-- The linear part of the box round a piece of a leg, in the coordinates of a window. -/
def legLinear : Space ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => !₂[32 * x 2, -(32 * x 0), -(x 1 / 32)]
      map_add' := fun x y => by ext k; fin_cases k <;> simp <;> ring
      map_smul' := fun a x => by ext k; fin_cases k <;> simp <;> ring
      invFun := fun y => !₂[-(y 1 / 32), -(32 * y 2), y 0 / 32]
      left_inv := fun x => by ext k; fin_cases k <;> simp <;> ring
      right_inv := fun x => by ext k; fin_cases k <;> simp <;> ring }

lemma legLinear_apply (x : Space) : legLinear x = !₂[32 * x 2, -(32 * x 0), -(x 1 / 32)] := rfl

/-- The box round the straight part of the second leg over `q`. -/
def legBox (q : ℝ × ℝ) (x : Space) : Space :=
  !₂[q.1 + squash (32 * x 2) / 32, q.2 + squash (-(32 * x 0)) / 32, -3 / 8 - x 1 / 32]

/-- The window of angles round a point, counted in turns. -/
def legWindow (q : ℝ × ℝ) : Window where
  centre := (2 * π * q.1, 2 * π * q.2)
  fstEdge := (2 * π / 32, 0)
  sndEdge := (0, 2 * π / 32)
  det_pos := by simp
  small_fst := by
    rw [abs_zero, add_zero, abs_of_pos (by positivity)]; linarith [pi_le_four]
  small_snd := by
    rw [abs_zero, zero_add, abs_of_pos (by positivity)]; linarith [pi_le_four]

lemma shellPoint_comp_legBox (q : ℝ × ℝ) :
    shellPoint ∘ legBox q =
      (legWindow q).chart ∘ fun x => !₂[0, 0, -3 / 8] + legLinear x := by
  funext x
  simp [shellPoint, legBox, Window.chart, Window.planeMap, Window.angles, legWindow,
    legLinear_apply, Torus.angleCover, sub_eq_add_neg]
  congr 1
  ext1 <;> ring

lemma contDiff_legBox (q : ℝ × ℝ) : ContDiff ℝ ∞ (legBox q) := by
  have hp : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : Space => p k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  exact contDiff_point
    (contDiff_const.add ((Torus.contDiff_squash.comp (contDiff_const.mul (hp 2))).div_const 32))
    (contDiff_const.add
      ((Torus.contDiff_squash.comp (contDiff_const.mul (hp 0)).neg).div_const 32))
    (contDiff_const.sub ((hp 1).div_const 32))

lemma legBox_axis (q : ℝ × ℝ) (y : ℝ) : legBox q (axis y) = !₂[q.1, q.2, -3 / 8 - y / 32] := by
  have h0 : squash 0 = 0 := Torus.squash_eq_self (by simp)
  ext k; fin_cases k <;> simp [legBox, axis, h0]

lemma fderiv_legBox_axis (q : ℝ × ℝ) (y : ℝ) (v : Space) :
    fderiv ℝ (legBox q) (axis y) v = !₂[v 2, -v 0, -(v 1 / 32)] := by
  have hline : HasDerivAt (fun s : ℝ => axis y + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (axis y)
  have h := (((contDiff_legBox q).differentiable (by simp)) (axis y)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hs : ∀ a : ℝ, HasDerivAt (fun s : ℝ => squash (s * a) / 32) (a / 32) 0 := fun a => by
    have := (((Torus.contDiff_squash.differentiable (by simp) (0 * a)).hasDerivAt.comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).mul_const a)).div_const 32)
    simpa [Torus.deriv_squash_eq_one (show |(0 : ℝ)| < 1 by simp)] using this
  have h2 : HasDerivAt (fun s : ℝ => legBox q (axis y + s • v))
      !₂[v 2, -v 0, -(v 1 / 32)] 0 := by
    have := hasDerivAt_point ((hs (32 * v 2)).const_add q.1) ((hs (-(32 * v 0))).const_add q.2)
      ((((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add y).div_const 32 |>.const_sub (-3 / 8))
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · ext k; fin_cases k <;> simp
      ring
    · ext k
      fin_cases k <;> simp [legBox, axis] <;> ring_nf
  simpa using h.unique h2

lemma abs_squash_div_lt (x : ℝ) : |squash x / 32| < 1 / 8 := by
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 32 by norm_num)]
  linarith [Torus.squash_abs_lt x]

lemma two_lt_abs_of_legHeight_lt {t : ℝ} (h : legHeight t < -1 / 4) : 2 < |t| := by
  rcases lt_trichotomy |t| 2 with h1 | h1 | h1
  · linarith [lt_legHeight le_rfl h1]
  · linarith [legHeight_of_two_le h1.ge]
  · exact h1

/-- A straight tip meets the box round its second leg only on that leg. -/
lemma exists_of_shellPoint_eq_legBox {p w : ℝ × ℝ} (hhalf : ∃ n : ℤ, w.2 = n + 1 / 2) {φ : ℝ}
    {θ : ℝ → ℝ} {t : ℝ} {b : Space} (hb : b ∈ modelBox)
    (e : shellPoint (straightTip p w φ θ t).1 = shellPoint (legBox (p + w) b)) :
    b = axis (b 1) ∧ t = 5 / 2 + b 1 / 8 := by
  obtain ⟨⟨⟨m, hm⟩, n, hn⟩, h2⟩ := shellPoint_eq_iff.1 e
  simp [straightTip, tipArc, legBox] at hm hn h2
  obtain ⟨hb1, hb2⟩ := abs_lt.1 (hb 1)
  have ht := two_lt_abs_of_legHeight_lt (show legHeight t < -1 / 4 by linarith)
  rw [legHeight_of_two_le ht.le] at h2
  have hk : ∀ (x : ℝ) (k : ℤ), squash x / 32 + k = 0 → squash x = 0 := fun x k hx => by
    have hlt := abs_squash_div_lt x
    rw [show squash x / 32 = -k by linarith, abs_neg] at hlt
    have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by
      exact_mod_cast hlt.trans (show (1 / 8 : ℝ) < 1 by norm_num))
    simp [hk0] at hx
    exact hx
  rcases lt_abs.1 ht with hpos | hneg
  · rw [abs_of_pos (by linarith)] at h2
    rw [progress_of_ge hpos.le, one_mul] at hm hn
    have e0 := hk (32 * b 2) m (by linarith)
    have e1 := hk (-(32 * b 0)) n (by linarith)
    have hz : squash 0 = 0 := Torus.squash_eq_self (by simp)
    have f2 := Torus.squash_injective (e0.trans hz.symm)
    have f0 := Torus.squash_injective (e1.trans hz.symm)
    refine ⟨?_, by linarith⟩
    ext k
    fin_cases k <;> simp [axis]
    exacts [by linarith, by linarith]
  · exfalso
    rw [progress_of_le (by linarith), zero_mul] at hn
    obtain ⟨j, hj⟩ := hhalf
    have hlt := abs_squash_div_lt (-(32 * b 0))
    rw [show squash (-(32 * b 0)) / 32 = -((n + j : ℤ) : ℝ) - 1 / 2 by push_cast; linarith] at hlt
    obtain ⟨h3, h4⟩ := abs_lt.1 hlt
    rcases le_or_gt 0 (n + j) with h5 | h5
    · have : (0 : ℝ) ≤ ((n + j : ℤ) : ℝ) := by exact_mod_cast h5
      linarith
    · have : ((n + j : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : n + j ≤ -1)
      linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {𝕜 : Type*} [CommRing 𝕜] {A : 𝕜ˣ}
  {ι : Torus × openUnitInterval → M}
  (hs : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I ∞ ι) (hi : Function.Injective ι)
  (ho : IsOrientationPreserving (thickeningOrientation Torus.orientation) o ι)
include hs hi ho

omit [T2Space M] in
/-- The box round a piece of a leg is positively embedded. -/
lemma isPositiveEmbedding_legBox (q : ℝ × ℝ) :
    IsPositiveEmbedding o (ι ∘ shellPoint ∘ legBox q) := by
  have hw : IsPositiveEmbedding o (ι ∘ (legWindow q).chart) :=
    (legWindow q).isPositiveEmbedding_chart.comp hs hi ho
  have hdet : 0 < Matrix.det (Matrix.of fun i j => legLinear (EuclideanSpace.single j 1) i) := by
    simp [Matrix.det_fin_three, legLinear_apply]
  have hT : IsPositiveEmbedding (standardOrientation 3)
      fun x : Space => !₂[0, 0, -3 / 8] + legLinear x :=
    ⟨(legLinear.toHomeomorph.trans (Homeomorph.addLeft _)).isOpenEmbedding,
      (contDiff_const.add legLinear.contDiff).contMDiff, finrank_euclideanSpace_fin,
      Closure.isPositiveFrame_affine _ _ hdet _⟩
  rw [shellPoint_comp_legBox]
  exact hT.comp hw.2.1 hw.1.injective hw.isOrientationPreserving

omit hi ho [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
lemma framed_legBox_axis (q : ℝ × ℝ) (y : ℝ) (v : Space) :
    framed I (ι ∘ shellPoint ∘ legBox q) (axis y, v) =
      shellFramed I ι (!₂[q.1, q.2, -3 / 8 - y / 32], !₂[v 2, -v 0, -(v 1 / 32)]) := by
  rw [← legBox_axis q y, ← fderiv_legBox_axis q y v, framed, ← Function.comp_assoc,
    tangentMap_comp_at _ ((hs.comp contMDiff_shellPoint).mdifferentiableAt (by simp))
      ((contDiff_legBox q).contMDiff.mdifferentiableAt (n := ∞) (by simp))]
  exact congrArg (tangentMap (𝓡 3) I (ι ∘ shellPoint)) (Bundle.TotalSpace.ext rfl (heq_of_eq
    (DFunLike.congr_fun (Closure.differential_eq_fderiv _ _) v)))

/-- **A turn on a leg.** One full turn of the framing on the second leg, against the direction in
which the angle grows, multiplies the class by `-A³`. -/
theorem mk_legTurn {C : Set (TangentBundle I M)} {p w : ℝ × ℝ} {φ ρ b : ℝ} (hw : IsStep w)
    (hρ : 0 < ρ) (hdir : w = (ρ * cos φ, ρ * sin φ)) (hhalf : ∃ n : ℤ, w.2 = n + 1 / 2)
    {θ θ' : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ' : ContDiff ℝ ∞ θ')
    (hb : cos (b + φ) = 1) (hlow : ∀ t, t ≤ -2 → θ' t = θ t)
    (hhigh : ∀ t, 2 ≤ t → θ t = b ∧ θ' t = b - 2 * π)
    {L L' : FramedLink I M}
    (hL : HoldsArc (cap ι 3) C 3 (fun t => shellFramed I ι (straightTip p w φ θ t)) L)
    (hL' : HoldsArc (cap ι 3) C 3 (fun t => shellFramed I ι (straightTip p w φ θ' t)) L') :
    SkeinModule.mk o 𝕜 A L' = (-(A : 𝕜) ^ 3) • SkeinModule.mk o 𝕜 A L := by
  -- the turn is made over a short piece of the leg
  set θ'' : ℝ → ℝ := fun t => θ t - oneTurn (8 * (t - 5 / 2)) with hθ''def
  have hθ'' : ContDiff ℝ ∞ θ'' :=
    hθ.sub (LineKink.contDiff_oneTurn.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hout : ∀ t, 1 / 16 ≤ |t - 5 / 2| →
      tipFrame φ (θ'' t) t = tipFrame φ (θ t) t := fun t ht => by
    rcases le_abs.1 ht with h | h
    · simp only [θ'', LineKink.oneTurn_of_ge (show (1 : ℝ) / 2 ≤ 8 * (t - 5 / 2) by linarith)]
      simp [tipFrame, cos_sub_two_pi, sin_sub_two_pi]
    · simp [θ'', LineKink.oneTurn_of_le (show 8 * (t - 5 / 2) ≤ -(1 / 2) by linarith)]
  set P := fun t => shellFramed I ι (straightTip p w φ θ t)
  set P'' := fun t => shellFramed I ι (straightTip p w φ θ'' t)
  have hPout : ∀ t, 1 / 16 ≤ |t - 5 / 2| → P'' t = P t := fun t ht => by
    simp only [P, P'', straightTip, tipArc, hout t ht]
  have hd : ∀ x, Function.Injective (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I ι x) :=
    fun x => (ho x).bijective.injective
  have harc : ∀ {ψ : ℝ → ℝ}, ContDiff ℝ ∞ ψ →
      IsArc (cap ι 3) 3 fun t => shellFramed I ι (straightTip p w φ ψ t) := fun hψ =>
    (isTip_straightTip hw hψ hρ hdir).isArc hs hi hd (by norm_num) (by norm_num)
  obtain ⟨L'', hL''⟩ := (harc hθ).exists_holdsArc (harc hθ'') hL fun t ht => hPout t (by
    rcases le_abs.1 ht with h | h
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith)
  have hsame : SkeinModule.mk o 𝕜 A L' = SkeinModule.mk o 𝕜 A L'' :=
    mk_eq_mk_of_angle hs hi ho (by norm_num) (by norm_num) hw hρ hdir hθ' hθ'' (fun t ht => by
      rcases le_abs.1 ht with h | h
      · rw [(hhigh t (by linarith)).2]
        simp only [θ'', (hhigh t (by linarith)).1,
          LineKink.oneTurn_of_ge (show (1 : ℝ) / 2 ≤ 8 * (t - 5 / 2) by linarith)]
      · rw [hlow t (by linarith)]
        simp [θ'', LineKink.oneTurn_of_le (show 8 * (t - 5 / 2) ≤ -(1 / 2) by linarith)]) hL' hL''
  rw [hsame]
  -- in a box round that piece both links are straight strands
  set q := p + w with hq
  set χ := ι ∘ shellPoint ∘ legBox q with hχdef
  have hχ : IsPositiveEmbedding o χ := isPositiveEmbedding_legBox hs hi ho q
  have hpt : ∀ y, |y| < 1 → (straightTip p w φ θ (5 / 2 + y / 8)).1 =
      !₂[q.1, q.2, -3 / 8 - y / 32] := fun y hy => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hy
    have hab : |5 / 2 + y / 8| = 5 / 2 + y / 8 := abs_of_pos (by linarith)
    simp only [straightTip, tipArc, progress_of_ge (show (2 : ℝ) ≤ 5 / 2 + y / 8 by linarith),
      legHeight_of_two_le (show (2 : ℝ) ≤ |5 / 2 + y / 8| by rw [hab]; linarith), hab, q]
    ext k; fin_cases k <;> simp
    ring
  have hstrand : ∀ {ψ : ℝ → ℝ} {T : ℝ → ℝ}, (∀ y, |y| < 1 → ψ (5 / 2 + y / 8) = b - T y) →
      ∀ y, |y| < 1 → shellFramed I ι (straightTip p w φ ψ (5 / 2 + y / 8)) =
        framed I χ (graphPt 0 y, graphPt (angleFrame T y) 0) := fun {ψ T} hψ y hy => by
    have hs0 : sin (b + φ) = 0 := by
      have := sin_sq_add_cos_sq (b + φ)
      rw [hb] at this
      simpa using this
    rw [Encircling.graphPt_zero_eq_axis, framed_legBox_axis hs]
    refine congrArg (shellFramed I ι) (Prod.ext (hpt y hy) ?_)
    show tipFrame φ (ψ (5 / 2 + y / 8)) _ = _
    rw [tipFrame_of_two_le _ _ (by linarith [(abs_lt.1 hy).1]), hψ y hy,
      show b - T y + φ = b + φ - T y by ring]
    ext k; fin_cases k <;> simp [angleFrame, cos_sub, sin_sub, hb, hs0]
  set win : Set ℝ := (fun y => 5 / 2 + y / 8) '' Ioo (-1) 1
  have hwin : ∀ {t}, t ∈ Ioo (-3 : ℝ) 3 \ win → 1 / 16 ≤ |t - 5 / 2| := fun {t} ht => by
    by_contra hc
    obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 hc)
    exact ht.2 ⟨8 * (t - 5 / 2), ⟨by linarith, by linarith⟩, by ring⟩
  set C' := C ∪ P '' (Ioo (-3) 3 \ win)
  have hsplit : ∀ {ψ T : ℝ → ℝ} {N : FramedLink I M}, (∀ y, |y| < 1 → ψ (5 / 2 + y / 8) = b - T y) →
      HoldsArc (cap ι 3) C 3 (fun t => shellFramed I ι (straightTip p w φ ψ t)) N →
      (∀ t ∈ Ioo (-3 : ℝ) 3 \ win, shellFramed I ι (straightTip p w φ ψ t) = P t) →
      HoldsInBox χ C' (framedGraph (fun _ => 0) (angleFrame T) ∪ lineSet ∅) N := by
    intro ψ T N hψ hN hP
    refine ⟨disjoint_left.2 ?_, ?_⟩
    · rintro x ⟨z, hz, rfl⟩ ⟨c, hc, e⟩
      rcases hz with hz | ⟨t, ht, rfl⟩
      · refine hN.1.notMem_of_mem_left (mem_image_of_mem _ hz) (e ▸ ?_)
        have hlev : legBox q c 2 = -3 / 8 - c 1 / 32 := rfl
        obtain ⟨h1, h2⟩ := abs_lt.1 (hc 1)
        show ι (shellPoint (legBox q c)) ∈ _
        rw [mem_cap_iff hi (by rw [hlev, abs_le]; constructor <;> linarith), hlev]
        linarith
      · obtain ⟨-, e'⟩ := exists_of_shellPoint_eq_legBox hhalf hc (φ := φ) (θ := θ) (hi e).symm
        exact ht.2 ⟨c 1, abs_lt.1 (hc 1), e'.symm⟩
    have hbox : ∀ y, graphPt (0 : ℝ × ℝ) y ∈ modelBox ↔ |y| < 1 := fun y => by
      rw [Encircling.graphPt_zero_eq_axis, LineKink.axis_mem_modelBox]
    have himg : framed I χ '' inBox (framedGraph (fun _ => 0) (angleFrame T) ∪ lineSet ∅) =
        (fun t => shellFramed I ι (straightTip p w φ ψ t)) '' win := by
      ext z
      constructor
      · rintro ⟨c, ⟨⟨y, rfl⟩ | hc, hy⟩, rfl⟩
        · have hy' := (hbox y).1 hy
          exact ⟨_, ⟨y, abs_lt.1 hy', rfl⟩, hstrand hψ y hy'⟩
        · simp [lineSet] at hc
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨_, ⟨.inl ⟨y, rfl⟩, (hbox y).2 (abs_lt.2 hy)⟩, (hstrand hψ y (abs_lt.2 hy)).symm⟩
    have hsub : win ⊆ Ioo (-3 : ℝ) 3 := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [hN.2, himg, union_assoc, ← image_congr hP, ← image_union, sdiff_union_of_subset hsub]
  have h0 := hsplit (ψ := θ) (T := fun _ => 0)
    (fun y hy => by simp [(hhigh (5 / 2 + y / 8) (by linarith [(abs_lt.1 hy).1])).1]) hL
    fun t _ => rfl
  have h1 := hsplit (ψ := θ'') (T := oneTurn) (fun y hy => by
      simp only [θ'', (hhigh (5 / 2 + y / 8) (by linarith [(abs_lt.1 hy).1])).1]
      ring_nf) hL'' fun t ht => hPout t (hwin ht)
  have hax : framedGraph (fun _ => (0 : ℝ × ℝ)) (angleFrame fun _ => 0) = axisSet := by
    rw [Encircling.angleFrame_zero, Encircling.framedGraph_vertical, Encircling.graphSet_zero]
  have hS : IsStrand χ C' (lineSet ∅) L := by
    refine ⟨hχ.1, hχ.2.1, fun x => hχ.bijective_mfderiv x, hax ▸ h0,
      Encircling.isClosed_image_fst_lineSet ∅, fun σ => by simp [lineSet]⟩
  refine Encircling.mk_one_more_turn hχ A (by simp) hS Encircling.isPath_zero (fun _ _ => rfl)
    (fun y => by simp [lineSet]) Encircling.isTurning_zero ⟨LineKink.contDiff_oneTurn,
      fun y hy => LineKink.oneTurn_of_le hy, fun y hy => ?_⟩ h0 h1
  simp [LineKink.oneTurn_of_ge hy]

end Canon.Skein.ShellTip
