import Canon.Other.Proofs.Lemmas.Skein.Homotopy.Smoothing
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.Smoothings
import Canon.Other.Proofs.Skein.SkeinModule.Lift

/-!
# Resolving a crossing of a picture

Two vertical strands of a picture that make half a turn around each other, leaving and returning
to the picture inside a window, are resolved by the bracket relation into two pictures: a pair of
arches and a pair of vertical strands. Everything outside the window stays as it is, framed
points of the rest of the link included.

## Main results

* `Canon.Skein.PlanePicture.exists_crossing_resolution`
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein.PlanePicture

open FrameParity

/-- The window of the picture in which a crossing about the abscissa `c` lives. -/
def window (c : ℝ) : Set ℂ := {w | |w.im| < 2 ∧ |w.re - c| < 3 / 2}

/-- Two vertical lines at distance one half from the abscissa `c`. -/
def straightPair (c : ℝ) : Set ℂ := {w | w.re = c + 1 / 2 ∨ w.re = c - 1 / 2}

/-- An arch above and an arch below the centre of a crossing. -/
def archPair (c : ℝ) : Set ℂ := ⋃ top, range (archPoint c 1 top)

/-- The point at height `z` of the strand of a crossing that passes in front of or behind the
picture. -/
def crossPoint (c : ℝ) (front : Bool) (z : ℝ) : E3 :=
  !₂[c + cond front (squash z) (-squash z) / (2 * size z),
    cond front (bridge z) (-bridge z) / (2 * size z), z]

/-- The two strands of a crossing inside its window, framed by the normal of the picture. -/
def crossedStrands (c : ℝ) : Set (TangentBundle (𝓡 3) E3) :=
  ⋃ front, (fun z => (⟨crossPoint c front z, normal⟩ : TangentBundle (𝓡 3) E3)) '' Ioo (-2) 2

lemma crossPoint_of_le {c : ℝ} {z : ℝ} (h : 1 / 2 ≤ |z|) (front : Bool) :
    ∃ w ∈ straightPair c, w.im = z ∧ crossPoint c front z = spacePoint w := by
  have hp : 0 < squash |z| := squash_zero ▸ strictMono_squash (lt_of_lt_of_le (by norm_num) h)
  have hs : squash z / (2 * size z) = 1 / 2 ∨ squash z / (2 * size z) = -(1 / 2) := by
    rw [size_eq_of_le h]
    rcases abs_choice z with e | e
    · left; rw [e] at hp ⊢; field_simp
    · right; rw [e, squash_neg] at hp ⊢; field_simp; rw [div_self (neg_pos.1 hp).ne]
  refine ⟨⟨c + cond front (squash z) (-squash z) / (2 * size z), z⟩, ?_, rfl, ?_⟩
  · rcases hs with e | e <;> cases front <;>
      simp [straightPair, neg_div, e] <;> norm_num [sub_eq_add_neg]
  · ext k
    fin_cases k <;> simp [crossPoint, spacePoint, bridge_eq_zero h]

/-- The shift of the picture along its normal by a function of the point of the picture. -/
def shift (g : ℂ → ℝ) (hg : ContDiff ℝ ∞ g) : AmbientIsotopy where
  toFun s p := p + (s * g (shadow p)) • normal
  invFun s p := p - (s * g (shadow p)) • normal
  smooth := contDiff_snd.add
    ((contDiff_fst.mul (hg.comp (contDiff_shadow.comp contDiff_snd))).smul contDiff_const)
  smooth_inv := contDiff_snd.sub
    ((contDiff_fst.mul (hg.comp (contDiff_shadow.comp contDiff_snd))).smul contDiff_const)
  left_inv s p := by
    have e : ∀ r : ℝ, shadow (p + r • normal) = shadow p := fun r => by
      apply Complex.ext <;> simp [shadow, normal]
    simp [e]
  right_inv s p := by
    have e : ∀ r : ℝ, shadow (p - r • normal) = shadow p := fun r => by
      apply Complex.ext <;> simp [shadow, normal]
    simp [e]
  map_zero p := by simp

lemma push_shift_normal (g : ℂ → ℝ) (hg : ContDiff ℝ ∞ g) (x : E3) :
    SpaceBracket.push (shift g hg) ⟨x, normal⟩ = ⟨x + g (shadow x) • normal, normal⟩ := by
  refine TotalSpace.ext (by simp [shift]) (heq_of_eq ?_)
  show (mfderiv (𝓡 3) (𝓡 3) ((shift g hg).toFun 1) x normal : E3) = normal
  rw [mfderiv_eq_fderiv]
  have h1 : HasDerivAt (fun t : ℝ => x + t • normal) normal 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const normal).const_add x
  have h2 := (((shift g hg).contDiff_toFun 1).differentiable (by simp)
    (x + (0 : ℝ) • normal)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h3 : (fun t : ℝ => (shift g hg).toFun 1 (x + t • normal)) =
      fun t => (x + g (shadow x) • normal) + t • normal := by
    funext t
    have e : shadow (x + t • normal) = shadow x := by
      apply Complex.ext <;> simp [shadow, normal]
    simp [shift, e]
    abel
  have h4 : HasDerivAt (fun t : ℝ => (x + g (shadow x) • normal) + t • normal) normal 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const normal).const_add (x + g (shadow x) • normal)
  rw [zero_smul, add_zero] at h2
  rw [comp_def, h3] at h2
  exact h2.unique h4

lemma push_shift_of_eventually {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    {p : TangentBundle (𝓡 3) E3} (h : ∀ᶠ w in 𝓝 (shadow p.proj), g w = 0) :
    SpaceBracket.push (shift g hg) p = p := by
  have he : (shift g hg).toFun 1 =ᶠ[𝓝 p.proj] id := by
    filter_upwards [continuous_shadow.continuousAt.eventually h] with x hx
    simp [shift, hx]
  refine TotalSpace.ext he.self_of_nhds (heq_of_eq ?_)
  show (mfderiv (𝓡 3) (𝓡 3) ((shift g hg).toFun 1) p.proj p.2 : E3) = p.2
  rw [he.mfderiv_eq, mfderiv_id]
  rfl

/-- The height above the picture of a point of a smoothing, near the centre of the crossing. -/
def relief (c : ℝ) (w : ℂ) : ℝ :=
  Real.smoothTransition ((49 / 25 - (w.re - c) ^ 2) * (4 / 3)) *
    (bridge w.im / (2 * size w.im))

lemma contDiff_relief (c : ℝ) : ContDiff ℝ ∞ (relief c) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.sub
    ((Complex.reCLM.contDiff.sub contDiff_const).pow 2)).mul contDiff_const)).mul
    ((contDiff_bridge.comp Complex.imCLM.contDiff).div
      (contDiff_const.mul (contDiff_size.comp Complex.imCLM.contDiff))
      fun w => (mul_pos two_pos (size_pos w.im)).ne')

lemma relief_of_le {c : ℝ} {w : ℂ} (h : |w.re - c| ≤ 1) :
    relief c w = bridge w.im / (2 * size w.im) := by
  have h1 : (1 : ℝ) ≤ (49 / 25 - (w.re - c) ^ 2) * (4 / 3) := by
    rw [← sq_abs]; nlinarith [abs_nonneg (w.re - c)]
  rw [relief, Real.smoothTransition.one_of_one_le h1, one_mul]

lemma eventually_relief_eq_zero {c : ℝ} {w : ℂ} (h : w ∉ window c) :
    ∀ᶠ v in 𝓝 w, relief c v = 0 := by
  simp only [window, mem_ofPred_eq, not_and_or, not_lt] at h
  rcases h with h | h
  · filter_upwards [(isOpen_lt continuous_const (Complex.continuous_im.abs)).mem_nhds
      (show (1 / 2 : ℝ) < |w.im| by linarith)] with v hv
    rw [relief, bridge_eq_zero (le_of_lt hv), zero_div, mul_zero]
  · filter_upwards [(isOpen_lt continuous_const
      ((Complex.continuous_re.sub continuous_const).abs)).mem_nhds
      (show (7 / 5 : ℝ) < |w.re - c| by linarith)] with v hv
    rw [relief, Real.smoothTransition.zero_of_nonpos, zero_mul]
    rw [← sq_abs (v.re - c)]
    have : (0 : ℝ) ≤ |v.re - c| := abs_nonneg _
    nlinarith [show (7 / 5 : ℝ) < |v.re - c| from hv]

/-- The length of the vertical vector of the chart of a crossing at height `z`. -/
def stretch (z : ℝ) : ℝ := 16 / size z

lemma stretch_pos (z : ℝ) : 0 < stretch z := div_pos (by norm_num) (size_pos z)

lemma contDiff_stretch : ContDiff ℝ ∞ stretch :=
  contDiff_const.div contDiff_size fun z => (size_pos z).ne'

lemma tangentMap_crossingChart_vertical (c : ℝ) (p : E3) :
    tangentMap (𝓡 3) (𝓡 3) (crossingChart c) ⟨p, vertical⟩ =
      (⟨crossingChart c p, stretch ((crossingChart c p) 2) • normal⟩ :
        TangentBundle (𝓡 3) E3) := by
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  show (mfderiv (𝓡 3) (𝓡 3) (crossingChart c) p vertical : E3) = _
  rw [mfderiv_eq_fderiv]
  have h1 : HasDerivAt (fun t : ℝ => p + t • vertical) vertical 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add p
  have h2 := ((contDiff_crossingChart c).differentiable (by simp)
    (p + (0 : ℝ) • vertical)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h3 : (fun t : ℝ => crossingChart c (p + t • vertical)) =
      fun t => crossingChart c p + t • (stretch (p 0 - p 1) • normal) := by
    funext t
    have := size_pos (p 0 - p 1)
    ext k
    fin_cases k <;> simp [crossingChart, vertical, normal, stretch]
    field_simp
    ring
  have h4 : HasDerivAt (fun t : ℝ => crossingChart c p + t • (stretch (p 0 - p 1) • normal))
      (stretch (p 0 - p 1) • normal) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (stretch (p 0 - p 1) • normal)).const_add
      (crossingChart c p)
  rw [zero_smul, add_zero] at h2
  rw [comp_def, h3] at h2
  exact h2.unique h4

/-- Framed points with their framings scaled at each height. -/
def scale (f : ℝ → ℝ) (p : TangentBundle (𝓡 3) E3) : TangentBundle (𝓡 3) E3 :=
  ⟨p.proj, f (p.proj 2) • p.2⟩

lemma scale_scale_stretch (p : TangentBundle (𝓡 3) E3) :
    scale (fun z => (stretch z)⁻¹) (scale stretch p) = p := by
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  show (stretch (p.proj 2))⁻¹ • (stretch (p.proj 2) • p.2) = p.2
  rw [smul_smul, inv_mul_cancel₀ (stretch_pos _).ne', one_smul]

lemma exists_isIsotopic_scale (L : FramedLink (𝓡 3) E3) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hpos : ∀ z, 0 < f z) :
    ∃ L' : FramedLink (𝓡 3) E3, L'.support = scale f '' L.support ∧ L.IsIsotopic L' := by
  refine exists_isIsotopic_reframe L (V := fun q => f (q.proj 2) • q.2)
    ((hf.comp ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_fst)).smul
      contDiff_snd) fun i t s hs => ?_
  have hk : 0 < 1 - s + s * f ((L.band i t).proj 2) := by
    rcases eq_or_lt_of_le hs.1 with rfl | hs'
    · norm_num
    · nlinarith [hs.2, hpos ((L.band i t).proj 2)]
  show LinearIndependent ℝ ![tangent L i t,
    (1 - s) • framing L i t + s • (f ((L.band i t).proj 2) • framing L i t)]
  rw [smul_smul, ← add_smul]
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  rw [smul_smul] at hab
  obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1 (independent_framing L i t) _ _
    ((add_comm _ _).trans hab)
  exact ⟨hb, (mul_eq_zero.1 ha).resolve_right hk.ne'⟩

/-- In the chart of a crossing, the crossing model makes the crossed strands. -/
lemma scale_image_crossedStrands (c : ℝ) :
    scale stretch '' crossedStrands c =
      localPiece (crossingChart c) crossingModel ∪
        scale stretch '' (framedPoint '' (straightPair c ∩ {w | 1 ≤ |w.im| ∧ |w.im| < 2})) := by
  have hfront : ∀ p : E3, p 1 = 0 → p 2 = bend (p 0 ^ 2) →
      crossingChart c p = crossPoint c true (p 0) := fun p h1 h2 => by
    ext k
    fin_cases k <;> simp [crossingChart, crossPoint, h1, h2, bridge]
    ring
  have hback : ∀ p : E3, p 0 = 0 → p 2 = 0 →
      crossingChart c p = crossPoint c false (-p 1) := fun p h0 h2 => by
    ext k
    fin_cases k <;> simp [crossingChart, crossPoint, h0, h2, squash_neg]
  have hloc : ∀ p : E3, ∀ front z, crossingChart c p = crossPoint c front z →
      tangentMap (𝓡 3) (𝓡 3) (crossingChart c) ⟨p, vertical⟩ =
        scale stretch ⟨crossPoint c front z, normal⟩ := fun p front z e => by
    rw [tangentMap_crossingChart_vertical, e]
    rfl
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨_, hq, rfl⟩
    obtain ⟨front, z, hz, rfl⟩ := mem_iUnion.1 hq
    rcases lt_or_ge |z| 1 with hz1 | hz1
    · refine .inl ?_
      cases front
      · exact ⟨!₂[0, -z, 0], ⟨.inr (by simp), fun i => by fin_cases i <;> simp [hz1]⟩,
          hloc _ false z (by simpa using hback !₂[0, -z, 0] (by simp) (by simp))⟩
      · refine ⟨!₂[z, 0, bend (z ^ 2)], ⟨.inl (by simp), fun i => ?_⟩,
          hloc _ true z (by simpa using hfront !₂[z, 0, bend (z ^ 2)] (by simp) (by simp))⟩
        fin_cases i <;> simp [hz1]
        rw [abs_of_nonneg (bend_nonneg _)]
        linarith [bend_le (z ^ 2)]
    · obtain ⟨w, hw, him, e⟩ := crossPoint_of_le (c := c) (z := z) (by linarith) front
      refine .inr ⟨framedPoint w, mem_image_of_mem _ ⟨hw, ?_⟩, ?_⟩
      · exact ⟨him ▸ hz1, him ▸ abs_lt.2 hz⟩
      · exact (congrArg (fun x => scale stretch ⟨x, normal⟩) e).symm
  · rintro _ ⟨p, ⟨hp, hbox⟩, rfl⟩
    rcases hp with ⟨h1, h2⟩ | ⟨h0, h2⟩
    · refine ⟨_, mem_iUnion.2 ⟨true, mem_image_of_mem _ ⟨?_, ?_⟩⟩,
        (hloc p true _ (hfront p h1 h2)).symm⟩ <;>
      linarith [abs_lt.1 (hbox 0)]
    · refine ⟨_, mem_iUnion.2 ⟨false, mem_image_of_mem _ ⟨?_, ?_⟩⟩,
        (hloc p false _ (hback p h0 h2)).symm⟩ <;>
      linarith [abs_lt.1 (hbox 1)]
  · rintro _ ⟨_, ⟨w, ⟨hw, h1, h2⟩, rfl⟩, rfl⟩
    refine mem_image_of_mem _ ?_
    have hp : 0 < squash |w.im| := squash_zero ▸ strictMono_squash (by linarith)
    have hz : (1 / 2 : ℝ) ≤ |w.im| := by linarith
    -- the side of the crossing on which the point lies
    have hside : ∀ front, c + cond front (squash w.im) (-squash w.im) / (2 * size w.im) = w.re →
        framedPoint w ∈ crossedStrands c := fun front e =>
      mem_iUnion.2 ⟨front, w.im, abs_lt.1 h2, TotalSpace.ext (by
        ext k
        fin_cases k <;> simp [crossPoint, spacePoint, bridge_eq_zero hz, e]) HEq.rfl⟩
    have hne : squash w.im ≠ 0 := fun h0 => by
      rw [← abs_squash, h0, abs_zero] at hp; exact lt_irrefl 0 hp
    rw [size_eq_of_le hz] at hside
    rcases abs_choice w.im with e | e <;> rw [e] at hside
    · rcases hw with h | h
      · exact hside true (by rw [h, cond_true]; field_simp)
      · exact hside false (by rw [h, cond_false]; field_simp; ring)
    · rw [squash_neg] at hside
      rcases hw with h | h
      · exact hside false (by rw [h, cond_false]; field_simp)
      · exact hside true (by rw [h, cond_true]; field_simp; ring)

/-- Where a smoothing point of the chart of a crossing lies. -/
lemma crossingChart_smoothing (c : ℝ) (p : E3) (h2 : p 2 = 0) :
    crossingChart c p =
      spacePoint ⟨c + width (p 0 + p 1) (p 0 - p 1), p 0 - p 1⟩ -
        (bridge (p 0 - p 1) / (2 * size (p 0 - p 1))) • normal := by
  ext k
  fin_cases k <;> simp [crossingChart, spacePoint, normal, width, h2, neg_div]

lemma crossingChart_image_modelBox_subset (c : ℝ) :
    crossingChart c '' modelBox ⊆ {q | |q 2| < 2 ∧ |q 0 - c| < 1} := by
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨?_, ?_⟩
  · simp [crossingChart]
    exact (abs_sub _ _).trans_lt (by linarith [hp 0, hp 1])
  · simpa [crossingChart, width] using abs_width_lt (p 0 + p 1) (p 0 - p 1)

lemma mem_modelBox_iff_add_lt {p : E3} (h2 : p 2 = 0) :
    p ∈ modelBox ↔ |p 0 + p 1| + |p 0 - p 1| < 2 := by
  constructor
  · intro h
    have h0 := abs_lt.1 (h 0)
    have h1 := abs_lt.1 (h 1)
    rcases abs_cases (p 0 + p 1) with ⟨e, -⟩ | ⟨e, -⟩ <;>
      rcases abs_cases (p 0 - p 1) with ⟨e', -⟩ | ⟨e', -⟩ <;> linarith
  · intro h i
    rw [abs_lt]
    fin_cases i
    · constructor <;> simp <;>
        linarith [le_abs_self (p 0 + p 1), neg_abs_le (p 0 + p 1),
          le_abs_self (p 0 - p 1), neg_abs_le (p 0 - p 1)]
    · constructor <;> simp <;>
        linarith [le_abs_self (p 0 + p 1), neg_abs_le (p 0 + p 1),
          le_abs_self (p 0 - p 1), neg_abs_le (p 0 - p 1)]
    · simp [h2]

/-- Framed points of a picture lowered along the normal by the relief of a crossing. -/
def lowered (c : ℝ) (w : ℂ) : TangentBundle (𝓡 3) E3 :=
  ⟨spacePoint w - relief c w • normal, normal⟩

lemma push_shift_lowered (c : ℝ) (w : ℂ) :
    SpaceBracket.push (shift (relief c) (contDiff_relief c)) (lowered c w) = framedPoint w := by
  rw [lowered, push_shift_normal]
  have e : shadow (spacePoint w - relief c w • normal) = w := by
    apply Complex.ext <;> simp [shadow, spacePoint, normal]
  rw [e]
  exact congrArg (fun x : E3 => (⟨x, normal⟩ : TangentBundle (𝓡 3) E3)) (sub_add_cancel _ _)

lemma abs_archPoint_re_sub (c : ℝ) (top : Bool) (u : ℝ) :
    |(archPoint c 0 top u).re - c| ≤ 1 ∧ |(archPoint c 1 top u).re - c| ≤ 1 / 2 := by
  constructor
  · simpa [archPoint, archShape] using (abs_width_lt u (arch u)).le
  · simpa [archPoint, archShape] using abs_shoulder_le u

/-- The points of the A-smoothing in the chart of a crossing. -/
lemma localPiece_smoothingModelA (c : ℝ) :
    localPiece (crossingChart c) smoothingModelA =
      scale stretch '' (lowered c '' ((⋃ top, range (archPoint c 0 top)) ∩ {w | |w.im| < 1})) := by
  have key : ∀ (p : E3) top u, p 2 = 0 → p 0 + p 1 = u → p 0 - p 1 = cond top (arch u) (-arch u) →
      tangentMap (𝓡 3) (𝓡 3) (crossingChart c) ⟨p, vertical⟩ =
        scale stretch (lowered c (archPoint c 0 top u)) := fun p top u h2 ha hz => by
    rw [tangentMap_crossingChart_vertical]
    have hw : (⟨c + width (p 0 + p 1) (p 0 - p 1), p 0 - p 1⟩ : ℂ) = archPoint c 0 top u := by
      apply Complex.ext <;> simp [archPoint, archShape, ha, hz]
      cases top <;> simp [width, size, squash_neg, bridge]
    have e : crossingChart c p = (lowered c (archPoint c 0 top u)).proj := by
      rw [crossingChart_smoothing c p h2, hw]
      show _ = spacePoint _ - relief c _ • normal
      rw [relief_of_le (abs_archPoint_re_sub c top u).1,
        show (archPoint c 0 top u).im = p 0 - p 1 from hz.symm]
    rw [e]
    rfl
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, ⟨⟨hp, h2⟩, hbox⟩, rfl⟩
    have hz : (p 0 - p 1) ^ 2 = arch (p 0 + p 1) ^ 2 := by rw [arch_sq]; linear_combination -4 * hp
    obtain ⟨top, ht⟩ : ∃ top, p 0 - p 1 = cond top (arch (p 0 + p 1)) (-arch (p 0 + p 1)) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hz with h | h
      exacts [⟨true, h⟩, ⟨false, h⟩]
    refine ⟨_, mem_image_of_mem _ ⟨mem_iUnion.2 ⟨top, p 0 + p 1, rfl⟩, ?_⟩,
      (key p top _ h2 rfl ht).symm⟩
    have h1 := (mem_modelBox_iff_add_lt h2).1 hbox
    have h3 : |p 0 - p 1| = arch (p 0 + p 1) := by
      rw [ht]; cases top <;> simp [abs_of_pos (arch_pos _)]
    show |(archPoint c 0 top (p 0 + p 1)).im| < 1
    rw [show (archPoint c 0 top (p 0 + p 1)).im = p 0 - p 1 from ht.symm, h3]
    by_contra hge
    push Not at hge
    rw [h3, ← arch_of_le (u := p 0 + p 1) ?_] at h1
    · linarith
    · by_contra hlt
      push Not at hlt
      linarith [arch_lt_one hlt]
  · rintro _ ⟨_, ⟨w, ⟨hw, him⟩, rfl⟩, rfl⟩
    obtain ⟨top, u, rfl⟩ := mem_iUnion.1 hw
    have him' : arch u < 1 := by
      cases top <;> simpa [archPoint, abs_of_pos (arch_pos u)] using him
    set z := cond top (arch u) (-arch u) with hz
    have habs : |z| = arch u := by cases top <;> simp [hz, abs_of_pos (arch_pos u)]
    have hzz : z ^ 2 = arch u ^ 2 := by rw [← sq_abs, habs]
    refine ⟨!₂[(u + z) / 2, (u - z) / 2, 0], ⟨⟨?_, by simp⟩, ?_⟩,
      key _ top u (by simp) (by simp; ring) (by simp [hz]; ring)⟩
    · have e : ((u + z) / 2 + (u - z) / 2) ^ 2 = u ^ 2 := by ring
      simp [e]
      linear_combination -(1 / 4 : ℝ) * (hzz.trans (arch_sq u))
    · refine (mem_modelBox_iff_add_lt (by simp)).2 ?_
      simp [← add_div, ← sub_div, habs]
      linarith [abs_le_arch u]

/-- The points of the B-smoothing in the chart of a crossing. -/
lemma localPiece_smoothingModelB (c : ℝ) :
    localPiece (crossingChart c) smoothingModelB =
      scale stretch ''
        (lowered c '' ((⋃ right, range (sidePoint c 0 right)) ∩ {w | |w.im| < 1})) := by
  have key : ∀ (p : E3) right z, p 2 = 0 → p 0 - p 1 = z →
      p 0 + p 1 = cond right (arch z) (-arch z) →
      tangentMap (𝓡 3) (𝓡 3) (crossingChart c) ⟨p, vertical⟩ =
        scale stretch (lowered c (sidePoint c 0 right z)) := fun p right z h2 hz ha => by
    rw [tangentMap_crossingChart_vertical]
    have hw : (⟨c + width (p 0 + p 1) (p 0 - p 1), p 0 - p 1⟩ : ℂ) = sidePoint c 0 right z := by
      apply Complex.ext <;> simp [sidePoint, ha, hz]
      cases right <;> simp [width, squash_neg, neg_div]
    have e : crossingChart c p = (lowered c (sidePoint c 0 right z)).proj := by
      rw [crossingChart_smoothing c p h2, hw]
      show _ = spacePoint _ - relief c _ • normal
      rw [relief_of_le, show (sidePoint c 0 right z).im = p 0 - p 1 from hz.symm]
      rw [← hw]
      simpa using (abs_width_lt _ _).le
    rw [e]
    rfl
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, ⟨⟨hp, h2⟩, hbox⟩, rfl⟩
    have ha : (p 0 + p 1) ^ 2 = arch (p 0 - p 1) ^ 2 := by rw [arch_sq]; linear_combination 4 * hp
    obtain ⟨right, ht⟩ :
        ∃ right, p 0 + p 1 = cond right (arch (p 0 - p 1)) (-arch (p 0 - p 1)) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 ha with h | h
      exacts [⟨true, h⟩, ⟨false, h⟩]
    refine ⟨_, mem_image_of_mem _ ⟨mem_iUnion.2 ⟨right, p 0 - p 1, rfl⟩, ?_⟩,
      (key p right _ h2 rfl ht).symm⟩
    have h1 := (mem_modelBox_iff_add_lt h2).1 hbox
    have h3 : |p 0 + p 1| = arch (p 0 - p 1) := by
      rw [ht]; cases right <;> simp [abs_of_pos (arch_pos _)]
    show |p 0 - p 1| < 1
    linarith [abs_le_arch (p 0 - p 1)]
  · rintro _ ⟨_, ⟨w, ⟨hw, him⟩, rfl⟩, rfl⟩
    obtain ⟨right, z, rfl⟩ := mem_iUnion.1 hw
    replace him : |z| < 1 := him
    set a := cond right (arch z) (-arch z) with ha
    have habs : |a| = arch z := by cases right <;> simp [ha, abs_of_pos (arch_pos z)]
    have haa : a ^ 2 = arch z ^ 2 := by rw [← sq_abs, habs]
    refine ⟨!₂[(a + z) / 2, (a - z) / 2, 0], ⟨⟨?_, by simp⟩, ?_⟩,
      key _ right z (by simp) (by simp; ring) (by simp [ha]; ring)⟩
    · have e : ((a + z) / 2 - (a - z) / 2) ^ 2 = z ^ 2 := by ring
      simp [e]
      linear_combination (1 / 4 : ℝ) * (haa.trans (arch_sq z))
    · refine (mem_modelBox_iff_add_lt (by simp)).2 ?_
      simp [← add_div, ← sub_div, habs]
      rcases le_or_gt (1 / 2) |z| with h | h
      · rw [arch_of_le h]; linarith
      · linarith [arch_lt_one h]

lemma abs_sidePoint_re_sub (c : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (right : Bool) (z : ℝ) :
    |(sidePoint c s right z).re - c| ≤ 1 := by
  have h := abs_lt.1 (abs_width_lt (arch z) z)
  have h0 := sideShape_pos hs z
  obtain ⟨hs0, hs1⟩ := hs
  cases right <;> simp [sidePoint, abs_le] <;> constructor <;> nlinarith

lemma mem_straightPair_iff_arch {c : ℝ} {w : ℂ} (h1 : 1 ≤ |w.im|) :
    w ∈ straightPair c ↔ w ∈ ⋃ top, range (archPoint c 0 top) := by
  constructor
  · intro h
    obtain ⟨u, hu, hsh⟩ : ∃ u, |u| = |w.im| ∧ c + shoulder u = w.re := by
      rcases h with h | h
      · exact ⟨|w.im|, abs_abs _, by rw [shoulder_of_ge (by linarith), h]⟩
      · exact ⟨-|w.im|, by rw [abs_neg, abs_abs],
          by rw [shoulder_of_le (by linarith), h, sub_eq_add_neg]⟩
    have hhalf : 1 / 2 ≤ |u| := by linarith
    obtain ⟨top, ht⟩ : ∃ top, cond top |u| (-|u|) = w.im := by
      rcases abs_choice w.im with e | e
      · exact ⟨true, by rw [cond_true, hu, e]⟩
      · exact ⟨false, by rw [cond_false, hu, e, neg_neg]⟩
    refine mem_iUnion.2 ⟨top, u, Complex.ext ?_ ?_⟩
    · simpa [archPoint, archShape_of_le _ hhalf] using hsh
    · simpa [archPoint, arch_of_le hhalf] using ht
  · intro h
    obtain ⟨top, u, rfl⟩ := mem_iUnion.1 h
    have hu : 1 / 2 ≤ |u| := by
      by_contra hlt
      push Not at hlt
      have e : |(archPoint c 0 top u).im| = arch u := by
        cases top <;> simp [archPoint, abs_of_pos (arch_pos u)]
      linarith [arch_lt_one hlt]
    rcases le_abs'.1 hu with h | h
    · exact .inr (by simp [archPoint, archShape_of_le _ hu, shoulder_of_le h, sub_eq_add_neg])
    · exact .inl (by simp [archPoint, archShape_of_le _ hu, shoulder_of_ge h])

lemma mem_straightPair_iff_side {c : ℝ} {w : ℂ} (h1 : 1 ≤ |w.im|) :
    w ∈ straightPair c ↔ w ∈ ⋃ right, range (sidePoint c 0 right) := by
  have hw : width (arch w.im) w.im = 1 / 2 := width_side_of_le (by linarith)
  constructor
  · rintro (h | h)
    · exact mem_iUnion.2 ⟨true, w.im, Complex.ext (by simp [sidePoint, hw, h]) rfl⟩
    · exact mem_iUnion.2 ⟨false, w.im,
        Complex.ext (by simp [sidePoint, hw, h, sub_eq_add_neg]) rfl⟩
  · intro h
    obtain ⟨right, z, rfl⟩ := mem_iUnion.1 h
    replace hw : width (arch z) z = 1 / 2 := hw
    cases right
    · exact .inr (by simp [sidePoint, hw, sub_eq_add_neg])
    · exact .inl (by simp [sidePoint, hw])

lemma iUnion_range_sidePoint_one (c : ℝ) : ⋃ i, range (sidePoint c 1 i) = straightPair c := by
  ext w
  constructor
  · intro h
    obtain ⟨right, z, rfl⟩ := mem_iUnion.1 h
    cases right
    · exact .inr (by simp [sidePoint, sub_eq_add_neg])
    · exact .inl (by simp [sidePoint])
  · rintro (h | h)
    · exact mem_iUnion.2 ⟨true, w.im, Complex.ext (by simp [sidePoint, h]) rfl⟩
    · exact mem_iUnion.2 ⟨false, w.im, Complex.ext (by simp [sidePoint, h, sub_eq_add_neg]) rfl⟩

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- **A crossing of a picture resolved.** A link that has, in the window of a crossing, two strands
making half a turn and elsewhere a picture and points at height at least two, is `A` times the
picture with a pair of arches plus `A⁻¹` times the picture with vertical strands. -/
theorem exists_crossing_resolution (c : ℝ) {Q : Set (TangentBundle (𝓡 3) E3)} {S : Set ℂ}
    {L : FramedLink (𝓡 3) E3} (hQ : ∀ p ∈ Q, 2 ≤ |p.proj 2|)
    (hS : S ∩ window c = straightPair c ∩ window c)
    (hL : L.support = Q ∪ framedPoint '' (S \ window c) ∪ crossedStrands c) :
    ∃ LA LB : FramedLink (𝓡 3) E3,
      LA.support = Q ∪ framedPoint '' (S \ window c ∪ archPair c ∩ window c) ∧
      LB.support = Q ∪ framedPoint '' S ∧
      SkeinModule.mk (standardOrientation 3) R A L =
        (A : R) • SkeinModule.mk (standardOrientation 3) R A LA +
          (↑A⁻¹ : R) • SkeinModule.mk (standardOrientation 3) R A LB := by
  -- the common part outside the cube
  set F : Set (TangentBundle (𝓡 3) E3) := Q ∪ framedPoint '' (S \ window c) ∪
    framedPoint '' (straightPair c ∩ {w | 1 ≤ |w.im| ∧ |w.im| < 2}) with hF
  obtain ⟨L₁, hL₁, hiso₁⟩ := exists_isIsotopic_scale L contDiff_stretch stretch_pos
  have hagree : AgreesWith (crossingChart c) (scale stretch '' F) crossingModel L₁ := by
    refine ⟨Set.disjoint_left.2 ?_, ?_⟩
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨q, hq, hqp⟩
      change crossingChart c q = p.proj at hqp
      obtain ⟨h2, h0⟩ := crossingChart_image_modelBox_subset c ⟨q, hq, hqp⟩
      rcases hp with (hp | ⟨w, hw, rfl⟩) | ⟨w, ⟨hw, hw1, -⟩, rfl⟩
      · exact absurd (hQ p hp) (not_le.2 h2)
      · exact hw.2 ⟨by simpa [spacePoint] using h2,
          lt_trans (by simpa [spacePoint] using h0) (by norm_num)⟩
      · have e0 : crossingChart c q 2 = w.im := by rw [hqp]; simp [spacePoint]
        have e1 : crossingChart c q 0 = w.re := by rw [hqp]; simp [spacePoint]
        simp [crossingChart] at e0 e1
        have hz : (1 / 2 : ℝ) ≤ |q 0 - q 1| := by rw [e0]; linarith
        have hp0 : 0 < squash |q 0 - q 1| :=
          squash_zero ▸ strictMono_squash (by linarith)
        rw [size_eq_of_le hz] at e1
        have ha : squash |q 0 + q 1| = squash |q 0 - q 1| := by
          rw [← abs_squash (q 0 + q 1)]
          have : |squash (q 0 + q 1) / (2 * squash |q 0 - q 1|)| = 1 / 2 := by
            rcases hw with h | h <;> [skip; skip] <;>
              rw [show squash (q 0 + q 1) / (2 * squash |q 0 - q 1|) = w.re - c by linarith, h] <;>
              norm_num
          rw [abs_div, abs_of_pos (by linarith : 0 < 2 * squash |q 0 - q 1|)] at this
          field_simp at this
          linarith
        have h0' := abs_lt.1 (hq 0)
        have h1' := abs_lt.1 (hq 1)
        have hsum := strictMono_squash.injective ha
        rw [e0] at hsum
        rcases abs_cases (q 0 + q 1) with ⟨e, -⟩ | ⟨e, -⟩ <;>
          rcases abs_cases w.im with ⟨e', -⟩ | ⟨e', -⟩ <;> linarith
    · rw [hL₁, hL, hF, image_union, image_union, scale_image_crossedStrands, image_union,
        image_union]
      ac_rfl
  obtain ⟨LA₁, LB₁, hA, hB⟩ := exists_kauffmanTriple (isPositiveEmbedding_crossingChart c) hagree
  have hmk := SkeinModule.mk_kauffmanTriple (R := R) (A := A)
    ⟨_, _, isPositiveEmbedding_crossingChart c, hagree, hA, hB⟩
  -- scaling back and flattening
  have hflat : ∀ {L₁ : FramedLink (𝓡 3) E3} {X : Set ℂ},
      L₁.support = scale stretch '' F ∪ scale stretch '' (lowered c '' X) →
      ∃ L₂ : FramedLink (𝓡 3) E3, L₂.support = F ∪ framedPoint '' X ∧ L₁.IsIsotopic L₂ := by
    intro L₁ X h₁
    obtain ⟨L₂, hL₂, hiso₂⟩ := exists_isIsotopic_scale L₁ (f := fun z => (stretch z)⁻¹)
      (contDiff_stretch.inv fun z => (stretch_pos z).ne') fun z => inv_pos.2 (stretch_pos z)
    refine ⟨_, ?_, hiso₂.trans _ _ _ (SpaceBracket.isIsotopic_moved
      (shift (relief c) (contDiff_relief c)) L₂)⟩
    rw [SpaceBracket.support_moved, hL₂, h₁, image_union, image_union]
    congr 1
    · rw [image_image, image_image]
      refine (image_congr fun p hp => ?_).trans (image_id' F)
      rw [scale_scale_stretch]
      refine push_shift_of_eventually _ ?_
      rcases hp with (hp | ⟨w, hw, rfl⟩) | ⟨w, ⟨-, hw1, -⟩, rfl⟩
      · exact eventually_relief_eq_zero fun h => not_le.2 h.1 (hQ p hp)
      · rw [proj_framedPoint, shadow_spacePoint]
        exact eventually_relief_eq_zero hw.2
      · rw [proj_framedPoint, shadow_spacePoint]
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_im.abs).mem_nhds
          (show (1 / 2 : ℝ) < |w.im| by linarith)] with v hv
        rw [relief, bridge_eq_zero (le_of_lt hv), zero_div, mul_zero]
    · rw [image_image, image_image, image_image]
      exact image_congr fun w _ => by rw [scale_scale_stretch, push_shift_lowered]
  obtain ⟨LA₂, hA₂, hisoA⟩ := hflat (L₁ := LA₁)
    (hA.2.trans (congrArg _ (localPiece_smoothingModelA c)))
  obtain ⟨LB₂, hB₂, hisoB⟩ := hflat (L₁ := LB₁)
    (hB.2.trans (congrArg _ (localPiece_smoothingModelB c)))
  -- the smoothings brought to standard shape
  have hshape : ∀ {L₂ : FramedLink (𝓡 3) E3} (pt : ℝ → Bool → ℝ → ℂ),
      (∀ i, ContDiff ℝ ∞ (uncurry fun s => pt (Real.smoothTransition s) i)) →
      (∀ s ∈ Icc (0 : ℝ) 1, IsCurveSystem (fun _ : Bool => (0 : ℝ)) fun i => pt s i) →
      (∀ i s t u, 0 ≤ s → s ≤ 1 → (1 < |(pt s i u).im| ∨ 1 < |(pt s i u).re - c|) →
        pt t i u = pt s i u) →
      (∀ w, 1 ≤ |w.im| → |w.im| < 2 → (w ∈ straightPair c ↔ w ∈ ⋃ i, range (pt 0 i))) →
      (∀ i u, |(pt 0 i u).re - c| < 3 / 2) →
      L₂.support = F ∪ framedPoint '' ((⋃ i, range (pt 0 i)) ∩ {w | |w.im| < 1}) →
      ∃ L₃ : FramedLink (𝓡 3) E3, L₃.support =
        Q ∪ framedPoint '' (S \ window c ∪ (⋃ i, range (pt 1 i)) ∩ window c) ∧
        L₂.IsIsotopic L₃ := by
    intro L₂ pt hsm hsys hmove hstraight hre h₂
    have hwin : (⋃ i, range (pt 0 i)) ∩ window c =
        (⋃ i, range (pt 0 i)) ∩ {w | |w.im| < 1} ∪
          straightPair c ∩ {w | 1 ≤ |w.im| ∧ |w.im| < 2} := by
      ext w
      constructor
      · rintro ⟨hw, h1, h2⟩
        rcases lt_or_ge |w.im| 1 with h | h
        exacts [.inl ⟨hw, h⟩, .inr ⟨(hstraight w h h1).2 hw, h, h1⟩]
      · rintro (⟨hw, h⟩ | ⟨hw, h, h'⟩)
        · obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hw
          exact ⟨hw, lt_trans h (by norm_num), hre i u⟩
        · have hm := (hstraight w h h').1 hw
          obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hm
          exact ⟨hm, h', hre i u⟩
    obtain ⟨L₃, hL₃, hiso⟩ := exists_isIsotopic_picture
      (c := fun i s => pt (Real.smoothTransition s) i) hsm
      (fun s => hsys _ ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩)
      (K₀ := Icc (c - 1) (c + 1) ×ℂ Icc (-1) 1)
      (K := Icc (c - 5 / 4) (c + 5 / 4) ×ℂ Icc (-(3 / 2)) (3 / 2)) (V := window c)
      (isClosed_Icc.reProdIm isClosed_Icc) (isCompact_Icc.reProdIm isCompact_Icc)
      (by
        rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
        exact fun w hw => ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩,
          ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩⟩)
      (fun w hw => ⟨abs_lt.2 ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩,
        abs_lt.2 ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩⟩)
      (fun i s t u hu => hmove i _ _ u (Real.smoothTransition.nonneg s)
        (Real.smoothTransition.le_one s) (by
          by_contra hn
          push Not at hn
          exact hu ⟨⟨by linarith [(abs_le.1 hn.2).1], by linarith [(abs_le.1 hn.2).2]⟩,
            abs_le.1 hn.1⟩))
      0 1 (R := Q ∪ framedPoint '' (S \ window c)) (L := L₂)
      (by
        rintro p (hp | ⟨w, hw, rfl⟩) hK
        · have h2 : |p.proj 2| ≤ 3 / 2 := abs_le.2 hK.2
          linarith [hQ p hp]
        · rw [proj_framedPoint, shadow_spacePoint] at hK
          exact hw.2 ⟨abs_lt.2 ⟨by linarith [hK.2.1], by linarith [hK.2.2]⟩,
            abs_lt.2 ⟨by linarith [hK.1.1], by linarith [hK.1.2]⟩⟩)
      (by
        rw [h₂, hF]
        simp only [Real.smoothTransition.zero]
        rw [hwin, image_union]
        ac_rfl)
    refine ⟨L₃, ?_, hiso⟩
    rw [hL₃]
    simp only [Real.smoothTransition.one]
    rw [image_union, union_assoc]
  obtain ⟨LA₃, hA₃, hisoA'⟩ := hshape (L₂ := LA₂) (fun s => archPoint c s) (contDiff_archPoint c)
    (fun s hs => isCurveSystem_arches c hs)
    (fun i s t u hs0 hs1 h => by
      have hu : 1 / 2 ≤ |u| := by
        by_contra hlt
        push Not at hlt
        rcases h with h | h
        · have := arch_lt_one hlt
          have e : |(archPoint c s i u).im| = arch u := by
            cases i <;> simp [archPoint, abs_of_pos (arch_pos u)]
          linarith
        · have := abs_archShape_lt ⟨hs0, hs1⟩ hlt
          simp [archPoint] at h
          linarith
      simp [archPoint, archShape_of_le _ hu])
    (fun w h1 _ => mem_straightPair_iff_arch h1)
    (fun i u => lt_of_le_of_lt (abs_archPoint_re_sub c i u).1 (by norm_num)) hA₂
  obtain ⟨LB₃, hB₃, hisoB'⟩ := hshape (L₂ := LB₂) (fun s => sidePoint c s) (contDiff_sidePoint c)
    (fun s hs => isCurveSystem_sides c hs)
    (fun i s t u hs0 hs1 h => by
      have hz : 1 / 2 ≤ |u| := by
        rcases h with h | h
        · exact le_of_lt (lt_trans (by norm_num) (show (1 : ℝ) < |u| from h))
        · exact absurd (abs_sidePoint_re_sub c ⟨hs0, hs1⟩ i u) (not_le.2 h)
      simp only [sidePoint, width_side_of_le hz]
      cases i <;> simp <;> ring)
    (fun w h1 _ => mem_straightPair_iff_side h1)
    (fun i u => lt_of_le_of_lt (abs_sidePoint_re_sub c ⟨le_rfl, zero_le_one⟩ i u) (by norm_num))
    hB₂
  refine ⟨LA₃, LB₃, hA₃, hB₃.trans ?_, ?_⟩
  · rw [iUnion_range_sidePoint_one, ← hS, sdiff_union_inter]
  · rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso₁, hmk,
      SkeinModule.mk_eq_mk_of_isIsotopic hisoA, SkeinModule.mk_eq_mk_of_isIsotopic hisoA',
      SkeinModule.mk_eq_mk_of_isIsotopic hisoB, SkeinModule.mk_eq_mk_of_isIsotopic hisoB']

end Canon.Skein.PlanePicture

end
