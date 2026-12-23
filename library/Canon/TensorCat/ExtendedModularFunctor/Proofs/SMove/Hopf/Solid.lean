/-
A ball followed by a handle onto a solid torus of the three-sphere.
-/
import Canon.Lemmas.Bordism.FundamentalCycleGluing
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.HalfMap
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Shell

/-!
# A ball and a handle as half of the three-sphere

The ball of radius `1/8` continued by the shell maps the cylinder over the sphere onto the solid
torus `|z₁| ≤ |z₂|` with exactly the identifications of a ball followed by a handle, so it
induces a closed embedding of this space onto the solid torus.

## Main definitions

* `BordismPresentation.ModularFunctor.fullShell`: the ball continued by the shell.

## Main results

* `BordismPresentation.ModularFunctor.exists_solidMap`: the embedding.
* `BordismPresentation.ModularFunctor.solidMap_halfChart`: in the slab it is the chart of the
  sphere.
* `BordismPresentation.ModularFunctor.solidMap_outEnd_toFun`, `solidMap_outEnd_disc`: on the
  outgoing end it is the torus in the moved coordinates of the band.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open BordismB BordismB.ParametrizedSurface RibbonGraphB Metric Set Function

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The ball of radius `1/8` continued by the shell, over the heights from `-1` to `1`. -/
def fullShell (Θ : ℝ → ℂ → ℂ) (x : OnePoint ℂ) (t : ℝ) : ℝ × ℝ × ℝ :=
  if t ≤ 0 then ((1 + t) / 8) • hopfDir Θ 0 x else hopfShell Θ x t

section Shell

variable {Θ : ℝ → ℂ → ℂ} {x x' : OnePoint ℂ} {t t' : ℝ}

theorem fullShell_of_nonpos (ht : t ≤ 0) :
    fullShell Θ x t = ((1 + t) / 8) • hopfDir Θ 0 x :=
  if_pos ht

theorem fullShell_of_nonneg (hΘ : Manifold.IsSupportedFamily holeSquare Θ) (ht : 0 ≤ t) :
    fullShell Θ x t = hopfShell Θ x t := by
  rcases ht.eq_or_lt with rfl | h
  · rw [fullShell_of_nonpos le_rfl, hopfShell_zero hΘ, hopfDir_zero hΘ]
    norm_num
  · exact if_neg (not_le.2 h)

theorem fullShell_mem_shellBall (ht : t ∈ Ico (-1 : ℝ) 0) :
    fullShell Θ x t ∈ shellBall := by
  rw [fullShell_of_nonpos ht.2.le, shellBall, mem_ofPred_eq, sqSum_smul _ (hopfDir_mem 0 x)]
  nlinarith [ht.1, ht.2]

/-- A point at a height below that of the faces is alone over its image. -/
theorem eq_of_solidPoint_eq {p p' : ℝ × ℝ × ℝ} (hp : |p.2.2| < √3) (hp' : |p'.2.2| ≤ √3)
    (h : solidPoint p = solidPoint p') : p = p' := by
  obtain ⟨h0, h1, n, hn⟩ := solidPoint_eq_iff.1 h
  have a1 := strictMono_bandHeight (abs_lt.1 hp).1
  have a2 := strictMono_bandHeight (abs_lt.1 hp).2
  have b1 := strictMono_bandHeight.monotone (abs_le.1 hp').1
  have b2 := strictMono_bandHeight.monotone (abs_le.1 hp').2
  rw [bandHeight_neg, bandHeight_sqrt_three] at a1 b1
  rw [bandHeight_sqrt_three] at a2 b2
  have h' : -1 < n ∧ n < 1 := ⟨by exact_mod_cast (by linarith : (-1 : ℝ) < n),
    by exact_mod_cast (by linarith : (n : ℝ) < 1)⟩
  obtain rfl : n = 0 := by omega
  exact Prod.ext h0 (Prod.ext h1 (strictMono_bandHeight.injective (by simpa using hn.symm)))

theorem abs_lt_sqrt_three_of_mem_shellBall {p : ℝ × ℝ × ℝ} (hp : p ∈ shellBall) :
    |p.2.2| < √3 := by
  rw [shellBall, mem_ofPred_eq] at hp
  rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
  nlinarith [sq_nonneg p.1, sq_nonneg p.2.1]

variable (hΘ : Manifold.IsSupportedFamily holeSquare Θ)
include hΘ

theorem continuousOn_fullShell :
    ContinuousOn (fun p : OnePoint ℂ × ℝ => fullShell Θ p.1 p.2) (univ ×ˢ Icc (-1) 1) := by
  rw [← Icc_union_Icc_eq_Icc (by norm_num : (-1 : ℝ) ≤ 0) zero_le_one, prod_union]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod isClosed_Icc)
    (isClosed_univ.prod isClosed_Icc)
  · refine ContinuousOn.congr ?_ fun p hp => fullShell_of_nonpos hp.2.2
    exact (((continuous_const.add continuous_snd).div_const 8).smul
      ((continuous_hopfDir hΘ).comp (continuous_const.prodMk continuous_fst))).continuousOn
  · exact (continuousOn_hopfShell hΘ).congr fun p hp => fullShell_of_nonneg hΘ hp.2.1

theorem fullShell_mem (ht : t ∈ Icc (-1 : ℝ) 1) (x : OnePoint ℂ) :
    fullShell Θ x t ∈ solidCylinder := by
  rcases lt_or_ge t 0 with h | h
  · exact (pressMap_of_mem_shellBall (fullShell_mem_shellBall ⟨ht.1, h⟩)).1
  · rw [fullShell_of_nonneg hΘ h]
    exact hopfShell_mem hΘ ⟨h, ht.2⟩ x

/-- **The ball and the shell fill the cylinder.** -/
theorem image_fullShell :
    (fun p : OnePoint ℂ × ℝ => fullShell Θ p.1 p.2) '' (univ ×ˢ Icc (-1) 1) = solidCylinder := by
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
    exact fullShell_mem hΘ ht x
  by_cases hb : p ∈ shellBall
  · rw [shellBall, mem_ofPred_eq] at hb
    set r := √(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) with hr
    have hr2 : r ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := Real.sq_sqrt (by positivity)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr8 : r < 1 / 8 := by nlinarith
    obtain ⟨d, hd, hpd⟩ : ∃ d ∈ unitDirs, r • d = p := by
      rcases hr0.eq_or_lt with h | h
      · refine ⟨(1, 0, 0), by simp [unitDirs], ?_⟩
        rw [← h, zero_smul]
        rw [← h, zero_pow two_ne_zero] at hr2
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
          exact (pow_eq_zero_iff two_ne_zero).1 (by
            nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]) |>.symm
      · refine ⟨r⁻¹ • p, ?_, smul_inv_smul₀ h.ne' p⟩
        show (r⁻¹ • p).1 ^ 2 + (r⁻¹ • p).2.1 ^ 2 + (r⁻¹ • p).2.2 ^ 2 = 1
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, ← mul_add, ← hr2, inv_pow]
        exact inv_mul_cancel₀ (pow_ne_zero 2 h.ne')
    obtain ⟨x, -, rfl⟩ := (bijOn_hopfDir hΘ (left_mem_Icc.2 zero_le_one)).surjOn hd
    refine ⟨(x, 8 * r - 1), ⟨trivial, by linarith, by linarith⟩, ?_⟩
    show fullShell Θ x (8 * r - 1) = p
    rw [fullShell_of_nonpos (by linarith), ← hpd]
    ring_nf
  · obtain ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩ := (image_hopfShell hΘ).ge ⟨hp, hb⟩
    exact ⟨(x, t), ⟨trivial, by linarith [ht.1], ht.2⟩, fullShell_of_nonneg hΘ ht.1⟩

/-- **In the 3-sphere the ball and the shell collapse the bottom and identify the glued points
of the top.** -/
theorem solidPoint_fullShell_eq_iff (ht : t ∈ Icc (-1 : ℝ) 1) (ht' : t' ∈ Icc (-1 : ℝ) 1) :
    solidPoint (fullShell Θ x t) = solidPoint (fullShell Θ x' t') ↔
      x = x' ∧ t = t' ∨ t = -1 ∧ t' = -1 ∨ t = 1 ∧ t' = 1 ∧ ∃ z : ℂ, ‖z - 2‖ ≤ 1 / 2 ∧
        ((x = z ∧ x' = ((6 - conj z : ℂ) : OnePoint ℂ)) ∨
          (x' = z ∧ x = ((6 - conj z : ℂ) : OnePoint ℂ))) := by
  have mixed : ∀ (a b : OnePoint ℂ) (u v : ℝ), u ∈ Ico (-1 : ℝ) 0 → v ∈ Icc (0 : ℝ) 1 →
      solidPoint (fullShell Θ a u) ≠ solidPoint (fullShell Θ b v) := fun a b u v hu hv h => by
    have e := eq_of_solidPoint_eq (abs_lt_sqrt_three_of_mem_shellBall (fullShell_mem_shellBall hu))
      (fullShell_mem hΘ ⟨by linarith [hv.1], hv.2⟩ b).2 h
    have hb := fullShell_mem_shellBall (Θ := Θ) (x := a) hu
    rw [e, fullShell_of_nonneg hΘ hv.1] at hb
    exact ((image_hopfShell hΘ).le (mem_image_of_mem _ (mk_mem_prod (mem_univ b) hv))).2 hb
  rcases lt_or_ge t 0 with h | h <;> rcases lt_or_ge t' 0 with h' | h'
  · constructor
    · intro e
      have e' := eq_of_solidPoint_eq
        (abs_lt_sqrt_three_of_mem_shellBall (fullShell_mem_shellBall ⟨ht.1, h⟩))
        (fullShell_mem hΘ ht' x').2 e
      rw [fullShell_of_nonpos h.le, fullShell_of_nonpos h'.le] at e'
      have hs := congrArg (fun p : ℝ × ℝ × ℝ => p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) e'
      simp only [sqSum_smul _ (hopfDir_mem 0 _)] at hs
      obtain rfl : t = t' := by
        linarith [(pow_left_inj₀ (by linarith [ht.1]) (by linarith [ht'.1]) two_ne_zero).1 hs]
      rcases eq_or_ne t (-1) with rfl | hne
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl ⟨(bijOn_hopfDir hΘ (left_mem_Icc.2 zero_le_one)).injOn (mem_univ x)
          (mem_univ x') (smul_right_injective _ (fun h0 => hne (by linarith)) e'), rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, -⟩)
      · rfl
      · rw [fullShell_of_nonpos (by norm_num), fullShell_of_nonpos (by norm_num)]
        norm_num
      · linarith
  · refine iff_of_false (mixed x x' t t' ⟨ht.1, h⟩ ⟨h', ht'.2⟩) ?_
    rintro (⟨-, e⟩ | ⟨-, e⟩ | ⟨e, -⟩) <;> linarith
  · refine iff_of_false (fun e => mixed x' x t' t ⟨ht'.1, h'⟩ ⟨h, ht.2⟩ e.symm) ?_
    rintro (⟨-, e⟩ | ⟨e, -⟩ | ⟨-, e, -⟩) <;> linarith
  · rw [fullShell_of_nonneg hΘ h, fullShell_of_nonneg hΘ h',
      solidPoint_hopfShell_eq_iff hΘ ⟨h, ht.2⟩ ⟨h', ht'.2⟩]
    exact or_congr_right ⟨Or.inr, fun e => e.resolve_left fun e' => by linarith [e'.1]⟩

end Shell

theorem bijective_wordPoint : Bijective wordPoint :=
  (sphereModel.symm.trans (wordPlacement 3).planeHomeo.onePointCongr.symm).bijective

section Standard

variable {S : ParametrizedSurface} (P : StandardSphere S 3)

/-- The paired points of the two glued discs in the Riemann sphere of the holes. -/
theorem capPair_iff_wordPoint {y y' : (wordModel P).surface.carrier} :
    CapPair (wordModel P) (P.order 2) (P.order 1) y y' ↔ ∃ z : ℂ, ‖z - 2‖ ≤ 1 / 2 ∧
      wordPoint y' = z ∧ wordPoint y = ((6 - conj z : ℂ) : OnePoint ℂ) := by
  have e1 : ∀ w : ℂ, ‖w‖ ≤ 1 →
      wordPoint ((wordModel P).disc (P.order 1) w) = ((2 + w / 2 : ℂ) : OnePoint ℂ) :=
    fun w hw => by simpa using wordPoint_disc P 1 hw
  have e2 : ∀ w : ℂ, ‖w‖ ≤ 1 →
      wordPoint ((wordModel P).disc (P.order 2) w) = ((4 + w / 2 : ℂ) : OnePoint ℂ) :=
    fun w hw => by
      rw [wordPoint_disc P 2 hw]
      norm_num
  constructor
  · rintro ⟨w, hw, rfl, rfl⟩
    rw [mem_closedBall_zero_iff] at hw
    have hr : ‖seamReflection w‖ ≤ 1 := by rwa [seamReflection, norm_neg, Complex.norm_conj]
    refine ⟨2 + seamReflection w / 2, ?_, e1 _ hr, ?_⟩
    · rw [add_sub_cancel_left, norm_div, Complex.norm_ofNat]
      linarith
    · rw [e2 w hw]
      congr 1
      simp [seamReflection, map_ofNat, map_div₀]
      ring
  · rintro ⟨z, hz, h1, h2⟩
    have hw : ‖2 * (z - 2)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_ofNat]
      linarith
    have hr : ‖seamReflection (2 * (z - 2))‖ ≤ 1 := by
      rwa [seamReflection, norm_neg, Complex.norm_conj]
    refine ⟨seamReflection (2 * (z - 2)), mem_closedBall_zero_iff.2 hr,
      bijective_wordPoint.1 ?_, bijective_wordPoint.1 ?_⟩
    · rw [h2, e2 _ hr]
      congr 1
      simp [seamReflection, map_ofNat]
      ring
    · rw [h1, show seamReflection (seamReflection (2 * (z - 2))) = 2 * (z - 2) by
        simp [seamReflection], e1 _ hw]
      ring_nf

/-- The body of a standard sphere with three holes avoids the discs of the last two. -/
theorem model_symm_mem_twoHoled {x : S.surface.carrier} (hx : x ∈ S.body) :
    P.model.symm x ∈ twoHoled := by
  rintro ⟨z, hz, e⟩
  refine hx (mem_iUnion.2 ?_)
  have disc : ∀ k : Fin 3, ‖z - 2 * (k : ℕ)‖ < 1 / 2 → ∃ i, x ∈ S.disc i '' ball 0 1 := by
    intro k hk
    have hw : ‖2 * (z - 2 * (k : ℕ))‖ < 1 := by
      rw [norm_mul, Complex.norm_ofNat]
      linarith
    refine ⟨P.order k, _, mem_ball_zero_iff.2 hw, ?_⟩
    rw [P.disc_eq k _ (mem_closedBall_zero_iff.2 hw.le), ← P.model.apply_symm_apply x, ← e]
    congr 2
    ring
  rcases hz with hz | hz <;> rw [mem_ball, dist_eq_norm] at hz
  exacts [disc 1 (by simpa using hz), disc 2 (by norm_num; exact hz)]

end Standard

section Gluing

variable {M : CGP.UnitBall.Model} {S T : ParametrizedSurface} {P : StandardSphere S 3}
  {G : Gluing S (P.order 2) (P.order 1) T} {Y : SmoothModel T}
  {B : BordismB (wordModel P).surface Y.surface}
  {X : BordismB (ClosedOrientedManifold.empty 2) Y.surface} {jb : M.W.carrier → X.carrier}
  {jh : B.carrier → X.carrier} {q : (wordModel P).surface.carrier × ℝ → B.carrier}
  {Θ : ℝ → ℂ → ℂ} (hΘ : Manifold.IsSupportedFamily holeSquare Θ)

include hΘ in
/-- **A ball followed by a handle is a solid torus of the three-sphere**: the ball continued by
the shell factors through it as a continuous injection onto the solid torus. -/
theorem exists_solidMap (hq : IsHandleMap G (wordModel P) Y B q (1 / 4))
    (hg : BordismB.IsGluing M.W B X jb jh) :
    ∃ Ψ : X.carrier → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Continuous Ψ ∧ Injective Ψ ∧
      range Ψ = {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} ∧
      ∀ y, ∀ t ∈ Icc (-1 : ℝ) 1,
        Ψ (halfMap M jb jh q (y, t)) = solidPoint (fullShell Θ (wordPoint y) t) := by
  set D : Set ((ClosedOrientedManifold.sphere 2).carrier × ℝ) := univ ×ˢ Icc (-1) 1 with hD
  set f : D → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun p => solidPoint (fullShell Θ (wordPoint p.1.1) p.1.2)
  set h : D → X.carrier := fun p => halfMap M jb jh q p.1
  have hfh : ∀ p p', h p = h p' ↔ f p = f p' := by
    rintro ⟨⟨y, t⟩, -, ht⟩ ⟨⟨y', t'⟩, -, ht'⟩
    refine (halfMap_eq_iff hq hg ht ht').trans
      (Iff.trans ?_ (solidPoint_fullShell_eq_iff hΘ ht ht').symm)
    refine or_congr (by rw [bijective_wordPoint.1.eq_iff]) (or_congr_right ?_)
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    refine (or_congr (capPair_iff_wordPoint P) (capPair_iff_wordPoint P)).trans
      (exists_or.symm.trans (exists_congr fun z => ?_))
    tauto
  have hsurj : Surjective h := fun z => by
    obtain ⟨p, hp, e⟩ := surjOn_halfMap hq hg (mem_univ z)
    exact ⟨⟨p, hp⟩, e⟩
  have hc : Continuous h := (continuousOn_halfMap hq hg).domRestrict
  have : CompactSpace D :=
    isCompact_iff_compactSpace.1 (isCompact_univ.prod isCompact_Icc)
  have hf : Continuous f := contMDiff_solidPoint.continuous.comp
    ((continuousOn_fullShell hΘ).comp_continuous
      ((continuous_wordPoint.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)) fun p => ⟨trivial, p.2.2⟩)
  set Ψ := f ∘ surjInv hsurj
  have hΨ : ∀ p, Ψ (h p) = f p := fun p => (hfh _ _).1 (surjInv_eq hsurj (h p))
  refine ⟨Ψ, ?_, fun z z' e => ?_, ?_, fun y t ht => hΨ ⟨(y, t), trivial, ht⟩⟩
  · rw [(hc.isClosedMap.isQuotientMap hc hsurj).continuous_iff]
    exact hf.congr fun p => (hΨ p).symm
  · rw [← surjInv_eq hsurj z, ← surjInv_eq hsurj z']
    exact (hfh _ _).2 e
  · rw [← image_solidPoint_solidCylinder, ← image_fullShell hΘ, image_image]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      exact ⟨(wordPoint (surjInv hsurj z).1.1, (surjInv hsurj z).1.2),
        ⟨trivial, (surjInv hsurj z).2.2⟩, rfl⟩
    · rintro _ ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
      obtain ⟨y, rfl⟩ := bijective_wordPoint.2 x
      exact ⟨h ⟨(y, t), trivial, ht⟩, hΨ _⟩

variable {Ψ : X.carrier → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  (hΨ : ∀ y, ∀ t ∈ Icc (-1 : ℝ) 1,
    Ψ (halfMap M jb jh q (y, t)) = solidPoint (fullShell Θ (wordPoint y) t))
include hΘ hΨ

/-- In the slab the map is the chart of the sphere. -/
theorem solidMap_halfChart {p : ℝ × ℝ × ℝ} (hp : p.2.2 ∈ Icc (0 : ℝ) 2) :
    Ψ (halfChart M jb jh q p) = hopfChart Θ p := by
  show Ψ (halfMap M jb jh q (spherePoint (faceCoord (p.1, p.2.1)), p.2.2 - 1)) = _
  rw [hΨ _ _ ⟨by linarith [hp.1], by linarith [hp.2]⟩, wordPoint_spherePoint,
    hopfChart, hopfSpace]
  split_ifs with h
  · rw [fullShell_of_nonpos (by linarith), hopfDir_zero hΘ, add_sub_cancel]
    rfl
  · rw [fullShell_of_nonneg hΘ (by linarith)]
    rfl

/-- On the glued surface in the outgoing end the map is the torus in the moved coordinates of
the band. -/
theorem solidMap_outEnd_toFun (hq : IsHandleMap G (wordModel P) Y B q (1 / 4))
    (hg : BordismB.IsGluing M.W B X jb jh) {x : S.surface.carrier} (hx : x ∈ S.body) :
    Ψ (X.outEnd (Y.homeo (G.toFun x))) = hopfTorus (torusPoint (Θ 1
      ⟨Real.log ‖sphereBand (P.model.symm x)‖ / bandWidth,
        Complex.arg (sphereBand (P.model.symm x)) / (2 * Real.pi)⟩)) := by
  rw [← BordismB.IsGluing.comp_outEnd_eq hg]
  show Ψ (jh (B.outEnd (Y.homeo (G.toFun x)))) = _
  rw [← hq.top_body x hx]
  refine (congrArg Ψ (halfMap_of_nonneg hq hg _ zero_le_one).symm).trans
    ((hΨ _ 1 (right_mem_Icc.2 (by norm_num))).trans ?_)
  rw [show wordPoint ((wordModel P).homeo x) = P.model.symm x from wordPoint_homeo P x,
    fullShell_of_nonneg hΘ zero_le_one,
    hopfShell_one_band hΘ (model_symm_mem_twoHoled P hx), hopfTorus_torusPoint]

/-- On the remaining cap of the outgoing end the map is the torus in the moved coordinates of
the first hole. -/
theorem solidMap_outEnd_disc (hq : IsHandleMap G (wordModel P) Y B q (1 / 4))
    (hg : BordismB.IsGluing M.W B X jb jh) (j : T.index) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
    Ψ (X.outEnd (Y.disc j w)) = hopfTorus (torusPoint (Θ 1 (holeCoord w))) := by
  obtain ⟨k, hk⟩ := P.order.surjective (G.keep j)
  have hmem : G.keep j ∈ ({P.order 2, P.order 1} : Set S.index)ᶜ :=
    G.range_keep ▸ mem_range_self j
  obtain rfl : k = 0 := by
    simp [← hk] at hmem
    fin_cases k <;> simp_all
  have hw' := mem_closedBall_zero_iff.1 hw
  have hmem2 : ((w / 2 : ℂ) : OnePoint ℂ) ∈ twoHoled := by
    have hn : ‖w / 2‖ ≤ 1 / 2 := by
      rw [norm_div, Complex.norm_ofNat]
      linarith
    have a2 := norm_sub_norm_le (2 : ℂ) (w / 2)
    have a4 := norm_sub_norm_le (4 : ℂ) (w / 2)
    rw [Complex.norm_ofNat, norm_sub_rev] at a2 a4
    exact coe_mem_twoHoled.2 ⟨by linarith, by linarith⟩
  rw [← BordismB.IsGluing.comp_outEnd_eq hg]
  show Ψ (jh (B.outEnd (Y.disc j w))) = _
  rw [← hq.top_disc j w hw]
  refine (congrArg Ψ (halfMap_of_nonneg hq hg _ zero_le_one).symm).trans
    ((hΨ _ 1 (right_mem_Icc.2 (by norm_num))).trans ?_)
  rw [← hk, wordPoint_disc P 0 hw', fullShell_of_nonneg hΘ zero_le_one]
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_add]
  rw [hopfShell_one_band hΘ hmem2, hopfTorus_torusPoint]
  rfl

end Gluing

end BordismPresentation.ModularFunctor

end
