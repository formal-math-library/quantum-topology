import Canon.Published.Contact.ContactFraming
import Canon.Knot.SelfLinking
import Canon.Lemmas.Knot.GaussFormula
import Canon.Lemmas.Knot.Transverse.PushoffLink

/-!
# Tests for the contact framing of a transverse link

* the field of the contact framing is a nowhere-zero section of the contact planes, and every
  nowhere-zero section frames the link in the same way up to isotopy;
* the self-linking number of a transverse knot is that of the knot with its contact framing;
* the linking numbers with the push-offs along the section exist, agree with the linking numbers of
  different components, and add up to the self-linking number of the link;
* the unit circle, for which the number is `-1`.
-/

namespace Published.Contact.ContactFramingSanity

open Filter Topology Published.Contact Knot
open scoped Manifold ContDiff

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-! ### The framing -/

/-- The value of the contact form in coordinates. -/
theorem standardContactForm_eq (p v : EuclideanSpace ℝ (Fin 3)) :
    standardContactForm p v = v 2 + p 0 * v 1 - p 1 * v 0 :=
  rfl

/-- The contact framing does not change the link, and its field lies in the contact planes and
vanishes nowhere. -/
theorem contactFraming_framing (hL : L.IsTransverse) :
    (contactFraming L hL).toLink = L ∧ ∀ i t,
      standardContactForm (L i t) ((contactFraming L hL).framing i t) = 0 ∧
        (contactFraming L hL).framing i t ≠ 0 := by
  refine ⟨rfl, fun i t => ⟨?_, (contactFraming L hL).framing_ne_zero i t⟩⟩
  simp [contactFraming, standardContactForm, contactSection]

/-- **The choice of the section is harmless.**  Every smooth nowhere-zero section `v` of the contact
planes over `ℝ³` frames a transverse link in the same way up to isotopy of framed links. -/
theorem isotopicB_contactFraming_of_section (hL : L.IsTransverse)
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hv : ContDiff ℝ ∞ v)
    (hξ : ∀ p, standardContactForm p (v p) = 0) (h0 : ∀ p, v p ≠ 0)
    (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (hK : K.toLink = L)
    (hKv : ∀ i t, K.framing i t = v (L i t)) :
    K.IsotopicB (contactFraming L hL) := by
  -- the coordinates of the section in the frame `∂_x + y ∂_z`, `∂_y - x ∂_z`
  let w : EuclideanSpace ℝ (Fin 3) → ℂ := fun p => ⟨v p 0, v p 1⟩
  have hw : ContDiff ℝ ∞ w := by
    have h1 := contDiff_euclidean.1 hv
    exact (Complex.equivRealProdCLM.symm.contDiff.comp ((h1 0).prodMk (h1 1)))
  have hvw : ∀ p, v p = !₂[(w p).re, (w p).im, p 1 * (w p).re - p 0 * (w p).im] := by
    intro p
    have h := hξ p
    rw [standardContactForm_eq] at h
    ext k
    fin_cases k
    · rfl
    · rfl
    · show v p 2 = p 1 * v p 0 - p 0 * v p 1
      linarith
  have hw0 : ∀ p, w p ≠ 0 := by
    intro p hp
    refine h0 p ?_
    rw [hvw p, hp]
    ext k
    fin_cases k <;> simp
  let a : ℂ := Complex.log (w 0)
  -- the coordinates of the intermediate fields
  let c : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ := fun u p =>
    Complex.exp (-(u : ℂ) * a) * w ((1 - u) • p)
  let V : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun u i t =>
    !₂[(c u (L i t)).re, (c u (L i t)).im,
      L i t 1 * (c u (L i t)).re - L i t 0 * (c u (L i t)).im]
  have hc0 : ∀ u p, c u p ≠ 0 := fun u p => mul_ne_zero (Complex.exp_ne_zero _) (hw0 _)
  have hLi : ∀ i, ContDiff ℝ ∞ (L i) := fun i => (L.contMDiff i).contDiff
  have hc : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 (L i p.2) := by
    intro i
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Complex.exp (-(p.1 : ℂ) * a) :=
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).neg.mul contDiff_const).cexp
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => w ((1 - p.1) • L i p.2) :=
      hw.comp ((contDiff_const.sub contDiff_fst).smul ((hLi i).comp contDiff_snd))
    exact h1.mul h2
  refine FramedLink.isotopic_of_framing_family K (contactFraming L hL)
    (fun i t => by rw [hK]; rfl) V (fun i => ?_) (fun u _ i t => ?_) (fun u _ i t d hd => ?_)
    (fun i t => ?_) fun i t => ?_
  · have hre : ContDiff ℝ ∞ fun p : ℝ × ℝ => (c p.1 (L i p.2)).re :=
      Complex.reCLM.contDiff.comp (hc i)
    have him : ContDiff ℝ ∞ fun p : ℝ × ℝ => (c p.1 (L i p.2)).im :=
      Complex.imCLM.contDiff.comp (hc i)
    have hx : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => L i p.2 k := fun k =>
      (contDiff_euclidean.1 (hLi i) k).comp contDiff_snd
    rw [contDiff_euclidean]
    intro k
    fin_cases k
    · exact hre
    · exact him
    · exact ((hx 1).mul hre).sub ((hx 0).mul him)
  · show V u i (t + 2 * Real.pi) = V u i t
    simp only [V, L.periodic i t]
  · have hform : standardContactForm (L i t) (V u i t) = 0 := by
      rw [standardContactForm_eq]
      show (L i t 1 * (c u (L i t)).re - L i t 0 * (c u (L i t)).im) +
        L i t 0 * (c u (L i t)).im - L i t 1 * (c u (L i t)).re = 0
      ring
    have hKL : K.toFun i = L i := by rw [hK]
    rw [hd, hKL, map_smul, smul_eq_mul, mul_eq_zero, or_iff_left (hL i t).ne'] at hform
    rw [hform, zero_smul] at hd
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hd
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) hd
    exact hc0 u (L i t) (Complex.ext h1 h2)
  · have h1 : c 0 (L i t) = w (L i t) := by simp [c]
    rw [hKv, hvw]
    simp only [V, h1]
  · have h1 : c 1 (L i t) = 1 := by
      simp only [c, a, sub_self, zero_smul, Complex.ofReal_one, neg_mul, one_mul, Complex.exp_neg,
        Complex.exp_log (hw0 0)]
      exact inv_mul_cancel₀ (hw0 0)
    show V 1 i t = contactSection (L i t)
    simp [V, h1, contactSection]

/-! ### Linking numbers with the push-offs -/

/-- The linking number of two curves in terms of their Gauss linking integral. -/
theorem lk_eq_of_linkingIntegral_eq {A B : ℝ → EuclideanSpace ℝ (Fin 3)} {m : ℤ}
    (h : linkingIntegral A B = 4 * Real.pi * m) : lk A B = m := by
  rw [lk, integral_det_eq_linkingIntegral, h, mul_div_cancel_left₀ _ (by positivity), round_intCast]

/-- The linking integral with a push-off does not depend on its distance from the link, as long as
the push-offs do not meet the first curve. -/
theorem linkingIntegral_pushoff_eq {A B v : ℝ → EuclideanSpace ℝ (Fin 3)} (hA : ContDiff ℝ 2 A)
    (hB : ContDiff ℝ 2 B) (hv : ContDiff ℝ 2 v) (hpA : Function.Periodic A (2 * Real.pi))
    (hpB : Function.Periodic B (2 * Real.pi)) (hpv : Function.Periodic v (2 * Real.pi)) {a b : ℝ}
    (hab : a ≤ b) (h : ∀ ε ∈ Set.Icc a b, ∀ s t, A s ≠ B t + ε • v t) :
    linkingIntegral A (fun t => B t + a • v t) = linkingIntegral A fun t => B t + b • v t := by
  have hσ : ∀ u : ℝ, a + Real.smoothTransition u * (b - a) ∈ Set.Icc a b := fun u => by
    constructor <;>
    nlinarith [Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u]
  have hs : ContDiff ℝ 2 fun p : ℝ × ℝ => a + Real.smoothTransition p.1 * (b - a) :=
    contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const)
  have key := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => A s)
    (g₂ := fun u t => B t + (a + Real.smoothTransition u * (b - a)) • v t)
    (hA.comp contDiff_snd) ((hB.comp contDiff_snd).add (hs.smul (hv.comp contDiff_snd)))
    (fun _ => hpA) (fun u t => by simp only [hpB t, hpv t]) (fun u s t => h _ (hσ u) s t) 0 1
  simpa using key

/-- For a transverse link and all small `ε > 0` there is a link that consists of `L` and its
push-off by `ε` along the section.  The linking numbers of components with push-offs are the
numbers `contactLinkingNumber L i j`, which for different components are their linking numbers. -/
theorem exists_pos_forall_link (hL : L.IsTransverse) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ (∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ P : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + n),
        (∀ i t, P (Fin.castAdd n i) t = L i t ∧
          P (Fin.natAdd n i) t = L i t + ε • contactSection (L i t)) ∧
        ∀ i j, P.linkingNumber (Fin.castAdd n i) (Fin.natAdd n j) = contactLinkingNumber L i j) ∧
      ∀ i j, i ≠ j → contactLinkingNumber L i j = L.linkingNumber i j := by
  set K := contactFraming L hL with hK
  obtain ⟨ε₀, hε₀, h⟩ := L.exists_pos_forall_pushoff_link (v := K.framing)
    (fun j => ⟨K.contDiff_framing j, K.periodic_framing j⟩) K.not_tangent
  have hLi : ∀ i, ContDiff ℝ 2 (L i) := fun i => (L.contMDiff i).contDiff.of_le ENat.LEInfty.out
  have hKi : ∀ i, ContDiff ℝ 2 (K.framing i) := fun i =>
    (K.contDiff_framing i).of_le ENat.LEInfty.out
  have hdisj : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ i j s t, L i s ≠ L j t + ε • K.framing j t := by
    intro ε hε hle i j s t hst
    obtain ⟨P, hP, -⟩ := h ε hε hle
    rw [← (hP i s).1, ← (hP j t).2] at hst
    exact absurd (congrArg Fin.val (P.injective hst).1)
      (by rw [Fin.val_castAdd, Fin.val_natAdd]; omega)
  have hconst : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ i j,
      linkingIntegral (L i) (fun t => L j t + ε • K.framing j t) =
        linkingIntegral (L i) (fun t => L j t + ε₀ • K.framing j t) := fun ε hε hle i j =>
    linkingIntegral_pushoff_eq (hLi i) (hLi j) (hKi j) (L.periodic i) (L.periodic j)
      (K.periodic_framing j) hle fun u hu => hdisj u (hε.trans_le hu.1) hu.2 i j
  obtain ⟨P₀, hP₀, hlk₀⟩ := h ε₀ hε₀ le_rfl
  have hval : ∀ i j, contactLinkingNumber L i j =
      P₀.linkingNumber (Fin.castAdd n i) (Fin.natAdd n j) := by
    intro i j
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
    refine (lk_eq_of_linkingIntegral_eq ?_).symm
    exact (hconst ε hε.1 hε.2 i j).trans (hlk₀ i j).symm
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  refine ⟨ε₀, hε₀, fun ε hε hle => ?_, fun i j hij => ?_⟩
  · obtain ⟨P, hP, hlk⟩ := h ε hε hle
    refine ⟨P, hP, fun i j => ?_⟩
    have h1 := hlk i j
    rw [hconst ε hε hle i j, ← hlk₀ i j] at h1
    rw [hval]
    exact_mod_cast mul_left_cancel₀ hpi h1
  · have h1 := linkingIntegral_pushoff_eq (hLi i) (hLi j) (hKi j) (L.periodic i) (L.periodic j)
      (K.periodic_framing j) hε₀.le fun u hu s t hst => by
        rcases hu.1.eq_or_lt with rfl | h0
        · rw [zero_smul, add_zero] at hst
          exact hij (L.injective hst).1
        · exact hdisj u h0 hu.2 i j s t hst
    simp only [zero_smul, add_zero] at h1
    rw [L.linkingIntegral_eq_four_pi_mul_linkingNumber hij, ← hlk₀ i j] at h1
    rw [hval]
    exact_mod_cast (mul_left_cancel₀ hpi h1).symm

/-- The self-linking number of a transverse link is the sum of the linking numbers of its
components with the push-offs of its components. -/
theorem isTransverseSelfLinkingNumber_sum (hL : L.IsTransverse) :
    L.IsTransverseSelfLinkingNumber (∑ i, ∑ j, contactLinkingNumber L i j) := by
  obtain ⟨ε₀, hε₀, h, -⟩ := exists_pos_forall_link hL
  refine ⟨hL, ε₀, hε₀, fun ε hε hle => ?_⟩
  obtain ⟨P, hP, hlk⟩ := h ε hε hle
  exact ⟨P, hP, by simp only [hlk]⟩

/-- The number of a component with itself is the self-linking number of this component as a
transverse knot. -/
theorem isTransverseSelfLinkingNumber_component (hL : L.IsTransverse) (i : Fin n) :
    (L.component i).IsTransverseSelfLinkingNumber (contactLinkingNumber L i i) := by
  have h := isTransverseSelfLinkingNumber_sum (L := L.component i) fun _ => hL i
  rwa [Fin.sum_univ_one, Fin.sum_univ_one] at h

/-- For a transverse knot the number is the self-linking number of the knot with its contact
framing. -/
theorem isSelfLinkingNumber_contactFraming {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : L.IsTransverse) :
    (contactFraming L hL).IsSelfLinkingNumber (contactLinkingNumber L 0 0) := by
  obtain ⟨ε₀, hε₀, h, -⟩ := exists_pos_forall_link hL
  refine ⟨ε₀, hε₀, fun ε hε hle => ?_⟩
  obtain ⟨P, hP, hlk⟩ := h ε hε hle
  exact ⟨P, funext fun t => (hP 0 t).1, funext fun t => (hP 0 t).2, hlk 0 0⟩

/-! ### The unit circle -/

/-- The unit circle of the plane, counterclockwise, is transverse. -/
theorem isTransverse_unknot : Knot.unknot.IsTransverse := by
  intro i t
  have hd : deriv (Knot.unknot i) t = !₂[-Real.sin t, Real.cos t, 0] :=
    (hasDerivAt_unknotCurve t).deriv
  rw [hd, standardContactForm_eq]
  show 0 < 0 + Real.cos t * Real.cos t - Real.sin t * -Real.sin t
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- **A value.**  The linking number of the unit circle with its push-off along the contact planes is
`-1`, and not `0` as for its flat framing. -/
theorem contactLinkingNumber_unknot : contactLinkingNumber Knot.unknot 0 0 = -1 := by
  obtain ⟨K, hK, hv⟩ := FramedLink.exists_unknot_twisted 1
  obtain ⟨ε₀, hε₀, h⟩ := FramedLink.exists_pos_forall_linkingIntegral_pushoff_unknot 1 hK hv
  have hiso : K.IsotopicB (contactFraming Knot.unknot isTransverse_unknot) := by
    refine FramedLink.isotopic_add_tangent K _ (fun i t => by rw [hK]; rfl)
      (fun _ t => -Real.sin t) fun i t => ?_
    obtain rfl := Subsingleton.elim i 0
    show contactSection (unknotCurve t) = K.framing 0 t + _ • deriv (K.toFun 0) t
    rw [show K.toFun 0 = unknotCurve by rw [hK]; rfl, (hasDerivAt_unknotCurve t).deriv, hv]
    ext k
    fin_cases k <;> simp [contactSection, unknotCurve]
    · linarith [Real.sin_sq_add_cos_sq t]
    · ring
  obtain ⟨ε₁, hε₁, h1⟩ := hiso.exists_pos_forall_linkingIntegral_pushoff_eq
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioc_mem_nhdsGT hε₀, Ioc_mem_nhdsGT hε₁] with ε hε hε'
  exact (lk_eq_of_linkingIntegral_eq
    ((h1 ε hε'.1 hε'.2 0).symm.trans (h ε hε.1 hε.2))).symm

/-- **A value.**  With its contact framing the unit circle has self-linking number `-1`. -/
theorem isSelfLinkingNumber_contactFraming_unknot :
    (contactFraming Knot.unknot isTransverse_unknot).IsSelfLinkingNumber (-1) :=
  contactLinkingNumber_unknot ▸ isSelfLinkingNumber_contactFraming isTransverse_unknot

end Published.Contact.ContactFramingSanity
