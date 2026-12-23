import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.States

/-!
# Straight families of lines of a picture

Two lines of a picture that agree outside an interval of parameters and are joined by the straight
family between them without double points or stops give isotopic links, if the rest of the link
stays off a rectangle around the moving part. A line whose abscissa never decreases is joined in
this way to one whose abscissa increases on that interval.

## Main results

* `Canon.Skein.PlanePicture.exists_isIsotopic_blend`;
* `Canon.Skein.PlanePicture.exists_isIsotopic_raise`: a cap moved up or down;
* `Canon.Skein.PlanePicture.exists_isIsotopic_monotone`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.PlanePicture

open FrameParity

/-- The part of the picture above the lowest level of a crossing. -/
def upperRegion : Set ℂ := {w | -2 < w.im}

/-- The closed rectangle `[p, q] × [a, b]` of the picture. -/
def box (p q a b : ℝ) : Set ℂ := Icc p q ×ℂ Icc a b

/-- The straight family between two curves. -/
def blend (S G : ℝ → ℂ) (s u : ℝ) : ℂ := (1 - s) • S u + s • G u

lemma blend_re (S G : ℝ → ℂ) (s u : ℝ) :
    (blend S G s u).re = (1 - s) * (S u).re + s * (G u).re := by simp [blend]

lemma blend_im (S G : ℝ → ℂ) (s u : ℝ) :
    (blend S G s u).im = (1 - s) * (S u).im + s * (G u).im := by simp [blend]

lemma blend_of_eq {S G : ℝ → ℂ} {u : ℝ} (h : S u = G u) (s : ℝ) : blend S G s u = G u := by
  rw [blend, h, ← add_smul, sub_add_cancel, one_smul]

variable {S G : ℝ → ℂ}

lemma hasDerivAt_blend (hS : ContDiff ℝ ∞ S) (hG : ContDiff ℝ ∞ G) (s u : ℝ) :
    HasDerivAt (blend S G s) ((1 - s) • deriv S u + s • deriv G u) u :=
  ((hS.differentiable (by simp) u).hasDerivAt.const_smul (1 - s)).add
    ((hG.differentiable (by simp) u).hasDerivAt.const_smul s)

lemma deriv_re (hS : ContDiff ℝ ∞ S) (u : ℝ) :
    deriv (fun x => (S x).re) u = (deriv S u).re :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u
    (hS.differentiable (by simp) u).hasDerivAt).deriv

/-- **A straight family moves a link by isotopy.** -/
theorem exists_isIsotopic_blend (hS : ContDiff ℝ ∞ S) (hG : ContDiff ℝ ∞ G) {r : ℝ}
    (heq : ∀ u, r ≤ |u| → S u = G u) {C : ℝ} (htail : ∀ u, r ≤ |u| → (G u).im ≤ C - |u|)
    (hsys : ∀ s ∈ Icc (0 : ℝ) 1,
      Injective (blend S G s) ∧ ∀ u, deriv (blend S G s) u ≠ 0)
    {p q a b ε : ℝ} (hε : 0 < ε) (ha : -2 ≤ a - ε)
    (hbox : ∀ u, |u| < r → S u ∈ box p q a b ∧ G u ∈ box p q a b)
    {R : Set (TangentBundle (𝓡 3) E3)}
    (hR : ∀ x ∈ R, shadow x.proj ∉ box (p - ε) (q + ε) (a - ε / 2) (b + ε))
    {L : FramedLink (𝓡 3) E3} (hL : L.support = R ∪ framedPoint '' (range S ∩ upperRegion)) :
    ∃ L' : FramedLink (𝓡 3) E3,
      L'.support = R ∪ framedPoint '' (range G ∩ upperRegion) ∧ L.IsIsotopic L' := by
  have hmem : ∀ s u, s ∈ Icc (0 : ℝ) 1 → |u| < r → blend S G s u ∈ box p q a b := fun s u hs hu =>
    have h := hbox u hu
    have e := sub_add_cancel (1 : ℝ) s
    have h1 := convex_Icc p q h.1.1 h.2.1 (sub_nonneg.2 hs.2) hs.1 e
    have h2 := convex_Icc a b h.1.2 h.2.2 (sub_nonneg.2 hs.2) hs.1 e
    ⟨by simpa [blend_re] using h1, by simpa [blend_im] using h2⟩
  have hc : ContDiff ℝ ∞ (uncurry fun s u => blend S G (Real.smoothTransition s) u) :=
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).smul
      (hS.comp contDiff_snd)).add
        ((Real.smoothTransition.contDiff.comp contDiff_fst).smul (hG.comp contDiff_snd))
  obtain ⟨L', hL', hiso⟩ := exists_isIsotopic_picture (ι := Unit) (per := fun _ => 0)
    (c := fun _ s u => blend S G (Real.smoothTransition s) u) (fun _ => hc)
    (fun t => by
      obtain ⟨hinj, hd⟩ := hsys _ ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
      refine ⟨fun _ => hc.comp (contDiff_const.prodMk contDiff_id), fun _ x => by simp,
        fun _ => hd, fun i j x y h => ⟨rfl, 0, by simpa using (hinj h).symm⟩, fun _ K hK => ?_⟩
      obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
      refine ⟨Icc (-max r (C + B)) (max r (C + B)), isCompact_Icc, fun x hx => ⟨0, ?_⟩⟩
      rw [Int.cast_zero, zero_mul, add_zero, mem_Icc, ← abs_le]
      rcases lt_or_ge |x| r with h | h
      · exact h.le.trans (le_max_left _ _)
      · have h1 := (Complex.abs_im_le_norm _).trans (hB _ hx)
        rw [blend_of_eq (heq x h)] at h1
        exact le_max_of_le_right (by linarith [neg_abs_le (G x).im, htail x h]))
    (K₀ := box p q a b) (K := box (p - ε) (q + ε) (a - ε / 2) (b + ε)) (V := upperRegion)
    (isClosed_Icc.reProdIm isClosed_Icc) (isCompact_Icc.reProdIm isCompact_Icc)
    (by
      rw [box, box, Complex.interior_reProdIm, interior_Icc, interior_Icc]
      exact fun w hw => ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩,
        ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩⟩)
    (fun w hw => show -2 < w.im by linarith [hw.2.1])
    (fun _ s t u hu => by
      have hr : r ≤ |u| := not_lt.1 fun h =>
        hu (hmem _ u ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩ h)
      rw [blend_of_eq (heq u hr), blend_of_eq (heq u hr)])
    0 1 (R := R) (L := L) hR
    (by simpa [iUnion_const, Real.smoothTransition.zero, blend] using hL)
  exact ⟨L', by simpa [iUnion_const, Real.smoothTransition.one, blend] using hL', hiso⟩

/-- A cap moved to another height. -/
theorem exists_isIsotopic_raise {c k h₀ h₁ : ℝ} (hk : 0 < k) (h0 : 0 ≤ h₀) (h1 : 0 ≤ h₁)
    {R : Set (TangentBundle (𝓡 3) E3)}
    (hR : ∀ x ∈ R, shadow x.proj ∉
      box (c - k / 2 - 1 / 4) (c + k / 2 + 1 / 4) (-(13 / 8)) (max h₀ h₁ + 1 / 4))
    {L : FramedLink (𝓡 3) E3}
    (hL : L.support = R ∪ framedPoint '' (range (cap c k h₀) ∩ upperRegion)) :
    ∃ L' : FramedLink (𝓡 3) E3,
      L'.support = R ∪ framedPoint '' (range (cap c k h₁) ∩ upperRegion) ∧ L.IsIsotopic L' := by
  have hb : ∀ s, blend (cap c k h₀) (cap c k h₁) s = cap c k ((1 - s) * h₀ + s * h₁) := fun s =>
    funext fun u => by apply Complex.ext <;> simp [blend, cap] <;> ring
  refine exists_isIsotopic_blend (contDiff_cap c k h₀) (contDiff_cap c k h₁) (r := 3 / 2)
    (fun u hu => by simp [cap, plateau_of_ge hu]) (C := 0)
    (fun u hu => by simp [cap, plateau_of_ge hu, arch_of_le (show 1 / 2 ≤ |u| by linarith)])
    (fun s hs => ?_) (ε := 1 / 4) (by norm_num) (a := -(3 / 2)) (b := max h₀ h₁) (by norm_num)
    (p := c - k / 2) (q := c + k / 2) (fun u hu => ?_)
    (R := R) (by norm_num; exact fun x hx => by simpa using hR x hx) hL
  · have hh : 0 ≤ (1 - s) * h₀ + s * h₁ := by nlinarith [hs.1, hs.2]
    rw [hb]
    exact ⟨injective_cap hk hh, deriv_cap_ne hk hh⟩
  · have hx : ∀ h, (cap c k h u).re ∈ Icc (c - k / 2) (c + k / 2) := fun h => by
      obtain ⟨e1, e2⟩ := abs_le.1 (abs_shoulder_le u)
      constructor <;> simp [cap] <;> nlinarith
    have hz : ∀ h, 0 ≤ h → h ≤ max h₀ h₁ →
        (cap c k h u).im ∈ Icc (-(3 / 2)) (max h₀ h₁) := fun h hh hh' => by
      have h2 : arch u ≤ 3 / 2 := by
        rcases lt_or_ge |u| (1 / 2) with hu' | hu'
        · linarith [arch_lt_one hu']
        · rw [arch_of_le hu']; exact hu.le
      have h3 : 0 ≤ plateau u := Real.smoothTransition.nonneg _
      have h4 : plateau u ≤ 1 := Real.smoothTransition.le_one _
      have := mul_le_of_le_one_right hh h4
      have := mul_nonneg hh h3
      constructor <;> simp only [cap] <;> linarith [arch_pos u]
    exact ⟨⟨hx _, hz _ h0 (le_max_left _ _)⟩, ⟨hx _, hz _ h1 (le_max_right _ _)⟩⟩

/-- Equal beyond one half, two curves have equal velocities there. -/
lemma deriv_eq_of_eq (hS : ContDiff ℝ ∞ S) (hG : ContDiff ℝ ∞ G)
    (heq : ∀ u, 1 / 2 ≤ |u| → S u = G u) {u : ℝ} (hu : 1 / 2 ≤ |u|) : deriv S u = deriv G u := by
  rcases le_abs'.1 hu with h | h
  · refine (uniqueDiffOn_Iic u u self_mem_Iic).eq_deriv (Iic u)
      ((hS.differentiable (by simp) u).hasDerivAt.hasDerivWithinAt)
      (((hG.differentiable (by simp) u).hasDerivAt.hasDerivWithinAt).congr (fun x hx => ?_)
        (heq u hu))
    exact heq x (le_abs'.2 (.inl (le_trans hx h)))
  · refine (uniqueDiffOn_Ici u u self_mem_Ici).eq_deriv (Ici u)
      ((hS.differentiable (by simp) u).hasDerivAt.hasDerivWithinAt)
      (((hG.differentiable (by simp) u).hasDerivAt.hasDerivWithinAt).congr (fun x hx => ?_)
        (heq u hu))
    exact heq x (le_abs'.2 (.inr (le_trans h hx)))

/-- The straight family from a line whose abscissa never decreases to one whose abscissa increases
on the middle interval consists of embedded lines. -/
theorem blend_monotone (hS : ContDiff ℝ ∞ S) (hG : ContDiff ℝ ∞ G)
    (heq : ∀ u, 1 / 2 ≤ |u| → S u = G u) (hSinj : Injective S) (hSd : ∀ u, deriv S u ≠ 0)
    (hGinj : Injective G) (hGd : ∀ u, deriv G u ≠ 0) (hX : ∀ u, 0 ≤ (deriv S u).re)
    (hY : ∀ u, 0 ≤ (deriv G u).re) (hY' : ∀ u, |u| < 1 / 2 → 0 < (deriv G u).re)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Injective (blend S G s) ∧ ∀ u, deriv (blend S G s) u ≠ 0 := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · simpa [show blend S G 0 = S from funext fun u => by simp [blend]] using And.intro hSinj hSd
  have hd := fun u => (hasDerivAt_blend hS hG s u).deriv
  have hre : ∀ u, 0 ≤ (deriv (blend S G s) u).re := fun u => by
    rw [hd]; simp; nlinarith [hX u, hY u, hs.2]
  have hpos : ∀ u, |u| < 1 / 2 → 0 < (deriv (blend S G s) u).re := fun u hu => by
    rw [hd]; simp; nlinarith [hX u, hY' u hu, hs.2]
  refine ⟨?_, fun u h => ?_⟩
  · have hcd : ContDiff ℝ ∞ (blend S G s) :=
      (hS.const_smul (1 - s)).add (hG.const_smul s)
    have hmono : Monotone fun x => (blend S G s x).re :=
      monotone_of_deriv_nonneg (Complex.reCLM.differentiable.comp (hcd.differentiable (by simp)))
        fun x => deriv_re hcd x ▸ hre x
    have hstrict : StrictMonoOn (fun x => (blend S G s x).re) (Icc (-(1 / 2)) (1 / 2)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (Complex.continuous_re.comp hcd.continuous).continuousOn fun x hx => by
          rw [interior_Icc] at hx
          exact deriv_re hcd x ▸ hpos x (abs_lt.2 hx)
    have key : ∀ u v, u < v → blend S G s u = blend S G s v → 1 / 2 ≤ |u| ∧ 1 / 2 ≤ |v| := by
      intro u v huv e
      have e' := congrArg Complex.re e
      constructor <;> by_contra h <;> rw [not_le, abs_lt] at h
      · have h1 := hstrict ⟨h.1.le, h.2.le⟩ ⟨by linarith [lt_min huv h.2], min_le_right v (1 / 2)⟩
          (lt_min huv h.2)
        exact absurd e' (ne_of_lt (lt_of_lt_of_le h1 (hmono (min_le_left _ _))))
      · have h1 := hstrict ⟨le_max_right u (-(1 / 2)), by linarith [max_lt huv h.1]⟩
          ⟨h.1.le, h.2.le⟩ (max_lt huv h.1)
        exact absurd e' (ne_of_lt (lt_of_le_of_lt (hmono (le_max_left _ _)) h1))
    intro u v e
    rcases lt_trichotomy u v with h | h | h
    · obtain ⟨hu, hv⟩ := key u v h e
      rw [blend_of_eq (heq u hu), blend_of_eq (heq v hv)] at e
      exact hGinj e
    · exact h
    · obtain ⟨hv, hu⟩ := key v u h e.symm
      rw [blend_of_eq (heq u hu), blend_of_eq (heq v hv)] at e
      exact hGinj e
  · rcases lt_or_ge |u| (1 / 2) with hu | hu
    · exact (hpos u hu).ne' (by simp [h])
    · rw [hd, deriv_eq_of_eq hS hG heq hu, ← add_smul, sub_add_cancel, one_smul] at h
      exact hGd u h

/-- **A line with abscissa never decreasing is moved to one with increasing abscissa.** -/
theorem exists_isIsotopic_monotone (hS : ContDiff ℝ ∞ S) (hG : ContDiff ℝ ∞ G)
    (heq : ∀ u, 1 / 2 ≤ |u| → S u = G u) (hSinj : Injective S) (hSd : ∀ u, deriv S u ≠ 0)
    (hGinj : Injective G) (hGd : ∀ u, deriv G u ≠ 0) (hX : ∀ u, 0 ≤ (deriv S u).re)
    (hY : ∀ u, 0 ≤ (deriv G u).re) (hY' : ∀ u, |u| < 1 / 2 → 0 < (deriv G u).re)
    {C : ℝ} (htail : ∀ u, 1 / 2 ≤ |u| → (G u).im ≤ C - |u|)
    {p q a b ε : ℝ} (hε : 0 < ε) (ha : -2 ≤ a - ε)
    (hbox : ∀ u, |u| < 1 / 2 → S u ∈ box p q a b ∧ G u ∈ box p q a b)
    {R : Set (TangentBundle (𝓡 3) E3)}
    (hR : ∀ x ∈ R, shadow x.proj ∉ box (p - ε) (q + ε) (a - ε / 2) (b + ε))
    {L : FramedLink (𝓡 3) E3} (hL : L.support = R ∪ framedPoint '' (range S ∩ upperRegion)) :
    ∃ L' : FramedLink (𝓡 3) E3,
      L'.support = R ∪ framedPoint '' (range G ∩ upperRegion) ∧ L.IsIsotopic L' :=
  exists_isIsotopic_blend hS hG heq htail
    (fun _ hs => blend_monotone hS hG heq hSinj hSd hGinj hGd hX hY hY' hs) hε ha hbox hR hL

end Canon.Skein.PlanePicture

end
