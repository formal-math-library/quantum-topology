/-
A reversed handle space followed by the handle space as a quotient of a cylinder, and its fold.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.Push
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.Tube

/-!
# The cylinder over both halves of the loop

A handle space read backwards and followed by the same handle space is the image of the cylinder
`Σ̄ × [-1, 1]`, with the corresponding points of the two glued caps identified at both ends.  The
loop is the image of the axes over the centres of these caps.  So off the loop the fold of the
cylinder is a continuous map onto the cylinder of the glued surface less the seam at height `0`.

## Main definitions

* `BordismPresentation.ModularFunctor.doublePoint`: the map from the cylinder.
* `BordismPresentation.ModularFunctor.unloop`: the fold, on the space of the two halves.

## Main results

* `BordismPresentation.ModularFunctor.IsHandleMap.unloop_doublePoint` and what follows from it.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface Metric Set Filter Function Manifold

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T} {X : SmoothModel S}
  {Y : SmoothModel T} {B : BordismB X.surface Y.surface} {Z : BordismB Y.surface Y.surface}
  {j₁ : (BordismB.reverse B).carrier → Z.carrier} {j₂ : B.carrier → Z.carrier}
  {q : X.surface.carrier × ℝ → B.carrier}

/-- The point over `x` at the height `t` between `-1` and `1`. -/
def doublePoint (X : SmoothModel S) {Y : SmoothModel T} {B : BordismB X.surface Y.surface}
    {Z : BordismB Y.surface Y.surface} (q : X.surface.carrier × ℝ → B.carrier)
    (j₁ : (BordismB.reverse B).carrier → Z.carrier) (j₂ : B.carrier → Z.carrier)
    (u : S.surface.carrier × ℝ) : Z.carrier :=
  if u.2 ≤ 0 then j₁ (q (X.homeo u.1, -u.2)) else j₂ (q (X.homeo u.1, u.2))

/-- The cylinder of both halves. -/
def doubleSlab (S : ParametrizedSurface) : Set (S.surface.carrier × ℝ) :=
  univ ×ˢ Icc (-1) 1

/-- The line of a circle which stays lies over its disc. -/
theorem keepLine_eq_doublePoint (j : T.index) (p : ℂ × ℝ) :
    keepLine X G q j₁ j₂ j p = doublePoint X q j₁ j₂ (S.disc (G.keep j) p.1, p.2) :=
  rfl

variable (hg : IsGluing (BordismB.reverse B) B Z j₁ j₂) (hq : IsHandleMap G X Y B q (1 / 4))

include hg hq

/-- The upper half. -/
theorem IsHandleMap.doublePoint_of_nonneg (x : S.surface.carrier) {t : ℝ} (ht : 0 ≤ t) :
    doublePoint X q j₁ j₂ (x, t) = j₂ (q (X.homeo x, t)) := by
  rcases ht.lt_or_eq with h | rfl
  · exact if_neg (not_le.2 h)
  · rw [doublePoint, if_pos le_rfl, neg_zero, hq.bottom]
    exact apply_inEnd_eq hg _

omit hg hq in
/-- The lower half. -/
theorem doublePoint_of_nonpos (x : S.surface.carrier) {t : ℝ} (ht : t ≤ 0) :
    doublePoint X q j₁ j₂ (x, t) = j₁ (q (X.homeo x, -t)) :=
  if_pos ht

/-- The map is continuous on the cylinder. -/
theorem IsHandleMap.continuousOn_doublePoint :
    ContinuousOn (doublePoint X q j₁ j₂) (doubleSlab S) := by
  have hm : ∀ s : ℝ → ℝ, Continuous s →
      ContinuousOn (fun u : S.surface.carrier × ℝ => q (X.homeo u.1, s u.2))
        {u | s u.2 ∈ Icc (0 : ℝ) 1} := fun s hs =>
    hq.continuousOn.comp ((X.homeo.continuous.comp continuous_fst).prodMk
      (hs.comp continuous_snd)).continuousOn fun u hu => ⟨trivial, hu⟩
  have h₁ : ContinuousOn (doublePoint X q j₁ j₂)
      (univ ×ˢ Icc (-1) 0 : Set (S.surface.carrier × ℝ)) := by
    refine (hg.continuous_left.comp_continuousOn ((hm Neg.neg continuous_neg).mono ?_)).congr
      fun u hu => doublePoint_of_nonpos (X := X) (q := q) u.1 hu.2.2
    exact fun u hu => ⟨neg_nonneg.2 hu.2.2, by linarith [hu.2.1]⟩
  have h₂ : ContinuousOn (doublePoint X q j₁ j₂)
      (univ ×ˢ Icc 0 1 : Set (S.surface.carrier × ℝ)) := by
    refine (hg.continuous_right.comp_continuousOn ((hm id continuous_id).mono ?_)).congr
      fun u hu => hq.doublePoint_of_nonneg hg u.1 hu.2.1
    exact fun u hu => hu.2
  exact (h₁.union_of_isClosed h₂ (isClosed_univ.prod isClosed_Icc)
    (isClosed_univ.prod isClosed_Icc)).mono (by rw [doubleSlab, ← prod_union, Icc_union_Icc_eq_Icc
      (by norm_num) (by norm_num)])

/-- The map is onto. -/
theorem IsHandleMap.surjOn_doublePoint : SurjOn (doublePoint X q j₁ j₂) (doubleSlab S) univ := by
  intro w _
  rcases (hg.range_union.symm ▸ mem_univ w : w ∈ range j₁ ∪ range j₂) with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · obtain ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩ := hq.surjOn (mem_univ v)
    refine ⟨(X.homeo.symm x, -t), ⟨trivial, by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    rw [doublePoint_of_nonpos _ (by linarith [ht.1]), neg_neg, X.homeo.apply_symm_apply]
  · obtain ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩ := hq.surjOn (mem_univ v)
    refine ⟨(X.homeo.symm x, t), ⟨trivial, by linarith [ht.1], ht.2⟩, ?_⟩
    rw [hq.doublePoint_of_nonneg hg _ ht.1, X.homeo.apply_symm_apply]

/-- **Only the corresponding points of the caps at one end are identified.** -/
theorem IsHandleMap.doublePoint_eq_iff {u u' : S.surface.carrier × ℝ} (hu : u ∈ doubleSlab S)
    (hu' : u' ∈ doubleSlab S) :
    doublePoint X q j₁ j₂ u = doublePoint X q j₁ j₂ u' ↔ u = u' ∨ u'.2 = u.2 ∧ |u.2| = 1 ∧
      ∃ z ∈ closedBall (0 : ℂ) 1, (u.1 = S.disc a z ∧ u'.1 = S.disc b (seamReflection z)) ∨
        (u'.1 = S.disc a z ∧ u.1 = S.disc b (seamReflection z)) := by
  obtain ⟨x, t⟩ := u
  obtain ⟨x', t'⟩ := u'
  obtain ⟨-, ht⟩ := hu
  obtain ⟨-, ht'⟩ := hu'
  have hcap : ∀ y y' : S.surface.carrier,
      (CapPair X a b (X.homeo y) (X.homeo y') ∨ CapPair X a b (X.homeo y') (X.homeo y)) ↔
      ∃ z ∈ closedBall (0 : ℂ) 1, (y = S.disc a z ∧ y' = S.disc b (seamReflection z)) ∨
        (y' = S.disc a z ∧ y = S.disc b (seamReflection z)) := fun y y' => by
    constructor
    · rintro (⟨z, hz, e, e'⟩ | ⟨z, hz, e, e'⟩)
      exacts [⟨z, hz, Or.inl ⟨X.homeo.injective e, X.homeo.injective e'⟩⟩,
        ⟨z, hz, Or.inr ⟨X.homeo.injective e, X.homeo.injective e'⟩⟩]
    · rintro ⟨z, hz, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      exacts [Or.inl ⟨z, hz, rfl, rfl⟩, Or.inr ⟨z, hz, rfl, rfl⟩]
  have half : ∀ {s s' : ℝ}, s ∈ Icc (0 : ℝ) 1 → s' ∈ Icc (0 : ℝ) 1 → (s = s' → t = t') →
      (t = t' → s = s') → (s = 1 → |t| = 1) → (t = t' → |t| = 1 → s = 1) →
      (q (X.homeo x, s) = q (X.homeo x', s') ↔ (x, t) = (x', t') ∨ t' = t ∧ |t| = 1 ∧
        ∃ z ∈ closedBall (0 : ℂ) 1, (x = S.disc a z ∧ x' = S.disc b (seamReflection z)) ∨
          (x' = S.disc a z ∧ x = S.disc b (seamReflection z))) := by
    intro s s' hs hs' e₁ e₂ e₃ e₄
    rw [hq.eq_iff _ ⟨trivial, hs⟩ _ ⟨trivial, hs'⟩]
    constructor
    · rintro (e | ⟨h1, h1', h⟩)
      · obtain ⟨ex, es⟩ := Prod.ext_iff.1 e
        exact Or.inl (Prod.ext (X.homeo.injective ex) (e₁ es))
      · change s = 1 at h1
        change s' = 1 at h1'
        exact Or.inr ⟨(e₁ (h1.trans h1'.symm)).symm, e₃ h1, (hcap x x').1 h⟩
    · rintro (e | ⟨h1, h2, h⟩)
      · obtain ⟨rfl, et⟩ := Prod.ext_iff.1 e
        exact Or.inl (Prod.ext rfl (e₂ et))
      · exact Or.inr ⟨e₄ h1.symm h2, (e₂ h1.symm).symm.trans (e₄ h1.symm h2), (hcap x x').2 h⟩
  have mixed : ∀ {y y' : S.surface.carrier} {s s' : ℝ}, -1 ≤ s → s ≤ 0 → 0 < s' → s' ≤ 1 →
      doublePoint X q j₁ j₂ (y, s) ≠ doublePoint X q j₁ j₂ (y', s') := by
    intro y y' s s' _ hs0 hs0' hs1' e
    rw [doublePoint_of_nonpos _ hs0, hq.doublePoint_of_nonneg hg _ hs0'.le] at e
    obtain ⟨w, -, hw⟩ := (hg.eq_iff _ _).1 e
    exact hq.notMem_range_inEnd (p := (X.homeo y', s')) ⟨hs0', hs1'⟩ ⟨w, hw.symm⟩
  rcases le_or_gt t 0 with h0 | h0 <;> rcases le_or_gt t' 0 with h0' | h0'
  · rw [doublePoint_of_nonpos _ h0, doublePoint_of_nonpos _ h0']
    refine Iff.trans hg.injective_left.eq_iff ?_
    exact half ⟨neg_nonneg.2 h0, by linarith [ht.1]⟩ ⟨neg_nonneg.2 h0', by linarith [ht'.1]⟩
      neg_inj.1 (congrArg Neg.neg) (fun e => by rw [← abs_neg, e, abs_one])
      fun _ e => by rwa [abs_of_nonpos h0] at e
  · refine ⟨fun e => absurd e (mixed ht.1 h0 h0' ht'.2), ?_⟩
    rintro (e | ⟨e, -⟩)
    · exact absurd (Prod.ext_iff.1 e).2 (ne_of_lt (h0.trans_lt h0'))
    · exact absurd (show t' = t from e) (ne_of_gt (h0.trans_lt h0'))
  · refine ⟨fun e => absurd e.symm (mixed ht'.1 h0' h0 ht.2), ?_⟩
    rintro (e | ⟨e, -⟩)
    · exact absurd (Prod.ext_iff.1 e).2 (ne_of_gt (h0'.trans_lt h0))
    · exact absurd (show t' = t from e) (ne_of_lt (h0'.trans_lt h0))
  · rw [hq.doublePoint_of_nonneg hg _ h0.le, hq.doublePoint_of_nonneg hg _ h0'.le,
      hg.injective_right.eq_iff]
    exact half ⟨h0.le, ht.2⟩ ⟨h0'.le, ht'.2⟩ id id (fun e => by rw [e, abs_one])
      fun _ e => by rwa [abs_of_pos h0] at e

/-- The loop lies over the centres of the glued caps. -/
theorem IsHandleMap.exists_doublePoint_eq_loopLine (z : ℂ) (h : ℝ) :
    ∃ s ∈ Icc (-1 : ℝ) 1,
      loopLine X a b q j₁ j₂ (z, h) = doublePoint X q j₁ j₂ (S.disc a z, s) ∨
        loopLine X a b q j₁ j₂ (z, h) =
          doublePoint X q j₁ j₂ (S.disc b (seamReflection z), s) := by
  obtain ⟨n, u, hu, rfl⟩ : ∃ (n : ℤ) (u : ℝ), u ∈ Ico (0 : ℝ) 4 ∧ h = u + n * 4 :=
    ⟨toIcoDiv (zero_lt_four (α := ℝ)) 0 h, toIcoMod (zero_lt_four (α := ℝ)) 0 h,
      by simpa using toIcoMod_mem_Ico (zero_lt_four (α := ℝ)) 0 h,
      by rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]⟩
  rw [loopLine_add_period]
  rcases le_or_gt u 2 with h2 | h2
  · rw [loopLine_of_mem_second z ⟨hu.1, h2⟩, arcMap]
    split_ifs with h1
    · exact ⟨u, ⟨by linarith [hu.1], h1⟩, Or.inl (hq.doublePoint_of_nonneg hg _ hu.1).symm⟩
    · exact ⟨2 - u, ⟨by linarith, by linarith [not_le.1 h1]⟩,
        Or.inr (hq.doublePoint_of_nonneg hg _ (by linarith)).symm⟩
  · rw [hq.loopLine_of_mem_first hg z ⟨h2.le, hu.2.le⟩]
    by_cases h1 : 4 - u ≤ 1
    · have e : arcMap X a b q (z, 4 - u) = q (X.disc a z, 4 - u) := if_pos h1
      refine ⟨u - 4, ⟨by linarith, by linarith [hu.2]⟩, Or.inl ((congrArg j₁ e).trans ?_)⟩
      rw [doublePoint_of_nonpos _ (by linarith [hu.2]), neg_sub]
      rfl
    · have e : arcMap X a b q (z, 4 - u) = q (X.disc b (seamReflection z), 2 - (4 - u)) :=
        if_neg h1
      refine ⟨2 - u, ⟨by linarith [not_le.1 h1], by linarith⟩,
        Or.inr ((congrArg j₁ e).trans ?_)⟩
      rw [doublePoint_of_nonpos _ (by linarith)]
      show j₁ (q (X.disc b (seamReflection z), 2 - (4 - u))) = j₁ (q (X.disc b _, -(2 - u)))
      rw [show (2 : ℝ) - (4 - u) = -(2 - u) by ring]

/-- Every point over a centre of a glued cap is on the loop. -/
theorem IsHandleMap.doublePoint_center_mem {i : S.index} (hi : i = a ∨ i = b) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    doublePoint X q j₁ j₂ (S.disc i 0, t) ∈ Canon.coreCircle (loopTube X a b q j₁ j₂) := by
  have hb : ∀ u : ℝ, 1 ≤ u → u ≤ 2 → q (X.disc b 0, 2 - u) = arcMap X a b q (0, u) := by
    intro u hu1 hu2
    have h0 : seamReflection (0 : ℂ) = 0 := by simp [seamReflection]
    rcases hu1.lt_or_eq with h | rfl
    · simp [arcMap, not_le.2 h, h0]
    · simp only [arcMap, le_refl, if_true]
      rw [show (2 : ℝ) - 1 = 1 by norm_num]
      refine (hq.eq_iff (X.disc b 0, 1) ⟨trivial, zero_le_one, le_rfl⟩ (X.disc a 0, 1)
        ⟨trivial, zero_le_one, le_rfl⟩).2 (Or.inr ⟨rfl, rfl, Or.inr ?_⟩)
      exact ⟨0, mem_closedBall_self zero_le_one, rfl, by rw [h0]⟩
  rw [coreCircle_loopTube]
  rcases le_or_gt t 0 with h0 | h0
  · rw [doublePoint_of_nonpos _ h0]
    rcases hi with rfl | rfl
    · refine ⟨4 + t, ?_⟩
      show loopLine X i b q j₁ j₂ (0, 4 + t) = _
      rw [hq.loopLine_of_mem_first hg 0 ⟨by linarith [ht.1], by linarith⟩]
      have e : arcMap X i b q (0, 4 - (4 + t)) = q (X.disc i 0, -t) := by
        rw [arcMap, if_pos (by linarith [ht.1] : (4 : ℝ) - (4 + t) ≤ 1),
          show (4 : ℝ) - (4 + t) = -t by ring]
      exact congrArg j₁ e
    · refine ⟨2 - t, ?_⟩
      show loopLine X a i q j₁ j₂ (0, 2 - t) = _
      rw [hq.loopLine_of_mem_first hg 0 ⟨by linarith, by linarith [ht.1]⟩]
      have e := hb (2 + t) (by linarith [ht.1]) (by linarith)
      rw [show (2 : ℝ) - (2 + t) = -t by ring, show (2 : ℝ) + t = 4 - (2 - t) by ring] at e
      exact congrArg j₁ e.symm
  · rw [hq.doublePoint_of_nonneg hg _ h0.le]
    rcases hi with rfl | rfl
    · refine ⟨t, ?_⟩
      show loopLine X i b q j₁ j₂ (0, t) = _
      rw [loopLine_of_mem_second 0 ⟨h0.le, by linarith [ht.2]⟩, arcMap, if_pos ht.2]
      rfl
    · refine ⟨2 - t, ?_⟩
      show loopLine X a i q j₁ j₂ (0, 2 - t) = _
      rw [loopLine_of_mem_second 0 ⟨by linarith [ht.2], by linarith⟩,
        ← hb _ (by linarith [ht.2]) (by linarith)]
      show j₂ (q (X.disc i 0, 2 - (2 - t))) = j₂ (q (X.disc i 0, t))
      rw [show (2 : ℝ) - (2 - t) = t by ring]

/-- **Exactly the points over the centres are on the loop.** -/
theorem IsHandleMap.doublePoint_mem_core_iff {u : S.surface.carrier × ℝ} (hu : u ∈ doubleSlab S) :
    doublePoint X q j₁ j₂ u ∈ Canon.coreCircle (loopTube X a b q j₁ j₂) ↔
      u.1 = S.disc a 0 ∨ u.1 = S.disc b 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [coreCircle_loopTube] at h
    obtain ⟨v, hv⟩ := h
    obtain ⟨s, hs, e⟩ := hq.exists_doublePoint_eq_loopLine hg 0 v
    simp only at hv
    rw [hv] at e
    have h0 : seamReflection (0 : ℂ) = 0 := by simp [seamReflection]
    rw [h0] at e
    have hz : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
    have key : ∀ i, i = a ∨ i = b →
        doublePoint X q j₁ j₂ u = doublePoint X q j₁ j₂ (S.disc i 0, s) →
        u.1 = S.disc a 0 ∨ u.1 = S.disc b 0 := by
      intro i hi e
      rcases (hq.doublePoint_eq_iff hg hu (u' := (S.disc i 0, s)) ⟨trivial, hs⟩).1 e with
        e | ⟨-, -, z, hz', ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩⟩
      · rw [show u.1 = S.disc i 0 from (Prod.ext_iff.1 e).1]
        rcases hi with rfl | rfl
        exacts [Or.inl rfl, Or.inr rfl]
      · obtain ⟨-, hz0⟩ := disc_eq_disc_imp hz (by simpa [norm_seamReflection] using hz') e₂
        have hzz : z = 0 := norm_eq_zero.1 (by rw [← norm_seamReflection, ← hz0, norm_zero])
        exact Or.inl (hzz ▸ e₁)
      · obtain ⟨-, hz0⟩ := disc_eq_disc_imp hz hz' e₁
        rw [← hz0, h0] at e₂
        exact Or.inr e₂
    exact e.elim (key a (Or.inl rfl)) (key b (Or.inr rfl))
  · obtain ⟨x, t⟩ := u
    rcases h with h | h <;> (change x = _ at h; subst h)
    exacts [hq.doublePoint_center_mem hg (Or.inl rfl) hu.2,
      hq.doublePoint_center_mem hg (Or.inr rfl) hu.2]

omit hg hq in
variable (G) in
/-- The fold on the space of the two halves, to be used off the loop. -/
def unloop (X : SmoothModel S) {Y : SmoothModel T} {B : BordismB X.surface Y.surface}
    {Z : BordismB Y.surface Y.surface} (q : X.surface.carrier × ℝ → B.carrier)
    (j₁ : (BordismB.reverse B).carrier → Z.carrier) (j₂ : B.carrier → Z.carrier)
    (D : S.index → ℂ → S.surface.carrier) (w : Z.carrier) : T.surface.carrier × ℝ :=
  haveI : Nonempty (S.surface.carrier × ℝ) := ⟨(S.disc a 0, 0)⟩
  pushed G D (invFunOn (doublePoint X q j₁ j₂) (offAxes S a b) w)

/-- The points off the axes are those of the cylinder off the loop. -/
theorem IsHandleMap.mem_offAxes_iff {u : S.surface.carrier × ℝ} :
    u ∈ offAxes S a b ↔ u ∈ doubleSlab S ∧
      doublePoint X q j₁ j₂ u ∉ Canon.coreCircle (loopTube X a b q j₁ j₂) := by
  constructor
  · rintro ⟨ha, hb, ht⟩
    have hu : u ∈ doubleSlab S := ⟨trivial, abs_le.1 ht⟩
    exact ⟨hu, fun h => ((hq.doublePoint_mem_core_iff hg hu).1 h).elim ha hb⟩
  · rintro ⟨hu, h⟩
    exact ⟨fun e => h ((hq.doublePoint_mem_core_iff hg hu).2 (Or.inl e)),
      fun e => h ((hq.doublePoint_mem_core_iff hg hu).2 (Or.inr e)), abs_le.2 hu.2⟩

variable {D : S.index → ℂ → S.surface.carrier}
  (hD : ∀ i, Topology.IsOpenEmbedding (D i))
  (hDe : ∀ i, EqOn (D i) (S.disc i) (closedBall 0 1))
  (hDd : Pairwise fun i j => Disjoint (range (D i)) (range (D j)))

include hD hDe hDd

/-- The fold on the space of the two halves is the fold of the cylinder. -/
theorem IsHandleMap.unloop_doublePoint {u : S.surface.carrier × ℝ} (hu : u ∈ offAxes S a b) :
    unloop G X q j₁ j₂ D (doublePoint X q j₁ j₂ u) = pushed G D u := by
  have : Nonempty (S.surface.carrier × ℝ) := ⟨(S.disc a 0, 0)⟩
  have hmem : invFunOn (doublePoint X q j₁ j₂) (offAxes S a b) (doublePoint X q j₁ j₂ u) ∈
      offAxes S a b := invFunOn_mem ⟨u, hu, rfl⟩
  refine (pushed_eq_iff hD hDe hDd G.ne hmem hu).2 ?_
  exact (hq.doublePoint_eq_iff hg ((hq.mem_offAxes_iff hg).1 hmem).1
    ((hq.mem_offAxes_iff hg).1 hu).1).1 (invFunOn_eq ⟨u, hu, rfl⟩)

omit hD hDe hDd in
/-- Every point off the loop comes from off the axes. -/
theorem IsHandleMap.exists_offAxes {w : Z.carrier}
    (hw : w ∉ Canon.coreCircle (loopTube X a b q j₁ j₂)) :
    ∃ u ∈ offAxes S a b, doublePoint X q j₁ j₂ u = w := by
  obtain ⟨u, hu, rfl⟩ := hq.surjOn_doublePoint hg (mem_univ w)
  exact ⟨u, (hq.mem_offAxes_iff hg).2 ⟨hu, hw⟩, rfl⟩

/-- Off the loop the fold is injective. -/
theorem IsHandleMap.injOn_unloop :
    InjOn (unloop G X q j₁ j₂ D) (Canon.coreCircle (loopTube X a b q j₁ j₂))ᶜ := by
  intro w hw w' hw' e
  obtain ⟨u, hu, rfl⟩ := hq.exists_offAxes hg hw
  obtain ⟨u', hu', rfl⟩ := hq.exists_offAxes hg hw'
  rw [hq.unloop_doublePoint hg hD hDe hDd hu, hq.unloop_doublePoint hg hD hDe hDd hu'] at e
  exact (hq.doublePoint_eq_iff hg ((hq.mem_offAxes_iff hg).1 hu).1
    ((hq.mem_offAxes_iff hg).1 hu').1).2 ((pushed_eq_iff hD hDe hDd G.ne hu hu').1 e)

/-- Off the loop the fold misses the seam at height `0`. -/
theorem IsHandleMap.unloop_ne_seam {w : Z.carrier}
    (hw : w ∉ Canon.coreCircle (loopTube X a b q j₁ j₂)) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    unloop G X q j₁ j₂ D w ≠ (cappedMap G (S.disc a z), 0) := by
  obtain ⟨u, hu, rfl⟩ := hq.exists_offAxes hg hw
  rw [hq.unloop_doublePoint hg hD hDe hDd hu]
  exact pushed_ne_seam hD hDe hDd G.ne hu hz

/-- Off the loop the fold reaches everything but the seam at height `0`. -/
theorem IsHandleMap.exists_unloop_eq (y : T.surface.carrier) {H : ℝ} (hH : |H| ≤ 1)
    (hne : H = 0 → y ∉ cappedMap G '' (S.disc a '' sphere 0 1)) :
    ∃ w ∉ Canon.coreCircle (loopTube X a b q j₁ j₂), unloop G X q j₁ j₂ D w = (y, H) := by
  obtain ⟨u, hu, e⟩ := exists_pushed_eq hD hDe hDd G.ne y hH hne
  exact ⟨_, ((hq.mem_offAxes_iff hg).1 hu).2, (hq.unloop_doublePoint hg hD hDe hDd hu).trans e⟩

/-- Off the loop the heights stay between `-1` and `1`. -/
theorem IsHandleMap.abs_unloop_snd_le {w : Z.carrier}
    (hw : w ∉ Canon.coreCircle (loopTube X a b q j₁ j₂)) :
    |(unloop G X q j₁ j₂ D w).2| ≤ 1 := by
  obtain ⟨u, hu, rfl⟩ := hq.exists_offAxes hg hw
  rw [hq.unloop_doublePoint hg hD hDe hDd hu]
  exact (foldDouble_mem hD hDe hDd G.ne hu).2

/-- **Off the loop the fold is continuous.** -/
theorem IsHandleMap.continuousAt_unloop {w : Z.carrier}
    (hw : w ∉ Canon.coreCircle (loopTube X a b q j₁ j₂)) :
    ContinuousAt (unloop G X q j₁ j₂ D) w := by
  have hC : IsClosed (Canon.coreCircle (loopTube X a b q j₁ j₂)) := by
    refine (isCompact_range ((hq.isLocalDiffeomorph_loopTube hg).contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed
  intro O hO
  rw [mem_map]
  set K := doubleSlab S
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  -- the points of the cylinder which miss `O`
  have key : ∀ u ∈ K, doublePoint X q j₁ j₂ u = w →
      ∃ V, IsOpen V ∧ u ∈ V ∧ ∀ v ∈ V ∩ offAxes S a b, pushed G D v ∈ O := by
    intro u hu e
    have hu' : u ∈ offAxes S a b := (hq.mem_offAxes_iff hg).2 ⟨hu, e ▸ hw⟩
    have hc := continuousWithinAt_pushed (G := G) hD hDe hDd G.ne hu'
    have he : pushed G D u = unloop G X q j₁ j₂ D w := by
      rw [← e, hq.unloop_doublePoint hg hD hDe hDd hu']
    obtain ⟨V, hV, huV, hsub⟩ := mem_nhdsWithin.1 (hc (he ▸ hO))
    exact ⟨V, hV, huV, fun v hv => hsub hv⟩
  choose! V hV huV hVO using key
  set U : Set (S.surface.carrier × ℝ) := ⋃ u ∈ {u ∈ K | doublePoint X q j₁ j₂ u = w}, V u
  have hU : IsOpen U := isOpen_biUnion fun u hu => hV u hu.1 hu.2
  have hbad : IsCompact (K \ U) := hK.diff hU
  have himg : IsClosed (doublePoint X q j₁ j₂ '' (K \ U)) :=
    (hbad.image_of_continuousOn ((hq.continuousOn_doublePoint hg).mono sdiff_subset)).isClosed
  refine mem_of_superset ((himg.isOpen_compl.inter hC.isOpen_compl).mem_nhds ⟨?_, hw⟩) ?_
  · rintro ⟨u, ⟨hu, huU⟩, e⟩
    exact huU (mem_iUnion₂.2 ⟨u, ⟨hu, e⟩, huV u hu e⟩)
  · rintro v ⟨hv, hvC⟩
    obtain ⟨u, hu, rfl⟩ := hq.exists_offAxes hg hvC
    have huK : u ∈ K := ((hq.mem_offAxes_iff hg).1 hu).1
    obtain ⟨u₀, hu₀, huV₀⟩ := mem_iUnion₂.1 (not_not.1 fun h => hv ⟨u, ⟨huK, h⟩, rfl⟩)
    show unloop G X q j₁ j₂ D _ ∈ O
    rw [hq.unloop_doublePoint hg hD hDe hDd hu]
    exact hVO u₀ hu₀.1 hu₀.2 u ⟨huV₀, hu⟩

/-- **Near the loop the folded points are near the seam at height `0`.** -/
theorem IsHandleMap.eventually_unloop_loopLine_mem {θ : ℂ} (hθ : θ ∈ sphere (0 : ℂ) 1)
    {O : Set (T.surface.carrier × ℝ)} (hO : O ∈ 𝓝 (cappedMap G (S.disc a θ), (0 : ℝ))) :
    ∀ᶠ v in 𝓝 (θ, (0 : ℝ)), 0 < v.2 → ‖v.1‖ = 1 → ∀ h : ℝ,
      unloop G X q j₁ j₂ D (loopLine X a b q j₁ j₂ (v.2 • v.1, h)) ∈ O := by
  filter_upwards [eventually_pushed_mem (G := G) hD hDe hDd G.ne hθ hO,
    (continuous_snd.tendsto (θ, (0 : ℝ))).eventually (Iio_mem_nhds (show (0 : ℝ) < 1 from one_pos))]
    with v hv hv1 hs hn h
  have hm : v.2 • v.1 ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos hs]
    exact hv1
  have h0 : v.2 • v.1 ≠ 0 := smul_ne_zero hs.ne' (norm_ne_zero_iff.1 (by rw [hn]; norm_num))
  have hm' : seamReflection (v.2 • v.1) ∈ ball (0 : ℂ) 1 := by
    simpa [norm_seamReflection] using hm
  have hmem : ∀ i, i = a ∨ i = b → ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → ∀ s ∈ Icc (-1 : ℝ) 1,
      ((S.disc i z, s) : S.surface.carrier × ℝ) ∈ offAxes S a b := by
    intro i hi z hz hz0 s hs
    have hne : ∀ k, k = a ∨ k = b → S.disc i z ≠ S.disc k 0 := fun k _ e =>
      hz0 (disc_eq_disc_imp (ball_subset_closedBall hz) (mem_closedBall_self zero_le_one) e).2
    exact ⟨hne a (Or.inl rfl), hne b (Or.inr rfl), abs_le.2 hs⟩
  obtain ⟨s, hs', e | e⟩ := hq.exists_doublePoint_eq_loopLine hg (v.2 • v.1) h
  · rw [e, hq.unloop_doublePoint hg hD hDe hDd (hmem a (Or.inl rfl) _ hm h0 s hs'),
      ← hDe a (ball_subset_closedBall hm)]
    exact (hv hs hn s hs').1
  · have h0' : seamReflection (v.2 • v.1) ≠ 0 := by simpa [seamReflection] using h0
    rw [e, hq.unloop_doublePoint hg hD hDe hDd (hmem b (Or.inr rfl) _ hm' h0' s hs'),
      ← hDe b (ball_subset_closedBall hm')]
    exact (hv hs hn s hs').2

end BordismPresentation.ModularFunctor

end
