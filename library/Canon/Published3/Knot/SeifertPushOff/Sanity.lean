import Canon.Published3.Knot.SeifertPushOff
import Canon.Lemmas.FundamentalGroup.Abelianization
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FundamentalGroup.NullhomotopicMap
import Canon.Lemmas.Knot.SeifertForm
import Canon.Lemmas.Knot.SeifertMatrixAnnulus
import Canon.Lemmas.Links3.Knot.StandardSeifertSurfaces
import Canon.Lemmas.Surface.TypeCompact

/-!
# Tests for the push-off homomorphisms of a Seifert surface

* Every number close to zero is a push-off length of an oriented Seifert surface, except zero; a
  part of a push-off length is one.
* The flat disc of the round unknot is pushed to the height `ε`.
* The homomorphism sends the class of a closed curve to the class of the pushed curve, and it does
  not depend on `ε`, up to a change of the base point.
* Linking a closed curve of the surface with the image of the homomorphism gives the Seifert form.
* For the flat annulus the homomorphism is zero; for the band with one full twist it is not.
-/

namespace Published3.SeifertPushOffSanity

open Knot
open scoped Manifold ContDiff Topology

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {ε : ℝ}

/-! ### Push-off lengths -/

/-- A part of a push-off length is a push-off length. -/
theorem isPushOffLength_mul (hε : IsPushOffLength F ν ε) {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    IsPushOffLength F ν (s * ε) := by
  intro r hr x hx
  rw [← mul_assoc]
  exact hε (r * s) ⟨mul_pos hr.1 hs.1, mul_le_one₀ hr.2 hs.1.le hs.2⟩ x hx

/-- Zero is no push-off length of a surface with a point. -/
theorem not_isPushOffLength_zero (hF : F.Nonempty) : ¬ IsPushOffLength F ν 0 := by
  obtain ⟨x, hx⟩ := hF
  intro h
  simpa [hx] using h 1 ⟨one_pos, le_rfl⟩ x hx

/-- Every other number close to zero is a push-off length of an oriented Seifert surface. -/
theorem eventually_isPushOffLength (hF : IsSeifertMatrix.IsOrientedSurface L F ν) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), IsPushOffLength F ν ε := by
  obtain ⟨⟨g, hg⟩, hint, hedge, hν, hunit, ho⟩ := hF
  have hc : CompactSpace F := hg.compactSpace
  have hF' := isCompact_iff_compactSpace.2 hc
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_add_notMem_of_cone hF' hint hedge
    hν.continuous.continuousOn (fun γ w hγ hw => (ho γ w hγ hw).1) one_pos
  obtain ⟨δ', hδ', h'⟩ := exists_pos_forall_add_notMem_of_cone hF' hint hedge
    (ν := fun x => -ν x) hν.continuous.neg.continuousOn
    (fun γ w hγ hw => by rw [inner_neg_left, (ho γ w hγ hw).1, neg_zero]) one_pos
  have hm : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), |ε| < min δ δ' := by
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    exact (continuous_abs.tendsto' 0 0 abs_zero).eventually (gt_mem_nhds (lt_min hδ hδ'))
  filter_upwards [hm, self_mem_nhdsWithin] with ε hlt hne s hs x hx
  have hne' : s * ε ≠ 0 := mul_ne_zero hs.1.ne' hne
  have hn : ‖(s * ε) • ν x‖ = |s * ε| := by rw [norm_smul, hunit x hx, mul_one, Real.norm_eq_abs]
  have hle : |s * ε| < min δ δ' := by
    rw [abs_mul, abs_of_pos hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg ε) hs.2).trans_lt hlt
  have h0 : (s * ε) • ν x ≠ 0 := by
    rw [← norm_ne_zero_iff, hn]
    exact abs_ne_zero.2 hne'
  rcases lt_or_gt_of_ne hne' with hneg | hpos
  · refine h' x hx _ h0 (hn ▸ hle.trans_le (min_le_right _ _)) ?_
    rw [hn, inner_neg_left, inner_smul_right, real_inner_self_eq_norm_sq, hunit x hx,
      abs_of_neg hneg]
    simp
  · refine h x hx _ h0 (hn ▸ hle.trans_le (min_le_left _ _)) ?_
    rw [hn, inner_smul_right, real_inner_self_eq_norm_sq, hunit x hx, abs_of_pos hpos]
    simp

/-! ### The map and the class of a curve -/

/-- The flat disc of the round unknot, with the upward normal, is pushed by one to height one. -/
theorem seifertPushOff_planeDisc :
    ∃ (hF : IsSeifertMatrix.IsOrientedSurface unknot planeDisc fun _ => EuclideanSpace.single 2 1)
      (hε : IsPushOffLength planeDisc (fun _ => EuclideanSpace.single 2 1) 1),
      ∀ x : planeDisc,
        (seifertPushOff hF hε x : EuclideanSpace ℝ (Fin 3)) = !₂[x.1 0, x.1 1, 1] := by
  refine ⟨StandardSeifertSurfaces.isOrientedSurface_planeDisc, fun s hs x hx h => ?_, fun x => ?_⟩
  · have h2 := h.1
    simp [hx.1] at h2
    exact hs.1.ne' h2
  · ext i
    fin_cases i
    · simp [seifertPushOff]
    · simp [seifertPushOff]
    · simp [seifertPushOff, x.2.1]

/-- The class of a closed curve goes to the class of the pushed curve. -/
theorem seifertPushOffHom_of (hF : IsSeifertMatrix.IsOrientedSurface L F ν)
    (hε : IsPushOffLength F ν ε) {x : F} {g : FundamentalGroup F x} {c : C(Circle, F)}
    (hg : FundamentalGroup.RepresentsLoop g c) :
    ∃ g', FundamentalGroup.RepresentsLoop g' ((seifertPushOff hF hε).comp c) ∧
      seifertPushOffHom hF hε x (Additive.ofMul (Abelianization.of g)) =
        Additive.ofMul (Abelianization.of g') := by
  obtain ⟨q, hq⟩ := hg
  refine ⟨FundamentalGroup.map (seifertPushOff hF hε) x g,
    ⟨q.map (seifertPushOff hF hε).continuous, ?_⟩, rfl⟩
  have h1 := FundamentalGroup.map_fundamentalGroupMulEquivOfPath (seifertPushOff hF hε) q g
  rw [hq] at h1
  exact h1.symm

/-- A length between two push-off lengths of the same sign is one. -/
private theorem add_smul_notMem {ε' : ℝ} (hε : IsPushOffLength F ν ε)
    (hε' : IsPushOffLength F ν ε') (h : 0 < ε * ε') {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ F) : x + ((1 - t) * ε + t * ε') • ν x ∉ F := by
  have key : ∀ a b r : ℝ, 0 < a * b → a * b ≤ a * a → r ∈ Set.Icc (0 : ℝ) 1 →
      (1 - r) + r * (b / a) ∈ Set.Ioc (0 : ℝ) 1 ∧
        ((1 - r) + r * (b / a)) * a = (1 - r) * a + r * b := by
    intro a b r hab hle hr
    have ha : a ≠ 0 := fun h0 => by simp [h0] at hab
    have haa : 0 < a * a := mul_self_pos.2 ha
    have e : b / a = a * b / (a * a) := by field_simp
    have h1 : 0 < b / a := e ▸ div_pos hab haa
    have h2 : b / a ≤ 1 := e ▸ (div_le_one haa).2 hle
    refine ⟨⟨?_, ?_⟩, by field_simp⟩
    · rcases hr.1.eq_or_lt with h0 | h0
      · simp [← h0]
      · nlinarith [mul_pos h0 h1, hr.2]
    · nlinarith [hr.1]
  rcases le_total (ε * ε') (ε * ε) with hle | hle
  · obtain ⟨hs, e⟩ := key ε ε' t h hle ht
    rw [← e]
    exact hε _ hs x hx
  · have hle' : ε' * ε ≤ ε' * ε' := by
      by_contra hlt
      nlinarith [mul_pos h h]
    obtain ⟨hs, e⟩ := key ε' ε (1 - t) (by linarith) hle' ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩
    rw [show (1 - t) * ε + t * ε' = (1 - (1 - t)) * ε' + (1 - t) * ε by ring, ← e]
    exact hε' _ hs x hx

/-- Two push-off lengths of the same sign give the same homomorphism, up to a change of the base
point of the complement. -/
theorem seifertPushOffHom_eq (hF : IsSeifertMatrix.IsOrientedSurface L F ν) {ε' : ℝ}
    (hε : IsPushOffLength F ν ε) (hε' : IsPushOffLength F ν ε') (h : 0 < ε * ε') (x : F) :
    ∃ p : Path (seifertPushOff hF hε x) (seifertPushOff hF hε' x),
      seifertPushOffHom hF hε' x =
        (FundamentalGroup.fundamentalGroupMulEquivOfPath
          p).abelianizationCongr.toMonoidHom.toAdditive.comp (seifertPushOffHom hF hε x) := by
  have hν : Continuous ν := hF.2.2.2.1.continuous
  let H : (seifertPushOff hF hε).Homotopy (seifertPushOff hF hε') :=
    { toFun := fun p => ⟨p.2 + ((1 - p.1.1) * ε + p.1.1 * ε') • ν p.2,
        add_smul_notMem hε hε' h p.1.2 p.2.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun x => Subtype.ext (by simp [seifertPushOff])
      map_one_left := fun x => Subtype.ext (by simp [seifertPushOff]) }
  refine ⟨H.evalAt x, AddMonoidHom.ext fun a => ?_⟩
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Additive.toMul a)
  obtain rfl : Additive.ofMul (Abelianization.of g) = a := hg
  exact congrArg (fun g => Additive.ofMul (Abelianization.of g))
    (FundamentalGroup.map_eq_mulEquivOfPath_evalAt H x g)

/-! ### The Seifert form -/

/-- The linking number with a closed curve of `F` is a homomorphism on the first homology of the
complement of `F`. -/
private theorem exists_linking (y : ↥Fᶜ) {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ContDiff ℝ 1 K)
    (hp : Function.Periodic K (2 * Real.pi)) (hKF : ∀ t, K t ∈ F) :
    ∃ Λ : Additive (Abelianization (FundamentalGroup ↥Fᶜ y)) →+ ℤ,
      ∀ (g : FundamentalGroup ↥Fᶜ y) (c : C(Circle, ↥Fᶜ)), FundamentalGroup.RepresentsLoop g c →
        ContDiff ℝ 1 (fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) →
          Λ (Additive.ofMul (Abelianization.of g)) =
            curveLinkingNumber K fun t => c (Circle.exp t) := by
  let i : C(↥Fᶜ, ↥(Set.range K)ᶜ) :=
    ⟨fun z => ⟨z, fun ⟨t, ht⟩ => z.2 (ht ▸ hKF t)⟩, by fun_prop⟩
  refine ⟨(Abelianization.lift
    ((linkingHom hK hp (i y)).comp (FundamentalGroup.map i y))).toAdditiveLeft, ?_⟩
  rintro g c ⟨q, hq⟩ hc
  have h1 := FundamentalGroup.map_fundamentalGroupMulEquivOfPath i q g
  rw [hq] at h1
  have h2 := linkingHom_mulEquivOfPath hK hp (q.map i.continuous) (FundamentalGroup.map i y g)
  rw [← h1] at h2
  have h3 := toAdd_linkingHom_mul hK hp hc
    (fun u t h => (c (Circle.exp t)).2 (h ▸ hKF u))
    ((FundamentalGroup.circleLoop c).map i.continuous) (fun s => rfl)
  refine (Link.curveLinkingNumber_eq_of_linkingIntegral_eq ?_).symm
  rw [← h3, mul_comm]
  exact congrArg (fun z : Multiplicative ℤ => 4 * Real.pi * ((Multiplicative.toAdd z : ℤ) : ℝ)) h2

/-- **The Seifert form.**  Let `a` be a smooth closed curve of the surface.  The linking number with
`a` is a homomorphism on the first homology of the complement; on the image of the class of a smooth
closed curve `b` of the surface its value is the linking number of `a` with the pushed curve, the
value of the Seifert form. -/
theorem exists_linking_seifertPushOffHom (hF : IsSeifertMatrix.IsOrientedSurface L F ν)
    (hε : IsPushOffLength F ν ε) (x : F) {a : C(Circle, F)}
    (ha : ContDiff ℝ ∞ fun t : ℝ => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) :
    ∃ Λ : Additive (Abelianization (FundamentalGroup ↥Fᶜ (seifertPushOff hF hε x))) →+ ℤ,
      (∀ g (c : C(Circle, ↥Fᶜ)), FundamentalGroup.RepresentsLoop g c →
        ContDiff ℝ ∞ (fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) →
          Λ (Additive.ofMul (Abelianization.of g)) =
            curveLinkingNumber (fun t => a (Circle.exp t)) fun t => c (Circle.exp t)) ∧
      ∀ g (b : C(Circle, F)), FundamentalGroup.RepresentsLoop g b →
        ContDiff ℝ ∞ (fun t : ℝ => (b (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) →
          Λ (seifertPushOffHom hF hε x (Additive.ofMul (Abelianization.of g))) =
            curveLinkingNumber (fun t => a (Circle.exp t))
              (IsSeifertMatrix.pushOff ν ε fun t => b (Circle.exp t)) := by
  obtain ⟨Λ, hΛ⟩ := exists_linking (seifertPushOff hF hε x) (ha.of_le (by simp))
    (fun t => by simp only [Circle.periodic_exp t]) (fun t => (a (Circle.exp t)).2)
  refine ⟨Λ, fun g c hg hc => hΛ g c hg (hc.of_le (by simp)), fun g b hg hb => ?_⟩
  obtain ⟨g', hg', e⟩ := seifertPushOffHom_of hF hε hg
  have hb' : ContDiff ℝ ∞ (IsSeifertMatrix.pushOff ν ε
      fun t => (b (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) :=
    hb.add ((hF.2.2.2.1.comp hb).const_smul ε)
  rw [e]
  refine (hΛ g' _ hg' ?_).trans ?_
  · exact hb'.of_le (by simp)
  · rfl

/-- The two sides of the surface give the Seifert form and its transpose. -/
theorem eventually_curveLinkingNumber_seifertPushOff (hF : IsSeifertMatrix.IsOrientedSurface L F ν)
    {a b : C(Circle, F)}
    (ha : ContDiff ℝ ∞ fun t : ℝ => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (hb : ContDiff ℝ ∞ fun t : ℝ => (b (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (hε : IsPushOffLength F ν ε) (hε' : IsPushOffLength F ν (-ε)),
      curveLinkingNumber (fun t => a (Circle.exp t))
          (fun t => seifertPushOff hF hε' (b (Circle.exp t))) =
        curveLinkingNumber (fun t => b (Circle.exp t))
          fun t => seifertPushOff hF hε (a (Circle.exp t)) := by
  have hper : ∀ c : C(Circle, F), Function.Periodic
      (fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) (2 * Real.pi) :=
    fun c t => by simp only [Circle.periodic_exp t]
  have hε := eventually_isPushOffLength hF
  obtain ⟨⟨g, hg⟩, hint, hedge, hν, hunit, ho⟩ := id hF
  have hc : CompactSpace F := hg.compactSpace
  obtain ⟨ε₀, hε₀, hcol⟩ := exists_pos_forall_sub_smul_ne_add_smul (isCompact_iff_compactSpace.2 hc)
    hint hedge hν.continuous.continuousOn hunit fun γ w hγ hw => (ho γ w hγ hw).1
  have hneg : Filter.Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with ε h; exact neg_ne_zero.2 (ne_of_gt h))
  filter_upwards [Ioo_mem_nhdsGT hε₀, hε.filter_mono (nhdsWithin_mono _ fun ε h => ne_of_gt h),
    hneg.eventually hε] with ε hI h1 h2
  refine ⟨h1, h2, ?_⟩
  have hne := hcol ε hI.1 hI.2
  have key := linkingIntegral_add_smul_eq_sub_smul hν hne hb ha (hper b) (hper a)
    (fun t => (b (Circle.exp t)).2) fun t => (a (Circle.exp t)).2
  have hs := linkingIntegral_symm ((hb.sub ((hν.comp hb).const_smul ε)).of_le (by simp))
    (ha.of_le (by simp)) fun s t h => by
      simpa using hne 1 ⟨zero_le_one, le_rfl⟩ _ (b (Circle.exp s)).2 _ (a (Circle.exp t)).2
        (by simpa using h)
  simp only [curveLinkingNumber]
  congr 2
  refine Eq.trans (congrArg _ (funext fun t => ?_)) (key.trans hs).symm
  simp [seifertPushOff, sub_eq_add_neg]

/-! ### Two bands -/

/-- For the flat annulus with the upward normal the homomorphism is zero: the pushed annulus lies in
a parallel plane. -/
theorem seifertPushOffHom_planeAnnulus
    (hF : IsSeifertMatrix.IsOrientedSurface annulusLink planeAnnulus fun _ =>
      EuclideanSpace.single 2 1)
    (hε : IsPushOffLength planeAnnulus (fun _ => EuclideanSpace.single 2 1) ε) (x : planeAnnulus) :
    seifertPushOffHom hF hε x = 0 := by
  have h0 : ε ≠ 0 := fun h => not_isPushOffLength_zero ⟨x, x.2⟩ (h ▸ hε)
  have hnull : (seifertPushOff hF hε).Nullhomotopic := by
    refine ⟨⟨EuclideanSpace.single 2 ε, fun h => h0 (by simpa using h.1)⟩, ⟨?_⟩⟩
    exact
      { toFun := fun p =>
          ⟨(1 - p.1.1) • (p.2 : EuclideanSpace ℝ (Fin 3)) + EuclideanSpace.single 2 ε,
            fun h => h0 (by simpa [p.2.2.1] using h.1)⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun y => Subtype.ext (by ext i; fin_cases i <;> simp [seifertPushOff])
        map_one_left := fun y => Subtype.ext (by simp) }
  refine AddMonoidHom.ext fun a => ?_
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Additive.toMul a)
  obtain rfl : Additive.ofMul (Abelianization.of g) = a := hg
  exact congrArg (fun g => Additive.ofMul (Abelianization.of g))
    (FundamentalGroup.map_eq_one_of_nullhomotopic _ hnull x g)

/-- For the band with one full twist it is not zero: the core of the band links the pushed core. -/
theorem seifertPushOffHom_twistedBand :
    ∃ (hF : IsSeifertMatrix.IsOrientedSurface bandLink twistedBand bandNormal) (ε : ℝ)
      (hε : IsPushOffLength twistedBand bandNormal ε), ∀ x, seifertPushOffHom hF hε x ≠ 0 := by
  have hF := StandardSeifertSurfaces.isOrientedSurface_twistedBand
  obtain ⟨ε, hε, hI⟩ := (((eventually_isPushOffLength hF).filter_mono (nhdsWithin_mono _
    fun ε (h : ε ∈ Set.Ioi 0) => ne_of_gt h)).and (Ioc_mem_nhdsGT one_pos)).exists
  refine ⟨hF, ε, hε, fun x h => ?_⟩
  obtain ⟨g, hg, -⟩ := exists_representsLoop_bandCore x 0
  have e : (fun t : ℝ => (bandCore (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) = unknotCurve :=
    funext bandCore_exp
  have hs : ContDiff ℝ ∞ fun t : ℝ => (bandCore (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) :=
    e ▸ contDiff_unknotCurve
  obtain ⟨Λ, -, hΛ⟩ := exists_linking_seifertPushOffHom hF hε x hs
  have h1 := hΛ g bandCore hg hs
  rw [h, AddMonoidHom.zero_apply, map_zero, e] at h1
  have h2 := h1.trans (curveLinkingNumber_unknotCurve_bandNormal hI.1 hI.2)
  norm_num at h2

end Published3.SeifertPushOffSanity
