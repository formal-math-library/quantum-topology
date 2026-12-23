import Canon.Skein.Module.Relation
import Canon.Skein.HonestTriple


noncomputable section

open Set

namespace RelationEuclideanExample

open Canon.Skein.HonestPort

def widen (t : unitInterval) : Canon.Skein.TrackInterval :=
  ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.1, t.2.2]⟩

theorem continuous_widen : Continuous widen :=
  Continuous.subtype_mk (by fun_prop) _

theorem widen_injective : Function.Injective widen := by
  intro s t h
  have h' := congrArg Subtype.val h
  simp only [widen] at h'
  exact Subtype.ext (by linarith)

variable {M : Type*} [TopologicalSpace M] {bdry : Set M}

def ofInteriorTame (L : Canon.Skein.FramedLink M bdry) (h : L.InteriorTame) : FramedLink M where
  ι := Fin L.n
  toFun k := ⟨fun p => h.choose (k, p.1, widen p.2.1, widen p.2.2),
    h.choose.continuous.comp (continuous_const.prodMk (continuous_fst.prodMk
      ((continuous_widen.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_widen.comp (continuous_snd.comp continuous_snd)))))⟩
  injective := by
    rintro ⟨k, θ, s, u⟩ ⟨k', θ', s', u'⟩ hh
    have e := h.choose_spec.1.injective hh
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, h1, h2⟩ := e
    rw [widen_injective h1, widen_injective h2]

theorem ribbonMap_ofInteriorTame (L : Canon.Skein.FramedLink M bdry) (h : L.InteriorTame)
    (x : Fin L.n × Circle × unitInterval) : (ofInteriorTame L h).ribbonMap x = L.toFun x := by
  obtain ⟨k, θ, s⟩ := x
  rw [← h.choose_spec.2 k θ s]
  refine congrArg h.choose (Prod.ext rfl (Prod.ext rfl (Prod.ext (Subtype.ext ?_) ?_)))
  · change 2 * ((1 + 2 * (s : ℝ)) / 4) - 1 = (s : ℝ) - 1 / 2
    ring
  · exact Subtype.ext (by change 2 * (1 / 2 : ℝ) - 1 = 0; norm_num)

theorem ribbon_ofInteriorTame (L : Canon.Skein.FramedLink M bdry) (h : L.InteriorTame) :
    (ofInteriorTame L h).ribbon = L.ribbon := by
  ext y
  constructor
  · rintro ⟨k, θ, s, rfl⟩
    exact ⟨(k, θ, s), (ribbonMap_ofInteriorTame L h (k, θ, s)).symm⟩
  · rintro ⟨⟨k, θ, s⟩, rfl⟩
    exact ⟨k, θ, s, ribbonMap_ofInteriorTame L h (k, θ, s)⟩

theorem ofStandardBall_surjective : Function.Surjective SkeinCube.ofStandardBall := by
  intro p
  exact ⟨(⟨p.1.1, p.2.1.1, p.2.2.1⟩, ⟨p.1.2.1, p.2.1.2.1, p.2.2.2.1⟩,
    ⟨p.1.2.2, p.2.1.2.2, p.2.2.2.2⟩), rfl⟩

variable {β : C(Canon.Skein.StandardBall, M)} {β₀ : C(SkeinCube, M)}

theorem image_preimage_ofStandardBall (hβ : ∀ q, β q = β₀ (SkeinCube.ofStandardBall q))
    (S : Set SkeinCube) : β '' (SkeinCube.ofStandardBall ⁻¹' S) = β₀ '' S := by
  have e : ⇑β = β₀ ∘ SkeinCube.ofStandardBall := funext hβ
  rw [e, image_comp, image_preimage_eq S ofStandardBall_surjective]

theorem range_eq_of_factor (hβ : ∀ q, β q = β₀ (SkeinCube.ofStandardBall q)) :
    range β = range β₀ := by
  have e : ⇑β = β₀ ∘ SkeinCube.ofStandardBall := funext hβ
  rw [e, range_comp, ofStandardBall_surjective.range_eq, image_univ]

theorem fibreClause_ofInteriorTame (L : Canon.Skein.FramedLink M bdry) (h : L.InteriorTame)
    (hβ : ∀ q, β q = β₀ (SkeinCube.ofStandardBall q)) {S₁ E₁ E₁' S₂ E₂ E₂' : Set SkeinCube}
    (hc : L.FibreClause β (SkeinCube.ofStandardBall ⁻¹' S₁) (SkeinCube.ofStandardBall ⁻¹' E₁)
      (SkeinCube.ofStandardBall ⁻¹' E₁') (SkeinCube.ofStandardBall ⁻¹' S₂)
      (SkeinCube.ofStandardBall ⁻¹' E₂) (SkeinCube.ofStandardBall ⁻¹' E₂')) :
    Kauffman.FibreClause (ofInteriorTame L h).ribbonMap (ofInteriorTame L h).bands β₀
      S₁ E₁ E₁' S₂ E₂ E₂' := by
  have hρ : (ofInteriorTame L h).ribbonMap = ⇑L.toFun :=
    funext (ribbonMap_ofInteriorTame L h)
  obtain ⟨i₁, i₂, a₁, ℓ₁, a₂, ℓ₂, h1, h2, h3, h4, hd, hpre, hb₁, hb₂⟩ := hc
  simp only [Canon.Skein.FramedLink.BandOnto, image_preimage_ofStandardBall hβ] at hb₁ hb₂
  rw [range_eq_of_factor hβ] at hpre
  rw [hρ]
  exact ⟨_, ⟨i₁, a₁, ℓ₁, h1, h2, rfl⟩, _, ⟨i₂, a₂, ℓ₂, h3, h4, rfl⟩, hd, hpre, hb₁, hb₂⟩

def crossingLink : FramedLink R3 := ofInteriorTame LxFull Canon.Skein.It64.LxFull_interiorTame

def aSmoothedLink : FramedLink R3 := ofInteriorTame La Canon.Skein.It64.La_interiorTame

def bSmoothedLink : FramedLink R3 := ofInteriorTame Lb Canon.Skein.It64.Lb_interiorTame

theorem euclideanChart_mem_orientedCharts :
    euclideanChart ∈ SkeinCube.orientedCharts stdOrientation :=
  isOrientedBallChart_β


section Members

def seriesRelationElement : HahnModule ℕ ℂ (FramedLinkClass R3 →₀ ℂ) :=
  HahnModule.of ℂ (HahnSeries.single (0 : ℕ) (Finsupp.single (Quot.mk _ crossingLink) 1)) +
    (Kauffman.seriesT : HahnSeries ℕ ℂ) •
      HahnModule.of ℂ (HahnSeries.single (0 : ℕ) (Finsupp.single (Quot.mk _ aSmoothedLink) 1)) +
    ((Kauffman.seriesT⁻¹ : (HahnSeries ℕ ℂ)ˣ) : HahnSeries ℕ ℂ) •
      HahnModule.of ℂ (HahnSeries.single (0 : ℕ) (Finsupp.single (Quot.mk _ bSmoothedLink) 1))

end Members

theorem isPreconnected_ribbon_iff {L L' : FramedLink M} (h : L.Isotopic L') :
    IsPreconnected L.ribbon ↔ IsPreconnected L'.ribbon := by
  obtain ⟨φ, ⟨F⟩, hφ⟩ := h
  obtain ⟨e, he⟩ := F.prop 1
  have he' : ⇑e = ⇑φ := by
    rw [he]
    funext x
    exact F.toHomotopy.apply_one x
  rw [← hφ, ← he']
  constructor
  · exact fun hc => hc.image _ e.continuous.continuousOn
  · intro hc
    have hc' := hc.image _ e.symm.continuous.continuousOn
    rwa [← image_comp, e.symm_comp_self, image_id] at hc'

theorem mk_ne_of_isPreconnected {L L' : FramedLink M} (hL : IsPreconnected L.ribbon)
    (hL' : ¬ IsPreconnected L'.ribbon) : (Quot.mk _ L : FramedLinkClass M) ≠ Quot.mk _ L' := by
  intro e
  have h := congrArg (Quot.lift (fun L : FramedLink M => IsPreconnected L.ribbon)
    (fun _ _ h => propext (isPreconnected_ribbon_iff h))) e
  exact hL' (cast h hL)

theorem isPreconnected_crossingLink : IsPreconnected crossingLink.ribbon := by
  have : PreconnectedSpace (Fin LxFull.n × Circle × unitInterval) :=
    (inferInstance : PreconnectedSpace (Fin 1 × Circle × unitInterval))
  rw [crossingLink, ribbon_ofInteriorTame]
  exact isPreconnected_range LxFull.toFun.continuous

theorem isPreconnected_aSmoothedLink : IsPreconnected aSmoothedLink.ribbon := by
  have : PreconnectedSpace (Fin La.n × Circle × unitInterval) :=
    (inferInstance : PreconnectedSpace (Fin 1 × Circle × unitInterval))
  rw [aSmoothedLink, ribbon_ofInteriorTame]
  exact isPreconnected_range La.toFun.continuous

theorem not_isPreconnected_bSmoothedLink : ¬ IsPreconnected bSmoothedLink.ribbon := by
  rw [bSmoothedLink, ribbon_ofInteriorTame]
  intro hc
  have hi := hc.image (fun p : R3 => p.2.1) (by fun_prop)
  have h0 : ((fun p : R3 => p.2.1) '' Lb.ribbon) (-5 / 8) :=
    ⟨Lb.toFun ((0 : Fin 2), (1 : Circle), (0 : unitInterval)), ⟨_, rfl⟩, by
      refine (Lb_apply_snd (0 : Fin 2) _ _).trans ?_
      rw [lev_zero]
      norm_num⟩
  have h1 : ((fun p : R3 => p.2.1) '' Lb.ribbon) (3 / 8) :=
    ⟨Lb.toFun ((1 : Fin 2), (1 : Circle), (0 : unitInterval)), ⟨_, rfl⟩, by
      refine (Lb_apply_snd (1 : Fin 2) _ _).trans ?_
      rw [lev_one]
      norm_num⟩
  have hmem : (0 : ℝ) ∈ Icc (-5 / 8 : ℝ) (3 / 8) := by constructor <;> norm_num
  obtain ⟨p, ⟨⟨i, w, t⟩, rfl⟩, hp⟩ := hi.Icc_subset h0 h1 hmem
  replace hp : lev i + (t : ℝ) / 4 = 0 := (Lb_apply_snd i w t).symm.trans hp
  have ht := t.2.1
  have ht' := t.2.2
  have key : lev i = -5 / 8 ∨ lev i = 3 / 8 := by
    unfold lev
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases key with e | e <;> rw [e] at hp <;> linarith

theorem classes_ne_bSmoothedLink :
    (Quot.mk _ crossingLink : FramedLinkClass R3) ≠ Quot.mk _ bSmoothedLink ∧
      (Quot.mk _ aSmoothedLink : FramedLinkClass R3) ≠ Quot.mk _ bSmoothedLink :=
  ⟨mk_ne_of_isPreconnected isPreconnected_crossingLink not_isPreconnected_bSmoothedLink,
    mk_ne_of_isPreconnected isPreconnected_aSmoothedLink not_isPreconnected_bSmoothedLink⟩

theorem coeff_zero_smul_const {V : Type*} [AddCommMonoid V] [Module ℂ V] (r : HahnSeries ℕ ℂ)
    (v : V) : ((HahnModule.of ℂ).symm (r • HahnModule.of ℂ (HahnSeries.single (0 : ℕ) v))).coeff 0 =
      r.coeff 0 • v := by
  classical
  rw [HahnModule.coeff_smul, Finset.sum_eq_single ((0 : ℕ), (0 : ℕ))]
  · simp
  · rintro ⟨i, j⟩ hb hne
    rw [Finset.mem_vaddAntidiagonal] at hb
    obtain ⟨-, -, h⟩ := hb
    change i + j = 0 at h
    exact absurd (by simp only [Prod.mk.injEq]; omega) hne
  · intro h0
    by_cases hr : r.coeff 0 = 0
    · simp [hr]
    by_cases hv : v = 0
    · simp [hv]
    refine absurd ?_ h0
    rw [Finset.mem_vaddAntidiagonal]
    exact ⟨hr, by simpa using hv, rfl⟩

theorem seriesT_coeff_zero :
    (Kauffman.seriesT : HahnSeries ℕ ℂ).coeff 0 = 1 ∧
      ((Kauffman.seriesT⁻¹ : (HahnSeries ℕ ℂ)ˣ) : HahnSeries ℕ ℂ).coeff 0 = 1 := by
  constructor
  · change (HahnSeries.toPowerSeries.symm
      (PowerSeries.rescale (1 / 4 : ℂ) (PowerSeries.exp ℂ))).coeff 0 = 1
    simp [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  · change (HahnSeries.toPowerSeries.symm
      (PowerSeries.rescale (-1 / 4 : ℂ) (PowerSeries.exp ℂ))).coeff 0 = 1
    simp [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]

theorem seriesRelationElement_coeff_zero_bSmoothedLink :
    ((HahnModule.of ℂ).symm seriesRelationElement).coeff 0 (Quot.mk _ bSmoothedLink) = 1 := by
  obtain ⟨h1, h2⟩ := classes_ne_bSmoothedLink
  have hadd : ∀ x y : HahnModule ℕ ℂ (FramedLinkClass R3 →₀ ℂ),
      (HahnModule.of ℂ).symm (x + y) = (HahnModule.of ℂ).symm x + (HahnModule.of ℂ).symm y :=
    fun _ _ => rfl
  rw [seriesRelationElement, hadd, hadd]
  simp only [HahnSeries.coeff_add, Finsupp.coe_add, Pi.add_apply]
  rw [coeff_zero_smul_const, coeff_zero_smul_const, seriesT_coeff_zero.1,
    seriesT_coeff_zero.2]
  simp [h1, h2]

theorem seriesRelationElement_ne_zero : seriesRelationElement ≠ 0 := by
  intro h
  have h' := seriesRelationElement_coeff_zero_bSmoothedLink
  rw [h] at h'
  simp at h'

end RelationEuclideanExample
