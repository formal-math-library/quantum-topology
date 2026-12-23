import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossRibbons
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Published2.TorusRibbon
import Canon.Surface.TorusCurve.Sanity

/-!
# Tests for the annuli in the once-punctured torus

* An annulus runs along a `(p, q)` curve exactly when its core lifts to a curve of the plane that
  advances by `(p, q)` or `(-p, -q)` in one turn. The pair is determined up to sign.
* For coprime `p` and `q` this says that the core is a simple closed curve of slope `p / q`.
* The annulus about the circle with the constant second coordinate `-1` runs along a `(1, 0)` curve.
-/

namespace Published2.TorusRibbonTests

open Set TorusRibbon
open scoped Manifold

variable {τ : ℝ × ℝ → Surface.puncturedTorus} {p q : ℤ}

/-- The core of an embedded annulus as a loop. -/
private theorem exists_core (h : Skein.IsBandFamily ((𝓡 1).prod (𝓡 1)) fun _ : Fin 1 => τ) :
    ∃ γ : C(Circle, Circle × Circle), ∀ s : ℝ, γ (Circle.exp (2 * Real.pi * s)) = τ (s, 0) := by
  have hc : Continuous fun t : ℝ => (τ (t / (2 * Real.pi), 0) : Circle × Circle) :=
    continuous_subtype_val.comp ((h.1 0).continuous.comp (by fun_prop))
  have hq : Topology.IsQuotientMap (Circle.exp : ℝ → Circle) :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.isQuotientMap
      Circle.exp.continuous Circle.exp_surjective
  have hf : Function.FactorsThrough
      (⟨_, hc⟩ : C(ℝ, Circle × Circle)) (Circle.exp : ℝ → Circle) := by
    intro a b hab
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 hab
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have h1 := h.apply_add_int 0 (b / (2 * Real.pi)) 0 m
    simp only [ContinuousMap.coe_mk]
    rw [add_div, mul_div_cancel_right₀ _ hpi, h1]
  refine ⟨hq.lift _ hf, fun s => ?_⟩
  have h1 := congrArg (fun k : C(ℝ, Circle × Circle) => k (2 * Real.pi * s)) (hq.lift_comp _ hf)
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk] at h1
  rw [mul_div_cancel_left₀ _ (by positivity)] at h1
  exact h1

private theorem homotopic_torusCurve_iff {γ : C(Circle, Circle × Circle)} :
    γ.Homotopic (torusCurve p q) ↔ Torus.loopClass γ = ![p, q] := by
  constructor
  · intro h
    rw [Torus.loopClass_eq_of_homotopic h, Surface.loopClass_torusCurve]
  · intro h
    have h1 : (ContinuousMap.fst.comp γ).Homotopic (ContinuousMap.fst.comp (torusCurve p q)) :=
      Circle.homotopic_of_degree_eq ((congrFun h 0).trans
        (congrFun (Surface.loopClass_torusCurve p q) 0).symm)
    have h2 : (ContinuousMap.snd.comp γ).Homotopic (ContinuousMap.snd.comp (torusCurve p q)) :=
      Circle.homotopic_of_degree_eq ((congrFun h 1).trans
        (congrFun (Surface.loopClass_torusCurve p q) 1).symm)
    exact h1.prodMk h2

private theorem isAnnulus_iff_loopClass {γ : C(Circle, Circle × Circle)}
    (hγ : ∀ s : ℝ, γ (Circle.exp (2 * Real.pi * s)) = τ (s, 0)) :
    IsAnnulus τ p q ↔ Skein.IsBandFamily ((𝓡 1).prod (𝓡 1)) (fun _ : Fin 1 => τ) ∧
      (Torus.loopClass γ = ![p, q] ∨ Torus.loopClass γ = ![-p, -q]) := by
  rw [IsAnnulus]
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨γ, hγ, by
    rwa [homotopic_torusCurve_iff, homotopic_torusCurve_iff]⟩⟩
  rintro ⟨δ, hδ, h⟩
  obtain rfl : δ = γ := by
    ext1 z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    have h1 : 2 * Real.pi * (t / (2 * Real.pi)) = t := mul_div_cancel₀ _ (by positivity)
    rw [← h1, hδ, hγ]
  rwa [homotopic_torusCurve_iff, homotopic_torusCurve_iff] at h

/-- The pair `(p, q)` is determined up to sign. -/
theorem isAnnulus_unique {p' q' : ℤ} (h : IsAnnulus τ p q) :
    IsAnnulus τ p' q' ↔ p' = p ∧ q' = q ∨ p' = -p ∧ q' = -q := by
  obtain ⟨γ, hγ⟩ := exists_core h.1
  rw [isAnnulus_iff_loopClass hγ] at h ⊢
  rcases h with ⟨h, e | e⟩ <;> simp [h, e, funext_iff, Fin.forall_fin_succ] <;> omega

/-- An annulus runs along a `(p, q)` curve exactly when its core lifts to a curve of the plane that
advances by `(p, q)` or by `(-p, -q)` in one turn. -/
theorem isAnnulus_iff_exists_lift :
    IsAnnulus τ p q ↔ Skein.IsBandFamily ((𝓡 1).prod (𝓡 1)) (fun _ : Fin 1 => τ) ∧
      ∃ x y : ℝ → ℝ, Continuous x ∧ Continuous y ∧
        (∀ s, (τ (s, 0) : Circle × Circle) =
          (Circle.exp (2 * Real.pi * x s), Circle.exp (2 * Real.pi * y s))) ∧
        ((∀ s, x (s + 1) = x s + p ∧ y (s + 1) = y s + q) ∨
          ∀ s, x (s + 1) = x s - p ∧ y (s + 1) = y s - q) := by
  refine ⟨fun h => ⟨h.1, ?_⟩, fun ⟨hb, x, y, hx, hy, h, hxy⟩ => ?_⟩
  · obtain ⟨γ, hγ⟩ := exists_core h.1
    rw [isAnnulus_iff_loopClass hγ] at h
    obtain ⟨F, hF⟩ := Circle.exists_lift (ContinuousMap.fst.comp γ)
    obtain ⟨G, hG⟩ := Circle.exists_lift (ContinuousMap.snd.comp γ)
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    refine ⟨fun s => F (2 * Real.pi * s) / (2 * Real.pi), fun s => G (2 * Real.pi * s) / (2 * Real.pi),
      by fun_prop, by fun_prop, fun s => ?_, ?_⟩
    · rw [mul_div_cancel₀ _ hpi, mul_div_cancel₀ _ hpi, hF, hG, ← hγ]
      rfl
    · have h1 : ∀ s, F (2 * Real.pi * (s + 1)) / (2 * Real.pi) =
          F (2 * Real.pi * s) / (2 * Real.pi) + Torus.loopClass γ 0 := fun s => by
        rw [mul_add, mul_one, Circle.lift_add_two_pi F.continuous hF, add_div,
          mul_div_cancel_right₀ _ hpi]
        rfl
      have h2 : ∀ s, G (2 * Real.pi * (s + 1)) / (2 * Real.pi) =
          G (2 * Real.pi * s) / (2 * Real.pi) + Torus.loopClass γ 1 := fun s => by
        rw [mul_add, mul_one, Circle.lift_add_two_pi G.continuous hG, add_div,
          mul_div_cancel_right₀ _ hpi]
        rfl
      rcases h.2 with e | e
      · exact Or.inl fun s => ⟨by simp [h1, e], by simp [h2, e]⟩
      · exact Or.inr fun s => ⟨by simp [h1, e, sub_eq_add_neg], by simp [h2, e, sub_eq_add_neg]⟩
  · obtain ⟨γ, hγ⟩ := exists_core hb
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have hF : ∀ t, Circle.exp (2 * Real.pi * x (t / (2 * Real.pi))) =
        ContinuousMap.fst.comp γ (Circle.exp t) := fun t => by
      have h1 := congrArg Prod.fst (h (t / (2 * Real.pi)))
      rw [← hγ, mul_div_cancel₀ _ hpi] at h1
      exact h1.symm
    have hG : ∀ t, Circle.exp (2 * Real.pi * y (t / (2 * Real.pi))) =
        ContinuousMap.snd.comp γ (Circle.exp t) := fun t => by
      have h1 := congrArg Prod.snd (h (t / (2 * Real.pi)))
      rw [← hγ, mul_div_cancel₀ _ hpi] at h1
      exact h1.symm
    have hdeg : ∀ a b : ℤ, (∀ s, x (s + 1) = x s + a ∧ y (s + 1) = y s + b) →
        Torus.loopClass γ = ![a, b] := fun a b hab => by
      have h1 := Circle.degree_eq_of_lift (d := a) (t := 0)
        (F := fun t => 2 * Real.pi * x (t / (2 * Real.pi))) (by fun_prop) hF
        (by rw [zero_add, div_self hpi, zero_div, ← zero_add (1 : ℝ), (hab 0).1]; ring)
      have h2 := Circle.degree_eq_of_lift (d := b) (t := 0)
        (F := fun t => 2 * Real.pi * y (t / (2 * Real.pi))) (by fun_prop) hG
        (by rw [zero_add, div_self hpi, zero_div, ← zero_add (1 : ℝ), (hab 0).2]; ring)
      rw [Torus.loopClass, h1, h2]
    rw [isAnnulus_iff_loopClass hγ]
    refine ⟨hb, hxy.imp (hdeg p q) fun h1 => hdeg (-p) (-q) fun s => ?_⟩
    rw [(h1 s).1, (h1 s).2]
    push_cast
    exact ⟨sub_eq_add_neg _ _, sub_eq_add_neg _ _⟩

/-- For coprime `p` and `q` the annuli along a `(p, q)` curve are those whose core is a simple
closed curve of slope `p / q` on the torus. -/
theorem isAnnulus_iff_hasTorusSlope (hpq : IsCoprime p q) :
    IsAnnulus τ p q ↔ Skein.IsBandFamily ((𝓡 1).prod (𝓡 1)) (fun _ : Fin 1 => τ) ∧
      Surface.HasTorusSlope (range fun s : ℝ => (τ (s, 0) : Circle × Circle))
        (Slope.ofPair p q) := by
  by_cases hb : Skein.IsBandFamily ((𝓡 1).prod (𝓡 1)) fun _ : Fin 1 => τ
  swap
  · exact ⟨fun h => absurd h.1 hb, fun h => absurd h.1 hb⟩
  obtain ⟨γ, hγ⟩ := exists_core hb
  have hexp : ∀ z : Circle, ∃ s : ℝ, Circle.exp (2 * Real.pi * s) = z := fun z => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact ⟨t / (2 * Real.pi), by rw [mul_div_cancel₀ _ (by positivity)]⟩
  have hr : range γ = range fun s : ℝ => (τ (s, 0) : Circle × Circle) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨s, rfl⟩ := hexp z
      exact ⟨s, (hγ s).symm⟩
    · rintro ⟨s, rfl⟩
      exact ⟨_, hγ s⟩
  have he : Topology.IsEmbedding γ := by
    refine (γ.continuous.isClosedEmbedding fun z w h => ?_).isEmbedding
    obtain ⟨s, rfl⟩ := hexp z
    obtain ⟨s', rfl⟩ := hexp w
    rw [hγ, hγ] at h
    obtain ⟨-, -, k, rfl⟩ := hb.2.2.2.1 0 0 s 0 s' 0 (by simp) (by simp) (Subtype.ext h)
    exact Circle.exp_eq_exp.2 ⟨-k, by push_cast; ring⟩
  have hH : ∀ (δ : C(Circle, Circle × Circle)) (a b : ℤ),
      Surface.torusLoopHomology δ = a • Surface.torusLoopHomology (torusCurve 1 0) +
        b • Surface.torusLoopHomology (torusCurve 0 1) ↔ Torus.loopClass δ = ![a, b] := by
    intro δ a b
    rw [← Surface.torusLoopHomology_torusCurve, Surface.torusLoopHomology_eq δ]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := Surface.eq_of_torusLoopHomology_torusCurve_eq h
      ext k
      fin_cases k
      exacts [h1, h2]
    · intro h
      rw [h]
      rfl
  have hH' : ∀ (δ : C(Circle, Circle × Circle)) (a b : ℤ),
      Surface.torusLoopHomology δ = -(a • Surface.torusLoopHomology (torusCurve 1 0) +
        b • Surface.torusLoopHomology (torusCurve 0 1)) ↔ Torus.loopClass δ = ![-a, -b] := by
    intro δ a b
    rw [← hH, ← Surface.torusLoopHomology_torusCurve a b, ← Surface.torusLoopHomology_neg,
      Surface.torusLoopHomology_torusCurve]
  rw [isAnnulus_iff_loopClass hγ]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · refine ⟨⟨γ, he, hr⟩, p, q, hpq, rfl, fun δ hδ hδr => ?_⟩
    rw [hH, hH']
    rcases Torus.loopClass_eq_or_eq_neg_of_range_eq he hδ (hr.trans hδr.symm) with e | e <;>
      rcases h with h | h <;> simp [e, h]
  · obtain ⟨-, a, b, hab, hs, h⟩ := h
    have h1 := h γ he hr
    rw [hH, hH'] at h1
    rcases (Slope.ofPair_eq_ofPair_iff_of_isCoprime a b p q hab hpq).1 hs with ⟨rfl, rfl⟩ | ⟨h2, h3⟩
    · exact h1
    · subst h2 h3
      rw [neg_neg, neg_neg] at h1
      exact h1.symm

/-- The annulus of the points whose second coordinate is near `-1` runs along a `(1, 0)` curve, and
not along a `(0, 1)` curve. -/
theorem isAnnulus_one_zero :
    IsAnnulus (fun x => Skein.Punctured.proj (Skein.KCF.armBand (1 / 8) id x)) 1 0 ∧
      ¬ IsAnnulus (fun x => Skein.Punctured.proj (Skein.KCF.armBand (1 / 8) id x)) 0 1 := by
  have h : IsAnnulus (fun x => Skein.Punctured.proj (Skein.KCF.armBand (1 / 8) id x)) 1 0 := by
    have h0 : Skein.StripSurgery.clamp 0 = 0 := Skein.StripSurgery.clamp_of_abs_le (by norm_num)
    refine isAnnulus_iff_exists_lift.2 ⟨(Skein.KCF.isFlatRibbon_armBand (κ := 1 / 8) (S := id)
      (m := 1) (by norm_num) (by norm_num [abs_of_pos]) (by norm_num) contDiff_id (fun _ => rfl)
      (by simp) (by simp) (by simp)).1, id, fun _ => 1 / 2, continuous_id, continuous_const,
      fun s => ?_, Or.inl fun s => by simp⟩
    rw [Skein.Punctured.coe_proj_of_notMem
      (Skein.KCF.armBand_notMem_lattice (by norm_num [abs_of_pos]) _ _)]
    simp [Skein.KCF.armBand, h0, Skein.Punctured.pexp, SmoothCover.torus]
  refine ⟨h, fun h' => ?_⟩
  rw [isAnnulus_unique h] at h'
  omega

end Published2.TorusRibbonTests
