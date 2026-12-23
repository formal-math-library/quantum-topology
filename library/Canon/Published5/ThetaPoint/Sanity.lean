/-
Tests for the intersection points of the surgery triangle.
-/
import Canon.Published5.ThetaPoint
import Canon.HeegaardFloer.AbsoluteGrading
import Canon.Lemmas.FurtherTheory.TwoHandle.Components
import Canon.Lemmas.FloerTheory.GradingAgreement.DualSpan
import Canon.Lemmas.FloerAnalysis.Triangle.TorusTripleCurves
import Canon.Lemmas.FloerAnalysis.Triangle.TwoCircles
import Canon.Lemmas.Published5.WaveTranslates
import Canon.Models.FloerAnalysis.SineBigonGrading

/-!
# Tests for the intersection points `Θ`

* The sign of a crossing of a circle with a translate: it does not depend on the directions in
  which the two are parametrised, and changes when they are exchanged.
* `Θ` is an intersection point of the two tori, and there is at most one.
* On the torus: the three pairs of circles of a surgery triangle, a circle with a small translate
  in both orders, and the comparison of the latter with the intersection point of highest degree.
* Two circles of the plane that are translates, but not off the basepoint, have no point `Θ`.
* The last two families of a triple of a two-handle cobordism have a point `Θ`, so there are
  examples with one exceptional pair on surfaces of every positive genus.
-/

noncomputable section

open scoped Manifold ContDiff Topology Real
open Set Function Topology FloerAnalysis HeegaardFloer

namespace Published5.ThetaPointSanity

section Translates

variable {S : Type*} [TopologicalSpace S] {z : Set S}

/-- Curves are parallel off `z` when they are homotopic in the complement. -/
theorem isParallelOff_iff {γ γ' : Circle → S} :
    IsParallelOff z γ γ' ↔ ∃ g g' : C(Circle, ↥zᶜ), (∀ u, (g u : S) = γ u) ∧
      (∀ u, (g' u : S) = γ' u) ∧ g.Homotopic g' := by
  constructor
  · rintro ⟨F, hF, h, hz⟩
    let H : C(unitInterval × Circle, ↥zᶜ) := ⟨fun v => ⟨F v, hz v⟩, hF.subtype_mk _⟩
    exact ⟨⟨fun u => H (0, u), by fun_prop⟩, ⟨fun u => H (1, u), by fun_prop⟩,
      fun u => (h u).1, fun u => (h u).2, ⟨⟨H, fun _ => rfl, fun _ => rfl⟩⟩⟩
  · rintro ⟨g, g', hg, hg', ⟨H⟩⟩
    exact ⟨fun v => H v, by fun_prop, fun u => ⟨by simp [hg], by simp [hg']⟩, fun v => (H v).2⟩

/-- Being parallel is symmetric. -/
theorem isParallelOff_symm {γ γ' : Circle → S} (h : IsParallelOff z γ γ') :
    IsParallelOff z γ' γ := by
  obtain ⟨g, g', hg, hg', H⟩ := isParallelOff_iff.1 h
  exact isParallelOff_iff.2 ⟨g', g, hg', hg, H.symm⟩

/-- Being parallel is transitive. -/
theorem isParallelOff_trans {γ γ' γ'' : Circle → S} (h : IsParallelOff z γ γ')
    (h' : IsParallelOff z γ' γ'') : IsParallelOff z γ γ'' := by
  obtain ⟨g, g', hg, hg', H⟩ := isParallelOff_iff.1 h
  obtain ⟨f, f', hf, hf', K⟩ := isParallelOff_iff.1 h'
  obtain rfl : f = g' := ContinuousMap.ext fun u => Subtype.ext ((hf u).trans (hg' u).symm)
  exact isParallelOff_iff.2 ⟨g, f', hg, hf', H.trans K⟩

/-- Parallel curves are parallel when both are run backwards. -/
theorem isParallelOff_comp_inv {γ γ' : Circle → S} (h : IsParallelOff z γ γ') :
    IsParallelOff z (γ ∘ Inv.inv) (γ' ∘ Inv.inv) := by
  obtain ⟨F, hF, h, hz⟩ := h
  exact ⟨fun v => F (v.1, v.2⁻¹), by fun_prop, fun u => h u⁻¹, fun v => hz _⟩

/-- Parallel closed curves are homotopic on the surface. -/
theorem homotopic_of_isParallelOff {γ γ' : C(Circle, S)} (h : IsParallelOff z γ γ') :
    γ.Homotopic γ' := by
  obtain ⟨F, hF, h, -⟩ := h
  exact ⟨⟨⟨F, hF⟩, fun u => (h u).1, fun u => (h u).2⟩⟩

variable [ChartedSpace ℂ S]

/-- The direction in which the second circle is parametrised does not matter to the sign. -/
theorem hasTranslateSign_comp_inv_iff {γ γ' : Circle → S} {p : S} {ε : ℤ} :
    HasTranslateSign z γ (γ' ∘ Inv.inv) p ε ↔ HasTranslateSign z γ γ' p ε := by
  have key : ∀ {δ : Circle → S}, HasTranslateSign z γ δ p ε →
      HasTranslateSign z γ (δ ∘ Inv.inv) p ε := fun {δ} => by
    rintro ⟨s, t, hs, ht, h⟩
    refine ⟨s, t⁻¹, hs, by simpa using ht, ?_⟩
    rw [crossingSign_comp_inv, inv_inv]
    have e : (δ ∘ Inv.inv) ∘ Inv.inv = δ := funext fun u => by simp
    rw [e]
    exact h.symm.imp (fun h => ⟨h.1, by rw [h.2, neg_neg]⟩) fun h => ⟨h.1, by rw [h.2]⟩
  refine ⟨fun h => ?_, key⟩
  have e : (γ' ∘ Inv.inv) ∘ Inv.inv = γ' := funext fun u => by simp
  exact e ▸ key h

/-- Nor does that of the first circle: only the two directions together count. -/
theorem hasTranslateSign_inv_comp_iff {γ γ' : Circle → S} {p : S} {ε : ℤ} :
    HasTranslateSign z (γ ∘ Inv.inv) γ' p ε ↔ HasTranslateSign z γ γ' p ε := by
  have key : ∀ {δ : Circle → S}, HasTranslateSign z δ γ' p ε →
      HasTranslateSign z (δ ∘ Inv.inv) γ' p ε := fun {δ} => by
    rintro ⟨s, t, hs, ht, h⟩
    refine ⟨s⁻¹, t, by simpa using hs, ht, ?_⟩
    rw [crossingSign_inv_comp, inv_inv]
    have e : (γ' ∘ Inv.inv) ∘ Inv.inv = γ' := funext fun u => by simp
    refine h.symm.imp (fun h => ⟨?_, by rw [h.2, neg_neg]⟩) fun h => ⟨?_, by rw [h.2]⟩
    · exact e ▸ isParallelOff_comp_inv h.1
    · exact isParallelOff_comp_inv h.1
  refine ⟨fun h => ?_, key⟩
  have e : (γ ∘ Inv.inv) ∘ Inv.inv = γ := funext fun u => by simp
  exact e ▸ key h

/-- A crossing of two simple closed curves has one sign, if the first is not parallel to its own
reverse. -/
theorem hasTranslateSign_unique {γ γ' : Circle → S} (hγ : Injective γ) (hγ' : Injective γ')
    (hrev : ¬ IsParallelOff z γ (γ ∘ Inv.inv)) {p : S} {ε ε' : ℤ}
    (h : HasTranslateSign z γ γ' p ε) (h' : HasTranslateSign z γ γ' p ε') : ε = ε' := by
  obtain ⟨s, t, hs, ht, h⟩ := h
  obtain ⟨s', t', hs', ht', h'⟩ := h'
  obtain rfl : s = s' := hγ (hs.trans hs'.symm)
  obtain rfl : t = t' := hγ' (ht.trans ht'.symm)
  have hno : IsParallelOff z γ γ' → ¬ IsParallelOff z γ (γ' ∘ Inv.inv) := fun h1 h2 =>
    hrev (isParallelOff_trans h2 (isParallelOff_symm (isParallelOff_comp_inv h1)))
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact h2.symm.trans h4
  · exact absurd h3 (hno h1)
  · exact absurd h1 (hno h3)
  · exact neg_injective (h2.symm.trans h4)

/-- Exchanging the circles changes the sign. -/
theorem hasTranslateSign_swap {γ γ' : Circle → S} {p : S} {ε : ℤ} :
    HasTranslateSign z γ' γ p ε ↔ HasTranslateSign z γ γ' p (-ε) := by
  have hsign : ∀ (δ δ' : Circle → S) s t, crossingSign δ' δ t s = -crossingSign δ δ' s t := by
    intro δ δ' s t
    have : ((starRingEnd ℂ) (velocity δ' t) * velocity δ s).im =
        -((starRingEnd ℂ) (velocity δ s) * velocity δ' t).im := by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [crossingSign, crossingSign, this, Left.sign_neg]
    simp
  have key : ∀ {δ δ' : Circle → S} {ε : ℤ}, HasTranslateSign z δ δ' p ε →
      HasTranslateSign z δ' δ p (-ε) := fun {δ δ' ε} => by
    rintro ⟨s, t, hs, ht, h⟩
    refine ⟨t, s, ht, hs, h.imp (fun h => ⟨isParallelOff_symm h.1, by rw [hsign, h.2]⟩) fun h => ?_⟩
    have e : (δ' ∘ Inv.inv) ∘ Inv.inv = δ' := funext fun u => by simp
    exact ⟨e ▸ isParallelOff_symm (isParallelOff_comp_inv h.1), by rw [hsign, h.2]⟩
  exact ⟨key, fun h => neg_neg ε ▸ key h⟩

end Translates

section Points

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {z : Set S} {b c : Fin d → Circle → S} {x y : SymmetricProductSpace S d}

/-- The point is an intersection point of the two tori. -/
theorem mem_of_isThetaPoint (h : IsThetaPoint z b c x) :
    x ∈ torus (range ∘ b) ∩ torus (range ∘ c) := by
  obtain ⟨p, rfl, h⟩ := h
  have hp : ∀ i, p i ∈ range (b i) ∩ range (c i) := fun i => by
    rcases h i with h | ⟨q, h, -⟩ <;> rw [h]
    exacts [rfl, Or.inl rfl]
  exact ⟨⟨p, fun i => (hp i).1, rfl⟩, p, fun i => (hp i).2, rfl⟩

/-- There is at most one such point, when no circle is parallel to its own reverse. -/
theorem isThetaPoint_unique (hb : ∀ i, Injective (b i)) (hc : ∀ i, Injective (c i))
    (hrev : ∀ i, ¬ IsParallelOff z (b i) (b i ∘ Inv.inv)) (hx : IsThetaPoint z b c x)
    (hy : IsThetaPoint z b c y) : x = y := by
  obtain ⟨p, rfl, hp⟩ := hx
  obtain ⟨q, rfl, hq⟩ := hy
  refine congrArg _ (funext fun i => ?_)
  rcases hp i with h | ⟨p', h, h1, -⟩ <;> rcases hq i with h' | ⟨q', h', h1', h2'⟩
  · exact singleton_injective (h.symm.trans h')
  · have : q i ∈ ({p i} : Set S) := h ▸ h' ▸ Or.inl rfl
    exact this.symm
  · have : p i ∈ ({q i} : Set S) := h' ▸ h ▸ Or.inl rfl
    exact this
  · have : p i ∈ ({q i, q'} : Set S) := h' ▸ h ▸ Or.inl rfl
    rcases this with e | e
    · exact e
    · have e' : p i = q' := e
      have := hasTranslateSign_unique (hb i) (hc i) (hrev i) (e' ▸ h1) h2'
      norm_num at this

/-- If every circle meets its partner in one point, these points make up `Θ`. -/
theorem isThetaPoint_iff_of_meet_once {p : Fin d → S}
    (h : ∀ i, range (b i) ∩ range (c i) = {p i}) (x : SymmetricProductSpace S d) :
    IsThetaPoint z b c x ↔ x = SymmetricProductSpace.mk p := by
  refine ⟨?_, fun hx => ⟨p, hx, fun i => Or.inl (h i)⟩⟩
  rintro ⟨q, rfl, hq⟩
  refine congrArg _ (funext fun i => ?_)
  have : q i ∈ range (b i) ∩ range (c i) := by
    rcases hq i with e | ⟨r, e, -⟩ <;> rw [e]
    exacts [rfl, Or.inl rfl]
  rw [h i] at this
  exact this

/-- The pairs may be renumbered together. -/
theorem isThetaPoint_comp_perm (σ : Equiv.Perm (Fin d)) :
    IsThetaPoint z (b ∘ σ) (c ∘ σ) x ↔ IsThetaPoint z b c x := by
  have key : ∀ {b c : Fin d → Circle → S} (σ : Equiv.Perm (Fin d)), IsThetaPoint z b c x →
      IsThetaPoint z (b ∘ σ) (c ∘ σ) x := by
    rintro b c σ ⟨p, rfl, h⟩
    exact ⟨p ∘ σ, (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ, rfl⟩, fun i => h (σ i)⟩
  refine ⟨fun h => ?_, key σ⟩
  have := key σ.symm h
  rwa [comp_assoc, comp_assoc, σ.self_comp_symm] at this

end Points

section Torus

/-- **The surgery triangle of genus one.**  The circles `x = 0`, `y = 0` and `x + y = π` of the
torus meet in one point each, which is the point `Θ` of the pair. -/
theorem isThetaPoint_torusTriple (z : Set AngleTorus) (x : SymmetricProductSpace AngleTorus 1) :
    (IsThetaPoint z (fun _ => TorusTriple.curve 0) (fun _ => TorusTriple.curve 1) x ↔
      x = SymmetricProductSpace.mk fun _ => AngleTorus.mk 1 1) ∧
    (IsThetaPoint z (fun _ => TorusTriple.curve 1) (fun _ => TorusTriple.curve 2) x ↔
      x = SymmetricProductSpace.mk fun _ => AngleTorus.mk (Circle.exp π) 1) ∧
    (IsThetaPoint z (fun _ => TorusTriple.curve 0) (fun _ => TorusTriple.curve 2) x ↔
      x = SymmetricProductSpace.mk fun _ => AngleTorus.mk 1 (Circle.exp π)) := by
  refine ⟨isThetaPoint_iff_of_meet_once (fun _ => ?_) x,
    isThetaPoint_iff_of_meet_once (fun _ => ?_) x, isThetaPoint_iff_of_meet_once (fun _ => ?_) x⟩
  · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨1, rfl⟩, 1, rfl⟩)
    rintro _ ⟨⟨s, rfl⟩, t, ht⟩
    exact Prod.ext rfl (congrArg Prod.snd ht).symm
  · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨Circle.exp π, rfl⟩, Circle.exp π,
      Prod.ext rfl (mul_inv_cancel _)⟩)
    rintro _ ⟨⟨s, rfl⟩, t, ht⟩
    obtain rfl : t = s := congrArg Prod.fst ht
    have h : Circle.exp π * t⁻¹ = 1 := congrArg Prod.snd ht
    exact Prod.ext (mul_inv_eq_one.1 h).symm rfl
  · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨Circle.exp π, rfl⟩, 1,
      ((TorusTriple.curve_zero_eq_curve_two_iff _ _).2 ⟨rfl, rfl⟩).symm⟩)
    rintro _ ⟨⟨s, rfl⟩, t, ht⟩
    obtain ⟨rfl, -⟩ := (TorusTriple.curve_zero_eq_curve_two_iff s t).1 ht.symm
    rfl

open TorusTranslate FramedUnknot WaveTranslates

variable {z : Set AngleTorus}

/-- The wave `y = sin x` is parallel to the circle `y = 0` off basepoints at the height `π`. -/
theorem isParallelOff_wave (hz : ∀ q ∈ z, q.2 = Circle.exp π) :
    IsParallelOff z (curveA 0) (wave 0) := by
  obtain ⟨F, hF, h, hF'⟩ := exists_homotopy
  exact ⟨F, hF, h, fun v hv => hF' v (hz _ hv)⟩

/-- The circle `y = 0` of the torus is not parallel to its reverse, nor is the wave. -/
theorem not_isParallelOff_comp_inv_torus (z : Set AngleTorus) :
    ¬ IsParallelOff z (curveA 0) (curveA 0 ∘ Inv.inv) ∧
      ¬ IsParallelOff z (wave 0) (wave 0 ∘ Inv.inv) := by
  have hw := isParallelOff_wave (z := ∅) fun _ h => h.elim
  constructor <;> rintro ⟨G, hG, hG', -⟩
  · obtain ⟨F, hF, hF', -⟩ := isParallelOff_trans (z := ∅) ⟨G, hG, hG', fun _ h => h⟩
      (isParallelOff_comp_inv hw)
    exact not_homotopy_reverse F hF hF'
  · obtain ⟨F, hF, hF', -⟩ := isParallelOff_trans (z := ∅) hw ⟨G, hG, hG', fun _ h => h⟩
    exact not_homotopy_reverse F hF hF'

/-- The wave crosses the circle upwards at `x = 0` and downwards at `x = π`. -/
theorem hasTranslateSign_wave (hz : ∀ q ∈ z, q.2 = Circle.exp π) :
    HasTranslateSign z (curveA 0) (wave 0) (AngleTorus.mk 1 1) 1 ∧
      HasTranslateSign z (curveA 0) (wave 0) (AngleTorus.mk (Circle.exp π) 1) (-1) :=
  ⟨⟨1, 1, curveA_apply 1, (curveA_eq_wave_iff.2 ⟨rfl, Or.inl rfl⟩).symm.trans (curveA_apply 1),
      Or.inl ⟨isParallelOff_wave hz, crossingSign_one⟩⟩,
    ⟨Circle.exp π, Circle.exp π, curveA_apply _,
      (curveA_eq_wave_iff.2 ⟨rfl, Or.inr rfl⟩).symm.trans (curveA_apply _),
      Or.inl ⟨isParallelOff_wave hz, crossingSign_exp_pi⟩⟩⟩

/-- The same holds for the wave run backwards. -/
theorem hasTranslateSign_wave_comp_inv :
    HasTranslateSign ∅ (curveA 0) (wave 0 ∘ Inv.inv) (AngleTorus.mk 1 1) 1 :=
  hasTranslateSign_comp_inv_iff.2 (hasTranslateSign_wave fun _ h => h.elim).1

/-- **The positive crossing.**  The circle `y = 0` and the wave `y = sin x` have the point `Θ` at
`x = 0`, where the wave goes up; with the two exchanged it is the other crossing, at `x = π`. -/
theorem isThetaPoint_wave_iff (hz : ∀ q ∈ z, q.2 = Circle.exp π)
    (x : SymmetricProductSpace AngleTorus 1) :
    (IsThetaPoint z curveA wave x ↔ x = SymmetricProductSpace.mk fun _ => AngleTorus.mk 1 1) ∧
      (IsThetaPoint z wave curveA x ↔
        x = SymmetricProductSpace.mk fun _ => AngleTorus.mk (Circle.exp π) 1) := by
  obtain ⟨hup, hdown⟩ := hasTranslateSign_wave hz
  have hA : ∀ i, Injective (curveA i) := fun i u v e => by
    obtain rfl := Subsingleton.elim 0 i
    exact congrArg Prod.fst ((curveA_apply u).symm.trans (e.trans (curveA_apply v)))
  have hw : ∀ i, Injective (wave i) := fun i u v e => congrArg Prod.fst e
  have h : IsThetaPoint z curveA wave (SymmetricProductSpace.mk fun _ => AngleTorus.mk 1 1) :=
    ⟨_, rfl, fun i => Or.inr ⟨AngleTorus.mk (Circle.exp π) 1, by
      rw [Subsingleton.elim i 0]
      exact ⟨by rw [inter_eq, curveA_apply, curveA_apply], hup, hdown⟩⟩⟩
  have h' : IsThetaPoint z wave curveA
      (SymmetricProductSpace.mk fun _ => AngleTorus.mk (Circle.exp π) 1) :=
    ⟨_, rfl, fun i => Or.inr ⟨AngleTorus.mk 1 1, by
      rw [Subsingleton.elim i 0]
      exact ⟨by rw [inter_comm, inter_eq, curveA_apply, curveA_apply, pair_comm],
        hasTranslateSign_swap.2 hdown, hasTranslateSign_swap.2 (by simpa using hup)⟩⟩⟩
  exact ⟨⟨fun hx => isThetaPoint_unique hA hw (fun i =>
      Subsingleton.elim 0 i ▸ (not_isParallelOff_comp_inv_torus z).1) hx h, fun e => e ▸ h⟩,
    fun hx => isThetaPoint_unique hw hA (fun i =>
      Subsingleton.elim 0 i ▸ (not_isParallelOff_comp_inv_torus z).2) hx h', fun e => e ▸ h'⟩

end Torus

open SineBigon in
/-- **The highest degree.**  With the basepoint off the band between the circle and the wave, `Θ` is
the intersection point from which no class of disks leads up in degree. -/
theorem isThetaPoint_iff_isTopIntersectionPoint (x : SymmetricProductSpace AngleTorus 1) :
    IsThetaPoint {outerPoint} TorusSlopes.flat (wave 1) x ↔
      IsTopIntersectionPoint (range ∘ TorusSlopes.flat) (range ∘ wave 1) outerPoint x := by
  have hw : wave 1 = TorusTranslate.wave := funext fun _ => funext fun u => by
    simp [wave, TorusTranslate.wave, TorusCircles.graphCurve]
  have hup : upperGen.1 = SymmetricProductSpace.mk fun _ => AngleTorus.mk 1 1 :=
    congrArg (fun u => SymmetricProductSpace.mk fun _ => AngleTorus.mk u 1) Circle.exp_zero
  have h0 : IsThetaPoint {outerPoint} TorusSlopes.flat (wave 1) x ↔ x = upperGen.1 := by
    rw [hup, hw]
    exact (isThetaPoint_wave_iff (fun q hq => mem_singleton_iff.1 hq ▸ rfl) x).1
  rw [h0]
  constructor
  · rintro rfl
    refine ⟨upperGen.2, fun y hy => ?_⟩
    obtain ⟨φ, μ, n, hμ, hn⟩ := exists_class_outerPoint upperGen ⟨y, hy⟩
    refine ⟨φ, μ, n, hμ, hn, ?_⟩
    rw [(isMaslovIndex_iff_height _ ⟨y, hy⟩ _ _).1 hμ,
      multiplicity_outerPoint_eq_zero _ ⟨y, hy⟩ φ hn]
    rcases eq_upperGen_or_eq_lowerGen ⟨y, hy⟩ with h | h <;> rw [h] <;> simp [degreeDrop]
  · rintro ⟨hx, h⟩
    obtain ⟨φ, μ, n, hμ, hn, h⟩ := h upperGen.1 upperGen.2
    rw [(isMaslovIndex_iff_height ⟨x, hx⟩ upperGen φ _).1 hμ,
      multiplicity_outerPoint_eq_zero ⟨x, hx⟩ upperGen φ hn] at h
    rcases eq_upperGen_or_eq_lowerGen ⟨x, hx⟩ with e | e
    · exact congrArg Subtype.val e
    · rw [e] at h
      simp [degreeDrop] at h

open TwoCircles in
/-- **The basepoint counts.**  The circles of radius one about `0` and `1` in the plane are translates
of one another, but not off the point `3 / 2` inside the second only: then there is no `Θ`. -/
theorem not_isThetaPoint_family (x : SymmetricProductSpace ℂ 1) :
    ¬ IsThetaPoint {3 / 2} (family 0) (family 1) x := by
  rintro ⟨p, -, h⟩
  rcases h 0 with h | ⟨q, -, ⟨s, t, -, -, h⟩, -⟩
  · have := ncard_inter
    rw [show range (circle 0) ∩ range (circle 1) = {p 0} from h, ncard_singleton] at this
    omega
  · have hinj : Injective (circle 1) := (isSmoothEmbedding_circle 1).isEmbedding.injective
    rcases h with ⟨⟨F, hF, h, hz⟩, -⟩ | ⟨⟨F, hF, h, hz⟩, -⟩
    · have e : (fun u => F (1, u)) = circle 1 := funext fun u => (h u).2
      obtain ⟨v, hv⟩ := not_exists_homotopy hF (fun u => (h u).1) (e ▸ hinj) (by rw [e])
      exact hz v hv
    · have e : (fun u => F (1, u)) = circle 1 ∘ Inv.inv := funext fun u => (h u).2
      obtain ⟨v, hv⟩ := not_exists_homotopy hF (fun u => (h u).1)
        (e ▸ hinj.comp inv_injective) (by rw [e, inv_surjective.range_comp])
      exact hz v hv

section Closed

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ} {z : S}
  {a b c : Fin d → Circle → S}

open FloerTheory.GradingAgreement FloerTheory.AbsoluteGrading

/-- A circle of an attaching family with a dual family is not parallel to its own reverse. -/
theorem not_isParallelOff_comp_inv [CompactSpace S] (h : IsDualPair b a) (hb : IsAttachingFamily b z)
    (ha : IsAttachingFamily a z) (i : Fin d) (T : Set S) :
    ¬ IsParallelOff T (b i) (b i ∘ Inv.inv) := by
  intro hp
  obtain ⟨v, hv, -⟩ := h.exists_dual_classes hb ha
  obtain ⟨u, hu⟩ := Bruschlinsky.cls_surjective (v i)
  have h1 := hv i i
  rw [if_pos rfl, ← hu, Bruschlinsky.degree_cls] at h1
  have h2 := Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl u).comp
    (homotopic_of_isParallelOff (γ := circleMap (hb.1 i))
      (γ' := (circleMap (hb.1 i)).comp Circle.invMap) hp))
  rw [h1, ← ContinuousMap.comp_assoc, Circle.degree_comp, h1, degree_invMap] at h2
  norm_num at h2

/-- **Uniqueness.**  For attaching circles with a dual family there is at most one point `Θ`. -/
theorem isThetaPoint_unique_of_isDualPair [CompactSpace S] (h : IsDualPair b a) (hb : IsAttachingFamily b z)
    (ha : IsAttachingFamily a z) (hc : IsAttachingFamily c z) {T : Set S}
    {x y : SymmetricProductSpace S d} (hx : IsThetaPoint T b c x) (hy : IsThetaPoint T b c y) :
    x = y :=
  isThetaPoint_unique (fun i => (hb.1 i).isEmbedding.injective)
    (fun i => (hc.1 i).isEmbedding.injective)
    (fun i => not_isParallelOff_comp_inv h hb ha i T) hx hy

/-- **Existence.**  In every triple of a two-handle cobordism, as in the surgery triangle, the
last two families, numbered alike, have a point `Θ`. -/
theorem exists_isThetaPoint {n : ℕ} (h : IsTwoHandleTriple a b c z n) :
    ∃ (σ : Equiv.Perm (Fin d)) (x : SymmetricProductSpace S d), IsThetaPoint {z} b (c ∘ σ) x := by
  obtain ⟨⟨hS, -, hb, hc, -, -, htr, -⟩, σ, L, -, -, hL, hnot⟩ := h
  have := hS.compactSpace
  suffices ∀ i, ∃ p, range (b i) ∩ range (c (σ i)) = {p} ∨
      ∃ q, range (b i) ∩ range (c (σ i)) = {p, q} ∧ HasTranslateSign {z} (b i) (c (σ i)) p 1 ∧
        HasTranslateSign {z} (b i) (c (σ i)) q (-1) by
    choose p hp using this
    exact ⟨σ, _, p, rfl, hp⟩
  intro i
  by_cases hi : i ∈ L
  · obtain ⟨p, hp⟩ := ncard_eq_one.1 (hL i hi)
    exact ⟨p, Or.inl hp⟩
  obtain ⟨h2, F, hF, hF0, hinj, hrange, hoff⟩ := hnot i hi
  obtain ⟨p, q, hpq, hpair⟩ := ncard_eq_two.1 h2
  obtain ⟨⟨s, hs⟩, t, ht⟩ : p ∈ range (b i) ∩ range (c (σ i)) := hpair ▸ Or.inl rfl
  obtain ⟨⟨s', hs'⟩, t', ht'⟩ : q ∈ range (b i) ∩ range (c (σ i)) := hpair ▸ Or.inr rfl
  -- the second circle is a translate of the first, or of its reverse
  have hpar : IsParallelOff {z} (b i) (c (σ i)) ∨
      IsParallelOff {z} (b i) (c (σ i) ∘ Inv.inv) := by
    have hz : ∀ v, F v ∉ ({z} : Set S) := fun v hv => hoff v (Or.inl hv)
    have hcz : ∀ u, c (σ i) u ∈ ({z} : Set S)ᶜ := fun u hu =>
      hc.2.2.2 (mem_iUnion.2 ⟨σ i, u, hu⟩)
    let e : C(Circle, ↥({z} : Set S)ᶜ) := ⟨fun u => ⟨F (1, u), hz _⟩, by fun_prop⟩
    let e' : C(Circle, ↥({z} : Set S)ᶜ) :=
      ⟨fun u => ⟨c (σ i) u, hcz u⟩, (hc.1 (σ i)).isEmbedding.continuous.subtype_mk _⟩
    have h1 : IsParallelOff {z} (b i) fun u => F (1, u) := ⟨F, hF, fun u => ⟨hF0 u, rfl⟩, hz⟩
    have he : IsEmbedding e := (e.continuous.isClosedEmbedding fun u v h =>
      hinj (congrArg Subtype.val h)).isEmbedding
    have he' : IsEmbedding e' := (e'.continuous.isClosedEmbedding fun u v h =>
      (hc.1 (σ i)).isEmbedding.injective (congrArg Subtype.val h)).isEmbedding
    have hr : range e = range e' := by
      refine Subtype.val_injective.image_injective ?_
      rw [← range_comp, ← range_comp]
      exact hrange
    refine (homotopic_or_of_range_eq he he' hr).imp (fun H => ?_) fun H => ?_
    · exact isParallelOff_trans h1 (isParallelOff_iff.2 ⟨e, e', fun _ => rfl, fun _ => rfl, H⟩)
    · exact isParallelOff_trans h1 (isParallelOff_iff.2 ⟨e, _, fun _ => rfl, fun _ => rfl, H⟩)
  -- so the signs of the two crossings cancel
  have hsum : crossingSign (b i) (c (σ i)) s t + crossingSign (b i) (c (σ i)) s' t' = 0 := by
    refine crossingSign_add_eq_zero (hb.1 i) (hc.1 (σ i)) (htr i (σ i)) (fun u hu => ?_)
      (hs.trans ht.symm) (hs'.trans ht'.symm) (by rwa [hs, hs']) (by rw [hpair, hs, hs'])
    rcases hpar with hp | hp
    · rw [← Bruschlinsky.degree_eq_of_homotopic
        (homotopic_of_isParallelOff (γ := circleMap (hb.1 i)) (γ' := circleMap (hc.1 (σ i))) hp),
        hu]
    · have h := Bruschlinsky.degree_eq_of_homotopic
        (homotopic_of_isParallelOff (γ := circleMap (hb.1 i))
          (γ' := (circleMap (hc.1 (σ i))).comp Circle.invMap) hp) u
      obtain ⟨u, rfl⟩ := Bruschlinsky.cls_surjective u
      rw [hu, Bruschlinsky.degree_cls, ← ContinuousMap.comp_assoc, Circle.degree_comp,
        degree_invMap] at h
      rw [Bruschlinsky.degree_cls]
      omega
  have hone : ∀ k : ℤ, (∃ r : ℝ, k = (SignType.sign r : ℤ)) → k ≠ 0 → k = 1 ∨ k = -1 := by
    rintro k ⟨r, rfl⟩ h
    rcases h' : SignType.sign r with _ | _ | _ <;> simp_all
  have h1 := hone (crossingSign (b i) (c (σ i)) s t) ⟨_, rfl⟩ (htr i (σ i) s t (hs.trans ht.symm))
  rcases hpar with hp | hp <;> rcases h1 with h1 | h1
  · exact ⟨p, Or.inr ⟨q, hpair, ⟨s, t, hs, ht, Or.inl ⟨hp, h1⟩⟩,
      s', t', hs', ht', Or.inl ⟨hp, by omega⟩⟩⟩
  · exact ⟨q, Or.inr ⟨p, hpair.trans (pair_comm _ _), ⟨s', t', hs', ht', Or.inl ⟨hp, by omega⟩⟩,
      s, t, hs, ht, Or.inl ⟨hp, h1⟩⟩⟩
  · exact ⟨q, Or.inr ⟨p, hpair.trans (pair_comm _ _), ⟨s', t', hs', ht', Or.inr ⟨hp, by omega⟩⟩,
      s, t, hs, ht, Or.inr ⟨hp, by omega⟩⟩⟩
  · exact ⟨p, Or.inr ⟨q, hpair, ⟨s, t, hs, ht, Or.inr ⟨hp, h1⟩⟩,
      s', t', hs', ht', Or.inr ⟨hp, by omega⟩⟩⟩

/-- **Surfaces of every genus.**  There are such families, with one pair of circles that cross
once and all others translates, on a surface of any positive genus. -/
theorem exists_isThetaPoint_genus (s : ℕ) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (a b c : Fin (s + 1) → Circle → S) (z : S) (σ : Equiv.Perm (Fin (s + 1)))
      (x : SymmetricProductSpace S (s + 1)),
      IsTwoHandleTriple a b c z 1 ∧ IsThetaPoint {z} b (c ∘ σ) x := by
  obtain ⟨S, _, _, _, a, b, c, z, h, -⟩ := hasTriple s 1 0 (by omega)
  obtain ⟨σ, x, hx⟩ := exists_isThetaPoint h
  exact ⟨S, _, _, _, a, b, c, z, σ, x, h, hx⟩

end Closed

end Published5.ThetaPointSanity

end
