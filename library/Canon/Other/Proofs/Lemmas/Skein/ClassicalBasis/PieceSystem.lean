import Canon.Other.Proofs.Lemmas.Skein.Homotopy.BandPath
import Canon.Other.Proofs.Lemmas.Skein.MarkedIsotopy
import Canon.Other.Proofs.Lemmas.Skein.MarkedStrands.Forward

/-!
# Systems of pieces of curves

A system of pieces is a finite family of regular paths on the unit interval in which an end is
either at a marked point or continued smoothly by the end of a piece, its mate. The conditions on
meetings are those of a curve diagram, mated ends counting as one point of a curve. They pass along
maps between systems that keep points, directions and the identification of mated ends.

## Main definitions

* `Canon.MarkedSurface.PieceData`, `Canon.MarkedSurface.PieceData.IsSystem`;
* `Canon.MarkedSurface.PieceData.image`, `Canon.MarkedSurface.PieceData.doublePoints`.

## Main results

* `Canon.MarkedSurface.PieceData.IsSystem.of_lift`: transport of systems.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- The velocity of a curve read through a change of parameter, both within the unit interval. -/
lemma curveVelocityWithin_reparam {c c' : ℝ → S.carrier} {φ : ℝ → ℝ} {t d : ℝ} {U : Set ℝ}
    (hU : Icc 0 1 ⊆ U) (hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) c U (φ t))
    (hφ : HasDerivWithinAt φ d (Icc 0 1) t) (ht : t ∈ Icc (0 : ℝ) 1) (hs : φ t ∈ Icc (0 : ℝ) 1)
    (hmaps : ∀ᶠ x in 𝓝[Icc 0 1] t, φ x ∈ U) (he : c' =ᶠ[𝓝[Icc 0 1] t] c ∘ φ) :
    curveVelocityWithin S true c' t = d • curveVelocityWithin S true c (φ t) := by
  have hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ (Icc 0 1) t
      (ContinuousLinearMap.toSpanSingleton ℝ d) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 hφ.hasFDerivWithinAt
  have hcU : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c (Icc 0 1) (φ t) =
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c U (φ t) :=
    mfderivWithin_subset hU (uniqueDiffOn_Icc zero_lt_one _ hs).uniqueMDiffWithinAt hc
  obtain ⟨V, hV, htV, hVsub⟩ := mem_nhdsWithin.1 hmaps
  have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (c ∘ φ) (Icc 0 1 ∩ V) t
      ((mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c U (φ t)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ d)) :=
    hc.hasMFDerivWithinAt.comp t (hd.mono inter_subset_left) fun x hx => hVsub ⟨hx.2, hx.1⟩
  have h2 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) c' (Icc 0 1) t
      ((mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c U (φ t)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ d)) :=
    ((hasMFDerivWithinAt_inter (hV.mem_nhds htV)).1 h1).congr_of_eventuallyEq he
      (he.eq_of_nhdsWithin ht)
  show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c' (Icc 0 1) t (1 : ℝ) =
    d • mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c (Icc 0 1) (φ t) (1 : ℝ)
  rw [hcU, h2.mfderivWithin (uniqueDiffOn_Icc zero_lt_one _ ht).uniqueMDiffWithinAt]
  show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c U (φ t) ((1 : ℝ) • d) = _
  rw [one_smul]
  exact (congrArg (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c U (φ t))
    (smul_eq_mul d (1 : ℝ) ▸ (mul_one d).symm)).trans (map_smul _ d (1 : ℝ))

/-- A system of pieces: paths read on the unit interval, and for each end the end that continues
it, if there is one. -/
structure PieceData (S : MarkedSurface) (ι : Type) where
  /-- The paths. -/
  path : ι → ℝ → S.carrier
  /-- The end that continues a given end. -/
  mate : ι × Bool → Option (ι × Bool)
  /-- Continuation is symmetric. -/
  mate_symm : ∀ ⦃e e'⦄, mate e = some e' → mate e' = some e
  /-- No end continues itself. -/
  mate_ne : ∀ e, mate e ≠ some e

namespace PieceData

variable {ι κ : Type} (P : PieceData S ι)

/-- The parameter of an end. -/
def endPlace (e : ι × Bool) : ι × ℝ := (e.1, endParam e.2)

/-- The point at a parameter. -/
def point (a : ι × ℝ) : S.carrier := P.path a.1 a.2

/-- The velocity at a parameter, within the unit interval. -/
def velocity (a : ι × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  curveVelocityWithin S true (P.path a.1) a.2

/-- Two parameters are the same place of a curve: they are equal or are mated ends. -/
def Same (a b : ι × ℝ) : Prop :=
  a = b ∨ ∃ e e', P.mate e = some e' ∧ endPlace e = a ∧ endPlace e' = b

/-- A parameter is an end without mate. -/
def IsTerminal (a : ι × ℝ) : Prop := ∃ e, P.mate e = none ∧ endPlace e = a

/-- The points of the pieces. -/
def image : Set S.carrier := ⋃ k, P.path k '' Icc 0 1

/-- The unmarked points at which two different places meet. -/
def doublePoints : Set S.carrier :=
  {x | x ∉ S.marked ∧ ∃ a b : ι × ℝ, a.2 ∈ Icc (0 : ℝ) 1 ∧ b.2 ∈ Icc (0 : ℝ) 1 ∧ ¬P.Same a b ∧
    P.point a = x ∧ P.point b = x}

/-- The change of parameter `u` carries the end `e` onto the opposite direction at the end `e'`. -/
def IsGerm (e e' : ι × Bool) (u : ℝ → ℝ) : Prop :=
  (∀ᶠ x in 𝓝 (endParam e.2), ContDiffAt ℝ ∞ u x) ∧ u (endParam e.2) = endParam e'.2 ∧
    deriv u (endParam e.2) * (signOf e.2 * signOf e'.2) < 0 ∧
    P.path e'.1 ∘ u =ᶠ[𝓝 (endParam e.2)] P.path e.1

/-- The pieces fit together to the curves of a diagram. -/
structure IsSystem : Prop where
  isRegularPath : ∀ k, IsRegularPath S (P.path k)
  mem_marked_iff : ∀ a : ι × ℝ, a.2 ∈ Icc (0 : ℝ) 1 → (P.point a ∈ S.marked ↔ P.IsTerminal a)
  isInteriorPoint : ∀ a : ι × ℝ, a.2 ∈ Icc (0 : ℝ) 1 → P.point a ∉ S.marked →
    (𝓡∂ 2).IsInteriorPoint (P.point a)
  endVelocity_ne : ∀ e, P.mate e = none → (𝓡∂ 2).IsBoundaryPoint (P.point (endPlace e)) →
    endVelocity S (P.path e.1) e.2 0 ≠ 0
  smooth_end : ∀ e e', P.mate e = some e' →
    ∀ᶠ x in 𝓝 (endParam e.2), ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (P.path e.1) x
  exists_germ : ∀ e e', P.mate e = some e' → ∃ u, P.IsGerm e e' u
  independent : ∀ a b : ι × ℝ, a.2 ∈ Icc (0 : ℝ) 1 → b.2 ∈ Icc (0 : ℝ) 1 →
    P.point a = P.point b → P.point a ∉ S.marked → ¬P.Same a b →
    LinearIndependent ℝ ![P.velocity a, P.velocity b]
  noTriple : ∀ a b c : ι × ℝ, a.2 ∈ Icc (0 : ℝ) 1 → b.2 ∈ Icc (0 : ℝ) 1 →
    c.2 ∈ Icc (0 : ℝ) 1 → P.point a = P.point b → P.point b = P.point c →
    P.point a ∉ S.marked → P.Same a b ∨ P.Same b c ∨ P.Same a c
  end_direction : ∀ e e', P.mate e = none → P.mate e' = none → e ≠ e' →
    P.point (endPlace e) = P.point (endPlace e') → ∀ r : ℝ, 0 < r →
      endVelocity S (P.path e.1) e.2 ≠ r • endVelocity S (P.path e'.1) e'.2

variable {P}

lemma endParam_mem_Icc (b : Bool) : endParam b ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp [endParam]

lemma endPlace_injective : Function.Injective (endPlace : ι × Bool → ι × ℝ) := by
  rintro ⟨k, b⟩ ⟨l, c⟩ h
  simp only [endPlace, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  cases b <;> cases c <;> simp_all [endParam]

lemma Same.symm {a b : ι × ℝ} (h : P.Same a b) : P.Same b a :=
  h.imp Eq.symm fun ⟨e, e', h, ha, hb⟩ => ⟨e', e, P.mate_symm h, hb, ha⟩

lemma Same.trans {a b c : ι × ℝ} (h : P.Same a b) (h' : P.Same b c) : P.Same a c := by
  rcases h with rfl | ⟨e, e', h, rfl, rfl⟩
  · exact h'
  rcases h' with rfl | ⟨f, f', h', hf, rfl⟩
  · exact .inr ⟨e, e', h, rfl, rfl⟩
  obtain rfl := endPlace_injective hf
  rw [P.mate_symm h, Option.some.injEq] at h'
  exact .inl (congrArg endPlace h')

/-- Places that are the same have the same point. -/
lemma IsSystem.point_eq (hP : P.IsSystem) {a b : ι × ℝ} (h : P.Same a b) :
    P.point a = P.point b := by
  rcases h with rfl | ⟨e, e', h, rfl, rfl⟩
  · rfl
  obtain ⟨u, -, hu, -, he⟩ := hP.exists_germ e e' h
  exact he.self_of_nhds.symm.trans (congrArg (P.path e'.1) hu)

/-- An end with a mate lies at an unmarked point. -/
lemma IsSystem.notMem_marked (hP : P.IsSystem) {e e' : ι × Bool} (h : P.mate e = some e') :
    P.point (endPlace e) ∉ S.marked := fun hm => by
  obtain ⟨f, hf, hfe⟩ := (hP.mem_marked_iff (endPlace e) (endParam_mem_Icc _)).1 hm
  rw [endPlace_injective hfe, h] at hf
  simp at hf

variable {Q : PieceData S κ} (L : κ × ℝ → ι × ℝ)

/-- A family of pieces mapped into a system, keeping points, directions, ends without mates and
the identification of mated ends, and reaching every place, is a system with the same points and
double points. -/
theorem IsSystem.of_lift (hP : P.IsSystem) (hreg : ∀ k, IsRegularPath S (Q.path k))
    (hsm : ∀ e e', Q.mate e = some e' →
      ∀ᶠ x in 𝓝 (endParam e.2), ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (Q.path e.1) x)
    (hgerm : ∀ e e', Q.mate e = some e' → ∃ u, Q.IsGerm e e' u)
    (hL : ∀ a : κ × ℝ, a.2 ∈ Icc (0 : ℝ) 1 → (L a).2 ∈ Icc (0 : ℝ) 1 ∧
      Q.point a = P.point (L a) ∧ ∃ r : ℝ, r ≠ 0 ∧ Q.velocity a = r • P.velocity (L a))
    (hsame : ∀ a b : κ × ℝ, a.2 ∈ Icc (0 : ℝ) 1 → b.2 ∈ Icc (0 : ℝ) 1 →
      (Q.Same a b ↔ P.Same (L a) (L b)))
    (hsurj : ∀ b : ι × ℝ, b.2 ∈ Icc (0 : ℝ) 1 →
      ∃ a : κ × ℝ, a.2 ∈ Icc (0 : ℝ) 1 ∧ P.Same (L a) b)
    (hterm : ∀ e, Q.mate e = none → ∃ f, P.mate f = none ∧ L (endPlace e) = endPlace f ∧
      ∃ r : ℝ, 0 < r ∧ endVelocity S (Q.path e.1) e.2 = r • endVelocity S (P.path f.1) f.2)
    (hterm' : ∀ a : κ × ℝ, a.2 ∈ Icc (0 : ℝ) 1 → P.IsTerminal (L a) → Q.IsTerminal a) :
    Q.IsSystem ∧ Q.image = P.image ∧ Q.doublePoints = P.doublePoints := by
  refine ⟨⟨hreg, fun a ha => ?_, fun a ha hm => ?_, fun e he hb => ?_, hsm, hgerm,
    fun a b ha hb hab hm hne => ?_, fun a b c ha hb hc hab hbc hm => ?_,
    fun e e' he he' hne hee r hr hv => ?_⟩, ?_, ?_⟩
  · rw [(hL a ha).2.1, hP.mem_marked_iff _ (hL a ha).1]
    refine ⟨hterm' a ha, ?_⟩
    rintro ⟨e, he, rfl⟩
    obtain ⟨f, hf, hfe, -⟩ := hterm e he
    exact ⟨f, hf, hfe.symm⟩
  · rw [(hL a ha).2.1] at hm ⊢
    exact hP.isInteriorPoint _ (hL a ha).1 hm
  · obtain ⟨f, hf, hfe, r, hr, hv⟩ := hterm e he
    rw [(hL (endPlace e) (endParam_mem_Icc _)).2.1, hfe] at hb
    rw [hv]
    simpa [hr.ne'] using hP.endVelocity_ne f hf hb
  · obtain ⟨r, hr, hva⟩ := (hL a ha).2.2
    obtain ⟨r', hr', hvb⟩ := (hL b hb).2.2
    rw [(hL a ha).2.1, (hL b hb).2.1] at hab
    rw [(hL a ha).2.1] at hm
    have h := hP.independent _ _ (hL a ha).1 (hL b hb).1 hab hm
      fun h => hne ((hsame a b ha hb).2 h)
    rw [LinearIndependent.pair_iff] at h ⊢
    intro s t hst
    rw [hva, hvb, smul_smul, smul_smul] at hst
    obtain ⟨h1, h2⟩ := h _ _ hst
    exact ⟨(mul_eq_zero.1 h1).resolve_right hr, (mul_eq_zero.1 h2).resolve_right hr'⟩
  · rw [(hL a ha).2.1, (hL b hb).2.1] at hab
    rw [(hL b hb).2.1, (hL c hc).2.1] at hbc
    rw [(hL a ha).2.1] at hm
    exact (hP.noTriple _ _ _ (hL a ha).1 (hL b hb).1 (hL c hc).1 hab hbc hm).imp
      (hsame a b ha hb).2 (Or.imp (hsame b c hb hc).2 (hsame a c ha hc).2)
  · obtain ⟨f, hf, hfe, s, hs, hvf⟩ := hterm e he
    obtain ⟨f', hf', hfe', s', hs', hvf'⟩ := hterm e' he'
    rw [(hL _ (endParam_mem_Icc _)).2.1, (hL _ (endParam_mem_Icc _)).2.1, hfe, hfe'] at hee
    have hff : f ≠ f' := fun h => by
      subst h
      rcases (hsame (endPlace e) (endPlace e') (endParam_mem_Icc _) (endParam_mem_Icc _)).2
        (.inl (hfe.trans hfe'.symm)) with heq | ⟨g, g', hg, hge, -⟩
      · exact hne (endPlace_injective heq)
      · rw [endPlace_injective hge, he] at hg
        simp at hg
    refine hP.end_direction f f' hf hf' hff hee (s⁻¹ * (r * s')) (by positivity) ?_
    rw [hvf, hvf', smul_smul] at hv
    rw [← smul_smul, ← hv, inv_smul_smul₀ hs.ne']
  · refine subset_antisymm ?_ ?_
    · rintro x hx
      obtain ⟨k, t, ht, rfl⟩ := by simpa [image] using hx
      exact mem_iUnion.2 ⟨_, _, (hL (k, t) ht).1, (hL (k, t) ht).2.1.symm⟩
    · rintro x hx
      obtain ⟨k, t, ht, rfl⟩ := by simpa [image] using hx
      obtain ⟨a, ha, hab⟩ := hsurj (k, t) ht
      exact mem_iUnion.2 ⟨a.1, a.2, ha, (hL a ha).2.1.trans (hP.point_eq hab)⟩
  · ext x
    constructor
    · rintro ⟨hx, a, b, ha, hb, hne, rfl, hbx⟩
      exact ⟨hx, L a, L b, (hL a ha).1, (hL b hb).1, fun h => hne ((hsame a b ha hb).2 h),
        (hL a ha).2.1.symm, (hL b hb).2.1.symm.trans hbx⟩
    · rintro ⟨hx, a, b, ha, hb, hne, rfl, hbx⟩
      obtain ⟨a', ha', ha''⟩ := hsurj a ha
      obtain ⟨b', hb', hb''⟩ := hsurj b hb
      exact ⟨hx, a', b', ha', hb',
        fun h => hne (ha''.symm.trans (((hsame a' b' ha' hb').1 h).trans hb'')),
        (hL a' ha').2.1.trans (hP.point_eq ha''),
        ((hL b' hb').2.1.trans (hP.point_eq hb'')).trans hbx⟩

end PieceData

end Canon.MarkedSurface
