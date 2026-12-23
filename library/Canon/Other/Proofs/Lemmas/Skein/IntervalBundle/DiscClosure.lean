import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.SpokedPieces
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.TurnPieces
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.TurnTransport

/-!
# Closing up the part of a link over a disc in space

The part of a link over a disc, in the coordinates of the window, is closed up by the inverted
part of another link with the same spokes: together they make up a framed link in space.
-/

noncomputable section

open Set Filter Function Bundle Topology Module
open scoped Manifold ContDiff

namespace Canon

open Skein

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

namespace Skein

variable {r : ℝ} {v : ℝ × ℝ}

/-- The shifted inversion is injective off the shifted axis. -/
lemma eq_of_outerMap_eq (hinj : Injective (axisShift r v)) {q q' : E3}
    (hq : axisDistSq (axisShift r v q) ≠ 0) (hq' : axisDistSq (axisShift r v q') ≠ 0)
    (h : outerMap r v q = outerMap r v q') : q = q' := by
  refine hinj ?_
  have h' := congrArg cylinderInversion h
  rwa [outerMap, outerMap, cylinderInversion_cylinderInversion hq,
    cylinderInversion_cylinderInversion hq'] at h'

/-- A point of the unit cylinder stays on it. -/
lemma axisDistSq_outerMap_eq_one (hr : r ≠ 0) (hr1 : r ^ 2 < 1) {q : E3}
    (h : axisDistSq q = 1) : axisDistSq (outerMap r v q) = 1 := by
  rw [outerMap_eq_of_le hr (h.symm ▸ hr1.le), axisDistSq_cylinderInversion (by rw [h]; norm_num), h,
    inv_one]

/-- The shift is good: short enough to be injective with injective differential. -/
structure IsAxisShift (r : ℝ) (v : ℝ × ℝ) : Prop where
  ne_zero : r ≠ 0
  sq_lt_one : r ^ 2 < 1
  injective : Injective (axisShift r v)
  injective_fderiv : ∀ q, Injective (fderiv ℝ (axisShift r v) q)

/-- No point of the set lies on the shifted axis. -/
def AvoidsPole (r : ℝ) (v : ℝ × ℝ) (S : Set (TangentBundle (𝓡 3) E3)) : Prop :=
  ∀ z ∈ S, axisDistSq (axisShift r v z.proj) ≠ 0

end Skein

section Glue

variable {Θ : Set (ℝ × ℝ)} {S S' : Set (TangentBundle (𝓡 3) E3)} {α β α' β' : Type}
  {P : α ⊕ β → ℝ → TangentBundle (𝓡 3) E3} {len : α ⊕ β → ℝ} {θ : α × Bool → ℝ × ℝ}
  {Q : α' ⊕ β' → ℝ → TangentBundle (𝓡 3) E3} {len' : α' ⊕ β' → ℝ} {θ' : α' × Bool → ℝ × ℝ}
  {r : ℝ} {v : ℝ × ℝ}

namespace FibreWindow.IsSpokedFamily

/-- A path lies in the set it covers. -/
lemma mem (hP : IsSpokedFamily S Θ P len θ) (k : α ⊕ β) {t : ℝ} (ht : t ∈ Icc 0 (len k)) :
    P k t ∈ S :=
  hP.cover.symm.subset (mem_iUnion.2 ⟨k, t, ht, rfl⟩)

/-- A path or loop is one of the two kinds of ends: on the cylinder or inside it. -/
lemma end_point (hP : IsSpokedFamily S Θ P len θ) (k : α ⊕ β) (b : Bool) :
    (∃ a, k = .inl a ∧ leavingPath P len (k, b) 0 = spokePoint (θ (a, b)) 0) ∨
      ∃ c, k = .inr c ∧ leavingPath P len (k, b) 0 = P k 0 ∧ axisDistSq (P k 0).proj < 1 := by
  rcases k with a | c
  · exact .inl ⟨a, rfl, by simpa using (hP.germ (a, b)).self_of_nhds⟩
  · refine .inr ⟨c, rfl, ?_, hP.loop_lt c⟩
    cases b
    · rfl
    · simpa using (hP.loop c).self_of_nhds

/-- The distance from the axis is at most one on every path. -/
lemma axisDistSq_le_one (hP : IsSpokedFamily S Θ P len θ) (hθ : ∀ x ∈ Θ, x.1 ^ 2 + x.2 ^ 2 = 1)
    (k : α ⊕ β) {t : ℝ} (ht : t ∈ Icc 0 (len k)) : axisDistSq (P k t).proj ≤ 1 := by
  have hend : ∀ b, axisDistSq (leavingPath P len (k, b) 0).proj ≤ 1 := fun b => by
    rcases hP.end_point k b with ⟨a, -, e⟩ | ⟨c, -, e, h⟩
    · rw [e, axisDistSq_spokePoint (hθ _ (hP.ends.subset (mem_range_self _))), mul_zero,
        Real.exp_zero]
    · rw [e]; exact h.le
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · simpa using hend false
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · simpa using hend true
  exact (hP.lt_one k t ⟨h0, h1⟩).le

/-- An inverted path is at distance at least one from the axis, more at inner times. -/
lemma one_le_axisDistSq_outer (hQ : IsSpokedFamily S' Θ Q len' θ')
    (hθ : ∀ x ∈ Θ, x.1 ^ 2 + x.2 ^ 2 = 1) (hv : IsAxisShift r v) (hpole : AvoidsPole r v S')
    (k : α' ⊕ β') {t : ℝ} (ht : t ∈ Icc 0 (len' k)) :
    1 ≤ axisDistSq (outerPoint r v (Q k t)).proj ∧
      (axisDistSq (Q k t).proj < 1 → 1 < axisDistSq (outerPoint r v (Q k t)).proj) := by
  have h1 : axisDistSq (Q k t).proj < 1 → 1 < axisDistSq (outerPoint r v (Q k t)).proj :=
    fun h => one_lt_axisDistSq_outerMap hv.ne_zero hv.sq_lt_one hv.injective h
      (hpole _ (hQ.mem k ht))
  refine ⟨?_, h1⟩
  rcases (hQ.axisDistSq_le_one hθ k ht).eq_or_lt with h | h
  · exact (axisDistSq_outerMap_eq_one hv.ne_zero hv.sq_lt_one h).ge
  · exact (h1 h).le

end FibreWindow.IsSpokedFamily

/-- The paths of a closure: those of the disc and the inverted ones of the other disc. -/
def closurePath (r : ℝ) (v : ℝ × ℝ) (P : α ⊕ β → ℝ → TangentBundle (𝓡 3) E3)
    (Q : α' ⊕ β' → ℝ → TangentBundle (𝓡 3) E3) :
    (α ⊕ β) ⊕ (α' ⊕ β') → ℝ → TangentBundle (𝓡 3) E3 :=
  Sum.elim P fun k τ => outerPoint r v (Q k τ)

open FibreWindow in
/-- The paths over a disc and the inverted paths over another with the same spokes can be glued. -/
theorem exists_isGluable_closurePath (hθ : ∀ x ∈ Θ, x.1 ^ 2 + x.2 ^ 2 = 1)
    (hP : IsSpokedFamily S Θ P len θ) (hQ : IsSpokedFamily S' Θ Q len' θ') (hv : IsAxisShift r v)
    (hpole : AvoidsPole r v S') :
    ∃ m, IsGluable (closurePath r v P Q) (Sum.elim len len') m ∧
      (⋃ k, closurePath r v P Q k '' Icc 0 (Sum.elim len len' k)) =
        S ∪ outerPoint r v '' S' := by
  classical
  have hleave : ∀ k b τ, leavingPath (closurePath r v P Q) (Sum.elim len len') (.inr k, b) τ =
      outerPoint r v (leavingPath Q len' (k, b) τ) := fun k b τ => by cases b <;> rfl
  have hleave' : ∀ k b τ, leavingPath (closurePath r v P Q) (Sum.elim len len') (.inl k, b) τ =
      leavingPath P len (k, b) τ := fun k b τ => by cases b <;> rfl
  -- the end on the other side at the same foot
  have hother : ∀ e : α × Bool, ∃ e' : α' × Bool, θ' e' = θ e := fun e =>
    hQ.ends.symm.subset (hP.ends.subset (mem_range_self e))
  have hother' : ∀ e : α' × Bool, ∃ e' : α × Bool, θ e' = θ' e := fun e =>
    hP.ends.symm.subset (hQ.ends.subset (mem_range_self e))
  choose f hf using hother
  choose g hg using hother'
  let m : ((α ⊕ β) ⊕ (α' ⊕ β')) × Bool → ((α ⊕ β) ⊕ (α' ⊕ β')) × Bool := fun e =>
    match e with
    | (.inl (.inl a), b) => (.inr (.inl (f (a, b)).1), (f (a, b)).2)
    | (.inl (.inr c), b) => (.inl (.inr c), !b)
    | (.inr (.inl a), b) => (.inl (.inl (g (a, b)).1), (g (a, b)).2)
    | (.inr (.inr c), b) => (.inr (.inr c), !b)
  have hgf : ∀ e, g (f e) = e := fun e => hP.ends_injective ((hg _).trans (hf e))
  have hfg : ∀ e, f (g e) = e := fun e => hQ.ends_injective ((hf _).trans (hg e))
  have hspoke : ∀ x ∈ Θ, ∀ᶠ τ in 𝓝 (0 : ℝ),
      outerPoint r v (spokePoint x τ) = spokePoint x (-τ) := fun x hx => by
    have hc : ContinuousAt (fun τ : ℝ => Real.exp (2 * τ)) 0 := by fun_prop
    filter_upwards [hc.eventually_const_lt (show r ^ 2 < Real.exp (2 * 0) by
      simpa using hv.sq_lt_one)] with τ hτ
    exact outerPoint_spokePoint hv.ne_zero (hθ x hx) hτ.le
  have hneg : Tendsto (fun τ : ℝ => -τ) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hmemQ := fun k {t : ℝ} (ht : t ∈ Icc 0 (len' k)) => hpole _ (hQ.mem k ht)
  refine ⟨m, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro (k | k)
    · exact hP.isBandPath k
    · obtain ⟨hT, hband, hinj⟩ := hQ.isBandPath k
      exact ⟨hT, fun t ht => isBandAt_outerPoint hv.injective_fderiv (hband t ht) (hmemQ k ht),
        fun s hs t ht e => hinj hs ht (eq_of_outerMap_eq hv.injective
          (hmemQ k (Ico_subset_Icc_self hs)) (hmemQ k (Ico_subset_Icc_self ht)) e)⟩
  · rintro ⟨(a | c) | (a | c), b⟩ <;> simp [m, hgf, hfg]
  · rintro ⟨(a | c) | (a | c), b⟩ <;> simp [m]
  · rintro ⟨(a | c) | (a | c), b⟩
    · filter_upwards [hneg.eventually (hQ.germ (f (a, b))), hP.germ (a, b),
        hspoke (θ (a, b)) (hP.ends.subset (mem_range_self _))] with τ h1 h2 h3
      simp only [m, hleave, hleave']
      rw [h2, h1, neg_neg, hf, h3]
    · cases b
      · simpa [m, closurePath, sub_neg_eq_add] using hP.loop c
      · filter_upwards [hneg.eventually (hP.loop c)] with τ h
        simp only [m, hleave']
        simpa [leavingPath, sub_eq_add_neg] using h.symm
    · filter_upwards [hneg.eventually (hP.germ (g (a, b))), hQ.germ (a, b),
        hneg.eventually (hspoke (θ' (a, b)) (hQ.ends.subset (mem_range_self _)))] with τ h1 h2 h3
      simp only [m, hleave, hleave']
      rw [h2, h1, neg_neg, hg, h3, neg_neg]
    · cases b
      · filter_upwards [hQ.loop c] with τ h
        simp only [m, hleave]
        simpa [leavingPath, sub_neg_eq_add] using congrArg (outerPoint r v) h
      · filter_upwards [hneg.eventually (hQ.loop c)] with τ h
        simp only [m, hleave]
        simpa [leavingPath, sub_eq_add_neg] using congrArg (outerPoint r v) h.symm
  · intro i j s hs t ht e
    rcases i with k | k <;> rcases j with l | l
    · obtain ⟨rfl, h⟩ := hP.inner k l s hs t ht e
      exact ⟨rfl, h⟩
    · exact absurd ((hP.lt_one k s hs).trans_le (hQ.one_le_axisDistSq_outer hθ hv hpole l ht).1)
        (by rw [show (P k s).proj = (outerPoint r v (Q l t)).proj from e]; exact lt_irrefl _)
    · exact absurd ((hP.axisDistSq_le_one hθ l ht).trans_lt
          ((hQ.one_le_axisDistSq_outer hθ hv hpole k (Ioo_subset_Icc_self hs)).2
            (hQ.lt_one k s hs)))
        (by rw [show (outerPoint r v (Q k s)).proj = (P l t).proj from e]; exact lt_irrefl _)
    · obtain ⟨rfl, h⟩ := hQ.inner k l s hs t ht (eq_of_outerMap_eq hv.injective
        (hmemQ k (Ioo_subset_Icc_self hs)) (hmemQ l ht) e)
      exact ⟨rfl, h⟩
  · -- the points at the ends
    have hlast : ∀ (k : α' ⊕ β') b, ∃ t ∈ Icc 0 (len' k), leavingPath Q len' (k, b) 0 = Q k t :=
      fun k b => by
        cases b
        exacts [⟨0, ⟨le_rfl, (hQ.isBandPath k).pos.le⟩, rfl⟩,
          ⟨len' k, ⟨(hQ.isBandPath k).pos.le, le_rfl⟩, by simp⟩]
    have hfirst : ∀ (k : α ⊕ β) b, ∃ t ∈ Icc 0 (len k), leavingPath P len (k, b) 0 = P k t :=
      fun k b => by
        cases b
        exacts [⟨0, ⟨le_rfl, (hP.isBandPath k).pos.le⟩, rfl⟩,
          ⟨len k, ⟨(hP.isBandPath k).pos.le, le_rfl⟩, by simp⟩]
    have hfoot : ∀ x ∈ Θ, (outerPoint r v (spokePoint x 0)).proj = (spokePoint x 0).proj :=
      fun x hx => by
        rw [outerPoint_spokePoint hv.ne_zero (hθ x hx) (by simpa using hv.sq_lt_one.le), neg_zero]
    have hd1 : ∀ x ∈ Θ, axisDistSq (spokePoint x 0).proj = 1 := fun x hx => by
      rw [axisDistSq_spokePoint (hθ x hx), mul_zero, Real.exp_zero]
    have hinj : ∀ {x y : ℝ × ℝ}, (spokePoint x 0).proj = (spokePoint y 0).proj → x = y :=
      fun {x y} h => by simpa [spokePoint, planeProj, Prod.ext_iff] using congrArg planeProj h
    -- the position of an end
    have hpos : ∀ e : ((α ⊕ β) ⊕ (α' ⊕ β')) × Bool,
        (∃ x ∈ Θ, (leavingPath (closurePath r v P Q) (Sum.elim len len') e 0).proj =
            (spokePoint x 0).proj ∧ ((∃ a, e.1 = .inl (.inl a) ∧ θ (a, e.2) = x) ∨
              ∃ a, e.1 = .inr (.inl a) ∧ θ' (a, e.2) = x)) ∨
          (∃ c, e.1 = .inl (.inr c) ∧ (leavingPath (closurePath r v P Q) (Sum.elim len len') e
            0).proj = (P (.inr c) 0).proj) ∨
          ∃ c, e.1 = .inr (.inr c) ∧ (leavingPath (closurePath r v P Q) (Sum.elim len len') e
            0).proj = (outerPoint r v (Q (.inr c) 0)).proj := by
      rintro ⟨k | k, b⟩
      · rcases hP.end_point k b with ⟨a, rfl, e⟩ | ⟨c, rfl, e, -⟩
        · exact .inl ⟨_, hP.ends.subset (mem_range_self (a, b)), by rw [hleave', e],
            .inl ⟨a, rfl, rfl⟩⟩
        · exact .inr (.inl ⟨c, rfl, by rw [hleave', e]⟩)
      · rcases hQ.end_point k b with ⟨a, rfl, e⟩ | ⟨c, rfl, e, -⟩
        · refine .inl ⟨_, hQ.ends.subset (mem_range_self (a, b)), ?_, .inr ⟨a, rfl, rfl⟩⟩
          rw [hleave, e]
          exact hfoot _ (hQ.ends.subset (mem_range_self _))
        · exact .inr (.inr ⟨c, rfl, by rw [hleave, e]⟩)
    have hltP : ∀ c, axisDistSq (P (.inr c) 0).proj < 1 := hP.loop_lt
    have hgtQ : ∀ c, 1 < axisDistSq (outerPoint r v (Q (.inr c) 0)).proj := fun c =>
      (hQ.one_le_axisDistSq_outer hθ hv hpole _ ⟨le_rfl, (hQ.isBandPath _).pos.le⟩).2
        (hQ.loop_lt c)
    intro e e' he
    rcases hpos e with ⟨x, hx, h, hk⟩ | ⟨c, hk, h⟩ | ⟨c, hk, h⟩ <;>
      rcases hpos e' with ⟨x', hx', h', hk'⟩ | ⟨c', hk', h'⟩ | ⟨c', hk', h'⟩ <;>
      rw [h, h'] at he
    · obtain rfl := hinj he
      obtain ⟨k, b⟩ := e
      obtain ⟨k', b'⟩ := e'
      rcases hk with ⟨a, rfl, ha⟩ | ⟨a, rfl, ha⟩ <;>
        rcases hk' with ⟨a', rfl, ha'⟩ | ⟨a', rfl, ha'⟩
      · cases hP.ends_injective (ha'.trans ha.symm); exact .inl rfl
      · right
        have h2 : (a', b') = f (a, b) := hQ.ends_injective (ha'.trans (ha.symm.trans (hf _).symm))
        simp [m, ← h2]
      · right
        have h2 : (a', b') = g (a, b) := hP.ends_injective (ha'.trans (ha.symm.trans (hg _).symm))
        simp [m, ← h2]
      · cases hQ.ends_injective (ha'.trans ha.symm); exact .inl rfl
    · exact absurd (he ▸ hd1 x hx) (hltP c').ne
    · exact absurd (he ▸ hd1 x hx) (hgtQ c').ne'
    · exact absurd (he ▸ hd1 x' hx') (hltP c).ne
    · obtain ⟨k', b'⟩ := e'
      obtain ⟨k, b⟩ := e
      simp only at hk hk'
      subst hk hk'
      obtain ⟨hcc, -⟩ := hP.loop_ends c (.inr c') 0 ⟨le_rfl, (hP.isBandPath _).pos.le⟩ he
      cases hcc
      cases b <;> cases b' <;> simp [m]
    · exact absurd (he ▸ hltP c) (not_lt.2 (hgtQ c').le)
    · exact absurd (he ▸ hd1 x' hx') (hgtQ c).ne'
    · exact absurd (he.symm ▸ hltP c') (not_lt.2 (hgtQ c).le)
    · obtain ⟨k', b'⟩ := e'
      obtain ⟨k, b⟩ := e
      simp only at hk hk'
      subst hk hk'
      obtain ⟨hcc, -⟩ := hQ.loop_ends c (.inr c') 0 ⟨le_rfl, (hQ.isBandPath _).pos.le⟩
        (eq_of_outerMap_eq hv.injective (hmemQ _ ⟨le_rfl, (hQ.isBandPath _).pos.le⟩)
          (hmemQ _ ⟨le_rfl, (hQ.isBandPath _).pos.le⟩) he)
      cases hcc
      cases b <;> cases b' <;> simp [m]
  · rw [hP.cover, hQ.cover, image_iUnion, iUnion_sum]
    congr 1
    exact iUnion_congr fun k => by rw [image_image]; rfl

open FibreWindow in
/-- A link made up of the paths of a closure has immersed shadow, and its half turns are the sum
of those of the paths. -/
theorem closurePath_immersed_and_halfTurns [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    (hθ : ∀ x ∈ Θ, x.1 ^ 2 + x.2 ^ 2 = 1)
    (hP : IsSpokedFamily S Θ P len θ) (hQ : IsSpokedFamily S' Θ Q len' θ') (hv : IsAxisShift r v)
    (hpole : AvoidsPole r v S') {C : FramedLink (𝓡 3) E3}
    (hC : C.support = S ∪ outerPoint r v '' S') :
    (∀ i t, C.shadowVelocity 𝓘(ℝ, ℝ × ℝ) planeProj i t ≠ 0) ∧
      ∀ w : TurnForms (standardOrientation 3), (halfTurns 𝓘(ℝ, ℝ × ℝ) w planeProj C : ℝ) =
        (∑ k, framingTurn 𝓘(ℝ, ℝ × ℝ) w planeProj (P k) 0 (len k)) +
          ∑ k, framingTurn 𝓘(ℝ, ℝ × ℝ) w planeProj (fun τ => outerPoint r v (Q k τ)) 0
            (len' k) := by
  obtain ⟨m, hG, hU⟩ := exists_isGluable_closurePath hθ hP hQ hv hpole
  rw [← hU] at hC
  have hsh : ∀ k, ∀ t ∈ Icc 0 (Sum.elim len len' k),
      IsShadowBandAt 𝓘(ℝ, ℝ × ℝ) planeProj (closurePath r v P Q k) t := by
    rintro (k | k) t ht
    exacts [hP.shadow k t ht,
      isShadowBandAt_outerPoint hv.injective_fderiv (hQ.shadow k t ht) (hpole _ (hQ.mem k ht))]
  set R := closurePath r v P Q
  set T := Sum.elim len len'
  -- near every time a path stays in the link
  have hstay : ∀ k, ∀ t ∈ Icc 0 (T k), ∀ᶠ τ in 𝓝 t, R k τ ∈ C.support := by
    have hneg : Tendsto (fun τ : ℝ => -τ) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have hmem : ∀ k, ∀ t ∈ Icc 0 (T k), R k t ∈ C.support := fun k t ht =>
      hC.symm.subset (mem_iUnion.2 ⟨k, t, ht, rfl⟩)
    have hend : ∀ e, ∀ᶠ τ in 𝓝 (0 : ℝ), leavingPath R T e τ ∈ C.support := fun e => by
      have hin : ∀ e', ∀ τ ∈ Icc 0 (T e'.1), leavingPath R T e' τ ∈ C.support := by
        rintro ⟨k, b⟩ τ hτ
        cases b
        exacts [hmem k τ hτ, hmem k (T k - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩]
      filter_upwards [hG.join e, gt_mem_nhds (hG.isBandPath e.1).pos,
        lt_mem_nhds (neg_neg_of_pos (hG.isBandPath (m e).1).pos)] with τ h1 h2 h3
      rcases le_or_gt 0 τ with h | h
      · exact hin e τ ⟨h, h2.le⟩
      · rw [← h1]
        exact hin (m e) (-τ) ⟨by linarith, by linarith⟩
    intro k t ht
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · exact hend (k, false)
    rcases eq_or_lt_of_le ht.2 with rfl | h1
    · have hs : Tendsto (fun τ : ℝ => T k - τ) (𝓝 (T k)) (𝓝 0) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      filter_upwards [hs.eventually (hend (k, true))] with τ hτ
      simpa using hτ
    · exact (eventually_of_mem (Ioo_mem_nhds h0 h1) fun τ hτ => hmem k τ (Ioo_subset_Icc_self hτ))
  have him : ∀ i t, C.shadowVelocity 𝓘(ℝ, ℝ × ℝ) planeProj i t ≠ 0 := by
    intro i x
    obtain ⟨k, t, ht, e⟩ := mem_iUnion.1 (hC.subset (mem_iUnion.2 ⟨i, x, rfl⟩))
    have hb := hsh k t ht
    set c : ℝ → E3 := fun τ => (R k τ).proj
    have hc : ContMDiffAt 𝓘(ℝ) (𝓡 3) ∞ c t :=
      ((Bundle.contMDiff_proj (TangentSpace (𝓡 3) : E3 → Type _)) _).comp t hb.band.smooth
    obtain ⟨j, u, hu, -, hue⟩ := C.exists_local_reparam (c := c) hc
      (hb.band.independent.ne_zero (0 : Fin 2))
      ((hstay k t ht).mono fun τ hτ => ⟨_, hτ, rfl⟩)
    obtain ⟨rfl, n, hn⟩ := C.isFramedLinkBand.injective i j x (u t)
      ((congrArg TotalSpace.proj e).symm.trans hue.self_of_nhds.symm)
    intro h0
    refine hb.shadow ?_
    have he : (fun τ => C.curve i (u τ + (-n : ℤ))) =ᶠ[𝓝 t] c := hue.mono fun τ hτ =>
      (by simpa using (C.periodic_curve i).int_mul (-n) (u τ) : C.curve i (u τ + (-n : ℤ)) =
        C.curve i (u τ)).trans hτ
    have hvel := curveVelocity_comp (I := 𝓡 3) (γ := C.curve i) (h := fun τ => u τ + (-n : ℤ))
      (t := t) ((C.contMDiff_curve i).mdifferentiableAt (by simp))
      ((hu.differentiableAt (by simp)).add_const _)
    have hc' : curveVelocity (𝓡 3) c t =
        curveVelocity (𝓡 3) (C.curve i ∘ fun τ => u τ + (-n : ℤ)) t := by
      simp only [curveVelocity]
      erw [← he.mfderiv_eq (I := 𝓘(ℝ)) (I' := 𝓡 3)]
      rfl
    have hx : u t + (-n : ℤ) = x := by push_cast; linarith
    rw [shadowVelocity_eq_differential contDiff_planeProj.contMDiff] at h0
    have h0' : planeProj (curveVelocity (𝓡 3) (C.curve i) x : E3) = 0 :=
      (differential_planeProj _ _).symm.trans h0
    refine (differential_planeProj _ (curveVelocity (𝓡 3) c t : E3)).trans ?_
    rw [show (curveVelocity (𝓡 3) c t : E3) =
      deriv (fun τ => u τ + (-n : ℤ)) t • (curveVelocity (𝓡 3) (C.curve i) x : E3) by
        rw [hc', hvel, hx]]
    simp only [planeProj, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0'
    exact Prod.ext (mul_eq_zero_of_right _ h0'.1) (mul_eq_zero_of_right _ h0'.2)
  refine ⟨him, fun w => ?_⟩
  rw [halfTurns_eq_sum_pieces isLineFibred_planeProj him (fun k => (hG.isBandPath k).pos) hsh hC
    hG.inner, Fintype.sum_sum_type]
  rfl

open FibreWindow in
/-- If neither disc has a crossing, nor has the closure. -/
theorem injOn_planeProj_closure (hθ : ∀ x ∈ Θ, x.1 ^ 2 + x.2 ^ 2 = 1)
    (hP : IsSpokedFamily S Θ P len θ) (hQ : IsSpokedFamily S' Θ Q len' θ') (hv : IsAxisShift r v)
    (hpole : AvoidsPole r v S') (hS : InjOn planeProj (TotalSpace.proj '' S))
    (hS' : InjOn planeProj (TotalSpace.proj '' S')) :
    InjOn planeProj (TotalSpace.proj '' (S ∪ outerPoint r v '' S')) := by
  have hfoot : ∀ {T : Set (TangentBundle (𝓡 3) E3)} {γ δ : Type}
      {R : γ ⊕ δ → ℝ → TangentBundle (𝓡 3) E3} {l : γ ⊕ δ → ℝ} {ψ : γ × Bool → ℝ × ℝ},
      IsSpokedFamily T Θ R l ψ → ∀ z ∈ T,
        axisDistSq z.proj ≤ 1 ∧ (axisDistSq z.proj = 1 → ∃ x ∈ Θ, z = spokePoint x 0) := by
    intro T γ δ R l ψ hR z hz
    obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 (hR.cover.subset hz)
    refine ⟨hR.axisDistSq_le_one hθ k ht, fun h1 => ?_⟩
    obtain ⟨b, hb⟩ : ∃ b, leavingPath R l (k, b) 0 = R k t := by
      rcases eq_or_lt_of_le ht.1 with rfl | h0
      · exact ⟨false, rfl⟩
      rcases eq_or_lt_of_le ht.2 with rfl | h2
      · exact ⟨true, by simp⟩
      exact absurd h1 (hR.lt_one k t ⟨h0, h2⟩).ne
    rcases hR.end_point k b with ⟨a, -, e⟩ | ⟨c, -, e, h⟩
    · exact ⟨_, hR.ends.subset (mem_range_self _), hb.symm.trans e⟩
    · rw [← hb, e] at h1
      exact absurd h1 h.ne
  have hcross : ∀ z ∈ S, ∀ q ∈ S', planeProj z.proj = planeProj (outerPoint r v q).proj →
      z.proj = (outerPoint r v q).proj := by
    intro z hz q hq h
    obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 (hQ.cover.subset hq)
    obtain ⟨h1, h2⟩ := hQ.one_le_axisDistSq_outer hθ hv hpole k ht
    have hd : axisDistSq z.proj = axisDistSq (outerPoint r v (Q k t)).proj := by
      simp only [planeProj, Prod.ext_iff] at h
      simp only [axisDistSq, h.1, h.2]
    obtain ⟨hz1, hz2⟩ := hfoot hP z hz
    obtain ⟨hq1, hq2⟩ := hfoot hQ _ hq
    obtain ⟨x, hx, rfl⟩ := hz2 (le_antisymm hz1 (hd ▸ h1))
    obtain ⟨y, hy, e⟩ := hq2 <| hq1.eq_or_lt.resolve_right fun hlt => by
      linarith [h2 hlt]
    rw [e, outerPoint_spokePoint hv.ne_zero (hθ y hy) (by simpa using hv.sq_lt_one.le),
      neg_zero] at h ⊢
    simp only [spokePoint, planeProj, Prod.ext_iff] at h
    simp at h
    rw [Prod.ext h.1 h.2]
  rintro _ ⟨z, hz | ⟨q, hq, rfl⟩, rfl⟩ _ ⟨z', hz' | ⟨q', hq', rfl⟩, rfl⟩ h
  · exact hS (mem_image_of_mem _ hz) (mem_image_of_mem _ hz') h
  · exact hcross z hz q' hq' h
  · exact (hcross z' hz' q hq h.symm).symm
  · exact congrArg (outerMap r v) (hS' (mem_image_of_mem _ hq) (mem_image_of_mem _ hq')
      (planeProj_eq_of_outerMap hv.injective (hpole q hq) (hpole q' hq') h))

end Glue

end Canon

end
