/-
The order of the ends of lines across a line.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.Rays
import Canon.Surface.ConjugacyProblem.Proofs.Twist.Crossing

/-!
# The order of ends across a line

Lines across a line `L` which are pairwise in general position have ends on one side of `L`.
Such an end is not behind another line if it is not on the side of the backward end of `L`
there.  Of two ends one is not behind the other line, and the relation is transitive.

Route: the parts of the lines beyond `L` are rays which meet at most once, each changing its side
of the other there, as in `Canon.Lemmas.NormalSurfaces.Conjugacy.Rays`; the upper side of a line
is the one of the forward end of `L`.

## Main definitions

* `NormalSurfaces.Conjugacy.IsGeneralPair`: two lines across a line in general position.

## Main results

* `NormalSurfaces.Conjugacy.not_behind_or_not_behind`
* `NormalSurfaces.Conjugacy.not_behind_trans`
-/

noncomputable section

open Set Function Filter Surface Topology Canon
open scoped Manifold ContDiff Pointwise

namespace NormalSurfaces.Conjugacy

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {E : Type} [TopologicalSpace E] {p : E → F}

/-- Two lines across `L` in general position: over one curve or in position, without a common
point on `L` unless equal, and neither kept by a power of the transformation of the other. -/
structure IsGeneralPair (L X Y : Line p) : Prop where
  /-- Over one curve, or in position. -/
  position : X.curve = Y.curve ∨ InPosition X Y
  /-- No common point on `L` unless equal. -/
  triple : ∀ u ∈ L.range, u ∈ X.range → u ∈ Y.range → X.range = Y.range
  /-- No common end. -/
  move : X.range ≠ Y.range → ∀ j : ℤ, j ≠ 0 →
    X.elt ^ j • Y.lift 0 ∉ Y.range ∧ Y.elt ^ j • X.lift 0 ∉ X.range

/-- General position is symmetric. -/
theorem IsGeneralPair.symm {L X Y : Line p} (h : IsGeneralPair L X Y) : IsGeneralPair L Y X :=
  ⟨h.position.imp Eq.symm InPosition.symm, fun u hu hy hx => (h.triple u hu hx hy).symm,
    fun hne j hj => (h.move (Ne.symm hne) j hj).symm⟩

/-- The part of a line across `L` beyond the crossing on the side `b` of `L`, continued back: a
parametrisation by signed periods on which `g` is the step forward. -/
private structure IsRay (L : Line p) (σ : E → Bool) (b : Bool) (X : Line p)
    (g : Canon.deckTransformations p) (a : ℝ) (r : ℝ → E) : Prop where
  affine : ∃ t e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ u, r u = X.lift (t + e * u)
  apply_zero : r 0 = L.lift a
  pos : ∀ u, 0 < u → r u ∉ L.range ∧ σ (r u) = b
  neg : ∀ u, u < 0 → r u ∉ L.range ∧ σ (r u) = !b
  orbit : ∀ n : ℕ, g ^ n • r 0 = r n

/-- The side of `X` with the forward end of `L`, as a side function, `L` crossing at `a`. -/
private structure IsUpperSide (L X : Line p) (a : ℝ) (τ : E → Bool) : Prop where
  off : ∀ y ∈ X.range, τ y = false
  const : ∀ {S : Set E}, IsPreconnected S → Disjoint S X.range →
    ∀ {u v}, u ∈ S → v ∈ S → τ u = τ v
  flip : ∀ {Y : Line p}, X.curve.IsTransverse Y.curve → ∀ {x t z : ℝ}, x < t → t < z →
    Y.lift t ∈ X.range → (∀ s ∈ Icc x z, Y.lift s ∈ X.range → s = t) →
      τ (Y.lift x) ≠ τ (Y.lift z)
  mem_iff : ∀ s, L.lift s ∈ X.range ↔ s = a
  above : ∀ s, a < s → τ (L.lift s) = true
  below : ∀ s, s < a → τ (L.lift s) = false
  ends : ∀ h : Canon.deckTransformations p, (∀ j : ℤ, j ≠ 0 → h ^ j • X.lift 0 ∉ X.range) →
    ∃ β : Bool, (¬ SameEnds X.range h L.elt⁻¹ ↔ β = true) ∧
      ∀ u, ∀ᶠ n : ℕ in atTop, h ^ n • u ∉ X.range ∧ τ (h ^ n • u) = β

variable [T2Space F] [IsManifold (𝓡 2) ∞ F] [ConnectedSpace F] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] (o : ManifoldOrientation (𝓡 2) F) (hp : IsCoveringMap p)
  (hps : Surjective p)
include o hp hps

/-- The upper side of a line across `L`. -/
private theorem exists_isUpperSide {L X : Line p} (hX : InPosition L X)
    (hXL : (L.range ∩ X.range).Nonempty) : ∃ a τ, IsUpperSide L X a τ := by
  classical
  obtain ⟨_, ⟨a, rfl⟩, haX⟩ := hXL
  obtain ⟨σ, hσ⟩ := exists_isSide o hp X
  obtain ⟨b, habove, hbelow, -, hinv⟩ := hX.symm.exists_eventually o hp hps hσ haX
  refine ⟨a, fun y => decide (y ∉ X.range ∧ σ y = b), fun y hy => by simp [hy],
    fun {S} hS hdis {u v} hu hv => ?_, fun {Y} htr {x t z} hxt htz ht honly => ?_,
    fun s => ⟨fun hs => hX.symm.eq_of_mem o hp hps hs haX, fun hs => hs ▸ haX⟩,
    fun s hs => by simp [habove s hs], fun s hs => ?_, fun h hh => ?_⟩
  · simp [disjoint_left.1 hdis hu, disjoint_left.1 hdis hv, hσ.const hS hdis hu hv]
  · have hne := hσ.flip X.proj htr Y.proj hxt htz ht honly
    have hx : Y.lift x ∉ X.range := fun h =>
      hxt.ne (honly x (left_mem_Icc.2 (hxt.trans htz).le) h)
    have hz : Y.lift z ∉ X.range := fun h =>
      htz.ne' (honly z (right_mem_Icc.2 (hxt.trans htz).le) h)
    revert hne
    cases σ (Y.lift x) <;> cases σ (Y.lift z) <;> cases b <;> simp [hx, hz]
  · simp [hbelow s hs]
  · obtain ⟨b', hb'⟩ := hσ.exists_eventually hh (X.smul_lift_zero_mem hp)
    refine ⟨decide (b' = b), ?_, fun u => (hb' u).mono fun n hn => ⟨hn.1, by simp [hn]⟩⟩
    rw [hσ.sameEnds_iff hb' hinv]
    cases b <;> cases b' <;> simp

/-- The ray of a line across `L` on the side where `g` ends. -/
private theorem exists_isRay {L X : Line p} {σ : E → Bool} (hσ : IsSide p L.lift σ)
    (hX : InPosition L X) {g : Canon.deckTransformations p} (hg : g = X.elt ∨ g = X.elt⁻¹)
    {a : ℝ} (ha : L.lift a ∈ X.range) :
    ∃ b r, IsRay L σ b X g a r ∧ ∀ u, ∀ᶠ n : ℕ in atTop, g ^ n • u ∉ L.range ∧
      σ (g ^ n • u) = b := by
  obtain ⟨t, ht⟩ := ha
  obtain ⟨b, hpos, hneg, hfwd, hbwd⟩ :=
    hX.exists_eventually o hp hps hσ (t := t) (ht ▸ mem_range_self a)
  rcases hg with rfl | rfl
  · refine ⟨b, fun u => X.lift (t + u), ⟨⟨t, 1, .inl rfl, fun u => by simp⟩, by simpa using ht,
      fun u hu => hpos _ (by linarith), fun u hu => hneg _ (by linarith), fun n => ?_⟩, hfwd⟩
    rw [← zpow_natCast, ← X.lift_add_int]
    simp
  · refine ⟨!b, fun u => X.lift (t - u), ⟨⟨t, -1, .inr rfl, fun u => by simp [sub_eq_add_neg]⟩,
      by simpa using ht, fun u hu => hneg _ (by linarith),
      fun u hu => by simpa using hpos _ (by linarith), fun n => ?_⟩, hbwd⟩
    rw [← zpow_natCast, inv_zpow', ← X.lift_add_int]
    simp [sub_eq_add_neg]

variable {L X Y : Line p} {σ : E → Bool} {b : Bool} {g h : Canon.deckTransformations p}
  {a a' : ℝ} {r r' : ℝ → E} {τ τ' : E → Bool}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] [ConnectedSpace F] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] o hp hps in
/-- A ray runs over the whole line. -/
private theorem IsRay.range_eq (hr : IsRay L σ b X g a r) : range r = X.range := by
  obtain ⟨t, e, he, hr⟩ := hr.affine
  refine Subset.antisymm (range_subset_iff.2 fun u => ⟨_, (hr u).symm⟩)
    (range_subset_iff.2 fun s => ⟨e * (s - t), ?_⟩)
  rw [hr, ← mul_assoc]
  rcases he with rfl | rfl <;> simp

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] [ConnectedSpace F] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] o hp hps in
/-- A ray is continuous. -/
private theorem IsRay.continuous (hr : IsRay L σ b X g a r) : Continuous r := by
  obtain ⟨t, e, -, hr⟩ := hr.affine
  exact (X.lift.continuous.comp (by fun_prop : Continuous fun u => t + e * u)).congr
    fun u => (hr u).symm

/-- Lines of a general pair which differ meet at most once, and then transversally. -/
private theorem meet_unique (hXY : IsGeneralPair L X Y) (hne : X.range ≠ Y.range)
    (hr : IsRay L σ b Y g a r) {u v : ℝ} (hu : r u ∈ X.range) (hv : r v ∈ X.range) :
    u = v ∧ X.curve.IsTransverse Y.curve := by
  obtain ⟨t, e, he, hr'⟩ := hr.affine
  rcases hXY.position with hc | hpos
  · exact absurd (Line.range_eq_of_mem hp (L := Y) (L' := X) hc ⟨_, (hr' u).symm⟩ hu) hne
  · rw [hr'] at hu hv
    have h1 := hpos.eq_of_mem o hp hps hu hv
    exact ⟨by rcases he with rfl | rfl <;> linarith, hpos.transverse⟩

/-- A ray keeps its side up to the meeting and has the other after it. -/
private theorem side_along (hXY : IsGeneralPair L X Y) (hne : X.range ≠ Y.range)
    (hr : IsRay L σ b Y g a r) (hτ : IsUpperSide L X a' τ) :
    ((∀ u, 0 < u → r u ∉ X.range) → ∀ u, 0 ≤ u → τ (r u) = τ (r 0)) ∧
    ∀ v, 0 < v → r v ∈ X.range → (∀ w, 0 ≤ w → w < v → τ (r w) = τ (r 0)) ∧
      ∀ w, v < w → τ (r w) = !τ (r 0) := by
  have h0 : r 0 ∉ X.range := fun h => hne (hXY.triple _ (hr.apply_zero ▸ mem_range_self a) h
    (hr.range_eq ▸ mem_range_self 0))
  have hconst : ∀ {J : Set ℝ}, IsPreconnected J → (∀ w ∈ J, r w ∉ X.range) →
      ∀ {u v}, u ∈ J → v ∈ J → τ (r u) = τ (r v) := fun {J} hJ hoff {u v} hu hv =>
    hτ.const (hJ.image _ hr.continuous.continuousOn)
      (disjoint_left.2 fun _ ⟨w, hw, e⟩ => e ▸ hoff w hw) (mem_image_of_mem _ hu)
      (mem_image_of_mem _ hv)
  refine ⟨fun hoff u hu => hconst isPreconnected_Ici (fun w (hw : (0 : ℝ) ≤ w) =>
    hw.eq_or_lt.elim (· ▸ h0) (hoff w)) hu (self_mem_Ici), fun v hv0 hv => ?_⟩
  have honly : ∀ w, r w ∈ X.range → w = v := fun w hw => (meet_unique o hp hps hXY hne hr hw hv).1
  refine ⟨fun w hw hwv => hconst isPreconnected_Iio (fun s (hs : s < v) h => hs.ne (honly s h))
    hwv hv0, fun w hw => Bool.eq_not.2 ?_⟩
  obtain ⟨t, e, he, hr'⟩ := hr.affine
  have htr := (meet_unique o hp hps hXY hne hr hv hv).2
  have hmem : ∀ s, Y.lift s ∈ X.range → s = t + e * v := fun s hs => by
    have hs' : r (e * (s - t)) = Y.lift s := by
      rw [hr', ← mul_assoc]
      rcases he with rfl | rfl <;> simp
    rw [← honly _ (hs'.symm ▸ hs), ← mul_assoc]
    rcases he with rfl | rfl <;> simp
  rw [hr' w, hr' 0]
  rcases he with rfl | rfl
  · exact (hτ.flip htr (by linarith) (by linarith) (hr' v ▸ hv) fun s _ => hmem s).symm
  · exact hτ.flip htr (by linarith) (by linarith) (hr' v ▸ hv) fun s _ => hmem s

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] [ConnectedSpace F] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] o hp hps in
/-- A meeting beyond `L` on one ray is one on the other. -/
private theorem pos_of_meet (hr : IsRay L σ b X g a r) (hr' : IsRay L σ b Y h a' r') {u v : ℝ}
    (hu : 0 < u) (huv : r u = r' v) : 0 < v := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · have h1 := (hr.pos u hu).2
    rw [huv, (hr'.neg v hv).2] at h1
    cases b <;> simp at h1
  · exact absurd (huv ▸ hr'.apply_zero ▸ mem_range_self a') (hr.pos u hu).1
  · exact hv

/-- Whether the end of `h` is not behind `X`, read on its ray. -/
private theorem endsUpper_iff (hXY : IsGeneralPair L X Y) (hne : X.range ≠ Y.range)
    (hτ : IsUpperSide L X a τ) (hr' : IsRay L σ b Y h a' r') (hh : h = Y.elt ∨ h = Y.elt⁻¹) :
    EndsUpper r' τ ↔ ¬ SameEnds X.range h L.elt⁻¹ := by
  obtain ⟨β, hβ, hev⟩ := hτ.ends h fun j hj => by
    rcases hh with rfl | rfl
    · exact (hXY.move hne j hj).2
    · rw [inv_zpow']
      exact (hXY.move hne (-j) (by omega)).2
  rw [hβ]
  obtain ⟨hno, hyes⟩ := side_along o hp hps hXY hne hr' hτ
  obtain ⟨T, c, hT⟩ : ∃ T c, ∀ w, T ≤ w → τ (r' w) = c := by
    by_cases hm : ∀ u, 0 < u → r' u ∉ X.range
    · exact ⟨0, _, hno hm⟩
    · push Not at hm
      obtain ⟨v, hv0, hv⟩ := hm
      exact ⟨v + 1, _, fun w hw => (hyes v hv0 hv).2 w (by linarith)⟩
  obtain ⟨n, hn, hTn⟩ := ((hev (r' 0)).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop T)).exists
  have hc : c = β := by
    rw [← hn.2, hr'.orbit, hT n hTn]
  refine ⟨fun ⟨T', hT'⟩ => ?_, fun hβ' => ⟨T, fun w hw => (hT w hw).trans (hc.trans hβ')⟩⟩
  rw [← hc, ← hT (max T T') (le_max_left _ _)]
  exact hT' _ (le_max_right _ _)

/-- Rays from ordered points are a pair in the sense of `RayPair`. -/
private theorem rayPair (hXY : IsGeneralPair L X Y) (hne : X.range ≠ Y.range)
    (hτ : IsUpperSide L X a τ) (hτ' : IsUpperSide L Y a' τ') (hr : IsRay L σ b X g a r)
    (hr' : IsRay L σ b Y h a' r') (haa : a < a') : RayPair r r' τ τ' := by
  have h0 : τ' (r 0) = false := by rw [hr.apply_zero]; exact hτ'.below a haa
  have h0' : τ (r' 0) = true := by rw [hr'.apply_zero]; exact hτ.above a' haa
  obtain ⟨hno, hyes⟩ := side_along o hp hps hXY hne hr' hτ
  obtain ⟨hno', hyes'⟩ := side_along o hp hps hXY.symm (Ne.symm hne) hr hτ'
  refine ⟨fun u => hτ.off _ (hr.range_eq ▸ mem_range_self u), ?_⟩
  by_cases hm : ∃ u, 0 < u ∧ r u ∈ Y.range
  · obtain ⟨u, hu, hmem⟩ := hm
    obtain ⟨v, hv⟩ := (hr'.range_eq.symm ▸ hmem : r u ∈ range r')
    have hv0 := pos_of_meet hr hr' hu hv.symm
    obtain ⟨h1, h2⟩ := hyes' u hu hmem
    obtain ⟨h3, h4⟩ := hyes v hv0 (hv ▸ hr.range_eq ▸ mem_range_self u)
    exact .inr ⟨u, v, hu.le, hv0.le, hv.symm, fun w hw hwu => (h1 w hw hwu).trans h0,
      fun w hw => by rw [h2 w hw, h0]; rfl, fun w hw hwv => (h3 w hw hwv).trans h0',
      fun w hw => by rw [h4 w hw, h0']; rfl⟩
  · have hm' : ∀ v, 0 < v → r' v ∉ X.range := fun v hv hmem => by
      obtain ⟨u, hu⟩ := (hr.range_eq.symm ▸ hmem : r' v ∈ range r)
      exact hm ⟨u, pos_of_meet hr' hr hv hu.symm,
        hu ▸ hr'.range_eq ▸ mem_range_self v⟩
    exact .inl fun u hu => ⟨(hno' (fun w hw h => hm ⟨w, hw, h⟩) u hu).trans h0,
      (hno hm' u hu).trans h0'⟩

omit o hp hps [T2Space F] [IsManifold (𝓡 2) ∞ F] [ConnectedSpace F] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] in
/-- Different lines of a general pair cross `L` at different points. -/
private theorem ne_of_range_ne (hXY : IsGeneralPair L X Y) (hne : X.range ≠ Y.range)
    (hτ : IsUpperSide L X a τ) (hτ' : IsUpperSide L Y a' τ') : a ≠ a' := fun h =>
  hne (hXY.triple _ (mem_range_self a) ((hτ.mem_iff a).2 rfl) (h ▸ (hτ'.mem_iff a').2 rfl))

/-- Of two different lines exactly one ends above the other. -/
private theorem endsUpper_or (hXY : IsGeneralPair L X Y) (hne : X.range ≠ Y.range)
    (hτ : IsUpperSide L X a τ) (hτ' : IsUpperSide L Y a' τ') (hr : IsRay L σ b X g a r)
    (hr' : IsRay L σ b Y h a' r') : EndsUpper r' τ ↔ ¬ EndsUpper r τ' := by
  rcases (ne_of_range_ne hXY hne hτ hτ').lt_or_gt with h | h
  · exact (rayPair o hp hps hXY hne hτ hτ' hr hr' h).upper_iff
  · exact iff_not_comm.1 (rayPair o hp hps hXY.symm (Ne.symm hne) hτ' hτ hr' hr h).upper_iff

omit o hp hps [T2Space F] [IsManifold (𝓡 2) ∞ F] [ConnectedSpace F] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] in
/-- The end of a line is not behind a line with the same points. -/
private theorem not_sameEnds_of_range_eq (hh : h = Y.elt ∨ h = Y.elt⁻¹)
    (hXY : X.range = Y.range) (k : Canon.deckTransformations p) :
    ¬ SameEnds X.range h k := fun hs => by
  obtain ⟨n, hn⟩ := (hs (Y.lift 0) (Y.lift 0)).exists
  refine hn.source_mem ?_
  rw [hXY]
  rcases hh with rfl | rfl
  · rw [← zpow_natCast, ← Y.lift_add_int]
    exact mem_range_self _
  · rw [← zpow_natCast, inv_zpow', ← Y.lift_add_int]
    exact mem_range_self _

/-- Rays over the same points end on the same sides. -/
private theorem endsUpper_congr {Z : Line p} {k : Canon.deckTransformations p} {a'' : ℝ}
    {r'' : ℝ → E} (hXY : IsGeneralPair L X Y) (hXZ : IsGeneralPair L X Z)
    (hYZ : Y.range = Z.range) (hne : X.range ≠ Y.range) (hτ : IsUpperSide L X a τ)
    (hr' : IsRay L σ b Y h a' r') (hr'' : IsRay L σ b Z k a'' r'') (ha : a' = a'') :
    EndsUpper r' τ ↔ EndsUpper r'' τ := by
  have hval : ∀ {Z : Line p} {k : Canon.deckTransformations p} {r'' : ℝ → E},
      IsGeneralPair L X Z → X.range ≠ Z.range → IsRay L σ b Z k a' r'' →
      (EndsUpper r'' τ ↔ ((¬ ∃ y ∈ X.range, y ∈ Z.range ∧ y ∉ L.range ∧ σ y = b) ↔
        τ (L.lift a') = true)) := fun {Z k r''} hXZ hne hr'' => by
    obtain ⟨hno, hyes⟩ := side_along o hp hps hXZ hne hr'' hτ
    rw [hr''.apply_zero] at hno hyes
    by_cases hm : ∀ u, 0 < u → r'' u ∉ X.range
    · have hM : ¬ ∃ y ∈ X.range, y ∈ Z.range ∧ y ∉ L.range ∧ σ y = b := by
        rintro ⟨y, hyX, hyZ, hyL, hy⟩
        obtain ⟨u, rfl⟩ := hr''.range_eq.symm ▸ hyZ
        rcases lt_trichotomy u 0 with hu | rfl | hu
        · rw [(hr''.neg u hu).2] at hy
          cases b <;> simp at hy
        · exact hyL (hr''.apply_zero ▸ mem_range_self a')
        · exact hm u hu hyX
      refine ⟨fun ⟨T, hT⟩ => iff_of_true hM ?_, fun h => ⟨0, fun w hw => ?_⟩⟩
      · rw [← hno hm _ (le_max_right T 0)]
        exact hT _ (le_max_left _ _)
      · rw [hno hm w hw]
        exact h.1 hM
    · push Not at hm
      obtain ⟨v, hv0, hv⟩ := hm
      have hM : ∃ y ∈ X.range, y ∈ Z.range ∧ y ∉ L.range ∧ σ y = b :=
        ⟨_, hv, hr''.range_eq ▸ mem_range_self v, hr''.pos v hv0⟩
      refine ⟨fun ⟨T, hT⟩ => iff_of_false (not_not.2 hM) fun h => ?_,
        fun h => ⟨v + 1, fun w hw => ?_⟩⟩
      · have h1 := hT (max T (v + 1)) (le_max_left _ _)
        rw [(hyes v hv0 hv).2 _ (lt_of_lt_of_le (lt_add_one v) (le_max_right _ _)), h] at h1
        simp at h1
      · have h' : τ (L.lift a') ≠ true := fun e => h.2 e hM
        rw [(hyes v hv0 hv).2 w (by linarith), Bool.eq_false_iff.2 h']
        rfl
  subst ha
  rw [hval hXY hne hr', hval hXZ (hYZ ▸ hne) hr'', hYZ]

/-- **Totality.**  Of two ends on one side of `L` one is not behind the other line. -/
theorem not_behind_or_not_behind (hX : InPosition L X) (hY : InPosition L Y)
    (hXY : IsGeneralPair L X Y) (hXL : (L.range ∩ X.range).Nonempty)
    (hYL : (L.range ∩ Y.range).Nonempty) (hg : g = X.elt ∨ g = X.elt⁻¹)
    (hh : h = Y.elt ∨ h = Y.elt⁻¹) (hgh : SameEnds L.range g h) :
    ¬ SameEnds X.range h L.elt⁻¹ ∨ ¬ SameEnds Y.range g L.elt⁻¹ := by
  by_cases hne : X.range = Y.range
  · exact .inl (not_sameEnds_of_range_eq hh hne _)
  obtain ⟨σ, hσ⟩ := exists_isSide o hp L
  obtain ⟨a, τ, hτ⟩ := exists_isUpperSide o hp hps hX hXL
  obtain ⟨a', τ', hτ'⟩ := exists_isUpperSide o hp hps hY hYL
  obtain ⟨b, r, hr, hgb⟩ := exists_isRay o hp hps hσ hX hg ((hτ.mem_iff a).2 rfl)
  obtain ⟨b', r', hr', hhb⟩ := exists_isRay o hp hps hσ hY hh ((hτ'.mem_iff a').2 rfl)
  obtain rfl := (hσ.sameEnds_iff hgb hhb).1 hgh
  rw [← endsUpper_iff o hp hps hXY hne hτ hr' hh,
    ← endsUpper_iff o hp hps hXY.symm (Ne.symm hne) hτ' hr hg,
    endsUpper_or o hp hps hXY hne hτ hτ' hr hr']
  exact (em _).symm

/-- **Transitivity.**  Being not behind is transitive on the ends on one side of `L`. -/
theorem not_behind_trans {Z : Line p} {k : Canon.deckTransformations p}
    (hX : InPosition L X) (hY : InPosition L Y) (hZ : InPosition L Z)
    (hXY : IsGeneralPair L X Y) (hYZ : IsGeneralPair L Y Z) (hXZ : IsGeneralPair L X Z)
    (hXL : (L.range ∩ X.range).Nonempty) (hYL : (L.range ∩ Y.range).Nonempty)
    (hZL : (L.range ∩ Z.range).Nonempty) (hg : g = X.elt ∨ g = X.elt⁻¹)
    (hh : h = Y.elt ∨ h = Y.elt⁻¹) (hk : k = Z.elt ∨ k = Z.elt⁻¹)
    (hgh : SameEnds L.range g h) (hhk : SameEnds L.range h k)
    (h₁ : ¬ SameEnds X.range h L.elt⁻¹) (h₂ : ¬ SameEnds Y.range k L.elt⁻¹) :
    ¬ SameEnds X.range k L.elt⁻¹ := by
  by_cases hne₁ : X.range = Y.range
  · rwa [hne₁]
  by_cases hne₃ : X.range = Z.range
  · exact not_sameEnds_of_range_eq hk hne₃ _
  obtain ⟨σ, hσ⟩ := exists_isSide o hp L
  obtain ⟨a, τ, hτ⟩ := exists_isUpperSide o hp hps hX hXL
  obtain ⟨a', τ', hτ'⟩ := exists_isUpperSide o hp hps hY hYL
  obtain ⟨a'', τ'', hτ''⟩ := exists_isUpperSide o hp hps hZ hZL
  obtain ⟨b, r, hr, hgb⟩ := exists_isRay o hp hps hσ hX hg ((hτ.mem_iff a).2 rfl)
  obtain ⟨b', r', hr', hhb⟩ := exists_isRay o hp hps hσ hY hh ((hτ'.mem_iff a').2 rfl)
  obtain ⟨b'', r'', hr'', hkb⟩ := exists_isRay o hp hps hσ hZ hk ((hτ''.mem_iff a'').2 rfl)
  obtain rfl := (hσ.sameEnds_iff hgb hhb).1 hgh
  obtain rfl := (hσ.sameEnds_iff hhb hkb).1 hhk
  have e₁ := endsUpper_iff o hp hps hXY hne₁ hτ hr' hh
  have e₃ := endsUpper_iff o hp hps hXZ hne₃ hτ hr'' hk
  by_cases hne₂ : Y.range = Z.range
  · rw [← e₃, ← endsUpper_congr o hp hps hXY hXZ hne₂ hne₁ hτ hr' hr'' ((hτ'.mem_iff a'').1
      (hne₂ ▸ (hτ''.mem_iff a'').2 rfl)).symm]
    exact e₁.2 h₁
  have e₂ := endsUpper_iff o hp hps hYZ hne₂ hτ' hr'' hk
  rw [← e₃]
  by_contra hno
  have hca : EndsUpper r τ'' :=
    not_not.1 fun h => hno ((endsUpper_or o hp hps hXZ hne₃ hτ hτ'' hr hr'').2 h)
  have hab : EndsUpper r' τ := e₁.2 h₁
  have hbc : EndsUpper r'' τ' := e₂.2 h₂
  have p₁ := fun h : a < a' => rayPair o hp hps hXY hne₁ hτ hτ' hr hr' h
  have p₁' := fun h : a' < a => rayPair o hp hps hXY.symm (Ne.symm hne₁) hτ' hτ hr' hr h
  have p₂ := fun h : a' < a'' => rayPair o hp hps hYZ hne₂ hτ' hτ'' hr' hr'' h
  have p₂' := fun h : a'' < a' => rayPair o hp hps hYZ.symm (Ne.symm hne₂) hτ'' hτ' hr'' hr' h
  have p₃ := fun h : a < a'' => rayPair o hp hps hXZ hne₃ hτ hτ'' hr hr'' h
  have p₃' := fun h : a'' < a => rayPair o hp hps hXZ.symm (Ne.symm hne₃) hτ'' hτ hr'' hr h
  rcases (ne_of_range_ne hXY hne₁ hτ hτ').lt_or_gt with u | u <;>
    rcases (ne_of_range_ne hYZ hne₂ hτ' hτ'').lt_or_gt with v | v <;>
      rcases (ne_of_range_ne hXZ hne₃ hτ hτ'').lt_or_gt with w | w
  · exact ((p₁ u).upper_trans (p₂ v) (p₃ w)).1 ⟨hab, hbc, hca⟩
  · linarith
  · exact ((p₃ w).upper_trans (p₂' v) (p₁ u)).2 ⟨hca, hbc, hab⟩
  · exact ((p₃' w).upper_trans (p₁ u) (p₂' v)).1 ⟨hca, hab, hbc⟩
  · exact ((p₁' u).upper_trans (p₃ w) (p₂ v)).2 ⟨hab, hca, hbc⟩
  · exact ((p₂ v).upper_trans (p₃' w) (p₁' u)).1 ⟨hbc, hca, hab⟩
  · linarith
  · exact ((p₂' v).upper_trans (p₁' u) (p₃' w)).2 ⟨hbc, hab, hca⟩

end NormalSurfaces.Conjugacy

end
