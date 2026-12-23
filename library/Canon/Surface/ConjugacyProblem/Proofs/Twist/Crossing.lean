/-
Crossing lines.
-/
import Canon.Surface.ConjugacyProblem.Proofs.MinimalLifts
import Canon.Surface.ConjugacyProblem.Proofs.Twist.Ends

/-!
# Crossing lines

Lines over one curve are translates of each other, and are equal or disjoint.  Two lines over
curves in minimal position meet at most once, and they meet exactly if the ends of one are on
different sides of the other.

## Main definitions

* `NormalSurfaces.Conjugacy.InPosition`: two lines over curves in minimal position.

## Main results

* `NormalSurfaces.Conjugacy.Line.exists_smul_eq`: lines over one curve are translates.
* `NormalSurfaces.Conjugacy.InPosition.exists_eventually`: the two ends of a crossing line.
* `NormalSurfaces.Conjugacy.InPosition.crosses_iff`: crossing is meeting.
-/

noncomputable section

open Set Function Filter Surface Topology Canon
open scoped Manifold ContDiff Pointwise

namespace NormalSurfaces.Conjugacy

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {E : Type} [TopologicalSpace E] {p : E → F}

namespace Line

omit [T2Space F] in
/-- A line is determined by its curve and the lift. -/
theorem ext_lift [PreconnectedSpace E] (hp : IsCoveringMap p) {L L' : Line p}
    (hc : L.curve = L'.curve) (hl : L.lift = L'.lift) : L = L' := by
  obtain ⟨a, A, g, hA, hg⟩ := L
  obtain ⟨a', A', g', hA', hg'⟩ := L'
  dsimp only at hc hl
  subst hc
  subst hl
  obtain rfl : g = g' := Subtype.ext (Homeomorph.ext (congrFun (hp.eq_of_comp_eq g.1.continuous
    g'.1.continuous (funext fun y => (g.2 y).trans (g'.2 y).symm) (A 0)
    ((hg 0).symm.trans (hg' 0)))))
  rfl

/-- A line is the component over its curve of each of its points. -/
theorem component_eq (hp : IsCoveringMap p) (L : Line p) (t : ℝ) :
    connectedComponentIn (p ⁻¹' L.curve.range) (L.lift t) = L.range :=
  L.curve.component_eq_range hp L.lift.continuous L.proj t

/-- Lines over one curve with a common point are equal as sets. -/
theorem range_eq_of_mem (hp : IsCoveringMap p) {L L' : Line p} (hc : L'.curve = L.curve) {u : E}
    (hu : u ∈ L.range) (hu' : u ∈ L'.range) : L'.range = L.range := by
  obtain ⟨t, rfl⟩ := hu
  obtain ⟨t', ht'⟩ := hu'
  rw [← L.component_eq hp t, ← L'.component_eq hp t', hc, ht']

/-- A transformation which takes a point of a line into it keeps it. -/
theorem smul_range_eq_of_mem (hp : IsCoveringMap p) (L : Line p) {d : deckTransformations p}
    {u : E} (hu : u ∈ L.range) (hdu : d • u ∈ L.range) : d • L.range = L.range := by
  rw [← smul_range]
  exact range_eq_of_mem hp rfl hdu (by rw [smul_range]; exact smul_mem_smul_set hu)

/-- A transformation which takes a point of a line into it takes the first point into it. -/
theorem smul_lift_zero_mem (hp : IsCoveringMap p) (L : Line p) (d : deckTransformations p) :
    ∀ u ∈ L.range, d • u ∈ L.range → d • L.lift 0 ∈ L.range := fun _ hu hdu =>
  L.smul_range_eq_of_mem hp hu hdu ▸ smul_mem_smul_set (mem_range_self 0)

/-- An element both of whose ends are off a line keeps it under no power. -/
theorem zpow_notMem_of_sameEnds (hp : IsCoveringMap p) (L : Line p) {g : deckTransformations p}
    (hg : SameEnds L.range g g) (j : ℤ) (hj : j ≠ 0) : g ^ j • L.lift 0 ∉ L.range := by
  intro hmem
  have hfix : g ^ j • L.range = L.range :=
    L.smul_range_eq_of_mem hp (mem_range_self 0) hmem
  have hfix' : (g ^ j.natAbs) • L.range = L.range := by
    rcases Int.natAbs_eq j with h | h
    · rwa [h, zpow_natCast] at hfix
    · rw [h, zpow_neg, zpow_natCast, inv_smul_eq_iff] at hfix
      exact hfix.symm
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hg.eventually_notMem (L.lift 0))
  refine hN (j.natAbs * N) (Nat.le_mul_of_pos_left N (by omega)) ?_
  have hk : ∀ n : ℕ, (g ^ j.natAbs) ^ n • L.range = L.range := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, hfix', ih]
  rw [pow_mul, ← hk N]
  exact smul_mem_smul_set (mem_range_self 0)

/-- A line which misses another does not cross it. -/
theorem not_crosses_of_disjoint (hp : IsCoveringMap p) (L : Line p) {σ : E → Bool}
    (hσ : IsSide p L.lift σ) {X : Line p} (hdis : Disjoint X.range L.range) :
    ¬ Crosses L.range X.elt := fun hc => hc.2.2 <| by
  obtain ⟨b, hb⟩ := hσ.exists_eventually (g := X.elt) (L.zpow_notMem_of_sameEnds hp hc.1)
    (L.smul_lift_zero_mem hp)
  obtain ⟨b', hb'⟩ := hσ.exists_eventually (g := X.elt⁻¹)
    (L.zpow_notMem_of_sameEnds hp hc.2.1) (L.smul_lift_zero_mem hp)
  refine (hσ.sameEnds_iff hb hb').2 ?_
  obtain ⟨n, hn, hn'⟩ := ((hb (X.lift 0)).and (hb' (X.lift 0))).exists
  rw [← hn.2, ← hn'.2, ← zpow_natCast, ← zpow_natCast, inv_zpow', ← X.lift_add_int,
    ← X.lift_add_int]
  exact hσ.const (isPreconnected_range X.lift.continuous) hdis (mem_range_self _)
    (mem_range_self _)

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]

omit [T2Space F] in
/-- Lines over one curve are translates of each other. -/
theorem exists_smul_eq (hp : IsCoveringMap p) (hps : Surjective p) {L L' : Line p}
    (hc : L'.curve = L.curve) : ∃ d : deckTransformations p, d • L = L' := by
  obtain ⟨d, hd⟩ := (isQuotientCoveringMap_deckTransformations hp hps).apply_eq_iff_mem_orbit.1
    (show p (L'.lift 0) = p (L.lift 0) by rw [L'.proj, L.proj, hc])
  exact ⟨d, ext_lift hp hc.symm (ContinuousMap.ext (congrFun (hp.eq_of_comp_eq
    (d.1.continuous.comp L.lift.continuous) L'.lift.continuous
    (funext fun t => by
      show p (d • L.lift t) = p (L'.lift t)
      rw [show p (d • L.lift t) = p (L.lift t) from d.2 _, L.proj, L'.proj, hc]) 0 hd)))⟩

end Line

/-- Two lines over curves which are transverse and in minimal position. -/
structure InPosition (L X : Line p) : Prop where
  /-- The curves are transverse. -/
  transverse : L.curve.IsTransverse X.curve
  /-- The first is in minimal position with the second. -/
  minimal : L.curve.IsMinimalWith X.curve
  /-- The second is in minimal position with the first. -/
  minimal' : X.curve.IsMinimalWith L.curve
  /-- The first is not null-homotopic. -/
  not_null : ∀ z, ¬ LoopHomotopic L.curve.toFun fun _ => z
  /-- The second is not null-homotopic. -/
  not_null' : ∀ z, ¬ LoopHomotopic X.curve.toFun fun _ => z

namespace InPosition

variable {L X : Line p}

omit [T2Space F] in
theorem symm (h : InPosition L X) : InPosition X L :=
  ⟨h.transverse.symm, h.minimal', h.minimal, h.not_null', h.not_null⟩

variable [IsManifold (𝓡 2) ∞ F] [ConnectedSpace F] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] (o : ManifoldOrientation (𝓡 2) F) (hp : IsCoveringMap p)
  (hps : Surjective p)
include o hp hps

/-- The two lines meet at most once. -/
theorem eq_of_mem (h : InPosition L X) {t t' : ℝ} (ht : X.lift t ∈ L.range)
    (ht' : X.lift t' ∈ L.range) : t = t' := by
  obtain ⟨s, hs⟩ := ht
  refine eq_of_mem_component o h.transverse h.not_null h.minimal' hp hps X.proj X.add_one
    ⟨s, by rw [← L.proj, hs, X.proj]⟩ ?_
  rw [← hs, L.component_eq hp]
  exact ht'

/-- A crossing line keeps the other under no power. -/
theorem zpow_notMem (h : InPosition L X) {t : ℝ} (ht : X.lift t ∈ L.range) (j : ℤ) (hj : j ≠ 0) :
    X.elt ^ j • L.lift 0 ∉ L.range := fun hmem => by
  have hfix := L.smul_range_eq_of_mem hp (mem_range_self 0) hmem
  have := h.eq_of_mem o hp hps ht (t' := t + j)
    (by rw [X.lift_add_int, ← hfix]; exact smul_mem_smul_set ht)
  exact hj (by exact_mod_cast (show (j : ℝ) = 0 by linarith))

/-- **The ends of a crossing line.**  After the meeting it is on one side, before on the other,
and so its transformation and the inverse end. -/
theorem exists_eventually (h : InPosition L X) {σ : E → Bool} (hσ : IsSide p L.lift σ) {t : ℝ}
    (ht : X.lift t ∈ L.range) :
    ∃ b, (∀ s, t < s → X.lift s ∉ L.range ∧ σ (X.lift s) = b) ∧
      (∀ s, s < t → X.lift s ∉ L.range ∧ σ (X.lift s) = !b) ∧
      (∀ u, ∀ᶠ n : ℕ in atTop, X.elt ^ n • u ∉ L.range ∧ σ (X.elt ^ n • u) = b) ∧
      ∀ u, ∀ᶠ n : ℕ in atTop, X.elt⁻¹ ^ n • u ∉ L.range ∧ σ (X.elt⁻¹ ^ n • u) = !b := by
  have hoff : ∀ s, s ≠ t → X.lift s ∉ L.range := fun s hs hm => hs (h.eq_of_mem o hp hps hm ht)
  have hflip := hσ.flip L.proj h.transverse X.proj (x := t - 1) (t := t) (z := t + 1)
    (by linarith) (by linarith) ht fun s _ hm => h.eq_of_mem o hp hps hm ht
  have hconst : ∀ I : Set ℝ, IsPreconnected I → t ∉ I → ∀ s ∈ I, ∀ r ∈ I,
      σ (X.lift s) = σ (X.lift r) := fun I hI htI s hs r hr =>
    hσ.const (hI.image _ X.lift.continuous.continuousOn)
      (disjoint_left.2 fun _ ⟨x, hx, e⟩ => e ▸ hoff x fun e' => htI (e' ▸ hx))
      (mem_image_of_mem _ hs) (mem_image_of_mem _ hr)
  have hpos : ∀ s, t < s → X.lift s ∉ L.range ∧ σ (X.lift s) = σ (X.lift (t + 1)) := fun s hs =>
    ⟨hoff s hs.ne', hconst (Ioi t) isPreconnected_Ioi (lt_irrefl t) s hs _ (lt_add_one t)⟩
  have hneg : ∀ s, s < t → X.lift s ∉ L.range ∧ σ (X.lift s) = !σ (X.lift (t + 1)) := fun s hs =>
    ⟨hoff s hs.ne, by
      rw [hconst (Iio t) isPreconnected_Iio (lt_irrefl t) s hs (t - 1) (sub_one_lt t)]
      exact Bool.eq_not.2 hflip⟩
  refine ⟨_, hpos, hneg, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := hσ.exists_eventually (g := X.elt) (h.zpow_notMem o hp hps ht)
      (L.smul_lift_zero_mem hp)
    suffices b = σ (X.lift (t + 1)) from this ▸ hb
    obtain ⟨n, hn, hn'⟩ := ((hb (X.lift (t + 1))).and (eventually_ge_atTop 0)).exists
    rw [← hn.2, ← zpow_natCast, ← X.lift_add_int]
    exact (hpos _ (by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])).2
  · obtain ⟨b, hb⟩ := hσ.exists_eventually (g := X.elt⁻¹)
      (fun j hj => by rw [inv_zpow']; exact h.zpow_notMem o hp hps ht (-j) (by omega))
      (L.smul_lift_zero_mem hp)
    suffices b = !σ (X.lift (t + 1)) from this ▸ hb
    obtain ⟨n, hn, hn'⟩ := ((hb (X.lift (t - 1))).and (eventually_ge_atTop 0)).exists
    rw [← hn.2, ← zpow_natCast, inv_zpow', ← X.lift_add_int]
    exact (hneg _ (by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])).2

/-- **Crossing is meeting.** -/
theorem crosses_iff (h : InPosition L X) :
    Crosses L.range X.elt ↔ (L.range ∩ X.range).Nonempty := by
  obtain ⟨σ, hσ⟩ := exists_isSide o hp L
  constructor
  · intro hc
    by_contra hne
    exact L.not_crosses_of_disjoint hp hσ
      (disjoint_left.2 fun z hz hz' => hne ⟨z, hz', hz⟩) hc
  · rintro ⟨_, hzL, t, rfl⟩
    obtain ⟨b, -, -, hb, hb'⟩ := h.exists_eventually o hp hps hσ hzL
    exact ⟨(hσ.sameEnds_iff hb hb).2 rfl, (hσ.sameEnds_iff hb' hb').2 rfl,
      fun hs => by simpa using (hσ.sameEnds_iff hb hb').1 hs⟩

end InPosition

end NormalSurfaces.Conjugacy

end
