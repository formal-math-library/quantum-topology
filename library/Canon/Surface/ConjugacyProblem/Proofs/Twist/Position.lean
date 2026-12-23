/-
Positions of ends among the translates of a crossing line.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Twist.Crossing
import Canon.Surface.ConjugacyProblem.Proofs.Twist.Stabiliser

/-!
# Positions of ends

Let a line `X` cross `L`, and `D` be a line beside `L`.  At most one translate of `X` along `L`
meets `D`, so the translates which an end beyond `D` is not behind are those up to some index.
If `X` itself meets `D` this index is `0` or `-1`.  The ends of every crossing line are beyond
translates of `L`.

## Main definitions

* `NormalSurfaces.Conjugacy.IsBeside`, `NormalSurfaces.Conjugacy.EndsBeyond`.

## Main results

* `NormalSurfaces.Conjugacy.IsBeside.eq_zero_of_meets`: one translate meets a line beside.
* `NormalSurfaces.Conjugacy.EndsBeyond.not_behind_iff`: the positions.
* `NormalSurfaces.Conjugacy.EndsBeyond.endPos_bounds`: the ends beyond one line.
* `NormalSurfaces.Conjugacy.InPosition.endsBeyond`: the ends of crossing lines.
-/

noncomputable section

open Set Function Filter Surface Topology Canon
open scoped Manifold ContDiff Pointwise

namespace NormalSurfaces.Conjugacy

variable {G : ℕ} {M : MarkedSurface G} {E : Type} [TopologicalSpace E] {p : E → M.carrier}

/-- The line `D` misses `L`, and no power of the transformation of `L` keeps it. -/
structure IsBeside (L D : Line p) : Prop where
  /-- The lines are disjoint. -/
  disjoint : Disjoint D.range L.range
  /-- No power keeps the line. -/
  moves : ∀ k : ℤ, k ≠ 0 → L.elt ^ k • D.lift 0 ∉ D.range

/-- The end of `g` is on the side of `D` away from `L`. -/
structure EndsBeyond (L D : Line p) (g : Canon.deckTransformations p) : Prop where
  /-- The line is beside `L`. -/
  beside : IsBeside L D
  /-- The end is off the line. -/
  same : SameEnds D.range g g
  /-- The end is not with `L`. -/
  beyond : ¬ SameEnds D.range g L.elt

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {L D X : Line p}
  {g : Canon.deckTransformations p} (hp : IsCoveringMap p) (hps : Surjective p)

include hp in
/-- A line beside `L` has `L` and both its ends on one side. -/
theorem IsBeside.exists_side (h : IsBeside L D) :
    ∃ τ a, IsSide p D.lift τ ∧ (∀ z ∈ L.range, τ z = a) ∧
      (∀ u, ∀ᶠ n : ℕ in atTop, L.elt ^ n • u ∉ D.range ∧ τ (L.elt ^ n • u) = a) ∧
      ∀ u, ∀ᶠ n : ℕ in atTop, L.elt⁻¹ ^ n • u ∉ D.range ∧ τ (L.elt⁻¹ ^ n • u) = a := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨τ, hτ⟩ := exists_isSide o hp D
  have hL : ∀ z ∈ L.range, τ z = τ (L.lift 0) := fun z hz =>
    hτ.const (isPreconnected_range L.lift.continuous) h.disjoint.symm hz (mem_range_self 0)
  refine ⟨τ, τ (L.lift 0), hτ, hL, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := hτ.exists_eventually (g := L.elt) h.moves (D.smul_lift_zero_mem hp)
    suffices b = τ (L.lift 0) from this ▸ hb
    obtain ⟨n, hn⟩ := (hb (L.lift 0)).exists
    rw [← hn.2]
    refine hL _ ?_
    rw [← zpow_natCast, ← L.lift_add_int]
    exact mem_range_self _
  · obtain ⟨b, hb⟩ := hτ.exists_eventually (g := L.elt⁻¹)
      (fun j hj => by rw [inv_zpow']; exact h.moves (-j) (by omega)) (D.smul_lift_zero_mem hp)
    suffices b = τ (L.lift 0) from this ▸ hb
    obtain ⟨n, hn⟩ := (hb (L.lift 0)).exists
    rw [← hn.2]
    refine hL _ ?_
    rw [← zpow_natCast, inv_zpow', ← L.lift_add_int]
    exact mem_range_self _

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- No power of the transformation keeps the half away from `L` for ever. -/
private theorem false_of_forall_mem_half {τ : E → Bool} {a : Bool}
    (hγ : ∀ u, ∀ᶠ n : ℕ in atTop, L.elt ^ n • u ∉ D.range ∧ τ (L.elt ^ n • u) = a)
    (hγ' : ∀ u, ∀ᶠ n : ℕ in atTop, L.elt⁻¹ ^ n • u ∉ D.range ∧ τ (L.elt⁻¹ ^ n • u) = a)
    {j : ℤ} (hj : j ≠ 0) {u : E}
    (hall : ∀ n : ℕ, L.elt ^ (j * n) • u ∈ D.range ∨ τ (L.elt ^ (j * n) • u) = !a) : False := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hγ u).and (hγ' u))
  obtain ⟨h₁, h₂⟩ := hN (j.natAbs * N) (Nat.le_mul_of_pos_left N (by omega))
  have := hall N
  rcases Int.natAbs_eq j with e | e
  · rw [e, ← Nat.cast_mul, zpow_natCast, or_iff_right h₁.1, h₁.2] at this
    simp at this
  · rw [e, neg_mul, ← Nat.cast_mul, ← inv_zpow', zpow_natCast, or_iff_right h₂.1, h₂.2] at this
    simp at this

include hp hps in
/-- A crossing line which meets `D` and its translate has a point in both halves away from `L`. -/
private theorem exists_mem_half (h : IsBeside L D) (hX : InPosition L X) (hXD : InPosition D X)
    {τ : E → Bool} {a : Bool} (hτ : IsSide p D.lift τ) (hLa : ∀ z ∈ L.range, τ z = a)
    {t₀ t₁ t₂ : ℝ} (hzL : X.lift t₀ ∈ L.range) (hz₁ : X.lift t₁ ∈ D.range) {k : ℤ}
    (hz₂ : L.elt ^ k • X.lift t₂ ∈ D.range) :
    ∃ u, u ∉ D.range ∧ τ u = (!a) ∧ τ (L.elt ^ k • u) = !a := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨σ, hσ⟩ := exists_isSide o hp L
  obtain ⟨b, hb, hb', -, -⟩ := hX.exists_eventually o hp hps hσ hzL
  obtain ⟨c, hc, hc', -, -⟩ := hXD.exists_eventually o hp hps hτ hz₁
  obtain ⟨c₂, hc₂, hc₂', -, -⟩ :=
    (⟨hXD.transverse, hXD.minimal, hXD.minimal', hXD.not_null, hXD.not_null'⟩ :
      InPosition D (L.elt ^ k • X)).exists_eventually o hp hps hτ (t := t₂) hz₂
  have hlift : ∀ s, (L.elt ^ k • X).lift s = L.elt ^ k • X.lift s := fun s => rfl
  have hside : σ (X.lift t₁) = σ (X.lift t₂) := by
    rw [hσ.const (isPreconnected_range D.lift.continuous) h.disjoint hz₁ hz₂, hσ.keep (L.elt ^ k)
      (by rw [← L.lift_add_int]; exact mem_range_self _)]
  have hne₁ : t₁ ≠ t₀ := fun e => disjoint_left.1 h.disjoint hz₁ (e ▸ hzL)
  have hne₂ : t₂ ≠ t₀ := fun e => disjoint_left.1 h.disjoint hz₂ (by
    rw [← L.zpow_smul_range k]
    exact smul_mem_smul_set (e ▸ hzL))
  have hτ0 : τ (X.lift t₀) = a := hLa _ hzL
  have hτk : τ ((L.elt ^ k • X).lift t₀) = a := hLa _ (by
    rw [hlift, ← L.zpow_smul_range k]
    exact smul_mem_smul_set hzL)
  rcases lt_or_gt_of_ne hne₁ with h₁ | h₁ <;> rcases lt_or_gt_of_ne hne₂ with h₂ | h₂
  · refine ⟨X.lift (min t₁ t₂ - 1), (hc' _ (by linarith [min_le_left t₁ t₂])).1, ?_, ?_⟩
    · rw [(hc' _ (by linarith [min_le_left t₁ t₂])).2, ← hτ0, (hc _ h₁).2]
    · rw [← hlift, (hc₂' _ (by linarith [min_le_right t₁ t₂])).2, ← hτk, (hc₂ _ h₂).2]
  · rw [(hb' _ h₁).2, (hb _ h₂).2] at hside
    simp at hside
  · rw [(hb _ h₁).2, (hb' _ h₂).2] at hside
    simp at hside
  · refine ⟨X.lift (max t₁ t₂ + 1), (hc _ (by linarith [le_max_left t₁ t₂])).1, ?_, ?_⟩
    · rw [(hc _ (by linarith [le_max_left t₁ t₂])).2, ← hτ0, (hc' _ h₁).2, Bool.not_not]
    · rw [← hlift, (hc₂ _ (by linarith [le_max_right t₁ t₂])).2, ← hτk, (hc₂' _ h₂).2,
        Bool.not_not]

include hp hps in
/-- **One translate meets a line beside.** -/
theorem IsBeside.eq_zero_of_meets (h : IsBeside L D) (hX : InPosition L X)
    (hXL : (L.range ∩ X.range).Nonempty) (hXD : InPosition D X)
    (h₀ : (D.range ∩ X.range).Nonempty) {k : ℤ}
    (hk : (D.range ∩ L.elt ^ k • X.range).Nonempty) : k = 0 := by
  by_contra hk0
  obtain ⟨τ, a, hτ, hLa, hγ, hγ'⟩ := h.exists_side hp
  obtain ⟨_, hzL, t₀, rfl⟩ := hXL
  obtain ⟨_, hz₁, t₁, rfl⟩ := h₀
  obtain ⟨_, hz₂, _, ⟨t₂, rfl⟩, rfl⟩ := hk
  obtain ⟨u, huD, hu, hu'⟩ := exists_mem_half hp hps h hX hXD hτ hLa hzL hz₁ hz₂
  -- the translate of `D` to be compared
  have hoffD : ∀ z ∈ D.range, L.elt ^ (-k) • z ∉ D.range := fun z hz hm =>
    h.moves (-k) (by omega) (D.smul_lift_zero_mem hp _ z hz hm)
  have hD' : ∀ z ∈ D.range, τ (L.elt ^ (-k) • z) = τ (L.elt ^ (-k) • D.lift 0) := fun z hz =>
    hτ.const ((isPreconnected_range D.lift.continuous).image _
        (L.elt ^ (-k)).1.continuous.continuousOn)
      (disjoint_left.2 (by rintro _ ⟨y, hy, rfl⟩; exact hoffD y hy))
      ⟨z, hz, rfl⟩ ⟨_, mem_range_self 0, rfl⟩
  have hcancel : ∀ z : E, L.elt ^ (-k) • L.elt ^ k • z = z := fun z => by
    rw [smul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]
  by_cases hc0 : τ (L.elt ^ (-k) • D.lift 0) = !a
  · -- the translate is in the half, which then is carried into itself
    refine false_of_forall_mem_half hγ hγ' (neg_ne_zero.2 hk0) (u := u) fun n => ?_
    induction n with
    | zero => simpa using Or.inr hu
    | succ n ih =>
      rw [show -k * ((n + 1 : ℕ) : ℤ) = -k + -k * n by push_cast; ring, zpow_add, mul_smul]
      generalize L.elt ^ (-k * (n : ℤ)) • u = w at ih ⊢
      rcases ih with hw | hw
      · exact .inr ((hD' w hw).trans hc0)
      by_cases hzD : L.elt ^ (-k) • w ∈ D.range
      · exact .inl hzD
      refine .inr (Bool.eq_not.2 fun hza => ?_)
      have hL0D : L.lift 0 ∉ D.range := fun e => disjoint_left.1 h.disjoint e (mem_range_self 0)
      obtain ⟨α, hα⟩ := hτ.joinedIn hzD hL0D (hza.trans (hLa _ (mem_range_self 0)).symm)
      have hpath := hτ.const ((isPreconnected_range α.continuous).image _
        (L.elt ^ k).1.continuous.continuousOn) (disjoint_left.2 (by
          rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩ hz
          have h1 := hτ.const (isPreconnected_range α.continuous)
            (disjoint_left.2 fun y ⟨s, hs⟩ => hs ▸ hα s) (mem_range_self r)
            ⟨1, α.target⟩
          rw [hLa _ (mem_range_self 0), ← hcancel (α r), hD' (L.elt ^ k • α r) hz, hc0] at h1
          simp at h1)) ⟨_, ⟨0, α.source⟩, rfl⟩ ⟨_, ⟨1, α.target⟩, rfl⟩
      change τ (L.elt ^ k • L.elt ^ (-k) • w) = τ (L.elt ^ k • L.lift 0) at hpath
      rw [smul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul, hw,
        hLa _ (by rw [← L.lift_add_int]; exact mem_range_self _)] at hpath
      simp at hpath
  · -- the translate is off the half, so the half is carried into itself forwards
    rw [Bool.eq_not, not_not] at hc0
    suffices ∀ n : ℕ, L.elt ^ (k * n) • u ∉ D.range ∧ τ (L.elt ^ (k * n) • u) = !a from
      false_of_forall_mem_half hγ hγ' hk0 fun n => .inr (this n).2
    intro n
    induction n with
    | zero => simpa using And.intro huD hu
    | succ n ih =>
      rw [show k * ((n + 1 : ℕ) : ℤ) = k + k * n by push_cast; ring, zpow_add, mul_smul]
      generalize L.elt ^ (k * (n : ℤ)) • u = w at ih ⊢
      obtain ⟨hwD, ih⟩ := ih
      refine ⟨fun hm => ?_, ?_⟩
      · rw [← hcancel w, hD' _ hm, hc0] at ih
        simp at ih
      obtain ⟨α, hα⟩ := hτ.joinedIn huD hwD (hu.trans ih.symm)
      have hpath := hτ.const ((isPreconnected_range α.continuous).image _
        (L.elt ^ k).1.continuous.continuousOn) (disjoint_left.2 (by
          rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩ hz
          have h1 := hτ.const (isPreconnected_range α.continuous)
            (disjoint_left.2 fun y ⟨s, hs⟩ => hs ▸ hα s) (mem_range_self r)
            ⟨0, α.source⟩
          rw [hu, ← hcancel (α r), hD' (L.elt ^ k • α r) hz, hc0] at h1
          simp at h1)) ⟨_, ⟨1, α.target⟩, rfl⟩ ⟨_, ⟨0, α.source⟩, rfl⟩
      exact hpath.trans hu'

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- Being behind a translate is being behind the line after conjugation. -/
theorem behind_zpow_iff (S : Set E) (γ g : Canon.deckTransformations p) (m : ℤ) :
    SameEnds (γ ^ m • S) g γ⁻¹ ↔ SameEnds S (γ ^ (-m) * g * γ ^ m) γ⁻¹ := by
  rw [sameEnds_smul, ← zpow_neg, show γ ^ (-m) * γ⁻¹ * γ ^ m = γ⁻¹ by group]

include hp hps in
/-- An end behind a crossing line is behind the next translate. -/
theorem InPosition.behind_mono (hX : InPosition L X) (hXL : (L.range ∩ X.range).Nonempty)
    {m m' : ℤ} (hm : m ≤ m') (hs : SameEnds (L.elt ^ m • X.range) g L.elt⁻¹) :
    SameEnds (L.elt ^ m' • X.range) g L.elt⁻¹ := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨σ, hσ⟩ := exists_isSide o hp X
  obtain ⟨_, ⟨s₀, rfl⟩, hzX⟩ := hXL
  obtain ⟨b, hb, -, -, hγ⟩ := hX.symm.exists_eventually o hp hps hσ hzX
  have step : ∀ g, SameEnds X.range g L.elt⁻¹ → SameEnds (L.elt • X.range) g L.elt⁻¹ :=
    fun g hs u v => by
    filter_upwards [hs u v, hγ v] with n hn hv
    obtain ⟨α, hα⟩ := hn
    refine ⟨α, fun r hr => ?_⟩
    have hdis : Disjoint (L.elt • X.range) X.range := disjoint_left.2 fun z hz hzX' => by
      obtain ⟨w, hw, rfl⟩ := hz
      exact hX.symm.zpow_notMem o hp hps hzX 1 one_ne_zero
        (by rw [zpow_one]; exact X.smul_lift_zero_mem hp _ w hw hzX')
    have h1 := hσ.const (isPreconnected_range α.continuous)
      (disjoint_left.2 fun y ⟨s, hs⟩ => hs ▸ hα s) (mem_range_self r) ⟨1, α.target⟩
    have h2 : σ (α r) = σ (L.elt • L.lift s₀) := hσ.const
      ((isPreconnected_range X.lift.continuous).image _ L.elt.1.continuous.continuousOn) hdis hr
      ⟨_, hzX, rfl⟩
    rw [hv.2, h2, ← zpow_one L.elt, ← L.lift_add_int,
      (hb _ (by push_cast; linarith)).2] at h1
    simp at h1
  induction m', hm using Int.leInduction with
  | base => exact hs
  | succ m' _ ih =>
    rw [behind_zpow_iff] at ih ⊢
    have h' := step _ ih
    rw [show L.elt • X.range = L.elt ^ (1 : ℤ) • X.range by rw [zpow_one], behind_zpow_iff] at h'
    rwa [show L.elt ^ (-(m' + 1)) * g * L.elt ^ (m' + 1) =
      L.elt ^ (-(1 : ℤ)) * (L.elt ^ (-m') * g * L.elt ^ m') * L.elt ^ (1 : ℤ) by group]

include hp in
omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- Where a translate misses `D` the end is behind it exactly if a place beyond `D` is. -/
theorem EndsBeyond.behind_iff_side (h : EndsBeyond L D g) {τ σ : E → Bool} {a b : Bool}
    (hτ : IsSide p D.lift τ) (hLa : ∀ z ∈ L.range, τ z = a)
    (hγ : ∀ u, ∀ᶠ n : ℕ in atTop, L.elt ^ n • u ∉ D.range ∧ τ (L.elt ^ n • u) = a)
    (hσ : IsSide p X.lift σ)
    (hγX : ∀ u, ∀ᶠ n : ℕ in atTop, L.elt⁻¹ ^ n • u ∉ X.range ∧ σ (L.elt⁻¹ ^ n • u) = !b)
    (hXL : (L.range ∩ X.range).Nonempty) {m : ℤ} (hm : Disjoint D.range (L.elt ^ m • X.range))
    {w : E} (hw : w ∉ D.range) (hwa : τ w = !a) :
    SameEnds (L.elt ^ m • X.range) g L.elt⁻¹ ↔ σ (L.elt ^ (-m) • w) = !b := by
  obtain ⟨c, hc⟩ := hτ.exists_eventually (g := g) (D.zpow_notMem_of_sameEnds hp h.same)
    (D.smul_lift_zero_mem hp)
  obtain rfl : c = !a := by
    rw [Bool.eq_not]
    exact fun e => h.beyond ((hτ.sameEnds_iff hc hγ).2 e)
  rw [behind_zpow_iff]
  refine hσ.sameEnds_iff (b := σ (L.elt ^ (-m) • w)) (fun u => ?_) hγX
  filter_upwards [hc (L.elt ^ m • u)] with n hn
  have heq : (L.elt ^ (-m) * g * L.elt ^ m) ^ n • u = L.elt ^ (-m) • g ^ n • L.elt ^ m • u := by
    rw [show L.elt ^ (-m) * g * L.elt ^ m =
      L.elt ^ (-m) * g * (L.elt ^ (-m))⁻¹ by rw [zpow_neg, inv_inv], conj_pow, mul_smul, mul_smul,
      zpow_neg, inv_inv]
  rw [heq]
  obtain ⟨α, hα⟩ := hτ.joinedIn hn.1 hw (hn.2.trans hwa.symm)
  obtain ⟨z, hzL, hzX⟩ := hXL
  have hpath : ∀ r, α r ∉ L.elt ^ m • X.range := fun r hr => by
    have h₁ := hτ.const (isPreconnected_range α.continuous)
      (disjoint_left.2 fun y ⟨q, hq⟩ => hq ▸ hα q) (mem_range_self r) ⟨1, α.target⟩
    have h₂ : τ (α r) = τ (L.elt ^ m • z) :=
      hτ.const ((isPreconnected_range X.lift.continuous).image _
        (L.elt ^ m).1.continuous.continuousOn) hm.symm hr ⟨z, hzX, rfl⟩
    rw [hwa, h₂, hLa _ (by rw [← L.zpow_smul_range m]; exact smul_mem_smul_set hzL)] at h₁
    simp at h₁
  have hdis : Disjoint ((fun y => L.elt ^ (-m) • y) '' range α) X.range := by
    refine disjoint_left.2 ?_
    rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩ hr
    exact hpath r ⟨_, hr, by
      show L.elt ^ m • L.elt ^ (-m) • α r = α r
      rw [smul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul]⟩
  exact ⟨disjoint_left.1 hdis ⟨_, ⟨0, α.source⟩, rfl⟩,
    hσ.const ((isPreconnected_range α.continuous).image _
      (L.elt ^ (-m)).1.continuous.continuousOn) hdis ⟨_, ⟨0, α.source⟩, rfl⟩
      ⟨_, ⟨1, α.target⟩, rfl⟩⟩

include hp hps in
/-- One translate at most meets a line beside. -/
theorem IsBeside.subsingleton_meets (h : IsBeside L D) (hX : InPosition L X)
    (hXL : (L.range ∩ X.range).Nonempty) (hXD : InPosition D X) :
    {m : ℤ | (D.range ∩ L.elt ^ m • X.range).Nonempty}.Subsingleton := by
  intro m hm k hk
  have h₁ : InPosition L (L.elt ^ m • X) :=
    ⟨hX.transverse, hX.minimal, hX.minimal', hX.not_null, hX.not_null'⟩
  have h₂ : InPosition D (L.elt ^ m • X) :=
    ⟨hXD.transverse, hXD.minimal, hXD.minimal', hXD.not_null, hXD.not_null'⟩
  have h₃ : (L.range ∩ (L.elt ^ m • X).range).Nonempty := by
    obtain ⟨z, hzL, hzX⟩ := hXL
    exact ⟨L.elt ^ m • z, by rw [← L.zpow_smul_range m]; exact smul_mem_smul_set hzL,
      by rw [Line.smul_range]; exact smul_mem_smul_set hzX⟩
  have := h.eq_zero_of_meets hp hps h₁ h₃ h₂ (by rwa [Line.smul_range]) (k := k - m)
    (by rwa [Line.smul_range, smul_smul, ← zpow_add, sub_add_cancel])
  omega

include hp hps in
/-- **Positions.**  The translates which an end beyond a line beside `L` is not behind are those up
to its position. -/
theorem EndsBeyond.not_behind_iff (h : EndsBeyond L D g) (hX : InPosition L X)
    (hXL : (L.range ∩ X.range).Nonempty) (hXD : InPosition D X) (m : ℤ) :
    ¬ SameEnds (L.elt ^ m • X.range) g L.elt⁻¹ ↔ m ≤ endPos L.elt X.range g := by
  classical
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨τ, a, hτ, hLa, hγ, -⟩ := h.beside.exists_side hp
  obtain ⟨σ, hσ⟩ := exists_isSide o hp X
  obtain ⟨_, ⟨s₀, rfl⟩, hzX⟩ := hXL
  obtain ⟨b, hb, hb', -, hγX⟩ := hX.symm.exists_eventually o hp hps hσ hzX
  have hXL : (L.range ∩ X.range).Nonempty := ⟨_, mem_range_self s₀, hzX⟩
  obtain ⟨c, hc⟩ := hτ.exists_eventually (g := g) (D.zpow_notMem_of_sameEnds hp h.same)
    (D.smul_lift_zero_mem hp)
  obtain ⟨n₀, hn₀⟩ := (hc (L.lift 0)).exists
  have hca : c = !a := by
    rw [Bool.eq_not]
    exact fun e => h.beyond ((hτ.sameEnds_iff hc hγ).2 e)
  -- far out the place is with the points of `L`
  have hfin := (hσ.far L.elt (hX.symm.zpow_notMem o hp hps hzX)
    (g ^ n₀ • L.lift 0) (L.lift (s₀ + 1 / 2))).union
    (((h.beside.subsingleton_meets hp hps hX hXL hXD).finite).image Neg.neg)
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨C, hC⟩ := hfin.bddBelow
  have hside : ∀ j : ℤ, B < j ∨ j < C →
      (SameEnds (L.elt ^ (-j) • X.range) g L.elt⁻¹ ↔ σ (L.lift (s₀ + 1 / 2 + j)) = !b) := by
    intro j hj
    have hout : j ∉ {i : ℤ | σ (L.elt ^ i • g ^ n₀ • L.lift 0) ≠
          σ (L.elt ^ i • L.lift (s₀ + 1 / 2))} ∪
        Neg.neg '' {m : ℤ | (D.range ∩ L.elt ^ m • X.range).Nonempty} := fun hm => by
      rcases hj with hj | hj
      · exact absurd (hB hm) (not_le.2 hj)
      · exact absurd (hC hm) (not_le.2 hj)
    rw [mem_union, not_or] at hout
    rw [h.behind_iff_side hp hτ hLa hγ hσ hγX hXL (m := -j)
      (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun hne =>
        hout.2 ⟨-j, hne, neg_neg j⟩)) hn₀.1 (hn₀.2.trans hca), neg_neg,
      not_not.1 hout.1, L.lift_add_int]
  have htrue : ∃ m : ℤ, ¬ SameEnds (L.elt ^ m • X.range) g L.elt⁻¹ := by
    refine ⟨-(max B 0 + 1), ?_⟩
    rw [hside _ (.inl (by omega)), (hb _ ?_).2]
    · simp
    · have : (0 : ℝ) ≤ ((max B 0 + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ _)
      linarith
  have hbdd : ∃ N : ℤ, ∀ m, ¬ SameEnds (L.elt ^ m • X.range) g L.elt⁻¹ → m ≤ N := by
    refine ⟨-(min C 0 - 1), fun m hm => le_of_not_gt fun hlt => hm ?_⟩
    refine hX.behind_mono hp hps hXL hlt.le ?_
    rw [hside _ (.inr (by omega)), (hb' _ ?_).2]
    have : ((min C 0 - 1 : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : min C 0 - 1 ≤ (-1 : ℤ))
    linarith
  obtain ⟨N, hN⟩ := hbdd
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd ⟨N, hN⟩ htrue
  have hiff : ∀ m : ℤ, ¬ SameEnds (L.elt ^ m • X.range) g L.elt⁻¹ ↔ m ≤ k :=
    fun m => ⟨hmax m, fun hmk hs => hk (hX.behind_mono hp hps hXL hmk hs)⟩
  rw [endPos_eq hiff]
  exact hiff m

include hp hps in
/-- **The ends beyond one line.**  If the translate by `k` of the crossing line meets `D` the ends
beyond `D` have the position `k` or `k - 1`. -/
theorem EndsBeyond.endPos_bounds (h : EndsBeyond L D g) (hX : InPosition L X)
    (hXL : (L.range ∩ X.range).Nonempty) (hXD : InPosition D X) {k : ℤ}
    (hk : (D.range ∩ L.elt ^ k • X.range).Nonempty) :
    k - 1 ≤ endPos L.elt X.range g ∧ endPos L.elt X.range g ≤ k := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨τ, a, hτ, hLa, hγ, -⟩ := h.beside.exists_side hp
  obtain ⟨σ, hσ⟩ := exists_isSide o hp X
  obtain ⟨_, ⟨s₀, rfl⟩, hzX⟩ := hXL
  obtain ⟨b, hb, hb', -, hγX⟩ := hX.symm.exists_eventually o hp hps hσ hzX
  have hXL : (L.range ∩ X.range).Nonempty := ⟨_, mem_range_self s₀, hzX⟩
  -- a point of the translate beyond the line
  have hXD' : InPosition D (L.elt ^ k • X) :=
    ⟨hXD.transverse, hXD.minimal, hXD.minimal', hXD.not_null, hXD.not_null'⟩
  obtain ⟨_, hzD, hzk⟩ := hk
  rw [← Line.smul_range] at hzk
  obtain ⟨t₁, rfl⟩ := hzk
  obtain ⟨c, hc, hc', -, -⟩ := hXD'.exists_eventually o hp hps hτ hzD
  obtain ⟨t₀, ht₀⟩ := hzX
  have htL : τ ((L.elt ^ k • X).lift t₀) = a := hLa _ (by
    show L.elt ^ k • X.lift t₀ ∈ L.range
    rw [ht₀, ← L.lift_add_int]
    exact mem_range_self _)
  obtain ⟨s, hsD, hsa⟩ : ∃ s, (L.elt ^ k • X).lift s ∉ D.range ∧
      τ ((L.elt ^ k • X).lift s) = !a := by
    rcases lt_trichotomy t₀ t₁ with hlt | rfl | hlt
    · refine ⟨t₁ + 1, (hc _ (lt_add_one _)).1, ?_⟩
      rw [(hc _ (lt_add_one _)).2, ← htL, (hc' _ hlt).2, Bool.not_not]
    · exact absurd (show L.elt ^ k • X.lift t₀ ∈ L.range by
        rw [ht₀, ← L.lift_add_int]
        exact mem_range_self _) (disjoint_left.1 h.beside.disjoint hzD)
    · refine ⟨t₁ - 1, (hc' _ (sub_one_lt _)).1, ?_⟩
      rw [(hc' _ (sub_one_lt _)).2, ← htL, (hc _ hlt).2]
  have key : ∀ m : ℤ, m ≠ k →
      (SameEnds (L.elt ^ m • X.range) g L.elt⁻¹ ↔ σ (L.lift (s₀ + (k - m : ℤ))) = !b) := by
    intro m hm
    rw [h.behind_iff_side hp hτ hLa hγ hσ hγX hXL (m := m)
      (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun hne => hm
        (h.beside.subsingleton_meets hp hps hX hXL hXD hne
          ⟨_, hzD, by rw [← Line.smul_range]; exact mem_range_self t₁⟩))) hsD hsa]
    show σ (L.elt ^ (-m) • L.elt ^ k • X.lift s) = _ ↔ _
    rw [smul_smul, ← zpow_add, neg_add_eq_sub, L.lift_add_int, ← ht₀]
    rw [hσ.const ((isPreconnected_range X.lift.continuous).image _
      (L.elt ^ (k - m)).1.continuous.continuousOn)
      (disjoint_left.2 (by
        rintro _ ⟨y, hy, rfl⟩ hz
        exact hX.symm.zpow_notMem o hp hps (t := s₀) ⟨t₀, ht₀⟩ (k - m) (by omega)
          (X.smul_lift_zero_mem hp _ y hy hz))) (u := L.elt ^ (k - m) • X.lift s)
      (v := L.elt ^ (k - m) • X.lift t₀) ⟨_, mem_range_self s, rfl⟩ ⟨_, mem_range_self t₀, rfl⟩]
  have h₁ : ¬ SameEnds (L.elt ^ (k - 1) • X.range) g L.elt⁻¹ := by
    rw [key _ (by omega), (hb _ (by push_cast; linarith)).2]
    simp
  have h₂ : SameEnds (L.elt ^ (k + 1) • X.range) g L.elt⁻¹ := by
    rw [key _ (by omega), (hb' _ (by push_cast; linarith)).2]
  have h₂' := (h.not_behind_iff hp hps hX hXL hXD (k + 1)).not.1 (not_not.2 h₂)
  exact ⟨(h.not_behind_iff hp hps hX hXL hXD _).1 h₁, by omega⟩

include hp hps in
/-- **The ends of a crossing line** are beyond translates of `L`. -/
theorem InPosition.endsBeyond (hX : InPosition L X) (hXL : (L.range ∩ X.range).Nonempty)
    {h : Canon.deckTransformations p} (hh : h = X.elt ∨ h = X.elt⁻¹) :
    EndsBeyond L (h • L) h := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨_, hzL, t, rfl⟩ := hXL
  have hnot : h • L.lift 0 ∉ L.range := by
    rcases hh with rfl | rfl
    · simpa using hX.zpow_notMem o hp hps hzL 1 one_ne_zero
    · simpa using hX.zpow_notMem o hp hps hzL (-1) (by norm_num)
  have hb : IsBeside L (h • L) := by
    refine ⟨disjoint_left.2 fun z hz hzL' => ?_, fun k hk hm => hnot ?_⟩
    · rw [← Line.range_eq_of_mem hp (L := L) (L' := h • L) rfl hzL' hz, Line.smul_range]
      at hnot
      exact hnot (smul_mem_smul_set (mem_range_self 0))
    · have := (h • L).smul_range_eq_of_mem hp (mem_range_self 0) hm
      rw [Line.smul_range] at this
      rw [← eq_of_zpow_smul_range_eq hp hps hX.not_null h hk this]
      exact smul_mem_smul_set (mem_range_self 0)
  have hXh : InPosition (h • L) X :=
    ⟨hX.transverse, hX.minimal, hX.minimal', hX.not_null, hX.not_null'⟩
  obtain ⟨τ, a, hτ, hLa, hγ, -⟩ := hb.exists_side hp
  rcases hh with rfl | rfl
  · have hz : X.lift (t + 1) ∈ (X.elt • L).range := by
      rw [Line.smul_range, X.add_one]
      exact smul_mem_smul_set hzL
    obtain ⟨c, -, hc', hc, -⟩ := hXh.exists_eventually o hp hps hτ hz
    refine ⟨hb, (hτ.sameEnds_iff hc hc).2 rfl, fun hs => ?_⟩
    have h₁ := (hτ.sameEnds_iff hc hγ).1 hs
    have h₂ := (hc' t (lt_add_one t)).2
    rw [hLa _ hzL, ← h₁] at h₂
    simp at h₂
  · have hz : X.lift (t - 1) ∈ (X.elt⁻¹ • L).range := by
      rw [Line.smul_range, ← zpow_neg_one, show t - 1 = t + ((-1 : ℤ) : ℝ) by push_cast; ring,
        X.lift_add_int]
      exact smul_mem_smul_set hzL
    obtain ⟨c, hc', -, -, hc⟩ := hXh.exists_eventually o hp hps hτ hz
    refine ⟨hb, (hτ.sameEnds_iff hc hc).2 rfl, fun hs => ?_⟩
    have h₁ := (hτ.sameEnds_iff hc hγ).1 hs
    have h₂ := (hc' t (sub_one_lt t)).2
    rw [hLa _ hzL, ← h₁] at h₂
    simp at h₂

end NormalSurfaces.Conjugacy

end
