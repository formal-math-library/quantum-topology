/-
The band sums of one passage of a curve between the lines of a multicurve.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Bands.Axes
import Canon.Surface.ConjugacyProblem.Proofs.Bands.Walls

/-!
# One passage between the lines of a multicurve

Between two consecutive crossings with a multicurve a curve gives at most two classes of band
sums.  They miss the multicurve, cross a class at most as often as the curve and the multicurve
do, up to a factor two, and the walls over any other curve which separate the lines at the two
ends without meeting them are bounded by the crossings with them.

## Main definitions

* `NormalSurfaces.Conjugacy.MarkedSurface.IsPassage`: a piece between consecutive crossings.

## Main results

* `NormalSurfaces.Conjugacy.MarkedSurface.exists_passageClasses`
-/

noncomputable section

open Set Function Filter Surface Topology Canon
open scoped Manifold ContDiff Topology Interval

namespace NormalSurfaces.Conjugacy

namespace MarkedSurface

variable {G : ℕ} {M : MarkedSurface G} {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {p : E → M.carrier} (F₀ : Finset M.Curve) {C : Finset M.Curve}
  {y : M.Curve} {d : C ⊕ Unit → SimpleClosedCurve (𝓡 2) M.carrier}

/-- The piece of a curve between two consecutive crossings with a multicurve, with lifts of the
curve and of the two members at its ends. -/
structure IsPassage (d : C ⊕ Unit → SimpleClosedCurve (𝓡 2) M.carrier) (Y L₁ L₂ : C(ℝ, E))
    (i j : C) (h₁ h₂ : Canon.deckTransformations p) (a b x₁ x₂ : ℝ) : Prop where
  /-- The lift of the curve. -/
  lift : ∀ t, p (Y t) = d (.inr ()) t
  /-- The lift of the first member. -/
  lift₁ : ∀ t, p (L₁ t) = d (.inl i) t
  /-- The lift of the second member. -/
  lift₂ : ∀ t, p (L₂ t) = d (.inl j) t
  /-- The transformation of the first lift. -/
  move₁ : ∀ t, L₁ (t + 1) = h₁ • L₁ t
  /-- The transformation of the second lift. -/
  move₂ : ∀ t, L₂ (t + 1) = h₂ • L₂ t
  /-- The parameters at the ends are less than a period apart. -/
  near : |x₂ - x₁| < 1
  /-- The piece is not empty. -/
  lt : a < b
  /-- The piece is at most a period. -/
  le : b ≤ a + 1
  /-- The first end. -/
  start : Y a = L₁ x₁
  /-- The second end. -/
  finish : Y b = L₂ x₂
  /-- There is no crossing between. -/
  free : ∀ t ∈ Ioo a b, ∀ c : C, d (.inr ()) t ∉ (d (.inl c)).range

variable {Y L₁ L₂ : C(ℝ, E)} {i j : C} {h₁ h₂ k : Canon.deckTransformations p} {a b x₁ x₂ : ℝ}
  {F₀}

/-- Two members are equal or disjoint. -/
theorem members_eq_or_disjoint (hd : SimpleClosedCurve.IsMinimalFamily d)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, M.inter c c' = 0) (hdc : ∀ c : C, M.Carries (d (.inl c)) c.1.1)
    (c c' : C) : d (.inl c) = d (.inl c') ∨
      Disjoint (d (.inl c)).range (d (.inl c')).range := by
  by_cases h : c = c'
  · exact .inl (by rw [h])
  · exact .inr (disjoint_members hd hC hdc h)

/-- Walls over another curve which avoid a line over a member are folded by the powers of its
transformation. -/
theorem folds_zpow {x : M.Curve} (hx : x ∉ C) {ξ : SimpleClosedCurve (𝓡 2) M.carrier}
    (hξ : M.Carries ξ x.1) {W : TwoSidedFamily Unit M.carrier E} (hWs : ∀ i, W.set i = ξ.range)
    (hdc : ∀ c : C, M.Carries (d (.inl c)) c.1.1) {c : C} {L : C(ℝ, E)}
    (hL : ∀ t, W.proj (L t) = d (.inl c) t) {h : Canon.deckTransformations W.proj}
    (hh : ∀ t, L (t + 1) = h • L t) {n : ℤ} (hn : n ≠ 0) {D : W.Wall} (hD : ∀ t, L t ∉ D.1.2)
    {s : Bool} {t₀ : ℝ} (hs : W.configuration.side D (L t₀) = s) :
    Folds (h ^ n) (halfSet D (!s)) (halfSet D s) := by
  subst hs
  exact folds_of_avoids (isPreconnected_range L.continuous) (mem_range_self t₀) (h ^ n)
    (fun k => forall_mem_range.2 fun t => by
      rw [← zpow_mul, ← deckTransformations_apply_add_int h hh]
      exact mem_range_self _)
    (forall_mem_range.2 hD)
    (moveWall_ne (hdc c) hξ (fun e => hx (e ▸ c.2)) hWs hL hh hn D)

/-- A wall avoiding a lift sees it on one side. -/
theorem side_apply_eq {W : TwoSidedFamily Unit M.carrier E} {L : C(ℝ, E)} {D : W.Wall}
    (hD : ∀ t, L t ∉ D.1.2) (u v : ℝ) :
    W.configuration.side D (L u) = W.configuration.side D (L v) :=
  TwoSidedFamily.side_eq_of_isPreconnected L.continuous isPreconnected_univ (fun t _ => hD t)
    (mem_univ u) (mem_univ v)

namespace IsPassage

variable (P : IsPassage d Y L₁ L₂ i j h₁ h₂ a b x₁ x₂) (hd : SimpleClosedCurve.IsMinimalFamily d)
  (hC : ∀ c ∈ C, ∀ c' ∈ C, M.inter c c' = 0) (hdc : ∀ c : C, M.Carries (d (.inl c)) c.1.1)

include P

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- The middle is between the ends. -/
theorem mid_mem : (a + b) / 2 ∈ Ioo a b := by
  constructor <;> linarith [P.lt]

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- The translates of the first end lie on the curve. -/
theorem mem_range₁ (n : ℤ) : d (.inl i) (x₁ + n) ∈ (d (.inr ())).range :=
  ⟨a, by rw [← P.lift₁, deckTransformations_apply_add_int h₁ P.move₁,
    show p (h₁ ^ n • L₁ x₁) = p (L₁ x₁) from (h₁ ^ n).2 _, ← P.start, P.lift]⟩

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- The translates of the second end lie on the curve. -/
theorem mem_range₂ (n : ℤ) : d (.inl j) (x₂ + n) ∈ (d (.inr ())).range :=
  ⟨b, by rw [← P.lift₂, deckTransformations_apply_add_int h₂ P.move₂,
    show p (h₂ ^ n • L₂ x₂) = p (L₂ x₂) from (h₂ ^ n).2 _, ← P.finish, P.lift]⟩

include hd hC hdc in
/-- No wall of the multicurve lies between the middle and its translates along the lines. -/
theorem sepWalls_line {W : TwoSidedFamily Unit M.carrier E} (hWp : W.proj = p) (e : C)
    (hWs : ∀ i, W.set i = (d (.inl e)).range) :
    sepWalls W (Y ((a + b) / 2)) (h₁.1 (Y ((a + b) / 2))) = ∅ ∧
      sepWalls W (Y ((a + b) / 2)) (h₂.1 (Y ((a + b) / 2))) = ∅ := by
  have hrel := members_eq_or_disjoint hd hC hdc
  obtain ⟨hY, hL₁, hL₂, hh₁, hh₂, -, -, -, ha, hb, hfree⟩ := id P
  set m := (a + b) / 2
  have hmI : m ∈ Ioo a b := P.mid_mem
  subst hWp
  constructor
  · refine sepWalls_line_eq_empty hWs (hrel e i) hY hL₁ hh₁ ha (hfree m hmI e) fun t ht hne =>
      hfree t ?_ e
    rw [uIcc_of_ge hmI.1.le] at ht
    exact ⟨lt_of_le_of_ne ht.1 hne.symm, ht.2.trans_lt hmI.2⟩
  · refine sepWalls_line_eq_empty hWs (hrel e j) hY hL₂ hh₂ hb (hfree m hmI e) fun t ht hne =>
      hfree t ?_ e
    rw [uIcc_of_le hmI.2.le] at ht
    exact ⟨hmI.1.trans_le ht.1, lt_of_le_of_ne ht.2 hne⟩

/-- The bounds for the segments from the first end. -/
theorem ncard_segments (o : ManifoldOrientation (𝓡 2) M.carrier)
    {W : TwoSidedFamily Unit M.carrier E} {θ : SimpleClosedCurve (𝓡 2) M.carrier}
    (hWp : W.proj = p) (hWs : ∀ i, W.set i = θ.range) (hgen : θ.IsGenericTo d) :
    (sepWalls W (Y a) (Y b)).ncard ≤ ((d (.inr ())).range ∩ θ.range).ncard ∧
      (∀ (c : C) (L : C(ℝ, E)), (∀ t, p (L t) = d (.inl c) t) → ∀ u v : ℝ, |v - u| ≤ 1 →
        d (.inl c) u ∈ (d (.inr ())).range → d (.inl c) v ∈ (d (.inr ())).range →
        (sepWalls W (L u) (L v)).ncard ≤ ((d (.inl c)).range ∩ θ.range).ncard) ∧
      W.proj (Y a) ∉ ⋃ i, W.set i ∧ W.proj (Y b) ∉ ⋃ i, W.set i := by
  obtain ⟨hY, hL₁, hL₂, -, -, -, hab, hba, ha, hb, -⟩ := id P
  have hd0 : ∀ c : C, (Sum.inr () : C ⊕ Unit) ≠ .inl c := fun c => by simp
  set η := d (.inr ()) with hη
  subst hWp
  have hoff : ∀ (c : C) s, d (.inl c) s ∈ η.range → d (.inl c) s ∉ θ.range := fun c s h h' =>
    disjoint_left.1 (hgen.triple (.inr ()) (.inl c) (hd0 c)) ⟨h', h⟩ ⟨s, rfl⟩
  have hηa : η a ∉ θ.range := fun h => hoff i x₁ ⟨a, by rw [← hY, ha, hL₁]⟩
    (by rwa [← hL₁, ← ha, hY])
  have hηb : η b ∉ θ.range := fun h => hoff j x₂ ⟨b, by rw [← hY, hb, hL₂]⟩
    (by rwa [← hL₂, ← hb, hY])
  refine ⟨ncard_sepWalls_segment o hWs (hgen.transverse _).symm hY
    (abs_le.2 ⟨by linarith, by linarith⟩) hηa hηb, fun c L hL u v huv hu hv =>
    ncard_sepWalls_segment o hWs (hgen.transverse _).symm hL huv (hoff c u hu) (hoff c v hv),
    fun h => ?_, fun h => ?_⟩ <;>
  obtain ⟨i', hi⟩ := mem_iUnion.1 h <;> rw [hWs i', hY] at hi
  exacts [hηa hi, hηb hi]

include hd hdc in
/-- The bounds from above for the class of one transformation. -/
theorem bounds_of_isAxisClass (hp : IsCoveringMap p) (hps : Surjective p)
    (hdy : M.Carries (d (.inr ())) y.1) {z : M.Curve} (hz : M.IsAxisClass p k z)
    (hzero : ∀ (W : TwoSidedFamily Unit M.carrier E) (e : C), W.proj = p →
      (∀ i, W.set i = (d (.inl e)).range) →
        sepWalls W (Y ((a + b) / 2)) (k.1 (Y ((a + b) / 2))) = ∅)
    (hle : ∀ (W : TwoSidedFamily Unit M.carrier E) (θ : SimpleClosedCurve (𝓡 2) M.carrier),
      W.proj = p → (∀ i, W.set i = θ.range) → θ.IsGenericTo d →
        (sepWalls W (Y a) (k.1 (Y a))).ncard ≤ 2 * (((d (.inr ())).range ∩ θ.range).ncard +
          ∑ c : C, ((d (.inl c)).range ∩ θ.range).ncard)) :
    (∀ c ∈ C, M.inter c z = 0) ∧
      ∀ q, M.inter q z ≤ 2 * (M.inter q y + (M.curveData F₀).weight C q) := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨hY, hL₁, -, -, -, -, -, -, ha, -, hfree⟩ := id P
  have hd0 : ∀ c : C, (Sum.inr () : C ⊕ Unit) ≠ .inl c := fun c => by simp
  set m := (a + b) / 2
  have hmI : m ∈ Ioo a b := P.mid_mem
  set η := d (.inr ()) with hη
  refine ⟨fun c hc => ?_, fun q => ?_⟩
  · obtain ⟨W, hWp, hWs, hW⟩ := exists_wallFamily_inter_le hp hps (hdc ⟨c, hc⟩)
    have := hW hz (Y m) (by rw [hY]; exact hfree m hmI ⟨c, hc⟩)
    rw [hzero W ⟨c, hc⟩ hWp hWs, ncard_empty] at this
    exact Nat.le_zero.1 this
  · obtain ⟨θ₀, hθ₀⟩ := q.2
    obtain ⟨θ, hgen, hhom, hmin⟩ := exists_homotopic_isMinimalWith o hd hθ₀.not_null
    have hθ : M.Carries θ q.1 := hθ₀.of_isHomotopicTo hhom
    obtain ⟨W, hWp, hWs, hW⟩ := exists_wallFamily_inter_le hp hps hθ
    refine (hW hz (Y a) ?_).trans ((hle W θ hWp hWs hgen).trans (le_of_eq ?_))
    · rw [hY]
      refine fun h => disjoint_left.1 (hgen.triple (.inr ()) (.inl i) (hd0 i))
        ⟨h, mem_range_self a⟩ ⟨x₁, ?_⟩
      show d (.inl i) x₁ = η a
      rw [← hL₁, ← ha, hY]
    · have hc : ∀ c : C, ((d (.inl c)).range ∩ θ.range).ncard = M.inter c.1 q := fun c =>
        (inter_eq_ncard (hdc c) hθ (hgen.transverse _).symm (hmin _).2).symm
      rw [← inter_eq_ncard hdy hθ (hgen.transverse (.inr ())).symm (hmin _).2, M.inter_comm y q,
        Finset.sum_congr rfl fun c _ => hc c, Finset.sum_coe_sort C fun c => M.inter c q]
      rfl

include hd hC hdc in
/-- **One band sum.**  The classes of a single band sum of the passage. -/
theorem exists_classes_single (hp : IsCoveringMap p) (hps : Surjective p)
    (hdy : M.Carries (d (.inr ())) y.1) {κ₁ κ₂ : ℤ} (hκ₁ : κ₁ = 1 ∨ κ₁ = -1)
    (hκ₂ : κ₂ = 1 ∨ κ₂ = -1) (hcurve : HasCurve p (h₁ ^ κ₁ * h₂ ^ κ₂)) :
    ∃ Z : Finset M.Curve, Z.card ≤ 2 ∧
      (∀ z ∈ Z, (∀ c ∈ C, M.inter c z = 0) ∧
        ∀ q, M.inter q z ≤ 2 * (M.inter q y + (M.curveData F₀).weight C q)) ∧
      ∀ x ∉ C, ∀ ξ : SimpleClosedCurve (𝓡 2) M.carrier, M.Carries ξ x.1 →
        ∀ W : TwoSidedFamily Unit M.carrier E, W.proj = p → (∀ i, W.set i = ξ.range) →
          {D : W.Wall | (∀ t, L₁ t ∉ D.1.2) ∧ (∀ t, L₂ t ∉ D.1.2) ∧
            W.configuration.side D (L₁ x₁) ≠ W.configuration.side D (L₂ x₂)}.encard ≤
            ((2 * ∑ z ∈ Z, M.inter x z : ℕ) : ℕ∞) := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨hY, hL₁, hL₂, hh₁, hh₂, -, -, -, ha, hb, hfree⟩ := id P
  set η := d (.inr ()) with hη
  set m := (a + b) / 2
  have hmI : m ∈ Ioo a b := P.mid_mem
  have hshift₁ := deckTransformations_apply_add_int h₁ hh₁
  have hshift₂ := deckTransformations_apply_add_int h₂ hh₂
  have hfirst0 : d (.inl i) x₁ ∈ η.range := by simpa using P.mem_range₁ 0
  have hsecond0 : d (.inl j) x₂ ∈ η.range := by simpa using P.mem_range₂ 0
  have hfirst := P.mem_range₁
  have hsecond := P.mem_range₂
  have hsum : ∀ (θ : SimpleClosedCurve (𝓡 2) M.carrier) (c : C),
      ((d (.inl c)).range ∩ θ.range).ncard ≤
        ∑ c : C, ((d (.inl c)).range ∩ θ.range).ncard := fun θ c =>
    Finset.single_le_sum (fun c _ => Nat.zero_le ((d (.inl c)).range ∩ θ.range).ncard)
      (Finset.mem_univ c)
  have hle1 : ∀ n : ℤ, (n = 1 ∨ n = -1) → ∀ x : ℝ, |x + (n : ℝ) - x| ≤ 1 := fun n hn x => by
    rcases hn with rfl | rfl <;> simp
  have hcurve' : HasCurve p (h₁ ^ κ₁ * h₂ ^ κ₂)⁻¹ := by
    obtain ⟨s, L, g, hg, h⟩ := hcurve
    exact ⟨s, L, g, by simpa [or_comm] using hg, h⟩
  obtain ⟨Z, hZ1, hZ, hZne⟩ := exists_classSet hp hcurve'
  refine ⟨Z, hZ1.trans (by norm_num), fun z hz => P.bounds_of_isAxisClass hd hdc hp hps hdy
    (hZ z hz) (fun W e hWp hWs => ?_) fun W θ hWp hWs hgen => ?_, fun x hx ξ hξ W hWp hWs => ?_⟩
  · obtain ⟨l₁, l₂⟩ := P.sepWalls_line hd hC hdc hWp e hWs
    subst hWp
    have hu : W.proj (Y m) ∉ ⋃ i, W.set i := fun h => hfree m hmI e <| by
      obtain ⟨i', hi'⟩ := mem_iUnion.1 h
      rwa [hWs i', hY] at hi'
    have := sepWalls_zpow_smul_eq_empty (n := -1) hu (sepWalls_mul_smul_eq_empty hu
      (sepWalls_zpow_smul_eq_empty (h := h₁) hu l₁ hκ₁)
      (sepWalls_zpow_smul_eq_empty (h := h₂) hu l₂ hκ₂)) (.inr rfl)
    rwa [zpow_neg_one] at this
  · obtain ⟨g₁, g₂, hua, hub⟩ := P.ncard_segments o hWp hWs hgen
    rw [← hη] at g₁
    subst hWp
    have e₁ := g₂ i L₁ hL₁ x₁ (x₁ + κ₁) (hle1 κ₁ hκ₁ x₁) hfirst0 (hfirst κ₁)
    have e₂ := g₂ j L₂ hL₂ x₂ (x₂ + κ₂) (hle1 κ₂ hκ₂ x₂) hsecond0 (hsecond κ₂)
    rw [hshift₁, ← ha] at e₁
    rw [hshift₂, ← hb] at e₂
    have hinv : ((h₁ ^ κ₁ * h₂ ^ κ₂)⁻¹).1 (Y a) = (h₁ ^ κ₁ * h₂ ^ κ₂)⁻¹ • Y a := rfl
    have hoffk : ∀ (k : Canon.deckTransformations W.proj) u, W.proj u ∉ ⋃ i, W.set i →
        W.proj (k • u) ∉ ⋃ i, W.set i := fun k u hu => by
      rwa [show W.proj (k • u) = W.proj u from k.2 u]
    have h3 : (sepWalls W (Y a) ((h₁ ^ κ₁ * h₂ ^ κ₂) • Y a)).ncard ≤
        2 * (η.range ∩ θ.range).ncard + ((d (.inl i)).range ∩ θ.range).ncard +
          ((d (.inl j)).range ∩ θ.range).ncard := by
      refine (ncard_sepWalls_le_add _ (h₁ ^ κ₁ • Y a) _).trans ?_
      rw [mul_smul, ncard_sepWalls_smul _ hua (hoffk _ _ hua)]
      have e₄ := (ncard_sepWalls_le_add (F := W) (Y a) (Y b) (h₂ ^ κ₂ • Y a)).trans
        (Nat.add_le_add g₁ ((ncard_sepWalls_le_add (Y b) (h₂ ^ κ₂ • Y b) _).trans
          (Nat.add_le_add e₂ (le_of_eq (by
            rw [ncard_sepWalls_smul _ hub hua, sepWalls_comm])))))
      omega
    rw [hinv, ← ncard_sepWalls_smul (h₁ ^ κ₁ * h₂ ^ κ₂) hua (hoffk _ _ hua), smul_inv_smul,
      sepWalls_comm]
    refine h3.trans ?_
    linarith [hsum θ i, hsum θ j]
  · subst hWp
    rcases Z.eq_empty_or_nonempty with hZ0 | ⟨z, hz⟩
    · refine le_of_eq_of_le (encard_eq_zero.2 (eq_empty_of_forall_notMem fun D hD => ?_))
        zero_le
      have hk1 : (h₁ ^ κ₁ * h₂ ^ κ₂)⁻¹ = 1 := by
        by_contra h
        simpa [hZ0] using hZne h
      obtain ⟨hD₁, hD₂, hside⟩ := hD
      set s := W.configuration.side D (L₁ x₁) with hs
      have hs₂ : W.configuration.side D (L₂ x₂) = !s := Bool.eq_not_iff.2 hside.symm
      have hc : Folds (h₁ ^ (-κ₁)) (halfSet D (!s)) (halfSet D s) :=
        folds_zpow hx hξ hWs hdc hL₁ hh₁ (by omega) hD₁ hs.symm
      have hb' : Folds (h₂ ^ (-κ₂)) (halfSet D s) (halfSet D (!s)) := by
        simpa using folds_zpow hx hξ hWs hdc hL₂ hh₂ (n := -κ₂) (by omega) hD₂ hs₂
      refine (isAxisAcross_mul (U := halfSet D (!s)) (V := halfSet D s) (q₁ := L₁ x₁)
        (q₂ := L₂ x₂) ⟨hD₁ _, rfl⟩ ⟨hD₂ _, hs₂⟩ hc hb'
        ?_).ne_one (disjoint_halfSet D s) ?_
      · rw [← zpow_neg, neg_neg, ← hshift₂]
        exact ⟨hD₂ _, (side_apply_eq hD₂ _ _).trans hs₂⟩
      · rw [zpow_neg, zpow_neg, ← mul_inv_rev]
        exact hk1
    · refine le_trans (encard_across_le_inter hξ hWs (hZ z hz) (q₁ := L₁ x₁) (q₂ := L₂ x₂)
        fun D hD => ?_) (Nat.cast_le.2 (le_mul_of_one_le_of_le one_le_two
          (Finset.single_le_sum (fun z _ => Nat.zero_le (M.inter x z)) hz)))
      obtain ⟨hD₁, hD₂, hside⟩ := hD
      set s := W.configuration.side D (L₁ x₁) with hs
      have hs₂ : W.configuration.side D (L₂ x₂) = !s := Bool.eq_not_iff.2 hside.symm
      have hc : Folds (h₁ ^ (-κ₁)) (halfSet D (!s)) (halfSet D s) :=
        folds_zpow hx hξ hWs hdc hL₁ hh₁ (by omega) hD₁ hs.symm
      have hb' : Folds (h₂ ^ (-κ₂)) (halfSet D s) (halfSet D (!s)) := by
        simpa using folds_zpow hx hξ hWs hdc hL₂ hh₂ (n := -κ₂) (by omega) hD₂ hs₂
      refine ⟨s, ?_⟩
      rw [mul_inv_rev, ← zpow_neg, ← zpow_neg]
      refine isAxisAcross_mul ⟨hD₁ _, rfl⟩ ⟨hD₂ _, hs₂⟩ hc hb' ?_
      rw [← zpow_neg, neg_neg, ← hshift₂]
      exact ⟨hD₂ _, (side_apply_eq hD₂ _ _).trans hs₂⟩

include hd hC hdc in
/-- No wall of the multicurve lies between the middle and its translate by a transformation which
carries the first line to the second and joins their sides along the passage. -/
theorem sepWalls_joining (hij : d (.inl i) = d (.inl j)) (hk : ∀ t, k • L₁ t = L₂ t) {H : Set E}
    {v v' : ℝ} (hH : IsPreconnected H) (hHdis : Disjoint H (range L₁)) (hv : v ∈ Ioo a b)
    (hv' : v' ∈ Ioo a b) (hvH : Y v ∈ H) (hv'H : k⁻¹ • Y v' ∈ H)
    {W : TwoSidedFamily Unit M.carrier E} (hWp : W.proj = p) (e : C)
    (hWs : ∀ i, W.set i = (d (.inl e)).range) :
    sepWalls W (Y ((a + b) / 2)) (k.1 (Y ((a + b) / 2))) = ∅ := by
  have hrel := members_eq_or_disjoint hd hC hdc
  obtain ⟨hY, hL₁, hL₂, -, -, -, -, -, ha, hb, hfree⟩ := id P
  set η := d (.inr ()) with hη
  set m := (a + b) / 2
  have hmI : m ∈ Ioo a b := P.mid_mem
  subst hWp
  refine eq_empty_of_forall_notMem fun D hD => hD ?_
  have hoff : ∀ {t}, η t ∉ (d (.inl e)).range → Y t ∉ D.1.2 := fun ht hmem => ht <| by
    rw [← hY, ← hWs D.1.1]
    exact D.proj_mem hmem
  have hseg' : ∀ {D : W.Wall} {t u}, t ∈ Ioo a b → u ∈ Ioo a b →
      W.configuration.side D (Y t) = W.configuration.side D (Y u) := fun {D t u} ht hu =>
    TwoSidedFamily.side_eq_of_isPreconnected Y.continuous isPreconnected_Ioo
      (fun w hw hmem => hfree w hw e (by rw [← hY, ← hWs D.1.1]; exact D.proj_mem hmem)) ht hu
  by_cases hmeet : ∃ t, L₂ t ∈ D.1.2
  · obtain ⟨t, ht⟩ := hmeet
    have hej : d (.inl e) = d (.inl j) := (hrel e j).resolve_right fun hdis =>
      disjoint_left.1 hdis (hWs D.1.1 ▸ D.proj_mem ht) (hL₂ t ▸ mem_range_self t)
    set D' := moveWall k⁻¹ D with hD'
    have hDD' : moveWall k D' = D := by rw [hD', ← moveWall_mul, mul_inv_cancel, moveWall_one]
    have hD'mem : L₁ t ∈ D'.1.2 := by
      have := smul_mem_moveWall k⁻¹ ht
      rwa [← hk, inv_smul_smul] at this
    have hrange : D'.1.2 = range L₁ := by
      rw [D'.eq_connectedComponentIn hD'mem, hWs, hej, ← hij]
      exact (d (.inl i)).component_eq_range W.isCoveringMap L₁.continuous hL₁ t
    have hHside : W.configuration.side D' (Y v) = W.configuration.side D' (k⁻¹ • Y v') :=
      decide_eq_decide.2 (TwoSidedLift.pos_iff_of_isPreconnected (map_continuous D'.sideFun) hH
        (fun z hz h0 => disjoint_left.1 hHdis hz (hrange ▸ (D'.sideFun_eq_zero z).1 h0))
        hvH hv'H)
    have hv'D' : k⁻¹ • Y v' ∉ D'.1.2 := fun h => disjoint_left.1 hHdis hv'H (hrange ▸ h)
    have e1 := side_smul k hv'D'
    rw [hDD', smul_inv_smul, ← hHside, hseg' hv hmI, hseg' hv' hmI] at e1
    have e2 := side_smul k (D := D') (x := Y m) fun h => hfree m hmI e (by
      rw [← hY, ← hWs D'.1.1]; exact D'.proj_mem h)
    rw [hDD', ← e1] at e2
    exact e2.symm
  · push Not at hmeet
    have hpath : ∀ t ∈ Icc m b, Y t ∉ D.1.2 := fun t ht => by
      rcases ht.2.eq_or_lt with e1 | e1
      · rw [e1, hb]; exact hmeet _
      · exact hoff (hfree t ⟨hmI.1.trans_le ht.1, e1⟩ e)
    have hpath' : ∀ t ∈ Icc a m, k • Y t ∉ D.1.2 := fun t ht => by
      rcases ht.1.eq_or_lt with e1 | e1
      · rw [← e1, ha, hk]; exact hmeet _
      · refine fun hmem => hfree t ⟨e1, ht.2.trans_lt hmI.2⟩ e ?_
        rw [← hY, ← hWs D.1.1, ← show W.proj (k • Y t) = W.proj (Y t) from k.2 _]
        exact D.proj_mem hmem
    rw [TwoSidedFamily.side_eq_of_isPreconnected Y.continuous isPreconnected_Icc hpath
        (left_mem_Icc.2 hmI.2.le) (right_mem_Icc.2 hmI.2.le), hb, side_apply_eq hmeet x₂ x₁, ← hk,
      ← ha]
    exact TwoSidedFamily.side_eq_of_isPreconnected (γ := fun t => k • Y t)
      (k.1.continuous.comp Y.continuous) isPreconnected_Icc hpath'
      (left_mem_Icc.2 hmI.1.le) (right_mem_Icc.2 hmI.1.le)

/-- The walls over a generic curve between the first end and its translates by the two band
sums. -/
theorem ncard_joining (o : ManifoldOrientation (𝓡 2) M.carrier) (hij' : i = j)
    (hk : ∀ t, k • L₁ t = L₂ t) {n : ℤ} (hn : n = 1 ∨ n = -1)
    {W : TwoSidedFamily Unit M.carrier E} {θ : SimpleClosedCurve (𝓡 2) M.carrier}
    (hWp : W.proj = p) (hWs : ∀ i, W.set i = θ.range) (hgen : θ.IsGenericTo d) :
    (sepWalls W (Y a) (k.1 (Y a))).ncard ≤ ((d (.inr ())).range ∩ θ.range).ncard +
        ((d (.inl j)).range ∩ θ.range).ncard ∧
      (sepWalls W (Y a) ((h₂ ^ n * k).1 (Y a))).ncard ≤ ((d (.inr ())).range ∩ θ.range).ncard +
        2 * ((d (.inl j)).range ∩ θ.range).ncard := by
  obtain ⟨-, -, hL₂, -, hh₂, hx, -, -, ha, hb, -⟩ := id P
  have hshift₂ := deckTransformations_apply_add_int h₂ hh₂
  have hfirst := P.mem_range₁
  set η := d (.inr ()) with hη
  have hsecond0 : d (.inl j) x₂ ∈ η.range := by simpa using P.mem_range₂ 0
  have hle1 : ∀ n : ℤ, (n = 1 ∨ n = -1) → ∀ x : ℝ, |x + (n : ℝ) - x| ≤ 1 := fun n hn x => by
    rcases hn with rfl | rfl <;> simp
  obtain ⟨g₁, g₂, -, -⟩ := P.ncard_segments o hWp hWs hgen
  rw [← hη] at g₁
  subst hWp
  have hx₁j : ∀ n : ℤ, d (.inl j) (x₁ + n) ∈ η.range := fun n => hij' ▸ hfirst n
  have hx₁j0 : d (.inl j) x₁ ∈ η.range := by simpa using hx₁j 0
  have e₁ := g₂ j L₂ hL₂ x₂ x₁ (by rw [abs_sub_comm]; exact hx.le) hsecond0 hx₁j0
  have e₂ := g₂ j L₂ hL₂ x₁ (x₁ + n) (hle1 n hn x₁) hx₁j0 (hx₁j n)
  have hka' : k.1 (Y a) = L₂ x₁ := by rw [ha]; exact hk x₁
  have hka'' : (h₂ ^ n * k).1 (Y a) = L₂ (x₁ + n) := by
    rw [hshift₂]
    show (h₂ ^ n).1 (k.1 (Y a)) = _
    rw [hka']
    rfl
  rw [hka', hka'']
  rw [← hb] at e₁
  have t₁ := ncard_sepWalls_le_add (F := W) (Y a) (Y b) (L₂ x₁)
  have t₂ := ncard_sepWalls_le_add (F := W) (Y a) (L₂ x₁) (L₂ (x₁ + n))
  constructor <;> omega

include hdc in
/-- Walls over a third curve which separate the lines without meeting them are seen by one of the
two band sums. -/
theorem encard_double_le (hk : ∀ t, k • L₁ t = L₂ t) {n : ℤ} (hn : n = 1 ∨ n = -1)
    {Z Z' : Finset M.Curve} (hZ : ∀ z ∈ Z, M.IsAxisClass p k z) (hZne : k ≠ 1 → Z.Nonempty)
    (hZ' : ∀ z ∈ Z', M.IsAxisClass p (h₂ ^ n * k) z) (hZne' : h₂ ^ n * k ≠ 1 → Z'.Nonempty)
    {x : M.Curve} (hx : x ∉ C) {ξ : SimpleClosedCurve (𝓡 2) M.carrier} (hξ : M.Carries ξ x.1)
    {W : TwoSidedFamily Unit M.carrier E} (hWp : W.proj = p) (hWs : ∀ i, W.set i = ξ.range) :
    {D : W.Wall | (∀ t, L₁ t ∉ D.1.2) ∧ (∀ t, L₂ t ∉ D.1.2) ∧
      W.configuration.side D (L₁ x₁) ≠ W.configuration.side D (L₂ x₂)}.encard ≤
      ((2 * ∑ z ∈ Z ∪ Z', M.inter x z : ℕ) : ℕ∞) := by
  classical
  obtain ⟨-, hL₁, hL₂, hh₁, hh₂, -, -, -, -, -, -⟩ := id P
  have hshift₂ := deckTransformations_apply_add_int h₂ hh₂
  subst hWp
  have hkh : SemiconjBy k h₁ h₂ := eq_of_smul_eq_smul W.isCoveringMap (e := L₁ 0) (by
    rw [mul_smul, mul_smul, ← hh₁, hk, hk, hh₂])
  set q₂ := L₂ x₂
  refine (encard_le_encard (t := {D : W.Wall | ∃ b, IsAxisAcross k (halfSet D (!b)) (halfSet D b)
      (L₁ x₁) q₂} ∪ {D : W.Wall | ∃ b, IsAxisAcross (h₂ ^ n * k) (halfSet D (!b)) (halfSet D b)
      (L₁ x₁) q₂}) fun D hD => ?_).trans ((encard_union_le _ _).trans ?_)
  · obtain ⟨hD₁, hD₂, hside⟩ := hD
    set s := W.configuration.side D (L₁ x₁) with hs
    have hs₂ : W.configuration.side D (L₂ x₂) = !s := Bool.eq_not_iff.2 hside.symm
    have hn0 : n ≠ 0 := by omega
    have hc : Folds (h₁ ^ n) (halfSet D (!s)) (halfSet D s) :=
      folds_zpow hx hξ hWs hdc hL₁ hh₁ hn0 hD₁ hs.symm
    have hb' : Folds (h₂ ^ n) (halfSet D s) (halfSet D (!s)) := by
      simpa using folds_zpow hx hξ hWs hdc hL₂ hh₂ hn0 hD₂ hs₂
    have hq₁ : L₁ x₁ ∈ halfSet D s := ⟨hD₁ _, rfl⟩
    have hq₂ : q₂ ∈ halfSet D (!s) := ⟨hD₂ _, hs₂⟩
    have hka : k⁻¹ • q₂ ∈ halfSet D s := by
      rw [show k⁻¹ • q₂ = L₁ x₂ from inv_smul_eq_iff.2 (hk x₂).symm]
      exact ⟨hD₁ _, side_apply_eq hD₁ _ _⟩
    have hka' : (h₂ ^ n * k)⁻¹ • q₂ ∈ halfSet D s := by
      rw [mul_inv_rev, mul_smul, ← zpow_neg, ← hshift₂,
        show k⁻¹ • L₂ (x₂ + ((-n : ℤ) : ℝ)) = L₁ (x₂ + ((-n : ℤ) : ℝ)) from
          inv_smul_eq_iff.2 (hk _).symm]
      exact ⟨hD₁ _, side_apply_eq hD₁ _ _⟩
    rcases ordered_or_ordered (disjoint_halfSet D s) hq₁ hq₂ hc hb'
        (hkh.zpow_right n).eq.symm (ordered_or_folds k hq₂ hka)
        (ordered_or_folds _ hq₂ hka') with h | h
    · exact .inl ⟨s, hq₁, hq₂, h.1, h.2, hka⟩
    · exact .inr ⟨s, hq₁, hq₂, h.1, h.2, hka'⟩
  · have hone : ∀ {k' : Canon.deckTransformations W.proj} {Z₀ : Finset M.Curve},
        (∀ z ∈ Z₀, M.IsAxisClass W.proj k' z) → (k' ≠ 1 → Z₀.Nonempty) → Z₀ ⊆ Z ∪ Z' →
        {D : W.Wall | ∃ b, IsAxisAcross k' (halfSet D (!b)) (halfSet D b) (L₁ x₁) q₂}.encard ≤
          ((∑ z ∈ Z ∪ Z', M.inter x z : ℕ) : ℕ∞) := by
      intro k' Z₀ hZ₀ hne hsub
      rcases Z₀.eq_empty_or_nonempty with h0 | ⟨z, hz⟩
      · refine le_of_eq_of_le (encard_eq_zero.2 (eq_empty_of_forall_notMem ?_)) zero_le
        rintro D ⟨b', hD⟩
        simpa [h0] using hne (hD.ne_one (disjoint_halfSet D b'))
      · exact (encard_across_le_inter hξ hWs (hZ₀ z hz) fun D hD => hD).trans
          (Nat.cast_le.2 (Finset.single_le_sum (fun z _ => Nat.zero_le (M.inter x z)) (hsub hz)))
    rw [two_mul, Nat.cast_add]
    exact add_le_add (hone hZ hZne Finset.subset_union_left)
      (hone hZ' hZne' Finset.subset_union_right)

include hd hC hdc in
/-- **Two band sums.**  The classes of the two band sums of a passage from a member to itself. -/
theorem exists_classes_double (hp : IsCoveringMap p) (hps : Surjective p)
    (hdy : M.Carries (d (.inr ())) y.1) (hij : d (.inl i) = d (.inl j))
    {n : ℤ} (hn : n = 1 ∨ n = -1) (hk : ∀ t, k • L₁ t = L₂ t) (hcurve : HasCurve p k)
    (hcurve' : HasCurve p (h₂ ^ n * k)) {H : Set E} {v v' : ℝ} (hH : IsPreconnected H)
    (hHdis : Disjoint H (range L₁)) (hv : v ∈ Ioo a b) (hv' : v' ∈ Ioo a b) (hvH : Y v ∈ H)
    (hv'H : k⁻¹ • Y v' ∈ H) :
    ∃ Z : Finset M.Curve, Z.card ≤ 2 ∧
      (∀ z ∈ Z, (∀ c ∈ C, M.inter c z = 0) ∧
        ∀ q, M.inter q z ≤ 2 * (M.inter q y + (M.curveData F₀).weight C q)) ∧
      ∀ x ∉ C, ∀ ξ : SimpleClosedCurve (𝓡 2) M.carrier, M.Carries ξ x.1 →
        ∀ W : TwoSidedFamily Unit M.carrier E, W.proj = p → (∀ i, W.set i = ξ.range) →
          {D : W.Wall | (∀ t, L₁ t ∉ D.1.2) ∧ (∀ t, L₂ t ∉ D.1.2) ∧
            W.configuration.side D (L₁ x₁) ≠ W.configuration.side D (L₂ x₂)}.encard ≤
            ((2 * ∑ z ∈ Z, M.inter x z : ℕ) : ℕ∞) := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨hY, -, -, -, -, -, -, -, -, -, hfree⟩ := id P
  set m := (a + b) / 2
  have hmI : m ∈ Ioo a b := P.mid_mem
  have hsum : ∀ (θ : SimpleClosedCurve (𝓡 2) M.carrier) (c : C),
      ((d (.inl c)).range ∩ θ.range).ncard ≤
        ∑ c : C, ((d (.inl c)).range ∩ θ.range).ncard := fun θ c =>
    Finset.single_le_sum (fun c _ => Nat.zero_le ((d (.inl c)).range ∩ θ.range).ncard)
      (Finset.mem_univ c)
  have hij' : i = j := by
    by_contra h
    exact disjoint_left.1 (disjoint_members hd hC hdc h) ⟨0, rfl⟩ ⟨0, by rw [hij]⟩
  classical
  obtain ⟨Z, hZ1, hZ, hZne⟩ := exists_classSet hp hcurve
  obtain ⟨Z', hZ1', hZ', hZne'⟩ := exists_classSet hp hcurve'
  refine ⟨Z ∪ Z', (Finset.card_union_le _ _).trans (by omega), fun z hz => ?_,
    fun x hx ξ hξ W hWp hWs => P.encard_double_le hdc hk hn hZ hZne hZ' hZne' hx hξ hWp hWs⟩
  have hzero : ∀ (W : TwoSidedFamily Unit M.carrier E) (e : C), W.proj = p →
      (∀ i, W.set i = (d (.inl e)).range) → sepWalls W (Y m) (k.1 (Y m)) = ∅ :=
    fun W e hWp hWs => P.sepWalls_joining hd hC hdc hij hk hH hHdis hv hv' hvH hv'H hWp e hWs
  rcases Finset.mem_union.1 hz with hz | hz
  · exact P.bounds_of_isAxisClass hd hdc hp hps hdy (hZ z hz) hzero fun W θ hWp hWs hgen => by
      linarith [(P.ncard_joining o hij' hk hn hWp hWs hgen).1, hsum θ j]
  · refine P.bounds_of_isAxisClass hd hdc hp hps hdy (hZ' z hz) (fun W e hWp hWs => ?_)
      fun W θ hWp hWs hgen => by
        linarith [(P.ncard_joining o hij' hk hn hWp hWs hgen).2, hsum θ j]
    have l₃ := hzero W e hWp hWs
    obtain ⟨-, l₂⟩ := P.sepWalls_line hd hC hdc hWp e hWs
    subst hWp
    have hu : W.proj (Y m) ∉ ⋃ i, W.set i := fun h => hfree m hmI e <| by
      obtain ⟨i', hi'⟩ := mem_iUnion.1 h
      rwa [hWs i', hY] at hi'
    exact sepWalls_mul_smul_eq_empty hu (sepWalls_zpow_smul_eq_empty (h := h₂) hu l₂ hn) l₃

end IsPassage

variable (F₀)

/-- **One passage.**  The classes of the band sums between two consecutive crossings. -/
theorem exists_passageClasses (hp : IsCoveringMap p) (hps : Surjective p)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, M.inter c c' = 0) (hd : SimpleClosedCurve.IsMinimalFamily d)
    (hdc : ∀ c : C, M.Carries (d (.inl c)) c.1.1) (hdy : M.Carries (d (.inr ())) y.1)
    (P : IsPassage d Y L₁ L₂ i j h₁ h₂ a b x₁ x₂) :
    ∃ Z : Finset M.Curve, Z.card ≤ 2 ∧
      (∀ z ∈ Z, (∀ c ∈ C, M.inter c z = 0) ∧
        ∀ q, M.inter q z ≤ 2 * (M.inter q y + (M.curveData F₀).weight C q)) ∧
      ∀ x ∉ C, ∀ ξ : SimpleClosedCurve (𝓡 2) M.carrier, M.Carries ξ x.1 →
        ∀ W : TwoSidedFamily Unit M.carrier E, W.proj = p → (∀ i, W.set i = ξ.range) →
          {D : W.Wall | (∀ t, L₁ t ∉ D.1.2) ∧ (∀ t, L₂ t ∉ D.1.2) ∧
            W.configuration.side D (L₁ x₁) ≠ W.configuration.side D (L₂ x₂)}.encard ≤
            ((2 * ∑ z ∈ Z, M.inter x z : ℕ) : ℕ∞) := by
  obtain ⟨o⟩ := M.nonempty_orientation
  have hd0 : ∀ c : C, (Sum.inr () : C ⊕ Unit) ≠ .inl c := fun c => by simp
  rcases exists_axes o hp (hd.transverse (hd0 i)) (hd.transverse (hd0 j))
      (members_eq_or_disjoint hd hC hdc i j) P.lift P.lift₁ P.lift₂ P.move₁ P.move₂ P.near P.lt
      P.le P.start P.finish (fun t ht => ⟨P.free t ht i, P.free t ht j⟩) with
    ⟨κ₁, κ₂, hκ₁, hκ₂, hcurve⟩ |
    ⟨hij, k, n, hn, hk, hcurve, hcurve', H, v, v', hH, hHdis, hv, hv', hvH, hv'H⟩
  · exact P.exists_classes_single hd hC hdc hp hps hdy hκ₁ hκ₂ hcurve
  · exact P.exists_classes_double hd hC hdc hp hps hdy hij hn hk hcurve hcurve' hH hHdis hv hv'
      hvH hv'H

end MarkedSurface

end NormalSurfaces.Conjugacy

end
