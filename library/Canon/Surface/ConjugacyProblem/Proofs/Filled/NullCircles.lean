/-
Circles that are not null-homotopic separate what the level separates.
-/
import Canon.Bridge.Proofs.Surface.CurveGraph.DisjointMembers
import Canon.Other.Proofs.Lemmas.Manifold.Surface.EmbeddedEdge

/-!
# Null-homotopic circles of a level

A null-homotopic simple closed curve has a disc on exactly one of its sides, and this disc misses
every disjoint curve that is not null-homotopic.  So, when a function is below a value just on
one side of each circle of that level, being below it, corrected by the parity of the number of
discs of null-homotopic circles, changes only across the other circles: a connected set missing
these cannot hold points of curves which are not null-homotopic above and below the value.

## Main results

* `NormalSurfaces.Conjugacy.false_of_isPreconnected`: the separation.
-/

noncomputable section

open Set Function Filter Topology Canon Surface
open scoped Manifold ContDiff Topology

namespace NormalSurfaces.Conjugacy

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- A null-homotopic curve has a disc on just one side, which holds no disjoint curve that is not
null-homotopic. -/
theorem exists_disc_side (o : ManifoldOrientation (𝓡 2) F) {γ : SimpleClosedCurve (𝓡 2) F}
    (hnull : ∃ z, LoopHomotopic γ.toFun fun _ => z) {b : ℝ × ℝ → F} (hb : IsAnnularBand (𝓡 2) b)
    (hbγ : hb.parallel 0 = γ) :
    ∃ (D : Set F) (σ : Bool), IsOpen D ∧ closure D ⊆ D ∪ γ.range ∧ Disjoint D γ.range ∧
      (∀ q : ℝ × ℝ, q.2 ≠ 0 → (b q ∈ D ↔ (σ = true ↔ 0 < q.2))) ∧
      ∀ a : SimpleClosedCurve (𝓡 2) F, (∀ z, ¬ LoopHomotopic a.toFun fun _ => z) →
        Disjoint a.range γ.range → Disjoint a.range D := by
  have hd : γ.BoundsDisc := by
    by_contra h
    obtain ⟨z, hz⟩ := hnull
    exact γ.not_loopHomotopic_const_of_not_boundsDisk o h z hz
  obtain ⟨g, U, hg, hfr, hin⟩ := hd.exists_domain
  set D := g '' U
  have hDγ : Disjoint D γ.range := hfr ▸ hg.disjoint_edge
  have hcl : closure D ⊆ D ∪ γ.range := hfr ▸ hg.closure_image
  have hcore : ∀ t, b (t, 0) = γ t := fun t => by rw [← hbγ]; rfl
  have hor : ∀ {S : Set ℝ}, IsConnected S → (0 : ℝ) ∉ S →
      b '' (univ ×ˢ S) ⊆ D ∨ Disjoint (b '' (univ ×ˢ S)) D := by
    intro S hS h0
    by_contra! h
    obtain ⟨z, hzS, hzD⟩ := not_disjoint_iff.1 h.2
    refine h.1 ?_
    have h' := hg.image_eq_connectedComponentIn hzD
    rw [hfr] at h'
    rw [show D = g '' U from rfl, h']
    exact (hb.isConnected_image_prod hS).isPreconnected.subset_connectedComponentIn hzS
      (hb.image_prod_subset_compl hcore h0)
  have hnb : ¬ (b '' (univ ×ˢ Ioi 0) ⊆ D ∧ b '' (univ ×ˢ Iio 0) ⊆ D) :=
    hg.not_both_sides hb (by rw [hfr, ← IsAnnularBand.range_core hcore])
  have hna : ¬ (Disjoint (b '' (univ ×ˢ Ioi 0)) D ∧ Disjoint (b '' (univ ×ˢ Iio 0)) D) := by
    rintro ⟨h₁, h₂⟩
    obtain ⟨z, hz, hz0⟩ := hfr.ge (⟨0, rfl⟩ : γ 0 ∈ γ.range)
    have hmem : γ 0 ∈ closure D := hz0 ▸ hg.subset_closure_image (mem_image_of_mem g
      (frontier_subset_closure hz))
    obtain ⟨w, hw, hwD⟩ := mem_closure_iff.1 hmem _ hb.isLocalDiffeomorph.isOpen_range
      ⟨(0, 0), hcore 0⟩
    rcases IsAnnularBand.range_subset_sides hcore hw with (h | h) | h
    exacts [disjoint_left.1 h₁ h hwD, disjoint_left.1 hDγ hwD h, disjoint_left.1 h₂ h hwD]
  have hcurve : ∀ a : SimpleClosedCurve (𝓡 2) F, (∀ z, ¬ LoopHomotopic a.toFun fun _ => z) →
      Disjoint a.range γ.range → Disjoint a.range D := fun a ha hdis => by
    by_contra h
    obtain ⟨z, hza, hzD⟩ := not_disjoint_iff.1 h
    have h' := hg.image_eq_connectedComponentIn hzD
    rw [hfr] at h'
    have hsub : a.range ⊆ D := by
      rw [show D = g '' U from rfl, h']
      exact (isPreconnected_range a.contMDiff_toFun.continuous).subset_connectedComponentIn hza
        (disjoint_left.1 hdis)
    obtain ⟨w, hw⟩ := Surface.BoundsDisk.exists_loopHomotopic_const
      (show BoundsDisk a.range from hin a hsub) a.contMDiff_toFun.continuous a.periodic
      fun t => mem_range_self t
    exact ha w hw
  rcases hor isConnected_Ioi self_notMem_Ioi with hp | hp <;>
    rcases hor isConnected_Iio self_notMem_Iio with hn | hn
  · exact absurd ⟨hp, hn⟩ hnb
  · refine ⟨D, true, hg.isOpen_image, hcl, hDγ, fun q hq => ?_, hcurve⟩
    rcases hq.lt_or_gt with h | h
    · exact iff_of_false (disjoint_left.1 hn ⟨q, ⟨trivial, h⟩, rfl⟩) (by simp [h.le])
    · exact iff_of_true (hp ⟨q, ⟨trivial, h⟩, rfl⟩) (by simp [h])
  · refine ⟨D, false, hg.isOpen_image, hcl, hDγ, fun q hq => ?_, hcurve⟩
    rcases hq.lt_or_gt with h | h
    · exact iff_of_true (hn ⟨q, ⟨trivial, h⟩, rfl⟩) (by simp [h.le])
    · exact iff_of_false (disjoint_left.1 hp ⟨q, ⟨trivial, h⟩, rfl⟩) (by simp [h])
  · exact absurd ⟨hp, hn⟩ hna

omit [IsManifold (𝓡 2) ∞ F] in
/-- Off a curve, being in a disc of it or, for one choice, on it is locally constant. -/
theorem eventually_mem_disc_iff {γ : SimpleClosedCurve (𝓡 2) F} {D : Set F} (σ : Bool)
    (hDo : IsOpen D) (hDcl : closure D ⊆ D ∪ γ.range) {z : F} (hz : z ∉ γ.range) :
    ∀ᶠ w in 𝓝 z, (w ∈ D ∨ (σ = true ∧ w ∈ γ.range) ↔ z ∈ D ∨ (σ = true ∧ z ∈ γ.range)) := by
  by_cases hzD : z ∈ D
  · filter_upwards [hDo.mem_nhds hzD] with w hw using iff_of_true (.inl hw) (.inl hzD)
  · have hzc : z ∉ closure D := fun h => (hDcl h).elim hzD hz
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hzc,
      γ.isCompact_range.isClosed.isOpen_compl.mem_nhds hz] with w hw hwg
    exact iff_of_false (fun h => h.elim (fun h' => hw (subset_closure h')) fun h' => hwg h'.2)
      (fun h => h.elim hzD fun h' => hz h'.2)

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- In a band about a curve with a disc on one side, being below the core, corrected by the disc
and its circle, is the same all over the band. -/
theorem xor_mem_disc_eq {b : ℝ × ℝ → F} (hb : IsAnnularBand (𝓡 2) b)
    {γ : SimpleClosedCurve (𝓡 2) F} (hbγ : hb.parallel 0 = γ) {D : Set F} {σ : Bool}
    (hDγ : Disjoint D γ.range) (hside : ∀ q : ℝ × ℝ, q.2 ≠ 0 → (b q ∈ D ↔ (σ = true ↔ 0 < q.2)))
    (q : ℝ × ℝ) {A : Prop} [Decidable A] (hA : A ↔ q.2 < 0)
    [Decidable (b q ∈ D ∨ (σ = true ∧ b q ∈ γ.range))] :
    xor (decide A) (decide (b q ∈ D ∨ (σ = true ∧ b q ∈ γ.range))) = σ := by
  have hg : b q ∈ γ.range ↔ q.2 = 0 := by
    rw [← hbγ, hb.mem_range_parallel_iff, hb.bandHeight_apply]
    simp
  have hM : (b q ∈ D ∨ (σ = true ∧ b q ∈ γ.range)) ↔ (σ = true ↔ 0 ≤ q.2) := by
    by_cases h : q.2 = 0
    · have hD : b q ∉ D := fun hm => disjoint_left.1 hDγ hm (hg.2 h)
      simp [hg, h, hD]
    · simp [hg, h, hside q h, lt_iff_le_and_ne, Ne.symm h]
  simp only [hA, hM]
  rcases lt_or_ge q.2 0 with h | h
  · cases σ <;> simp [h, h.not_ge]
  · cases σ <;> simp [h, h.not_gt]

/-- The parity of the number of members with a property, one member singled out. -/
theorem decide_odd_card_filter {κ : Type*} [Fintype κ] [DecidableEq κ] (P : κ → Prop)
    [DecidablePred P] (K : κ) :
    decide (Odd (Finset.univ.filter P).card) =
      xor (decide (Odd ((Finset.univ.filter P).erase K).card)) (decide (P K)) := by
  by_cases hu : P K
  · have h1 := Finset.card_erase_add_one (s := Finset.univ.filter P) (a := K) (by simp [hu])
    simp only [← h1, Nat.odd_add_one, decide_not, hu, decide_true, Bool.xor_true]
  · have h1 : (Finset.univ.filter P).erase K = Finset.univ.filter P :=
      Finset.erase_eq_of_notMem (by simp [hu])
    simp only [h1, hu, decide_false, Bool.xor_false]

/-- A corrected parity does not change when only one member changes, with its correction. -/
theorem xor_odd_card_congr {κ : Type*} [Fintype κ] [DecidableEq κ] {P Q : κ → Prop}
    [DecidablePred P] [DecidablePred Q] (K : κ) (h : ∀ k, k ≠ K → (P k ↔ Q k)) {A B : Bool}
    (hAB : xor A (decide (P K)) = xor B (decide (Q K))) :
    xor A (decide (Odd (Finset.univ.filter P).card)) =
      xor B (decide (Odd (Finset.univ.filter Q).card)) := by
  have herase : (Finset.univ.filter P).erase K = (Finset.univ.filter Q).erase K := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right (h k)
  rw [decide_odd_card_filter P K, decide_odd_card_filter Q K, herase,
    Bool.xor_left_comm A, Bool.xor_left_comm B, hAB]

/-- **The separation.**  A connected set which misses the circles of a level that are not
null-homotopic holds no points of two curves, not null-homotopic and missing the level, at one of
which the function is above and at the other below the value. -/
theorem false_of_isPreconnected (o : ManifoldOrientation (𝓡 2) F) {f : F → ℝ}
    (hf : Continuous f) {ε : ℝ} {n : ℕ} {γ : Fin n → SimpleClosedCurve (𝓡 2) F}
    (hlev : ∀ z, f z = ε ↔ ∃ k, z ∈ (γ k).range)
    (hband : ∀ k, ∃ (b : ℝ × ℝ → F) (hb : IsAnnularBand (𝓡 2) b), hb.parallel 0 = γ k ∧
        (∀ l, l ≠ k → Disjoint (range b) (γ l).range) ∧
        ∀ q : ℝ × ℝ, f (b q) < ε ↔ q.2 < 0)
    {a c : SimpleClosedCurve (𝓡 2) F} (ha : ∀ z, ¬ LoopHomotopic a.toFun fun _ => z)
    (hc : ∀ z, ¬ LoopHomotopic c.toFun fun _ => z) (hae : ∀ k, Disjoint a.range (γ k).range)
    (hce : ∀ k, Disjoint c.range (γ k).range) {Z : Set F} (hZ : IsPreconnected Z) {x p : F}
    (hxa : x ∈ a.range) (hxZ : x ∈ Z) (hpc : p ∈ c.range) (hpZ : p ∈ Z) (hx : ε < f x)
    (hp : f p < ε)
    (hoff : ∀ k, (∀ z, ¬ LoopHomotopic (γ k).toFun fun _ => z) → Disjoint Z (γ k).range) :
    False := by
  classical
  choose b hb hbγ hbdis hblt using hband
  choose D σ hDo hDcl hDγ hDside hDcurve using
    fun k : {k // ∃ z, LoopHomotopic (γ k).toFun fun _ => z} =>
    exists_disc_side o k.2 (hb k.1) (hbγ k.1)
  let M : {k // ∃ z, LoopHomotopic (γ k).toFun fun _ => z} → F → Prop := fun k z =>
    z ∈ D k ∨ (σ k = true ∧ z ∈ (γ k.1).range)
  set s : F → Bool := fun z =>
    xor (decide (f z < ε)) (decide (Odd (Finset.univ.filter fun k => M k z).card)) with hs
  have hlocM : ∀ k z, z ∉ (γ k.1).range → ∀ᶠ w in 𝓝 z, (M k w ↔ M k z) := fun k z hz =>
    eventually_mem_disc_iff (σ k) (hDo k) (hDcl k) hz
  have hloc : ∀ z, (∀ k, (∀ w, ¬ LoopHomotopic (γ k).toFun fun _ => w) → z ∉ (γ k).range) →
      ∀ᶠ w in 𝓝 z, s w = s z := by
    intro z hz
    by_cases hon : ∃ k, z ∈ (γ k).range
    · obtain ⟨k₀, hk₀⟩ := hon
      have hnull : ∃ w, LoopHomotopic (γ k₀).toFun fun _ => w := by
        by_contra! h
        exact hz k₀ h hk₀
      set K : {k // ∃ z, LoopHomotopic (γ k).toFun fun _ => z} := ⟨k₀, hnull⟩
      obtain ⟨q₀, rfl⟩ : z ∈ range (b k₀) := by
        rw [← hbγ k₀, (hb k₀).mem_range_parallel_iff] at hk₀
        exact hk₀.1
      have hq₀ : q₀.2 = 0 := by
        rw [← hbγ k₀, (hb k₀).mem_range_parallel_iff, (hb k₀).bandHeight_apply] at hk₀
        exact hk₀.2
      have hall : ∀ᶠ w in 𝓝 (b k₀ q₀), ∀ k, k ≠ K → (M k w ↔ M k (b k₀ q₀)) :=
        eventually_all.2 fun k => by
          by_cases hk : k = K
          · exact .of_forall fun _ h => absurd hk h
          refine (hlocM k _ fun h => disjoint_left.1
            (hbdis k₀ k.1 fun e => hk (Subtype.ext e)) (mem_range_self q₀) h).mono fun w h _ => h
      filter_upwards [hall, (hb k₀).isOpen_range.mem_nhds (mem_range_self q₀)] with w hw hwr
      obtain ⟨q, rfl⟩ := hwr
      -- being below the value, corrected by the disc, is the same all over the band
      exact xor_odd_card_congr K hw <|
        (xor_mem_disc_eq (hb k₀) (hbγ k₀) (hDγ K) (hDside K) q (hblt k₀ q)).trans
          (xor_mem_disc_eq (hb k₀) (hbγ k₀) (hDγ K) (hDside K) q₀ (hblt k₀ q₀)).symm
    · push Not at hon
      have hne : f z ≠ ε := fun h => ((hlev z).1 h).elim hon
      have hall : ∀ᶠ w in 𝓝 z, ∀ k, (M k w ↔ M k z) :=
        eventually_all.2 fun k => hlocM k z (hon k.1)
      have hf' : ∀ᶠ w in 𝓝 z, (f w < ε ↔ f z < ε) := by
        rcases hne.lt_or_gt with h | h
        · filter_upwards [hf.continuousAt.eventually (gt_mem_nhds h)] with w hw
          exact iff_of_true hw h
        · filter_upwards [hf.continuousAt.eventually (lt_mem_nhds h)] with w hw
          exact iff_of_false hw.not_gt h.not_gt
      filter_upwards [hall, hf'] with w hw hw'
      have e : (Finset.univ.filter fun k => M k w) = Finset.univ.filter fun k => M k z := by
        ext k
        simp [hw k]
      simp only [hs, e, decide_eq_decide.2 hw']
  have hconst : s x = s p := by
    refine hZ.constant (Y := Bool) (fun z hz => ?_) hxZ hpZ
    refine (Filter.Tendsto.congr' (f₁ := fun _ => s z) ?_ tendsto_const_nhds)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hloc z fun k hk =>
      disjoint_left.1 (hoff k hk) hz)] with w hw using hw.symm
  have hno : ∀ {z : F} {d : SimpleClosedCurve (𝓡 2) F}, (∀ w, ¬ LoopHomotopic d.toFun fun _ => w) →
      (∀ k, Disjoint d.range (γ k).range) → z ∈ d.range →
      (Finset.univ.filter fun k => M k z) = ∅ := fun {z d} hd hde hz =>
    Finset.filter_eq_empty_iff.2 fun k _ h => h.elim
      (disjoint_left.1 (hDcurve k d hd (hde k.1)) hz) fun h' => disjoint_left.1 (hde k.1) hz h'.2
  simp [hs, hno ha hae hxa, hno hc hce hpc, hp, hx.not_gt] at hconst

end NormalSurfaces.Conjugacy

end
