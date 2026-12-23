/-
The boundary curves of a finite family of curves, up to homotopy.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Filled.Count
import Canon.Surface.ConjugacyProblem.Proofs.Filled.Level
import Canon.Surface.ConjugacyProblem.Proofs.Filled.NullCircles
import Canon.Surface.ConjugacyProblem.Proofs.Filled.Relative
import Mathlib.Data.Nat.Find

/-!
# Boundary curves of a family

Let a minimal family of curves be given and a function whose zero set is their union.  The
circles of its small levels that are not null-homotopic fall into boundedly many classes, as
circles of different levels are disjoint; some set of classes therefore occurs at arbitrarily
small levels.  Its curves can each be made disjoint from every member, are crossed by any curve
at most twice as often as the family, and no chain of crossing curves missing all of them joins
a curve missing the family to a member.

## Main results

* `NormalSurfaces.Conjugacy.exists_boundary_curves`: the boundary curves.
-/

noncomputable section

open Set Function Filter Topology Canon Surface
open scoped Manifold ContDiff Topology

namespace NormalSurfaces.Conjugacy

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- Some curves homotopic to the two are disjoint. -/
def CanMiss (a b : SimpleClosedCurve (𝓡 2) F) : Prop :=
  ∃ x y : SimpleClosedCurve (𝓡 2) F, x.IsHomotopicTo a ∧ y.IsHomotopicTo b ∧
    Disjoint x.range y.range

omit [IsManifold (𝓡 2) ∞ F] in
/-- Pairwise disjoint curves are a minimal family. -/
theorem isMinimalFamily_of_disjoint {ι : Type*} {d : ι → SimpleClosedCurve (𝓡 2) F}
    (hd : Pairwise (Disjoint on fun i => (d i).range)) :
    SimpleClosedCurve.IsMinimalFamily d where
  transverse _ _ h := SimpleClosedCurve.isTransverse_of_disjoint (hd h)
  minimal _ _ h _ _ := by simp [(hd h).inter_eq]
  triple _ _ _ h _ _ := (hd h).inter_eq ▸ disjoint_bot_left

variable [CompactSpace F] [ConnectedSpace F]

/-- Among curves which pairwise can miss each other or are homotopic, finitely many represent
every class. -/
theorem exists_classes_of_canMiss (o : ManifoldOrientation (𝓡 2) F) {g : ℕ}
    (hχ : HasEulerChar F (2 - 2 * (g : ℤ))) {T : Type*} (circ : T → SimpleClosedCurve (𝓡 2) F)
    (hn : ∀ p z, ¬ LoopHomotopic (circ p).toFun fun _ => z)
    (hapart : ∀ p q, ¬ (circ p).IsHomotopicTo (circ q) → CanMiss (circ p) (circ q)) :
    ∃ (n : ℕ) (e : Fin n → T), ∀ p, ∃ j, (circ p).IsHomotopicTo (circ (e j)) := by
  classical
  let P : ℕ → Prop := fun n => ∃ e : Fin n → T,
    Pairwise fun a b => ¬ (circ (e a)).IsHomotopicTo (circ (e b))
  obtain ⟨n, ⟨e, he⟩, hnmax⟩ : ∃ n, P n ∧ ∀ n', P n' → n' ≤ n := by
    have hbd : ∀ n, P n → n ≤ max 1 (3 * g - 3) := fun n ⟨e, he⟩ =>
      card_le_of_disjointable o hχ (fun a => circ (e a)) (fun a => hn (e a)) he fun a b hab =>
        hapart _ _ (he hab)
    exact ⟨Nat.findGreatest P (max 1 (3 * g - 3)),
      Nat.findGreatest_spec (P := P) (Nat.zero_le _) ⟨Fin.elim0, fun a => a.elim0⟩,
      fun n' h => Nat.le_findGreatest (hbd n' h) h⟩
  refine ⟨n, e, fun p => ?_⟩
  by_contra! h
  have h' : P (n + 1) := by
    refine ⟨Fin.cons p e, fun a b hab => ?_⟩
    cases a using Fin.cases with
    | zero => cases b using Fin.cases with
      | zero => exact absurd rfl hab
      | succ b => simpa using h b
    | succ a => cases b using Fin.cases with
      | zero => simpa using fun h' : (circ (e a)).IsHomotopicTo (circ p) => h a h'.symm
      | succ b => simpa using he fun h' => hab (congrArg Fin.succ h')
  have := hnmax _ h'
  omega

/-- Across the circles of a level below a curve no chain of crossing curves, which can each miss
the circles that are not null-homotopic, leads to a curve of the zero set. -/
theorem false_of_crossing_chain (o : ManifoldOrientation (𝓡 2) F) {f : F → ℝ} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} {γ : Fin n → SimpleClosedCurve (𝓡 2) F}
    (hγd : Pairwise (Disjoint on fun k => (γ k).range))
    (hγf : ∀ z, f z = ε ↔ ∃ k, z ∈ (γ k).range)
    (hγb : ∀ k, ∃ (b : ℝ × ℝ → F) (hb : IsAnnularBand (𝓡 2) b), hb.parallel 0 = γ k ∧
        (∀ l, l ≠ k → Disjoint (range b) (γ l).range) ∧
        ∀ q : ℝ × ℝ, f (b q) < ε ↔ q.2 < 0)
    {x y : SimpleClosedCurve (𝓡 2) F} (hxlev : ∀ z ∈ x.range, ε < f z)
    (hylev : ∀ z ∈ y.range, f z = 0) {w : ℕ → SimpleClosedCurve (𝓡 2) F} {m : ℕ} (hm : m ≠ 0)
    (hwn : ∀ k, ∀ z, ¬ LoopHomotopic (w k).toFun fun _ => z) (hx : x.IsHomotopicTo (w 0))
    (hy : y.IsHomotopicTo (w m))
    (hwe : ∀ k ≤ m, ∀ l, (∀ z, ¬ LoopHomotopic (γ l).toFun fun _ => z) → CanMiss (w k) (γ l))
    (hstep : ∀ k < m, ¬ CanMiss (w k) (w (k + 1))) : False := by
  have hxγ : ∀ k, Disjoint x.range (γ k).range := fun k => disjoint_left.2 fun z hz hzk =>
    (hxlev z hz).ne' ((hγf z).2 ⟨k, hzk⟩)
  have hyγ : ∀ k, Disjoint y.range (γ k).range := fun k => disjoint_left.2 fun z hz hzk => by
    linarith [(hγf z).2 ⟨k, hzk⟩, hylev z hz]
  -- curves of the chain off the circles which are not null-homotopic
  have hoffw : ∀ k ≤ m, ∃ v : SimpleClosedCurve (𝓡 2) F, v.IsHomotopicTo (w k) ∧
      (∀ l, (∀ z, ¬ LoopHomotopic (γ l).toFun fun _ => z) → Disjoint v.range (γ l).range) ∧
      (k = 0 → v = x) ∧ (k = m → v = y) := by
    intro k hk
    rcases eq_or_ne k 0 with rfl | hk0
    · exact ⟨x, hx, fun l _ => hxγ l, fun _ => rfl, fun h => absurd h.symm hm⟩
    rcases eq_or_ne k m with rfl | hkm
    · exact ⟨y, hy, fun l _ => hyγ l, fun h => absurd h hm, fun _ => rfl⟩
    obtain ⟨v, hv, hvd⟩ := exists_homotopic_disjoint o
      (d := fun l : {l // ∀ z, ¬ LoopHomotopic (γ l).toFun fun _ => z} => γ l.1)
      (isMinimalFamily_of_disjoint fun a b hab => hγd fun h => hab (Subtype.ext h))
      (hwn k) fun l => hwe k hk l.1 l.2
    exact ⟨v, hv, fun l hl => hvd ⟨l, hl⟩, fun h => absurd h hk0, fun h => absurd h hkm⟩
  choose v hv hvoff hv0 hvm using hoffw
  set u : ℕ → Set F := fun k => (v (min k m) (min_le_right k m)).range
  have hZ : IsPreconnected (⋃ k, u k) := by
    refine IsPreconnected.iUnion_of_chain (fun k => isPreconnected_range
      (v _ _).contMDiff_toFun.continuous) fun k => ?_
    show (u k ∩ u (k + 1)).Nonempty
    rcases lt_or_ge k m with h | h
    · simp only [u, min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h)]
      exact not_disjoint_iff_nonempty_inter.1 fun hd => hstep k h
        ⟨_, _, hv k h.le, hv (k + 1) h, hd⟩
    · simp only [u, min_eq_right h, min_eq_right (h.trans (Nat.le_succ k)), inter_self]
      exact ⟨_, mem_range_self 0⟩
  have hxZ : x 0 ∈ ⋃ k, u k := mem_iUnion.2 ⟨0, by
    simp only [u, Nat.zero_min, hv0 0 _ rfl]
    exact mem_range_self 0⟩
  have hyZ : y 0 ∈ ⋃ k, u k := mem_iUnion.2 ⟨m, by
    simp only [u, min_self, hvm m _ rfl]
    exact mem_range_self 0⟩
  exact false_of_isPreconnected o hf hγf hγb (hx.not_null (hwn 0)) (hy.not_null (hwn m))
    hxγ hyγ hZ (mem_range_self 0) hxZ (mem_range_self 0) hyZ (hxlev _ (mem_range_self 0))
    (by rw [hylev _ (mem_range_self 0)]; exact hε)
    fun k hk => disjoint_iUnion_left.2 fun l => hvoff _ _ k hk

/-- **The boundary curves of a family.** -/
theorem exists_boundary_curves (o : ManifoldOrientation (𝓡 2) F) {g : ℕ}
    (hχ : HasEulerChar F (2 - 2 * (g : ℤ))) {ι : Type*} [Fintype ι]
    {c : ι → SimpleClosedCurve (𝓡 2) F} (hc : SimpleClosedCurve.IsMinimalFamily c) :
    ∃ (n : ℕ) (e : Fin n → SimpleClosedCurve (𝓡 2) F),
      (∀ j z, ¬ LoopHomotopic (e j).toFun fun _ => z) ∧ (∀ j i, CanMiss (e j) (c i)) ∧
      (∀ j (d : SimpleClosedCurve (𝓡 2) F), d.IsGenericTo c →
        ∃ x : SimpleClosedCurve (𝓡 2) F, x.IsHomotopicTo (e j) ∧ (x.range ∩ d.range).Finite ∧
          (x.range ∩ d.range).ncard ≤ 2 * ∑ i, (d.range ∩ (c i).range).ncard) ∧
      ∀ (w : ℕ → SimpleClosedCurve (𝓡 2) F) (m : ℕ) (i : ι), m ≠ 0 →
        (∀ k, ∀ z, ¬ LoopHomotopic (w k).toFun fun _ => z) → (∀ l, CanMiss (w 0) (c l)) →
        (w m).IsHomotopicTo (c i) → (∀ k ≤ m, ∀ j, CanMiss (w k) (e j)) →
        (∀ k < m, ¬ CanMiss (w k) (w (k + 1))) → False := by
  classical
  obtain ⟨f, hf, hf0, hfz, hfd⟩ := exists_levelFunction o c
  -- the levels which consist of circles
  set L : Set ℝ := {ε | 0 < ε ∧ ∃ (n : ℕ) (γ : Fin n → SimpleClosedCurve (𝓡 2) F),
      Pairwise (Disjoint on fun k => (γ k).range) ∧ (∀ z, f z = ε ↔ ∃ k, z ∈ (γ k).range) ∧
      ∀ k, ∃ (b : ℝ × ℝ → F) (hb : IsAnnularBand (𝓡 2) b), hb.parallel 0 = γ k ∧
        (∀ l, l ≠ k → Disjoint (range b) (γ l).range) ∧
        ∀ q : ℝ × ℝ, f (b q) < ε ↔ q.2 < 0}
  have hL : ∃ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ L := by
    refine (nhdsGT_basis (0 : ℝ)).frequently_iff.2 fun δ hδ => ?_
    obtain ⟨ε, hε, h⟩ := exists_level_lt o hf hδ
    exact ⟨ε, hε, hε.1, h⟩
  choose num γ hγd hγf hγb using fun ε : L => ε.2.2
  set T := {p : Σ ε : L, Fin (num ε) // ∀ z, ¬ LoopHomotopic (γ p.1 p.2).toFun fun _ => z}
  set circ : T → SimpleClosedCurve (𝓡 2) F := fun p => γ p.1.1 p.1.2
  have hzero : ∀ (p : Σ ε : L, Fin (num ε)) i, Disjoint (γ p.1 p.2).range (c i).range :=
    fun p i => disjoint_left.2 fun z hz hzc => by
      have h₁ : f z = p.1 := (hγf p.1 z).2 ⟨p.2, hz⟩
      have h₂ : f z = 0 := (hfz z).2 ⟨i, hzc⟩
      linarith [p.1.2.1]
  have hapart : ∀ p q : T, ¬ (circ p).IsHomotopicTo (circ q) → CanMiss (circ p) (circ q) := by
    rintro ⟨⟨ε, k⟩, hp⟩ ⟨⟨ε', k'⟩, hq⟩ hne
    refine ⟨_, _, .refl _, .refl _, ?_⟩
    rcases eq_or_ne ε ε' with rfl | hεε
    · refine hγd ε fun h => hne ?_
      obtain rfl : k = k' := h
      exact SimpleClosedCurve.IsHomotopicTo.refl _
    · exact disjoint_left.2 fun z hz hz' => hεε (Subtype.ext
        (((hγf ε z).2 ⟨k, hz⟩).symm.trans ((hγf ε' z).2 ⟨k', hz'⟩)))
  obtain ⟨n, e, hcov⟩ := exists_classes_of_canMiss o hχ circ (fun p => p.2) hapart
  -- a set of classes occurring at arbitrarily small levels
  set J : L → Finset (Fin n) := fun ε => Finset.univ.filter fun j =>
    ∃ p : T, p.1.1 = ε ∧ (circ p).IsHomotopicTo (circ (e j))
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin n), ∃ᶠ ε in 𝓝[>] (0 : ℝ), ∃ h : ε ∈ L, J ⟨ε, h⟩ = S := by
    by_contra h
    simp only [not_exists, not_frequently] at h
    exact hL ((eventually_all.2 h).mono fun ε hε hεL => hε _ hεL rfl)
  set s := S.equivFin.symm
  refine ⟨S.card, fun j => circ (e (s j)), fun j => (e _).2,
    fun j i => ⟨_, _, .refl _, .refl _, hzero _ i⟩, fun j d hd => ?_, ?_⟩
  · obtain ⟨ε, ⟨hεL, hJ⟩, hfin, hcard⟩ := (hS.and_eventually (hfd d hd)).exists
    obtain ⟨p, hp, hpe⟩ : ∃ p : T, p.1.1 = ⟨ε, hεL⟩ ∧
        (circ p).IsHomotopicTo (circ (e (s j))) := by
      have h : (s j).1 ∈ J ⟨ε, hεL⟩ := hJ ▸ (s j).2
      simpa [J] using h
    have hsub : (circ p).range ∩ d.range ⊆ d.range ∩ f ⁻¹' {ε} := fun z hz =>
      ⟨hz.2, by simpa [hp] using (hγf p.1.1 z).2 ⟨p.1.2, hz.1⟩⟩
    exact ⟨circ p, hpe, hfin.subset hsub, (ncard_le_ncard hsub hfin).trans hcard⟩
  intro w m i hm hwn hw0 hwm hwe hstep
  obtain ⟨x, hx, hxd⟩ := exists_homotopic_disjoint o hc (hwn 0) fun l => hw0 l
  have hpos : ∀ z ∈ x.range, 0 < f z := fun z hz => (hf0 z).lt_of_ne fun h => by
    obtain ⟨l, hl⟩ := (hfz z).1 h.symm
    exact disjoint_left.1 (hxd l) hz hl
  obtain ⟨z₀, hz₀, hmin⟩ :=
    x.isCompact_range.exists_isMinOn ⟨x 0, mem_range_self 0⟩ hf.continuous.continuousOn
  obtain ⟨ε, ⟨hεL, hJ⟩, hε⟩ :=
    (hS.and_eventually (nhdsWithin_le_nhds (gt_mem_nhds (hpos z₀ hz₀)))).exists
  set ε' : L := ⟨ε, hεL⟩
  refine false_of_crossing_chain o hf.continuous hεL.1 (hγd ε') (hγf ε') (hγb ε')
    (fun z hz => hε.trans_le (hmin hz)) (y := c i) (fun z hz => (hfz z).2 ⟨i, hz⟩) hm hwn hx
    hwm.symm (fun k hk l hl => ?_) hstep
  obtain ⟨j, hj⟩ := hcov ⟨⟨ε', l⟩, hl⟩
  have hjS : j ∈ S := hJ ▸ Finset.mem_filter.2 ⟨Finset.mem_univ j, ⟨⟨ε', l⟩, hl⟩, rfl, hj⟩
  obtain ⟨y, y', hy, hy', hyy⟩ := hwe k hk (s.symm ⟨j, hjS⟩)
  simp only [Equiv.apply_symm_apply] at hy'
  exact ⟨y, y', hy, hy'.trans hj.symm, hyy⟩

end NormalSurfaces.Conjugacy

end
