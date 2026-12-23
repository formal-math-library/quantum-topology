import Canon.Other.Proofs.Lemmas.Combinatorics.WallWalk
import Canon.Other.Proofs.Lemmas.Topology.TwoSidedLift

/-!
# The walls over two-sided sets in a simply connected covering

Finitely or infinitely many compact two-sided sets, no three of which meet pairwise, give a
configuration of walls in a simply connected covering: the walls are the components over the
sets. A path which meets the walls at isolated times, in between at single walls and changing
their sides, is a walk.

## Main definitions

* `Canon.TwoSidedFamily`: two-sided sets and a covering.
* `Canon.TwoSidedFamily.configuration`: the configuration of their walls.

## Main results

* `Canon.TwoSidedFamily.isWalk`: the crossing times of a path give a walk.
-/

noncomputable section

open Set Filter Topology

namespace Canon

universe v

/-- Compact sets with product neighbourhoods, no three of them meeting pairwise, and a covering
of the space by a simply connected one. -/
structure TwoSidedFamily (ι : Type*) (X : Type*) (E : Type v) [TopologicalSpace X]
    [TopologicalSpace E] where
  /-- The sets. -/
  set : ι → Set X
  /-- The sets are compact. -/
  isCompact : ∀ i, IsCompact (set i)
  /-- The product neighbourhoods. -/
  collar : ∀ i, set i × Ioo (-1 : ℝ) 1 → X
  /-- The product neighbourhoods are open. -/
  isOpenEmbedding : ∀ i, IsOpenEmbedding (collar i)
  /-- The middle level is the set. -/
  collar_zero : ∀ i (x : set i), collar i (x, ⟨0, by simp⟩) = x
  /-- No three of the sets meet pairwise. -/
  not_three : ∀ {i j k}, i ≠ j → j ≠ k → i ≠ k →
    (set i ∩ set j).Nonempty → (set j ∩ set k).Nonempty → ¬ (set i ∩ set k).Nonempty
  /-- The covering map. -/
  proj : E → X
  /-- It is a covering map. -/
  isCoveringMap : IsCoveringMap proj

namespace TwoSidedFamily

variable {ι X : Type*} {E : Type v} [TopologicalSpace X] [TopologicalSpace E]
  (F : TwoSidedFamily ι X E)

/-- A wall: the index of a set and a component over it. -/
def Wall : Type _ :=
  {D : ι × Set E //
    ∃ x, F.proj x ∈ F.set D.1 ∧ D.2 = connectedComponentIn (F.proj ⁻¹' F.set D.1) x}

variable {F}

/-- Points of a wall lie over its set. -/
theorem Wall.proj_mem (D : F.Wall) {y : E} (hy : y ∈ D.1.2) : F.proj y ∈ F.set D.1.1 := by
  obtain ⟨x, -, e⟩ := D.2
  rw [e] at hy
  exact connectedComponentIn_subset (F.proj ⁻¹' F.set D.1.1) x hy

/-- A wall is the component of each of its points. -/
theorem Wall.eq_connectedComponentIn (D : F.Wall) {y : E} (hy : y ∈ D.1.2) :
    D.1.2 = connectedComponentIn (F.proj ⁻¹' F.set D.1.1) y := by
  obtain ⟨x, -, e⟩ := D.2
  rw [e] at hy ⊢
  exact connectedComponentIn_eq hy

/-- Walls over one set with a common point are equal. -/
theorem Wall.eq_of_mem {D V : F.Wall} (h : D.1.1 = V.1.1) {y : E} (hy : y ∈ D.1.2)
    (hy' : y ∈ V.1.2) : D = V := by
  refine Subtype.ext (Prod.ext h ?_)
  rw [D.eq_connectedComponentIn hy, V.eq_connectedComponentIn hy', h]

variable [T2Space X] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]

/-- The side function of a wall. -/
def Wall.sideFun (D : F.Wall) : C(E, ℝ) :=
  (TwoSidedLift.exists_sideFun (F.isCompact D.1.1) (F.isOpenEmbedding D.1.1) (F.collar_zero D.1.1)
    F.isCoveringMap D.2.choose_spec.1).choose

/-- The side function vanishes just on the wall. -/
theorem Wall.sideFun_eq_zero (D : F.Wall) (y : E) : D.sideFun y = 0 ↔ y ∈ D.1.2 :=
  ((TwoSidedLift.exists_sideFun (F.isCompact D.1.1) (F.isOpenEmbedding D.1.1) (F.collar_zero D.1.1)
    F.isCoveringMap D.2.choose_spec.1).choose_spec.1 y).trans
    (by rw [← D.2.choose_spec.2])

/-- Near the wall the side function has the sign of the height. -/
theorem Wall.eventually_sign_sideFun (D : F.Wall) {y : E} (hy : y ∈ D.1.2) :
    ∀ᶠ z in 𝓝 y, SignType.sign (D.sideFun z) =
      SignType.sign (TwoSidedLift.height (F.collar D.1.1) (F.proj z)) :=
  (TwoSidedLift.exists_sideFun (F.isCompact D.1.1) (F.isOpenEmbedding D.1.1) (F.collar_zero D.1.1)
    F.isCoveringMap D.2.choose_spec.1).choose_spec.2 y (D.2.choose_spec.2 ▸ hy)

variable (F)

/-- The configuration of the walls. -/
def configuration : WallConfiguration F.Wall E where
  Mem y D := y ∈ D.1.2
  side D y := decide (0 < D.sideFun y)
  Meet D V := D ≠ V ∧ (D.1.2 ∩ V.1.2).Nonempty
  meet_symm h := ⟨h.1.symm, inter_comm _ _ ▸ h.2⟩
  meet_of_mem {D V x} hD hV := (em (D = V)).imp id fun h => ⟨h, x, hD, hV⟩
  meet_meet := by
    rintro D D' V ⟨hDV, y, hyD, hyV⟩ ⟨hD'V, y', hy'D, hy'V⟩ ⟨hDD', z, hzD, hzD'⟩
    exact F.not_three (fun e => hDV (Wall.eq_of_mem e hyD hyV))
      (fun e => hD'V (Wall.eq_of_mem e.symm hy'D hy'V))
      (fun e => hDD' (Wall.eq_of_mem e hzD hzD'))
      ⟨F.proj y, D.proj_mem hyD, V.proj_mem hyV⟩ ⟨F.proj y', V.proj_mem hy'V, D'.proj_mem hy'D⟩
      ⟨F.proj z, D.proj_mem hzD, D'.proj_mem hzD'⟩
  side_eq {D V x y} hm hne hx hy := by
    have h0 : ∀ z ∈ V.1.2, D.sideFun z ≠ 0 := fun z hz h =>
      hm ⟨hne, z, (D.sideFun_eq_zero z).1 h, hz⟩
    exact decide_eq_decide.2 (TwoSidedLift.pos_iff_of_isPreconnected (map_continuous _)
      (V.eq_connectedComponentIn hx ▸ isPreconnected_connectedComponentIn) h0 hx hy)

variable {F}

/-- A path which, strictly between finitely many times, meets no wall, and at each time inside
meets one wall only and changes the sign of its height, gives a walk. -/
theorem isWalk [DecidableEq F.Wall] {γ : ℝ → E} (hγ : Continuous γ) {n : ℕ} {t : ℕ → ℝ}
    (ht : ∀ l < n, t l < t (l + 1)) {w : ℕ → F.Wall} (hw : ∀ l ≤ n, γ (t l) ∈ (w l).1.2)
    (hoff : ∀ l < n, ∀ s ∈ Ioo (t l) (t (l + 1)), ∀ D : F.Wall, γ s ∉ D.1.2)
    (honly : ∀ l, 0 < l → l < n → ∀ D : F.Wall, γ (t l) ∈ D.1.2 → D = w l)
    (hcross : ∀ l, 0 < l → l < n → ∃ ε : ℝ,
      (∀ᶠ s in 𝓝[<] t l,
        0 < ε * TwoSidedLift.height (F.collar (w l).1.1) (F.proj (γ s))) ∧
      ∀ᶠ s in 𝓝[>] t l,
        ε * TwoSidedLift.height (F.collar (w l).1.1) (F.proj (γ s)) < 0) :
    F.configuration.IsWalk n w (γ ∘ t) where
  mem := hw
  side i j hij hjn D hDi hDj := by
    let b : ℕ → ℝ := fun k => (t k + t (k + 1)) / 2
    have hb : ∀ k < n, b k ∈ Ioo (t k) (t (k + 1)) := fun k hk =>
      ⟨by have := ht k hk; simp only [b]; linarith, by have := ht k hk; simp only [b]; linarith⟩
    let f : ℝ → ℝ := fun s => D.sideFun (γ s)
    have hf : Continuous f := (map_continuous _).comp hγ
    have hne : ∀ k < n, ∀ s ∈ Ioo (t k) (t (k + 1)), f s ≠ 0 := fun k hk s hs h =>
      hoff k hk s hs D ((D.sideFun_eq_zero _).1 h)
    have hint : ∀ k < n, ∀ s ∈ Ioo (t k) (t (k + 1)), (0 < f s ↔ 0 < f (b k)) := fun k hk s hs =>
      TwoSidedLift.pos_iff_of_isPreconnected hf isPreconnected_Ioo (hne k hk) hs (hb k hk)
    -- the side next to a time off the wall, and next to one on it
    have hright : ∀ k < n, f (t k) ≠ 0 → (0 < f (t k) ↔ 0 < f (b k)) := fun k hk h =>
      TwoSidedLift.pos_iff_of_isPreconnected hf isPreconnected_Ico
        (fun s hs => hs.1.eq_or_lt.elim (fun e => e ▸ h) fun hlt => hne k hk s ⟨hlt, hs.2⟩)
        ⟨le_rfl, ht k hk⟩ ⟨(hb k hk).1.le, (hb k hk).2⟩
    have hleft : ∀ k < n, f (t (k + 1)) ≠ 0 → (0 < f (b k) ↔ 0 < f (t (k + 1))) := fun k hk h =>
      TwoSidedLift.pos_iff_of_isPreconnected hf isPreconnected_Ioc
        (fun s hs => hs.2.eq_or_lt.elim (fun e => e ▸ h) fun hlt => hne k hk s ⟨hs.1, hlt⟩)
        ⟨(hb k hk).1, (hb k hk).2.le⟩ ⟨ht k hk, le_rfl⟩
    have hflip : ∀ k, k + 1 < n → w (k + 1) = D →
        (0 < f (b (k + 1)) ↔ ¬ 0 < f (b k)) := by
      intro k hk e
      subst e
      obtain ⟨ε, h1, h2⟩ := hcross (k + 1) (by omega) hk
      have hs : ∀ᶠ s in 𝓝 (t (k + 1)), SignType.sign (f s) = SignType.sign
          (TwoSidedLift.height (F.collar (w (k + 1)).1.1) (F.proj (γ s))) :=
        hγ.continuousAt.eventually ((w (k + 1)).eventually_sign_sideFun (hw _ hk.le))
      obtain ⟨a, ha, hal, har⟩ := ((hs.filter_mono nhdsWithin_le_nhds).and (h1.and
        (Ioo_mem_nhdsLT (ht k (by omega))))).exists
      obtain ⟨c, hc, hcl, hcr⟩ := ((hs.filter_mono nhdsWithin_le_nhds).and (h2.and
        (Ioo_mem_nhdsGT (ht (k + 1) hk)))).exists
      rw [← hint k (by omega) a har, ← hint (k + 1) hk c hcr]
      have hpos : ∀ {s h : ℝ}, SignType.sign (f s) = SignType.sign h → (0 < f s ↔ 0 < h) :=
        fun {s h} e => by rw [← sign_eq_one_iff, e, sign_eq_one_iff]
      rw [hpos ha, hpos hc]
      rcases lt_trichotomy ε 0 with hε | hε | hε
      · exact iff_of_true (by nlinarith) (by nlinarith)
      · simp [hε] at hal
      · exact iff_of_false (by nlinarith) (by simpa using (by nlinarith : (0 : ℝ) <
          TwoSidedLift.height (F.collar (w (k + 1)).1.1) (F.proj (γ a))))
    have hsame : ∀ k, k + 1 < n → w (k + 1) ≠ D → (0 < f (b (k + 1)) ↔ 0 < f (b k)) := by
      intro k hk e
      have h : f (t (k + 1)) ≠ 0 := fun h0 =>
        e (honly (k + 1) (by omega) hk D ((D.sideFun_eq_zero _).1 h0)).symm
      exact ((hleft k (by omega) h).trans (hright (k + 1) hk h)).symm
    rcases hij.eq_or_lt with rfl | hlt
    · simp
    have key : ∀ k, i ≤ k → k < j → ((0 < f (t i) ↔ 0 < f (b k)) ↔
        Even ((Finset.Ioc i k).filter fun l => w l = D).card) := by
      intro k hk hkj
      induction k, hk using Nat.le_induction with
      | base =>
        have := hright i (by omega) fun h => hDi ((D.sideFun_eq_zero _).1 h)
        simp [this]
      | succ k hk ih =>
        rw [show Finset.Ioc i (k + 1) = insert (k + 1) (Finset.Ioc i k) from
            Finset.ext fun l => by simp; omega,
          Finset.filter_insert]
        by_cases e : w (k + 1) = D
        · rw [if_pos e, Finset.card_insert_of_notMem (by simp), Nat.even_add_one,
            ← ih (by omega), hflip k (by omega) e]
          tauto
        · rw [if_neg e, ← ih (by omega), hsame k (by omega) e]
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [show Finset.Ioo i (k + 1) = Finset.Ioc i k from Finset.ext fun l => by simp,
      ← key k (by omega) (by omega), hleft k (by omega) fun h => hDj ((D.sideFun_eq_zero _).1 h)]
    exact decide_eq_decide

end TwoSidedFamily

end Canon

end
