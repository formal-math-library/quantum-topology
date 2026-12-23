/-
Walls of one two-sided set moved along a set that they avoid.
-/
import Canon.Other.Proofs.Lemmas.Topology.LiftedWallSides

/-!
# Translates of a wall along a set avoiding the walls

In a simply connected covering let the walls over one two-sided set avoid a preconnected set `Z`.
A deck transformation `h` which keeps `Z` carries no wall into a region that this wall cuts off
from `Z`.  Hence, when it carries a wall `D` to another wall `V`, it exchanges the walls between
`D` and `Z` with those between `V` and `Z`, and an even number of walls lies between `D` and `V`.
Of three walls, one between the other two, some pair is then no such pair.

For lifts of a simple closed curve, with `Z` a lift of a disjoint curve, this bounds the number
of times that two short pieces of curves can meet.

## Main results

* `NormalSurfaces.Conjugacy.side_smul`: deck transformations carry sides to sides.
* `NormalSurfaces.Conjugacy.even_ncard_between`: an even number of walls between a wall and
  its translate.
* `NormalSurfaces.Conjugacy.false_of_between`: no three walls in a row are such translates of
  one another.
-/

noncomputable section

open Set Filter Topology Canon

namespace NormalSurfaces.Conjugacy

variable {ι X E : Type*} [TopologicalSpace X] [TopologicalSpace E] [T2Space X]
  [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {F : TwoSidedFamily ι X E}

/-- A point off a closed wall is joined to a point of it by a path which meets the wall first at
that time. -/
theorem exists_firstHit {q y : E} (D : F.Wall) (hq : q ∉ D.1.2) (hy : y ∈ D.1.2) :
    ∃ (γ : ℝ → E) (t : ℝ), Continuous γ ∧ 0 < t ∧ γ 0 = q ∧ γ t ∈ D.1.2 ∧
      ∀ s ∈ Ico 0 t, γ s ∉ D.1.2 := by
  obtain ⟨α⟩ := PathConnectedSpace.joined q y
  let γ : ℝ → E := fun s => α.extend s
  have hγ : Continuous γ := α.continuous_extend
  let S : Set ℝ := Icc 0 1 ∩ (fun s => D.sideFun (γ s)) ⁻¹' {0}
  have hS : IsCompact S := isCompact_Icc.inter_right
    (isClosed_singleton.preimage ((map_continuous D.sideFun).comp hγ))
  have hne : S.Nonempty := ⟨1, right_mem_Icc.2 zero_le_one, by
    simpa [γ, D.sideFun_eq_zero] using hy⟩
  obtain ⟨t, htS, hmin⟩ := hS.exists_isLeast hne
  have ht : γ t ∈ D.1.2 := (D.sideFun_eq_zero _).1 htS.2
  have h0 : γ 0 = q := α.extend_zero
  refine ⟨γ, t, hγ, htS.1.1.lt_of_ne fun h => hq ?_, h0, ht, fun s hs hsD => ?_⟩
  · rw [← h0, h]
    exact ht
  · exact (hmin ⟨⟨hs.1, hs.2.le.trans htS.1.2⟩, (D.sideFun_eq_zero _).2 hsD⟩).not_gt hs.2

omit [T2Space X] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- A wall has a point. -/
theorem exists_mem_wall (D : F.Wall) : ∃ y, y ∈ D.1.2 := by
  obtain ⟨y, hy, e⟩ := D.2
  exact ⟨y, e ▸ mem_connectedComponentIn hy⟩

/-- The wall over the set of a wall through the translate of one of its points. -/
def moveWall (h : deckTransformations F.proj) (D : F.Wall) : F.Wall :=
  ⟨(D.1.1, connectedComponentIn (F.proj ⁻¹' F.set D.1.1) (h • D.2.choose)), h • D.2.choose,
    by rw [show F.proj (h • D.2.choose) = F.proj D.2.choose from h.2 _]
       exact D.2.choose_spec.1, rfl⟩

omit [T2Space X] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- A deck transformation carries the points of a wall to its translate. -/
theorem smul_mem_moveWall (h : deckTransformations F.proj) {D : F.Wall} {y : E}
    (hy : y ∈ D.1.2) : h • y ∈ (moveWall h D).1.2 := by
  have hx : D.2.choose ∈ D.1.2 :=
    (Set.ext_iff.1 D.2.choose_spec.2 _).2
      (mem_connectedComponentIn (F := F.proj ⁻¹' F.set D.1.1) D.2.choose_spec.1)
  refine TwoSidedFamily.smul_mem h (D := D) (V := moveWall h D) rfl hx ?_ hy
  exact mem_connectedComponentIn (by
    rw [mem_preimage, show F.proj (h • D.2.choose) = F.proj D.2.choose from h.2 _]
    exact D.2.choose_spec.1)

omit [T2Space X] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- A point lies on the translate of a wall just when its source lies on the wall. -/
theorem smul_mem_moveWall_iff (h : deckTransformations F.proj) {D : F.Wall} {y : E} :
    h • y ∈ (moveWall h D).1.2 ↔ y ∈ D.1.2 := by
  refine ⟨fun hy => ?_, smul_mem_moveWall h⟩
  obtain ⟨x, hxD⟩ := exists_mem_wall D
  simpa using TwoSidedFamily.smul_mem h⁻¹ (V := D) (D := moveWall h D) rfl
    (smul_mem_moveWall h hxD) (by rwa [inv_smul_smul]) hy

/-- A deck transformation carries the side of a point to the side of its translate. -/
theorem side_smul (h : deckTransformations F.proj) {D : F.Wall} {x : E} (hx : x ∉ D.1.2) :
    F.configuration.side (moveWall h D) (h • x) = F.configuration.side D x := by
  obtain ⟨y, hy⟩ := exists_mem_wall D
  obtain ⟨γ, t, hγ, ht0, h0, htD, hoff⟩ := exists_firstHit D hx hy
  have hhγ : Continuous fun s => h • γ s := h.1.continuous.comp hγ
  have hsgn : ∀ᶠ s in 𝓝 t, SignType.sign (D.sideFun (γ s)) =
      SignType.sign ((moveWall h D).sideFun (h • γ s)) := by
    filter_upwards [hγ.continuousAt.eventually (D.eventually_sign_sideFun htD),
      hhγ.continuousAt.eventually ((moveWall h D).eventually_sign_sideFun
        (smul_mem_moveWall h htD))] with s h1 h2
    rw [h1, h2, show F.proj (h • γ s) = F.proj (γ s) from h.2 _]
    rfl
  obtain ⟨s, hs, hst⟩ :=
    ((hsgn.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT ht0)).exists
  have hs' : s ∈ Ico 0 t := ⟨hst.1.le, hst.2⟩
  rw [← h0, TwoSidedFamily.side_eq_of_isPreconnected hhγ isPreconnected_Ico
      (fun u hu h' => hoff u hu ((smul_mem_moveWall_iff h).1 h')) (left_mem_Ico.2 ht0) hs',
    TwoSidedFamily.side_eq_of_isPreconnected hγ isPreconnected_Ico hoff (left_mem_Ico.2 ht0) hs']
  refine decide_eq_decide.2 ?_
  rw [← sign_eq_one_iff, ← hs, sign_eq_one_iff]

omit [T2Space X] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- Translating by a product is translating twice. -/
theorem moveWall_mul (g h : deckTransformations F.proj) (D : F.Wall) :
    moveWall (g * h) D = moveWall g (moveWall h D) := by
  obtain ⟨x, hxD⟩ := exists_mem_wall D
  refine TwoSidedFamily.Wall.eq_of_mem rfl (smul_mem_moveWall _ hxD) ?_
  rw [mul_smul]
  exact smul_mem_moveWall g (smul_mem_moveWall h hxD)

omit [T2Space X] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- Translating by the identity changes nothing. -/
theorem moveWall_one (D : F.Wall) : moveWall 1 D = D := by
  obtain ⟨x, hxD⟩ := exists_mem_wall D
  refine TwoSidedFamily.Wall.eq_of_mem rfl (smul_mem_moveWall _ hxD) ?_
  rwa [one_smul]

/-- The walls strictly between two points are finitely many. -/
theorem finite_setOf_side_ne_points [Finite ι] (u v : E) :
    {W : F.Wall | F.configuration.side W u ≠ F.configuration.side W v}.Finite := by
  obtain ⟨α⟩ := PathConnectedSpace.joined u v
  refine (TwoSidedFamily.finite_setOf_inter_nonempty (F := F)
    (isCompact_range α.continuous)).subset fun W hW => ?_
  by_contra hno
  exact hW (decide_eq_decide.2 (TwoSidedLift.pos_iff_of_isPreconnected
    (map_continuous W.sideFun) (isPreconnected_range α.continuous)
    (fun x hx e => hno ⟨x, (W.sideFun_eq_zero x).1 e, hx⟩) ⟨0, α.source⟩ ⟨1, α.target⟩))

/-- The walls strictly between two walls, seen from one point of each. -/
def between (D V : F.Wall) (y v : E) : Set F.Wall :=
  {W | W ≠ D ∧ W ≠ V ∧ F.configuration.side W y ≠ F.configuration.side W v}

variable [Subsingleton ι]

omit [T2Space X] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- Distinct walls over one set have no common point. -/
theorem notMem_of_ne {D V : F.Wall} (hne : D ≠ V) {y : E} (hy : y ∈ D.1.2) : y ∉ V.1.2 :=
  fun hy' => hne (TwoSidedFamily.Wall.eq_of_mem (Subsingleton.elim _ _) hy hy')

/-- A point on the far side of a wall `V` as seen from a wall `D` is on the side of `V` seen
from `D`. -/
theorem side_eq_side_of_ne {D V : F.Wall} (hne : D ≠ V) {q y e : E} (hqV : q ∉ V.1.2)
    (hy : y ∈ D.1.2) (he : e ∈ V.1.2)
    (h : F.configuration.side V q ≠ F.configuration.side V y) :
    F.configuration.side D q = F.configuration.side D e := by
  have hm : ∀ {A B : F.Wall}, ¬ F.configuration.Meet A B := fun {A B} ⟨hne', z, hzA, hzB⟩ =>
    notMem_of_ne hne' hzA hzB
  obtain ⟨γ, t, hγ, ht0, h0, htV, hoff⟩ := exists_firstHit V hqV he
  have hoffD : ∀ s ∈ Icc 0 t, γ s ∉ D.1.2 := by
    intro s hs hsD
    rcases hs.2.eq_or_lt with rfl | hst
    · exact notMem_of_ne hne hsD htV
    · refine h ?_
      rw [← h0, TwoSidedFamily.side_eq_of_isPreconnected hγ isPreconnected_Ico hoff
        (left_mem_Ico.2 ht0) ⟨hs.1, hst⟩]
      exact F.configuration.side_eq hm hne.symm hsD hy
  rw [← h0, TwoSidedFamily.side_eq_of_isPreconnected hγ isPreconnected_Icc hoffD
    (left_mem_Icc.2 ht0.le) (right_mem_Icc.2 ht0.le)]
  exact F.configuration.side_eq hm hne htV he

variable [Finite ι]

/-- Walls between `D₁` and `D₃` are `D₂` and those on either side of it, when `D₂` is between
them. -/
theorem ncard_between_eq {D₁ D₂ D₃ : F.Wall} {y₁ y₂ y₃ : E} (h₁ : y₁ ∈ D₁.1.2)
    (h₂ : y₂ ∈ D₂.1.2) (h₃ : y₃ ∈ D₃.1.2) (hne₁₂ : D₁ ≠ D₂) (hne₂₃ : D₂ ≠ D₃)
    (hsep : F.configuration.side D₂ y₁ ≠ F.configuration.side D₂ y₃) :
    (between D₁ D₃ y₁ y₃).ncard =
      (between D₁ D₂ y₁ y₂).ncard + (between D₂ D₃ y₂ y₃).ncard + 1 := by
  have hfin : ∀ {A B : F.Wall} {u v : E}, (between A B u v).Finite := fun {A B u v} =>
    (finite_setOf_side_ne_points u v).subset fun W hW => hW.2.2
  have hnot : ∀ W, W ≠ D₂ → F.configuration.side W y₂ ≠ F.configuration.side W y₁ →
      F.configuration.side W y₂ ≠ F.configuration.side W y₃ → False := by
    intro W hW ha hb
    by_cases hW₁ : W = D₁
    · subst hW₁
      by_cases hW₃ : W = D₃
      · subst hW₃
        exact hsep (F.configuration.side_eq
          (fun ⟨hne, u, h1, h2⟩ => notMem_of_ne hne h1 h2) hne₁₂.symm h₁ h₃)
      · exact hsep ((side_eq_side_of_ne hne₁₂.symm (notMem_of_ne (Ne.symm hW₃) h₃) h₂ h₁
          hb.symm).symm)
    · obtain ⟨w, hwW⟩ := exists_mem_wall W
      have e₁ := side_eq_side_of_ne hW.symm (notMem_of_ne (Ne.symm hW₁) h₁) h₂ hwW ha.symm
      by_cases hW₃ : W = D₃
      · exact hsep (e₁.trans (F.configuration.side_eq
          (fun ⟨hne, u, h1, h2⟩ => notMem_of_ne hne h1 h2) hW.symm hwW (hW₃ ▸ h₃)))
      · exact hsep (e₁.trans (side_eq_side_of_ne hW.symm
          (notMem_of_ne (Ne.symm hW₃) h₃) h₂ hwW hb.symm).symm)
  have hset : between D₁ D₃ y₁ y₃ =
      insert D₂ (between D₁ D₂ y₁ y₂ ∪ between D₂ D₃ y₂ y₃) := by
    ext W
    simp only [between, mem_ofPred_eq, mem_insert_iff, mem_union]
    constructor
    · rintro ⟨a, b, c⟩
      by_cases hW : W = D₂
      · exact .inl hW
      by_cases hy : F.configuration.side W y₁ = F.configuration.side W y₂
      · exact .inr (.inr ⟨hW, b, hy ▸ c⟩)
      · exact .inr (.inl ⟨a, hW, hy⟩)
    · rintro (rfl | ⟨a, b, c⟩ | ⟨a, b, c⟩)
      · exact ⟨hne₁₂.symm, hne₂₃, hsep⟩
      · refine ⟨a, fun e => hnot W b c.symm fun e' => ?_, fun e' => hnot W b c.symm (e' ▸ c.symm)⟩
        subst e
        have := side_eq_side_of_ne hne₂₃ (notMem_of_ne a.symm h₁) h₂ h₃ c
        exact hsep this
      · refine ⟨fun e => hnot W a (fun e' => ?_) c, b, fun e' => hnot W a (e' ▸ c) c⟩
        subst e
        exact hsep (side_eq_side_of_ne hne₁₂.symm (notMem_of_ne b.symm h₃) h₂ h₁ c.symm).symm
  rw [hset, ncard_insert_of_notMem ?_ (hfin.union hfin), ncard_union_eq ?_ hfin hfin]
  · exact disjoint_left.2 fun W ha hb => hnot W ha.2.1 ha.2.2.symm hb.2.2
  · rintro (⟨-, b, -⟩ | ⟨a, -, -⟩)
    exacts [b rfl, a rfl]

variable {Z : Set E} (hZ : IsPreconnected Z) {z₀ : E} (hz₀ : z₀ ∈ Z)
include hZ hz₀

omit [Subsingleton ι] [Finite ι] in
/-- A set avoiding a wall lies on one side of it. -/
theorem side_eq_of_mem {D : F.Wall} (hoff : ∀ z ∈ Z, z ∉ D.1.2) {z : E} (hz : z ∈ Z) :
    F.configuration.side D z = F.configuration.side D z₀ :=
  decide_eq_decide.2 (TwoSidedLift.pos_iff_of_isPreconnected (map_continuous D.sideFun) hZ
    (fun u hu h => hoff u hu ((D.sideFun_eq_zero u).1 h)) hz hz₀)

/-- A deck transformation which keeps `Z` moves no wall to the region that the wall cuts off
from `Z`. -/
theorem not_nested (h : deckTransformations F.proj) (hh : ∀ j : ℤ, ∀ z ∈ Z, h ^ j • z ∈ Z)
    {D : F.Wall} (hoffD : ∀ z ∈ Z, z ∉ D.1.2) {y : E} (hy : y ∈ (moveWall h D).1.2)
    (hne : y ∉ D.1.2) : F.configuration.side D y = F.configuration.side D z₀ := by
  by_contra hside
  obtain ⟨y₀, hD⟩ := exists_mem_wall D
  set V := moveWall h D with hV
  have hDV : D ≠ V := fun e' => hne (e'.symm ▸ hy)
  -- what `V` cuts off, `D` cuts off
  have hsub : ∀ x, x ∉ V.1.2 → F.configuration.side V x ≠ F.configuration.side V z₀ →
      x ∉ D.1.2 ∧ F.configuration.side D x ≠ F.configuration.side D z₀ := by
    intro x hxV hx
    have hz : F.configuration.side V z₀ = F.configuration.side V y₀ :=
      side_eq_side_of_ne hDV.symm (hoffD z₀ hz₀) hy hD (Ne.symm hside)
    have hxD : x ∉ D.1.2 := fun hxD => hx (by
      rw [hz]
      exact F.configuration.side_eq (fun ⟨hne', u, h1, h2⟩ => notMem_of_ne hne' h1 h2)
        hDV.symm hxD hD)
    refine ⟨hxD, fun hxz => hx ?_⟩
    rw [hz]
    exact side_eq_side_of_ne hDV.symm hxD hy hD (fun e' => hside (e'.symm.trans hxz))
  -- so all positive translates are cut off
  have hall : ∀ m : ℕ, 0 < m → h ^ (m : ℤ) • y₀ ∉ D.1.2 ∧
      F.configuration.side D (h ^ (m : ℤ) • y₀) ≠ F.configuration.side D z₀ := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have h1 : h • y₀ ∈ V.1.2 := smul_mem_moveWall h hD
      simp only [Nat.cast_one, zpow_one]
      refine ⟨notMem_of_ne hDV.symm h1, ?_⟩
      rw [show F.configuration.side D (h • y₀) = F.configuration.side D y from
        F.configuration.side_eq (fun ⟨hne', u, h2, h3⟩ => notMem_of_ne hne' h2 h3) hDV h1 hy]
      exact hside
    | succ m hm ih =>
      have e1 : h ^ ((m + 1 : ℕ) : ℤ) • y₀ = h • h ^ (m : ℤ) • y₀ := by
        rw [smul_smul, ← zpow_one_add, Nat.cast_succ, add_comm]
      rw [e1]
      refine hsub _ (fun h' => ih.1 ((smul_mem_moveWall_iff h).1 h')) ?_
      have hz1 : h⁻¹ • z₀ ∈ Z := by simpa using hh (-1) z₀ hz₀
      rw [hV, side_smul h ih.1, ← smul_inv_smul h z₀, side_smul h (hoffD _ hz1),
        side_eq_of_mem hZ hz₀ hoffD hz1]
      exact ih.2
  -- their inverses separate the point of `D` from `Z`, and meet one path
  obtain ⟨α⟩ := PathConnectedSpace.joined z₀ y₀
  let f : ℕ → F.Wall := fun m => moveWall (h ^ (-((m + 1 : ℕ) : ℤ))) D
  have hmeet : ∀ m, f m ∈ {W : F.Wall | (W.1.2 ∩ range α).Nonempty} := by
    intro m
    obtain ⟨h1, h2⟩ := hall (m + 1) m.succ_pos
    set k := h ^ (-((m + 1 : ℕ) : ℤ)) with hk
    have e1 : k • h ^ ((m + 1 : ℕ) : ℤ) • y₀ = y₀ := by
      rw [hk, smul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]
    by_contra hno
    refine h2 ?_
    rw [← side_smul k h1, e1, ← side_smul k (hoffD z₀ hz₀),
      side_eq_of_mem hZ hz₀ (fun z hz hz' => hoffD (k⁻¹ • z)
        (by rw [hk, ← zpow_neg]; exact hh _ z hz)
        ((smul_mem_moveWall_iff k).1 (by rwa [smul_inv_smul]))) (hh _ z₀ hz₀)]
    exact decide_eq_decide.2 (TwoSidedLift.pos_iff_of_isPreconnected
      (map_continuous (f m).sideFun) (isPreconnected_range α.continuous)
      (fun u hu e' => hno ⟨u, ((f m).sideFun_eq_zero u).1 e', hu⟩)
      ⟨1, α.target⟩ ⟨0, α.source⟩)
  obtain ⟨m, n, hmn, hf⟩ : ∃ m n, m < n ∧ f m = f n := by
    obtain ⟨m, -, n, -, hne', hf⟩ := infinite_univ.exists_ne_map_eq_of_mapsTo
      (f := f) (fun m _ => hmeet m)
      (TwoSidedFamily.finite_setOf_inter_nonempty (isCompact_range α.continuous))
    rcases hne'.lt_or_gt with hlt | hlt
    exacts [⟨m, n, hlt, hf⟩, ⟨n, m, hlt, hf.symm⟩]
  refine (hall (n - m) (Nat.sub_pos_of_lt hmn)).1 ?_
  have h1 : h ^ (-((m + 1 : ℕ) : ℤ)) • y₀ ∈ (f n).1.2 := hf ▸ smul_mem_moveWall _ hD
  rw [show h ^ (-((m + 1 : ℕ) : ℤ)) • y₀ =
    h ^ (-((n + 1 : ℕ) : ℤ)) • h ^ ((n - m : ℕ) : ℤ) • y₀ from by
      rw [smul_smul, ← zpow_add]
      congr 2
      omega] at h1
  exact (smul_mem_moveWall_iff _).1 h1

variable (hoff : ∀ (D : F.Wall), ∀ z ∈ Z, z ∉ D.1.2)
include hoff

/-- The transformation carries the walls between `D` and `Z` to walls between its translate
and `Z`. -/
theorem ncard_cut_le (h : deckTransformations F.proj) (hh : ∀ j : ℤ, ∀ z ∈ Z, h ^ j • z ∈ Z)
    {D : F.Wall} {y : E} (hy : y ∈ D.1.2) (hDV : D ≠ moveWall h D) :
    {W ∈ between D (moveWall h D) y (h • y) |
        F.configuration.side W y ≠ F.configuration.side W z₀}.ncard ≤
      {W ∈ between D (moveWall h D) y (h • y) |
        F.configuration.side W (h • y) ≠ F.configuration.side W z₀}.ncard := by
  refine ncard_le_ncard_of_injOn (moveWall h) ?_ ?_
    ((finite_setOf_side_ne_points (h • y) z₀).subset fun W hW => hW.2)
  · rintro W ⟨⟨hWD, hWV, hbtw⟩, hcut⟩
    set V := moveWall h D
    set W' := moveWall h W with hW'
    have hyW : y ∉ W.1.2 := notMem_of_ne hWD.symm hy
    have hv : h • y ∈ V.1.2 := smul_mem_moveWall h hy
    have hcut' : F.configuration.side W' (h • y) ≠ F.configuration.side W' z₀ := by
      have hz1 : h⁻¹ • z₀ ∈ Z := by simpa using hh (-1) z₀ hz₀
      rw [hW', side_smul h hyW, ← smul_inv_smul h z₀, side_smul h (hoff W _ hz1),
        side_eq_of_mem hZ hz₀ (hoff W) hz1]
      exact hcut
    have hW'V : W' ≠ V := fun e => hyW ((smul_mem_moveWall_iff h).1 (show h • y ∈ W'.1.2 from
      e ▸ hv))
    have hW'D : W' ≠ D := by
      rintro e
      refine hcut' ?_
      rw [e]
      exact not_nested hZ hz₀ h hh (hoff D) hv (notMem_of_ne hDV.symm hv)
    refine ⟨⟨hW'D, hW'V, fun e => ?_⟩, hcut'⟩
    -- otherwise both `W` and its translate cut `D` off from `Z`
    have hcutD : F.configuration.side W' y ≠ F.configuration.side W' z₀ := e ▸ hcut'
    by_cases hWW : W = W'
    · rw [← hWW] at hcut'
      exact hbtw (by
        revert hcut hcut'
        generalize F.configuration.side W y = p
        generalize F.configuration.side W (h • y) = q
        generalize F.configuration.side W z₀ = r
        cases p <;> cases q <;> cases r <;> simp)
    obtain ⟨w, hwW⟩ := exists_mem_wall W
    have hw' : h • w ∈ W'.1.2 := smul_mem_moveWall h hwW
    have h1 : F.configuration.side W (h • w) = F.configuration.side W z₀ :=
      not_nested hZ hz₀ h hh (hoff W) hw' (notMem_of_ne (Ne.symm hWW) hw')
    have h2 : F.configuration.side W' y = F.configuration.side W' w :=
      side_eq_side_of_ne (Ne.symm hWW) hyW hw' hwW (h1 ▸ hcut)
    refine hcutD (h2.trans ?_)
    have hh' : ∀ j : ℤ, ∀ z ∈ Z, h⁻¹ ^ j • z ∈ Z := fun j z hz => by
      simpa using hh (-j) z hz
    refine not_nested hZ hz₀ h⁻¹ hh' (hoff W') ?_ (notMem_of_ne hWW hwW)
    rwa [← moveWall_mul, inv_mul_cancel, moveWall_one]
  · intro W _ W' _ e
    rw [← moveWall_one W, ← moveWall_one W', ← inv_mul_cancel h, moveWall_mul, moveWall_mul, e]

/-- An even number of walls lies between a wall and another to which it is moved along `Z`. -/
theorem even_ncard_between (h : deckTransformations F.proj)
    (hh : ∀ j : ℤ, ∀ z ∈ Z, h ^ j • z ∈ Z) {D V : F.Wall} {y : E} (hy : y ∈ D.1.2)
    (hy' : h • y ∈ V.1.2) (hDV : D ≠ V) : Even (between D V y (h • y)).ncard := by
  obtain rfl : V = moveWall h D :=
    TwoSidedFamily.Wall.eq_of_mem (Subsingleton.elim _ _) hy' (smul_mem_moveWall h hy)
  set B := between D (moveWall h D) y (h • y) with hB
  have hBfin : B.Finite := (finite_setOf_side_ne_points y (h • y)).subset fun W hW => hW.2.2
  have hback : moveWall h⁻¹ (moveWall h D) = D := by
    rw [← moveWall_mul, inv_mul_cancel, moveWall_one]
  have hrev := ncard_cut_le hZ hz₀ hoff h⁻¹ (fun j z hz => by simpa using hh (-j) z hz)
    (smul_mem_moveWall h hy) (by rw [hback]; exact hDV.symm)
  rw [hback, inv_smul_smul] at hrev
  have hsymm : between (moveWall h D) D (h • y) y = B := by
    ext W
    simp only [hB, between, mem_ofPred_eq]
    exact ⟨fun ⟨a, b, c⟩ => ⟨b, a, c.symm⟩, fun ⟨a, b, c⟩ => ⟨b, a, c.symm⟩⟩
  rw [hsymm] at hrev
  have heq := le_antisymm (ncard_cut_le hZ hz₀ hoff h hh hy hDV) hrev
  have hsplit : B = {W ∈ B | F.configuration.side W y ≠ F.configuration.side W z₀} ∪
      {W ∈ B | F.configuration.side W (h • y) ≠ F.configuration.side W z₀} := by
    ext W
    refine ⟨fun hW => ?_, fun hW => hW.elim And.left And.left⟩
    by_cases hcut : F.configuration.side W y = F.configuration.side W z₀
    · exact .inr ⟨hW, fun e => hW.2.2 (hcut.trans e.symm)⟩
    · exact .inl ⟨hW, hcut⟩
  rw [hsplit, ncard_union_eq ?_ (hBfin.subset fun W hW => hW.1) (hBfin.subset fun W hW => hW.1)]
  · exact ⟨_, by rw [← heq]⟩
  · refine disjoint_left.2 fun W hW hW' => hW.1.2.2 ?_
    revert hW hW'
    simp only [mem_ofPred_eq]
    generalize F.configuration.side W y = p
    generalize F.configuration.side W (h • y) = q
    generalize F.configuration.side W z₀ = r
    cases p <;> cases q <;> cases r <;> simp

omit hZ hz₀ hoff in
/-- No three walls, one between the others, are translates of one another along sets avoiding
the walls. -/
theorem false_of_between {D₁ D₂ D₃ : F.Wall} {y₁ y₂ y₃ : E} (h₁ : y₁ ∈ D₁.1.2)
    (h₂ : y₂ ∈ D₂.1.2) (h₃ : y₃ ∈ D₃.1.2) (hne₁₂ : D₁ ≠ D₂) (hne₂₃ : D₂ ≠ D₃)
    (hne₁₃ : D₁ ≠ D₃) (hsep : F.configuration.side D₂ y₁ ≠ F.configuration.side D₂ y₃)
    (hmove : ∀ {D V : F.Wall} {u v : E}, u ∈ D.1.2 → v ∈ V.1.2 →
      D ≠ V → (D = D₁ ∨ D = D₂ ∨ D = D₃) → (V = D₁ ∨ V = D₂ ∨ V = D₃) →
      ∃ (Z : Set E) (z : E) (h : deckTransformations F.proj), IsPreconnected Z ∧
        (∀ (W : F.Wall), ∀ x ∈ Z, x ∉ W.1.2) ∧ z ∈ Z ∧ (∀ j : ℤ, ∀ x ∈ Z, h ^ j • x ∈ Z) ∧
        h • u ∈ V.1.2) : False := by
  have hm : ∀ {A B : F.Wall}, ¬ F.configuration.Meet A B := fun {A B} ⟨hne, u, h1, h2⟩ =>
    notMem_of_ne hne h1 h2
  have key : ∀ {D V : F.Wall} {u v : E}, u ∈ D.1.2 → v ∈ V.1.2 → D ≠ V →
      (D = D₁ ∨ D = D₂ ∨ D = D₃) → (V = D₁ ∨ V = D₂ ∨ V = D₃) →
      Even (between D V u v).ncard := by
    intro D V u v hu hv hne hD hV
    obtain ⟨Z, z, h, hZ, hoff, hz, hh, hhu⟩ := hmove hu hv hne hD hV
    have : between D V u v = between D V u (h • u) := by
      ext W
      simp only [between, mem_ofPred_eq]
      constructor <;> rintro ⟨a, b, c⟩ <;> refine ⟨a, b, ?_⟩
      · rwa [← F.configuration.side_eq hm b hv hhu]
      · rwa [F.configuration.side_eq hm b hv hhu]
    rw [this]
    exact even_ncard_between hZ hz hoff h hh hu hhu hne
  have h12 := key h₁ h₂ hne₁₂ (.inl rfl) (.inr (.inl rfl))
  have h23 := key h₂ h₃ hne₂₃ (.inr (.inl rfl)) (.inr (.inr rfl))
  have h13 := key h₁ h₃ hne₁₃ (.inl rfl) (.inr (.inr rfl))
  rw [ncard_between_eq h₁ h₂ h₃ hne₁₂ hne₂₃ hsep] at h13
  exact (Nat.even_add_one.1 h13) (h12.add h23)

end NormalSurfaces.Conjugacy

end
