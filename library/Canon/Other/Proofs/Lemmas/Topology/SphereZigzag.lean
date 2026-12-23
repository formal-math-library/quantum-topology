import Canon.Other.Proofs.Lemmas.Topology.SphereHeight
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Card

/-!
# Heights with two end sides

A side of a saddle with one critical point is an end side. When a simple height on the sphere has
no more than two of them, every saddle separates the two, its third side holds one extremum, and
between two neighbouring saddles lies a band without critical points: the saddles form a path.
The bands are found without the tree of levels, from connected frontiers and from the fact that a
part above a level with one critical point has connected complement.

## Main definitions

* `Canon.Sphere2.IsSaddle`, `Canon.Sphere2.IsEndSide`, `Canon.Sphere2.IsBand`.
* `Canon.Sphere2.HasTwoEnds`: there are exactly two end sides.

## Main statements

* `Canon.Sphere2.IsSimpleHeight.isPreconnected_compl_upper`: one critical point, no hole.
* `Canon.Sphere2.isPreconnected_inter_of_isOpen`: connected open sets covering the sphere.
* `Canon.Sphere2.IsSimpleHeight.exists_hasTwoEnds`, `Canon.Sphere2.HasTwoEnds.linked`.
-/

noncomputable section

open Set Filter Function
open scoped Topology

namespace Canon

section General

variable {X : Type*} [TopologicalSpace X]

/-- A connected set that meets an open set and misses its frontier lies in it. -/
lemma subset_of_disjoint_frontier {S B : Set X} (hS : IsPreconnected S) (hB : IsOpen B)
    (hd : Disjoint S (frontier B)) (hne : (S ∩ B).Nonempty) : S ⊆ B :=
  hS.subset_of_closure_inter_subset hB hne fun _ ⟨hx, hxS⟩ =>
    by_contra fun h => hd.notMem_of_mem_left hxS (hB.frontier_eq ▸ ⟨hx, h⟩)

/-- A compact part of a connected open set lies inside a closed connected part of it. -/
lemma exists_isPreconnected_superset [CompactSpace X] [T2Space X] [LocallyPathConnectedSpace X]
    {U K : Set X} (hU : IsOpen U) (hUc : IsPreconnected U) (hK : IsCompact K) (hKU : K ⊆ U)
    {x : X} (hx : x ∈ U) :
    ∃ A, IsClosed A ∧ IsPreconnected A ∧ x ∈ A ∧ K ⊆ interior A ∧ A ⊆ U := by
  have hp := hU.isConnected_iff_isPathConnected.1 ⟨⟨x, hx⟩, hUc⟩
  have key : ∀ k ∈ K, ∃ A, IsClosed A ∧ IsPreconnected A ∧ x ∈ A ∧ A ∈ 𝓝 k ∧ A ⊆ U := by
    intro k hk
    obtain ⟨N, hN, hNc, hNU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds (hKU hk))
    set V := connectedComponentIn (interior N) k
    have hkV : k ∈ V := mem_connectedComponentIn (mem_interior_iff_mem_nhds.2 hN)
    obtain ⟨γ, hγ⟩ := hp.joinedIn x hx k (hKU hk)
    refine ⟨range γ ∪ closure V, (isCompact_range γ.continuous).isClosed.union isClosed_closure,
      (isPreconnected_range γ.continuous).union k ⟨1, γ.target⟩ (subset_closure hkV)
        isPreconnected_connectedComponentIn.closure, .inl ⟨0, γ.source⟩,
      mem_of_superset (isOpen_interior.connectedComponentIn.mem_nhds hkV)
        (subset_union_of_subset_right subset_closure _), union_subset ?_ ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact hγ t
    · exact (closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) hNc).trans
        hNU
  choose! A hAc hAp hxA hAk hAU using key
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover (fun k => interior (A k))
    fun k hk => isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 (hAk k hk))
  refine ⟨insert x (⋃ k ∈ t, A k),
    (insert_eq x (⋃ k ∈ t, A k)).symm ▸ isClosed_singleton.union
      (t.finite_toSet.isClosed_biUnion fun k hk => hAc k (htK k hk)), ?_, mem_insert _ _,
    hKt.trans (iUnion₂_subset fun k hk => interior_mono
      ((subset_biUnion_of_mem (show k ∈ ↑t from hk)).trans (subset_insert _ _))),
    insert_subset hx (iUnion₂_subset fun k hk => hAU k (htK k hk))⟩
  refine isPreconnected_of_forall x fun y hy => ?_
  rcases hy with rfl | hy
  · exact ⟨{y}, by simp, rfl, rfl, isPreconnected_singleton⟩
  · obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 hy
    exact ⟨A k, (subset_biUnion_of_mem (show k ∈ ↑t from hk)).trans (subset_insert _ _),
      hxA k (htK k hk), hyk, hAp k (htK k hk)⟩

end General

namespace Sphere2

variable {h u v : Sphere2 → ℝ} {C : Set Sphere2}

/-- Connected open sets covering the sphere meet in a connected set. -/
theorem isPreconnected_inter_of_isOpen {U V : Set Sphere2} (hU : IsOpen U) (hV : IsOpen V)
    (hUc : IsPreconnected U) (hVc : IsPreconnected V) (hcov : U ∪ V = univ) :
    IsPreconnected (U ∩ V) := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  have hUV : Uᶜ ⊆ V := fun z hz => ((eq_univ_iff_forall.1 hcov z).resolve_left hz)
  obtain ⟨B, hBc, hBp, hxB, hKB, hBV⟩ := exists_isPreconnected_superset hV hVc
    ((hU.isClosed_compl.union isClosed_singleton).isCompact : IsCompact (Uᶜ ∪ {y}))
    (union_subset hUV (singleton_subset_iff.2 hy.2)) hx.2
  have hBU : (interior B)ᶜ ⊆ U := fun z hz => by_contra fun hzU => hz (hKB (.inl hzU))
  obtain ⟨A, hAc, hAp, hxA, hKA, hAU⟩ := exists_isPreconnected_superset hU hUc
    ((isOpen_interior.isClosed_compl.union isClosed_singleton).isCompact :
      IsCompact ((interior B)ᶜ ∪ {y})) (union_subset hBU (singleton_subset_iff.2 hy.1)) hx.1
  refine ⟨A ∩ B, inter_subset_inter hAU hBV, ⟨hxA, hxB⟩,
    ⟨interior_subset (hKA (.inr rfl)), interior_subset (hKB (.inr rfl))⟩,
    isPreconnected_inter hAc hBc hAp hBp (eq_univ_of_forall fun z => ?_)⟩
  by_cases hz : z ∈ interior B
  exacts [.inr (interior_subset hz), .inl (interior_subset (hKA (.inl hz)))]

/-- The sphere without a point is connected. -/
lemma isPreconnected_compl_singleton (v : Sphere2) : IsPreconnected ({v}ᶜ : Set Sphere2) := by
  rw [← complexChart_source v, ← (complexChart v).symm_image_target_eq_source,
    complexChart_target]
  exact isPreconnected_univ.image _ ((complexChart v).continuousOn_symm.mono
    (by rw [complexChart_target]))

/-- Every point has a punctured neighbourhood in a given one that is connected. -/
lemma exists_nhds_isPreconnected_diff {x : Sphere2} {s : Set Sphere2} (hs : s ∈ 𝓝 x) :
    ∃ N ∈ 𝓝 x, N ⊆ s ∧ IsPreconnected (N \ {x}) := by
  set e := complexChart (-x)
  have hxs : x ∈ e.source := by rw [complexChart_source]; exact ne_neg_of_mem_unit_sphere ℝ x
  obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_ball.mem_iff.1 (Filter.inter_mem
    (e.open_target.mem_nhds (e.map_source hxs))
    ((e.continuousAt_symm (e.map_source hxs)).preimage_mem_nhds (by rwa [e.left_inv hxs])))
  refine ⟨e.symm '' Metric.ball (e x) r, (e.isOpen_image_symm_of_subset_target Metric.isOpen_ball
    fun z hz => (hrs hz).1).mem_nhds ⟨e x, Metric.mem_ball_self hr, e.left_inv hxs⟩,
    fun _ ⟨z, hz, hzy⟩ => hzy ▸ (hrs hz).2, ?_⟩
  convert (isPreconnected_ball_diff (e x) r).image e.symm
    (e.continuousOn_symm.mono fun z hz => (hrs hz.1).1) using 1
  ext y
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hne⟩
    exact ⟨z, ⟨hz, fun h => hne (by rw [h, mem_singleton_iff, e.left_inv hxs])⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hne⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, fun h => hne (by
      rw [mem_singleton_iff] at h ⊢
      rw [← e.right_inv (hrs hz).1, h])⟩

/-- `σ` is a saddle of `h`: it has sides above or sides below. -/
def IsSaddle (h : Sphere2 → ℝ) (σ : Sphere2) : Prop :=
  ∃ u W, (u = h ∨ u = -h) ∧ IsBranch u σ W

/-- `A` is a side of a saddle with one critical point. -/
def IsEndSide (h : Sphere2 → ℝ) (C A : Set Sphere2) : Prop :=
  ∃ u σ, (u = h ∨ u = -h) ∧ IsBranch u σ A ∧ ∃ m, C ∩ A = {m}

/-- `A` is a band without critical points from the saddle `σ` up to the saddle `τ`. -/
structure IsBand (h : Sphere2 → ℝ) (C : Set Sphere2) (σ τ : Sphere2) (A : Set Sphere2) : Prop where
  lower : IsSaddle h σ
  upper : IsSaddle h τ
  component : ∃ y ∈ A, A = connectedComponentIn {x | h σ < h x ∧ h x < h τ} y
  critical : Disjoint C A
  mem_lower : σ ∈ closure A
  mem_upper : τ ∈ closure A

/-- `A₁` and `A₂` are the end sides of the simple height `h`, and there is no other. -/
structure HasTwoEnds (h : Sphere2 → ℝ) (C A₁ A₂ : Set Sphere2) : Prop where
  simple : IsSimpleHeight h C
  two_lt : 2 < C.ncard
  left : IsEndSide h C A₁
  right : IsEndSide h C A₂
  disjoint : Disjoint A₁ A₂
  eq_or : ∀ A, IsEndSide h C A → A = A₁ ∨ A = A₂

namespace IsBranch

variable {σ : Sphere2} {W : Set Sphere2}

/-- A side is not empty. -/
lemma nonempty (hb : IsBranch h σ W) : W.Nonempty := by
  obtain ⟨m, hm, rfl⟩ := hb.component
  exact ⟨m, mem_connectedComponentIn hm⟩

/-- What is behind a side is connected. -/
lemma isPreconnected_behind (hb : IsBranch h σ W) : IsPreconnected (behind σ W) :=
  isPreconnected_compl_connectedComponentIn_compl hb.isPreconnected hb.nonempty σ

/-- What is not behind a side is connected. -/
lemma isPreconnected_compl_behind : IsPreconnected (behind σ W)ᶜ := by
  rw [behind, compl_compl]
  exact isPreconnected_connectedComponentIn

/-- A saddle is on the frontier of what is behind its side. -/
lemma mem_frontier_behind (hb : IsBranch h σ W) (hh : Continuous h) :
    σ ∈ frontier (behind σ W) := by
  rw [(isOpen_behind (hb.isOpen hh)).frontier_eq]
  exact ⟨closure_mono subset_behind hb.mem_closure, notMem_behind hb.notMem⟩

/-- The frontier of what is behind a side is connected. -/
lemma isPreconnected_frontier_behind (hb : IsBranch h σ W) (hh : Continuous h) :
    IsPreconnected (frontier (behind σ W)) :=
  Sphere2.isPreconnected_frontier (isOpen_behind (hb.isOpen hh)) hb.isPreconnected_behind
    isPreconnected_compl_behind

/-- A connected set that reaches the saddle off a side is, with its closure, not behind it. -/
lemma closure_subset_compl_behind (hb : IsBranch h σ W) (hh : Continuous h) {S : Set Sphere2}
    (hS : IsPreconnected S) (hσ : σ ∈ closure S) (hd : Disjoint W S) :
    closure S ⊆ (behind σ W)ᶜ := by
  rw [behind, compl_compl]
  exact hS.closure.subset_connectedComponentIn hσ
    (closure_minimal (fun x hx hxW => hd.notMem_of_mem_left hxW hx) (hb.isOpen hh).isClosed_compl)

end IsBranch

namespace IsSimpleHeight

variable {σ τ μ x y : Sphere2} {c : ℝ}

/-- A point with a negative is a saddle as well. -/
lemma _root_.Canon.Sphere2.IsSaddle.neg (hσ : IsSaddle h σ) : IsSaddle (-h) σ := by
  obtain ⟨u, W, hu, hb⟩ := hσ
  exact ⟨u, W, by rcases hu with rfl | rfl <;> simp, hb⟩

/-- A saddle is critical. -/
lemma mem_of_isSaddle (hh : IsSimpleHeight h C) (hσ : IsSaddle h σ) : σ ∈ C := by
  obtain ⟨u, W, hu, hb⟩ := hσ
  exact (hh.of_eq_or_eq_neg hu).mem_of_isBranch hb

/-- Below a point with two sides above there are points nearby. -/
lemma mem_closure_lt_of_isBranch (hh : IsSimpleHeight h C) {W : Set Sphere2}
    (hb : IsBranch h σ W) : σ ∈ closure {y | h y < h σ} := by
  by_contra hn
  have hneg : σ ∉ closure {y | (-h) σ < (-h) y} := by simpa using hn
  obtain ⟨N, hN, hNs, hNc⟩ := exists_nhds_isPreconnected_diff (hh.neg.eventually_eq_of_le hneg)
  have habove : N \ {σ} ⊆ {y | h σ < h y} := fun y hy => by
    have := hNs hy.1
    simp only [mem_ofPred_eq, Pi.neg_apply, neg_le_neg_iff] at this
    exact not_le.1 fun hle => hy.2 (this hle)
  obtain ⟨W', hb', hd⟩ := hb.exists_other
  have key : ∀ {V}, IsBranch h σ V → N \ {σ} ⊆ V := fun {V} hV => by
    obtain ⟨z, hzN, hzV⟩ := mem_closure_iff_nhds.1 hV.mem_closure N hN
    obtain ⟨m, -, rfl⟩ := hV.component
    rw [upper, connectedComponentIn_eq hzV]
    exact hNc.subset_connectedComponentIn ⟨hzN, fun e => hV.notMem (e ▸ hzV)⟩ habove
  obtain ⟨z, hzN, hzW⟩ := mem_closure_iff_nhds.1 hb.mem_closure N hN
  exact hd.notMem_of_mem_left hzW (key hb' ⟨hzN, fun e => hb.notMem (e ▸ hzW)⟩)

/-- A saddle has points above it nearby. -/
lemma mem_closure_gt_of_isSaddle (hh : IsSimpleHeight h C) (hσ : IsSaddle h σ) :
    σ ∈ closure {y | h σ < h y} := by
  obtain ⟨u, W, rfl | rfl, hb⟩ := hσ
  · exact closure_mono (fun x hx => hb.lt_of_mem hx) hb.mem_closure
  · simpa using hh.neg.mem_closure_lt_of_isBranch hb

/-- The one critical point of a part above a level is a local maximum. -/
lemma summit_notMem_closure (hh : IsSimpleHeight h C) (hU : C ∩ upper h c x = {μ}) :
    μ ∉ closure {y | h μ < h y} := by
  have hμ : μ ∈ C ∩ upper h c x := hU.symm ▸ rfl
  obtain ⟨m, hm, hmax⟩ :=
    hh.exists_critical_mem
      ((connectedComponentIn_nonempty_iff (F := {z | c < h z})).1 ⟨μ, hμ.2⟩ : c < h x)
  rw [hU, mem_singleton_iff] at hm
  exact hm ▸ hmax

/-- A saddle is not in a part above a level with one critical point. -/
lemma notMem_upper_of_isSaddle (hh : IsSimpleHeight h C) (hσ : IsSaddle h σ)
    (hU : C ∩ upper h c x = {μ}) : σ ∉ upper h c x := fun hmem => by
  have : σ = μ := (Set.ext_iff.1 hU σ).1 ⟨hh.mem_of_isSaddle hσ, hmem⟩
  exact hh.summit_notMem_closure hU (this ▸ hh.mem_closure_gt_of_isSaddle hσ)

/-- In a part above a level with one critical point that point is the highest one. -/
lemma lt_summit (hh : IsSimpleHeight h C) (hU : C ∩ upper h c x = {μ}) (hy : y ∈ upper h c x)
    (hne : y ≠ μ) : h y < h μ := by
  have hμ : μ ∈ C ∩ upper h c x := hU.symm ▸ rfl
  obtain ⟨z, hz, hmax⟩ := isClosed_closure.isCompact.exists_isMaxOn ⟨μ, subset_closure hμ.2⟩
    (hh.continuous.continuousOn (s := closure (upper h c x)))
  have hzU : z ∈ upper h c x := mem_upper_of_mem_closure hh.continuous hz
    ((connectedComponentIn_subset {w | c < h w} x hμ.2).trans_le (hmax (subset_closure hμ.2)))
  have top : ∀ w ∈ upper h c x, h z ≤ h w → w = μ := fun w hw hzw => by
    refine (Set.ext_iff.1 hU w).1 ⟨by_contra fun hwC => ?_, hw⟩
    obtain ⟨w', hw', hlt⟩ := mem_closure_iff.1 (hh.above.mem_closure w hwC) _
      (isOpen_upper hh.continuous c x) hw
    exact ((hmax (subset_closure hw')).trans hzw).not_gt hlt
  refine lt_of_not_ge fun hle => hne (top y hy ?_)
  rwa [top z hzU le_rfl]

/-- A part above a level with one critical point has connected complement. -/
theorem isPreconnected_compl_upper (hh : IsSimpleHeight h C) (hU : C ∩ upper h c x = {μ}) :
    IsPreconnected (upper h c x)ᶜ := by
  classical
  set U := upper h c x
  have hμU : μ ∈ U := (hU.symm ▸ rfl : μ ∈ C ∩ U).2
  have hUo : IsOpen U := isOpen_upper hh.continuous c x
  have hcU : ∀ y ∈ U, c < h y := fun y hy => connectedComponentIn_subset {w | c < h w} x hy
  -- the height cut off outside
  set f : Sphere2 → ℝ := U.piecewise h fun _ => c
  have hf : Continuous f := hh.continuous.piecewise (fun y hy => by
    rw [hUo.frontier_eq] at hy
    exact ((le_of_mem_closure_upper hh.continuous hy.1).lt_or_eq.resolve_left
      fun h' => hy.2 (mem_upper_of_mem_closure hh.continuous hy.1 h')).symm) continuous_const
  have hfU : ∀ y ∈ U, f y = h y := fun y hy => U.piecewise_eq_of_mem _ _ hy
  have hfn : ∀ y ∉ U, f y = c := fun y hy => U.piecewise_eq_of_notMem _ _ hy
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  have hV : ∀ t, IsOpen {y | f y < t} := fun t => isOpen_lt hf continuous_const
  set T : Set ℝ := {t | c < t ∧ b ∈ connectedComponentIn {y | f y < t} a}
  have hcμ : c < h μ := hcU μ hμU
  have hμT : h μ ∈ T := by
    refine ⟨hcμ, (isPreconnected_compl_singleton μ).subset_connectedComponentIn
      (fun e : a = μ => ha (e.symm ▸ hμU)) (fun y hy => ?_) fun e : b = μ => hb (e.symm ▸ hμU)⟩
    by_cases hyU : y ∈ U
    · show f y < h μ
      rw [hfU y hyU]
      exact hh.lt_summit hU hyU hy
    · show f y < h μ
      rwa [hfn y hyU]
  have hbdd : BddBelow T := ⟨c, fun t ht => ht.1.le⟩
  set t₀ := sInf T
  have hct₀ : c ≤ t₀ := le_csInf ⟨_, hμT⟩ fun t ht => ht.1.le
  let F : T → Set Sphere2 := fun t => closure (connectedComponentIn {y | f y < t} a)
  have : Nonempty T := ⟨⟨_, hμT⟩⟩
  have hFa : ∀ t : T, a ∈ F t := fun t =>
    subset_closure (mem_connectedComponentIn (by show f a < _; rw [hfn a ha]; exact t.2.1))
  have hdir : Directed (· ⊇ ·) F := fun s t => by
    rcases le_total (s : ℝ) t with hst | hst
    · exact ⟨s, subset_rfl, closure_mono
        (connectedComponentIn_mono a fun y (hy : f y < _) => hy.trans_le hst)⟩
    · exact ⟨t, closure_mono
        (connectedComponentIn_mono a fun y (hy : f y < _) => hy.trans_le hst), subset_rfl⟩
  set K := ⋂ t, F t
  have hKc : IsPreconnected K := by
    rw [isPreconnected_iff_subset_of_fully_disjoint_closed 
      (isClosed_iInter fun t => isClosed_closure)]
    intro P Q hP hQ hPQ hd
    obtain ⟨O, O', hO, hO', hsO, hsO', hOO'⟩ :=
      SeparatedNhds.of_isCompact_isCompact hP.isCompact hQ.isCompact hd
    obtain ⟨t, ht⟩ := exists_subset_nhds_of_compactSpace hdir (fun _ => isClosed_closure)
      (U := O ∪ O') fun z hz =>
        (hO.union hO').mem_nhds ((hPQ hz).imp (fun h' => hsO h') fun h' => hsO' h')
    rcases (isPreconnected_connectedComponentIn.closure : IsPreconnected (F t)).subset_or_subset
      hO hO' hOO' ht with h' | h'
    · exact Or.inl fun z hz => (hPQ hz).resolve_right fun hz' =>
        hOO'.notMem_of_mem_left (h' (mem_iInter.1 hz t)) (hsO' hz')
    · exact Or.inr fun z hz => (hPQ hz).resolve_left fun hz' =>
        hOO'.notMem_of_mem_right (h' (mem_iInter.1 hz t)) (hsO hz')
  have hK : ∀ z ∈ K, f z ≤ t₀ := fun z hz => le_csInf ⟨_, hμT⟩ fun t ht =>
    closure_minimal (fun w hw =>
      (show f w < t from connectedComponentIn_subset {y | f y < t} a hw).le)
      (isClosed_le hf continuous_const) (mem_iInter.1 hz ⟨t, ht⟩)
  have hbK : b ∈ K := mem_iInter.2 fun t => subset_closure t.2.2
  have haK : a ∈ K := mem_iInter.2 hFa
  rcases hct₀.lt_or_eq with hlt | heq
  swap
  · exact ⟨K, fun z hz hzU => ((hfU z hzU).symm.trans_le (hK z hz)).not_gt
      (heq ▸ hcU z hzU), haK, hbK, hKc⟩
  exfalso
  have ht₀T : t₀ ∉ T := fun ht => by
    obtain ⟨γ, hγ⟩ := (((hV t₀).connectedComponentIn).isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 (by show f a < t₀; rwa [hfn a ha]))).joinedIn
      _ (mem_connectedComponentIn (by show f a < t₀; rwa [hfn a ha])) _ ht.2
    obtain ⟨z, ⟨i, rfl⟩, hmax⟩ := (isCompact_range γ.continuous).exists_isMaxOn (range_nonempty _)
      hf.continuousOn
    have hi : f (γ i) < t₀ := connectedComponentIn_subset {y | f y < t₀} a (hγ i)
    obtain ⟨t, ht', htt⟩ := exists_between (max_lt hi hlt)
    refine (csInf_le hbdd (show t ∈ T from ⟨(le_max_right _ _).trans_lt ht', ?_⟩)).not_gt htt
    exact (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩
      (fun w hw => ((hmax hw).trans (le_max_left _ c)).trans_lt ht') ⟨1, γ.target⟩
  set A := connectedComponentIn {y | f y < t₀} a
  have ht₀μ : t₀ < h μ := (csInf_le hbdd hμT).lt_of_ne fun e =>
    ht₀T (by rw [show t₀ = h μ from e]; exact hμT)
  have haA : a ∈ A := mem_connectedComponentIn (by show f a < t₀; rwa [hfn a ha])
  have hloc : ∀ z ∈ K, z ∈ closure A → ∀ᶠ w in 𝓝 z, w ∈ K → w ∈ closure A := fun z hzK hz => by
    rcases (hK z hzK).lt_or_eq with hzt | hzt
    · filter_upwards [(hV t₀).connectedComponentIn.mem_nhds
        (closure_connectedComponentIn_inter_subset_of_isOpen (hV t₀) a ⟨hz, hzt⟩)] with w hw _
        using subset_closure hw
    have hzU : z ∈ U := by_contra fun hn => hlt.ne ((hfn z hn).symm.trans hzt)
    have hhz : h z = t₀ := (hfU z hzU).symm.trans hzt
    have hzC : z ∉ C := fun hzC => ht₀μ.ne (hhz ▸ congrArg h ((Set.ext_iff.1 hU z).1 ⟨hzC, hzU⟩))
    have hzb : z ∈ closure {w | (-h) z < (-h) w} := by
      refine closure_mono (fun w hw => ?_) (hUo.inter_closure ⟨hzU, hz⟩ : z ∈ closure (U ∩ A))
      have h1 : f w < t₀ := connectedComponentIn_subset {y | f y < t₀} a hw.2
      rw [hfU w hw.1] at h1
      show -h z < -h w
      linarith
    obtain ⟨N, hN, hlev, hside⟩ := hh.below.nhds z hzb
    have hNA : N ∩ U ∩ {w | (-h) z < (-h) w} ⊆ A := by
      rintro w ⟨⟨hwN, -⟩, hw⟩
      obtain ⟨w', ⟨hw'N, hw'U⟩, hw'A⟩ :=
        mem_closure_iff_nhds.1 hz (N ∩ U) (Filter.inter_mem hN (hUo.mem_nhds hzU))
      have hw' : (-h) z < (-h) w' := by
        have h1 : f w' < t₀ := connectedComponentIn_subset {y | f y < t₀} a hw'A
        rw [hfU w' hw'U] at h1
        show -h z < -h w'
        linarith
      have hsub : upper (-h) ((-h) z) w' ⊆ {y | f y < t₀} := fun y hy => by
        have h1 : -h z < -h y := connectedComponentIn_subset {v | (-h) z < (-h) v} w' hy
        by_cases hyU : y ∈ U
        · show f y < t₀
          rw [hfU y hyU]
          linarith
        · show f y < t₀
          rwa [hfn y hyU]
      have e := hh.below.unique z hzC w w' hw hw' (hside w hwN hw) (hside w' hw'N hw')
      rw [show A = _ from connectedComponentIn_eq hw'A]
      refine (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (F := {v | (-h) z < (-h) v}) hw') hsub) ?_
      show w ∈ upper (-h) ((-h) z) w'
      rw [← e]
      exact mem_connectedComponentIn hw
    filter_upwards [eventually_mem_nhds_iff.2 hN, hUo.mem_nhds hzU] with w hwN hwU hwK
    have hwN' := mem_of_mem_nhds hwN
    rcases (hK w hwK).lt_or_eq with hwt | hwt <;> rw [hfU w hwU] at hwt
    · exact subset_closure (hNA ⟨⟨hwN', hwU⟩, by show -h z < -h w; linarith⟩)
    · refine closure_mono ?_ (hUo.inter_closure
        ⟨hwU, hlev w hwN' (by show -h w = -h z; linarith)⟩)
      exact fun v hv => hNA ⟨⟨hv.2.1, hv.1⟩, hv.2.2⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 hKc _ _ isOpen_setOfPred_eventually_nhds
    isClosed_closure.isOpen_compl
    (show K ⊆ {z | ∀ᶠ w in 𝓝 z, w ∈ K → w ∈ closure A} ∪ (closure A)ᶜ from
      fun z hz => (em (z ∈ closure A)).imp (hloc z hz) id) (by
      rw [eq_empty_iff_forall_notMem]
      rintro z ⟨hz, hz', hz''⟩
      exact hz'' (Eventually.self_of_nhds hz' hz)) with h' | h'
  · exact ht₀T ⟨hlt, closure_connectedComponentIn_inter_subset_of_isOpen (hV t₀) a
      ⟨Eventually.self_of_nhds (h' hbK) hbK, by show f b < t₀; rwa [hfn b hb]⟩⟩
  · exact h' haK (subset_closure haA)

/-- Behind a side with one critical point is that side only. -/
lemma behind_eq (hh : IsSimpleHeight h C) {A : Set Sphere2} (hb : IsBranch h σ A)
    (hA : C ∩ A = {μ}) : behind σ A = A := by
  obtain ⟨m, -, rfl⟩ := hb.component
  rw [behind, (hh.isPreconnected_compl_upper hA).connectedComponentIn hb.notMem, compl_compl]

/-- A local maximum is the only critical point of a side of a saddle. -/
theorem exists_side_of_maximum (hh : IsSimpleHeight h C) (hC : 2 < C.ncard) (hμ : μ ∈ C)
    (hmax : μ ∉ closure {y | h μ < h y}) :
    ∃ q, IsSaddle h q ∧ h q < h μ ∧ q ∈ closure (upper h (h q) μ) ∧
      C ∩ upper h (h q) μ = {μ} := by
  set S : Set Sphere2 := {q ∈ C | h q < h μ ∧ q ∈ closure (upper h (h q) μ)}
  obtain ⟨ν, -, hν⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (hh.continuous.continuousOn (s := (univ : Set Sphere2)))
  have hνC : ∀ z, h z ≤ h ν → z ∈ C := fun z hz => by_contra fun hzC => by
    have hcl : z ∈ closure {y | h y < h z} := by simpa using hh.below.mem_closure z hzC
    obtain ⟨y, -, hy⟩ := mem_closure_iff.1 hcl univ isOpen_univ trivial
    exact ((show h ν ≤ h y from hν trivial).trans_lt' (lt_of_lt_of_le hy hz)).false
  have hνμ : h ν < h μ := (show h ν ≤ h μ from hν trivial).lt_of_ne fun e => by
    have hne : ∃ y, y ≠ μ := by
      by_contra! hall
      have : C ⊆ {μ} := fun y _ => hall y
      have := ncard_le_ncard this
      rw [ncard_singleton] at this
      omega
    obtain ⟨N, hN, hNs, hNc⟩ := exists_nhds_isPreconnected_diff (hh.eventually_eq_of_le hmax)
    obtain ⟨y, hy⟩ := hne
    have hsing : N ⊆ {μ} := fun z hz => hNs hz (e ▸ hν trivial)
    have ho : IsOpen ({μ} : Set Sphere2) :=
      isOpen_iff_mem_nhds.2 fun z hz => by
        rw [mem_singleton_iff.1 hz]; exact mem_of_superset hN hsing
    exact hy (mem_singleton_iff.1 ((IsClopen.eq_univ ⟨isClosed_singleton, ho⟩ ⟨μ, rfl⟩).symm ▸
      mem_univ y))
  have hνS : ν ∈ S := by
    have he : {y | h ν < h y} = {ν}ᶜ := by
      ext y
      refine ⟨fun hy e => absurd (mem_singleton_iff.1 e ▸ hy : ν ∈ {y | h ν < h y})
          (lt_irrefl (h ν)),
        fun hy => (show h ν ≤ h y from hν trivial).lt_of_ne fun e => hy ?_⟩
      exact hh.injOn (hνC y e.ge) (hνC ν le_rfl) e.symm
    refine ⟨hνC ν le_rfl, hνμ, ?_⟩
    rw [upper, he, (isPreconnected_compl_singleton ν).connectedComponentIn
      (show μ ∈ ({ν}ᶜ : Set Sphere2) from fun e => hνμ.ne (by rw [mem_singleton_iff.1 e]))]
    obtain ⟨z, hz⟩ : ∃ z, z ≠ ν := ⟨μ, fun e => hνμ.ne (by rw [e])⟩
    by_contra hcl
    have ho : IsOpen ({ν} : Set Sphere2) := isOpen_iff_mem_nhds.2 fun w hw =>
      by
        rw [mem_singleton_iff.1 hw]
        exact mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hcl)
          fun v hv => by_contra fun hvn => hv (subset_closure hvn)
    exact hz (mem_singleton_iff.1 ((IsClopen.eq_univ ⟨isClosed_singleton, ho⟩ ⟨ν, rfl⟩).symm ▸
      mem_univ z))
  obtain ⟨q, ⟨hqC, hqμ, hqcl⟩, hbest⟩ :=
    Set.exists_max_image S h (hh.finite.subset fun q hq => hq.1) ⟨ν, hνS⟩
  set W := upper h (h q) μ
  have hμW : μ ∈ W := mem_connectedComponentIn hqμ
  have hmaxW : ∀ a ∈ C ∩ W, a ∉ closure {y | h a < h y} → a = μ := fun a ha ha' => by
    by_contra hne
    have isol : ∀ {p r : Sphere2}, p ∉ closure {y | h p < h y} → r ≠ p → h p ≤ h r →
        ∀ K, IsPreconnected K → (∀ z ∈ K, h p ≤ h z) → p ∈ K → r ∉ K := by
      intro p r hp hrp hpr K hK hKs hpK hrK
      obtain ⟨U, hU, hUo, hpU⟩ := _root_.eventually_nhds_iff.1 (hh.eventually_eq_of_le hp)
      rcases isPreconnected_iff_subset_of_disjoint.1 hK U {p}ᶜ hUo isClosed_singleton.isOpen_compl
        (fun z _ => (em (z = p)).imp (by rintro rfl; exact hpU) id) (by
          rw [eq_empty_iff_forall_notMem]
          rintro z ⟨hzK, hzU, hzp⟩
          exact hzp (hU z hzU (hKs z hzK))) with h' | h'
      · exact hrp (hU r (h' hrK) (hKs r hrK))
      · exact h' hpK rfl
    obtain ⟨τ, hτs, hτW, hbr, -, -⟩ := hh.exists_branch_between (s := min (h μ) (h a))
      (min_le_left _ _) (min_le_right _ _) ha.2 fun K hK hKs hμK haK => by
      rcases le_total (h μ) (h a) with hle | hle
      · rw [min_eq_left hle] at hKs
        exact isol hmax hne hle K hK hKs hμK haK
      · rw [min_eq_right hle] at hKs
        exact isol ha' (Ne.symm hne) hle K hK hKs haK hμK
    exact (connectedComponentIn_subset {y | h q < h y} μ hτW : h q < h τ).not_ge
      (hbest τ ⟨hh.mem_of_isBranch hbr, hτs.trans_le (min_le_left _ _), hbr.mem_closure⟩)
  have hW : C ∩ W = {μ} := by
    refine subset_antisymm (fun a ha => hmaxW a ha ?_) (singleton_subset_iff.2 ⟨hμ, hμW⟩)
    intro hcl
    obtain ⟨N, hN, -, hside⟩ := hh.above.nhds a hcl
    obtain ⟨y, ⟨hyN, hyW⟩, hy⟩ := mem_closure_iff_nhds.1 hcl (N ∩ W)
      (Filter.inter_mem hN ((isOpen_upper hh.continuous _ _).mem_nhds ha.2))
    have hqa : h q < h a := connectedComponentIn_subset {z | h q < h z} μ ha.2
    have hsub : upper h (h a) y ⊆ W := by
      rw [show W = _ from connectedComponentIn_eq hyW]
      exact upper_mono hqa.le y
    obtain ⟨m, hm, hmn⟩ := hh.exists_critical_mem hy
    obtain rfl : m = μ := hmaxW m ⟨hm.1, hsub hm.2⟩ hmn
    refine hqa.not_ge (hbest a ⟨ha.1, ?_, ?_⟩)
    · exact connectedComponentIn_subset {z | h a < h z} y hm.2
    · rw [upper, ← connectedComponentIn_eq hm.2]
      exact hside y hyN hy
  refine ⟨q, ?_, hqμ, hqcl, hW⟩
  have habove : q ∈ closure {y | h q < h y} :=
    closure_mono (connectedComponentIn_subset _ _) hqcl
  by_cases hbelow : q ∈ closure {y | h y < h q}
  · rcases hh.twin q hqC habove hbelow with ⟨W', hb⟩ | ⟨W', hb⟩
    exacts [⟨h, W', .inl rfl, hb⟩, ⟨-h, W', .inr rfl, hb⟩]
  exfalso
  obtain ⟨N, hN, hNs, hNc⟩ := exists_nhds_isPreconnected_diff
    (hh.neg.eventually_eq_of_le (show q ∉ closure {y | (-h) q < (-h) y} by simpa using hbelow))
  have hNW : N \ {q} ⊆ W := by
    obtain ⟨z, hzN, hzW⟩ := mem_closure_iff_nhds.1 hqcl N hN
    rw [show W = _ from connectedComponentIn_eq hzW]
    refine hNc.subset_connectedComponentIn ⟨hzN, fun e => ?_⟩ fun y hy => ?_
    · rw [mem_singleton_iff] at e
      subst e
      exact lt_irrefl (h z) (show h z < h z from
        connectedComponentIn_subset {y | h z < h y} μ hzW)
    · show h q < h y
      refine not_le.1 fun hle => hy.2 ?_
      exact hNs hy.1 (show -h q ≤ -h y by linarith)
  have hqW : q ∉ W := fun h' => lt_irrefl (h q)
    (show h q < h q from connectedComponentIn_subset {y | h q < h y} μ h')
  obtain ⟨O, hON, hOo, hqO⟩ := mem_nhds_iff.1 hN
  have hsub : Wᶜ ⊆ {q} := fun z hz => by_contra fun hzq => by
    rcases isPreconnected_iff_subset_of_disjoint.1 (hh.isPreconnected_compl_upper hW) O {q}ᶜ hOo
      isClosed_singleton.isOpen_compl (fun w _ =>
        (em (w = q)).imp (fun e : w = q => e ▸ hqO) id) (by
        rw [eq_empty_iff_forall_notMem]
        rintro w ⟨hw, hwO, hwq⟩
        exact hw (hNW ⟨hON hwO, hwq⟩)) with h' | h'
    · exact hz (hNW ⟨hON (h' hz), hzq⟩)
    · exact h' hqW rfl
  have hCs : C ⊆ {μ, q} := fun z hz => by
    by_cases hzW : z ∈ W
    exacts [.inl ((Set.ext_iff.1 hW z).1 ⟨hz, hzW⟩), .inr (hsub hzW)]
  exact (((ncard_le_ncard hCs).trans (ncard_insert_le _ _)).trans
    (by rw [ncard_singleton])).not_gt hC

/-- An open set without critical points stays below the values on the rest of its closure. -/
lemma lt_of_disjoint (hh : IsSimpleHeight h C) {M : Set Sphere2} (hM : IsOpen M)
    (hC : Disjoint C M) (hb : ∀ x ∈ closure M, x ∉ M → h x ≤ c) (hx : x ∈ M) : h x < c := by
  obtain ⟨z, hz, hmax⟩ := isClosed_closure.isCompact.exists_isMaxOn ⟨x, subset_closure hx⟩
    (hh.continuous.continuousOn (s := closure M))
  have top : ∀ w ∈ M, ¬ h z ≤ h w := fun w hw hzw => by
    obtain ⟨w', hw', hlt⟩ := mem_closure_iff.1
      (hh.above.mem_closure w fun hwC => hC.notMem_of_mem_left hwC hw) _ hM hw
    exact (show h w' ≤ h w from (hmax (subset_closure hw')).trans hzw).not_gt hlt
  have hzM : z ∉ M := fun h' => top z h' le_rfl
  exact (not_le.1 (top x hx)).trans_le (hb z hz hzM)

end IsSimpleHeight

/-- Equal values of a height or its opposite are equal values of the height. -/
lemma height_eq (hu : u = h ∨ u = -h) {x y : Sphere2} (e : u x = u y) : h x = h y := by
  rcases hu with rfl | rfl
  exacts [e, neg_injective e]

namespace IsEndSide

variable {A B : Set Sphere2}

/-- An end side of a height is one of its opposite. -/
lemma neg (hA : IsEndSide h C A) : IsEndSide (-h) C A := by
  obtain ⟨u, σ, hu, hb, hm⟩ := hA
  exact ⟨u, σ, by rcases hu with rfl | rfl <;> simp, hb, hm⟩

/-- An end side is not empty. -/
lemma nonempty (hA : IsEndSide h C A) : A.Nonempty := by
  obtain ⟨u, σ, -, hb, -⟩ := hA
  exact hb.nonempty

/-- An end side is open. -/
lemma isOpen (hA : IsEndSide h C A) (hh : IsSimpleHeight h C) : IsOpen A := by
  obtain ⟨u, σ, hu, hb, -⟩ := hA
  exact hb.isOpen (hh.of_eq_or_eq_neg hu).continuous

/-- An end side is connected. -/
lemma isPreconnected (hA : IsEndSide h C A) : IsPreconnected A := by
  obtain ⟨u, σ, -, hb, -⟩ := hA
  exact hb.isPreconnected

/-- A saddle is not in an end side. -/
lemma notMem_of_isSaddle (hA : IsEndSide h C A) (hh : IsSimpleHeight h C) {τ : Sphere2}
    (hτ : IsSaddle h τ) : τ ∉ A := by
  obtain ⟨u, σ, hu, hb, m, hm⟩ := hA
  obtain ⟨y, -, rfl⟩ := hb.component
  rcases hu with rfl | rfl
  exacts [hh.notMem_upper_of_isSaddle hτ hm, hh.neg.notMem_upper_of_isSaddle hτ.neg hm]

/-- The frontier of an end side is connected, at the level of its saddle, which it holds. -/
lemma exists_frontier (hA : IsEndSide h C A) (hh : IsSimpleHeight h C) :
    ∃ σ, IsSaddle h σ ∧ σ ∈ frontier A ∧ IsPreconnected (frontier A) ∧
      ∀ x ∈ frontier A, h x = h σ := by
  obtain ⟨u, σ, hu, hb, m, hm⟩ := hA
  have hus := hh.of_eq_or_eq_neg hu
  rw [← hus.behind_eq hb hm]
  exact ⟨σ, ⟨u, A, hu, hb⟩, hb.mem_frontier_behind hus.continuous,
    hb.isPreconnected_frontier_behind hus.continuous,
    fun x hx => height_eq hu (hb.eq_of_mem_frontier hus.continuous hx)⟩

/-- End sides that meet are equal. -/
theorem eq_of_inter_nonempty (hA : IsEndSide h C A) (hB : IsEndSide h C B)
    (hh : IsSimpleHeight h C) (hne : (A ∩ B).Nonempty) : A = B := by
  obtain ⟨σ, hσ, hσA, hAc, hAl⟩ := hA.exists_frontier hh
  obtain ⟨τ, hτ, hτB, hBc, hBl⟩ := hB.exists_frontier hh
  by_cases hl : h σ = h τ
  swap
  · have key : ∀ {A B : Set Sphere2} {σ τ : Sphere2}, IsEndSide h C A → IsEndSide h C B →
        (A ∩ B).Nonempty → IsSaddle h τ → τ ∈ frontier B → IsPreconnected (frontier B) →
        (∀ x ∈ frontier A, h x = h σ) → (∀ x ∈ frontier B, h x = h τ) → h σ ≠ h τ → A ⊆ B := by
      intro A B σ τ hA hB hne hτ hτB hBc hAl hBl hl
      refine subset_of_disjoint_frontier hA.isPreconnected (hB.isOpen hh)
        (disjoint_left.2 fun x hx hxB => hA.notMem_of_isSaddle hh hτ ?_) hne
      exact subset_of_disjoint_frontier hBc (hA.isOpen hh)
        (disjoint_left.2 fun z hz hz' => hl ((hAl z hz').symm.trans (hBl z hz))) ⟨x, hxB, hx⟩ hτB
    exact (key hA hB hne hτ hτB hBc hAl hBl hl).antisymm
      (key hB hA (by rwa [inter_comm]) hσ hσA hAc hBl hAl (Ne.symm hl))
  obtain ⟨u, σ', hu, hb, -⟩ := id hA
  obtain ⟨v, τ', hv, hb', -⟩ := id hB
  have hσ' : h σ' = h τ' := by
    have e₁ : h σ' = h σ := hAl σ' (by
      rw [(hA.isOpen hh).frontier_eq]; exact ⟨hb.mem_closure, hb.notMem⟩)
    have e₂ : h τ' = h τ := hBl τ' (by
      rw [(hB.isOpen hh).frontier_eq]; exact ⟨hb'.mem_closure, hb'.notMem⟩)
    rw [e₁, e₂, hl]
  obtain ⟨z, hzA, hzB⟩ := hne
  obtain ⟨a, -, rfl⟩ := hb.component
  obtain ⟨b, -, rfl⟩ := hb'.component
  have hzu := hb.lt_of_mem hzA
  have hzv := hb'.lt_of_mem hzB
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  on_goal 2 => simp only [Pi.neg_apply] at hzv; linarith
  on_goal 2 => simp only [Pi.neg_apply] at hzu; linarith
  all_goals
    rw [upper, connectedComponentIn_eq hzA, upper, connectedComponentIn_eq hzB]
    simp [hσ']

end IsEndSide

/-- The two sides in `u` at the saddle `σ` have the end sides `A₁` and `A₂` behind them. -/
structure IsCut (h : Sphere2 → ℝ) (A₁ A₂ : Set Sphere2) (σ : Sphere2) (u : Sphere2 → ℝ)
    (W W' : Set Sphere2) : Prop where
  eq_or : u = h ∨ u = -h
  left : IsBranch u σ W
  right : IsBranch u σ W'
  disjoint : Disjoint W W'
  left_subset : A₁ ⊆ behind σ W
  right_subset : A₂ ⊆ behind σ W'

namespace IsCut

variable {A₁ A₂ W W' : Set Sphere2} {σ : Sphere2}

/-- A cut with the ends exchanged. -/
lemma symm (k : IsCut h A₁ A₂ σ u W W') : IsCut h A₂ A₁ σ u W' W :=
  ⟨k.eq_or, k.right, k.left, k.disjoint.symm, k.right_subset, k.left_subset⟩

/-- A cut of the opposite height. -/
lemma neg (k : IsCut h A₁ A₂ σ u W W') : IsCut (-h) A₁ A₂ σ u W W' :=
  ⟨by rcases k.eq_or with rfl | rfl <;> simp, k.left, k.right, k.disjoint, k.left_subset,
    k.right_subset⟩

/-- The saddle of a cut. -/
lemma isSaddle (k : IsCut h A₁ A₂ σ u W W') : IsSaddle h σ := ⟨u, W, k.eq_or, k.left⟩

/-- The height of the cut is continuous. -/
lemma continuous (k : IsCut h A₁ A₂ σ u W W') (hh : Continuous h) : Continuous u := by
  rcases k.eq_or with rfl | rfl
  exacts [hh, hh.neg]

/-- What is behind the first side is open. -/
lemma isOpen_left (k : IsCut h A₁ A₂ σ u W W') (hh : Continuous h) : IsOpen (behind σ W) :=
  isOpen_behind (k.left.isOpen (k.continuous hh))

/-- The parts behind the two sides are disjoint. -/
lemma disjoint_behind (k : IsCut h A₁ A₂ σ u W W') : Disjoint (behind σ W) (behind σ W') :=
  k.left.disjoint_behind k.right k.disjoint

/-- Off what is behind the first side its closure is at the level of the saddle. -/
lemma eq_of_mem_closure (k : IsCut h A₁ A₂ σ u W W') (hh : Continuous h) {x : Sphere2}
    (hx : x ∈ closure (behind σ W)) (hn : x ∉ behind σ W) : h x = h σ :=
  height_eq k.eq_or (k.left.eq_of_mem_frontier (k.continuous hh)
    (by rw [(k.isOpen_left hh).frontier_eq]; exact ⟨hx, hn⟩))

/-- A connected set at other levels that misses the saddle does not meet the frontier behind. -/
lemma disjoint_frontier (k : IsCut h A₁ A₂ σ u W W') (hh : Continuous h) {S : Set Sphere2}
    (hS : ∀ F, IsPreconnected F → (∀ x ∈ F, h x = h σ) → (F ∩ S).Nonempty → F ⊆ S)
    (hσ : σ ∉ S) : Disjoint S (frontier (behind σ W)) :=
  disjoint_left.2 fun x hxS hxF => hσ <| hS _
    (k.left.isPreconnected_frontier_behind (k.continuous hh))
    (fun _ hy => height_eq k.eq_or (k.left.eq_of_mem_frontier (k.continuous hh) hy)) ⟨x, hxF, hxS⟩
    (k.left.mem_frontier_behind (k.continuous hh))

end IsCut

/-- A part above a level takes in whole connected level sets above that level. -/
lemma subset_upper {c e : ℝ} {x : Sphere2} {F : Set Sphere2} (hF : IsPreconnected F)
    (hl : ∀ z ∈ F, h z = e) (hne : (F ∩ upper h c x).Nonempty) : F ⊆ upper h c x := by
  obtain ⟨z, hzF, hz⟩ := hne
  rw [upper, connectedComponentIn_eq hz]
  exact hF.subset_connectedComponentIn hzF fun y hy =>
    (connectedComponentIn_subset {w | c < h w} x hz : c < h z).trans_eq
      ((hl z hzF).trans (hl y hy).symm)

namespace HasTwoEnds

variable {A A₁ A₂ V V' W W' : Set Sphere2} {σ τ y μ : Sphere2}

/-- The ends in the other order. -/
lemma symm (T : HasTwoEnds h C A₁ A₂) : HasTwoEnds h C A₂ A₁ :=
  ⟨T.simple, T.two_lt, T.right, T.left, T.disjoint.symm, fun A hA => (T.eq_or A hA).symm⟩

/-- The ends of the opposite height. -/
lemma neg (T : HasTwoEnds h C A₁ A₂) : HasTwoEnds (-h) C A₁ A₂ :=
  ⟨T.simple.neg, T.two_lt, T.left.neg, T.right.neg, T.disjoint, fun A hA =>
    T.eq_or A (neg_neg h ▸ hA.neg)⟩

/-- A side of a saddle with its twin cuts between the ends. -/
lemma exists_cut (T : HasTwoEnds h C A₁ A₂) (hu : u = h ∨ u = -h) (hb : IsBranch u σ W) :
    ∃ V V', IsCut h A₁ A₂ σ u V V' := by
  obtain ⟨W', hb', hd⟩ := hb.exists_other
  have key : ∀ {W}, IsBranch u σ W → A₁ ⊆ behind σ W ∨ A₂ ⊆ behind σ W := fun {W} hW => by
    obtain ⟨v, hv, ρ, A, m, hA, hm, hAs⟩ := (T.simple.of_eq_or_eq_neg hu).exists_leaf_behind hW
    have hv' : v = h ∨ v = -h := by rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp
    exact (T.eq_or A ⟨v, ρ, hv', hA, m, hm⟩).imp
      (fun e : A = A₁ => e ▸ hAs) fun e : A = A₂ => e ▸ hAs
  have apart : ∀ {A}, A.Nonempty → A ⊆ behind σ W → A ⊆ behind σ W' → False :=
    fun ⟨x, hx⟩ h₁ h₂ => (hb.disjoint_behind hb' hd).notMem_of_mem_left (h₁ hx) (h₂ hx)
  rcases key hb with h₁ | h₁ <;> rcases key hb' with h₂ | h₂
  exacts [(apart T.left.nonempty h₁ h₂).elim, ⟨W, W', hu, hb, hb', hd, h₁, h₂⟩,
    ⟨W', W, hu, hb', hb, hd.symm, h₂, h₁⟩, (apart T.right.nonempty h₁ h₂).elim]

/-- Behind a side with another saddle, a side of that saddle away from the first is behind. -/
lemma behind_subset (T : HasTwoEnds h C A₁ A₂) (k : IsCut h A₁ A₂ σ u W W')
    (hτ : τ ∈ behind σ W) (hv : v = h ∨ v = -h) (hb : IsBranch v τ V) (hσ : σ ∉ behind τ V) :
    behind τ V ⊆ behind σ W := by
  have hc := T.simple.continuous
  have hvc : Continuous v := (T.simple.of_eq_or_eq_neg hv).continuous
  have hne : h τ ≠ h σ := fun e => notMem_behind k.left.notMem
    (T.simple.injOn ((T.simple.of_eq_or_eq_neg hv).mem_of_isBranch hb)
      (T.simple.mem_of_isSaddle k.isSaddle) e ▸ hτ)
  have hF : frontier (behind τ V) ⊆ behind σ W :=
    subset_of_disjoint_frontier (hb.isPreconnected_frontier_behind hvc) (k.isOpen_left hc)
      (disjoint_left.2 fun x hx hx' => hne <|
        (height_eq hv (hb.eq_of_mem_frontier hvc hx)).symm.trans
        (height_eq k.eq_or (k.left.eq_of_mem_frontier (k.continuous hc) hx')))
      ⟨τ, hb.mem_frontier_behind hvc, hτ⟩
  refine fun x hx => by_contra fun hxW => hσ ?_
  exact subset_of_disjoint_frontier IsBranch.isPreconnected_compl_behind
    (isOpen_behind (hb.isOpen hvc)) (disjoint_left.2 fun z hz hz' => hz (hF hz')) ⟨x, hxW, hx⟩
    (notMem_behind k.left.notMem)

/-- Every other saddle is behind one of the two sides of a cut. -/
lemma mem_behind_or (T : HasTwoEnds h C A₁ A₂) (k : IsCut h A₁ A₂ σ u W W') (hτ : IsSaddle h τ)
    (hne : τ ≠ σ) : τ ∈ behind σ W ∨ τ ∈ behind σ W' := by
  by_contra! hno
  have hc := T.simple.continuous
  obtain ⟨v, V₀, hv, hb₀⟩ := hτ
  obtain ⟨V, V', kτ⟩ := T.exists_cut hv hb₀
  have hl : h τ ≠ h σ := fun e => hne (T.simple.injOn (T.simple.mem_of_isSaddle kτ.isSaddle)
    (T.simple.mem_of_isSaddle k.isSaddle) e)
  have key : ∀ {A A' W W' V V' : Set Sphere2}, A.Nonempty → IsCut h A A' σ u W W' →
      IsCut h A A' τ v V V' → τ ∉ behind σ W → σ ∉ behind τ V → False := by
    intro A A' W W' V V' ⟨a, ha⟩ k kτ hτW hσV
    have hout : frontier (behind τ V) ⊆ (closure (behind σ W))ᶜ := by
      refine subset_of_disjoint_frontier (kτ.left.isPreconnected_frontier_behind
        (kτ.continuous hc)) isClosed_closure.isOpen_compl (disjoint_left.2 fun x hx hx' => ?_)
        ⟨τ, kτ.left.mem_frontier_behind (kτ.continuous hc), fun hτcl =>
          hl (k.eq_of_mem_closure hc hτcl hτW)⟩
      rw [frontier_compl] at hx'
      exact hl ((height_eq kτ.eq_or (kτ.left.eq_of_mem_frontier (kτ.continuous hc) hx)).symm.trans
        (height_eq k.eq_or (k.left.eq_of_mem_frontier (k.continuous hc)
          (frontier_closure_subset hx'))))
    exact hσV (subset_of_disjoint_frontier k.left.isPreconnected_behind.closure
      (kτ.isOpen_left hc) (disjoint_left.2 fun z hz hz' => hout hz' hz)
      ⟨a, subset_closure (k.left_subset ha), kτ.left_subset ha⟩
      (closure_mono subset_behind k.left.mem_closure))
  by_cases hσV : σ ∈ behind τ V
  · exact key T.right.nonempty k.symm kτ.symm hno.2 (kτ.disjoint_behind.notMem_of_mem_left hσV)
  · exact key T.left.nonempty k kτ hno.1 hσV

/-- Saddles are ordered by what is behind their first sides. -/
lemma flip (T : HasTwoEnds h C A₁ A₂) (k : IsCut h A₁ A₂ σ u W W')
    (k' : IsCut h A₁ A₂ τ v V V') (hτ : τ ∈ behind σ W) :
    behind τ V ⊆ behind σ W ∧ σ ∈ behind τ V' := by
  have hne : σ ≠ τ := fun e => notMem_behind k.left.notMem (e ▸ hτ)
  have hσV : σ ∉ behind τ V := fun hσ => by
    obtain ⟨x, hx⟩ := T.right.nonempty
    exact k.disjoint_behind.notMem_of_mem_left (T.behind_subset k hτ k'.eq_or k'.right
      (k'.disjoint_behind.notMem_of_mem_left hσ) (k'.right_subset hx)) (k.right_subset hx)
  exact ⟨T.behind_subset k hτ k'.eq_or k'.left hσV,
    (T.mem_behind_or k' k.isSaddle hne).resolve_left hσV⟩

/-- A side above a saddle with sides below holds one extremum and its closure no end. -/
theorem exists_cap (T : HasTwoEnds h C A₁ A₂) (hb : IsBranch (-h) σ V) (hy : h σ < h y)
    (hσ : σ ∈ closure (upper h (h σ) y)) :
    ∃ m, C ∩ upper h (h σ) y = {m} ∧ Disjoint (A₁ ∪ A₂) (closure (upper h (h σ) y)) := by
  have hc := T.simple.continuous
  set U := upper h (h σ) y
  obtain ⟨W, W', k⟩ := T.exists_cut (.inr rfl) hb
  have hd : ∀ {W}, IsBranch (-h) σ W → Disjoint W U := fun {W} hW =>
    disjoint_left.2 fun x hx hxU => by
      have h1 : -h σ < -h x := hW.lt_of_mem hx
      have h2 : h σ < h x := connectedComponentIn_subset {w | h σ < h w} y hxU
      linarith
  have hU : IsPreconnected U := isPreconnected_connectedComponentIn
  have hX := k.left.closure_subset_compl_behind hc.neg hU hσ (hd k.left)
  have hX' := k.right.closure_subset_compl_behind hc.neg hU hσ (hd k.right)
  have hns : ∀ q, IsSaddle h q → q ∉ U := fun q hq hqU => by
    have hne : q ≠ σ := fun e => (show h σ < h q from
      connectedComponentIn_subset {w | h σ < h w} y hqU).ne (by rw [e])
    exact (T.mem_behind_or k hq hne).elim (hX (subset_closure hqU)) (hX' (subset_closure hqU))
  have hmax : ∀ x ∈ C ∩ U, x ∉ closure {z | h x < h z} := fun x ⟨hxC, hxU⟩ hxa => by
    by_cases hxb : x ∈ closure {z | h z < h x}
    · rcases T.simple.twin x hxC hxa hxb with ⟨W₁, h₁⟩ | ⟨W₁, h₁⟩
      exacts [hns x ⟨h, W₁, .inl rfl, h₁⟩ hxU, hns x ⟨-h, W₁, .inr rfl, h₁⟩ hxU]
    obtain ⟨q, hq, hqx, hqcl, hone⟩ := T.simple.neg.exists_side_of_maximum T.two_lt hxC
      (show x ∉ closure {z | (-h) x < (-h) z} by simpa using hxb)
    have hqσ : h σ < h q := (connectedComponentIn_subset {w | h σ < h w} y hxU : h σ < h x).trans
      (neg_lt_neg_iff.1 hqx)
    have hσL : σ ∉ upper (-h) ((-h) q) x :=
      T.simple.neg.notMem_upper_of_isSaddle k.neg.isSaddle hone
    have out : ∀ {A A' W W'}, IsCut h A A' σ (-h) W W' → closure U ⊆ (behind σ W)ᶜ →
        q ∉ behind σ W := fun {A A' W W'} k hX hqW => by
      obtain ⟨z, hzW, hzL⟩ := mem_closure_iff.1 hqcl _ (k.isOpen_left hc) hqW
      refine hX (subset_closure hxU) (subset_of_disjoint_frontier
        isPreconnected_connectedComponentIn (k.isOpen_left hc) (k.disjoint_frontier hc
          (fun F hF hl hne => subset_upper hF (e := -h σ) (fun w hw => congrArg Neg.neg (hl w hw))
            hne) hσL) ⟨z, hzL, hzW⟩ ?_)
      exact mem_connectedComponentIn hqx
    exact (T.mem_behind_or k (neg_neg h ▸ hq.neg) fun e => hqσ.ne (by rw [e])).elim (out k hX)
      (out k.symm hX')
  obtain ⟨m, hm, -⟩ := T.simple.exists_critical_mem hy
  refine ⟨m, subset_antisymm (fun x hx => by_contra fun hne => ?_) (singleton_subset_iff.2 hm),
    disjoint_union_left.2 ⟨disjoint_left.2 fun x hx hxU => hX hxU (k.left_subset hx),
      disjoint_left.2 fun x hx hxU => hX' hxU (k.right_subset hx)⟩⟩
  have hmx : x ∈ upper h (h σ) m := by
    rw [upper, ← connectedComponentIn_eq hm.2]
    exact hx.2
  obtain ⟨τ, hτ, W₁, h₁⟩ := T.simple.exists_branch_of_two_maxima hm.1 hx.1 (Ne.symm hne) hmx
    (hmax m hm) (hmax x hx)
  rw [upper, ← connectedComponentIn_eq hm.2] at hτ
  exact hns τ ⟨h, W₁, .inl rfl, h₁⟩ hτ

/-- A band leaves a saddle with sides above. -/
theorem exists_branch_lower (T : HasTwoEnds h C A₁ A₂) (hA : IsBand h C σ τ A) :
    ∃ W, IsBranch h σ W := by
  obtain ⟨y, hyA, hAy⟩ := hA.component
  obtain ⟨u, W, rfl | rfl, hb⟩ := id hA.lower
  · exact ⟨W, hb⟩
  have hy : h σ < h y ∧ h y < h τ :=
    (connectedComponentIn_subset {x | h σ < h x ∧ h x < h τ} y (hAy ▸ hyA))
  have hsub : A ⊆ upper h (h σ) y := hAy ▸ connectedComponentIn_mono y fun x hx => hx.1
  obtain ⟨m, hm, -⟩ := T.exists_cap hb hy.1 (closure_mono hsub hA.mem_lower)
  exact absurd (mem_upper_of_mem_closure T.simple.continuous (closure_mono hsub hA.mem_upper)
    (hy.1.trans hy.2)) (T.simple.notMem_upper_of_isSaddle hA.upper hm)

/-- The band of the opposite height. -/
lemma _root_.Canon.Sphere2.IsBand.neg (hA : IsBand h C σ τ A) : IsBand (-h) C τ σ A := by
  obtain ⟨hl, hu, ⟨y, hy, hA'⟩, hc, hml, hmu⟩ := hA
  refine ⟨hu.neg, hl.neg, ⟨y, hy, ?_⟩, hc, hmu, hml⟩
  rw [hA']
  congr 1
  ext x
  simp [and_comm]

/-- A band ends below a cap whose closure meets no end. -/
theorem exists_cap_upper (T : HasTwoEnds h C A₁ A₂) (hA : IsBand h C σ τ A) :
    ∃ m, h τ < h m ∧ τ ∈ closure (upper h (h τ) m) ∧ C ∩ upper h (h τ) m = {m} ∧
      Disjoint (A₁ ∪ A₂) (closure (upper h (h τ) m)) := by
  obtain ⟨W, hb⟩ := T.neg.exists_branch_lower hA.neg
  have hcl := T.simple.mem_closure_gt_of_isSaddle hA.upper
  obtain ⟨N, hN, -, hside⟩ := T.simple.above.nhds τ hcl
  obtain ⟨y, hyN, hy⟩ := mem_closure_iff_nhds.1 hcl N hN
  obtain ⟨m, hm, hd⟩ := T.exists_cap hb hy (hside y hyN hy)
  have hmU : m ∈ upper h (h τ) y := ((Set.ext_iff.1 hm m).2 rfl).2
  have e : upper h (h τ) m = upper h (h τ) y := (connectedComponentIn_eq hmU).symm
  exact ⟨m, connectedComponentIn_subset {w | h τ < h w} y hmU, e ▸ hside y hyN hy, e ▸ hm, e ▸ hd⟩

/-- A band's closure holds no point of an end off the levels of its saddles. -/
theorem notMem_closure_band (T : HasTwoEnds h C A₁ A₂) (hA : IsBand h C σ τ A) {p : Sphere2}
    (hp : p ∈ A₁ ∪ A₂) (hpσ : h p ≠ h σ) (hpτ : h p ≠ h τ) : p ∉ closure A := fun hpA => by
  have hc := T.simple.continuous
  obtain ⟨E, hE, hpE⟩ : ∃ E, IsEndSide h C E ∧ p ∈ E :=
    hp.elim (fun h' => ⟨_, T.left, h'⟩) fun h' => ⟨_, T.right, h'⟩
  obtain ⟨y, hy, hAy⟩ := hA.component
  set G := {x | h σ < h x ∧ h x < h τ}
  have hG : IsOpen G := (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  have hle : h σ ≤ h p ∧ h p ≤ h τ :=
    closure_minimal (s := A) (t := {x | h σ ≤ h x} ∩ {x | h x ≤ h τ})
      (fun x hx => ⟨(connectedComponentIn_subset G y (hAy ▸ hx)).1.le,
      (connectedComponentIn_subset G y (hAy ▸ hx)).2.le⟩)
      ((isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)) hpA
  have hpA' : p ∈ A := hAy ▸ closure_connectedComponentIn_inter_subset_of_isOpen hG y
    ⟨hAy ▸ hpA, hle.1.lt_of_ne hpσ.symm, hle.2.lt_of_ne hpτ⟩
  obtain ⟨ρ, hρ, hρE, hEc, hEl⟩ := hE.exists_frontier T.simple
  by_cases hd : Disjoint A (frontier E)
  · have hsub : A ⊆ E := subset_of_disjoint_frontier
      (hAy ▸ isPreconnected_connectedComponentIn) (hE.isOpen T.simple) hd ⟨p, hpA', hpE⟩
    have lev : ∀ {z}, IsSaddle h z → z ∈ closure A → h z = h ρ := fun {z} hz hzA => hEl z (by
      rw [(hE.isOpen T.simple).frontier_eq]
      exact ⟨closure_mono hsub hzA, hE.notMem_of_isSaddle T.simple hz⟩)
    exact ((hle.1.lt_of_ne hpσ.symm).trans (hle.2.lt_of_ne hpτ)).ne
      ((lev hA.lower hA.mem_lower).trans (lev hA.upper hA.mem_upper).symm)
  · obtain ⟨z, hzA, hzE⟩ := not_disjoint_iff.1 hd
    refine hA.critical.notMem_of_mem_left (T.simple.mem_of_isSaddle hρ) ?_
    rw [hAy, connectedComponentIn_eq (hAy ▸ hzA : z ∈ connectedComponentIn G y)]
    refine hEc.subset_connectedComponentIn hzE (fun x hx => ?_) hρE
    have hz : z ∈ G := connectedComponentIn_subset G y (hAy ▸ hzA)
    show h σ < h x ∧ h x < h τ
    rw [hEl x hx, ← hEl z hzE]
    exact hz

/-- A part above a saddle with one critical point that reaches behind its first side is the first
end. -/
lemma upper_eq_left (T : HasTwoEnds h C A₁ A₂) (k : IsCut h A₁ A₂ σ u W W') (hy : h σ < h μ)
    (hσ : σ ∈ closure (upper h (h σ) μ)) (hone : C ∩ upper h (h σ) μ = {μ})
    (hμ : μ ∈ behind σ W) : upper h (h σ) μ = A₁ := by
  set U := upper h (h σ) μ
  have hU : IsPreconnected U := isPreconnected_connectedComponentIn
  rcases k.eq_or with rfl | rfl
  · obtain ⟨V, hV, hd⟩ : ∃ V, IsBranch u σ V ∧ V ≠ U := by
      by_cases e : W = U
      exacts [⟨W', k.right, fun e' => k.disjoint.ne (k.left.nonempty.ne_empty) (e.trans e'.symm)⟩,
        ⟨W, k.left, e⟩]
    obtain ⟨w, hw, rfl⟩ := hV.component
    have hwU : w ∉ U := fun hw' => hd (connectedComponentIn_eq hw').symm
    have hb : IsBranch u σ U := ⟨⟨μ, hy, rfl⟩, hσ, w, hwU, hw, hV.mem_closure⟩
    refine (T.eq_or U ⟨u, σ, .inl rfl, hb, μ, hone⟩).resolve_right fun e => ?_
    exact k.disjoint_behind.notMem_of_mem_left hμ
      (k.right_subset (e ▸ mem_connectedComponentIn hy))
  · refine absurd hμ (k.left.closure_subset_compl_behind T.simple.neg.continuous hU hσ
      (disjoint_left.2 fun x hx hxU => ?_) (subset_closure (mem_connectedComponentIn hy)))
    have h1 : -h σ < -h x := k.left.lt_of_mem hx
    have h2 : h σ < h x := connectedComponentIn_subset {w | h σ < h w} μ hxU
    linarith

/-- Between two saddles with no saddle between them there is no local maximum. -/
lemma notMem_between (T : HasTwoEnds h C A₁ A₂) (k : IsCut h A₁ A₂ σ u W W')
    (k' : IsCut h A₁ A₂ τ v V V') (hτ : τ ∈ behind σ W)
    (hno : ∀ q, IsSaddle h q → q ∉ behind σ W ∩ behind τ V') (hμ : μ ∈ C)
    (hmax : μ ∉ closure {z | h μ < h z}) : μ ∉ behind σ W ∩ behind τ V' := fun hμM => by
  have hc := T.simple.continuous
  obtain ⟨q, hq, hqμ, hqcl, hone⟩ := T.simple.exists_side_of_maximum T.two_lt hμ hmax
  set U := upper h (h q) μ
  have hμU : μ ∈ U := mem_connectedComponentIn hqμ
  have sub : ∀ {A A' : Set Sphere2} {ρ : Sphere2} {u W W'}, IsCut h A A' ρ u W W' →
      μ ∈ behind ρ W → U ⊆ behind ρ W := fun {A A' ρ u W W'} k hμ =>
    subset_of_disjoint_frontier isPreconnected_connectedComponentIn (k.isOpen_left hc)
      (k.disjoint_frontier hc (fun F hF hl hne => subset_upper hF hl hne)
        (T.simple.notMem_upper_of_isSaddle k.isSaddle hone)) ⟨μ, hμU, hμ⟩
  have hqW : q ∈ closure (behind σ W) := closure_mono (sub k hμM.1) hqcl
  have hqV : q ∈ closure (behind τ V') := closure_mono (sub k'.symm hμM.2) hqcl
  have hend : ∀ {ρ}, IsSaddle h ρ → h q = h ρ → q = ρ := fun {ρ} hρ e =>
    T.simple.injOn (T.simple.mem_of_isSaddle hq) (T.simple.mem_of_isSaddle hρ) e
  by_cases h₁ : q ∈ behind σ W
  · have h₂ : q ∉ behind τ V' := fun h' => hno q hq ⟨h₁, h'⟩
    obtain rfl := hend k'.isSaddle (k'.symm.eq_of_mem_closure hc hqV h₂)
    have e := T.symm.upper_eq_left k'.symm hqμ hqcl hone hμM.2
    exact k.disjoint_behind.notMem_of_mem_left hμM.1 (k.right_subset (e ▸ hμU))
  · obtain rfl := hend k.isSaddle (k.eq_of_mem_closure hc hqW h₁)
    have e := T.upper_eq_left k hqμ hqcl hone hμM.1
    exact k'.disjoint_behind.notMem_of_mem_left (k'.left_subset (e ▸ hμU)) hμM.2

/-- Two saddles with none between them are the ends of a band. -/
lemma exists_isBand_of_consecutive (T : HasTwoEnds h C A₁ A₂) (k : IsCut h A₁ A₂ σ u W W')
    (k' : IsCut h A₁ A₂ τ v V V') (hτ : τ ∈ behind σ W)
    (hno : ∀ q, IsSaddle h q → q ∉ behind σ W ∩ behind τ V') :
    (∃ A, IsBand h C σ τ A) ∨ ∃ A, IsBand h C τ σ A := by
  wlog hlt : h σ < h τ generalizing σ τ u v W W' V V' A₁ A₂
  · have hne : σ ≠ τ := fun e => notMem_behind k.left.notMem (e ▸ hτ)
    refine (this T.symm k'.symm k.symm (T.flip k k' hτ).2 (fun q hq => by
      rw [inter_comm]; exact hno q hq) ((not_lt.1 hlt).lt_of_ne fun e => hne
        (T.simple.injOn (T.simple.mem_of_isSaddle k.isSaddle)
          (T.simple.mem_of_isSaddle k'.isSaddle) e.symm))).symm
  left
  have hc := T.simple.continuous
  set M := behind σ W ∩ behind τ V'
  have hM : IsOpen M := (k.isOpen_left hc).inter (k'.symm.isOpen_left hc)
  obtain ⟨hsub, hσV⟩ := T.flip k k' hτ
  have hτF : frontier (behind τ V') ⊆ behind σ W :=
    subset_of_disjoint_frontier (k'.right.isPreconnected_frontier_behind (k'.continuous hc))
      (k.isOpen_left hc) (disjoint_left.2 fun x hx hx' => hlt.ne <|
        (height_eq k.eq_or (k.left.eq_of_mem_frontier (k.continuous hc) hx')).symm.trans
          (height_eq k'.eq_or (k'.right.eq_of_mem_frontier (k'.continuous hc) hx)))
      ⟨τ, k'.right.mem_frontier_behind (k'.continuous hc), hτ⟩
  have hcov : behind σ W ∪ behind τ V' = univ := eq_univ_of_forall fun x => or_iff_not_imp_left.2
    fun hx => subset_of_disjoint_frontier IsBranch.isPreconnected_compl_behind
      (k'.symm.isOpen_left hc) (disjoint_left.2 fun z hz hz' => hz (hτF hz'))
      ⟨σ, notMem_behind k.left.notMem, hσV⟩ hx
  have hMc : IsPreconnected M := isPreconnected_inter_of_isOpen (k.isOpen_left hc)
    (k'.symm.isOpen_left hc) k.left.isPreconnected_behind k'.right.isPreconnected_behind hcov
  have hcrit : Disjoint C M := disjoint_left.2 fun x hxC hxM => by
    by_cases ha : x ∈ closure {z | h x < h z}
    · by_cases hb : x ∈ closure {z | h z < h x}
      · rcases T.simple.twin x hxC ha hb with ⟨W₁, h₁⟩ | ⟨W₁, h₁⟩
        exacts [hno x ⟨h, W₁, .inl rfl, h₁⟩ hxM, hno x ⟨-h, W₁, .inr rfl, h₁⟩ hxM]
      · exact T.neg.notMem_between k.neg k'.neg hτ (fun q hq => hno q (neg_neg h ▸ hq.neg)) hxC
          (show x ∉ closure {z | (-h) x < (-h) z} by simpa using hb) hxM
    · exact T.notMem_between k k' hτ hno hxC ha hxM
  have hbd : ∀ x ∈ closure M, x ∉ M → h x = h σ ∨ h x = h τ := fun x hx hn => by
    obtain ⟨h₁, h₂⟩ := closure_inter_subset_inter_closure _ _ hx
    exact (not_and_or.1 hn).imp (k.eq_of_mem_closure hc h₁) (k'.symm.eq_of_mem_closure hc h₂)
  have hband : M ⊆ {x | h σ < h x ∧ h x < h τ} := fun x hx => by
    refine ⟨?_, T.simple.lt_of_disjoint hM hcrit
      (fun z hz hn => (hbd z hz hn).elim (fun e => e.trans_le hlt.le) le_of_eq) hx⟩
    have := T.simple.neg.lt_of_disjoint (c := -h σ) hM hcrit (fun z hz hn => by
      show -h z ≤ -h σ
      rcases hbd z hz hn with e | e <;> linarith) hx
    exact neg_lt_neg_iff.1 this
  obtain ⟨y, hyV, hyW⟩ := mem_closure_iff.1 (k.left.mem_frontier_behind (k.continuous hc)).1 _
    (k'.symm.isOpen_left hc) hσV
  have hy : y ∈ M := ⟨hyW, hyV⟩
  refine ⟨M, k.isSaddle, k'.isSaddle, ⟨y, hy, ?_⟩, hcrit, ?_, ?_⟩
  · refine (hMc.subset_connectedComponentIn hy hband).antisymm (subset_inter ?_ ?_)
    · refine subset_of_disjoint_frontier isPreconnected_connectedComponentIn (k.isOpen_left hc)
        (disjoint_left.2 fun x hx hx' => ?_) ⟨y, mem_connectedComponentIn (hband hy), hy.1⟩
      exact (connectedComponentIn_subset {w | h σ < h w ∧ h w < h τ} y hx).1.ne
        (height_eq k.eq_or (k.left.eq_of_mem_frontier (k.continuous hc) hx')).symm
    · refine subset_of_disjoint_frontier isPreconnected_connectedComponentIn
        (k'.symm.isOpen_left hc) (disjoint_left.2 fun x hx hx' => ?_)
        ⟨y, mem_connectedComponentIn (hband hy), hy.2⟩
      exact (connectedComponentIn_subset {w | h σ < h w ∧ h w < h τ} y hx).2.ne
        (height_eq k'.eq_or (k'.right.eq_of_mem_frontier (k'.continuous hc) hx'))
  · rw [show M = behind τ V' ∩ behind σ W from inter_comm _ _]
    exact (k'.symm.isOpen_left hc).inter_closure
      ⟨hσV, (k.left.mem_frontier_behind (k.continuous hc)).1⟩
  · exact (k.isOpen_left hc).inter_closure
      ⟨hτ, (k'.right.mem_frontier_behind (k'.continuous hc)).1⟩

/-- Any two saddles are linked by bands. -/
theorem linked (T : HasTwoEnds h C A₁ A₂) (hσ : IsSaddle h σ) (hτ : IsSaddle h τ) :
    Relation.EqvGen (fun a b => ∃ A, IsBand h C a b A) σ τ := by
  have cut : ∀ ρ, IsSaddle h ρ → ∃ u W W', IsCut h A₁ A₂ ρ u W W' := fun ρ ⟨u, W, hu, hb⟩ => by
    obtain ⟨V, V', k⟩ := T.exists_cut hu hb
    exact ⟨u, V, V', k⟩
  choose! fu fW fW' hcut using cut
  suffices key : ∀ n σ τ, IsSaddle h σ → IsSaddle h τ → τ ∈ behind σ (fW σ) →
      (C ∩ (behind σ (fW σ) ∩ behind τ (fW' τ))).ncard = n →
      Relation.EqvGen (fun a b => ∃ A, IsBand h C a b A) σ τ by
    rcases eq_or_ne τ σ with rfl | hne
    · exact .refl _
    rcases T.mem_behind_or (hcut σ hσ) hτ hne with h₁ | h₁
    · exact key _ σ τ hσ hτ h₁ rfl
    · exact .symm _ _ (key _ τ σ hτ hσ (T.symm.flip (hcut σ hσ).symm (hcut τ hτ).symm h₁).2 rfl)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih => ?_
  intro σ τ hσ hτ hτW hn
  subst hn
  by_cases hmid : ∃ q, IsSaddle h q ∧ q ∈ behind σ (fW σ) ∩ behind τ (fW' τ)
  · obtain ⟨q, hq, hqσ, hqτ⟩ := hmid
    have kq := hcut q hq
    obtain ⟨hsub, -⟩ := T.flip (hcut σ hσ) kq hqσ
    obtain ⟨hsub', hτq⟩ := T.symm.flip (hcut τ hτ).symm kq.symm hqτ
    have hqC := T.simple.mem_of_isSaddle hq
    have hfin := T.simple.finite.inter_of_left (behind σ (fW σ) ∩ behind τ (fW' τ))
    refine .trans _ q _ (ih _ (ncard_lt_ncard ⟨inter_subset_inter_right C
      (inter_subset_inter_right _ hsub'), fun h' => ?_⟩ hfin) σ q hσ hq hqσ rfl)
      (ih _ (ncard_lt_ncard ⟨inter_subset_inter_right C (inter_subset_inter_left _ hsub),
        fun h' => ?_⟩ hfin) q τ hq hτ hτq rfl)
    · exact notMem_behind kq.right.notMem (h' ⟨hqC, hqσ, hqτ⟩).2.2
    · exact notMem_behind kq.left.notMem (h' ⟨hqC, hqσ, hqτ⟩).2.1
  · push Not at hmid
    rcases T.exists_isBand_of_consecutive (hcut σ hσ) (hcut τ hτ) hτW hmid with hA | hA
    exacts [.rel _ _ hA, .symm _ _ (.rel _ _ hA)]

end HasTwoEnds

/-- If each end side holds one of at most two given points in its closure, none of them at a
critical level, there are exactly two end sides, and the points are in them. -/
theorem IsSimpleHeight.exists_hasTwoEnds (hh : IsSimpleHeight h C) (hC : 2 < C.ncard)
    {P : Set Sphere2} (hP : P.encard ≤ 2) (hreg : ∀ p ∈ P, ∀ x ∈ C, h p ≠ h x)
    (hends : ∀ A, IsEndSide h C A → ¬ Disjoint P (closure A)) :
    ∃ A₁ A₂, HasTwoEnds h C A₁ A₂ ∧ P ⊆ A₁ ∪ A₂ := by
  have key : ∀ A, IsEndSide h C A → ∃ p ∈ P, p ∈ A := fun A hA => by
    obtain ⟨p, hpP, hp⟩ := not_disjoint_iff.1 (hends A hA)
    obtain ⟨σ, hσ, -, -, hl⟩ := hA.exists_frontier hh
    refine ⟨p, hpP, by_contra fun hn => hreg p hpP σ (hh.mem_of_isSaddle hσ) (hl p ?_)⟩
    rw [(hA.isOpen hh).frontier_eq]
    exact ⟨hp, hn⟩
  obtain ⟨u, u', hu, hu', σ, σ', A, A', m, m', hA, hA', hm, hm', hd⟩ := hh.exists_two_leaves hC
  have hE : IsEndSide h C A := ⟨u, σ, hu, hA, m, hm⟩
  have hE' : IsEndSide h C A' := ⟨u', σ', hu', hA', m', hm'⟩
  obtain ⟨p, hp, hpA⟩ := key A hE
  obtain ⟨p', hp', hpA'⟩ := key A' hE'
  have hne : p ≠ p' := fun e => hd.notMem_of_mem_left hpA (e ▸ hpA')
  have hPe : ({p, p'} : Set Sphere2) = P := by
    refine ((finite_of_encard_le_coe hP).subset (pair_subset hp hp')).eq_of_subset_of_encard_le
      (pair_subset hp hp') ?_
    rwa [encard_pair hne]
  refine ⟨A, A', ⟨hh, hC, hE, hE', hd, fun B hB => ?_⟩, ?_⟩
  · obtain ⟨q, hq, hqB⟩ := key B hB
    rcases hPe.symm ▸ hq with rfl | rfl
    exacts [.inl (hB.eq_of_inter_nonempty hE hh ⟨q, hqB, hpA⟩),
      .inr (hB.eq_of_inter_nonempty hE' hh ⟨q, hqB, hpA'⟩)]
  · rw [← hPe]
    exact pair_subset (.inl hpA) (.inr hpA')

end Sphere2

end Canon
