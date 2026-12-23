import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PairingLoops
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.DiscClosure
import Canon.Other.Proofs.Lemmas.Skein.LinkComponents

/-!
# The components of a closure

A closure of the part of a link over a disc by an inverted one has one component for each loop
of either part and one for each loop made up of the two pairings of the feet.
-/

noncomputable section

open Set Filter Function Bundle Topology Relation
open scoped Manifold ContDiff

namespace Canon

open Skein

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

namespace FibreWindow.IsSpokedFamily

variable {Θ : Set (ℝ × ℝ)} {S : Set (TangentBundle (𝓡 3) E3)} {α β : Type}
  {P : α ⊕ β → ℝ → TangentBundle (𝓡 3) E3} {len : α ⊕ β → ℝ} {θ : α × Bool → ℝ × ℝ}

/-- The points of a path. -/
def pathPoints (P : α ⊕ β → ℝ → TangentBundle (𝓡 3) E3) (len : α ⊕ β → ℝ) (k : α ⊕ β) : Set E3 :=
  (fun t => (P k t).proj) '' Icc 0 (len k)

variable (hP : IsSpokedFamily S Θ P len θ)
include hP

/-- The points of a path are compact. -/
lemma isCompact_pathPoints (k : α ⊕ β) : IsCompact (pathPoints P len k) :=
  isCompact_Icc.image_of_continuousOn fun t ht =>
    (((Bundle.contMDiff_proj (IB := 𝓡 3) (n := ∞) (TangentSpace (𝓡 3) : E3 → Type _))
      _).continuousAt.comp ((hP.isBandPath k).band t ht).smooth.continuousAt).continuousWithinAt

/-- The points of a path are connected. -/
lemma isPreconnected_pathPoints (k : α ⊕ β) : IsPreconnected (pathPoints P len k) :=
  isPreconnected_Icc.image _ fun t ht =>
    (((Bundle.contMDiff_proj (IB := 𝓡 3) (n := ∞) (TangentSpace (𝓡 3) : E3 → Type _))
      _).continuousAt.comp ((hP.isBandPath k).band t ht).smooth.continuousAt).continuousWithinAt

/-- The foot of each spoke is a point of its path. -/
lemma foot_mem_pathPoints (e : α × Bool) : (spokePoint (θ e) 0).proj ∈
    pathPoints P len (.inl e.1) := by
  have h : leavingPath P len (.inl e.1, e.2) 0 = spokePoint (θ e) 0 := by
    simpa using (hP.germ e).self_of_nhds
  obtain ⟨a, b⟩ := e
  have hlen := (hP.isBandPath (.inl a)).pos.le
  cases b
  · exact ⟨0, ⟨le_rfl, hlen⟩, congrArg TotalSpace.proj h⟩
  · exact ⟨len (.inl a), ⟨hlen, le_rfl⟩, by simpa using congrArg TotalSpace.proj h⟩

/-- A point of an arc on the unit cylinder is one of its feet. -/
lemma eq_foot_of_mem_pathPoints {k : α ⊕ β} {q : E3}
    (hq : q ∈ pathPoints P len k) (h1 : axisDistSq q = 1) :
    ∃ a b, k = .inl a ∧ q = (spokePoint (θ (a, b)) 0).proj := by
  obtain ⟨t, ht, rfl⟩ := hq
  obtain ⟨b, hb⟩ : ∃ b, leavingPath P len (k, b) 0 = P k t := by
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · exact ⟨false, rfl⟩
    rcases eq_or_lt_of_le ht.2 with rfl | h2
    · exact ⟨true, by simp⟩
    exact absurd h1 (hP.lt_one k t ⟨h0, h2⟩).ne
  rcases hP.end_point k b with ⟨a, hk, e⟩ | ⟨c, -, e, h⟩
  · exact ⟨a, b, hk, congrArg TotalSpace.proj (hb.symm.trans e)⟩
  · exact absurd h1 (show axisDistSq (P k t).proj < 1 by rw [← hb, e]; exact h).ne

/-- A point off the unit cylinder lies on one path only. -/
lemma eq_of_mem_pathPoints (hθ : ∀ x ∈ Θ, x.1 ^ 2 + x.2 ^ 2 = 1) {k l : α ⊕ β} {q : E3}
    (hk : q ∈ pathPoints P len k) (hl : q ∈ pathPoints P len l) (h1 : axisDistSq q ≠ 1) :
        k = l := by
  obtain ⟨s, hs, rfl⟩ := hk
  obtain ⟨t, ht, e⟩ := hl
  have hend : ∀ j u, u = 0 ∨ u = len j → axisDistSq (P j u).proj ≠ 1 →
      ∃ c, j = .inr c ∧ (P j u).proj = (P j 0).proj := by
    intro j u hu hne
    obtain ⟨b, hb⟩ : ∃ b, leavingPath P len (j, b) 0 = P j u := by
      rcases hu with rfl | rfl
      exacts [⟨false, rfl⟩, ⟨true, by simp⟩]
    rcases hP.end_point j b with ⟨a, -, ej⟩ | ⟨c, hj, ej, -⟩
    · refine absurd ?_ hne
      rw [← hb, ej, axisDistSq_spokePoint (hθ _ (hP.ends.subset (mem_range_self _))), mul_zero,
        Real.exp_zero]
    · exact ⟨c, hj, congrArg TotalSpace.proj (hb.symm.trans ej)⟩
  rcases eq_or_lt_of_le hs.1 with rfl | h0
  · obtain ⟨c, rfl, -⟩ := hend k 0 (.inl rfl) h1
    exact (hP.loop_ends c l t ht e.symm).1.symm
  rcases eq_or_lt_of_le hs.2 with rfl | h2
  · obtain ⟨c, rfl, hc⟩ := hend k (len k) (.inr rfl) h1
    exact (hP.loop_ends c l t ht (hc.symm.trans e.symm)).1.symm
  exact (hP.inner k l s ⟨h0, h2⟩ t ht e.symm).1

end FibreWindow.IsSpokedFamily

open FibreWindow in
/-- A closure has a component for each loop of the two parts and for each loop of the pairings of
the feet. -/
theorem numComponents_closure {Θ : Set (ℝ × ℝ)} {S S' : Set (TangentBundle (𝓡 3) E3)}
    {α β α' β' : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    {P : α ⊕ β → ℝ → TangentBundle (𝓡 3) E3} {len : α ⊕ β → ℝ} {θ : α × Bool → ℝ × ℝ}
    {Q : α' ⊕ β' → ℝ → TangentBundle (𝓡 3) E3} {len' : α' ⊕ β' → ℝ} {θ' : α' × Bool → ℝ × ℝ}
    {r : ℝ} {v : ℝ × ℝ} (hθ : ∀ x ∈ Θ, x.1 ^ 2 + x.2 ^ 2 = 1)
    (hP : IsSpokedFamily S Θ P len θ) (hQ : IsSpokedFamily S' Θ Q len' θ') (hv : IsAxisShift r v)
    (hpole : AvoidsPole r v S') {p q : Θ → Θ}
    (hp : ∀ x : Θ, ∀ a b, θ (a, b) = x → θ (a, !b) = p x)
    (hq : ∀ x : Θ, ∀ a b, θ' (a, b) = x → θ' (a, !b) = q x)
    {C : FramedLink (𝓡 3) E3} (hC : C.support = S ∪ outerPoint r v '' S') :
    C.numComponents = Fintype.card β + Fintype.card β' + Gluing.loops p q := by
  classical
  have hfin : Finite Θ := by rw [← hP.ends]; exact (finite_range θ).to_subtype
  choose fP hfP using fun x : Θ => hP.ends.symm.subset x.2
  choose fQ hfQ using fun x : Θ => hQ.ends.symm.subset x.2
  set s := EqvGen.setoid fun a b : Θ => p a = b ∨ q a = b
  let foot : Θ → E3 := fun x => (spokePoint x.1 0).proj
  have hfoot1 : ∀ x, axisDistSq (foot x) = 1 := fun x => by
    show axisDistSq (spokePoint x.1 0).proj = 1
    rw [axisDistSq_spokePoint (hθ _ x.2), mul_zero, Real.exp_zero]
  have hfoot_inj : Injective foot := fun x y e => Subtype.ext <| by
    simpa [foot, spokePoint, planeProj, Prod.ext_iff] using congrArg planeProj e
  -- the inverted paths
  let trQ : α' ⊕ β' → Set E3 := fun k => outerMap r v '' IsSpokedFamily.pathPoints Q len' k
  have hpoleQ : ∀ k, ∀ z ∈ IsSpokedFamily.pathPoints Q len' k,
      axisDistSq (axisShift r v z) ≠ 0 := fun k z hz => by
    obtain ⟨t, ht, rfl⟩ := hz
    exact hpole _ (hQ.mem k ht)
  have hQge : ∀ k, ∀ z ∈ IsSpokedFamily.pathPoints Q len' k, 1 ≤ axisDistSq (outerMap r v z) ∧
      (axisDistSq (outerMap r v z) = 1 → axisDistSq z = 1 ∧ outerMap r v z = z) := by
    rintro k _ ⟨t, ht, rfl⟩
    obtain ⟨h1, h2⟩ := hQ.one_le_axisDistSq_outer hθ hv hpole k ht
    refine ⟨h1, fun h => ?_⟩
    have he : axisDistSq (Q k t).proj = 1 :=
      ((hQ.axisDistSq_le_one hθ k ht).eq_or_lt).resolve_right fun hlt => (h2 hlt).ne' h
    refine ⟨he, ?_⟩
    rw [outerMap_eq_of_le hv.ne_zero (he.symm ▸ hv.sq_lt_one.le), cylinderInversion, he]
    ext i
    fin_cases i <;> simp
  have hle : ∀ k, ∀ z ∈ IsSpokedFamily.pathPoints P len k, axisDistSq z ≤ 1 := by
    rintro k _ ⟨t, ht, rfl⟩
    exact hP.axisDistSq_le_one hθ k ht
  -- the arcs at a foot
  let U : Θ → Set E3 := fun x =>
    IsSpokedFamily.pathPoints P len (.inl (fP x).1) ∪ trQ (.inl (fQ x).1)
  have hfootP : ∀ x, foot x ∈ IsSpokedFamily.pathPoints P len (.inl (fP x).1) := fun x => by
    have := hP.foot_mem_pathPoints (fP x)
    rwa [hfP] at this
  have hfix : ∀ x, outerMap r v (foot x) = foot x := fun x => by
    show outerMap r v (spokePoint x.1 0).proj = _
    rw [outerMap_eq_of_le hv.ne_zero ((hfoot1 x).symm ▸ hv.sq_lt_one.le), cylinderInversion,
      show axisDistSq (spokePoint x.1 0).proj = 1 from hfoot1 x]
    ext i
    fin_cases i <;> simp [foot]
  have hfootQ : ∀ x, foot x ∈ trQ (.inl (fQ x).1) := fun x => by
    have h := hQ.foot_mem_pathPoints (fQ x)
    rw [hfQ] at h
    exact ⟨_, h, hfix x⟩
  have hends : ∀ {x y : Θ}, foot y ∈ U x → s x y := by
    rintro x y (h | ⟨z, hz, hzy⟩)
    · obtain ⟨a, b, ha, e⟩ := hP.eq_foot_of_mem_pathPoints h (hfoot1 y)
      cases ha
      have hy : θ ((fP x).1, b) = y := (congrArg (fun z => planeProj z) e).symm |> fun h => by
        simpa [foot, spokePoint, planeProj, Prod.ext_iff] using h
      rcases Bool.eq_or_eq_not b (fP x).2 with hb | hb
      · obtain rfl : x = y := Subtype.ext (by rw [← hfP x, ← hy, hb])
        exact EqvGen.refl _
      · refine EqvGen.rel _ _ (.inl (Subtype.ext ?_))
        rw [← hp x _ _ (hfP x), ← hy, hb]
    · obtain ⟨-, hz1⟩ := hQge _ z hz
      obtain ⟨hz1, hzz⟩ := hz1 (by rw [hzy]; exact hfoot1 y)
      obtain rfl : z = foot y := hzz.symm.trans hzy
      obtain ⟨a, b, ha, e⟩ := hQ.eq_foot_of_mem_pathPoints hz (hfoot1 y)
      cases ha
      have hy : θ' ((fQ x).1, b) = y := (congrArg (fun z => planeProj z) e).symm |> fun h => by
        simpa [foot, spokePoint, planeProj, Prod.ext_iff] using h
      rcases Bool.eq_or_eq_not b (fQ x).2 with hb | hb
      · obtain rfl : x = y := Subtype.ext (by rw [← hfQ x, ← hy, hb])
        exact EqvGen.refl _
      · refine EqvGen.rel _ _ (.inr (Subtype.ext ?_))
        rw [← hq x _ _ (hfQ x), ← hy, hb]
  have hUfoot : ∀ {x : Θ} {z}, z ∈ U x → axisDistSq z = 1 → ∃ y, z = foot y := by
    rintro x z (h | ⟨w, hw, rfl⟩) h1
    · obtain ⟨a, b, -, e⟩ := hP.eq_foot_of_mem_pathPoints h h1
      exact ⟨⟨_, hP.ends.subset (mem_range_self _)⟩, e⟩
    · obtain ⟨hw1, hww⟩ := (hQge _ w hw).2 h1
      obtain ⟨a, b, -, e⟩ := hQ.eq_foot_of_mem_pathPoints hw hw1
      exact ⟨⟨_, hQ.ends.subset (mem_range_self _)⟩, hww.trans e⟩
  have hUmeet : ∀ {x y : Θ}, (U x ∩ U y).Nonempty → s x y := by
    rintro x y ⟨z, hzx, hzy⟩
    by_cases h1 : axisDistSq z = 1
    · obtain ⟨w, rfl⟩ := hUfoot hzx h1
      exact EqvGen.trans _ _ _ (hends hzx) (EqvGen.symm _ _ (hends hzy))
    rcases hzx with hx | ⟨u, hu, rfl⟩
    · rcases hzy with hy | ⟨u, hu, rfl⟩
      · have e : (fP x).1 = (fP y).1 := Sum.inl.inj (hP.eq_of_mem_pathPoints hθ hx hy h1)
        exact hends (.inl (by rw [e]; exact hfootP y))
      · exact absurd (le_antisymm (hle _ _ hx) (hQge _ _ hu).1) h1
    · rcases hzy with hy | ⟨u', hu', he⟩
      · exact absurd (le_antisymm (hle _ _ hy) (hQge _ _ hu).1) h1
      · obtain rfl := eq_of_outerMap_eq hv.injective (hpoleQ _ _ hu') (hpoleQ _ _ hu) he
        have e : (fQ x).1 = (fQ y).1 := Sum.inl.inj (hQ.eq_of_mem_pathPoints hθ hu hu' fun hu1 =>
          h1 (axisDistSq_outerMap_eq_one hv.ne_zero hv.sq_lt_one hu1))
        exact hends (.inr (by rw [e]; exact hfootQ y))
  have hcont : ∀ k, ContinuousOn (outerMap r v) (IsSpokedFamily.pathPoints Q len' k) :=
      fun k z hz =>
    (contDiffAt_outerMap (hpoleQ k z hz)).continuousAt.continuousWithinAt
  have hQc : ∀ k, IsCompact (trQ k) := fun k =>
    (hQ.isCompact_pathPoints k).image_of_continuousOn (hcont k)
  have hQp : ∀ k, IsPreconnected (trQ k) := fun k =>
    (hQ.isPreconnected_pathPoints k).image _ (hcont k)
  let Z : β ⊕ β' ⊕ Quotient s → Set E3 :=
      Sum.elim (fun c => IsSpokedFamily.pathPoints P len (.inr c))
    (Sum.elim (fun c => trQ (.inr c)) fun c => ⋃ x ∈ {x : Θ | Quotient.mk s x = c}, U x)
  have hUP : ∀ a, IsSpokedFamily.pathPoints P len (.inl a) ⊆
      U ⟨θ (a, false), hP.ends.subset (mem_range_self _)⟩ := fun a => by
    have := hP.ends_injective (hfP ⟨θ (a, false), hP.ends.subset (mem_range_self _)⟩)
    exact fun z hz => .inl (by rwa [this])
  have hUQ : ∀ a, trQ (.inl a) ⊆ U ⟨θ' (a, false), hQ.ends.subset (mem_range_self _)⟩ := fun a => by
    have := hQ.ends_injective (hfQ ⟨θ' (a, false), hQ.ends.subset (mem_range_self _)⟩)
    exact fun z hz => .inr (by rwa [this])
  rw [C.numComponents_eq_card (Z := Z) ?_ ?_ ?_ ?_ ?_]
  · rw [Nat.card_sum, Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact (add_assoc _ _ _).symm
  · rintro (c | c | c)
    · exact (hP.isCompact_pathPoints _).isClosed
    · exact (hQc _).isClosed
    · exact (Set.toFinite _).isClosed_biUnion fun x _ =>
        (hP.isCompact_pathPoints _).isClosed.union (hQc _).isClosed
  · rintro (c | c | c)
    · exact hP.isPreconnected_pathPoints _
    · exact hQp _
    · refine IsPreconnected.biUnion_of_reflTransGen
        (fun x _ => IsPreconnected.union' ⟨foot x, hfootP x, hfootQ x⟩
          (hP.isPreconnected_pathPoints _) (hQp _)) fun x hx y hy => ?_
      induction (Quotient.exact (hx.trans hy.symm) : EqvGen _ x y) generalizing c with
      | rel a b hab =>
        refine ReflTransGen.single ⟨⟨foot b, ?_, .inl (hfootP b)⟩, hx⟩
        rcases hab with rfl | rfl
        · refine .inl ?_
          have := hP.foot_mem_pathPoints ((fP a).1, !(fP a).2)
          rwa [hp a _ _ (hfP a)] at this
        · refine .inr ?_
          have := hQ.foot_mem_pathPoints ((fQ a).1, !(fQ a).2)
          rw [hq a _ _ (hfQ a)] at this
          exact ⟨_, this, hfix _⟩
      | refl a => exact ReflTransGen.refl
      | symm a b hab ih =>
        have hsym := ih _ hy hx
        clear ih hy hab
        induction hsym with
        | refl => exact ReflTransGen.refl
        | tail _ huw ih =>
          refine ReflTransGen.head ⟨inter_comm _ _ ▸ huw.1, ?_⟩ (ih huw.2)
          exact (Quotient.sound (hUmeet huw.1)).symm.trans huw.2
      | trans a b d hab hbd iha ihb =>
        have hb : Quotient.mk s b = c := (Quotient.sound hab).symm.trans hx
        exact (iha _ hx hb).trans (ihb _ hb hy)
  · rintro (c | c | c)
    · exact ⟨_, 0, ⟨le_rfl, (hP.isBandPath _).pos.le⟩, rfl⟩
    · exact ⟨_, _, ⟨0, ⟨le_rfl, (hQ.isBandPath _).pos.le⟩, rfl⟩, rfl⟩
    · induction c using Quotient.inductionOn with
      | h x => exact ⟨foot x, mem_iUnion₂.2 ⟨x, rfl, .inl (hfootP x)⟩⟩
  · have hloopP : ∀ c, ∀ z ∈ IsSpokedFamily.pathPoints P len (.inr c), axisDistSq z < 1 :=
      fun c z hz =>
      (hle _ z hz).lt_of_ne fun h1 => by
        obtain ⟨a, b, h, -⟩ := hP.eq_foot_of_mem_pathPoints hz h1
        cases h
    have hloopQ : ∀ c, ∀ z ∈ trQ (.inr c), 1 < axisDistSq z := by
      rintro c _ ⟨z, hz, rfl⟩
      refine (hQge _ z hz).1.lt_of_ne fun h1 => ?_
      obtain ⟨a, b, h, -⟩ := hQ.eq_foot_of_mem_pathPoints hz ((hQge _ z hz).2 h1.symm).1
      cases h
    have hPU : ∀ c x, Disjoint (IsSpokedFamily.pathPoints P len (.inr c)) (U x) := fun c x =>
      disjoint_left.2 fun z hz hzx => by
        rcases hzx with h | ⟨u, hu, rfl⟩
        · cases hP.eq_of_mem_pathPoints hθ hz h (hloopP c z hz).ne
        · exact (hloopP c _ hz).not_ge (hQge _ u hu).1
    have hQU : ∀ c x, Disjoint (trQ (.inr c)) (U x) := fun c x =>
      disjoint_left.2 fun z hz hzx => by
        obtain ⟨w, hw, rfl⟩ := hz
        rcases hzx with h | ⟨u, hu, he⟩
        · exact (hloopQ c _ ⟨w, hw, rfl⟩).not_ge (hle _ _ h)
        · obtain rfl := eq_of_outerMap_eq hv.injective (hpoleQ _ _ hu) (hpoleQ _ _ hw) he
          cases hQ.eq_of_mem_pathPoints hθ hw hu fun h1 => (hloopQ c _ ⟨u, hw, rfl⟩).ne'
            (axisDistSq_outerMap_eq_one hv.ne_zero hv.sq_lt_one h1)
    rintro (c | c | c) (c' | c' | c') hne <;>
      simp only [Function.onFun, Z, Sum.elim_inl, Sum.elim_inr, disjoint_iUnion_left,
        disjoint_iUnion_right]
    · exact disjoint_left.2 fun z hz hz' =>
        hne (by cases hP.eq_of_mem_pathPoints hθ hz hz' (hloopP c z hz).ne; rfl)
    · exact disjoint_left.2 fun z hz hz' => lt_asymm (hloopP c z hz) (hloopQ c' z hz')
    · exact fun x _ => hPU c x
    · exact disjoint_left.2 fun z hz hz' => lt_asymm (hloopP c' z hz') (hloopQ c z hz)
    · refine disjoint_left.2 ?_
      rintro z ⟨w, hw, rfl⟩ ⟨u, hu, he⟩
      obtain rfl := eq_of_outerMap_eq hv.injective (hpoleQ _ _ hu) (hpoleQ _ _ hw) he
      exact hne (by
        cases hQ.eq_of_mem_pathPoints hθ hw hu fun h1 => (hloopQ c _ ⟨u, hw, rfl⟩).ne'
          (axisDistSq_outerMap_eq_one hv.ne_zero hv.sq_lt_one h1)
        rfl)
    · exact fun x _ => hQU c x
    · exact fun x _ => (hPU c' x).symm
    · exact fun x _ => (hQU c' x).symm
    · refine fun x hx y hy => disjoint_left.2 fun z hz hz' => hne ?_
      have h := Quotient.sound (hUmeet ⟨z, hz, hz'⟩)
      simp only [mem_ofPred_eq] at hx hy
      rw [hx, hy] at h
      rw [h]
  · refine Subset.antisymm ?_ ?_
    · rintro q' ⟨z, hz, rfl⟩
      rcases hC.subset hz with hz | ⟨z', hz', rfl⟩
      · obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 (hP.cover.subset hz)
        rcases k with a | c
        · exact mem_iUnion.2 ⟨.inr (.inr (Quotient.mk s _)),
            mem_iUnion₂.2 ⟨_, rfl, hUP a ⟨t, ht, rfl⟩⟩⟩
        · exact mem_iUnion.2 ⟨.inl c, t, ht, rfl⟩
      · obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 (hQ.cover.subset hz')
        rcases k with a | c
        · exact mem_iUnion.2 ⟨.inr (.inr (Quotient.mk s _)),
            mem_iUnion₂.2 ⟨_, rfl, hUQ a ⟨_, ⟨t, ht, rfl⟩, rfl⟩⟩⟩
        · exact mem_iUnion.2 ⟨.inr (.inl c), _, ⟨t, ht, rfl⟩, rfl⟩
    · have hPC : ∀ k, IsSpokedFamily.pathPoints P len k ⊆ C.image := by
        rintro k _ ⟨t, ht, rfl⟩
        exact ⟨_, hC.symm.subset (.inl (hP.mem k ht)), rfl⟩
      have hQC : ∀ k, trQ k ⊆ C.image := by
        rintro k _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨_, hC.symm.subset (.inr (mem_image_of_mem _ (hQ.mem k ht))), rfl⟩
      exact iUnion_subset (Sum.rec (fun c => hPC _) (Sum.rec (fun c => hQC _) fun c =>
        iUnion₂_subset fun x _ => union_subset (hPC _) (hQC _)))

end Canon

end
