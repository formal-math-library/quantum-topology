import Canon.Bridge.Proofs.HigherBord.Smoothing.Intervals
import Canon.TangleGeneral.Excision.Proofs.CutModel

/-!
# Smoothing the inner ends of intervals by small moves

The inner end points of a roomy family with smooth outer ones move to smooth ones by moves as
small as needed: the members with nearby inner end points and the same parts form one continuous
family, so a condition which is open in all continuous families with the same parts holds near
the old end points, and the smoothing may be made inside this open set.

## Main definitions

* `TangleGeneral.Continuous.nearEnds G`, `nearMember G`: end points near those of a tuple and the
  members with them.

## Main results

* `TangleGeneral.Continuous.exists_smoothInnerEnds_keeping`: the smoothing keeping an open
  condition.
-/

open Set Filter HigherBord
open TangleGeneral.Excision (regridMember isMemberFamily_regridMember timesInside)
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Continuous

variable {n d m l : ℕ} {k : Fin d → ℕ} {F : Finset (Fin (l + 1))}
  {v : ExtSimplex l → FamilyMember d m k}

/-- End points of all intervals in all directions. -/
abbrev Ends (k : Fin d → ℕ) : Type := (∀ i, Fin (k i + 1) → ℝ) × (∀ i, Fin (k i + 1) → ℝ)

/-- Proposed end points with the outer ones of a member. -/
def keepOuterEnds (μ : FamilyMember d m k) (x : Ends k) : Ends k :=
  (fun i j ↦ if j = 0 then μ.lo i j else x.1 i j,
    fun i j ↦ if j = Fin.last (k i) then μ.hi i j else x.2 i j)

/-- The end points of a member stay. -/
theorem keepOuterEnds_self (μ : FamilyMember d m k) :
    keepOuterEnds μ (μ.lo, μ.hi) = (μ.lo, μ.hi) := by
  simp [keepOuterEnds]

/-- Keeping the outer ends does not move end points away from those of the member. -/
theorem keepOuterEnds_close {μ : FamilyMember d m k} {x : Ends k} {δ : ℝ}
    (hx : dist x (μ.lo, μ.hi) < δ) (i : Fin d) (j : Fin (k i + 1)) :
    μ.lo i j - δ ≤ (keepOuterEnds μ x).1 i j ∧ (keepOuterEnds μ x).2 i j ≤ μ.hi i j + δ := by
  have h1 : dist (x.1 i j) (μ.lo i j) < δ :=
    ((dist_le_pi_dist _ _ j).trans ((dist_le_pi_dist _ _ i).trans (le_max_left _ _))).trans_lt hx
  have h2 : dist (x.2 i j) (μ.hi i j) < δ :=
    ((dist_le_pi_dist _ _ j).trans ((dist_le_pi_dist _ _ i).trans (le_max_right _ _))).trans_lt hx
  have hδ : 0 ≤ δ := dist_nonneg.trans hx.le
  rw [Real.dist_eq, abs_lt] at h1 h2
  constructor <;> simp only [keepOuterEnds] <;> split_ifs <;> linarith

variable (G : ParamFamily n d m k (ExtSimplex l))

/-- The end points of a tuple. -/
def endsOf (s : ExtSimplex l) : Ends k :=
  ((G.member s).lo, (G.member s).hi)

/-- They are continuous. -/
theorem continuous_endsOf : Continuous (endsOf G) :=
  (continuous_pi fun i ↦ continuous_pi fun j ↦ (G.grid.lo i j).continuous).prodMk
    (continuous_pi fun i ↦ continuous_pi fun j ↦ (G.grid.hi i j).continuous)

/-- Keeping the outer ends of the members is continuous. -/
theorem continuous_keepOuterEnds :
    Continuous fun p : ExtSimplex l × Ends k ↦ keepOuterEnds (G.member p.1) p.2 := by
  refine (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_).prodMk
    (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  · by_cases hj : j = 0
    · simp only [hj, if_true]
      exact (G.grid.lo i 0).continuous.comp continuous_fst
    · simp only [hj, if_false]
      fun_prop
  · by_cases hj : j = Fin.last (k i)
    · simp only [hj, if_true]
      exact (G.grid.hi i _).continuous.comp continuous_fst
    · simp only [hj, if_false]
      fun_prop

/-- **End points near those of a tuple**: ordered, and closer than half of a margin with which
the tuple is cut nearby. -/
def nearEnds : Set (ExtSimplex l × Ends k) :=
  {p | ∀ i j, (keepOuterEnds (G.member p.1) p.2).1 i j < (keepOuterEnds (G.member p.1) p.2).2 i j ∧
      ∀ j', j < j' →
        (keepOuterEnds (G.member p.1) p.2).1 i j < (keepOuterEnds (G.member p.1) p.2).1 i j' ∧
          (keepOuterEnds (G.member p.1) p.2).2 i j < (keepOuterEnds (G.member p.1) p.2).2 i j'} ∩
    ⋃ δ ∈ Ioi (0 : ℝ), {p | ∀ᶠ s in 𝓝 p.1, (G.member s).Cuts (2 * δ)} ∩
      {p | dist p.2 (endsOf G p.1) < δ}

/-- They form an open set. -/
theorem isOpen_nearEnds : IsOpen (nearEnds G) := by
  have hlo : ∀ i j, Continuous fun p : ExtSimplex l × Ends k ↦
      (keepOuterEnds (G.member p.1) p.2).1 i j := fun i j ↦
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_keepOuterEnds G).fst)
  have hhi : ∀ i j, Continuous fun p : ExtSimplex l × Ends k ↦
      (keepOuterEnds (G.member p.1) p.2).2 i j := fun i j ↦
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_keepOuterEnds G).snd)
  refine IsOpen.inter ?_ (isOpen_biUnion fun δ _ ↦
    (isOpen_setOfPred_eventually_nhds.preimage continuous_fst).inter
      (isOpen_lt (continuous_snd.dist ((continuous_endsOf G).comp continuous_fst))
        continuous_const))
  simp only [Set.ofPred_forall, Set.ofPred_and]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    (isOpen_lt (hlo i j) (hhi i j)).inter (isOpen_iInter_of_finite fun j' ↦
      isOpen_iInter_of_finite fun _ ↦
        (isOpen_lt (hlo i j) (hlo i j')).inter (isOpen_lt (hhi i j) (hhi i j')))

/-- A roomy tuple has its own end points near. -/
theorem mem_nearEnds_self (hr : IsRoomyFamily G.member) (s : ExtSimplex l) :
    (s, endsOf G s) ∈ nearEnds G := by
  refine ⟨fun i j ↦ ?_, ?_⟩
  · rw [show keepOuterEnds (G.member s) (endsOf G s) = endsOf G s from keepOuterEnds_self _]
    exact ⟨G.grid.lo_lt_hi i j s, fun j' h ↦ ⟨(hr.1 s i).1 h, (hr.1 s i).2 h⟩⟩
  · obtain ⟨δ, hδ, hev⟩ := hr.2 s
    exact mem_biUnion (show δ / 2 ∈ Ioi (0 : ℝ) from half_pos hδ)
      ⟨show ∀ᶠ t in 𝓝 s, (G.member t).Cuts (2 * (δ / 2)) by
          simpa [mul_div_cancel₀] using hev,
        show dist (endsOf G s) (endsOf G s) < δ / 2 by simp [half_pos hδ]⟩

/-- A margin of the tuple at near end points. -/
theorem exists_margin_of_nearEnds (p : nearEnds G) :
    ∃ δ > 0, ∀ᶠ s in 𝓝 p.1.1, (G.member s).Cuts (2 * δ) ∧ dist p.1.2 (endsOf G p.1.1) < δ := by
  obtain ⟨δ, hδ, h₁, h₂⟩ := mem_iUnion₂.1 p.2.2 |>.elim fun δ h ↦ h.elim fun hδ h ↦
    (⟨δ, hδ, h.1, h.2⟩ : ∃ δ ∈ Ioi (0 : ℝ), (∀ᶠ s in 𝓝 p.1.1, (G.member s).Cuts (2 * δ)) ∧
      dist p.1.2 (endsOf G p.1.1) < δ)
  exact ⟨δ, hδ, h₁.mono fun s hs ↦ ⟨hs, h₂⟩⟩

/-- The intervals with near end points. -/
def nearGrid : ParamGrid k (nearEnds G) where
  lo i j := ⟨fun p ↦ (keepOuterEnds (G.member p.1.1) p.1.2).1 i j, ((continuous_apply j).comp
    ((continuous_apply i).comp (continuous_keepOuterEnds G).fst)).comp continuous_subtype_val⟩
  hi i j := ⟨fun p ↦ (keepOuterEnds (G.member p.1.1) p.1.2).2 i j, ((continuous_apply j).comp
    ((continuous_apply i).comp (continuous_keepOuterEnds G).snd)).comp continuous_subtype_val⟩
  lo_lt_hi i j p := (p.2.1 i j).1
  monotone_lo i p j j' h := h.eq_or_lt.elim (fun h ↦ h ▸ le_rfl)
    fun h ↦ ((p.2.1 i j).2 j' h).1.le
  monotone_hi i p j j' h := h.eq_or_lt.elim (fun h ↦ h ▸ le_rfl)
    fun h ↦ ((p.2.1 i j).2 j' h).2.le

/-- **The member with near end points.** -/
def nearMember (p : nearEnds G) : FamilyMember d m k :=
  regridMember ((nearGrid G).lo · · p) ((nearGrid G).hi · · p) (G.member p.1.1)

/-- The outer ends stay. -/
theorem nearGrid_outer (i : Fin d) (p : nearEnds G) :
    (nearGrid G).lo i 0 p = (G.member p.1.1).lo i 0 ∧
      (nearGrid G).hi i (Fin.last _) p = (G.member p.1.1).hi i (Fin.last _) :=
  ⟨by simp [nearGrid, keepOuterEnds], by simp [nearGrid, keepOuterEnds]⟩

/-- So do the parts. -/
theorem part_nearMember (p : nearEnds G) : (nearMember G p).part = (G.member p.1.1).part :=
  funext fun β ↦ by
    refine inter_eq_left.2 fun e he i ↦ ?_
    obtain ⟨M, hM⟩ := G.isFamily β
    change (nearGrid G).lo i 0 p < e.2 i ∧ e.2 i < (nearGrid G).hi i (Fin.last _) p
    rw [(nearGrid_outer G i p).1, (nearGrid_outer G i p).2]
    exact hM.mem_box (e, p.1.1) he i

/-- At the old end points it is the old member. -/
theorem nearMember_eq_of_eq (p : nearEnds G) (hp : p.1.2 = endsOf G p.1.1) :
    nearMember G p = G.member p.1.1 := by
  have h : keepOuterEnds (G.member p.1.1) p.1.2 = endsOf G p.1.1 := by
    rw [hp]
    exact keepOuterEnds_self _
  exact FamilyMember.ext (congrArg Prod.fst h :) (congrArg Prod.snd h :) (part_nearMember G p)

/-- Near end points cut the members as the old ones do. -/
theorem cuts_nearMember (p : nearEnds G) {δ : ℝ} (hδ : (G.member p.1.1).Cuts (2 * δ))
    (hd : dist p.1.2 (endsOf G p.1.1) < δ) : (nearMember G p).Cuts δ := by
  intro β e he i j hj
  obtain ⟨h₁, h₂⟩ := keepOuterEnds_close (μ := G.member p.1.1) hd i j
  have h₁' : (G.member p.1.1).lo i j - δ ≤ (nearMember G p).lo i j := h₁
  have h₂' : (nearMember G p).hi i j ≤ (G.member p.1.1).hi i j + δ := h₂
  rw [congrFun (part_nearMember G p) β] at he ⊢
  exact hδ β e he i j ⟨by linarith [hj.1], by linarith [hj.2]⟩

/-- The members with near end points form one family. -/
theorem isMemberFamily_nearMember : IsMemberFamily n (nearMember G) := by
  refine isMemberFamily_regridMember (IsMemberFamily.comp ⟨G, rfl⟩
    ⟨fun p : nearEnds G ↦ p.1.1, continuous_fst.comp continuous_subtype_val⟩) (nearGrid G)
    (fun i p ↦ ⟨(nearGrid_outer G i p).1.ge, (nearGrid_outer G i p).2.le⟩)
    fun p β e he _ i j hj ↦ ?_
  obtain ⟨δ, hδ, hev⟩ := exists_margin_of_nearEnds G p
  obtain ⟨hcut, hd⟩ := hev.self_of_nhds
  obtain ⟨h₁, h₂⟩ := keepOuterEnds_close (μ := G.member p.1.1) hd i j
  have h₁' : (G.member p.1.1).lo i j - δ ≤ (nearGrid G).lo i j p := h₁
  have h₂' : (nearGrid G).hi i j p ≤ (G.member p.1.1).hi i j + δ := h₂
  exact hcut β e he i j ⟨by linarith [hj.1], by linarith [hj.2]⟩

/-- **A continuous choice of near end points gives a roomy family.** -/
theorem isRoomyFamily_nearMember_comp {Q : Type} [TopologicalSpace Q] (c : C(Q, nearEnds G)) :
    IsRoomyFamily fun q ↦ nearMember G (c q) := by
  refine ⟨fun q i ↦ ⟨fun j j' h ↦ (((c q).2.1 i j).2 j' h).1,
    fun j j' h ↦ (((c q).2.1 i j).2 j' h).2⟩, fun q₀ ↦ ?_⟩
  obtain ⟨δ, hδ, hev⟩ := exists_margin_of_nearEnds G (c q₀)
  obtain ⟨-, hd⟩ := hev.self_of_nhds
  have hc : Continuous fun q ↦ (c q).1 := continuous_subtype_val.comp c.continuous
  have hd' : ∀ᶠ q in 𝓝 q₀, dist (c q).1.2 (endsOf G (c q).1.1) < δ :=
    (hc.snd.dist ((continuous_endsOf G).comp hc.fst)).continuousAt.eventually_lt
      continuousAt_const hd
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hc.fst.continuousAt.eventually hev, hd'] with q hs hds
  exact cuts_nearMember G (c q) hs.1 hds

variable {G}

/-- **Smoothing the inner ends keeping an open condition.** A roomy family smooth on some faces,
with smooth outer end points, deforms to one with all end points smooth through members with the
same parts, keeping a condition which is open in all continuous families with these parts. -/
theorem exists_smoothInnerEnds_keeping (hv : IsMemberFamily n v) (hr : IsRoomyFamily v)
    (hF : IsSmoothOnFaces n F v)
    (hout : ∀ i, ExtSimplex.IsSmooth (fun s ↦ (v s).lo i 0) ∧
      ExtSimplex.IsSmooth fun s ↦ (v s).hi i (Fin.last (k i)))
    (C : ExtSimplex l → FamilyMember d m k → Prop)
    (hC : ∀ (P : Type) [TopologicalSpace P] [TopologicalSpace.MetrizableSpace P]
      [WeaklyLocallyCompactSpace P] [LocallyPathConnectedSpace P]
      (φ : C(P, ExtSimplex l)) (b : P → FamilyMember d m k), IsMemberFamily n b →
        (∀ p, (b p).part = (v (φ p)).part) → IsOpen {p | C (φ p) (b p)})
    (h0 : ∀ s, C s (v s)) :
    ∃ W : ExtSimplex l × unitInterval → FamilyMember d m k, IsMemberFamily n W ∧
      (∀ s, W (s, 0) = v s) ∧ IsRoomyFamily W ∧
      (∀ i j, ExtSimplex.IsSmooth (fun s ↦ (W (s, 1)).lo i j) ∧
        ExtSimplex.IsSmooth fun s ↦ (W (s, 1)).hi i j) ∧
      (∀ q, (W q).part = (v q.1).part) ∧
      (∀ j ∈ F, ∀ (s : ExtSimplex l) (t : unitInterval), s.1 j = 0 → W (s, t) = v s) ∧
      ∀ q, C q.1 (W q) := by
  obtain ⟨G, rfl⟩ := hv
  have : LocallyCompactSpace (ExtSimplex l) :=
    (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i)
      continuous_const).locallyCompactSpace
  have : LocallyCompactSpace (nearEnds G) := (isOpen_nearEnds G).locallyCompactSpace
  have : LocallyPathConnectedSpace (ExtSimplex l) :=
    (ExtSimplex.chart l).isOpenEmbedding.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace (nearEnds G) := (isOpen_nearEnds G).locallyPathConnectedSpace
  -- the good end points form an open set around the old ones
  let U : Set (ExtSimplex l × Ends k) :=
    Subtype.val '' {p : nearEnds G | C p.1.1 (nearMember G p)}
  have hU : IsOpen U := (isOpen_nearEnds G).isOpenMap_subtype_val _
    (hC (nearEnds G) ⟨fun p ↦ p.1.1, continuous_fst.comp continuous_subtype_val⟩ _
      (isMemberFamily_nearMember G) (part_nearMember G))
  have hfU : ∀ s, (s, endsOf G s) ∈ U := fun s ↦
    ⟨⟨(s, endsOf G s), mem_nearEnds_self G hr s⟩,
      show C s (nearMember G _) by rw [nearMember_eq_of_eq G _ rfl]; exact h0 s, rfl⟩
  have hf := continuous_endsOf G
  obtain ⟨f', hf', heq, hseg⟩ := exists_smooth_approximation_faces F hf (fun j hj γ hγ hγj ↦
    (contDiff_pi.2 fun i ↦ contDiff_pi.2 fun t ↦
        (contDiff_endpoint_comp hF hj hγ hγj i t).1).prodMk
      (contDiff_pi.2 fun i ↦ contDiff_pi.2 fun t ↦
        (contDiff_endpoint_comp hF hj hγ hγj i t).2)) hU hfU
  have hf'c : Continuous f' := continuous_of_isSmooth hf'
  let c : C(ExtSimplex l × unitInterval, nearEnds G) :=
    ⟨fun q ↦ ⟨(q.1, endsOf G q.1 + (q.2 : ℝ) • (f' q.1 - endsOf G q.1)),
        Subtype.coe_image_subset _ _ (hseg q.1 (q.2 : ℝ) q.2.2)⟩,
      (continuous_fst.prodMk ((hf.comp continuous_fst).add
        ((continuous_subtype_val.comp continuous_snd).smul
          ((hf'c.comp continuous_fst).sub (hf.comp continuous_fst))))).subtype_mk _⟩
  refine ⟨nearMember G ∘ c, (isMemberFamily_nearMember G).comp c,
    fun s ↦ nearMember_eq_of_eq G _ (by simp [c]), isRoomyFamily_nearMember_comp G c,
    fun i j ↦ ?_, fun q ↦ part_nearMember G _,
    fun j hj s t hs ↦ nearMember_eq_of_eq G _ (by simp [c, heq j hj s hs]), fun q ↦ ?_⟩
  · obtain ⟨g, hg, hgf⟩ := hf'
    constructor
    · by_cases hj : j = 0
      · subst hj
        exact (funext fun s ↦ ((nearGrid_outer G i (c (s, 1))).1).symm :
          (fun s ↦ (G.member s).lo i 0) = fun s ↦ (nearMember G (c (s, 1))).lo i 0) ▸ (hout i).1
      · refine ⟨fun x ↦ (g x).1 i j, contDiff_pi.1 (contDiff_pi.1 hg.fst i) j, fun s ↦ ?_⟩
        change (g s.1).1 i j = (keepOuterEnds _ _).1 i j
        simp [keepOuterEnds, hj, c, hgf]
    · by_cases hj : j = Fin.last (k i)
      · subst hj
        exact (funext fun s ↦ ((nearGrid_outer G i (c (s, 1))).2).symm :
          (fun s ↦ (G.member s).hi i (Fin.last _)) =
            fun s ↦ (nearMember G (c (s, 1))).hi i (Fin.last _)) ▸ (hout i).2
      · refine ⟨fun x ↦ (g x).2 i j, contDiff_pi.1 (contDiff_pi.1 hg.snd i) j, fun s ↦ ?_⟩
        change (g s.1).2 i j = (keepOuterEnds _ _).2 i j
        simp [keepOuterEnds, hj, c, hgf]
  · obtain ⟨p, hp, he⟩ := hseg q.1 (q.2 : ℝ) q.2.2
    have hpc : p = c q := Subtype.ext he
    subst hpc
    exact hp

end TangleGeneral.Continuous

end
