import Canon.TangleGeneral.Continuous.Proofs.OpenCondition
import Canon.TangleGeneral.Higher.Proofs.StepLocal.PatchMember
import Canon.TangleGeneral.Higher.Proofs.StepLocal.PatchOpen

/-!
# Old or patched near the centred box as conditions on members

A member has an aligned Morse patch on the box between the centres of its outer intervals exactly
when all its points have one after some trimming.  Having one, and having no new point in this box,
are open conditions on the members of a marked family.

## Main results

* `TangleGeneral.Higher.isOpenMemberCondition_hasMorsePatchOn`: openness.
* `TangleGeneral.Higher.exists_trim_patch_iff`: patches after some trimming.
* `TangleGeneral.Higher.isOpenMemberCondition_isOldNearCentre`: no new point there is open.
-/

open Set Filter Canon.Bordism HigherBord
open TangleGeneral.Continuous
open TangleGeneral.Excision (trimLo trimHi timesInside)
open TangleGeneral.Generation (memberTimes continuous_lo_hi lo_lt_hi_member eventually_notMem_part)
open TangleGeneral.Labels (regridLabels)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n j : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {G : MarkCondition k (n + 1) V} {K : Fin (k + (n + 1)) → ℕ}

/-- **Having a patch on the centred box is an open condition on members.** -/
theorem isOpenMemberCondition_hasMorsePatchOn :
    IsOpenMemberCondition (K := K) G π fun μ _ ↦
      HasMorsePatchOn j (timesOfMember μ) (centredBox μ.lo μ.hi) := by
  intro P _ _ _ _ v hv
  let _ : MetricSpace P := TopologicalSpace.metrizableSpaceMetric P
  exact isOpen_setOf_hasMorsePatchOn_centredBox (k := k) (n := n) (v := fun s ↦ (v s).base)
    hv.isTangFamily.isMemberFamily
    fun s e he ↦ hv.isTangFamily.fst_eq_zero s e (mem_iUnion.2 ⟨0, he⟩)

/-- The times inside trimmed intervals hold the centred box. -/
theorem centredBox_subset_timesBox_trim {lo hi : ∀ i, Fin (K i + 1) → ℝ}
    (hlt : ∀ i a, lo i a < hi i a) {c : ℝ} (hc : 0 < c) :
    centredBox lo hi ⊆ timesBox (trimLo c lo hi) (trimHi c lo hi) := fun y hy i ↦ by
  have h₀ := hlt i 0
  have h₁ := hlt i (Fin.last _)
  obtain ⟨hy₀, hy₁⟩ := hy i trivial
  show trimLo c lo hi i 0 < y i ∧ y i < trimHi c lo hi i (Fin.last _)
  constructor
  · show (1 + c) / 2 * lo i 0 + (1 - c) / 2 * hi i 0 < y i
    nlinarith
  · show y i < (1 - c) / 2 * lo i (Fin.last _) + (1 + c) / 2 * hi i (Fin.last _)
    nlinarith

/-- **Points near the centred box after some trimming**: an open set holding the points of a
member in the centred box holds those of some trimming of the member. -/
theorem exists_trim_subset {P : Type} [TopologicalSpace P] {v : P → TangMember (markProj π V) K}
    (hv : IsTangFamily v) (x : P) {W : Set (Fin (k + (n + 1)) → ℝ)} (hW : IsOpen W)
    (hTW : timesOfMember (v x).base ∩ centredBox (v x).base.lo (v x).base.hi ⊆ W) :
    ∃ c ∈ Ioc (0 : ℝ) 1, timesOfMember (v x).base ∩
      timesBox (trimLo c (v x).base.lo (v x).base.hi) (trimHi c (v x).base.lo (v x).base.hi) ⊆
        W := by
  have hf : IsMemberFamily (n + 1) fun s ↦ (v s).base := hv.isMemberFamily
  have hlt : ∀ i a, (v x).base.lo i a < (v x).base.hi i a := fun i a ↦
    (lo_lt_hi_member (k := k + n) hf x i a).1
  set lo := (v x).base.lo
  set hi := (v x).base.hi
  let a : ℝ → Fin (k + (n + 1)) → ℝ := fun c i ↦ trimLo c lo hi i 0
  let b : ℝ → Fin (k + (n + 1)) → ℝ := fun c i ↦ trimHi c lo hi i (Fin.last _)
  let S : Set ((Fin (k + (n + 1)) → ℝ) × ℝ) := {p | p.1 ∈ timesOfMember (v x).base}
  have ha : Continuous a := continuous_pi fun i ↦ by simp only [a, trimLo]; fun_prop
  have hb : Continuous b := continuous_pi fun i ↦ by simp only [b, trimHi]; fun_prop
  have hab : ∀ y, y ∈ Icc (a 0) (b 0) → y ∈ centredBox lo hi := fun y hy i _ ↦ by
    have h₁ : (1 + 0) / 2 * lo i 0 + (1 - 0) / 2 * hi i 0 ≤ y i := hy.1 i
    have h₂ : y i ≤ (1 - 0) / 2 * lo i (Fin.last _) + (1 + 0) / 2 * hi i (Fin.last _) := hy.2 i
    exact ⟨by linarith, by linarith⟩
  have hev := eventually_forall_box_mem (x := (0 : ℝ)) (S := S) ha hb (fun y hy hyS ↦ ?_)
    (hW.preimage continuous_fst) fun y hy hyS ↦ hTW ⟨hyS, hab y hy⟩
  · obtain ⟨c, hcW, hc⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (Ioc_mem_nhdsGT one_pos)).exists (f := 𝓝[>] (0 : ℝ))
    exact ⟨c, hc, fun y hy ↦
      hcW y ⟨fun i ↦ (hy.2 i).1.le, fun i ↦ (hy.2 i).2.le⟩ hy.1⟩
  · have hin : ∀ i, y i ∈ Ioo (lo i 0) (hi i (Fin.last _)) := fun i ↦ by
      obtain ⟨h₁, h₂⟩ := hab y hy i trivial
      have := hlt i 0
      have := hlt i (Fin.last _)
      exact ⟨by linarith, by linarith⟩
    have hι : Continuous fun p : (Fin (k + (n + 1)) → ℝ) × ℝ ↦
        ((((0 : ℕ → ℝ), p.1) : Canon.Bordism.Ambient (k + (n + 1))), x) := by fun_prop
    exact hι.tendsto (y, 0) |>.eventually
      (eventually_notMem_part (k := k + n) (v := fun s ↦ (v s).base) hf hyS hin)

/-- **Patches after some trimming** are patches on the centred box. -/
theorem exists_trim_patch_iff {P : Type} [TopologicalSpace P] {v : P → TangMember (markProj π V) K}
    (hv : IsTangFamily v) (x : P) :
    (∃ c ∈ Ioc (0 : ℝ) 1, HasMorsePatchOn j (timesOfMember (regridLabels
        (trimLo c (v x).base.lo (v x).base.hi) (trimHi c (v x).base.lo (v x).base.hi) (v x)).base)
        univ) ↔
      HasMorsePatchOn j (timesOfMember (v x).base)
        (centredBox (v x).base.lo (v x).base.hi) := by
  refine ⟨fun ⟨c, hc, h⟩ ↦ (patch_of_regrid h).anti (centredBox_subset_timesBox_trim
    (fun i a ↦ (lo_lt_hi_member (k := k + n) hv.isMemberFamily x i a).1) hc.1),
    fun ⟨W, dom, φ, F, hW, hTW, hh⟩ ↦ ?_⟩
  obtain ⟨c, hc, hcW⟩ := exists_trim_subset hv x hW hTW
  refine ⟨c, hc, ?_⟩
  set lo' := trimLo c (v x).base.lo (v x).base.hi
  set hi' := trimHi c (v x).base.lo (v x).base.hi
  have he : timesOfMember (regridLabels lo' hi' (v x)).base =
      timesOfMember (v x).base ∩ W ∩ timesBox lo' hi' :=
    Set.ext fun y ↦ ⟨fun hy ↦ ⟨⟨hy.1, hcW ⟨hy.1, hy.2⟩⟩, hy.2⟩, fun hy ↦ ⟨hy.1.1, hy.2⟩⟩
  have hTW' : HasMorsePatchOn j (timesOfMember (v x).base ∩ W) univ :=
    ⟨W, dom, φ, F, hW, fun y hy ↦ hy.1.2, by rwa [inter_assoc, inter_self]⟩
  rw [he]
  exact hTW'.inter (isOpen_timesBox lo' hi')

variable {G₀ : MarkCondition k (n + 1) V}

variable (G₀) in
/-- **Old near the centres:** the values at the points of a member in its centred box meet the
older condition. -/
def IsOldNearCentre (μ : FamilyMember (k + (n + 1)) 1 K)
    (val : Canon.Bordism.Ambient (k + (n + 1)) → Option V) : Prop :=
  ∀ y ∈ centredBox μ.lo μ.hi, ((0 : ℕ → ℝ), y) ∈ μ.part 0 →
    ∀ w, val (0, y) = some w → G₀.Good μ.union (0, y) w

/-- It says that no point in the centred box is new. -/
theorem isOldNearCentre_iff {μ : TangMember (markProj π V) K} :
    IsOldNearCentre G₀ μ.base (markValue μ) ↔
      ∀ y ∈ centredBox μ.base.lo μ.base.hi, ((0 : ℕ → ℝ), y) ∈ μ.base.part 0 →
        ¬ IsNewPointIn G₀ μ (0, y) := by
  refine forall_congr' fun y ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    ⟨fun h ⟨z, hz, hbad⟩ ↦ hbad (h _ (by simp [markValue, hz])), fun h w hw ↦ ?_⟩
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hw
  exact by_contra fun hbad ↦ h ⟨z, hz, hbad⟩

/-- **Being old near the centres is an open condition on members.** -/
theorem isOpenMemberCondition_isOldNearCentre (hG₀ : G₀.IsOpenCondition) :
    IsOpenMemberCondition (K := K) G π (IsOldNearCentre G₀) := by
  intro P _ _ _ _ v hv
  have hf : IsMemberFamily (n + 1) fun s ↦ (v s).base := hv.isTangFamily.isMemberFamily
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
  let S : Set ((Fin (k + (n + 1)) → ℝ) × P) := {p | ((0 : ℕ → ℝ), p.1) ∈ (v p.2).base.part 0}
  let W : Set ((Fin (k + (n + 1)) → ℝ) × P) :=
    {p | ∀ᶠ q in 𝓝 p, q ∈ S → ¬ IsNewPointIn G₀ (v q.2) (0, q.1)}
  have hι : Continuous fun p : (Fin (k + (n + 1)) → ℝ) × P ↦
      ((((0 : ℕ → ℝ), p.1) : Canon.Bordism.Ambient (k + (n + 1))), p.2) := by fun_prop
  have hlt : ∀ s i a, (v s).base.lo i a < (v s).base.hi i a := fun s i a ↦
    (lo_lt_hi_member (k := k + n) hf s i a).1
  have hcont := continuous_lo_hi (k := k + n) hf
  have hev := eventually_forall_box_mem (S := S) (x := x)
    (a := fun s i ↦ ((v s).base.lo i 0 + (v s).base.hi i 0) / 2)
    (b := fun s i ↦ ((v s).base.lo i (Fin.last _) + (v s).base.hi i (Fin.last _)) / 2)
    (continuous_pi fun i ↦ ((hcont i 0).1.add (hcont i 0).2).div_const _)
    (continuous_pi fun i ↦ ((hcont i _).1.add (hcont i _).2).div_const _)
    (fun y hy hyS ↦ hι.tendsto (y, x) |>.eventually
      (eventually_notMem_part (k := k + n) (v := fun s ↦ (v s).base) hf hyS fun i ↦ ?_))
    (W := W) isOpen_setOfPred_eventually_nhds fun y hy hyS ↦ ?_
  · filter_upwards [hev] with s hs
    exact isOldNearCentre_iff.2 fun y hy hyS ↦
      (hs y ⟨fun i ↦ (hy i trivial).1, fun i ↦ (hy i trivial).2⟩ hyS).self_of_nhds hyS
  · have h₀ := hlt x i 0
    have h₁ := hlt x i (Fin.last _)
    exact ⟨lt_of_lt_of_le (by linarith) (hy.1 i), lt_of_le_of_lt (hy.2 i) (by linarith)⟩
  · refine (hι.tendsto (y, x) |>.eventually (eventually_not_isNewPointIn hG₀ hv.isTangFamily
      (mem_iUnion.2 ⟨0, hyS⟩) (isOldNearCentre_iff.1 hx y (fun i _ ↦ ⟨hy.1 i, hy.2 i⟩) hyS))).mono
        fun q hq hqS ↦ hq (mem_iUnion.2 ⟨0, hqS⟩)

end TangleGeneral.Higher
