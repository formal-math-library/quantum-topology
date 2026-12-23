import Canon.TangleGeneral.Excision.Proofs.Margins.Centred
import Canon.TangleGeneral.Higher.Proofs.StepLocal.BirthPieces
import Canon.TangleGeneral.Higher.Proofs.StepLocal.NewPoints
import Canon.TangleGeneral.Higher.Proofs.StepLocal.PatchNear

/-!
# Members which are old or have a Morse patch are local

Call a marked member of a step old when all its values meet the older condition, and patched when
all its points have one aligned Morse patch.  New intervals keep either, and both have box margins,
as patches persist around compact sets.  So when small boxes around each new point of a member
have patches, the families all whose members are old or patched include locally in all, and so do
their robust families, those patched near the centres of their outer intervals.

## Main definitions

* `TangleGeneral.Higher.IsOldOrPatched G₀ j μ`: old, or with an aligned Morse patch.

## Main results

* `TangleGeneral.Higher.hasBoxMargin_isOldOrPatched`: the margins.
* `TangleGeneral.Higher.isLocal_oldOrPatchedSub`, `isLocal_robustUnion_oldOrPatchedSub`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism HigherBord
open TangleGeneral.Continuous
open TangleGeneral.Excision (CutModel timesInside isOpen_timesInside)
open TangleGeneral.Generation (memberTimes isFibrewiseSubmanifold_memberTimes)
open TangleGeneral.Labels (regridLabels)
open TangleGeneral.Local (Sub IsLocal)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n j : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {G G₀ : MarkCondition k (n + 1) V}
  {K K' : Fin (k + (n + 1)) → ℕ}

/-- The times of the points of a member without heights. -/
def timesOfMember (μ : FamilyMember (k + (n + 1)) 1 K) : Set (Fin (k + (n + 1)) → ℝ) :=
  {y | ((0 : ℕ → ℝ), y) ∈ μ.part 0}

/-- The times inside the outer ends. -/
def timesBox (lo hi : ∀ i, Fin (K' i + 1) → ℝ) : Set (Fin (k + (n + 1)) → ℝ) :=
  {y | ((0 : ℕ → ℝ), y) ∈ timesInside lo hi}

/-- They form an open set. -/
theorem isOpen_timesBox (lo hi : ∀ i, Fin (K' i + 1) → ℝ) : IsOpen (timesBox lo hi) :=
  (isOpen_timesInside lo hi).preimage (continuous_const.prodMk continuous_id)

/-- **Old, or patched:** no point of the member is new over `G₀`, or all its points have one
aligned Morse patch. -/
def IsOldOrPatched (G₀ : MarkCondition k (n + 1) V) (j : ℕ)
    (μ : TangMember (markProj π V) K) : Prop :=
  (∀ e ∈ μ.base.part 0, ¬ IsNewPointIn G₀ μ e) ∨ HasMorsePatchOn j (timesOfMember μ.base) univ

/-- A patch on an open set containing a piece gives one of the piece. -/
theorem isOldOrPatched_regrid_of_patch {μ : TangMember (markProj π V) K}
    {W : Set (Fin (k + (n + 1)) → ℝ)}
    (h : HasMorsePatchOn j (timesOfMember μ.base ∩ W) univ) {lo hi : ∀ i, Fin (K' i + 1) → ℝ}
    (hle : timesOfMember μ.base ∩ timesBox lo hi ⊆ W) :
    IsOldOrPatched G₀ j (regridLabels lo hi μ) := by
  refine Or.inr ?_
  have he : timesOfMember (regridLabels lo hi μ).base =
      timesOfMember μ.base ∩ W ∩ timesBox lo hi :=
    Set.ext fun y ↦ ⟨fun hy ↦ ⟨⟨hy.1, hle ⟨hy.1, hy.2⟩⟩, hy.2⟩, fun hy ↦ ⟨hy.1.1, hy.2⟩⟩
  rw [he]
  exact h.inter (isOpen_timesBox lo hi)

/-- A piece without new points is old. -/
theorem isOldOrPatched_regrid_of_not_new {μ : TangMember (markProj π V) K}
    {lo hi : ∀ i, Fin (K' i + 1) → ℝ}
    (h : ∀ e ∈ μ.base.part 0, e ∈ timesInside lo hi → ¬ IsNewPointIn G₀ μ e) :
    IsOldOrPatched G₀ j (regridLabels lo hi μ) :=
  Or.inl fun e he hnew ↦
    h e he.1 he.2 ((isRegridInvariant_isNewPointIn G₀ G₀ π lo hi μ e he.2).1 hnew)

/-- New intervals keep old or patched members. -/
theorem IsOldOrPatched.regrid {μ : TangMember (markProj π V) K} (h : IsOldOrPatched G₀ j μ)
    (lo hi : ∀ i, Fin (K' i + 1) → ℝ) : IsOldOrPatched G₀ j (regridLabels lo hi μ) :=
  h.elim (fun h ↦ isOldOrPatched_regrid_of_not_new fun e he _ ↦ h e he)
    fun h ↦ isOldOrPatched_regrid_of_patch ((inter_univ _).symm ▸ h) (subset_univ _)

variable (π G G₀) in
/-- The families all whose members are old or patched. -/
def oldOrPatchedSub (j : ℕ) : Sub (markedCutModel G π).diagram :=
  (markedCutModel G π).memberSub (fun μ ↦ IsOldOrPatched G₀ j μ) fun lo hi _ h ↦ h.regrid lo hi

/-- Pieces of such families are such families. -/
theorem isHereditary_oldOrPatchedSub {i : ℕ} :
    CutModel.IsHereditary (oldOrPatchedSub π G G₀ j) i :=
  CutModel.isHereditary_memberSub fun lo hi _ h ↦ h.regrid lo hi

/-- A patch of a whole piece is a patch of the member on the box of the piece. -/
theorem patch_of_regrid {μ : TangMember (markProj π V) K} {lo hi : ∀ i, Fin (K' i + 1) → ℝ}
    (h : HasMorsePatchOn j (timesOfMember (regridLabels lo hi μ).base) univ) :
    HasMorsePatchOn j (timesOfMember μ.base) (timesBox lo hi) := by
  obtain ⟨W, dom, φ, F, hW, hTW, hc⟩ := h
  refine ⟨W ∩ timesBox lo hi, dom, φ, F, hW.inter (isOpen_timesBox lo hi),
    fun y hy ↦ ⟨hTW ⟨⟨hy.1, hy.2⟩, trivial⟩, hy.2⟩, ?_⟩
  have he : timesOfMember μ.base ∩ (W ∩ timesBox lo hi) =
      timesOfMember (regridLabels lo hi μ).base ∩ W :=
    Set.ext fun y ↦ ⟨fun hy ↦ ⟨⟨hy.1, hy.2.2⟩, hy.2.1⟩, fun hy ↦ ⟨hy.1.1, hy.2, hy.1.2⟩⟩
  rw [he]
  exact hc

/-- **Old or patched members have box margins.** -/
theorem hasBoxMargin_isOldOrPatched (hG₀ : G₀.IsOpenCondition) :
    (markedCutModel G π).HasBoxMargin fun μ ↦ IsOldOrPatched G₀ j μ := by
  intro K K' l v x C hC hCv lo hi hone hCin
  have hv : IsTangFamily v.1 := v.2.1
  have h0 : ∀ s, ∀ e ∈ (v.1 s).base.part 0, e.1 = 0 := fun s e he ↦
    hv.fst_eq_zero s e (mem_iUnion.2 ⟨0, he⟩)
  rcases hone with hold | hpatch
  · -- no point of the compact part is new
    have hnot : ∀ᶠ s in 𝓝 x, ∀ p ∈ C, p.2 = s → ¬ IsNewPointIn G₀ (v.1 p.2) p.1 :=
      CobordismLow.Tower.eventually_forall_fibre continuous_snd hC fun p hp hpx ↦ by
        obtain ⟨e, s⟩ := p
        obtain rfl : s = x := hpx
        have hin := hCin _ hp rfl
        have hnot : ¬ IsNewPointIn G₀ (v.1 s) e := fun h ↦ hold e ⟨hCv _ hp, hin⟩
          ((isRegridInvariant_isNewPointIn G₀ G₀ π lo hi (v.1 s) e hin).2 h)
        exact (eventually_not_isNewPointIn hG₀ hv (mem_iUnion.2 ⟨0, hCv _ hp⟩) hnot).mono
          fun q hq hqC ↦ hq (mem_iUnion.2 ⟨0, hCv _ hqC⟩)
    filter_upwards [hnot] with s hs K'' lo' hi' hsub
    exact isOldOrPatched_regrid_of_not_new fun e he he' ↦ hs (e, s) (hsub e he he') rfl
  · -- the patch persists around the compact part
    set S : Set ((Fin (k + (n + 1)) → ℝ) × Canon.TopologicalSimplex l) :=
      memberTimes (k := k + n) fun s ↦ (v.1 s).base
    have hS : IsFibrewiseSubmanifold (n + 1) S :=
      isFibrewiseSubmanifold_memberTimes (k := k + n) hv.isMemberFamily h0
    let C' := (fun p ↦ (p.1.2, p.2)) '' C
    have hC' : IsCompact C' :=
      hC.image ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    have hback : ∀ q ∈ C', (((0 : ℕ → ℝ), q.1), q.2) ∈ C := by
      rintro - ⟨⟨e, s⟩, hp, rfl⟩
      exact (show (((0 : ℕ → ℝ), e.2), s) = (e, s) from
        Prod.ext (Prod.ext (h0 s e (hCv (e, s) hp)).symm rfl) rfl).symm ▸ hp
    obtain ⟨A, hA, hCA, dom, φ, F, hnear⟩ := HasMorsePatchOn.exists_isMorseChart_near
      (k := k) (n := n) hS (x := x) (D := timesBox lo hi) (patch_of_regrid hpatch)
      (C := Prod.fst '' (C' ∩ Prod.snd ⁻¹' {x}))
      ((hC'.inter_right (isClosed_singleton.preimage continuous_snd)).image continuous_fst)
      (by
        rintro - ⟨⟨y, s⟩, ⟨hy, rfl⟩, rfl⟩
        exact hCv _ (hback _ hy))
      (by
        rintro - ⟨⟨y, s⟩, ⟨hy, rfl⟩, rfl⟩
        exact hCin _ (hback _ hy) rfl)
    have hin : ∀ᶠ s in 𝓝 x, ∀ q ∈ C', q.2 = s → q ∈ A :=
      CobordismLow.Tower.eventually_forall_fibre continuous_snd hC' fun q hq hqx ↦ by
        obtain ⟨y, s⟩ := q
        obtain rfl : s = x := hqx
        exact (hA.eventually_mem (hCA y ⟨(y, s), ⟨hq, rfl⟩, rfl⟩)).mono fun _ hw _ ↦ hw
    filter_upwards [hin] with s hs K'' lo' hi' hsub
    exact isOldOrPatched_regrid_of_patch
      (hnear.hasMorsePatchOn (s := s) trivial univ)
      fun y hy ↦ hs (y, s) ⟨_, hsub _ hy.1 hy.2, rfl⟩ rfl

variable (hG : G.IsOpenCondition) (hG₀ : G₀.IsOpenCondition)
  (hex : ∀ {K : Fin (k + (n + 1)) → ℕ} {l : ℕ} (v : ((markedCutModel G π).level K) _⦋l⦌) (s)
    (y : Fin (k + (n + 1)) → ℝ), ((0 : ℕ → ℝ), y) ∈ (v.1 s).base.part 0 →
      IsNewPointIn G₀ (v.1 s) (0, y) →
        ∃ O, IsOpen O ∧ y ∈ O ∧ HasMorsePatchOn j (timesOfMember (v.1 s).base ∩ O) univ)
include hG hG₀ hex

/-- **Old or patched families are local** when small boxes around new points have patches. -/
theorem isLocal_oldOrPatchedSub : IsLocal (oldOrPatchedSub π G G₀ j).ι := by
  have e : oldOrPatchedSub π G G₀ j = Sub.iUnion fun _ : Unit ↦ oldOrPatchedSub π G G₀ j :=
    Sub.ext fun _ ↦ ⟨fun h ↦ ⟨(), h⟩, fun ⟨_, h⟩ ↦ h⟩
  rw [e]
  refine isLocal_iUnion_memberSub_markedCutModel hG
    (P := fun (_ : Unit) {K} (μ : (markedCutModel G π).Member K) ↦ IsOldOrPatched G₀ j μ)
    (fun _ _ _ lo hi _ h ↦ h.regrid lo hi) (fun _ ↦ hasBoxMargin_isOldOrPatched hG₀)
    (a₀ := ()) (fun {K} μ hμ ↦ ?_) fun {d} v e he ↦ ?_
  · exact Or.inl fun e he ↦ absurd (hμ ▸ he : e ∈ (∅ : Set _)) (Set.notMem_empty e)
  · set x : Canon.TopologicalSimplex 0 := stdSimplex.vertex 0
    have hv : IsTangFamily v.1 := v.2.1
    have he0 : e = (0, e.2) := Prod.ext (hv.fst_eq_zero x e (mem_iUnion.2 ⟨0, he⟩)) rfl
    refine ⟨(), ?_⟩
    by_cases hnew : IsNewPointIn G₀ (v.1 x) e
    · rw [he0] at hnew he
      obtain ⟨O, hO, heO, hp⟩ := hex v x e.2 he hnew
      refine ⟨Prod.snd ⁻¹' O, (hO.preimage continuous_snd).mem_nhds heO,
        fun {K'} lo hi hsub ↦ isOldOrPatched_regrid_of_patch hp fun y hy ↦ ?_⟩
      exact hsub (show ((0 : ℕ → ℝ), y) ∈ (v.1 x).base.part 0 ∩ timesInside lo hi from hy)
    · have hev := (continuous_id.prodMk (continuous_const (y := x))).continuousAt.eventually
        (eventually_not_isNewPointIn hG₀ hv (mem_iUnion.2 ⟨0, he⟩) hnew)
      obtain ⟨O, hO, hOo, heO⟩ := eventually_nhds_iff.1 hev
      exact ⟨O, hOo.mem_nhds heO, fun {K'} lo hi hsub ↦ isOldOrPatched_regrid_of_not_new
        fun e' he' hin ↦ hO e' (hsub ⟨he', hin⟩) (mem_iUnion.2 ⟨0, he'⟩)⟩

/-- Their robust families, patched near the centres of the outer intervals, are local too. -/
theorem isLocal_robustUnion_oldOrPatchedSub :
    IsLocal ((markedCutModel G π).trimming.robustUnion (oldOrPatchedSub π G G₀ j)).ι :=
  CutModel.isLocal_robustUnion_ι_of_isHereditary isHereditary_oldOrPatchedSub
    (isLocal_oldOrPatchedSub hG hG₀ hex)

end TangleGeneral.Higher
