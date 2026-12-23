import Canon.TangleGeneral.Continuous.Proofs.Marked.Model
import Canon.TangleGeneral.Continuous.Proofs.Marked.Open
import Canon.TangleGeneral.Continuous.Proofs.Smoothing.SmallInnerEnds
import Canon.TangleGeneral.Continuous.Proofs.Smoothing.SmallOuterEnds

/-!
# Open conditions on members of marked families

A condition on whole members and their values, such as having the form of a pair once slightly
trimmed, which holds on an open set of parameters of every family of marked members over a
metrisable, locally compact and locally path connected space, is kept when such families are
smoothed: the end points of the intervals move so little that the moved members keep it, and so do
near enough smooth approximations.  The smoothing is roomy at all times.

## Main definitions

* `TangleGeneral.Continuous.markValue μ`: the values of a member.
* `TangleGeneral.Continuous.IsOpenMemberCondition G π Q`: the hypothesis on the condition.

## Main results

* `TangleGeneral.Continuous.exists_markedSmoothing_of_open`: smoothing keeps such a condition.
-/

open Set Canon.Bordism HigherBord
open scoped unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

variable {k n : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k n)} {K : Fin (k + n) → ℕ}

/-- The values at the labelled points of a member. -/
def markValue (μ : TangMember (markProj π V) K) (e : Canon.Bordism.Ambient (k + n)) : Option V :=
  (μ.label e).map fun z ↦ z.1.1.2

/-- A condition on members and their values holds on an open set of parameters of every family of
marked members over a metrisable, locally compact and locally path connected space. -/
def IsOpenMemberCondition (G : MarkCondition k n V) (π : C(X, Plane k n))
    (Q : FamilyMember (k + n) 1 K → (Canon.Bordism.Ambient (k + n) → Option V) → Prop) : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [TopologicalSpace.MetrizableSpace P]
    [WeaklyLocallyCompactSpace P] [LocallyPathConnectedSpace P]
    {v : P → TangMember (markProj π V) K},
    IsMarkedFamily G v → IsOpen {s | Q (v s).base (markValue (v s))}

/-- **Smoothing keeps open conditions on members.** Roomy families of marked members which have
an open condition and are smooth on some faces deform through roomy families to smooth ones,
keeping the condition and keeping them over the hyperplanes of these faces. -/
theorem exists_markedSmoothing_of_open {G : MarkCondition k n V} (hG : G.IsOpenCondition)
    {Q : FamilyMember (k + n) 1 K → (Canon.Bordism.Ambient (k + n) → Option V) → Prop}
    (hQ : IsOpenMemberCondition G π Q) {l : ℕ}
    (F : Finset (Fin (l + 1))) (v : ExtSimplex l → TangMember (markProj π V) K)
    (hv : IsMarkedFamily G v) (hvQ : ∀ s, Q (v s).base (markValue (v s)))
    (hr : IsRoomyFamily fun s ↦ (v s).base) (hF : IsSmoothOnFaces n F fun s ↦ (v s).base) :
    ∃ W : ExtSimplex l × I → TangMember (markProj π V) K, IsMarkedFamily G W ∧
      (∀ q, Q (W q).base (markValue (W q))) ∧ (∀ s, W (s, 0) = v s) ∧
      (∃ p : StablePBordTuple n (k + n) 1 K l,
        p.toFamily.member = fun s ↦ (W (s, 1)).base) ∧
      IsRoomyFamily (fun q ↦ (W q).base) ∧
      ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W (s, t) = v s := by
  have : LocallyCompactSpace (ExtSimplex l) :=
    (ExtSimplex.chart l).isClosedEmbedding.locallyCompactSpace
  -- outer ends so near that the moved members keep the condition
  let Pos : Set (ExtSimplex l × ((Fin (k + n) → ℝ) × (Fin (k + n) → ℝ))) := {z | ∀ i, 0 < z.2.1 i}
  have hPos : IsOpen Pos := by
    simp only [Pos, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const
      ((continuous_apply i).comp continuous_snd.fst)
  have : LocallyCompactSpace Pos := hPos.locallyCompactSpace
  have : LocallyPathConnectedSpace (ExtSimplex l) :=
    (ExtSimplex.chart l).isOpenEmbedding.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace Pos := hPos.locallyPathConnectedSpace
  let moved : Pos → TangMember (markProj π V) K := fun z ↦
    (v z.1.1).markedAffineTime G z.1.2.1 z.1.2.2
  have hmoved : IsMarkedFamily G moved :=
    (hv.comp ⟨fun z : Pos ↦ z.1.1, by fun_prop⟩).affineTime ⟨fun z : Pos ↦ z.1.2.1, by fun_prop⟩
      ⟨fun z : Pos ↦ z.1.2.2, by fun_prop⟩ fun z i ↦ z.2 i
  let O₁ : Set (ExtSimplex l × ((Fin (k + n) → ℝ) × (Fin (k + n) → ℝ))) :=
    Subtype.val '' {z : Pos | Q (moved z).base (markValue (moved z))}
  obtain ⟨a, b, ha, hab0, h₁r, h₁s, habF, habO⟩ :=
    exists_smoothOuterEnds_mem hv.isTangFamily.isMemberFamily hr hF O₁
      (hPos.isOpenMap_subtype_val _ (hQ hmoved)) fun s ↦
        ⟨⟨(s, (1, 0)), fun _ ↦ one_pos⟩, by
          change Q ((v s).markedAffineTime G 1 0).base _
          rw [show moved ⟨(s, (1, 0)), fun _ ↦ one_pos⟩ = v s from
            TangMember.markedAffineTime_one G (v s), TangMember.markedAffineTime_one]
          exact hvQ s, rfl⟩
  let W₁ : ExtSimplex l × I → TangMember (markProj π V) K := fun q ↦
    (v q.1).markedAffineTime G (a q) (b q)
  have hW₁ : IsMarkedFamily G W₁ := (hv.comp ⟨Prod.fst, continuous_fst⟩).affineTime a b ha
  have h₁Q : ∀ q, Q (W₁ q).base (markValue (W₁ q)) := fun q ↦ by
    obtain ⟨z, hz, hzq⟩ := habO q
    have : moved z = W₁ q := by simp only [moved, W₁, hzq]
    exact this ▸ hz
  have h₁0 : ∀ s, W₁ (s, 0) = v s := fun s ↦ by
    change (v s).markedAffineTime G (a (s, 0)) (b (s, 0)) = v s
    rw [(hab0 s).1, (hab0 s).2, TangMember.markedAffineTime_one]
  have h₁F : ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W₁ (s, t) = v s :=
    fun j hj s t hs ↦ by
      change (v s).markedAffineTime G (a (s, t)) (b (s, t)) = v s
      rw [(habF j hj s t hs).1, (habF j hj s t hs).2, TangMember.markedAffineTime_one]
  have hF₁ : IsSmoothOnFaces n F fun s ↦ (W₁ (s, 1)).base :=
    IsSmoothOnFaces.congr hF fun j hj s hs ↦ congrArg TangMember.base (h₁F j hj s 1 hs)
  have hv₁ : IsMarkedFamily G fun s ↦ W₁ (s, 1) := hW₁.comp ⟨fun s ↦ (s, 1), by fun_prop⟩
  -- inner ends so near that they keep it
  obtain ⟨B₂, hB₂, h₂0, h₂all, h₂s, h₂part, h₂F, h₂C⟩ :=
    exists_smoothInnerEnds_keeping hv₁.isTangFamily.isMemberFamily h₁r hF₁ h₁s
      (fun s μ ↦ Q μ (markValue ⟨μ, (W₁ (s, 1)).label⟩))
      (fun P _ _ _ _ φ c hc hpart ↦ hQ ((hv₁.comp φ).congr_part hc hpart))
      fun s ↦ h₁Q (s, 1)
  let W₂ : ExtSimplex l × I → TangMember (markProj π V) K := fun q ↦
    ⟨B₂ q, (W₁ (q.1, 1)).label⟩
  have hW₂ : IsMarkedFamily G W₂ :=
    (hv₁.comp ⟨Prod.fst, continuous_fst⟩).congr_part hB₂ h₂part
  have h₂0' : ∀ s, W₂ (s, 0) = W₁ (s, 1) := fun s ↦ TangMember.ext (h₂0 s) rfl
  have h₂F' : ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W₂ (s, t) = W₁ (s, 1) :=
    fun j hj s t hs ↦ TangMember.ext (h₂F j hj s t hs) rfl
  have hF₂ : IsSmoothOnFaces n F fun s ↦ (W₂ (s, 1)).base :=
    IsSmoothOnFaces.congr hF₁ fun j hj s hs ↦ congrArg TangMember.base (h₂F' j hj s 1 hs)
  have hv₂ : IsMarkedFamily G fun s ↦ W₂ (s, 1) := hW₂.comp ⟨fun s ↦ (s, 1), by fun_prop⟩
  have h₂r : IsRoomyFamily fun s ↦ (W₂ (s, 1)).base := h₂all.comp ⟨fun s ↦ (s, 1), by fun_prop⟩
  -- the smoothing of families with smooth intervals
  obtain ⟨W₃, hW₃, h₃0, h₃s, h₃r, h₃G, h₃Q, h₃F⟩ :=
    exists_tangSmoothing_of_smoothIntervals_member F _ hv₂.isTangFamily h₂r hF₂ h₂s
      (fun _ U e x ↦ G.Good U e x.2)
      (fun _ M U e x hU he ↦
        have hn : ∀ᶠ y in nhds e, y ∈ M ∩ U ↔ y ∈ M :=
          Filter.mem_of_superset (hU.mem_nhds he) fun y hy ↦ and_iff_left hy
        ⟨G.good_congr hn, G.good_congr (hn.mono fun _ ↦ Iff.symm)⟩)
      (fun P _ S hS u hu _ _ ↦ hG P S hS _ (continuous_snd.comp hu)) hv₂.good
      (fun _ μ vals ↦ Q μ fun e ↦ (vals e).map Prod.snd)
      (fun P _ _ _ _ _ μ hμ _ hμG ↦ by
        simp only [Option.map_map]
        exact hQ ⟨hμ, hμG⟩)
      fun s ↦ by
        simp only [Option.map_map]
        exact h₂C (s, 1)
  have hW₃' : IsMarkedFamily G W₃ := ⟨hW₃, h₃G⟩
  have h₃Q' : ∀ q, Q (W₃ q).base (markValue (W₃ q)) := fun q ↦ by
    have h := h₃Q q
    simp only [Option.map_map] at h
    exact h
  -- one after the other
  let IsFam : ∀ (P : Type) [TopologicalSpace P], (P → TangMember (markProj π V) K) → Prop :=
    fun _ _ u ↦ IsMarkedFamily G u ∧ (∀ q, Q (u q).base (markValue (u q))) ∧
      IsRoomyFamily fun q ↦ (u q).base
  have hcomp : ∀ {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']
      {u : P → TangMember (markProj π V) K}, IsFam P u → ∀ φ : C(P', P), IsFam P' (u ∘ φ) :=
    fun h φ ↦ ⟨h.1.comp φ, fun q ↦ h.2.1 (φ q), h.2.2.comp φ⟩
  have hcover : ∀ {P ι : Type} [TopologicalSpace P] [Finite ι]
      {u : P → TangMember (markProj π V) K} (C : ι → Set P), (∀ j, IsClosed (C j)) →
      (∀ x, ∃ j, x ∈ C j) → (∀ j, IsFam (C j) fun x ↦ u x) → IsFam P u :=
    fun C hC hcov h ↦ ⟨IsMarkedFamily.of_closedCover C hC hcov fun j ↦ (h j).1, fun q ↦ by
      obtain ⟨j, hj⟩ := hcov q
      exact (h j).2.1 ⟨q, hj⟩, IsRoomyFamily.of_closedCover C hC hcov fun j ↦ (h j).2.2⟩
  have h₁all : IsRoomyFamily fun q ↦ (W₁ q).base :=
    (hr.comp ⟨Prod.fst, continuous_fst⟩).affineTime a b ha
  obtain ⟨W₁₂, hW₁₂, h0, h1, hmem⟩ := exists_concat (IsFam := IsFam) hcomp hcover
    ⟨hW₁, h₁Q, h₁all⟩ ⟨hW₂, fun q ↦ h₂C q, h₂all⟩ h₂0'
  obtain ⟨W, hW, hW0, hW1, hWmem⟩ := exists_concat (IsFam := IsFam) hcomp hcover
    hW₁₂ ⟨hW₃', h₃Q', h₃r⟩ fun s ↦ (h₃0 s).trans (h1 s).symm
  refine ⟨W, hW.1, hW.2.1, fun s ↦ by rw [hW0, h0, h₁0], ?_, hW.2.2, fun j hj s t hs ↦ ?_⟩
  · simpa only [hW1] using h₃s
  · have hA : ∀ t, W₁ (s, t) = v s := fun t ↦ h₁F j hj s t hs
    have hB : ∀ t, W₂ (s, t) = v s := fun t ↦ (h₂F' j hj s t hs).trans (hA 1)
    obtain ⟨t', ht' | ht'⟩ := hWmem s t
    · obtain ⟨t'', h | h⟩ := hmem s t'
      · rw [ht', h, hA]
      · rw [ht', h, hB]
    · rw [ht', h₃F j hj s t' hs]
      exact hB 1

end TangleGeneral.Continuous
