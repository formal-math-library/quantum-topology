import Canon.Bridge.Proofs.HigherBord.Families.Tangent
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PreimageSubmanifold
import Canon.TangleGeneral.Continuous.Proofs.Follow
import Canon.TangleGeneral.Continuous.Proofs.Heights
import Canon.TangleGeneral.Free.Proofs.Adjoints.ChangeFamily

/-!
# The points of members moved by changes of the times

A family of labelled members pulled back along a change of the times which is transverse to it and
submersive over the new intervals is a family of members.  Its tangent spaces are the preimages of
the old ones under the derivative of the change, and these are the kernels of the planes at which
the labels start.

## Main results

* `TangleGeneral.Free.start_timeVector_eq_zero_iff`: starting planes kill the tangent vectors.
* `TangleGeneral.Free.mem_changeStarts`: the starts met at the points of a changed member.
* `TangleGeneral.Free.isMemberFamily_changeMember`: **changed members are families.**
* `TangleGeneral.Free.span_tangentConeAt_changeMember`: **their tangent spaces.**
* `TangleGeneral.Free.isTangFamily_changeMember`: **families pull back along changes.**
-/

open Set HigherBord Canon.Bordism TangleGeneral.Continuous TangleGeneral.Excision
open TangleGeneral.Labels (PathSpace)
open scoped unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Free

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {K K' : Fin (k + n) → ℕ} {P : Type} [TopologicalSpace P] {v : P → TangMember π K}
  {J : ParamGrid K' P} {F : (Fin (k + n) → ℝ) × P → Fin (k + n) → ℝ}
  {L : (Fin (k + n) → ℝ) × P → Plane k n → I → TimeSpace (k + n) →L[ℝ] TimeSpace (k + n)}

/-- The plane at which a label starts kills exactly the vectors of times tangent to the member. -/
theorem start_timeVector_eq_zero_iff (hv : IsTangFamily v) {s : P} {e : Ambient (k + n)}
    {z : PathSpace π} (hz : (v s).label e = some z) (a : Fin (k + n) → ℝ) :
    (z.1.2 0).1 (timeVector (k + n) a) = 0 ↔
      ((0, a) : Ambient (k + n)) ∈ Submodule.span ℝ (tangentConeAt ℝ (v s).base.union e) := by
  obtain ⟨w, -, hw⟩ := hv.exists_label
  obtain ⟨hwz, hpath⟩ := hw ⟨(e, s), hv.mem_union hz⟩
  rw [Option.some_injective _ (hwz.symm.trans hz)] at hpath
  rw [apply_timeVector_eq_zero_iff hpath]
  refine ⟨?_, fun h ↦ ⟨_, h, rfl⟩⟩
  rintro ⟨b, hb, rfl⟩
  rwa [show ((0, b.2) : Ambient (k + n)) = b from
    Prod.ext (fst_eq_zero_of_mem_span_tangentConeAt (hv.fst_eq_zero s) hb).symm rfl]

/-- At a point of a changed member the change meets the start of the label there. -/
theorem mem_changeStarts (hv : IsTangFamily v) {s : P} {e : Ambient (k + n)}
    (hbox : (e.2, s) ∈ J.box) (he : (e.1, F (e.2, s)) ∈ (v s).base.union) :
    ∃ z, (v s).label (e.1, F (e.2, s)) = some z ∧
      ((e.2, s), z.1.2 0) ∈ changeStarts v J F := by
  obtain ⟨w, -, hw⟩ := hv.exists_label
  have hz := (hw ⟨((e.1, F (e.2, s)), s), he⟩).1
  refine ⟨_, hz, hbox, _, ?_, rfl⟩
  have h0 : e.1 = 0 := hv.fst_eq_zero s (e.1, F (e.2, s)) he
  rwa [← h0]

/-- The changed members, as a family with its tangent spaces. -/
private theorem changeMember_spec (hv : IsTangFamily v) (h : IsMemberChange v J F L) :
    IsMemberFamily n (fun s ↦ (changeMember (J.lo · · s) (J.hi · · s) (fun t ↦ F (t, s))
      (fun t ↦ L (t, s)) (v s)).base) ∧
    ∀ s, ∀ e ∈ (changeMember (J.lo · · s) (J.hi · · s) (fun t ↦ F (t, s))
      (fun t ↦ L (t, s)) (v s)).base.union,
      Submodule.span ℝ (tangentConeAt ℝ (changeMember (J.lo · · s) (J.hi · · s)
        (fun t ↦ F (t, s)) (fun t ↦ L (t, s)) (v s)).base.union e) =
      (Submodule.span ℝ (tangentConeAt ℝ (v s).base.union (e.1, F (e.2, s)))).comap
        (LinearMap.id.prodMap (fibreDeriv F (e.2, s)).toLinearMap) := by
  obtain ⟨G, hG⟩ := hv.isMemberFamily
  set M := G.part 0 with hMdef
  have hmem : ∀ s e, ((e, s) ∈ M ↔ e ∈ (v s).base.union) := fun s e ↦ by
    rw [Labels.union_eq_part, ← congrFun hG s]
    rfl
  obtain ⟨N, hN⟩ := G.isFamily 0
  have hM : IsParamFamilyIn n 0 G.grid M :=
    isParamFamilyIn_zero hN fun p hp ↦ hv.fst_eq_zero p.2 p.1 ((hmem p.2 p.1).1 hp)
  let M' : Set (Ambient (k + n) × P) :=
    {p | paramTime p ∈ J.box ∧ ((p.1.1, F (paramTime p)), p.2) ∈ M}
  have hM'0 : ∀ p ∈ M', ∀ j, 0 ≤ j → p.1.1 j = 0 := fun p hp j hj ↦
    hM.eq_zero _ hp.2 j hj
  let Ψ : ((Fin 0 → ℝ) × (Fin (k + n) → ℝ)) × P → (Fin 0 → ℝ) × (Fin (k + n) → ℝ) :=
    fun q ↦ (q.1.1, F (q.1.2, q.2))
  let V : Set (((Fin 0 → ℝ) × (Fin (k + n) → ℝ)) × P) := {q | (q.1.2, q.2) ∈ J.box}
  have hV : IsOpen V := (isOpen_paramBox J).preimage
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hΨ : IsSmoothAlongFibres Ψ V :=
    IsSmoothAlongFibres.prodMk (IsSmoothAlongFibres.of_contDiff (g := Prod.fst) contDiff_fst)
      ((h.smooth.comp_right isOpen_univ
        (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) (Fin (k + n) → ℝ))).mono fun _ _ ↦ mem_univ _)
  have hdΨ : ∀ q, fibreDeriv Ψ q = (ContinuousLinearMap.fst ℝ _ _).prod
      ((fibreDeriv F (q.1.2, q.2)).comp (ContinuousLinearMap.snd ℝ _ _)) := fun q ↦
    (hasFDerivAt_fst.prodMk (HasFDerivAt.comp (g := fun t ↦ F (t, q.2)) q.1
      (h.smooth.hasFDerivAt (q := (q.1.2, q.2)) (mem_univ _)) hasFDerivAt_snd)).fderiv
  have hstart : ∀ p ∈ M', ∃ P₀ : Plane k n, ((p.1.2, p.2), P₀) ∈ changeStarts v J F ∧
      ∀ a, P₀.1 (timeVector (k + n) a) = 0 ↔
        ((0, a) : Ambient (k + n)) ∈ paramTangent M ((p.1.1, F (paramTime p)), p.2) := by
    intro p hp
    have hu' : {e | (e, p.2) ∈ M} = (v p.2).base.union := Set.ext fun e ↦ hmem p.2 e
    obtain ⟨z, hz, hq⟩ := mem_changeStarts hv (e := p.1) hp.1 ((hmem p.2 _).1 hp.2)
    refine ⟨_, hq, fun a ↦ ?_⟩
    rw [start_timeVector_eq_zero_iff hv hz, paramTangent, hu']
    rfl
  obtain ⟨hsub, htan⟩ := hM.isFibrewiseSubmanifold.preimage_transverse (d' := n) continuous_id hV
    hΨ rfl fun q hqV hqM ↦ by
      refine eq_top_iff.2 fun w _ ↦ ?_
      obtain ⟨P₀, hq, hP⟩ := hstart (paramIncl 0 q) ⟨hqV, hqM⟩
      obtain ⟨a, u, ha, hau⟩ := h.transverse _ hq w.2
      rw [hP] at ha
      change _ ∈ paramTangent M (paramIncl 0 (Ψ q, q.2)) at ha
      rw [paramTangent_paramIncl hM.eq_zero] at ha
      obtain ⟨a', ha', hea⟩ := ha
      refine Submodule.mem_sup.2 ⟨_, ⟨(0, u), rfl⟩, a', ha', ?_⟩
      rw [ContinuousLinearMap.coe_coe, hdΨ]
      refine Prod.ext (Subsingleton.elim _ _) ?_
      rw [← hau, show a = a'.2 from (congrArg Prod.snd hea).symm]
      exact add_comm _ _
  have htanM' : ∀ p ∈ M', paramTangent M' p =
      (paramTangent M ((p.1.1, F (paramTime p)), p.2)).comap
        (LinearMap.id.prodMap (fibreDeriv F (paramTime p)).toLinearMap) := by
    intro p hp
    obtain ⟨q, rfl⟩ := exists_paramIncl (N := 0) (hM'0 p hp)
    rw [paramTangent_paramIncl hM'0]
    change _ = (paramTangent M (paramIncl 0 (Ψ q, q.2))).comap _
    rw [paramTangent_paramIncl hM.eq_zero]
    refine (congrArg _ (htan q hp)).trans (Submodule.ext fun e ↦ ⟨?_, fun he ↦ ?_⟩)
    · rintro ⟨b, hb, rfl⟩
      refine ⟨fibreDeriv Ψ q b, hb, ?_⟩
      rw [hdΨ]
      exact Prod.ext (funext fun j ↦ by simp [inclLinear]) rfl
    · obtain ⟨a', ha', hea⟩ := he
      have hd : fibreDeriv Ψ q (a'.1, e.2) = a' := by
        rw [hdΨ]
        exact Prod.ext rfl (congrArg Prod.snd hea).symm
      refine ⟨(a'.1, e.2), show fibreDeriv Ψ q (a'.1, e.2) ∈ _ from hd.symm ▸ ha', ?_⟩
      exact Prod.ext (Eq.trans (b := ((inclLinear (k + n) 0).toLinearMap a').1)
        (funext fun j ↦ by simp [inclLinear]) (congrArg Prod.fst hea :)) rfl
  have hpart : ∀ s, (fun e : Ambient (k + n) ↦ (e, s)) ⁻¹' M' =
      (changeMember (J.lo · · s) (J.hi · · s) (fun t ↦ F (t, s))
        (fun t ↦ L (t, s)) (v s)).base.part 0 := fun s ↦ Set.ext fun e ↦
    and_congr_right' (by rw [hmem, Labels.union_eq_part]; rfl)
  have hcont : Continuous fun p : Ambient (k + n) × P ↦
      (((p.1.1, F (paramTime p)), p.2) : Ambient (k + n) × P) :=
    ((continuous_fst.comp continuous_fst).prodMk
      ((continuousOn_univ.1 h.smooth.continuousOn).comp continuous_paramTime)).prodMk
        continuous_snd
  refine ⟨⟨⟨J, fun _ ↦ M', fun _ ↦ ⟨0, ⟨fun _ hp ↦ hp.1, hM'0, hsub, fun p hp hb ↦ ⟨hb, ?_⟩,
    ?_, fun p hp i j hij w ↦ ?_⟩⟩, fun β γ hne ↦ (hne (Subsingleton.elim β γ)).elim⟩,
      funext fun s ↦ FamilyMember.ext rfl rfl (funext fun β ↦ by
        rw [Subsingleton.elim β 0]
        exact hpart s)⟩, fun s e he ↦ ?_⟩
  · refine hM.isClosed _ (map_mem_closure
      (f := fun p : Ambient (k + n) × P ↦
        (((p.1.1, F (paramTime p)), p.2) : Ambient (k + n) × P))
      hcont hp fun _ hq ↦ hq.2) fun i ↦ ?_
    have hi := h.mapsTo _ hb i
    rw [show (v (paramTime p).2).base = G.member p.2 from (congrFun hG p.2).symm] at hi
    exact hi
  · exact (Bornology.isBounded_singleton (x := (0 : ℕ → ℝ))).subset <| by
      rintro _ ⟨p, hp, rfl⟩
      exact funext fun j ↦ hM'0 p hp j (Nat.zero_le j)
  · obtain ⟨P₀, hq, hP⟩ := hstart p hp
    obtain ⟨u, hu₀, huw⟩ := h.submersive _ hq i j hij w
    refine ⟨(0, u), ?_, huw⟩
    rw [htanM' p hp]
    exact (hP _).1 hu₀
  · rw [Labels.union_eq_part, ← hpart] at he
    rw [Labels.union_eq_part, ← hpart]
    refine (htanM' (e, s) he).trans ?_
    rw [paramTangent, show {a | (a, s) ∈ M} = (v s).base.union from Set.ext fun a ↦ hmem s a]
    rfl

/-- **Changed members are families of members.** -/
theorem isMemberFamily_changeMember (hv : IsTangFamily v) (h : IsMemberChange v J F L) :
    IsMemberFamily n fun s ↦ (changeMember (J.lo · · s) (J.hi · · s) (fun t ↦ F (t, s))
      (fun t ↦ L (t, s)) (v s)).base :=
  (changeMember_spec hv h).1

/-- **The tangent spaces of changed members** are the preimages of the old ones under the
derivative of the change. -/
theorem span_tangentConeAt_changeMember (hv : IsTangFamily v) (h : IsMemberChange v J F L)
    {s : P} {e : Ambient (k + n)}
    (he : e ∈ (changeMember (J.lo · · s) (J.hi · · s) (fun t ↦ F (t, s))
      (fun t ↦ L (t, s)) (v s)).base.union) :
    Submodule.span ℝ (tangentConeAt ℝ (changeMember (J.lo · · s) (J.hi · · s)
        (fun t ↦ F (t, s)) (fun t ↦ L (t, s)) (v s)).base.union e) =
      (Submodule.span ℝ (tangentConeAt ℝ (v s).base.union (e.1, F (e.2, s)))).comap
        (LinearMap.id.prodMap (fibreDeriv F (e.2, s)).toLinearMap) :=
  (changeMember_spec hv h).2 s e he

/-- **Families pull back along changes of the times**: changed members with their turned labels
form a family of members with labels. -/
theorem isTangFamily_changeMember (hv : IsTangFamily v) (h : IsMemberChange v J F L) :
    IsTangFamily fun s ↦ changeMember (J.lo · · s) (J.hi · · s) (fun t ↦ F (t, s))
      (fun t ↦ L (t, s)) (v s) :=
  isTangFamily_changeMember_of_set hv h (isMemberFamily_changeMember hv h)
    fun s e hbox he a ↦ by
      rw [span_tangentConeAt_changeMember hv h (mem_union_changeMember.2 ⟨hbox, he⟩)]
      rfl

end TangleGeneral.Free

end
