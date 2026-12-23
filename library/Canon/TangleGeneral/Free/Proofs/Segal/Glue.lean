import Canon.TangleGeneral.Free.Proofs.Segal.Basic

/-!
# Gluing continuous families of labelled tangles over a cover of a box

Two families of labelled members whose intervals contain new intervals over two open sets covering
the new box, and which have the same labels where both sets meet, are the parts of a family with
the new intervals: it has the points and the labels of the first over the first set and those of
the second over the second.

## Main results

* `TangleGeneral.Segal.exists_of_cover`: gluing over a cover of a box.
-/

open Set Filter Canon.Bordism HigherBord
open CobordismLow (totalSet)
open TangleGeneral.Continuous TangleGeneral.Excision
open TangleGeneral.Labels (PathSpace)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Segal

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {K K' K₁ K₂ : Fin (k + n) → ℕ} {P : Type} [TopologicalSpace P]

/-- The times, with the parameter, of a point lie in an open set on an open set of points. -/
theorem isOpen_setOf_time_mem {U : Set ((Fin (k + n) → ℝ) × P)} (hU : IsOpen U) (s : P) :
    IsOpen {e : Canon.Bordism.Ambient (k + n) | (e.2, s) ∈ U} :=
  hU.preimage (continuous_snd.prodMk continuous_const)

/-- Two sets which agree at the points with times in an open set have the same tangent cone at
such a point. -/
theorem tangentConeAt_eq_of_agree {U : Set ((Fin (k + n) → ℝ) × P)} (hU : IsOpen U)
    {S T : Set (Canon.Bordism.Ambient (k + n))} {s : P} {e : Canon.Bordism.Ambient (k + n)}
    (he : (e.2, s) ∈ U) (h : ∀ e', (e'.2, s) ∈ U → (e' ∈ S ↔ e' ∈ T)) :
    tangentConeAt ℝ S e = tangentConeAt ℝ T e := by
  have hO : {e' : Canon.Bordism.Ambient (k + n) | (e'.2, s) ∈ U} ∈ 𝓝 e :=
    (isOpen_setOf_time_mem hU s).mem_nhds he
  rw [← tangentConeAt_inter_nhds (s := S) hO, ← tangentConeAt_inter_nhds (s := T) hO]
  congr 1
  exact Set.ext fun e' ↦ and_congr_left fun he' ↦ h e' he'

/-- Intervals inside those of a family give the outer bounds of its box. -/
theorem RefinesOn.mem_box {J : ParamGrid K P} {v : P → TangMember π K'}
    {U : Set ((Fin (k + n) → ℝ) × P)} (r : RefinesOn J v U) {F : ParamFamily n (k + n) 1 K' P}
    (hF : F.member = fun s ↦ (v s).base) {q : (Fin (k + n) → ℝ) × P} (hqJ : q ∈ J.box)
    (hqU : q ∈ U) : q ∈ F.grid.box := fun i ↦ by
  have h := (r q hqJ hqU).1 i
  rw [← congrFun hF q.2] at h
  exact h

/-- A set which is one of two families on each of two open sets covering a box is a family over
intervals inside those of the two. -/
private theorem isParamFamilyIn_of_cover {v₁ : P → TangMember π K₁} {v₂ : P → TangMember π K₂}
    {F₁ : ParamFamily n (k + n) 1 K₁ P} (hF₁ : F₁.member = fun s ↦ (v₁ s).base)
    {F₂ : ParamFamily n (k + n) 1 K₂ P} (hF₂ : F₂.member = fun s ↦ (v₂ s).base) {N : ℕ}
    (hA : IsParamFamilyIn n N F₁.grid (F₁.part 0)) (hB : IsParamFamilyIn n N F₂.grid (F₂.part 0))
    {J : ParamGrid K P} {U V : Set ((Fin (k + n) → ℝ) × P)} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : J.box ⊆ U ∪ V) (r₁ : RefinesOn J v₁ U) (r₂ : RefinesOn J v₂ V)
    {M : Set (Canon.Bordism.Ambient (k + n) × P)} (hMJ : ∀ p ∈ M, paramTime p ∈ J.box)
    (hM₁ : ∀ p, paramTime p ∈ J.box → paramTime p ∈ U → (p ∈ M ↔ p ∈ F₁.part 0))
    (hM₂ : ∀ p, paramTime p ∈ J.box → paramTime p ∈ V → (p ∈ M ↔ p ∈ F₂.part 0)) :
    IsParamFamilyIn n N J M := by
  have hBo : IsOpen J.box := isOpen_paramBox J
  have hsub : M ⊆ F₁.part 0 ∪ F₂.part 0 := fun p hp ↦ (hcov (hMJ p hp)).imp
    (fun h ↦ (hM₁ p (hMJ p hp) h).1 hp) fun h ↦ (hM₂ p (hMJ p hp) h).1 hp
  refine ⟨hMJ, fun p hp ↦ (hsub hp).elim (hA.eq_zero p) (hB.eq_zero p), ?_, ?_,
    (hA.bounded.union hB.bounded).subset ((image_mono hsub).trans (image_union _ _ _).subset),
    fun p hp i j hj ↦ ?_⟩
  · refine IsFibrewiseSubmanifold.of_local fun q hq ↦ ?_
    have hqJ := hMJ _ hq
    rcases hcov hqJ with h | h
    · exact ⟨_, paramIncl _ ⁻¹' (paramTime ⁻¹' (J.box ∩ U)), hA.isFibrewiseSubmanifold,
        (hM₁ _ hqJ h).1 hq, ((hBo.inter hU).preimage continuous_paramTime).preimage
          (continuous_paramIncl _), ⟨hqJ, h⟩, fun q' hq' ↦ hM₁ _ hq'.1 hq'.2⟩
    · exact ⟨_, paramIncl _ ⁻¹' (paramTime ⁻¹' (J.box ∩ V)), hB.isFibrewiseSubmanifold,
        (hM₂ _ hqJ h).1 hq, ((hBo.inter hV).preimage continuous_paramTime).preimage
          (continuous_paramIncl _), ⟨hqJ, h⟩, fun q' hq' ↦ hM₂ _ hq'.1 hq'.2⟩
  · intro p hp hpJ
    have key : ∀ {W : Set ((Fin (k + n) → ℝ) × P)} {T : Set (Canon.Bordism.Ambient (k + n) × P)},
        IsOpen W → paramTime p ∈ W →
        (∀ q, paramTime q ∈ J.box → paramTime q ∈ W → (q ∈ M ↔ q ∈ T)) → p ∈ closure T :=
      fun {W T} hW hpW h ↦ closure_mono
        (fun q (hq : q ∈ paramTime ⁻¹' W ∩ M) ↦ (h q (hMJ q hq.2) hq.1).1 hq.2)
        ((hW.preimage continuous_paramTime).inter_closure ⟨hpW, hp⟩)
    rcases hcov hpJ with h | h
    · exact (hM₁ p hpJ h).2 (hA.isClosed p (key hU h hM₁) (r₁.mem_box hF₁ hpJ h))
    · exact (hM₂ p hpJ h).2 (hB.isClosed p (key hV h hM₂) (r₂.mem_box hF₂ hpJ h))
  · have hpJ := hMJ p hp
    rcases hcov hpJ with h | h
    · obtain ⟨j', hj'⟩ := (r₁ _ hpJ h).2 i j hj
      rw [← congrFun hF₁ (paramTime p).2] at hj'
      rw [paramTangent, tangentConeAt_eq_of_agree (hBo.inter hU) (S := {e | (e, p.2) ∈ M})
        (T := {e | (e, p.2) ∈ F₁.part 0})
        ⟨hpJ, h⟩ fun e' he' ↦ hM₁ (e', p.2) he'.1 he'.2]
      exact hA.submersive p ((hM₁ p hpJ h).1 hp) i j' hj'
    · obtain ⟨j', hj'⟩ := (r₂ _ hpJ h).2 i j hj
      rw [← congrFun hF₂ (paramTime p).2] at hj'
      rw [paramTangent, tangentConeAt_eq_of_agree (hBo.inter hV) (S := {e | (e, p.2) ∈ M})
        (T := {e | (e, p.2) ∈ F₂.part 0})
        ⟨hpJ, h⟩ fun e' he' ↦ hM₂ (e', p.2) he'.1 he'.2]
      exact hB.submersive p ((hM₂ p hpJ h).1 hp) i j' hj'

/-- Labels which are those of one of two families on each of two open sets covering a box, and
sit exactly at the points, are continuous and admissible. -/
private theorem exists_label_of_cover {v₁ : P → TangMember π K₁} {v₂ : P → TangMember π K₂}
    (h₁ : IsTangFamily v₁) (h₂ : IsTangFamily v₂) {B U V : Set ((Fin (k + n) → ℝ) × P)}
    (hB : IsOpen B) (hU : IsOpen U) (hV : IsOpen V) (hcov : B ⊆ U ∪ V)
    {v : P → TangMember π K} (hu : ∀ s e, e ∈ (v s).base.union ↔ ((v s).label e).isSome)
    (hvB : ∀ s, ∀ e ∈ (v s).base.union, (e.2, s) ∈ B)
    (hlab₁ : ∀ s e, (e.2, s) ∈ B → (e.2, s) ∈ U → (v s).label e = (v₁ s).label e)
    (hlab₂ : ∀ s e, (e.2, s) ∈ B → (e.2, s) ∈ V → (v s).label e = (v₂ s).label e) :
    ∃ w : totalSet (fun s ↦ (v s).base) → PathSpace π, Continuous w ∧ ∀ p,
      (v p.1.2).label p.1.1 = some (w p) ∧
        IsPlanePath (Submodule.span ℝ (tangentConeAt ℝ (v p.1.2).base.union p.1.1)) (w p).1.2 := by
  let T := totalSet fun s ↦ (v s).base
  let w : T → PathSpace π := fun p ↦ ((v p.1.2).label p.1.1).get ((hu _ _).1 p.2)
  have hwl : ∀ p, (v p.1.2).label p.1.1 = some (w p) := fun p ↦ (Option.some_get _).symm
  have hlocal : ∀ {W : Set ((Fin (k + n) → ℝ) × P)} {K' : Fin (k + n) → ℕ}
      {u : P → TangMember π K'}, IsTangFamily u → IsOpen W →
      (∀ s e, (e.2, s) ∈ B → (e.2, s) ∈ W → (v s).label e = (u s).label e) →
      ∀ p : T, (p.1.1.2, p.1.2) ∈ W → ContinuousAt w p ∧
        IsPlanePath (Submodule.span ℝ (tangentConeAt ℝ (v p.1.2).base.union p.1.1)) (w p).1.2 :=
    fun {W K' u} hu' hW h p hp ↦ by
      obtain ⟨z, hz, hzu⟩ := hu'.exists_label
      have hin : ∀ q : T, (q.1.1.2, q.1.2) ∈ W → q.1.1 ∈ (u q.1.2).base.union := fun q hq ↦ by
        rw [mem_union_iff_isSome hu', ← h _ _ (hvB _ _ q.2) hq]
        exact (hu _ _).1 q.2
      have hzw : ∀ (q : T) (hq : (q.1.1.2, q.1.2) ∈ W),
          z ⟨q.1, hin q hq⟩ = w q := fun q hq ↦ Option.some_injective _
        (((hzu ⟨q.1, hin q hq⟩).1.symm.trans (h _ _ (hvB _ _ q.2) hq).symm).trans (hwl q))
      refine ⟨ContinuousOn.continuousAt (s := {q : T | (q.1.1.2, q.1.2) ∈ W}) ?_
        ((hW.preimage (((continuous_snd.comp continuous_fst).prodMk continuous_snd).comp
          continuous_subtype_val)).mem_nhds hp), ?_⟩
      · refine continuousOn_iff_continuous_domRestrict.2 ?_
        let ι : {q : T | (q.1.1.2, q.1.2) ∈ W} → totalSet fun s ↦ (u s).base :=
          fun x ↦ ⟨x.1.1, hin x.1 x.2⟩
        have hι : Continuous ι :=
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        exact (hz.comp hι).congr fun x ↦ hzw x.1 x.2
      · rw [← hzw p hp, tangentConeAt_eq_of_agree (hB.inter hW) (T := (u p.1.2).base.union)
          ⟨hvB _ _ p.2, hp⟩
          fun e' he' ↦ by rw [hu, mem_union_iff_isSome hu', h _ _ he'.1 he'.2]]
        exact (hzu ⟨p.1, hin p hp⟩).2
  have key : ∀ p : T, ContinuousAt w p ∧
      IsPlanePath (Submodule.span ℝ (tangentConeAt ℝ (v p.1.2).base.union p.1.1)) (w p).1.2 :=
    fun p ↦ (hcov (hvB _ _ p.2)).elim (hlocal h₁ hU hlab₁ p) (hlocal h₂ hV hlab₂ p)
  exact ⟨w, continuous_iff_continuousAt.2 fun p ↦ (key p).1, fun p ↦ ⟨hwl p, (key p).2⟩⟩

/-- **Gluing over a cover of a box.** -/
theorem exists_of_cover {v₁ : P → TangMember π K₁} {v₂ : P → TangMember π K₂}
    (h₁ : IsTangFamily v₁) (h₂ : IsTangFamily v₂) (J : ParamGrid K P)
    {U V : Set ((Fin (k + n) → ℝ) × P)} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : J.box ⊆ U ∪ V) (r₁ : RefinesOn J v₁ U) (r₂ : RefinesOn J v₂ V)
    (hagree : ∀ s e, (e.2, s) ∈ J.box → (e.2, s) ∈ U → (e.2, s) ∈ V →
      (v₁ s).label e = (v₂ s).label e) :
    ∃ v : P → TangMember π K, IsTangFamily v ∧
      (∀ s, (v s).base.lo = (J.lo · · s) ∧ (v s).base.hi = (J.hi · · s)) ∧
      (∀ s e, (e.2, s) ∈ J.box → (e.2, s) ∈ U → (v s).label e = (v₁ s).label e) ∧
      (∀ s e, (e.2, s) ∈ J.box → (e.2, s) ∈ V → (v s).label e = (v₂ s).label e) := by
  classical
  obtain ⟨F₁, hF₁⟩ := h₁.isMemberFamily
  obtain ⟨F₂, hF₂⟩ := h₂.isMemberFamily
  obtain ⟨N₁, hN₁⟩ := F₁.isFamily 0
  obtain ⟨N₂, hN₂⟩ := F₂.isFamily 0
  have hu₁ : ∀ s e, e ∈ (v₁ s).base.union ↔ (e, s) ∈ F₁.part 0 := fun s e ↦ by
    rw [union_eq_part, ← congrFun hF₁ s]
    exact Iff.rfl
  have hu₂ : ∀ s e, e ∈ (v₂ s).base.union ↔ (e, s) ∈ F₂.part 0 := fun s e ↦ by
    rw [union_eq_part, ← congrFun hF₂ s]
    exact Iff.rfl
  let lab : P → Canon.Bordism.Ambient (k + n) → Option (PathSpace π) := fun s e ↦
    if (e.2, s) ∈ J.box then if (e.2, s) ∈ U then (v₁ s).label e else (v₂ s).label e else none
  have hlab₁ : ∀ s e, (e.2, s) ∈ J.box → (e.2, s) ∈ U → lab s e = (v₁ s).label e :=
    fun s e hJ h ↦ by simp only [lab, if_pos hJ, if_pos h]
  have hlab₂ : ∀ s e, (e.2, s) ∈ J.box → (e.2, s) ∈ V → lab s e = (v₂ s).label e :=
    fun s e hJ h ↦ by
      by_cases hU' : (e.2, s) ∈ U
      · rw [hlab₁ s e hJ hU', hagree s e hJ hU' h]
      · simp only [lab, if_pos hJ, if_neg hU']
  let M : Set (Canon.Bordism.Ambient (k + n) × P) := {p | (lab p.2 p.1).isSome}
  have hMJ : ∀ p ∈ M, paramTime p ∈ J.box := fun p hp ↦ by
    by_contra h
    have h' : (p.1.2, p.2) ∉ J.box := h
    simp [M, lab, if_neg h'] at hp
  have hM₁ : ∀ p, paramTime p ∈ J.box → paramTime p ∈ U → (p ∈ M ↔ p ∈ F₁.part 0) :=
    fun p hJ hp ↦ by
      show (lab p.2 p.1).isSome ↔ _
      rw [hlab₁ _ _ hJ hp, ← mem_union_iff_isSome h₁, hu₁]
  have hM₂ : ∀ p, paramTime p ∈ J.box → paramTime p ∈ V → (p ∈ M ↔ p ∈ F₂.part 0) :=
    fun p hJ hp ↦ by
      show (lab p.2 p.1).isSome ↔ _
      rw [hlab₂ _ _ hJ hp, ← mem_union_iff_isSome h₂, hu₂]
  have hM : IsParamFamilyIn n (max N₁ N₂) J M :=
    isParamFamilyIn_of_cover hF₁ hF₂ (hN₁.mono (le_max_left N₁ N₂))
      (hN₂.mono (le_max_right N₁ N₂)) hU hV hcov r₁ r₂ hMJ hM₁ hM₂
  let G : ParamFamily n (k + n) 1 K P :=
    ⟨J, fun _ ↦ M, fun _ ↦ ⟨_, hM⟩, fun β γ h ↦ absurd (Subsingleton.elim β γ) h⟩
  let v : P → TangMember π K := fun s ↦ ⟨G.member s, lab s⟩
  have hu : ∀ s e, e ∈ (v s).base.union ↔ (lab s e).isSome := fun s e ↦ by
    rw [union_eq_part]
    exact Iff.rfl
  refine ⟨v, ⟨⟨G, rfl⟩, fun s e he ↦ ?_, fun s e he ↦ ?_, ?_⟩, fun s ↦ ⟨rfl, rfl⟩, hlab₁, hlab₂⟩
  · have hp : (e, s) ∈ M := (hu s e).1 he
    rcases hcov (hMJ _ hp) with h | h
    · exact h₁.fst_eq_zero s e ((hu₁ s e).2 ((hM₁ _ (hMJ _ hp) h).1 hp))
    · exact h₂.fst_eq_zero s e ((hu₂ s e).2 ((hM₂ _ (hMJ _ hp) h).1 hp))
  · exact Option.not_isSome_iff_eq_none.1 fun h ↦ he ((hu s e).2 h)
  · exact exists_label_of_cover h₁ h₂ (isOpen_paramBox J) hU hV hcov hu
      (fun s e he ↦ hMJ (e, s) ((hu s e).1 he)) hlab₁ hlab₂

end TangleGeneral.Segal
