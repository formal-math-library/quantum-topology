import Canon.TangleGeneral.Continuous.Proofs.Follow
import Canon.TangleGeneral.Continuous.Proofs.PushLabel
import Canon.TangleGeneral.Continuous.Proofs.TimeMove

/-!
# Members of labelled tangles moved in the times

Moves of the times which depend on a parameter and on a vector, and are trivial at the vector
zero, move a member with labels at each parameter and vector.  The labels follow along the
segment of vectors to zero.  When the moved members form a family of members, the moved members
with labels form a family.

## Main definitions

* `TangleGeneral.Continuous.movedMember F hF p μ`: the moved member.

## Main results

* `TangleGeneral.Continuous.movedMember_zero`: at the vector zero nothing moves.
* `TangleGeneral.Continuous.isTangFamily_movedMember`: moved families are families.
-/

open Set Canon.Bordism HigherBord
open CobordismLow (totalSet)
open CobordismLow.Generic (Move)
open TangleGeneral.Labels (PathSpace)
open scoped unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

variable {k n : ℕ} {Q C : Type} [TopologicalSpace Q] [NormedAddCommGroup C] [NormedSpace ℝ C]
  (F : Move (k + n) 0 (Q × C))

/-- A point moved at a parameter. -/
def movedPoint (p : Q × C) (e : Canon.Bordism.Ambient (k + n)) :
    Canon.Bordism.Ambient (k + n) :=
  (F.apply (e, p)).1

/-- The point before the move. -/
def unmovedPoint (p : Q × C) (e : Canon.Bordism.Ambient (k + n)) :
    Canon.Bordism.Ambient (k + n) :=
  (F.homeo.symm (e, p)).1

omit [NormedSpace ℝ C] in
/-- Moving after going back gives the point. -/
theorem movedPoint_unmovedPoint (p : Q × C) (e : Canon.Bordism.Ambient (k + n)) :
    movedPoint F p (unmovedPoint F p e) = e :=
  congrArg Prod.fst (F.homeo.apply_symm_apply (e, p) :)

omit [NormedSpace ℝ C] in
/-- Going back after moving gives the point. -/
theorem unmovedPoint_movedPoint (p : Q × C) (e : Canon.Bordism.Ambient (k + n)) :
    unmovedPoint F p (movedPoint F p e) = e :=
  congrArg Prod.fst (F.homeo.symm_apply_apply (e, p) :)

omit [NormedSpace ℝ C] in
/-- The move changes no heights. -/
theorem fst_movedPoint (p : Q × C) (e : Canon.Bordism.Ambient (k + n)) :
    (movedPoint F p e).1 = e.1 := by
  funext j
  simp [movedPoint, Move.apply, inclLinear]

omit [NormedSpace ℝ C] in
/-- The derivative changes no heights. -/
theorem fst_tangentMap (p : Q × C) (e v : Canon.Bordism.Ambient (k + n)) :
    (F.tangentMap (e, p) v).1 = v.1 := by
  funext j
  simp [Move.tangentMap, inclLinear]

/-- The derivatives along the segment of vectors to zero, on the vectors of times. -/
def pushMaps (p : Q × C) (e : Canon.Bordism.Ambient (k + n)) :
    C(I, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) →L[ℝ]
      EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) :=
  ⟨fun τ ↦ (toEuclid (k + n)).comp
      ((F.tangentMap (e, (p.1, (1 - (τ : ℝ)) • p.2))).comp (ofEuclid (k + n))),
    continuous_clm_apply.2 fun v ↦ ((toEuclid (k + n)).continuous.comp
      (F.continuous_tangentMap (g := fun τ : I ↦ (e, (p.1, (1 - (τ : ℝ)) • p.2)))
        (v := fun _ ↦ ofEuclid (k + n) v) (by fun_prop) continuous_const)).congr fun τ ↦ rfl⟩

/-- The derivatives are injective on the vectors of times. -/
theorem eq_zero_of_pushMaps_eq_zero (p : Q × C) (e : Canon.Bordism.Ambient (k + n)) (τ : I)
    (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) (h : pushMaps F p e τ v = 0) : v = 0 := by
  set q : Canon.Bordism.Ambient (k + n) × (Q × C) := (e, (p.1, (1 - (τ : ℝ)) • p.2))
  have h0 : (ofEuclid (k + n) v).1 = 0 := by
    funext j
    simp [ofEuclid, inclLinear]
  have hu0 : F.tangentMap q (ofEuclid (k + n) v) = 0 := by
    refine (ofEuclid_toEuclid
      ((fst_tangentMap F _ e _).trans h0 : (F.tangentMap q _).1 = 0)).symm.trans ?_
    rw [show toEuclid (k + n) (F.tangentMap q (ofEuclid (k + n) v)) = 0 from h, map_zero]
  rw [← toEuclid_ofEuclid v, F.tangentMap_injective q (hu0.trans (map_zero _).symm), map_zero]

variable (hF : ∀ x s, F.change (x, (s, 0)) = 0)

include hF in
omit [NormedSpace ℝ C] in
/-- At the zero vector a move trivial there has trivial derivative. -/
theorem tangentMap_zero (s : Q) (e : Canon.Bordism.Ambient (k + n)) :
    F.tangentMap (e, (s, 0)) = ContinuousLinearMap.id ℝ _ := by
  have hd : fibreDeriv F.change (projLinear (k + n) 0 e, (s, (0 : C))) = 0 := by
    rw [fibreDeriv, show (fun y ↦ F.change (y, (s, (0 : C)))) = fun _ ↦ 0 from
      funext fun y ↦ hF y s]
    exact fderiv_const_apply 0
  simp [Move.tangentMap, hd]

include hF in
/-- The derivatives end at the identity. -/
theorem pushMaps_one (p : Q × C) (e : Canon.Bordism.Ambient (k + n)) :
    pushMaps F p e 1 = 1 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change toEuclid (k + n) (F.tangentMap (e, (p.1, (1 - ((1 : I) : ℝ)) • p.2))
    (ofEuclid (k + n) v)) = v
  rw [Icc.coe_one, sub_self, zero_smul, tangentMap_zero F hF]
  exact toEuclid_ofEuclid v

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)} {K : Fin (k + n) → ℕ}

/-- A member with labels moved at a parameter and a vector: the points move and the labels follow
along the segment of vectors to zero. -/
def movedMember (hF : ∀ x s, F.change (x, (s, 0)) = 0) (p : Q × C) (μ : TangMember π K) :
    TangMember π K where
  base :=
    { lo := μ.base.lo
      hi := μ.base.hi
      part := fun β ↦ movedPoint F p '' μ.base.part β }
  label e := (μ.label (unmovedPoint F p e)).map
    (pushLabel (pushMaps F p (unmovedPoint F p e)) (eq_zero_of_pushMaps_eq_zero F p _)
      (pushMaps_one F hF p _))

/-- The points of a moved member. -/
theorem union_movedMember (p : Q × C) (μ : TangMember π K) :
    (movedMember F hF p μ).base.union = movedPoint F p '' μ.base.union :=
  (image_iUnion ..).symm

/-- At the vector zero nothing moves. -/
theorem movedMember_zero (s : Q) (μ : TangMember π K) : movedMember F hF (s, 0) μ = μ := by
  have hψ : ∀ e, movedPoint F (s, 0) e = e := fun e ↦ by
    simp [movedPoint, Move.apply, hF]
  have hback : ∀ e, unmovedPoint F (s, 0) e = e := fun e ↦
    (congrArg (unmovedPoint F (s, 0)) (hψ e)).symm.trans (unmovedPoint_movedPoint F _ e)
  refine TangMember.ext (FamilyMember.ext rfl rfl (funext fun β ↦ ?_)) (funext fun e ↦ ?_)
  · change movedPoint F (s, 0) '' _ = _
    rw [funext hψ, image_id']
  · have key : ∀ e', e' = e → (μ.label e').map (pushLabel (pushMaps F (s, 0) e')
        (eq_zero_of_pushMaps_eq_zero F _ _) (pushMaps_one F hF _ _)) = μ.label e := by
      rintro e' rfl
      cases μ.label e' with
      | none => rfl
      | some z =>
        refine congrArg some (pushLabel_of_fixed (fun τ ↦ ?_) z)
        refine ContinuousLinearMap.ext fun v ↦ ?_
        change toEuclid (k + n) (F.tangentMap (e', (s, (1 - (τ : ℝ)) • (0 : C)))
          (ofEuclid (k + n) v)) = v
        rw [smul_zero, tangentMap_zero F hF]
        exact toEuclid_ofEuclid v
    exact key _ (hback e)

variable {v : Q → TangMember π K} (G : ParamFamily n (k + n) 1 K Q)
  (hG : G.member = fun s ↦ (v s).base)

omit [NormedAddCommGroup C] [NormedSpace ℝ C] in
include hG in
/-- The points of a member are those of the family over its parameter. -/
theorem fibre_part_eq_union (s : Q) : {e | (e, s) ∈ G.part 0} = (v s).base.union := by
  rw [← congrFun hG]
  exact subset_antisymm (subset_iUnion (G.member s).part 0)
    (iUnion_subset fun β ↦ by rw [Subsingleton.elim β 0]; rfl)

omit [NormedAddCommGroup C] [NormedSpace ℝ C] in
include hG in
/-- A family of members with labels has no heights. -/
theorem isParamFamilyIn_part (hv : IsTangFamily v) :
    IsParamFamilyIn n 0 G.grid (G.part 0) :=
  have ⟨_, hN⟩ := G.isFamily 0
  isParamFamilyIn_zero hN fun q hq ↦
    hv.fst_eq_zero q.2 q.1 ((fibre_part_eq_union G hG q.2).subset hq)

include hG in
omit [NormedSpace ℝ C] in
/-- The moved points of a family are the moved points of its members. -/
theorem fibre_image_apply_pull (p : Q × C) :
    {e | (e, p) ∈ F.apply '' (Prod.map id Prod.fst ⁻¹' G.part 0)} =
      movedPoint F p '' (v p.1).base.union := by
  rw [← fibre_part_eq_union G hG]
  ext e
  constructor
  · rintro ⟨⟨e₀, p'⟩, h₀, he⟩
    obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 he
    exact ⟨e₀, h₀, h₁⟩
  · rintro ⟨e₀, h₀, rfl⟩
    exact ⟨(e₀, p), h₀, rfl⟩

variable (hv : IsTangFamily v) (hfam : IsParamFamilyIn n 0
    (G.grid.pull ContinuousMap.fst) (F.apply '' (Prod.map id Prod.fst ⁻¹' G.part 0)))

include hG hfam in
/-- The moved members of a family form a family of members. -/
theorem isMemberFamily_movedMember :
    IsMemberFamily n fun p ↦ (movedMember F hF p (v p.1)).base := by
  refine ⟨⟨G.grid.pull ContinuousMap.fst, fun _ ↦ _, fun _ ↦ ⟨0, hfam⟩,
    fun β γ h ↦ (h (Subsingleton.elim β γ)).elim⟩, funext fun p ↦ ?_⟩
  refine FamilyMember.ext ?_ ?_ (funext fun β ↦ ?_)
  · change (G.member p.1).lo = (v p.1).base.lo
    rw [congrFun hG]
  · change (G.member p.1).hi = (v p.1).base.hi
    rw [congrFun hG]
  · change {e | (e, p) ∈ F.apply '' (Prod.map id Prod.fst ⁻¹' G.part 0)} =
      movedPoint F p '' (v p.1).base.part β
    rw [fibre_image_apply_pull F G hG, Subsingleton.elim β 0]
    exact congrArg _ (subset_antisymm (iUnion_subset fun γ ↦ by rw [Subsingleton.elim γ 0])
      (subset_iUnion (v p.1).base.part 0))

include hv hG in
omit [NormedSpace ℝ C] in
/-- The tangent spaces of moved members are moved by the derivative. -/
theorem span_tangentConeAt_movedPoint {p : Q × C} {e : Canon.Bordism.Ambient (k + n)}
    (he : e ∈ (v p.1).base.union) :
    Submodule.span ℝ (tangentConeAt ℝ (movedPoint F p '' (v p.1).base.union) (movedPoint F p e)) =
      (Submodule.span ℝ (tangentConeAt ℝ (v p.1).base.union e)).map
        (F.tangentMap (e, p)).toLinearMap := by
  have hunion := fibre_part_eq_union G hG
  have h0 := isParamFamilyIn_part G hG hv
  have hpull := h0.pull (ContinuousMap.fst : C(Q × C, Q))
  have h := paramTangent_image_move F hpull.eq_zero hpull.isFibrewiseSubmanifold (p := (e, p))
    ((hunion p.1).symm.subset he)
  rw [← fibre_image_apply_pull F G hG, ← hunion p.1]
  exact h.symm

include hv hG hfam in
/-- **Moved families are families.** -/
theorem isTangFamily_movedMember :
    IsTangFamily fun p ↦ movedMember F hF p (v p.1) := by
  obtain ⟨z, hz, hzv⟩ := hv.exists_label
  have hold : ∀ {p e}, e ∈ (movedMember F hF p (v p.1)).base.union →
      unmovedPoint F p e ∈ (v p.1).base.union := fun {p e} he ↦ by
    rw [union_movedMember] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    rwa [unmovedPoint_movedPoint]
  refine ⟨isMemberFamily_movedMember F hF G hG hfam, fun p e he ↦ ?_, fun p e he ↦ ?_,
    ⟨fun q ↦ pushLabel (pushMaps F q.1.2 (unmovedPoint F q.1.2 q.1.1))
      (eq_zero_of_pushMaps_eq_zero F _ _) (pushMaps_one F hF _ _)
      (z ⟨(unmovedPoint F q.1.2 q.1.1, q.1.2.1), hold q.2⟩), ?_, fun q ↦ ⟨?_, ?_⟩⟩⟩
  · rw [union_movedMember] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    rw [fst_movedPoint]
    exact hv.fst_eq_zero _ _ he₀
  · change Option.map _ _ = none
    rw [hv.label_eq_none _ _ fun h ↦ he (by
      rw [union_movedMember]
      exact ⟨_, h, movedPoint_unmovedPoint F _ e⟩)]
    rfl
  · let T := totalSet fun p ↦ (movedMember F hF p (v p.1)).base
    have hp : Continuous fun q : T ↦ q.1.2 := continuous_snd.comp continuous_subtype_val
    have hu : Continuous fun q : T ↦ unmovedPoint F q.1.2 q.1.1 :=
      continuous_fst.comp (F.homeo.symm.continuous.comp continuous_subtype_val)
    refine continuous_pushLabel (hz.comp ((hu.prodMk (continuous_fst.comp hp)).subtype_mk _))
      (continuous_clm_apply.2 fun u ↦ ?_) (fun q ↦ eq_zero_of_pushMaps_eq_zero F _ _)
      fun q ↦ pushMaps_one F hF _ _
    refine ((toEuclid (k + n)).continuous.comp
      (F.continuous_tangentMap (g := fun q : T × I ↦ (unmovedPoint F q.1.1.2 q.1.1.1,
            (q.1.1.2.1, (1 - (q.2 : ℝ)) • q.1.1.2.2)))
        (v := fun _ ↦ ofEuclid (k + n) u) ?_ continuous_const)).congr fun q ↦ rfl
    exact (hu.comp continuous_fst).prodMk ((continuous_fst.comp (hp.comp continuous_fst)).prodMk
      ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
        (continuous_snd.comp (hp.comp continuous_fst))))
  · change Option.map _ _ = _
    rw [(hzv ⟨(unmovedPoint F q.1.2 q.1.1, q.1.2.1), hold q.2⟩).1]
    rfl
  · set e₀ := unmovedPoint F q.1.2 q.1.1
    have hadm := (hzv ⟨(e₀, q.1.2.1), hold q.2⟩).2
    have hspan := span_tangentConeAt_movedPoint F G hG hv (p := q.1.2) (hold q.2)
    rw [movedPoint_unmovedPoint] at hspan
    change IsPlanePath (Submodule.span ℝ (tangentConeAt ℝ
      (movedMember F hF q.1.2 (v q.1.2.1)).base.union q.1.1)) _
    rw [union_movedMember, hspan]
    refine hadm.pushPath fun u hu ↦ ?_
    have hu0 : u.1 = 0 := fst_eq_zero_of_mem_span_tangentConeAt (hv.fst_eq_zero _) hu
    change toEuclid (k + n) (F.tangentMap (e₀, q.1.2) u) = toEuclid (k + n)
      (F.tangentMap (e₀, (q.1.2.1, (1 - ((0 : I) : ℝ)) • q.1.2.2))
        (ofEuclid (k + n) (toEuclid (k + n) u)))
    rw [ofEuclid_toEuclid hu0, Icc.coe_zero, sub_zero, one_smul]

end TangleGeneral.Continuous
