/-
The shape of a fold with a cell stacked on the seam of its target, with the target face.
-/
import Canon.Lemmas.BordismPresentation.Model.Fold.StackShape
import Canon.Lemmas.BordismPresentation.Model.Fold.StackTiles

/-!
# A cell stacked on a fold

A fold followed by a 2-cell put into the seam of its target is the product of the segment and the
first half `S` of the target with the shape of the 2-cell put at the segments over the outgoing end
of `S`.  The two halves of the target are the ends of the product, and the shape of the 2-cell
keeps its target.

## Main results

* `PlanarBook.hasShape_stack`: this shape.
-/

open scoped Manifold ContDiff
open Set Function BordismB BordismB.TwoBordism
open Manifold (halfLineMk)
open BordismPresentation.Model BordismPresentation.Fold

noncomputable section

namespace FurtherProofs.PlanarBook

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S : BordismB M N} {S' : BordismB N M}

/-- The lines of the outgoing collar can be squeezed at the one end of the segment and kept at the
other. -/
theorem exists_homeomorph_squeeze (P : SqueezeProfile) :
    ∃ G : Icc (0 : ℝ) 1 × S.carrier ≃ₜ Icc (0 : ℝ) 1 × S.carrier,
      (∀ p, G (left, p) = stackLeft S P (right, p)) ∧
      (∀ p, G (right, p) = stackRight S (right, p)) ∧
      (∀ s x, G (s, S.inCollar (halfLineMk 0, x)) = (s, S.inCollar (halfLineMk 0, x))) ∧
      ∀ s y, G (s, S.outCollar (halfLineMk 0, y)) = (s, S.outCollar (halfLineMk 0, y)) := by
  obtain ⟨G, hin, hout, hcore⟩ := exists_endsHomeomorph IsProfile.id IsProfile.id IsProfile.id S
    IsProfile.id P.isProfile IsProfile.id
  refine ⟨G, fun p => ?_, fun p => ?_, fun s x => ?_, fun s y => ?_⟩
  · rcases exists_colIn_or S p with ⟨t, x, -, rfl⟩ | ⟨t, y, -, rfl⟩ | hp
    · rw [hin, stackLeft, collarLift_colIn]
      refine Prod.ext (Subtype.ext ?_) (congrArg (fun t => colIn S (t, x)) (Subtype.ext ?_)) <;>
        simp [endMap, BandMap.square, stackLeftInMap, stackLeftIn]
    · rw [hout, stackLeft, collarLift_colOut]
      refine Prod.ext (Subtype.ext ?_) (congrArg (fun t => colOut S (t, y)) (Subtype.ext ?_)) <;>
        simp [endMap, BandMap.square, stackLeftOutMap, stackLeftOut]
    · rw [hcore _ p hp, stackLeft, collarLift_core _ hp]
      exact Prod.ext (Subtype.ext (by simp [BandMap.bandIcc, stackLeftInMap])) rfl
  · rcases exists_colIn_or S p with ⟨t, x, -, rfl⟩ | ⟨t, y, -, rfl⟩ | hp
    · rw [hin, stackRight, collarLift_colIn]
      refine Prod.ext (Subtype.ext ?_) (congrArg (fun t => colIn S (t, x)) (Subtype.ext ?_)) <;>
        simp [endMap, BandMap.square, stackRightInMap, stackRightIn]
    · rw [hout, stackRight, collarLift_colOut]
      refine Prod.ext (Subtype.ext ?_) (congrArg (fun t => colOut S (t, y)) (Subtype.ext ?_)) <;>
        simp [endMap, BandMap.square, stackRightOutMap, stackRightOut]
      norm_num
    · rw [hcore _ p hp, stackRight, collarLift_core _ hp]
      exact Prod.ext (Subtype.ext (by simp [BandMap.bandIcc, stackRightInMap]; norm_num)) rfl
  · have h := hin s left x
    rw [colIn_zero] at h
    refine h.trans (Prod.ext (Subtype.ext ?_) ?_)
    · simp [endMap, BandMap.square]
    · refine (congrArg (fun t => colIn S (t, x)) (Subtype.ext ?_)).trans (colIn_zero x)
      simp [endMap, BandMap.square]
  · have h := hout s left y
    rw [colOut_zero] at h
    refine h.trans (Prod.ext (Subtype.ext ?_) ?_)
    · simp [endMap, BandMap.square]
    · refine (congrArg (fun t => colOut S (t, y)) (Subtype.ext ?_)).trans (colOut_zero y)
      simp [endMap, BandMap.square, P.isProfile.map_zero]

/-- **The shape of a cell stacked on a fold**, with the two ends of the product as the two halves
of the target. -/
theorem hasShape_stack {r : S.carrier ≃ₜ S'.carrier}
    {W : TwoBordism (BordismB.cylinder M) (glue S S')}
    {q : Icc (0 : ℝ) 1 × S.carrier → W.carrier} (hq : IsFoldMap r W q)
    (hr : ∀ t y, r (S.outCollar (t, y)) = S'.inCollar (t, y))
    (hr' : ∀ x, r (S.inCollar (halfLineMk 0, x)) = S'.outCollar (halfLineMk 0, x))
    {T : BordismB N N} {b : Class (BordismB.cylinder N) T}
    {Qb : CellShape (BordismB.cylinder N) T} (hb : HasShape b Qb)
    (Q : CellShape (BordismB.cylinder M) (glue S (glue T S'))) [T2Space Q.carrier]
    (J : Icc (0 : ℝ) 1 × S.carrier → Q.carrier) (k : Qb.carrier → Q.carrier)
    (hJ : Continuous J) (hk : Continuous k) (hJi : Injective J) (hki : Injective k)
    (hcover : range J ∪ range k = univ)
    (hmeet : ∀ a z, J a = k z → ∃ y, a.2 = S.outCollar (halfLineMk 0, y))
    (hdown : ∀ u y, J (downArm u, S.outCollar (halfLineMk 0, y)) = k (Qb.inSide (u, y)))
    (hbottom : ∀ u y, J (bottomArm u, S.outCollar (halfLineMk 0, y)) =
      k (Qb.src ((cylinderDiffeomorph N).symm (u, y))))
    (hup : ∀ u y, J (upArm u, S.outCollar (halfLineMk 0, y)) = k (Qb.outSide (u, y)))
    (hsrc : ∀ u x, Q.src ((cylinderDiffeomorph M).symm (u, x)) =
      J (bottomArm u, S.inCollar (halfLineMk 0, x)))
    (hin : ∀ u x, Q.inSide (u, x) = J (downArm u, S.inCollar (halfLineMk 0, x)))
    (hout : ∀ u x, Q.outSide (u, x) = J (upArm u, S.inCollar (halfLineMk 0, x)))
    (htL : ∀ p, Q.tgt (glueL S (glue T S') p) = J (left, p))
    (htM : ∀ z, Q.tgt (glueR S (glue T S') (glueL T S' z)) = k (Qb.tgt z))
    (htR : ∀ p, Q.tgt (glueR S (glue T S') (glueR T S' (r p))) = J (right, p)) :
    HasShape (Class.vcomp (Class.mk W) (Class.hglue (Class.id S) (Class.vcomp
      (Class.ofDiffeo (leftUnitDiffeo S' 1 one_pos).symm) (Class.hglue b (Class.id S'))))) Q := by
  obtain ⟨P, hP⟩ := exists_isSqueeze (M := M) S'
  obtain ⟨G, hGl, hGr, hGi, hGo⟩ := exists_homeomorph_squeeze (S := S) P
  let U : S'.carrier ≃ (glue (BordismB.cylinder N) S').carrier :=
    (leftUnitDiffeo S' 1 one_pos).toDiffeomorph.symm.toEquiv
  have hU : IsSqueeze P U := hP
  obtain ⟨hcl, hcf, hcr⟩ := continuous_stack (S := S) (T := P)
  -- the product with its lines squeezed
  let j : Icc (0 : ℝ) 1 × S.carrier → Q.carrier := J ∘ G.symm
  have hj : Continuous j := hJ.comp G.symm.continuous
  have hji : Injective j := hJi.comp G.symm.injective
  have hjl : ∀ p, j (stackLeft S P (right, p)) = J (left, p) := fun p =>
    congrArg J (G.symm_apply_eq.2 (hGl p).symm)
  have hjr : ∀ p, j (stackRight S (right, p)) = J (right, p) := fun p =>
    congrArg J (G.symm_apply_eq.2 (hGr p).symm)
  have hjo : ∀ s y, j (s, S.outCollar (halfLineMk 0, y)) = J (s, S.outCollar (halfLineMk 0, y)) :=
    fun s y => congrArg J (G.symm_apply_eq.2 (hGo s y).symm)
  have hjn : ∀ s x, j (s, S.inCollar (halfLineMk 0, x)) = J (s, S.inCollar (halfLineMk 0, x)) :=
    fun s x => congrArg J (G.symm_apply_eq.2 (hGi s x).symm)
  have hjm : ∀ a z, j a = k z → ∃ y, a.2 = S.outCollar (halfLineMk 0, y) := fun a z h => by
    obtain ⟨y, hy⟩ := hmeet _ _ h
    refine ⟨y, ?_⟩
    have e : G.symm a = ((G.symm a).1, S.outCollar (halfLineMk 0, y)) := Prod.ext rfl hy
    exact congrArg Prod.snd ((G.symm_apply_eq.1 e).trans (hGo _ y))
  -- the piece of the fold factors through the fold
  have hquot : Topology.IsQuotientMap q :=
    hq.continuous.isClosedMap.isQuotientMap hq.continuous hq.surjective
  let w : W.carrier → Q.carrier := fun z => j (stackFold S P (surjInv hq.surjective z))
  have hw : ∀ a, w (q a) = j (stackFold S P a) := fun a => congrArg j
    ((stackFold_eq_iff _ _).2 ((hq.eq_iff _ _).1 (surjInv_eq hq.surjective _)))
  have hwc : Continuous w := hquot.continuous_iff.2 ((hj.comp hcf).congr fun a => (hw a).symm)
  have hwi : Injective w := fun z z' h => by
    obtain ⟨a, rfl⟩ := hq.surjective z
    obtain ⟨a', rfl⟩ := hq.surjective z'
    rw [hw, hw] at h
    exact (hq.eq_iff _ _).2 ((stackFold_eq_iff _ _).1 (hji h))
  let jS : Icc (0 : ℝ) 1 × S.carrier → Q.carrier := fun c => j (stackLeft S P c)
  let k' : Icc (0 : ℝ) 1 × S'.carrier → Q.carrier := fun c => j (stackRight S (c.1, r.symm c.2))
  have hr₀ : ∀ y, r.symm (S'.inCollar (halfLineMk 0, y)) = S.outCollar (halfLineMk 0, y) :=
    fun y => r.symm_apply_eq.2 (hr _ y).symm
  refine HasShape.stack ⟨W, rfl, isShapeOf_shapeOf W⟩ hb Q w jS k k' hwc
    (hj.comp hcl) hk (hj.comp (hcr.comp (continuous_fst.prodMk
      (r.symm.continuous.comp continuous_snd)))) hwi (hji.comp injective_stackLeft) hki
    (fun c c' h => ?_) ?_ (fun u p x => ?_) (fun x u p => ?_)
    (fun c c' h => stackLeft_ne_stackRight _ _ (hji h)) (fun z hz => ?_) (fun p => ?_)
    (fun c => ?_) (fun p => ?_) (fun c => ?_) (fun p => (htL p).trans (hjl p).symm) htM
    (fun p => ?_) (fun u x => ?_) (fun u x => ?_) (fun u x => ?_) (fun u x => ?_)
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (injective_stackRight (hji h))
    exact Prod.ext e₁ (r.symm.injective e₂)
  · refine eq_univ_of_forall fun z => ?_
    rcases (hcover.symm ▸ mem_univ z : z ∈ range J ∪ range k) with ⟨c, rfl⟩ | hz
    · obtain ⟨c, rfl⟩ := G.symm.surjective c
      rcases stack_cover (T := P) c with (⟨d, rfl⟩ | ⟨d, rfl⟩) | ⟨d, rfl⟩
      · exact .inr (.inl ⟨d, rfl⟩)
      · exact .inl ⟨q d, hw d⟩
      · exact .inr (.inr (.inr ⟨(d.1, r d.2), by simp [k', j]⟩))
    · exact .inr (.inr (.inl hz))
  · constructor
    · intro h
      obtain ⟨y, hy⟩ := hjm _ _ h
      obtain rfl : p = _ := (stackLeft_snd_eq_out_iff (u, p) y).1 hy
      refine ⟨y, rfl, hki (h.symm.trans ?_)⟩
      simp only [jS, stackLeft_out, hjo, hdown]
    · rintro ⟨y, rfl, rfl⟩
      simp only [jS, stackLeft_out, hjo, hdown]
  · constructor
    · intro h
      obtain ⟨y, hy⟩ := hjm _ _ h.symm
      have hp : r.symm p = _ := (stackRight_snd_eq_out_iff (u, r.symm p) y).1 hy
      refine ⟨y, hki (h.trans ?_), (r.symm_apply_eq.1 hp).trans (hr _ y)⟩
      simp only [k', hp, stackRight_out, hjo, hup]
    · rintro ⟨y, rfl, rfl⟩
      simp only [k', hr₀, stackRight_out, hjo, hup]
  · obtain ⟨a, rfl⟩ := hq.surjective z
    rw [hw] at hz
    have key : ∀ c, stackFold S P a = stackFold S P c → q a = q c := fun c h =>
      (hq.eq_iff _ _).2 ((stackFold_eq_iff _ _).1 h)
    rcases hz with ⟨c, hc⟩ | ⟨x, hx⟩ | ⟨c, hc⟩
    · obtain ⟨p, hp, -⟩ := (stackFold_eq_left_iff a c).1 (hji hc).symm
      exact ⟨glueL S S' p, ((key _ hp).trans (hq.target_left p)).symm⟩
    · obtain ⟨y, hy⟩ := hjm _ _ hx.symm
      obtain ⟨p, u, -, hp⟩ := exists_of_stackFold_eq_out hr hU hy
      exact ⟨glueR S S' (r p), ((key _ hp).trans (hq.target_right p)).symm⟩
    · obtain ⟨p, p', -, hp, -⟩ := (stackFold_eq_right_iff hr hU a _).1 (hji hc).symm
      exact ⟨glueR S S' (r p), ((key _ hp).trans (hq.target_right p)).symm⟩
  · refine (congrArg w (hq.target_left p).symm).trans ((hw _).trans ?_)
    exact congrArg j ((stackFold_eq_left_iff _ _).2 ⟨p, rfl, rfl⟩)
  · obtain ⟨p, hp⟩ := r.surjective (leftUnitDiffeo S' 1 one_pos (glueL _ S' c))
    obtain ⟨⟨u, y⟩, rfl⟩ := (cylinderDiffeomorph N).symm.surjective c
    refine (congrArg (fun e => w ((shapeOf W).tgt (glueR S S' e))) hp.symm).trans ?_
    refine (congrArg w (hq.target_right p).symm).trans ((hw _).trans ?_)
    have hp' : U (r p) = glueL _ S' ((cylinderDiffeomorph N).symm (u, y)) := by
      rw [hp]; exact (leftUnitDiffeo S' 1 one_pos).toDiffeomorph.symm_apply_apply _
    rw [stackFold_of_squeezed hr hU hp', hjo, hbottom]
    rfl
  · obtain ⟨p₀, hp⟩ := r.surjective (leftUnitDiffeo S' 1 one_pos (glueR (BordismB.cylinder N) S' p))
    refine (congrArg (fun e => w ((shapeOf W).tgt (glueR S S' e))) hp.symm).trans ?_
    refine (congrArg w (hq.target_right p₀).symm).trans ((hw _).trans (congrArg j ?_))
    refine (stackFold_eq_right_iff hr hU _ _).2 ⟨p₀, r.symm p, ?_, rfl, rfl⟩
    rw [hp, r.apply_symm_apply]
    exact (leftUnitDiffeo S' 1 one_pos).toDiffeomorph.symm_apply_apply _
  · obtain ⟨⟨u, x⟩, rfl⟩ := (cylinderDiffeomorph M).symm.surjective c
    refine (hsrc u x).trans (Eq.trans ?_ (congrArg w (hq.source u x)))
    rw [hw, (stackFold_arms u x).2.1, hjn]
  · obtain ⟨p, rfl⟩ := r.surjective p
    refine (htR p).trans ((hjr p).symm.trans ?_)
    simp only [k', r.symm_apply_apply]
  · refine (hin _ x).trans (Eq.trans ?_ (congrArg w (hq.inSide u x)))
    rw [hw, (stackFold_arms u x).1, hjn]
  · refine (hin _ x).trans ?_
    simp only [jS, stackLeft_in, hjn]
  · refine (hout _ x).trans (Eq.trans ?_ (congrArg w (hq.outSide u x)))
    rw [hw, (stackFold_arms u x).2.2, hjn]
  · refine (hout _ x).trans ?_
    simp only [k', r.symm_apply_eq.2 (hr' x).symm, stackRight_in, hjn]

end FurtherProofs.PlanarBook
