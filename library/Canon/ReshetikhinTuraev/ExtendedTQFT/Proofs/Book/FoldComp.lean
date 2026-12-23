/-
Composites of folds.
-/
import Canon.Lemmas.BordismPresentation.Model.FoldExists.Exists
import Canon.Lemmas.BordismPresentation.Model.Rigidity.MateShape
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.FoldStack

/-!
# Composites of folds

A fold of a surface `S` with a fold of a surface `T` put into the seam of its target is a fold of
the gluing of `S` and `T`.

## Main definitions

* `PlanarBook.stackDiffeo`: the target of the composite, with the four halves regrouped.

## Main results

* `PlanarBook.exists_isFoldMap_of_hasShape`, `PlanarBook.exists_isCofoldMap_of_hasShape`: a class
  with the shape of a fold or of a cofold is the class of one.
* `PlanarBook.exists_isFoldMap_comp`: the composite of two folds.
-/

open scoped Manifold ContDiff
open Set Function BordismB BordismB.TwoBordism
open Manifold (halfLineMk)
open BordismPresentation.Model BordismPresentation.Fold BordismPresentation.Rigidity

noncomputable section

namespace FurtherProofs.PlanarBook

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

/-- A class with the shape of a fold is the class of a fold. -/
theorem exists_isFoldMap_of_hasShape {S : BordismB M N} {S' : BordismB N M}
    {r : S.carrier → S'.carrier} {a : Class (BordismB.cylinder M) (glue S S')}
    {Q : CellShape (BordismB.cylinder M) (glue S S')} {q : Icc (0 : ℝ) 1 × S.carrier → Q.carrier}
    (ha : HasShape a Q) (hq : IsFoldShape r Q q) : ∃ W p, Class.mk W = a ∧ IsFoldMap r W p := by
  obtain ⟨W, rfl, h, hs, ht, hi, ho⟩ := ha
  have key : ∀ {z w}, h w = z → h.symm z = w := fun e => h.symm_apply_eq.2 e.symm
  exact ⟨W, h.symm ∘ q, rfl, h.symm.continuous.comp hq.continuous,
    h.symm.surjective.comp hq.surjective,
    fun a b => h.symm.injective.eq_iff.trans (hq.eq_iff a b),
    fun p => key ((ht _).trans (hq.target_left p).symm),
    fun p => key ((ht _).trans (hq.target_right p).symm),
    fun u x => key ((hi _).trans (hq.inSide u x).symm),
    fun u x => key ((hs _).trans (hq.source u x).symm),
    fun u x => key ((ho _).trans (hq.outSide u x).symm)⟩

/-- A class with the shape of a cofold is the class of a cofold. -/
theorem exists_isCofoldMap_of_hasShape {S : BordismB M N} {S' : BordismB N M}
    {r : S.carrier → S'.carrier} {a : Class (glue S' S) (BordismB.cylinder N)}
    {Q : CellShape (glue S' S) (BordismB.cylinder N)} {q : Icc (0 : ℝ) 1 × S.carrier → Q.carrier}
    (ha : HasShape a Q) (hq : IsCofoldShape r Q q) :
    ∃ W p, Class.mk W = a ∧ IsCofoldMap r W p := by
  obtain ⟨W, rfl, h, hs, ht, hi, ho⟩ := ha
  have key : ∀ {z w}, h w = z → h.symm z = w := fun e => h.symm_apply_eq.2 e.symm
  exact ⟨W, h.symm ∘ q, rfl, h.symm.continuous.comp hq.continuous,
    h.symm.surjective.comp hq.surjective,
    fun a b => h.symm.injective.eq_iff.trans (hq.eq_iff a b),
    fun p => key ((hs _).trans (hq.source_left p).symm),
    fun p => key ((hs _).trans (hq.source_right p).symm),
    fun u x => key ((hi _).trans (hq.inSide u x).symm),
    fun u x => key ((ht _).trans (hq.target u x).symm),
    fun u x => key ((ho _).trans (hq.outSide u x).symm)⟩

variable (S : BordismB M N) (S' : BordismB N M) (T : BordismB N P) (T' : BordismB P N)

/-- The four halves of the target of a composite of folds, regrouped in pairs. -/
def stackDiffeo : CollarDiffeo (glue S (glue (glue T T') S')) (glue (glue S T) (glue T' S')) :=
  (glueDiffeo (CollarDiffeo.refl S) (assocDiffeo T T' S')).trans
    (assocDiffeo S T (glue T' S')).symm

variable {S S' T T'}

/-- The regrouped halves, one by one. -/
theorem stackDiffeo_symm :
    (∀ x, (stackDiffeo S S' T T').symm (glueL _ _ (glueL S T x)) = glueL S _ x) ∧
    (∀ x, (stackDiffeo S S' T T').symm (glueL _ _ (glueR S T x)) =
      glueR S _ (glueL _ S' (glueL T T' x))) ∧
    (∀ x, (stackDiffeo S S' T T').symm (glueR _ _ (glueL T' S' x)) =
      glueR S _ (glueL _ S' (glueR T T' x))) ∧
    ∀ x, (stackDiffeo S S' T T').symm (glueR _ _ (glueR T' S' x)) = glueR S _ (glueR _ S' x) := by
  have key : ∀ {z w}, stackDiffeo S S' T T' w = z → (stackDiffeo S S' T T').symm z = w :=
    fun e => e ▸ CollarDiffeo.symm_apply_apply _ _
  refine ⟨fun x => key ?_, fun x => key ?_, fun x => key ?_, fun x => key ?_⟩ <;>
    simp only [stackDiffeo, CollarDiffeo.trans_apply, glueDiffeo_glueL, glueDiffeo_glueR,
      CollarDiffeo.refl_apply, assocDiffeo_left, assocDiffeo_middle, assocDiffeo_right]
  · rw [← assocDiffeo_left S T (glue T' S') x, CollarDiffeo.symm_apply_apply]
  · rw [← assocDiffeo_middle S T (glue T' S') x, CollarDiffeo.symm_apply_apply]
  · rw [← assocDiffeo_right S T (glue T' S'), CollarDiffeo.symm_apply_apply]
  · rw [← assocDiffeo_right S T (glue T' S'), CollarDiffeo.symm_apply_apply]

/-- The points of the gluing of `S` and `T` matched with those of the gluing of their copies. -/
theorem exists_homeomorph_glue (r : S.carrier ≃ₜ S'.carrier) (r' : T.carrier ≃ₜ T'.carrier)
    (hr : ∀ y, r (S.outCollar (halfLineMk 0, y)) = S'.inCollar (halfLineMk 0, y))
    (hr' : ∀ y, r' (T.inCollar (halfLineMk 0, y)) = T'.outCollar (halfLineMk 0, y)) :
    ∃ R : (glue S T).carrier ≃ₜ (glue T' S').carrier,
      (∀ x, R (glueL S T x) = glueR T' S' (r x)) ∧ ∀ x, R (glueR S T x) = glueL T' S' (r' x) := by
  have h := isGluing_glueL_glueR S T
  have h' := isGluing_glueL_glueR T' S'
  exact exists_homeomorph_paste r r' h.continuous_left h.continuous_right h.injective_left
    h.injective_right h.range_union h.eq_iff h'.continuous_right h'.continuous_left
    h'.injective_right h'.injective_left ((union_comm _ _).trans h'.range_union)
    (fun a b => eq_comm.trans ((h'.eq_iff b a).trans (exists_congr fun _ => and_comm))) hr hr'

/-- **The composite of two folds is a fold.** -/
theorem exists_isFoldMap_comp [Nonempty (M.carrier ⊕ P.carrier)] {r : S.carrier ≃ₜ S'.carrier}
    (hr : ∀ t y, r (S.outCollar (t, y)) = S'.inCollar (t, y))
    (hr' : ∀ x, r (S.inCollar (halfLineMk 0, x)) = S'.outCollar (halfLineMk 0, x))
    {r' : T.carrier ≃ₜ T'.carrier}
    (hs : ∀ y, r' (T.inCollar (halfLineMk 0, y)) = T'.outCollar (halfLineMk 0, y))
    {W : TwoBordism (BordismB.cylinder M) (glue S S')}
    {q : Icc (0 : ℝ) 1 × S.carrier → W.carrier} (hq : IsFoldMap r W q)
    {V : TwoBordism (BordismB.cylinder N) (glue T T')}
    {p : Icc (0 : ℝ) 1 × T.carrier → V.carrier} (hp : IsFoldMap r' V p)
    {R : (glue S T).carrier → (glue T' S').carrier}
    (hRl : ∀ x, R (glueL S T x) = glueR T' S' (r x))
    (hRr : ∀ x, R (glueR S T x) = glueL T' S' (r' x)) :
    ∃ X f, Class.mk X = Class.vcomp (Class.vcomp (Class.mk W) (Class.hglue (Class.id S)
      (Class.vcomp (Class.ofDiffeo (leftUnitDiffeo S' 1 one_pos).symm)
        (Class.hglue (Class.mk V) (Class.id S'))))) (Class.ofDiffeo (stackDiffeo S S' T T')) ∧
      IsFoldMap R X f := by
  obtain ⟨W₀, q₀, h₀⟩ := exists_isFoldMap (glue S T)
  have hg := isGluing_glueL_glueR S T
  have hseam : ∀ y, glueL S T (S.outCollar (halfLineMk 0, y)) =
      glueR S T (T.inCollar (halfLineMk 0, y)) := hg.seam
  have hout : ∀ x z, glueL S T x ≠ (glue S T).outCollar (halfLineMk 0, z) := fun x z h =>
    hg.left_not_mem_outSeam x ((mem_image_collar_zero_iff _ _).2 ⟨z, h⟩)
  have hoz : ∀ z, (glue S T).outCollar (halfLineMk 0, z) =
      glueR S T (T.outCollar (halfLineMk 0, z)) := fun z => (hg.outCollar_zero z).symm
  have hiz : ∀ x, (glue S T).inCollar (halfLineMk 0, x) =
      glueL S T (S.inCollar (halfLineMk 0, x)) := fun x => (hg.inCollar_zero x).symm
  -- the two parts of the fold of the gluing
  let J : Icc (0 : ℝ) 1 × S.carrier → W₀.carrier := fun a => q₀ (a.1, glueL S T a.2)
  have hJ : Continuous J := h₀.continuous.comp
    (continuous_fst.prodMk (hg.continuous_left.comp continuous_snd))
  have hJi : Injective J := fun a b h => by
    rcases (h₀.eq_iff _ _).1 h with e | ⟨z, e, -⟩
    · exact Prod.ext (congrArg Prod.fst e :) (hg.injective_left (congrArg Prod.snd e :))
    · exact (hout _ _ e).elim
  obtain ⟨k, hk, hki, hkp⟩ := exists_lift hp.continuous hp.surjective
    (φ := fun a => q₀ (a.1, glueR S T a.2))
    (h₀.continuous.comp (continuous_fst.prodMk (hg.continuous_right.comp continuous_snd)))
    fun a b => by
      rw [hp.eq_iff, h₀.eq_iff]
      refine or_congr ⟨fun e => e ▸ rfl, fun e => Prod.ext (congrArg Prod.fst e :)
        (hg.injective_right (congrArg Prod.snd e :))⟩ (exists_congr fun z => and_congr ?_ ?_) <;>
        rw [hoz, hg.injective_right.eq_iff]
  -- the target
  let g := (isGluing_glueL_glueR (glue T T') S').desc
    (fun z => k (V.targetCollar (halfLineMk 0, z))) fun x => J (right, r.symm x)
  have hgL : ∀ z, g (glueL _ S' z) = k (V.targetCollar (halfLineMk 0, z)) :=
    IsGluing.desc_left _ _ _
  have hgR : ∀ x, g (glueR _ S' x) = J (right, r.symm x) := by
    refine IsGluing.desc_right _ fun y => ?_
    rw [← (isGluing_glueL_glueR T T').outCollar_zero y, ← hs y, ← hp.target_right, hkp,
      r.symm_apply_eq.2 (hr _ y).symm]
    exact congrArg (fun x => q₀ (right, x)) (hseam y).symm
  let t := (isGluing_glueL_glueR S (glue (glue T T') S')).desc (fun x => J (left, x)) g
  have htL : ∀ x, t (glueL S _ x) = J (left, x) := IsGluing.desc_left _ _ _
  have htR : ∀ z, t (glueR S _ z) = g z := by
    refine IsGluing.desc_right _ fun y => ?_
    rw [← (isGluing_glueL_glueR (glue T T') S').inCollar_zero, hgL,
      ← (isGluing_glueL_glueR T T').inCollar_zero y, ← hp.target_left, hkp]
    exact congrArg (fun x => q₀ (left, x)) (hseam y)
  let Q : CellShape (BordismB.cylinder M) (glue S (glue (glue T T') S')) :=
    { carrier := W₀.carrier
      src := fun c => J (bottomArm (cylinderDiffeomorph M c).1,
        S.inCollar (halfLineMk 0, (cylinderDiffeomorph M c).2))
      tgt := t
      inSide := fun c => J (downArm c.1, S.inCollar (halfLineMk 0, c.2))
      outSide := fun c => J (upArm c.1, S.inCollar (halfLineMk 0, c.2)) }
  have : T2Space Q.carrier := inferInstanceAs (T2Space W₀.carrier)
  have hQ := hasShape_stack hq hr hr' ⟨V, rfl, isShapeOf_shapeOf V⟩ Q J k hJ hk hJi hki
    (eq_univ_of_forall fun z => ?_) (fun a z h => ?_)
    (fun u y => (congrArg (fun x => q₀ (downArm u, x)) (hseam y)).trans
      ((hkp _).symm.trans (congrArg k (hp.inSide u y))))
    (fun u y => (congrArg (fun x => q₀ (bottomArm u, x)) (hseam y)).trans
      ((hkp _).symm.trans (congrArg k (hp.source u y))))
    (fun u y => (congrArg (fun x => q₀ (upArm u, x)) (hseam y)).trans
      ((hkp _).symm.trans (congrArg k (hp.outSide u y))))
    (fun u x => by simp only [Q, Diffeomorph.apply_symm_apply]) (fun _ _ => rfl) (fun _ _ => rfl)
    htL (fun z => (htR _).trans (hgL z))
    (fun x => (htR _).trans ((hgR _).trans (by rw [r.symm_apply_apply])))
  · obtain ⟨s₁, s₂, s₃, s₄⟩ := stackDiffeo_symm (S := S) (S' := S') (T := T) (T' := T')
    refine exists_isFoldMap_of_hasShape (hQ.vcomp_ofDiffeo (stackDiffeo S S' T T'))
      (q := q₀) ⟨h₀.continuous, h₀.surjective, h₀.eq_iff, fun x => ?_, fun x => ?_, fun u x => ?_,
        fun u x => ?_, fun u x => ?_⟩
    · rcases glue_cases S T x with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact ((congrArg t (s₁ x)).trans (htL x)).symm
      · refine ((congrArg t (s₂ x)).trans ((htR _).trans ((hgL _).trans ?_))).symm
        rw [← hp.target_left, hkp]
    · rcases glue_cases S T x with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · refine Eq.symm ((congrArg (fun z => t ((stackDiffeo S S' T T').symm (glueR _ _ z)))
          (hRl x)).trans ((congrArg t (s₄ _)).trans ((htR _).trans ((hgR _).trans ?_))))
        rw [r.symm_apply_apply]
      · refine Eq.symm ((congrArg (fun z => t ((stackDiffeo S S' T T').symm (glueR _ _ z)))
          (hRr x)).trans ((congrArg t (s₃ _)).trans ((htR _).trans ((hgL _).trans ?_))))
        rw [← hp.target_right, hkp]
    · exact congrArg (fun x => q₀ (downArm u, x)) (hiz x)
    · refine (congrArg (fun x => q₀ (bottomArm u, x)) (hiz x)).trans ?_
      show _ = Q.src _
      simp only [Q, Diffeomorph.apply_symm_apply, J]
    · exact congrArg (fun x => q₀ (upArm u, x)) (hiz x)
  · obtain ⟨⟨s, x⟩, rfl⟩ := h₀.surjective z
    rcases glue_cases S T x with ⟨x, rfl⟩ | ⟨x, rfl⟩
    exacts [.inl ⟨(s, x), rfl⟩, .inr ⟨p (s, x), hkp _⟩]
  · obtain ⟨b, rfl⟩ := hp.surjective z
    rw [hkp] at h
    rcases (h₀.eq_iff _ _).1 h with e | ⟨z, e, -⟩
    · obtain ⟨y, hy, -⟩ := (hg.eq_iff _ _).1 (congrArg Prod.snd e :)
      exact ⟨y, hy⟩
    · exact (hout _ _ e).elim

end FurtherProofs.PlanarBook
