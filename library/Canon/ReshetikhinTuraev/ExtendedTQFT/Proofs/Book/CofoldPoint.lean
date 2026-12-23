/-
Cofolds which are smooth at a point.
-/
import Canon.Lemmas.BordismPresentation.Model.CollarInset
import Canon.Lemmas.BordismPresentation.Model.FoldExists.Exists
import Canon.Lemmas.BordismPresentation.Model.TimeReverseLaws
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Topology.CylinderBall

/-!
# Cofolds which are smooth at a point

A cofold of a surface `S` without outgoing end is a quotient map of `[0, 1] × S`, which need not
be smooth anywhere.  Straightened along the collar of the source, it is a local diffeomorphism at
a point over any given point of `S` off the collar of the incoming end, and there it reverses
orientation.

## Main results

* `FurtherProofs.PlanarBook.isLocalDiffeomorphAt_foldMap`: the standard fold off the collars.
* `FurtherProofs.PlanarBook.exists_isCofoldMap_isLocalDiffeomorphAt`: a cofold which is smooth
  at a point.
-/

open Set Function Filter Topology BordismB BordismPresentation
open Manifold (halfLineMk halfLineCoord)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.PlanarBook

section Comp

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {A B C : Type*} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I 1 A]
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold I 1 B]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I 1 C]
  {o : Manifold.Orientation I A} {oB : Manifold.Orientation I B} {oC : Manifold.Orientation I C}

/-- If `ψ ∘ j = j'` near `w`, where the local diffeomorphism `j` reverses orientation and `j'`
preserves it, then `ψ` is near `j w` a local diffeomorphism which reverses orientation. -/
theorem eventually_reverses_of_comp_eq {j : A → B} {j' : A → C} {ψ : B → C} {w : A}
    (hj : IsLocalDiffeomorphAt I I ∞ j w) (hj' : IsLocalDiffeomorphAt I I ∞ j' w)
    (ho : o.PreservesAt (-oB) j w) (ho' : o.PreservesAt oC j' w)
    (h : ∀ᶠ u in 𝓝 w, ψ (j u) = j' u) :
    ∀ᶠ x in 𝓝 (j w), IsLocalDiffeomorphAt I I ∞ ψ x ∧ oB.PreservesAt (-oC) ψ x := by
  have hψ := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq hj hj' h
  have hψo := Manifold.Orientation.preservesAt_neg_left_iff.1
    (ho.of_comp_right (ho'.congr_of_eventuallyEq (h.mono fun _ h => h.symm))
      (hψ.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp)))
  refine Eventually.and ?_ (hψo.eventually (hψ.contMDiffAt.of_le (by simp)))
  obtain ⟨Φ, hx, hΦ⟩ := hψ
  exact eventually_of_mem (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, hΦ⟩

end Comp

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- Off the two collars the standard fold of a bordism is a local diffeomorphism which reverses
orientation. -/
theorem isLocalDiffeomorphAt_foldMap (S : BordismB M N) [Nonempty (M.carrier ⊕ N.carrier)]
    {f g : ℝ × ℝ → ℝ × ℝ} (hf : Fold.IsEdgeFill f) (hg : Fold.IsMidFill g) {p : S.carrier}
    (hi : p ∉ range S.inCollar) (ho : p ∉ range S.outCollar) (s : Icc (0 : ℝ) 1) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
        (Fold.foldMap S hf hg) (s, p) ∧
      ((Manifold.Orientation.icc 0 1).prod S.orientation).PreservesAt (-Fold.foldOrientation S)
        (Fold.foldMap S hf hg) (s, p) := by
  have hb : Fold.bulk S ∈ 𝓝 p := by
    refine mem_of_superset (((Manifold.isClosed_image_halfLineCoord_le
      S.isLocalDiffeomorph_inCollar.contMDiff.continuous (collarProfileInv (5 / 16))).union
      (Manifold.isClosed_image_halfLineCoord_le
        S.isLocalDiffeomorph_outCollar.contMDiff.continuous
        (Real.tan (Real.pi / 8)))).isOpen_compl.mem_nhds fun h => h.elim
          (fun h => hi (image_subset_range _ _ h)) fun h => ho (image_subset_range _ _ h))
      (compl_subset_compl.2 (union_subset_union ?_ ?_))
    exacts [image_mono fun q (h : halfLineCoord q.1 < _) => h.le,
      image_mono fun q (h : halfLineCoord q.1 < _) => h.le]
  let F := segmentFlip.prodCongr (CollarDiffeo.refl S).toDiffeomorph
  let z : Fold.foldCore S :=
    ⟨(unitInterval.symm s, p), Fold.mem_foldCore_of_mem_bulk S (mem_of_mem_nhds hb) _⟩
  have hz : (F ∘ Subtype.val) z = (s, p) := Prod.ext (Subtype.ext (by simp [F, z])) rfl
  have hval := Manifold.isLocalDiffeomorph_subtype_val (I := (𝓡∂ 1).prod (𝓡∂ (m + 1))) (n := ∞)
    (Fold.foldCore S) z
  have key : ∀ᶠ u in 𝓝 z, Fold.foldMap S hf hg ((F ∘ Subtype.val) u) = Fold.foldMid S u := by
    filter_upwards [(continuous_snd.comp continuous_subtype_val).continuousAt hb] with u hu
    exact (Fold.foldMap_bulk S hf hg (segmentFlip u.1.1) (p := u.1.2) hu).trans
      (congrArg _ (Subtype.ext (Prod.ext (Subtype.ext (by simp)) rfl)))
  rw [← hz]
  exact (eventually_reverses_of_comp_eq (hval.comp _ _ (F.isLocalDiffeomorph z.1))
    (Fold.isLocalDiffeomorph_foldMid S z) (Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.neg_preserves_iff.1 (preserves_flip_prodCongr (.refl S)) z.1)
      (Manifold.Orientation.restrictOpens_preserves _ _ z)
      ((F.isLocalDiffeomorph z.1).mdifferentiableAt (by simp))
      (hval.mdifferentiableAt (by simp))) (Fold.preserves_foldMid S z) key).self_of_nhds

variable {S : BordismB M (.empty m)} {S' : BordismB (.empty m) M}

/-- **A cofold may be taken smooth at a point**, and there it reverses orientation. -/
theorem exists_isCofoldMap_isLocalDiffeomorphAt [Nonempty M.carrier]
    {r : S.carrier → S'.carrier} (hr : Surjective r)
    {W : TwoBordism (glue S' S) (BordismB.cylinder (.empty m))}
    {q : Icc (0 : ℝ) 1 × S.carrier → W.carrier} (hq : Fold.IsCofoldMap r W q) {p₀ : S.carrier}
    (hp₀ : p₀ ∉ range S.inCollar) :
    ∃ q', Fold.IsCofoldMap r W q' ∧ ∃ t, t ≠ Fold.left ∧ t ≠ Fold.right ∧
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ q' (t, p₀) ∧
      ((Manifold.Orientation.icc 0 1).prod S.orientation).PreservesAt (-W.orientation) q'
        (t, p₀) := by
  obtain ⟨f, hf⟩ := Fold.exists_isEdgeFill
  obtain ⟨g, hg⟩ := Fold.exists_isMidFill
  let T := BordismB.reverse S
  have : Nonempty ((ClosedOrientedManifold.empty m).carrier ⊕ M.carrier) := inferInstance
  let X := Fold.foldBordism T
  let q₁ : Icc (0 : ℝ) 1 × S.carrier → X.carrier := Fold.foldMap T hf hg
  have hq₁ : Continuous q₁ := Fold.continuous_foldMap T hf hg
  -- the given cofold and the standard one have the same identifications
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_of_apply_eq_iff hq₁ hq.continuous
    (Fold.surjective_foldMap T hf hg) hq.surjective
    fun a b => (Fold.foldMap_eq_iff T hf hg a b).trans (hq.eq_iff a b).symm
  have hL : ∀ p, ψ (X.targetCollar (halfLineMk 0, glueL T T.reverse p)) =
      W.sourceCollar (halfLineMk 0, glueL S' S (r p)) := fun p =>
    (congrArg ψ (Fold.foldMap_left T hf hg p).symm).trans ((hψ _).trans (hq.source_left p))
  have hR : ∀ p, ψ (X.targetCollar (halfLineMk 0, glueR T T.reverse p)) =
      W.sourceCollar (halfLineMk 0, glueR S' S p) := fun p =>
    (congrArg ψ (Fold.foldMap_right T hf hg p).symm).trans ((hψ _).trans (hq.source_right p))
  -- the two boundary surfaces are homeomorphic
  have hρ : ∀ y, ∃ y', ψ (X.targetCollar (halfLineMk 0, y)) =
      W.sourceCollar (halfLineMk 0, y') := by
    intro y
    rcases (isGluing_glueL_glueR T T.reverse).2.2.1.1.ge (mem_univ y) with ⟨p, rfl⟩ | ⟨p, rfl⟩
    exacts [⟨_, hL p⟩, ⟨_, hR p⟩]
  choose ρ hρ using hρ
  have hW : IsEmbedding fun y => W.sourceCollar (halfLineMk 0, y) :=
    W.forget.isOpenEmbedding_sourceCollar.isEmbedding.comp (isEmbedding_prodMkRight _)
  have hρR : ∀ p, ρ (glueR T T.reverse p) = glueR S' S p := fun p =>
    hW.injective ((hρ _).symm.trans (hR p))
  have hρc : Continuous ρ := hW.continuous_iff.2 ((ψ.continuous.comp
    (X.forget.isOpenEmbedding_targetCollar.continuous.comp (.prodMk_right _))).congr hρ)
  have hρb : Bijective ρ := by
    refine ⟨fun y y' h => ?_, fun y => ?_⟩
    · have h' := ψ.injective ((hρ y).trans
        ((congrArg (fun y => W.sourceCollar (halfLineMk 0, y)) h).trans (hρ y').symm))
      exact (Prod.ext_iff.1 (X.injective_targetCollar h')).2
    · rcases (isGluing_glueL_glueR S' S).2.2.1.1.ge (mem_univ y) with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · obtain ⟨p, rfl⟩ := hr p
        exact ⟨_, hW.injective ((hρ _).symm.trans (hL p))⟩
      · exact ⟨_, hρR p⟩
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ρ hρb) hρc
  -- the homeomorphism, straightened along the collar
  obtain ⟨ψ₁, hψ₁, -⟩ := exists_homeomorph_collar_eq X.forget.isOpenEmbedding_targetCollar
    (W.forget.isOpenEmbedding_sourceCollar.comp (IsOpenEmbedding.id.prodMap e.isOpenEmbedding)) ψ
    hρ one_pos
  have h₁ : ∀ y, ψ₁ (X.targetCollar (halfLineMk 0, y)) = ψ (X.targetCollar (halfLineMk 0, y)) :=
    fun y => (hψ₁ (halfLineMk 0, y) (by simp)).trans (hρ y).symm
  refine ⟨ψ₁ ∘ q₁, ⟨ψ₁.continuous.comp hq₁, ψ₁.surjective.comp (Fold.surjective_foldMap T hf hg),
    fun a b => ψ₁.injective.eq_iff.trans (Fold.foldMap_eq_iff T hf hg a b),
    fun p => (congrArg ψ₁ (Fold.foldMap_left T hf hg p)).trans ((h₁ _).trans (hL p)),
    fun p => (congrArg ψ₁ (Fold.foldMap_right T hf hg p)).trans ((h₁ _).trans (hR p)),
    fun _ y => isEmptyElim y, fun _ y => isEmptyElim y, fun _ y => isEmptyElim y⟩, ?_⟩
  -- near the second half of the source both collars are smooth
  let k : S.carrier → (glue T T.reverse).carrier := glueR T T.reverse
  have hk : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ k p₀ ∧
      S.orientation.PreservesAt (glue T T.reverse).orientation k p₀ := by
    have h := (isGluing_glueL_glueR T T.reverse).2.2.2.2.1 p₀
      fun h => hp₀ (image_subset_range _ _ h)
    rwa [show T.reverse.orientation = S.orientation from Manifold.Orientation.neg_neg _] at h
  have hk' := (isGluing_glueL_glueR S' S).2.2.2.2.1 p₀ fun h => hp₀ (image_subset_range _ _ h)
  have hid : IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ id (halfLineMk 0) :=
    (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph _
  have hnear := eventually_reverses_of_comp_eq (ψ := ψ₁) (oB := X.orientation)
    (oC := W.orientation) (w := (halfLineMk 0, p₀))
    ((hid.prodMap hk.1).comp _ _ (X.isLocalDiffeomorph_targetCollar _))
    ((hid.prodMap hk'.1).comp _ _ (W.isLocalDiffeomorph_sourceCollar _))
    ((X.reverses_targetCollar _).comp
      (Manifold.Orientation.PreservesAt.prodMap (halfLine.preservesAt_id _) hk.2
        (hid.mdifferentiableAt (by simp)) (hk.1.mdifferentiableAt (by simp)))
      ((X.isLocalDiffeomorph_targetCollar _).mdifferentiableAt (by simp))
      ((hid.prodMap hk.1).mdifferentiableAt (by simp)))
    ((W.preserves_sourceCollar _).comp
      (Manifold.Orientation.PreservesAt.prodMap (halfLine.preservesAt_id _) hk'.2
        (hid.mdifferentiableAt (by simp)) (hk'.1.mdifferentiableAt (by simp)))
      ((W.isLocalDiffeomorph_sourceCollar _).mdifferentiableAt (by simp))
      ((hid.prodMap hk'.1).mdifferentiableAt (by simp)))
    (by
      filter_upwards [(isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
        continuous_const).mem_nhds (show halfLineCoord (halfLineMk 0) < 1 by simp)] with u hu
      exact (hψ₁ _ (show halfLineCoord u.1 < 1 from hu).le).trans
        (congrArg (fun y => W.sourceCollar (u.1, y)) (hρR u.2)))
  -- so the point may be taken near the end of the segment
  have hlim := (hq₁.comp (Continuous.prodMk_left p₀)).tendsto Fold.right
  rw [show (q₁ ∘ fun t => (t, p₀)) Fold.right = _ from Fold.foldMap_right T hf hg p₀] at hlim
  obtain ⟨t, ⟨ht, htl⟩, htr⟩ := ((((hlim.eventually hnear).and (isOpen_ne.mem_nhds
    (show Fold.right ≠ Fold.left by simp))).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := {Fold.right}ᶜ))).exists
  obtain ⟨hd, ho⟩ := isLocalDiffeomorphAt_foldMap T hf hg (p := p₀)
    (fun ⟨x, _⟩ => isEmptyElim x.2) hp₀ t
  refine ⟨t, htl, htr, hd.comp _ _ ht.1, Manifold.Orientation.PreservesAt.comp (f := q₁) ht.2 ?_
    (ht.1.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))⟩
  have ho' : ((Manifold.Orientation.icc 0 1).prod (-S.orientation)).PreservesAt (-X.orientation)
    q₁ (t, p₀) := ho
  rw [Manifold.Orientation.prod_neg] at ho'
  exact Manifold.Orientation.preservesAt_neg_neg_iff.1 ho'

end FurtherProofs.PlanarBook
