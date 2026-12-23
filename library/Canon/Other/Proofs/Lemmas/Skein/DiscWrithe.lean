import Canon.Other.Proofs.Lemmas.Manifold.Marked.Disc
import Canon.Other.Proofs.Lemmas.Manifold.Open.Immersion
import Canon.Other.Proofs.Lemmas.Manifold.SmoothDisc.Smoothness
import Canon.Other.Proofs.Lemmas.Skein.DiscCircle
import Canon.Other.Proofs.Lemmas.Skein.SpaceWindow
import Canon.Other.Proofs.Lemmas.Skein.Stated.HalfPlaneLoops
import Canon.Other.Proofs.Lemmas.Skein.Stated.Invariants
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Form
import Canon.Other.Proofs.Skein.Stated.Algebra

/-!
# The thickened disc in space and its skein functional at `A² = -1`

The disc lies in the plane, so a stated tangle without arcs over a marked disc is a framed link in
space. The sum over directions of `A` to the writhe, extended by zero to tangles with arcs,
respects the Kauffman relations at `A² = -1`. Vertical links in a slab of space give tangles over
the middle of the disc.
-/

noncomputable section

open Set Module Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein.DiscWrithe

open SmoothDisc WritheForm
open FrameParity (E3)

variable {P : Finset SmoothDisc}

/-- The plane and a line, in space. -/
def coordMap : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] E3 := LinearMap.toContinuousLinearMap
  { toFun := fun q => !₂[q.1 0, q.1 1, q.2]
    map_add' := fun a b => by ext k; fin_cases k <;> simp
    map_smul' := fun c a => by ext k; fin_cases k <;> simp }

lemma coordMap_apply (q : EuclideanSpace ℝ (Fin 2) × ℝ) : coordMap q = !₂[q.1 0, q.1 1, q.2] := rfl

lemma coordMap_injective : Function.Injective coordMap := fun a b h => by
  simp only [coordMap_apply] at h
  refine Prod.ext (plane_ext ?_ ?_) ?_
  · simpa using congrArg (fun v : E3 => v 0) h
  · simpa using congrArg (fun v : E3 => v 1) h
  · simpa using congrArg (fun v : E3 => v 2) h

lemma injective_mfderiv_val (z : SmoothDisc) :
    Function.Injective (mfderiv (𝓡∂ 2) (𝓡 2) SmoothDisc.val z) := by
  have hz := mem_chartDomain_chartIndex z
  have hw := chartFun_mem hz
  have h0 := chartFun_nonneg hz
  have hwI : chartFun (chartIndex z) z.val ∈ range (𝓡∂ 2) := by
    rw [range_modelWithCornersEuclideanHalfSpace]; exact h0
  have he : writtenInExtChartAt (𝓡∂ 2) (𝓡 2) z SmoothDisc.val
      =ᶠ[𝓝[range (𝓡∂ 2)] chartFun (chartIndex z) z.val] chartInv (chartIndex z) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_chartImage _).mem_nhds hw),
      self_mem_nhdsWithin] with u hu₁ hu
    rw [range_modelWithCornersEuclideanHalfSpace] at hu
    exact chart_symm_val hu₁ hu
  rw [((contMDiff_val z).mdifferentiableAt (by simp)).mfderiv, coe_extChartAt hz,
    he.fderivWithin_eq_of_mem hwI,
    (hasUnitJacobian_chartInv hw).1.fderivWithin ((𝓡∂ 2).uniqueDiffOn.uniqueDiffWithinAt hwI)]
  refine (LinearMap.ker_eq_bot (f := (fderiv ℝ (chartInv (chartIndex z))
    (chartFun (chartIndex z) z.val)).toLinearMap)).1 (by_contra fun hk => ?_)
  have h1 := LinearMap.det_eq_zero_iff_ker_ne_bot.2 hk
  rw [(hasUnitJacobian_chartInv hw).2] at h1
  exact one_ne_zero h1

/-- A point of the punctured disc as a point of the disc. -/
def discPoint (x : (discSurface P).punctured) : SmoothDisc := x.1

/-- A point of the punctured disc as a point of the plane. -/
def planeVal (x : (discSurface P).punctured) : EuclideanSpace ℝ (Fin 2) :=
  SmoothDisc.val (discPoint x)

/-- A point over the punctured disc, in space. -/
def spaceMap (p : (discSurface P).punctured × ℝ) : E3 :=
  coordMap (planeVal p.1, p.2)

lemma contMDiff_discPoint : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (discPoint (P := P)) :=
  contMDiff_subtype_val

lemma contMDiff_planeVal : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ (planeVal (P := P)) :=
  contMDiff_val.comp contMDiff_discPoint

lemma planeVal_injective : Function.Injective (planeVal (P := P)) := fun _ _ h =>
  Subtype.ext (val_injective h)

lemma contMDiff_spaceMap : ContMDiff thickeningModel (𝓡 3) ∞ (spaceMap (P := P)) :=
  coordMap.contMDiff.comp
    ((contMDiff_planeVal.comp contMDiff_fst).prodMk_space contMDiff_snd)

lemma spaceMap_injective : Function.Injective (spaceMap (P := P)) := fun p q h => by
  have h' := coordMap_injective h
  exact Prod.ext (planeVal_injective (Prod.ext_iff.1 h').1) (Prod.ext_iff.1 h').2

lemma injective_mfderiv_planeVal (x : (discSurface P).punctured) :
    Function.Injective (mfderiv (𝓡∂ 2) (𝓡 2) planeVal x) := by
  have hs : Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) discPoint x) :=
    ((discSurface P).orientation.isOrientationPreserving_restrict
      (discSurface P).punctured x).bijective.injective
  intro a b h
  have e := fun u => mfderiv_comp_apply (f := discPoint) (g := SmoothDisc.val) x
    ((contMDiff_val _).mdifferentiableAt (by simp))
    (contMDiff_discPoint.mdifferentiableAt (by simp)) u
  exact hs (injective_mfderiv_val _ ((e a).symm.trans (h.trans (e b))))

lemma mfderiv_spaceMap (p : (discSurface P).punctured × ℝ) (w : EuclideanSpace ℝ (Fin 2) × ℝ) :
    mfderiv thickeningModel (𝓡 3) spaceMap p w =
      coordMap (mfderiv (𝓡∂ 2) (𝓡 2) planeVal p.1 w.1, w.2) := by
  have h₁ := (coordMap.comp (ContinuousLinearMap.inl ℝ _ ℝ)).hasMFDerivAt.comp p
    ((contMDiff_planeVal.mdifferentiableAt (n := ∞) (by simp)).hasMFDerivAt.comp p
      (hasMFDerivAt_fst (I := 𝓡∂ 2) (I' := 𝓘(ℝ)) p))
  have h₂ := (coordMap.comp (ContinuousLinearMap.inr ℝ _ ℝ)).hasMFDerivAt.comp p
    (hasMFDerivAt_snd (I := 𝓡∂ 2) (I' := 𝓘(ℝ)) p)
  have e : (spaceMap (P := P)) =
      (coordMap.comp (ContinuousLinearMap.inl ℝ _ ℝ)) ∘ planeVal ∘ Prod.fst +
        (coordMap.comp (ContinuousLinearMap.inr ℝ _ ℝ)) ∘ Prod.snd := funext fun q => by
    simp [spaceMap, ← map_add]
  rw [e, (h₁.add h₂).mfderiv]
  refine (map_add coordMap _ _).symm.trans (congrArg coordMap ?_)
  exact Prod.ext (add_zero _) (zero_add _)

lemma injective_mfderiv_spaceMap (p : (discSurface P).punctured × ℝ) :
    Function.Injective (mfderiv thickeningModel (𝓡 3) spaceMap p) := fun a b h => by
  erw [mfderiv_spaceMap, mfderiv_spaceMap] at h
  have h' := coordMap_injective h
  exact Prod.ext (injective_mfderiv_planeVal p.1 (Prod.ext_iff.1 h').1) (Prod.ext_iff.1 h').2

/-! ### The functional -/

/-- The loops of a stated tangle over the disc, as a framed link in space. -/
def spaceLink (α : StatedTangle (discSurface P).punctured) : FramedLink (𝓡 3) E3 :=
  α.closedPart.map contMDiff_spaceMap spaceMap_injective injective_mfderiv_spaceMap

variable {R : Type*} [CommRing R] {ι : Rˣ}

/-- The writhe sum of the link in space of a tangle without arcs, and `0` on tangles with arcs. -/
def closedWeight (ι : Rˣ) (α : StatedTangle (discSurface P).punctured) : R :=
  if α.numArcs = 0 then writheSum (spaceLink α) ι else 0

lemma closedWeight_eq_of_isotopyStep {α β : StatedTangle (discSurface P).punctured}
    (h : StatedTangle.IsotopyStep α β) : closedWeight ι α = closedWeight ι β := by
  obtain ⟨e, r, ⟨e', r', Φ, Ψ, hΦ, -, hb, h0, -, h1, -⟩, -⟩ := h
  have hn : α.numArcs = β.numArcs := Fin.equiv_iff_eq.1 ⟨e⟩
  rw [closedWeight, closedWeight, hn]
  split_ifs
  · exact writheSum_eq_of_isotopyStep ι ⟨e', r', fun i p => tangentMap _ _ spaceMap (Φ i p),
      fun i => (contMDiff_spaceMap.contMDiff_tangentMap (by simp)).comp (hΦ i),
      fun s => (hb s).loops.map contMDiff_spaceMap spaceMap_injective injective_mfderiv_spaceMap,
      fun i t => congrArg (tangentMap _ _ spaceMap) (h0 i t),
      fun i t => congrArg (tangentMap _ _ spaceMap) (h1 i t)⟩
  · rfl

/-- The same as a function of classes. -/
def weightClass (ι : Rˣ) : TangleClass (discSurface P).punctured → R :=
  Quotient.lift (closedWeight ι) fun _ _ h => by
    induction h with
    | rel x y h => exact closedWeight_eq_of_isotopyStep h
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma classWeight_freeClass (α : StatedTangle (discSurface P).punctured) :
    classWeight (weightClass ι) (freeClass R α) = closedWeight ι α :=
  classWeight_single (weightClass ι) (TangleClass.mk α)

lemma numArcs_eq_zero_iff {α : StatedTangle (discSurface P).punctured} :
    α.numArcs = 0 ↔ α.statedEnds = ∅ := by
  refine ⟨fun h => Set.range_eq_empty_iff.2 ⟨fun p => (Fin.cast h p.1).elim0⟩, fun h => ?_⟩
  by_contra hne
  exact (Set.range_eq_empty_iff.1 h).false (⟨0, Nat.pos_of_ne_zero hne⟩, true)

lemma support_spaceLink {α : StatedTangle (discSurface P).punctured} (h : α.numArcs = 0) :
    (spaceLink α).support = tangentMap thickeningModel (𝓡 3) spaceMap '' α.support := by
  have : IsEmpty (Fin α.numArcs) := h ▸ inferInstance
  rw [spaceLink, FramedLink.support_map]
  simp [Tangle.support, Tangle.closedPart, FramedLink.support]

section Column

variable {ψ : EuclideanSpace ℝ (Fin 2) → (discSurface P).punctured}

/-- A column over a chart of the disc, as a map of space. -/
def columnMap (ψ : EuclideanSpace ℝ (Fin 2) → (discSurface P).punctured) (c r : ℝ) (p : E3) : E3 :=
  spaceMap (column (ψ ∘ planePoint) c r p)

lemma contMDiff_column (hψ : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ ψ) (c r : ℝ) :
    ContMDiff (𝓡 3) thickeningModel ∞ (column (ψ ∘ planePoint) c r) :=
  (hψ.comp planeProj.contMDiff).prodMk
    (contDiff_const.add (contDiff_const.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)).contMDiff

/-- The derivative of a column in space. -/
lemma fderiv_columnMap (hψ : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ ψ) (c r : ℝ) (p w : E3) :
    fderiv ℝ (columnMap ψ c r) p w = coordMap
      (fderiv ℝ (fun v => planeVal (ψ v)) (planePoint p) (planePoint w), r * w 2) := by
  have hg : ContDiff ℝ ∞ fun v => planeVal (ψ v) :=
    contMDiff_iff_contDiff.1 (contMDiff_planeVal.comp hψ)
  have h1 := ((hg.differentiable (by simp) (planePoint p)).hasFDerivAt.comp p
    (planeProj.hasFDerivAt (x := p))).prodMk
      ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := p)).const_mul r).const_add c)
  exact DFunLike.congr_fun (coordMap.hasFDerivAt.comp p h1).fderiv w

lemma cross_pos (hψ : IsPositivePlaneChart (discSurface P).puncturedOrientation ψ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    0 < cross (fderiv ℝ (fun u => planeVal (ψ u)) v (EuclideanSpace.single 0 1))
      (fderiv ℝ (fun u => planeVal (ψ u)) v (EuclideanSpace.single 1 1)) := by
  obtain ⟨-, hs, hpos⟩ := hψ
  obtain ⟨_, hiff⟩ :=
    (discSurface P).orientation.isOrientationPreserving_restrict (discSurface P).punctured (ψ v)
  have h := (hiff _).1 (hpos v)
  have hcomp : differential (𝓡 2) (𝓡∂ 2) (fun u => discPoint (ψ u)) v =
      (differential (𝓡∂ 2) (𝓡∂ 2) discPoint (ψ v)).comp (differential (𝓡 2) (𝓡∂ 2) ψ v) :=
    mfderiv_comp v (contMDiff_discPoint.mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))
  have hd : DifferentiableAt ℝ (SmoothDisc.val ∘ fun u => discPoint (ψ u)) v :=
    (contMDiff_iff_contDiff.1 (contMDiff_planeVal.comp hs)).differentiable (by simp) v
  have key : IsPositiveFrame (euclideanOrientation 2) fun i =>
      ![differential (𝓡 2) (𝓡∂ 2) (fun u => discPoint (ψ u)) v (EuclideanSpace.single 0 (1 : ℝ)),
        differential (𝓡 2) (𝓡∂ 2) (fun u => discPoint (ψ u)) v (EuclideanSpace.single 1 (1 : ℝ))]
      (Fin.cast finrank_euclideanSpace_fin i) := by
    rw [hcomp]
    have e : ![differential (𝓡 2) (𝓡∂ 2) ψ v (EuclideanSpace.single 0 (1 : ℝ)),
        differential (𝓡 2) (𝓡∂ 2) ψ v (EuclideanSpace.single 1 (1 : ℝ))] = fun j : Fin 2 =>
        differential (𝓡 2) (𝓡∂ 2) ψ v (EuclideanSpace.single j (1 : ℝ)) :=
      funext fun j => by fin_cases j <;> rfl
    refine (congrArg (IsPositiveFrame (euclideanOrientation 2)) (funext fun i => ?_)).mp h
    show differential (𝓡∂ 2) (𝓡∂ 2) discPoint (ψ v) ((fun j : Fin 2 =>
        differential (𝓡 2) (𝓡∂ 2) ψ v (EuclideanSpace.single j (1 : ℝ)))
      (Fin.cast finrank_euclideanSpace_fin i)) = _
    generalize Fin.cast finrank_euclideanSpace_fin i = j
    fin_cases j <;> rfl
  have hc := (isPositiveFrame_euclideanOrientation _ _).1 key
  rw [differential, mfderiv_of_plane hd] at hc
  exact lt_of_lt_of_eq hc (cross_chartJac _ _ _)

lemma injective_fderiv_columnMap (hψ : IsPositivePlaneChart (discSurface P).puncturedOrientation ψ)
    {c r : ℝ} (hr : r ≠ 0) (p : E3) : Function.Injective (fderiv ℝ (columnMap ψ c r) p) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  rw [fderiv_columnMap hψ.2.1] at hw
  have h' := coordMap_injective (hw.trans coordMap.map_zero.symm)
  have hw' : planePoint w =
      w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 :=
    plane_ext (by simp [planePoint]) (by simp [planePoint])
  have hcross := (cross_pos hψ (planePoint p)).ne'
  set A := fderiv ℝ (fun u => planeVal (ψ u)) (planePoint p)
  have hA : w 0 • A (EuclideanSpace.single 0 1) + w 1 • A (EuclideanSpace.single 1 1) = 0 := by
    rw [← map_smul, ← map_smul, ← map_add, ← hw']
    exact congrArg Prod.fst h'
  have k0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hA
  have k1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hA
  simp at k0 k1
  simp only [cross] at hcross
  have e0 : w 0 = 0 := (mul_eq_zero.1 (show w 0 * _ = 0 by
    linear_combination A (EuclideanSpace.single 1 1) 1 * k0 -
      A (EuclideanSpace.single 1 1) 0 * k1)).resolve_right hcross
  have e1 : w 1 = 0 := (mul_eq_zero.1 (show w 1 * _ = 0 by
    linear_combination A (EuclideanSpace.single 0 1) 0 * k1 -
      A (EuclideanSpace.single 0 1) 1 * k0)).resolve_right hcross
  have e2 : w 2 = 0 := (mul_eq_zero.1 (congrArg Prod.snd h')).resolve_left hr
  ext i
  fin_cases i <;> simp [e0, e1, e2]

lemma isPositiveEmbedding_columnMap
    (hψ : IsPositivePlaneChart (discSurface P).puncturedOrientation ψ) {c r : ℝ} (hr : 0 < r) :
    IsPositiveEmbedding (standardOrientation 3) (columnMap ψ c r) := by
  have hs : ContDiff ℝ ∞ (columnMap ψ c r) :=
    contMDiff_iff_contDiff.1 (contMDiff_spaceMap.comp (contMDiff_column hψ.2.1 c r))
  refine ⟨Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hs.continuous ?_ ?_,
    hs.contMDiff, finrank_euclideanSpace_fin, fun p => ?_⟩
  · intro p q h
    have h2 := spaceMap_injective h
    have h3 := hψ.1.injective (congrArg Prod.fst h2)
    have h4 : c + r * p 2 = c + r * q 2 := congrArg Prod.snd h2
    ext i
    fin_cases i
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h3
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h3
    · show p 2 = q 2
      exact mul_left_cancel₀ hr.ne' (by linarith)
  · refine isOpenMap_of_bijective_mfderiv (I := 𝓡 3) (hs.of_le (by simp)).contMDiff fun p => ?_
    rw [mfderiv_eq_fderiv]
    exact ⟨injective_fderiv_columnMap hψ hr.ne' p, LinearMap.surjective_of_injective
      (f := (fderiv ℝ (columnMap ψ c r) p).toLinearMap) (injective_fderiv_columnMap hψ hr.ne' p)⟩
  · refine (Closure.isPositiveFrame_std _ (fun j => differential (𝓡 3) (𝓡 3) (columnMap ψ c r) p
      (EuclideanSpace.single j (1 : ℝ))) _).2 ?_
    have hcross := cross_pos hψ (planePoint p)
    have e : ∀ j : Fin 2, planePoint (EuclideanSpace.single (Fin.castSucc j) (1 : ℝ)) =
        EuclideanSpace.single j 1 := fun j => by
      ext i
      fin_cases i <;> fin_cases j <;> simp [planePoint]
    have e0 := e 0
    have e1 := e 1
    have e2 : planePoint (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
      ext i
      fin_cases i <;> simp [planePoint]
    simp [cross] at hcross
    simp [Matrix.det_fin_three, Closure.differential_eq_fderiv, fderiv_columnMap hψ.2.1,
      coordMap_apply, e2] at e0 e1 ⊢
    simp [e0, e1]
    nlinarith

lemma tangentMap_columnPiece (hψ : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ ψ) (c r : ℝ) (p : E3) :
    tangentMap thickeningModel (𝓡 3) spaceMap
        (⟨column (ψ ∘ planePoint) c r p, ((0 : EuclideanSpace ℝ (Fin 2)), r)⟩ :
          FramedPoint (discSurface P).punctured) =
      tangentMap (𝓡 3) (𝓡 3) (columnMap ψ c r) ⟨p, vertical⟩ := by
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv thickeningModel (𝓡 3) spaceMap _ _ =
    mfderiv (𝓡 3) (𝓡 3) (columnMap ψ c r) p vertical
  erw [mfderiv_spaceMap, mfderiv_eq_fderiv, fderiv_columnMap hψ]
  have : planePoint vertical = 0 := by
    ext i
    fin_cases i <;> simp [planePoint, vertical]
  refine congrArg coordMap (Prod.ext ?_ (by simp [vertical]))
  rw [this, map_zero]
  exact map_zero (mfderiv (𝓡∂ 2) (𝓡 2) planeVal (column (ψ ∘ planePoint) c r p).1)

lemma agreesWith (hψ : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ ψ) {c r : ℝ}
    {K : Set (FramedPoint (discSurface P).punctured)}
    (hK : Disjoint (TotalSpace.proj '' K) (column (ψ ∘ planePoint) c r '' modelBox))
    {α : StatedTangle (discSurface P).punctured} (hn : α.numArcs = 0) {S : Set E3}
    (hα : α.support = K ∪ columnPiece (ψ ∘ planePoint) c r (S ∩ modelBox)) :
    AgreesWith (columnMap ψ c r) (tangentMap thickeningModel (𝓡 3) spaceMap '' K) S
      (spaceLink α) := by
  refine ⟨?_, ?_⟩
  · rw [image_image]
    show Disjoint ((fun x => spaceMap (TotalSpace.proj x)) '' K)
      ((fun p => spaceMap (column (ψ ∘ planePoint) c r p)) '' modelBox)
    rw [← image_image spaceMap TotalSpace.proj, ← image_image spaceMap (column _ c r)]
    exact disjoint_image_of_injective spaceMap_injective hK
  · rw [support_spaceLink hn, hα, image_union, columnPiece, image_image]
    exact congrArg _ (image_congr fun p _ => tangentMap_columnPiece hψ c r p)

end Column

/-- The functional vanishes on the relators of the algebra of Bonahon and Wong. -/
lemma classWeight_relator (hι : (ι : R) ^ 2 = -1)
    {x : TangleModule (discSurface P).punctured R}
    (hx : x ∈ kauffmanRelators (discSurface P).puncturedOrientation ι) :
    classWeight (weightClass ι) x = 0 := by
  rcases hx with ⟨α, αA, αB, ⟨ψ, c, r, K, E, hψ, hcol, h₁, h₂, h₃⟩, rfl⟩ |
    ⟨β, α, ⟨ψ, c, r, hψ, hcol, hα⟩, rfl⟩
  · have e₂ : αA.statedEnds = α.statedEnds := h₂.2.trans h₁.2.symm
    have e₃ : αB.statedEnds = α.statedEnds := h₃.2.trans h₁.2.symm
    simp only [map_sub, map_smul, classWeight_freeClass, closedWeight, numArcs_eq_zero_iff, e₂, e₃,
      smul_eq_mul]
    split_ifs with h
    · rw [writheSum_kauffmanTriple hι ⟨columnMap ψ c r, _,
        isPositiveEmbedding_columnMap hψ hcol.1,
        agreesWith hψ.2.1 hcol.2.2.2 (numArcs_eq_zero_iff.2 h) h₁.1,
        agreesWith hψ.2.1 hcol.2.2.2 (numArcs_eq_zero_iff.2 (e₂.trans h)) h₂.1,
        agreesWith hψ.2.1 hcol.2.2.2 (numArcs_eq_zero_iff.2 (e₃.trans h)) h₃.1⟩]
      ring
    · simp
  · have e : α.statedEnds = β.statedEnds := by simpa [columnEnds] using hα.2
    simp only [map_add, map_smul, classWeight_freeClass, closedWeight, numArcs_eq_zero_iff, e,
      smul_eq_mul]
    split_ifs with h
    · have hs : (spaceLink β).support =
          tangentMap thickeningModel (𝓡 3) spaceMap '' β.support :=
        support_spaceLink (numArcs_eq_zero_iff.2 h)
      rw [writheSum_trivialCircle ι ⟨columnMap ψ c r, isPositiveEmbedding_columnMap hψ hcol.1,
        hs.symm ▸ agreesWith hψ.2.1 hcol.2.2.2 (numArcs_eq_zero_iff.2 (e.trans h)) hα.1⟩]
      linear_combination 2 * writheSum (spaceLink β) ι * hι +
        writheSum (spaceLink β) ι * ((↑ι⁻¹ : R) - ι) * add_inv_unit hι
    · simp

/-! ### Tangles in the middle of the disc -/

variable (hP : DiscCircle.OnCircle P)

lemma injective_mfderiv_column (p : E3) :
    Function.Injective (mfderiv (𝓡 3) thickeningModel
      (column (DiscCircle.chart hP ∘ planePoint) (1 / 2) (1 / 2)) p) := by
  intro a b h
  refine injective_fderiv_columnMap (DiscCircle.isPositivePlaneChart_chart hP)
    (c := 1 / 2) (r := 1 / 2) (by norm_num) p ?_
  rw [← mfderiv_eq_fderiv, show columnMap (DiscCircle.chart hP) (1 / 2) (1 / 2) =
    spaceMap ∘ column (DiscCircle.chart hP ∘ planePoint) (1 / 2) (1 / 2) from rfl,
    mfderiv_comp p (contMDiff_spaceMap.mdifferentiableAt (by simp))
      ((contMDiff_column (DiscCircle.contMDiff_chart hP) _ _).mdifferentiableAt (by simp))]
  exact congrArg (mfderiv thickeningModel (𝓡 3) spaceMap _) h

/-- A vertical link in the slab `|z| < 1` as a stated tangle over the middle of the disc. -/
def discTangle (L : FramedLink (𝓡 3) E3) (hz : ∀ i t, |(L.band i t).proj 2| < 1) :
    StatedTangle (discSurface P).punctured where
  numLoops := L.numComponents
  numArcs := 0
  loop i t := tangentMap (𝓡 3) thickeningModel
    (column (DiscCircle.chart hP ∘ planePoint) (1 / 2) (1 / 2)) (L.band i t)
  arc i := i.elim0
  state p := p.1.elim0
  isTangleBand :=
    { loops := L.isFramedLinkBand.map (contMDiff_column (DiscCircle.contMDiff_chart hP) _ _)
        (fun p q h => by
          have h4 : (1 / 2 : ℝ) + 1 / 2 * p 2 = 1 / 2 + 1 / 2 * q 2 := congrArg Prod.snd h
          have h3 := (DiscCircle.isOpenEmbedding_chart hP).injective (congrArg Prod.fst h)
          ext i
          fin_cases i
          · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h3
          · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h3
          · show p 2 = q 2
            linarith) (injective_mfderiv_column hP)
      smooth := fun i => i.elim0
      injective := fun i => i.elim0
      disjoint := fun _ i => i.elim0
      loop_height := fun i t => by
        obtain ⟨h1, h2⟩ := abs_lt.1 (hz i t)
        show 1 / 2 + 1 / 2 * (L.band i t).proj 2 ∈ Ioo (0 : ℝ) 1
        constructor <;> linarith
      arc_height := fun i => i.elim0
      loop_interior := fun i t => by
        have h : (clamp (DiscCircle.squeeze (planePoint (L.band i t).proj)) :
            (discSurface P).carrier) ∈ (discSurface P).interior := by
          refine discSurface.mem_interior_iff.2 ?_
          rw [val_clamp (DiscCircle.norm_squeeze_lt _).le]
          exact DiscCircle.norm_squeeze_lt _
        exact h
      arc_interior := fun i => i.elim0
      end_boundary := fun i => i.elim0
      transverse := fun i => i.elim0
      independent := fun i => i.elim0
      vertical := fun i => i.elim0
      heights_ne := fun p => p.1.elim0 }

lemma support_discTangle (L : FramedLink (𝓡 3) E3)
    (hv : Closure.IsVertical L) (hz : ∀ i t, |(L.band i t).proj 2| < 1) :
    (discTangle hP L hz).support =
      columnPiece (DiscCircle.chart hP ∘ planePoint) (1 / 2) (1 / 2) L.image := by
  have e : ∀ p, tangentMap (𝓡 3) thickeningModel
      (column (DiscCircle.chart hP ∘ planePoint) (1 / 2) (1 / 2)) (Closure.lift p) =
      (⟨column (DiscCircle.chart hP ∘ planePoint) (1 / 2) (1 / 2) p,
        ((0 : EuclideanSpace ℝ (Fin 2)), (1 / 2 : ℝ))⟩ :
        FramedPoint (discSurface P).punctured) := fun p => by
    refine Function.Injective.eq_iff (f := tangentMap thickeningModel (𝓡 3) spaceMap)
      (fun a b h => ?_) |>.1 ?_
    · obtain ⟨x, u⟩ := a
      obtain ⟨y, v⟩ := b
      obtain rfl : x = y := spaceMap_injective (congrArg TotalSpace.proj h)
      exact congrArg _ (injective_mfderiv_spaceMap x (eq_of_heq (TotalSpace.mk.inj h).2))
    · rw [tangentMap_columnPiece (DiscCircle.contMDiff_chart hP), ← tangentMap_comp_at _
        (contMDiff_spaceMap.mdifferentiableAt (by simp))
        ((contMDiff_column (DiscCircle.contMDiff_chart hP) _ _).mdifferentiableAt (by simp))]
      rfl
  simp only [Tangle.support, discTangle, iUnion_of_empty, union_empty]
  rw [show columnPiece (DiscCircle.chart hP ∘ planePoint) (1 / 2) (1 / 2) L.image =
    tangentMap (𝓡 3) thickeningModel
      (column (DiscCircle.chart hP ∘ planePoint) (1 / 2) (1 / 2)) '' (Closure.lift '' L.image) by
      rw [image_image, columnPiece]; exact image_congr fun p _ => (e p).symm, ← hv.support,
    FramedLink.support, image_iUnion]
  exact iUnion_congr fun i => range_comp (tangentMap (𝓡 3) thickeningModel
    (column (DiscCircle.chart hP ∘ planePoint) (1 / 2) (1 / 2))) (L.band i)

/-- The closed crossing, the two circles and the one circle in the middle of the disc form a
Kauffman triple. -/
theorem isStatedKauffmanTriple_closure :
    IsStatedKauffmanTriple (discSurface P).puncturedOrientation
      (discTangle hP Closure.kink Closure.abs_height_kink)
      (discTangle hP Closure.twoCircles Closure.abs_height_twoCircles)
      (discTangle hP Closure.oneCircle Closure.abs_height_oneCircle) := by
  have agrees : ∀ {L : FramedLink (𝓡 3) E3} (hv : Closure.IsVertical L)
      (hz : ∀ i t, |(L.band i t).proj 2| < 1) {S : Set E3},
      L.image \ modelBox = Closure.outer → L.image ∩ modelBox = S ∩ modelBox →
      AgreesInColumn (DiscCircle.chart hP ∘ planePoint) modelBox (1 / 2) (1 / 2)
        (columnPiece (DiscCircle.chart hP ∘ planePoint) (1 / 2) (1 / 2) Closure.outer) ∅ S ∅
        (discTangle hP L hz) := by
    intro L hv hz S ho hi
    refine ⟨?_, ?_⟩
    · rw [support_discTangle hP L hv hz, ← ho, ← hi]
      conv_lhs => rw [← sdiff_union_inter L.image modelBox]
      exact image_union _ _ _
    · rw [numArcs_eq_zero_iff.1 rfl]
      simp [columnEnds]
  refine ⟨DiscCircle.chart hP, 1 / 2, 1 / 2, _, ∅, DiscCircle.isPositivePlaneChart_chart hP,
    ⟨by norm_num, by norm_num, by norm_num, ?_⟩,
    agrees Closure.isVertical_kink _ Closure.kink_image_diff_modelBox
      Closure.kink_image_inter_modelBox,
    agrees Closure.isVertical_twoCircles _ Closure.twoCircles_image_diff_modelBox
      Closure.twoCircles_image_inter_modelBox,
    agrees Closure.isVertical_oneCircle _ Closure.oneCircle_image_diff_modelBox
      Closure.oneCircle_image_inter_modelBox⟩
  rw [columnPiece, image_image]
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨q, hq, rfl⟩ ⟨p, hp, e⟩
  obtain rfl : p = q := by
    have h4 : (1 / 2 : ℝ) + 1 / 2 * p 2 = 1 / 2 + 1 / 2 * q 2 := congrArg Prod.snd e
    have h3 := (DiscCircle.isOpenEmbedding_chart hP).injective (congrArg Prod.fst e)
    ext i
    fin_cases i
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h3
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h3
    · show p 2 = q 2
      linarith
  rw [← Closure.kink_image_diff_modelBox] at hq
  exact hq.2 hp

/-- At `A = i` the closed crossing is not `A⁻¹` times the two circles plus `A` times the one
circle modulo the Kauffman relations. -/
theorem mirror_relator_notMem :
    freeClass ℂ (discTangle hP Closure.kink Closure.abs_height_kink) -
        (((Units.mk0 Complex.I Complex.I_ne_zero)⁻¹ : ℂˣ) : ℂ) •
          freeClass ℂ (discTangle hP Closure.twoCircles Closure.abs_height_twoCircles) -
        Complex.I • freeClass ℂ (discTangle hP Closure.oneCircle Closure.abs_height_oneCircle) ∉
      Submodule.span ℂ (kauffmanRelators (discSurface P).puncturedOrientation
        (Units.mk0 Complex.I Complex.I_ne_zero)) := fun h => by
  have hzero : ∀ {x}, x ∈ Submodule.span ℂ (kauffmanRelators
      (discSurface P).puncturedOrientation (Units.mk0 Complex.I Complex.I_ne_zero)) →
      classWeight (weightClass (P := P) (Units.mk0 Complex.I Complex.I_ne_zero)) x = 0 :=
    fun {x} hx => by
      induction hx using Submodule.span_induction with
      | mem x hx => exact classWeight_relator sq_unit_I hx
      | zero => exact map_zero _
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul a x _ hx => rw [map_smul, hx, smul_zero]
  obtain ⟨ψ, c, r, K, E, hψ, hcol, h₁, h₂, h₃⟩ := isStatedKauffmanTriple_closure hP
  have hne := writheSum_ne_of_kauffmanTriple (show IsKauffmanTriple (standardOrientation 3) _ _ _
    from ⟨columnMap ψ c r, _, isPositiveEmbedding_columnMap hψ hcol.1,
      agreesWith hψ.2.1 hcol.2.2.2 rfl h₁.1, agreesWith hψ.2.1 hcol.2.2.2 rfl h₂.1,
      agreesWith hψ.2.1 hcol.2.2.2 rfl h₃.1⟩) (show (2 : ℕ) ≠ 1 by decide)
  have h0 := hzero h
  have hc : ∀ L hz, (discTangle (P := P) hP L hz).numArcs = 0 := fun _ _ => rfl
  simp only [map_sub, map_smul, classWeight_freeClass, closedWeight, hc, if_true, smul_eq_mul,
    inv_unit_I] at h0
  exact hne (by linear_combination h0)

end Canon.Skein.DiscWrithe

end
