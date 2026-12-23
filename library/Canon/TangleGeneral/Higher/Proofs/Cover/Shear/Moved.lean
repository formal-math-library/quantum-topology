import Canon.TangleGeneral.Higher.Proofs.Cover.Shear.Maps
import Canon.TangleGeneral.Higher.Proofs.Birth.MovedTimes

/-!
# Labelled tangles pushed along shifts

A shift pushes a family of labelled tangles into the same boxes: the points move by it, the paths
of planes follow its maps of tangent vectors and the values the differential.  As the maps of the
inverse are inverse, pushing along the inverse shift undoes this strictly.  Pushing commutes with
maps of vertices and selections of intervals, and does nothing when nothing is shifted.

## Main definitions

* `TangleGeneral.Higher.IsShift.shiftLabel hW α s y z`: a pushed label.
* `TangleGeneral.Higher.IsShift.shiftLabelled hW α`: **the pushed family.**

## Main results

* `TangleGeneral.Higher.IsShift.shiftLabelled_shiftBack`: **the inverse undoes pushing.**
* `TangleGeneral.Higher.IsShift.mem_union_shiftLabelled`, `label_shiftLabelled`: its members.
-/

open Set Filter HigherBord HigherTangle
open TangleGeneral.Generation (AmbientMove positionCoords)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex PathSpace pathStart points)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l m : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k n)} {K K' : Fin (k + n) → ℕ} {a : Fin (k + n)}
  {W : (Fin (k + n) → ℝ) × ExtSimplex l → ℝ}

namespace IsShift

variable {I : ∀ i, IntSimplex (K i) l} (hW : IsShift I a W)
include hW

/-- The stage one of the isotopy takes a position to the one shifted there. -/
theorem snd_toFun_move (s : ExtSimplex l) (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) :
    (positionCoords 0 (k + n) (hW.move.toFun s 1 v)).2 =
      shiftPoint a (shiftBack a W) s (positionCoords 0 (k + n) v).2 := by
  conv_rhs => rw [← hW.move.left_inv s 1 v, hW.invFun_move,
    ContinuousLinearEquiv.apply_symm_apply, hW.shiftPoint_shiftBack]

/-- The maps of tangent vectors at a point, as a path. -/
def mapsPath (s : ExtSimplex l) (y : Fin (k + n) → ℝ) :
    C(unitInterval, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) →L[ℝ]
      EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) :=
  ⟨shiftMaps a W s y, by
    have h := hW.continuous_shiftMaps.comp
      ((continuous_const (y := (y, s))).prodMk (continuous_id (X := unitInterval)))
    exact h⟩

/-- **A label pushed along a shift at a point.** -/
def shiftLabel (α : TwistAction k n V) (s : ExtSimplex l) (y : Fin (k + n) → ℝ)
    (z : PathSpace (markProj π V)) : PathSpace (markProj π V) :=
  changeValue (α.act (shiftMaps a W s y 0))
    (pushLabel (hW.mapsPath s y) (hW.eq_zero_of_shiftMaps_eq_zero s y) (shiftMaps_one s y) z)

/-- Where the differential vanishes labels stay. -/
theorem shiftLabel_of_fderiv_eq_zero (α : TwistAction k n V) {s : ExtSimplex l}
    {y : Fin (k + n) → ℝ} (h : fderiv ℝ (fun y ↦ W (y, s)) y = 0)
    (z : PathSpace (markProj π V)) : hW.shiftLabel α s y z = z := by
  refine (congrArg (changeValue _) (pushLabel_of_fixed (A := hW.mapsPath s y)
    (fun τ ↦ shiftMaps_of_fderiv_eq_zero h τ) z)).trans ?_
  exact Subtype.ext (Prod.ext (Prod.ext rfl
    ((congrArg (α.act · z.1.1.2) (shiftMaps_of_fderiv_eq_zero h 0)).trans (α.act_one _))) rfl)

/-- The positions pushed points come from depend continuously on them. -/
theorem continuous_shiftPoint_shiftBack {P : Type*} [TopologicalSpace P] {y : P → Fin (k + n) → ℝ}
    {s : P → ExtSimplex l} (hy : Continuous y) (hs : Continuous s) :
    Continuous fun p ↦ shiftPoint a (shiftBack a W) (s p) (y p) := by
  obtain ⟨G, hG, hGb⟩ := hW.isShift_shiftBack.smooth
  simp only [shiftPoint, ← hGb]
  exact hy.add ((hG.continuous.comp
    (hy.prodMk (continuous_subtype_val.comp hs))).smul continuous_const)

/-- Pushed labels depend continuously on point, parameter and label. -/
theorem continuous_shiftLabel (α : TwistAction k n V) {P : Type} [TopologicalSpace P]
    {y : P → Fin (k + n) → ℝ} {s : P → ExtSimplex l} {z : P → PathSpace (markProj π V)}
    (hy : Continuous y) (hs : Continuous s) (hz : Continuous z) :
    Continuous fun p ↦ hW.shiftLabel α (s p) (y p) (z p) := by
  have hA : Continuous fun p ↦ shiftMaps a W (s p) (y p) 0 := by
    have h := hW.continuous_shiftMaps.comp
      ((hy.prodMk hs).prodMk (continuous_const (y := (0 : unitInterval))))
    exact h
  have hB : Continuous fun q : P × unitInterval ↦ hW.mapsPath (s q.1) (y q.1) q.2 := by
    have h := hW.continuous_shiftMaps.comp
      (((hy.comp continuous_fst).prodMk (hs.comp continuous_fst)).prodMk continuous_snd)
    exact h
  have hp := continuous_pushLabel (B := fun p ↦ hW.mapsPath (s p) (y p)) hz hB
    (fun p ↦ hW.eq_zero_of_shiftMaps_eq_zero (s p) (y p)) fun p ↦ shiftMaps_one (s p) (y p)
  have hv := α.continuous_act hA (fun p ↦ hW.isUnit_shiftMaps (s p) (y p) 0)
    hp.subtype_val.fst.snd
  exact ((hp.subtype_val.fst.fst.prodMk hv).prodMk hp.subtype_val.snd).subtype_mk _

/-- **The inverse undoes the pushing of labels.** -/
theorem shiftLabel_shiftBack (α : TwistAction k n V) (s : ExtSimplex l) (y : Fin (k + n) → ℝ)
    (z : PathSpace (markProj π V)) :
    hW.isShift_shiftBack.shiftLabel α s (shiftPoint a W s y) (hW.shiftLabel α s y z) = z := by
  refine Subtype.ext (Prod.ext (Prod.ext rfl ?_) (pushPath_pushPath_eq_self
    (A := hW.mapsPath s y) (B := hW.isShift_shiftBack.mapsPath s (shiftPoint a W s y))
    (hW.eq_zero_of_shiftMaps_eq_zero s y)
    (hW.isShift_shiftBack.eq_zero_of_shiftMaps_eq_zero s _) (hW.shiftMaps_shiftBack_mul s y)
    z.1.2))
  refine (α.act_act _ _ (hW.isUnit_shiftMaps s y 0)
    (hW.isShift_shiftBack.isUnit_shiftMaps s _ 0) z.1.1.2).trans ?_
  rw [hW.shiftMaps_shiftBack_mul, α.act_one]

end IsShift

variable {ρ : LabelledSimplex (r := 0) (pathStart (markProj π V)) K l}

namespace IsShift

variable (hW : IsShift ρ.I a W)
include hW

/-- The isotopy of a shift keeps the boxes. -/
theorem mem_boxFamily_pullback_move (x : Total 0 (k + n) l) (hx : x.2 ∈ boxFamily ρ.I) :
    (hW.move.pullback x).2 ∈ boxFamily ρ.I := by
  rw [hW.pullback_move]
  exact (hW.isShift_shiftBack.mem_boxFamily_iff x.2.2 x.2.1).2 hx

/-- Near the intervals nothing moves, so these cut the pulled back family submersively. -/
theorem isCutInto_move : hW.move.IsCutInto ρ.toPBordSimplex ρ.I := by
  intro i j x hx _ h₁ h₂
  have hz : ∀ᶠ p in 𝓝 (x.2.1, x.2.2), shiftBack a W p = 0 :=
    hW.isShift_shiftBack.near_wall i j x.2.1 x.2.2 h₁ h₂
  have hn := (Topology.IsInducing.id.prodMap (Y := Fin (k + n) → ℝ)
    (Topology.IsInducing.subtypeVal : Topology.IsInducing fun t : ExtSimplex l ↦ t.1)).nhds_eq_comap
      (x.2.1, x.2.2)
  rw [hn, eventually_comap, eventually_nhds_iff] at hz
  obtain ⟨O, hO, hOo, hxO⟩ := hz
  have hfix : ∀ p : Total 0 (k + n) l, (p.2.1, p.2.2.1) ∈ O → hW.move.pullback p = p :=
    fun p hp ↦ by
    have h0 : shiftBack a W (p.2.1, p.2.2) = 0 := hO _ hp _ rfl
    rw [hW.pullback_move]
    simp [shiftPoint, h0]
  rw [hfix x hxO] at hx
  refine (ρ.cut_submersive i j x hx h₁ h₂).congr_inter
    (W := {q | (q.2.1, q.2.2) ∈ O})
    (hOo.preimage ((continuous_fst.comp continuous_snd).prodMk
      (continuous_snd.comp continuous_snd))) hxO (Set.ext fun q ↦ ⟨?_, ?_⟩)
  · rintro ⟨⟨p, hp, rfl⟩, hq⟩
    exact ⟨⟨p, show hW.move.pullback p ∈ ρ.M from (hfix p hq).symm ▸ hp, rfl⟩, hq⟩
  · rintro ⟨⟨p, hp, rfl⟩, hq⟩
    exact ⟨⟨p, hfix p hq ▸ hp, rfl⟩, hq⟩

/-- A position in a pulled back member comes from one in the member. -/
theorem mem_fibre_of_mem_pullback {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))} {s : ExtSimplex l}
    (h : v ∈ fibre (hW.move.pullback ⁻¹' ρ.M) s) :
    (positionCoords 0 (k + n)).symm
      (0, shiftPoint a (shiftBack a W) s (positionCoords 0 (k + n) v).2) ∈ fibre ρ.M s := by
  have h' : hW.move.pullback (fun i ↦ v (Sum.inl i), fun i ↦ v (Sum.inr i), s) ∈ ρ.M := h
  rw [hW.pullback_move] at h'
  show ((fun i ↦ _), (fun i ↦ _), s) ∈ ρ.M
  refine mem_of_eq_of_mem ?_ h'
  exact Prod.ext (Subsingleton.elim _ _) rfl

/-- The point a pushed point comes from. -/
def origin (q : points (hW.move.pullback ⁻¹' ρ.M ∩ Prod.snd ⁻¹' boxFamily ρ.I)) : points ρ.M :=
  ⟨((positionCoords 0 (k + n)).symm
    (0, shiftPoint a (shiftBack a W) q.1.2 (positionCoords 0 (k + n) q.1.1).2), q.1.2),
    hW.mem_fibre_of_mem_pullback q.2.1⟩

/-- **The labels of the pushed family.** -/
def shiftLabelMap (α : TwistAction k n V) :
    C(points (hW.move.pullback ⁻¹' ρ.M ∩ Prod.snd ⁻¹' boxFamily ρ.I),
      PathSpace (markProj π V)) where
  toFun q := hW.shiftLabel α q.1.2
    (shiftPoint a (shiftBack a W) q.1.2 (positionCoords 0 (k + n) q.1.1).2)
    (ρ.label (hW.origin q))
  continuous_toFun := by
    have hs := continuous_snd.comp (continuous_subtype_val
      (p := fun q : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) × ExtSimplex l ↦
        q.1 ∈ fibre (hW.move.pullback ⁻¹' ρ.M ∩ Prod.snd ⁻¹' boxFamily ρ.I) q.2))
    have hy := hW.continuous_shiftPoint_shiftBack
      ((positionCoords 0 (k + n)).continuous.comp (continuous_fst.comp continuous_subtype_val)).snd
      hs
    refine hW.continuous_shiftLabel α hy hs (ρ.label.continuous.comp ?_)
    exact ((((positionCoords 0 (k + n)).symm.continuous.comp
      (continuous_const.prodMk hy)).prodMk hs).subtype_mk _)

/-- The normal plane of a pushed member starts the pushed label. -/
theorem toSubmodule_pathStart_shiftLabel (α : TwistAction k n V) {s : ExtSimplex l}
    {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))} {c : ℕ}
    {F : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) → Fin c → ℝ}
    (hv : hW.move.toFun s 1 v ∈ fibre ρ.M s)
    (hF : IsLocalEquation (fibre ρ.M s) (hW.move.toFun s 1 v) F) {z : PathSpace (markProj π V)}
    (hz : (pathStart (markProj π V) z).toSubmodule =
      (tangentSpace (fibre ρ.M s) (hW.move.toFun s 1 v))ᗮ)
    {U : Set (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)))} (hU : IsOpen U) (hvU : v ∈ U) :
    (pathStart (markProj π V) (hW.shiftLabel α s
        (shiftPoint a (shiftBack a W) s (positionCoords 0 (k + n) v).2) z)).toSubmodule =
      (tangentSpace (fibre (hW.move.pullback ⁻¹' ρ.M) s ∩ U) v)ᗮ := by
  have hA : shiftMaps a W s (shiftPoint a (shiftBack a W) s (positionCoords 0 (k + n) v).2) 0 =
      hW.move.backMaps s v 0 := by
    rw [← hW.snd_toFun_move, ← hW.fderiv_invFun_move]
    show _ = fderiv ℝ (hW.move.invFun s (1 - ((0 : unitInterval) : ℝ))) _
    rw [Set.Icc.coe_zero, sub_zero]
  rw [tangentSpace_inter_of_isOpen hU hvU, hW.move.tangentSpace_pullback s hv hF, ← hA]
  refine (toSubmodule_pushPlane (z.1.2 0) fun u _ ↦ hW.eq_zero_of_shiftMaps_eq_zero s
    (shiftPoint a (shiftBack a W) s (positionCoords 0 (k + n) v).2) 0 u).trans ?_
  rw [show (z.1.2 0).toSubmodule = _ from hz, Submodule.orthogonal_orthogonal]

/-- **The family pushed along a shift.** -/
def shiftLabelled (α : TwistAction k n V) :
    LabelledSimplex (r := 0) (pathStart (markProj π V)) K l where
  toPBordSimplex := hW.move.moveInto ρ.toPBordSimplex ρ.I hW.mem_boxFamily_pullback_move
    hW.isCutInto_move
  isSubmanifold s v hv := by
    obtain ⟨F, hF⟩ := ρ.isSubmanifold s _ (hW.move.mem_fibre_of_pullback hv.1)
    exact ⟨F ∘ hW.move.toFun s 1,
      (isLocalEquationAt_inter_iff (isOpen_setOf_mem_boxFamily 0 ρ.I s) hv.2 _).2
        (isLocalEquationAt_self_iff.2
          (hW.move.exists_isLocalEquation_pullback s (isLocalEquationAt_self_iff.1 hF)))⟩
  label := hW.shiftLabelMap α
  toSubmodule_label q := by
    obtain ⟨⟨v, s⟩, hv, hbox⟩ := q
    have hvf := hW.move.mem_fibre_of_pullback hv
    obtain ⟨F, hF⟩ := ρ.isSubmanifold s _ hvf
    have he : (positionCoords 0 (k + n)).symm
        (0, shiftPoint a (shiftBack a W) s (positionCoords 0 (k + n) v).2) =
          hW.move.toFun s 1 v := by
      rw [← hW.snd_toFun_move, AmbientMove.symm_snd_positionCoords]
    have hz := ρ.toSubmodule_label (hW.origin ⟨(v, s), hv, hbox⟩)
    rw [StableFraming.gaussPlane_self] at hz ⊢
    exact hW.toSubmodule_pathStart_shiftLabel α hvf (isLocalEquationAt_self_iff.1 hF)
      (hz.trans (congrArg (fun u ↦ (tangentSpace (fibre ρ.M s) u)ᗮ) he))
      (isOpen_setOf_mem_boxFamily 0 ρ.I s) hbox

/-- The points of a pushed family. -/
theorem mem_M_shiftLabelled (α : TwistAction k n V) (x : Total 0 (k + n) l) :
    x ∈ (hW.shiftLabelled α).M ↔ (x.1, shiftPoint a (shiftBack a W) x.2.2 x.2.1, x.2.2) ∈ ρ.M := by
  rw [← hW.pullback_move]
  refine and_iff_left_of_imp fun h ↦ ?_
  have hb := ρ.subset_box _ h
  rw [hW.pullback_move] at hb
  exact (hW.isShift_shiftBack.mem_boxFamily_iff x.2.2 x.2.1).1 hb

/-- A shift by nothing changes nothing. -/
theorem shiftLabelled_eq_self (α : TwistAction k n V) (h : W = 0) : hW.shiftLabelled α = ρ := by
  subst h
  have hb : ∀ s y, shiftPoint a (shiftBack a (0 : (Fin (k + n) → ℝ) × ExtSimplex l → ℝ)) s y = y :=
    fun s y ↦ by simp [shiftPoint, hW.shiftBack_eq_zero]
  refine LabelledSimplex.ext_label (PBordSimplex.ext rfl (Set.ext fun x ↦ ?_)) fun q hq _ ↦ ?_
  · rw [hW.mem_M_shiftLabelled α, hb]
  · show hW.shiftLabel α _ _ _ = _
    rw [hW.shiftLabel_of_fderiv_eq_zero α (by simp)]
    refine ρ.label_congr (Prod.ext ?_ rfl)
    show (positionCoords 0 (k + n)).symm (0, _) = q.1
    rw [hb, AmbientMove.symm_snd_positionCoords]

/-- **Pushing along the inverse shift undoes pushing.** -/
theorem shiftLabelled_shiftBack (α : TwistAction k n V) {W' : (Fin (k + n) → ℝ) × ExtSimplex l → ℝ}
    (hW' : IsShift (hW.shiftLabelled α).I a W') (h : W' = shiftBack a W) :
    hW'.shiftLabelled α = ρ := by
  subst h
  refine LabelledSimplex.ext_label (PBordSimplex.ext rfl (Set.ext fun x ↦ ?_)) fun q hq hq' ↦ ?_
  · rw [hW'.mem_M_shiftLabelled α, hW.mem_M_shiftLabelled α, hW.shiftBack_shiftBack,
      hW.shiftPoint_shiftBack]
  · have hy : shiftPoint a (shiftBack a (shiftBack a W)) q.2
        (positionCoords 0 (k + n) q.1).2 = shiftPoint a W q.2 (positionCoords 0 (k + n) q.1).2 := by
      rw [hW.shiftBack_shiftBack]
    let p : Fin (k + n) → ℝ :=
      shiftPoint a (shiftBack a (shiftBack a W)) q.2 (positionCoords 0 (k + n) q.1).2
    let u := (positionCoords 0 (k + n)).symm ((0 : Fin 0 → ℝ), p)
    have hu : shiftPoint a (shiftBack a W) q.2 (positionCoords 0 (k + n) u).2 =
        (positionCoords 0 (k + n) q.1).2 := by
      simp only [u, p, hy, ContinuousLinearEquiv.apply_symm_apply, hW.shiftPoint_shiftBack]
    have hup : u = (positionCoords 0 (k + n)).symm ((0 : Fin 0 → ℝ), p) := rfl
    have hb : (positionCoords 0 (k + n) u).2 = p := by
      rw [hup, ContinuousLinearEquiv.apply_symm_apply]
    have key : ∀ (x : points ρ.M) (y : Fin (k + n) → ℝ), y = (positionCoords 0 (k + n) q.1).2 →
        hW'.shiftLabel α q.2 p (hW.shiftLabel α q.2 y (ρ.label x)) = ρ.label x := fun x y h ↦ by
      rw [show p = shiftPoint a W q.2 y from hy.trans (congrArg _ h.symm)]
      exact hW.shiftLabel_shiftBack α q.2 y _
    refine (key _ _ hu).trans (ρ.label_congr (Prod.ext ?_ rfl))
    exact (congrArg (fun y ↦ (positionCoords 0 (k + n)).symm ((0 : Fin 0 → ℝ), y)) hu).trans
      (AmbientMove.symm_snd_positionCoords _)

/-- **Pushing commutes with maps of vertices.** -/
theorem shiftLabelled_spatial (α : TwistAction k n V) (f : Fin (m + 1) → Fin (l + 1))
    (hW' : IsShift (ρ.spatial f).I a fun p ↦ W (p.1, ExtSimplex.map f p.2)) :
    (hW.shiftLabelled α).spatial f = hW'.shiftLabelled α := by
  refine LabelledSimplex.ext_label (PBordSimplex.ext rfl (Set.ext fun x ↦ ?_)) fun _ _ _ ↦ rfl
  show Total.map f x ∈ (hW.shiftLabelled α).M ↔ _
  rw [hW.mem_M_shiftLabelled α, hW'.mem_M_shiftLabelled α]
  exact Iff.rfl

/-- **Pushing commutes with selections of intervals.** -/
theorem shiftLabelled_reindex (α : TwistAction k n V)
    (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) (hW' : IsShift (ρ.reindex g).I a W) :
    (hW.shiftLabelled α).reindex g = hW'.shiftLabelled α := by
  refine LabelledSimplex.ext_label (PBordSimplex.ext rfl (Set.ext fun x ↦ ?_)) fun _ _ _ ↦ rfl
  show x ∈ (hW.shiftLabelled α).M ∧ x.2 ∈ boxFamily (ρ.reindex g).I ↔ _
  rw [hW.mem_M_shiftLabelled α, hW'.mem_M_shiftLabelled α]
  exact and_congr Iff.rfl (hW'.isShift_shiftBack.mem_boxFamily_iff x.2.2 x.2.1).symm

/-- **The members of a pushed family.** -/
theorem mem_union_shiftLabelled (α : TwistAction k n V) {s : ExtSimplex l}
    {e : Canon.Bordism.Ambient (k + n)} :
    e ∈ (simplexMembers (hW.shiftLabelled α) s).base.union ↔
      (e.1, shiftPoint a (shiftBack a W) s e.2) ∈ (simplexMembers ρ s).base.union := by
  refine mem_union_stableTuple.trans (Iff.trans (and_congr (Iff.refl (e.1 = 0)) ?_)
    (mem_union_stableTuple (σ := ρ.toPBordSimplex)
      (e := (e.1, shiftPoint a (shiftBack a W) s e.2))).symm)
  show _ ∈ (hW.shiftLabelled α).M ↔ _
  rw [hW.mem_M_shiftLabelled α]
  exact Iff.rfl

/-- **The labels of a pushed family.** -/
theorem label_shiftLabelled (α : TwistAction k n V) (s : ExtSimplex l)
    (e : Canon.Bordism.Ambient (k + n)) :
    (simplexMembers (hW.shiftLabelled α) s).label e =
      ((simplexMembers ρ s).label (e.1, shiftPoint a (shiftBack a W) s e.2)).map
        (hW.shiftLabel α s (shiftPoint a (shiftBack a W) s e.2)) := by
  by_cases he : e ∈ (simplexMembers (hW.shiftLabelled α) s).base.union
  · rw [label_simplexMembers_of_mem _ he,
      label_simplexMembers_of_mem _ ((hW.mem_union_shiftLabelled α).1 he), Option.map_some]
    exact congrArg (fun z ↦ some (hW.shiftLabel α s _ z)) (ρ.label_congr (Prod.ext (by
      ext (i | i)
      · exact i.elim0
      · rfl) rfl))
  · rw [label_simplexMembers_of_notMem _ he,
      label_simplexMembers_of_notMem _ fun h ↦ he ((hW.mem_union_shiftLabelled α).2 h)]
    rfl

end IsShift

end TangleGeneral.Higher
