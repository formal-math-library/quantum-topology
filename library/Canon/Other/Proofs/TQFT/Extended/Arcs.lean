import Canon.Other.Proofs.Lemmas.TQFT.Extended.Immersion
import Canon.Other.Proofs.Lemmas.TQFT.Extended.SideShift
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Spread
import Canon.Other.Proofs.TQFT.Extended.PointDiffeo
import Canon.Other.Proofs.TQFT.Extended.TagDiffeo

/-!
# Arcs over sign-preserving bijections

A sign-preserving bijection between two objects gives a bordism of length one between them, made
of one arc over time for each point, onto which the cylinder on the source maps keeping time. The
arcs pass through two fresh copies of `ℓ²` while they move, so they stay disjoint.

## Main definitions

* `BordismPoints.DiffeoRep.associator`, `braiding`, `leftUnitor`, `rightUnitor`: the structural
  bijections of disjoint unions.
* `MooreBordism.arcs e`: the bordism of arcs over `e`.
* `arcsMap f`: the map of the cylinder onto the arcs.
-/

open Set Filter Topology Real
open scoped ContDiff

noncomputable section

namespace Canon

open SignedSubmanifold

variable {ε : Type*} [InvolutiveNeg ε]

namespace BordismPoints

namespace DiffeoRep

variable {X X' X'' Y Y' : BordismPoints ε}

/-- The identity. -/
@[simps]
protected def refl (X : BordismPoints ε) : X.DiffeoRep X where
  toFun := id
  invFun := id
  isSignedMap_toFun := isSignedMap_id _
  isSignedMap_invFun := isSignedMap_id _
  left_inv _ _ := rfl
  right_inv _ _ := rfl

/-- The inverse. -/
@[simps]
protected def symm (e : X.DiffeoRep X') : X'.DiffeoRep X where
  toFun := e.invFun
  invFun := e.toFun
  isSignedMap_toFun := e.isSignedMap_invFun
  isSignedMap_invFun := e.isSignedMap_toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- The disjoint union of two bijections. -/
@[simps]
def disjUnion (e : X.DiffeoRep X') (e' : Y.DiffeoRep Y') :
    (X.disjUnion Y).DiffeoRep (X'.disjUnion Y') where
  toFun := pointTags.unionMap e.toFun e'.toFun
  invFun := pointTags.unionMap e.invFun e'.invFun
  isSignedMap_toFun := pointTags.isSignedMap_unionMap e.isSignedMap_toFun e'.isSignedMap_toFun
  isSignedMap_invFun :=
    pointTags.isSignedMap_unionMap e.isSignedMap_invFun e'.isSignedMap_invFun
  left_inv := by
    rintro q (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · simp [Tagging.unionMap_left, e.left_inv hx]
    · simp [Tagging.unionMap_right, e'.left_inv hx]
  right_inv := by
    rintro q (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · simp [Tagging.unionMap_left, e.right_inv hx]
    · simp [Tagging.unionMap_right, e'.right_inv hx]

/-- Rebracketing of a disjoint union of three. -/
@[simps]
def associator (X Y Z : BordismPoints ε) :
    ((X.disjUnion Y).disjUnion Z).DiffeoRep (X.disjUnion (Y.disjUnion Z)) where
  toFun := pointTags.assocMap
  invFun := pointTags.assocInvMap
  isSignedMap_toFun := pointTags.isSignedMap_assocMap _ _ _
  isSignedMap_invFun := pointTags.isSignedMap_assocInvMap _ _ _
  left_inv := pointTags.leftInvOn_assocInvMap _ _ _
  right_inv := pointTags.leftInvOn_assocMap _ _ _

/-- The exchange of the two summands. -/
@[simps]
def braiding (X Y : BordismPoints ε) : (X.disjUnion Y).DiffeoRep (Y.disjUnion X) where
  toFun := pointTags.braidMap
  invFun := pointTags.braidMap
  isSignedMap_toFun := pointTags.isSignedMap_braidMap _ _
  isSignedMap_invFun := pointTags.isSignedMap_braidMap _ _
  left_inv := pointTags.leftInvOn_braidMap _ _
  right_inv := pointTags.leftInvOn_braidMap _ _

/-- Dropping the empty object on the left. -/
@[simps]
def leftUnitor (X : BordismPoints ε) : (BordismPoints.empty.disjUnion X).DiffeoRep X where
  toFun := pointTags.desc id id
  invFun := pointTags.right.toFun
  isSignedMap_toFun :=
    pointTags.isSignedMap_desc (Tagging.isSignedMap_of_carrier_eq_empty rfl _) (isSignedMap_id _)
  isSignedMap_invFun := pointTags.isSignedMap_right _ _
  left_inv := pointTags.leftInvOn_right_desc rfl
  right_inv _ _ := pointTags.desc_right _ _ _

/-- Dropping the empty object on the right. -/
@[simps]
def rightUnitor (X : BordismPoints ε) : (X.disjUnion BordismPoints.empty).DiffeoRep X where
  toFun := pointTags.desc id id
  invFun := pointTags.left.toFun
  isSignedMap_toFun :=
    pointTags.isSignedMap_desc (isSignedMap_id _) (Tagging.isSignedMap_of_carrier_eq_empty rfl _)
  isSignedMap_invFun := pointTags.isSignedMap_left _ _
  left_inv := pointTags.leftInvOn_left_desc rfl
  right_inv _ _ := pointTags.desc_left _ _ _

end DiffeoRep

end BordismPoints

/-- The position at time `t` on the arc from `u` to `f u`: it leaves `u` after time `1/8`, moves
through the fresh copies while it interpolates, and rests at `f u` from time `7/8` on. -/
def arcsPosition (f : BordismAmbient → BordismAmbient) (t : ℝ) (u : BordismAmbient) :
    BordismAmbient :=
  interpPosition (smoothTransition (8 * t - 1) * smoothTransition (7 - 8 * t)) 1
    (smoothTransition (3 * t - 1)) (0, u) (0, f u)

variable (f : BordismAmbient → BordismAmbient)

/-- The arcs start at rest. -/
theorem arcsPosition_of_le {t : ℝ} (ht : t ≤ 1 / 8) (u : BordismAmbient) :
    arcsPosition f t u = u := by
  simp [arcsPosition, interpPosition,
    smoothTransition.zero_of_nonpos (show 8 * t - 1 ≤ 0 by linarith),
    smoothTransition.zero_of_nonpos (show 3 * t - 1 ≤ 0 by linarith)]

/-- The arcs end at rest. -/
theorem arcsPosition_of_ge {t : ℝ} (ht : 7 / 8 ≤ t) (u : BordismAmbient) :
    arcsPosition f t u = f u := by
  simp [arcsPosition, interpPosition,
    smoothTransition.zero_of_nonpos (show 7 - 8 * t ≤ 0 by linarith),
    smoothTransition.one_of_one_le (show 1 ≤ 3 * t - 1 by linarith)]

variable {f}

/-- The arcs over an injective map are disjoint. -/
theorem injOn_arcsPosition {S : Set BordismAmbient} (hf : InjOn f S) (t : ℝ) :
    InjOn (arcsPosition f t) S := by
  intro u hu v hv h
  have hU : interpPosition (smoothTransition (8 * t - 1) * smoothTransition (7 - 8 * t)) 1
      (smoothTransition (3 * t - 1)) ((0, u) - (0, v)) ((0, f u) - (0, f v)) = 0 := by
    rw [interpPosition_sub]
    exact sub_eq_zero.2 h
  suffices ((0 : ℝ), u) - (0, v) = 0 ∨ ((0 : ℝ), f u) - (0, f v) = 0 by
    rcases this with h' | h'
    · simpa [Prod.ext_iff, sub_eq_zero] using h'
    · exact hf hu hv (by simpa [Prod.ext_iff, sub_eq_zero] using h')
  rcases le_or_gt (3 * t - 1) 0 with h0 | h0
  · exact eq_zero_or_eq_zero_of_interpPosition (a₂ := 0) (by simp) hU
      (Or.inl ⟨smoothTransition.zero_of_nonpos h0, rfl⟩)
  rcases le_or_gt 1 (3 * t - 1) with h1 | h1
  · exact eq_zero_or_eq_zero_of_interpPosition (a₂ := 1) (by simp) hU
      (Or.inr (Or.inl ⟨smoothTransition.one_of_one_le h1, rfl⟩))
  · refine eq_zero_or_eq_zero_of_interpPosition (a₂ := 0) (by simp) hU
      (Or.inr (Or.inr (Or.inl ⟨?_, rfl, fun h => (h rfl).elim⟩)))
    simp [smoothTransition.one_of_one_le (show 1 ≤ 8 * t - 1 by linarith),
      smoothTransition.one_of_one_le (show 1 ≤ 7 - 8 * t by linarith)]

/-- The arcs over a smooth map are smooth. -/
theorem contDiffOn_arcsPosition {S : Set BordismAmbient} (hf : ContDiffOn ℝ ∞ f S) :
    ContDiffOn ℝ ∞ (fun q : ℝ × BordismAmbient => arcsPosition f q.1 q.2) (univ ×ˢ S) := by
  have hα : ContDiff ℝ ∞ fun q : ℝ × BordismAmbient =>
      smoothTransition (8 * q.1 - 1) * smoothTransition (7 - 8 * q.1) :=
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)).mul
      (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_fst)))
  have ha : ContDiff ℝ ∞ fun q : ℝ × BordismAmbient => smoothTransition (3 * q.1 - 1) :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have hu : ContDiffOn ℝ ∞ (fun q : ℝ × BordismAmbient => q.2) (univ ×ˢ S) :=
    contDiff_snd.contDiffOn
  have hfu : ContDiffOn ℝ ∞ (fun q : ℝ × BordismAmbient => f q.2) (univ ×ˢ S) :=
    hf.comp hu fun q hq => hq.2
  have hL := (freshLeft.toContinuousLinearMap.contDiff (n := ∞)).comp_contDiffOn hu
  have hR := (freshRight.toContinuousLinearMap.contDiff (n := ∞)).comp_contDiffOn hfu
  have ha' := ha.contDiffOn (s := univ ×ˢ S)
  have hα' := hα.contDiffOn (s := univ ×ˢ S)
  simp only [arcsPosition, interpPosition, mul_zero, zero_smul, smul_zero, add_zero]
  exact (((contDiffOn_const.sub hα').smul (((contDiffOn_const.sub ha').smul hu).add
    (ha'.smul hfu))).add (hα'.smul (((contDiffOn_const.sub ha').smul hL).add (ha'.smul hR))))

/-- The map of the cylinder onto the arcs. -/
def arcsMap (f : BordismAmbient → BordismAmbient) (q : ℝ × BordismAmbient) :
    ℝ × BordismAmbient :=
  (q.1, arcsPosition f q.1 q.2)

/-- The map of the arcs back to the cylinder on `S`. -/
def arcsInvMap (f : BordismAmbient → BordismAmbient) (S : Set BordismAmbient)
    (q : ℝ × BordismAmbient) : ℝ × BordismAmbient :=
  (q.1, Function.invFunOn (arcsPosition f q.1) S q.2)

namespace BordismPoints

/-- A tangent vector of an object vanishes. -/
theorem eq_zero_of_mem_span_tangentConeAt (X : BordismPoints ε) {p w : BordismAmbient}
    (hp : p ∈ X.toSubmanifold.carrier)
    (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ X.toSubmanifold.carrier p)) : w = 0 := by
  obtain ⟨c, hc⟩ := X.toSubmanifold.isSubmanifold p hp
  rw [← c.fderiv_param_coord ⟨hp, hc⟩ hw, Subsingleton.elim (fderiv ℝ c.coord p w) 0, map_zero]

namespace DiffeoRep

variable {X X' : BordismPoints ε} (e : X.DiffeoRep X')

/-- The map back is left inverse to the map onto the arcs. -/
theorem leftInvOn_arcsInvMap :
    LeftInvOn (arcsInvMap e.toFun X.toSubmanifold.carrier) (arcsMap e.toFun)
      X.toSubmanifold.cylinder.carrier := fun q hq =>
  Prod.ext rfl ((injOn_arcsPosition e.left_inv.injOn q.1).leftInvOn_invFunOn hq.2)

/-- The arcs over a bijection form a signed submanifold. -/
theorem exists_arcs : ∃ C : SignedSubmanifold ε 1 (ℝ × BordismAmbient),
    C.carrier = arcsMap e.toFun '' X.toSubmanifold.cylinder.carrier ∧
      IsSignedMap (arcsMap e.toFun) X.toSubmanifold.cylinder C ∧
      IsSignedMap (arcsInvMap e.toFun X.toSubmanifold.carrier) C X.toSubmanifold.cylinder := by
  set S := X.toSubmanifold.carrier
  have hpos := contDiffOn_arcsPosition e.isSignedMap_toFun.2.1
  have hφ : ContDiffOn ℝ ∞ (arcsMap e.toFun) (univ ×ˢ S) := contDiff_fst.contDiffOn.prodMk hpos
  have hgf := e.leftInvOn_arcsInvMap
  refine exists_image hφ (fun p hp w hw hD => ?_) hgf ?_
  · have hd : HasFDerivWithinAt (arcsMap e.toFun) ((ContinuousLinearMap.fst ℝ ℝ BordismAmbient).prod
        (fderivWithin ℝ (fun q => arcsPosition e.toFun q.1 q.2) (univ ×ˢ S) p)) (univ ×ˢ S) p :=
      hasFDerivAt_fst.hasFDerivWithinAt.prodMk
        ((hpos.differentiableOn (by simp)) p hp).hasFDerivWithinAt
    have h := (HasFDerivWithinAt.fderivWithin_apply hd hw).symm.trans hD
    have h1 : w.1 = 0 := congrArg Prod.fst h
    have h2 : w.2 = 0 := X.eq_zero_of_mem_span_tangentConeAt hp.2
      (HasFDerivWithinAt.mapsTo_span_tangentConeAt hasFDerivAt_snd.hasFDerivWithinAt
        (show MapsTo Prod.snd (univ ×ˢ S) S from fun q hq => hq.2) hw)
    exact Prod.ext h1 h2
  · refine continuousOn_of_leftInvOn_of_isCompact hφ.continuousOn hgf.injOn ?_ ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      rwa [hgf hp]
    · rintro _ ⟨p, hp, rfl⟩
      rw [hgf hp]
    · intro y _
      refine ⟨Icc (y.1 - 1) (y.1 + 1) ×ˢ S, fun q hq => ⟨trivial, hq.2⟩,
        isCompact_Icc.prod X.isCompact, ?_⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (continuousAt_fst.preimage_mem_nhds
        (Icc_mem_nhds (show y.1 - 1 < y.1 by linarith) (show y.1 < y.1 + 1 by linarith)))]
      rintro _ ⟨p, hp, rfl⟩ hz
      rw [hgf hp]
      exact ⟨hz, hp.2⟩

/-- The signed curve of arcs over a bijection. -/
def arcsCurve : SignedSubmanifold ε 1 (ℝ × BordismAmbient) := e.exists_arcs.choose

/-- The points of the arcs. -/
theorem carrier_arcsCurve :
    e.arcsCurve.carrier = arcsMap e.toFun '' X.toSubmanifold.cylinder.carrier :=
  e.exists_arcs.choose_spec.1

/-- The map onto the arcs is a signed map. -/
theorem isSignedMap_arcsMap :
    IsSignedMap (arcsMap e.toFun) X.toSubmanifold.cylinder e.arcsCurve :=
  e.exists_arcs.choose_spec.2.1

/-- The map back from the arcs is a signed map. -/
theorem isSignedMap_arcsInvMap :
    IsSignedMap (arcsInvMap e.toFun X.toSubmanifold.carrier) e.arcsCurve
      X.toSubmanifold.cylinder :=
  e.exists_arcs.choose_spec.2.2

/-- The arcs are the only signed curve with their points that receives the cylinder by the map
onto the arcs. -/
theorem arcsCurve_unique {C : SignedSubmanifold ε 1 (ℝ × BordismAmbient)}
    (hC : C.carrier = arcsMap e.toFun '' X.toSubmanifold.cylinder.carrier)
    (h : IsSignedMap (arcsMap e.toFun) X.toSubmanifold.cylinder C) : C = e.arcsCurve := by
  refine eq_of_agreeOn_univ (agreeOn_of_isSignedMap h e.isSignedMap_arcsMap isOpen_univ
    (fun q _ hq => ?_) fun q _ hq => ?_)
  · obtain ⟨p, hp, rfl⟩ := hC ▸ hq
    exact ⟨p, hp, rfl, EventuallyEq.rfl⟩
  · obtain ⟨p, hp, rfl⟩ := e.carrier_arcsCurve ▸ hq
    exact ⟨p, hp, rfl, EventuallyEq.rfl⟩

/-- The arcs are the cylinder on the source before time `1/8`. -/
theorem agreeOn_arcsCurve_source :
    AgreeOn (Iio (1 / 8) ×ˢ univ) e.arcsCurve X.toSubmanifold.cylinder := by
  refine agreeOn_of_isSignedMap e.isSignedMap_arcsMap (isSignedMap_id _)
    (isOpen_Iio.prod isOpen_univ) (fun q hU hq => ?_) fun q hU hq => ⟨q, hq, rfl, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := e.carrier_arcsCurve ▸ hq
    refine ⟨p, hp, rfl, eventually_nhdsWithin_of_eventually_nhds ?_⟩
    filter_upwards [continuous_fst.continuousAt.eventually
      (eventually_lt_nhds (show p.1 < 1 / 8 from hU.1))] with r hr
    exact Prod.ext rfl (arcsPosition_of_le _ hr.le _)
  · refine eventually_nhdsWithin_of_eventually_nhds ?_
    filter_upwards [continuous_fst.continuousAt.eventually
      (eventually_lt_nhds (show q.1 < 1 / 8 from hU.1))] with r hr
    exact Prod.ext rfl (arcsPosition_of_le _ hr.le _)

/-- The arcs are the cylinder on the target after time `7/8`. -/
theorem agreeOn_arcsCurve_target :
    AgreeOn (Ioi (7 / 8) ×ˢ univ) e.arcsCurve X'.toSubmanifold.cylinder := by
  have hev : ∀ p : ℝ × BordismAmbient, 7 / 8 < p.1 →
      arcsMap e.toFun =ᶠ[𝓝[X.toSubmanifold.cylinder.carrier] p] Prod.map id e.toFun :=
    fun p hp => eventually_nhdsWithin_of_eventually_nhds (by
      filter_upwards [continuous_fst.continuousAt.eventually (eventually_gt_nhds hp)] with r hr
      exact Prod.ext rfl (arcsPosition_of_ge _ hr.le _))
  refine agreeOn_of_isSignedMap e.isSignedMap_arcsMap e.isSignedMap_toFun.cylinder
    (isOpen_Ioi.prod isOpen_univ) (fun q hU hq => ?_) fun q hU hq => ?_
  · obtain ⟨p, hp, rfl⟩ := e.carrier_arcsCurve ▸ hq
    exact ⟨p, hp, rfl, hev p hU.1⟩
  · exact ⟨(q.1, e.invFun q.2), ⟨trivial, e.isSignedMap_invFun.1 hq.2⟩,
      Prod.ext rfl (e.right_inv hq.2), hev _ hU.1⟩

end DiffeoRep

end BordismPoints

namespace MooreBordism

variable {X X' : BordismPoints ε} (e : X.DiffeoRep X')

/-- The promotion of a sign-preserving bijection of points to a 1-bordism: the product of the
source with the interval `[0, 1]`, embedded as arcs which join each point to its image.



-/
def arcs : MooreBordism X X' where
  length := 1
  toSubmanifold := e.arcsCurve
  length_nonneg := zero_le_one
  isCompact_slab := by
    have h : e.arcsCurve.carrier ∩ Icc (0 : ℝ) 1 ×ˢ univ =
        arcsMap e.toFun '' (Icc 0 1 ×ˢ X.toSubmanifold.carrier) := by
      rw [e.carrier_arcsCurve]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨p, hp, rfl⟩, ht, -⟩
        exact ⟨p, ⟨ht, hp.2⟩, rfl⟩
      · rintro _ ⟨p, ⟨ht, hp⟩, rfl⟩
        exact ⟨⟨p, ⟨trivial, hp⟩, rfl⟩, ht, trivial⟩
    rw [h]
    exact (isCompact_Icc.prod X.isCompact).image_of_continuousOn
      (e.isSignedMap_arcsMap.2.1.continuousOn.mono fun q hq => ⟨trivial, hq.2⟩)
  exists_collar := ⟨1 / 8, by norm_num, e.agreeOn_arcsCurve_source, by
    rw [show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num]; exact e.agreeOn_arcsCurve_target⟩

/-- The map back is right inverse to the map onto the arcs. -/
theorem rightInvOn_arcsInvMap :
    LeftInvOn (arcsMap e.toFun) (arcsInvMap e.toFun X.toSubmanifold.carrier)
      (arcs e).toSubmanifold.carrier := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := e.carrier_arcsCurve ▸ hq
  rw [e.leftInvOn_arcsInvMap hp]

/-- The map onto the arcs is the identity near and before their start. -/
theorem arcsMap_of_le {p : ℝ × BordismAmbient} (hp : p.1 ≤ 1 / 8) : arcsMap e.toFun p = p :=
  Prod.ext rfl (arcsPosition_of_le _ hp _)

/-- The map onto the arcs is the bijection near and after their end. -/
theorem arcsMap_of_ge {p : ℝ × BordismAmbient} (hp : 7 / 8 ≤ p.1) :
    arcsMap e.toFun p = (p.1, e.toFun p.2) :=
  Prod.ext rfl (arcsPosition_of_ge _ hp _)

end MooreBordism

end Canon
