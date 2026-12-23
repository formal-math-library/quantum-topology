import Canon.Other.Proofs.Lemmas.TQFT.BHMV.FieldTheory.Vectors
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Finiteness
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.StandardPair
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.StandardPush
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ThetaValue
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Transport

/-!
# Finiteness from a standard pair

The composite of the two bordisms of a standard pair is the three-sphere, so with links in both
sides its invariant is a linear function of the skein class in space of the union of the links.
If the links of the handlebodies separate the vectors and those of the complement span them, the
space of the surface is therefore controlled by the state space of the handlebodies: it is
finite-dimensional as soon as that space is.

## Main definitions

* `Canon.StandardPair.nearMap`, `farMap`: the two sides of a standard pair in space;
* `Canon.StandardPair.farLink`: a link of the complement in space;
* `Canon.StandardPair.fillingPair`, `testPair`: the weighted bordisms.

## Main results

* `Canon.StandardPair.exists_theta_comp`: the invariant of a composite of the two sides;
* `Canon.StandardPair.finite_bhmvSpace`.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.StandardPair

variable {S : ExtendedSurface} {genera : List ℕ}
  {c : S.surface.reverse.carrier × openUnitInterval → standardHandlebodyUnion genera}
  (hc : IsBoundaryCollar (Skein.thickeningOrientation S.surface.reverse.orientation)
    (standardHandlebodyOrientation genera) c)
  {p₀ : standardHandlebodyUnion genera} (hp₀ : p₀ ∉ range c)

/-- A point of the moved handlebodies in the handlebodies. -/
def nearMap (z : (reverseDomain (p₀ := p₀) hc).Space) : standardHandlebodyUnion genera :=
  ⟨(reverseDomain (p₀ := p₀) hc).val z + p₀, by
    obtain ⟨q, -, hq⟩ := (reverseDomain (p₀ := p₀) hc).val_mem z
    rw [← hq, sub_add_cancel]
    exact q.2⟩

theorem nearMap_mem_lowerPart (z : (reverseDomain (p₀ := p₀) hc).Space) :
    (nearMap hc z : EuclideanSpace ℝ (Fin 3)) ∈ IsBoundaryCollar.lowerPart c (height 0) := by
  obtain ⟨q, hq, hqz⟩ := (reverseDomain (p₀ := p₀) hc).val_mem z
  exact ⟨q, hq, by show (q : EuclideanSpace ℝ (Fin 3)) = _ + _; rw [← hqz, sub_add_cancel]⟩

theorem contMDiff_nearMap : ContMDiff (collarModel 2) (𝓡 3) ∞ (nearMap (p₀ := p₀) hc) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact ((contDiff_id.add contDiff_const).contMDiff).comp
    (reverseDomain (p₀ := p₀) hc).contMDiff_val

theorem injective_nearMap : Injective (nearMap (p₀ := p₀) hc) := fun _ _ h =>
  (reverseDomain (p₀ := p₀) hc).val_injective (add_right_cancel (congrArg Subtype.val h))

theorem isOrientationPreserving_val_nearMap :
    IsOrientationPreserving (reverseDomain (p₀ := p₀) hc).orientation (standardOrientation 3)
      (Subtype.val ∘ nearMap (p₀ := p₀) hc) := fun z => by
  have ht : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
      (fun p : EuclideanSpace ℝ (Fin 3) => p + p₀)
      ((reverseDomain (p₀ := p₀) hc).val z) := by
    show PreservesOrientation (differential (𝓡 3) (𝓡 3) _ _).toLinearMap _ _
    rw [differential, mfderiv_eq_fderiv, show fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) =>
        p + p₀) _ = ContinuousLinearMap.id ℝ _ from ((hasFDerivAt_id _).add_const _).fderiv]
    exact preservesOrientation_id _
  exact ht.comp ((reverseDomain (p₀ := p₀) hc).isOrientationPreserving_val z)
    ((contDiff_id.add contDiff_const).contMDiff.mdifferentiableAt (n := ∞) (by simp))
    (((reverseDomain (p₀ := p₀) hc).contMDiff_val z).mdifferentiableAt (by simp))

theorem isOrientationPreserving_nearMap :
    IsOrientationPreserving (reverseDomain (p₀ := p₀) hc).orientation
      (standardHandlebodyOrientation genera) (nearMap (p₀ := p₀) hc) := fun z =>
  PreservesOrientationAt.of_comp_left (g := Subtype.val)
    (isOrientationPreserving_standardHandlebodyOrientation genera _)
    (isOrientationPreserving_val_nearMap hc z)
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    ((contMDiff_nearMap hc).mdifferentiableAt (by simp))

/-- A point of the complement in space. -/
def farMap (z : ((reverseDomain hc).outside (zero_mem_carrier hc hp₀)
    (zero_notMem_range hc hp₀)).Space) : EuclideanSpace ℝ (Fin 3) :=
  Tie.inversion (((reverseDomain hc).outside (zero_mem_carrier hc hp₀)
    (zero_notMem_range hc hp₀)).val z) + p₀

theorem injective_farMap : Injective (farMap hc hp₀) := fun z z' h => by
  refine Manifold.CollaredDomain.val_injective _ ?_
  rw [← Tie.inversion_inversion (Manifold.CollaredDomain.val _ z), add_right_cancel h,
    Tie.inversion_inversion]

theorem isLocalDiffeomorph_add_const (v : EuclideanSpace ℝ (Fin 3)) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun u : EuclideanSpace ℝ (Fin 3) => u + v) :=
  ({ toEquiv := Equiv.addRight v
     contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
     contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff } :
    EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)).isLocalDiffeomorph

theorem isLocalDiffeomorphAt_farMap {z : (complement hc hp₀).carrier}
    (hz : (collarModel 2).IsInteriorPoint z)
    (hz0 : ((reverseDomain hc).outside (zero_mem_carrier hc hp₀)
      (zero_notMem_range hc hp₀)).val z ≠ 0) :
    IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞
      (farMap hc hp₀ : (complement hc hp₀).carrier → EuclideanSpace ℝ (Fin 3)) z := by
  have hn := (LinkedBordism.notMem_zeroSections (complement hc hp₀) hz).2
  exact ((((reverseDomain hc).outside (zero_mem_carrier hc hp₀)
    (zero_notMem_range hc hp₀)).isLocalDiffeomorphAt_val
      fun ⟨q, hq, e⟩ => hn ⟨q.1, by cases q; cases hq; exact e⟩).comp _ _
    (Tie.isLocalDiffeomorphAt_inversion hz0)).comp _ _
      (isLocalDiffeomorph_add_const _ _)

/-- An interior point of the complement lies in space outside the handlebodies below height one
half. -/
theorem farMap_notMem_lowerPart {z : (complement hc hp₀).carrier}
    (hz : (collarModel 2).IsInteriorPoint z)
    (hz0 : ((reverseDomain hc).outside (zero_mem_carrier hc hp₀)
      (zero_notMem_range hc hp₀)).val z ≠ 0) :
    farMap hc hp₀ z ∉ IsBoundaryCollar.lowerPart c (height 0) := by
  rintro ⟨q, hq, hqz⟩
  set D := reverseDomain (p₀ := p₀) hc
  set D' := D.outside (zero_mem_carrier hc hp₀) (zero_notMem_range hc hp₀)
  have hmem : Tie.inversion (D'.val z) ∈ D.carrier :=
    ⟨q, hq, sub_eq_iff_eq_add.2 hqz⟩
  obtain ⟨⟨x, s⟩, hs, hxs⟩ : Tie.inversion (D'.val z) ∈ D.collarMap '' {p | p.2 = 0} := by
    by_contra hcon
    exact ((D'.val_mem z).resolve_left hz0) ⟨hmem, hcon⟩
  obtain rfl : s = 0 := hs
  refine (LinkedBordism.notMem_zeroSections (complement hc hp₀) hz).2 ⟨x, D'.val_injective ?_⟩
  show Tie.inversion (D.collarMap (x, -Manifold.halfLineCoord 0)) = D'.val z
  rw [Manifold.halfLineCoord_eq_zero.2 rfl, neg_zero, hxs, Tie.inversion_inversion]

/-- Space in the sphere, after moving a given point to the origin. -/
def sphereShift (v₀ v : EuclideanSpace ℝ (Fin 3)) : SphereThree :=
  toSphereThree (v - v₀)

theorem isLocalDiffeomorph_sphereShift (v₀ : EuclideanSpace ℝ (Fin 3)) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (sphereShift v₀) := fun v =>
  ((isLocalDiffeomorph_add_const (-v₀) v).comp _ _
    (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _)).congr_of_eventuallyEq
      (.of_forall fun u => by simp [sphereShift, sub_eq_add_neg])

theorem injective_sphereShift (v₀ : EuclideanSpace ℝ (Fin 3)) : Injective (sphereShift v₀) :=
  toSphereThree_injective.comp sub_left_injective

theorem isOrientationPreserving_sphereShift (v₀ : EuclideanSpace ℝ (Fin 3)) :
    IsOrientationPreserving (standardOrientation 3) (ManifoldOrientation.sphere 3)
      (sphereShift v₀) := fun v => by
  refine PreservesOrientationAt.comp (g := toSphereThree)
    (f := fun u : EuclideanSpace ℝ (Fin 3) => u - v₀) (preservesOrientationAt_toSphereThree _)
    ?_ (contMDiff_toSphereThree.mdifferentiableAt (by simp))
    ((contDiff_id.sub contDiff_const).contMDiff.mdifferentiableAt (n := ∞) (by simp))
  show PreservesOrientation (differential (𝓡 3) (𝓡 3) _ _).toLinearMap _ _
  rw [differential, mfderiv_eq_fderiv, show fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 3) =>
      u - v₀) v = ContinuousLinearMap.id ℝ _ from ((hasFDerivAt_id _).sub_const _).fderiv]
  exact preservesOrientation_id _

/-- A link of the interior of the complement that misses the point at infinity, as a link of
space. -/
def farLink (L : FramedLink (collarModel 2) (complement hc hp₀).carrier)
    (hL : ∀ i t, (L.band i t).proj ∈ (collarModel 2).interior (complement hc hp₀).carrier)
    (hL0 : ∀ i t, ((reverseDomain hc).outside (zero_mem_carrier hc hp₀)
      (zero_notMem_range hc hp₀)).val (L.band i t).proj ≠ 0) :
    FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  L.mapAt (f := (farMap hc hp₀ : (complement hc hp₀).carrier → EuclideanSpace ℝ (Fin 3)))
    (injective_farMap hc hp₀)
    fun i t => isLocalDiffeomorphAt_farMap hc hp₀ (hL i t) (hL0 i t)

theorem disjoint_farLink_lowerPart
    (L : FramedLink (collarModel 2) (complement hc hp₀).carrier) {hL hL0} :
    Disjoint (farLink hc hp₀ L hL hL0).image (IsBoundaryCollar.lowerPart c (height 0)) := by
  refine disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
  exact farMap_notMem_lowerPart hc hp₀ (hL i t) (hL0 i t) hx'

theorem disjoint_farLink_nearMap
    (L : FramedLink (collarModel 2) (complement hc hp₀).carrier) {hL hL0} :
    Disjoint (farLink hc hp₀ L hL hL0).image (range (Subtype.val ∘ nearMap (p₀ := p₀) hc)) :=
  (disjoint_farLink_lowerPart hc hp₀ L).mono_right
    (range_subset_iff.2 (nearMap_mem_lowerPart hc))

/-- The complement with a weight. -/
def fillingPair (w : ℤ) : WeightedBordism ExtendedSurface.empty S :=
  ⟨complement hc hp₀, w⟩

/-- The handlebodies with a weight. -/
def testPair (w : ℤ) : WeightedBordism S ExtendedSurface.empty :=
  ⟨handlebodies (p₀ := p₀) hc, w⟩

variable {p : ℕ} {a : ℂˣ}
  {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}

/-- If the invariant of the sphere containing a link is linear in the skein class of the link,
then the invariant of the two sides of a standard pair is linear in the skein class in space of
the union of their links. -/
theorem exists_theta_comp (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    (hlin : ∀ A : ClosedOrientedManifold 3, ConnectedSpace A.carrier →
      ∃ Φ : SkeinModule A.orientation ℂ a →ₗ[ℂ] ℂ, ∀ (K : FramedLink (𝓡 3) A.carrier) v,
        A.IsPairValue p a K v → v = Φ (SkeinModule.mk A.orientation ℂ a K)) (w w' : ℤ) :
    ∃ β : SkeinModule (standardOrientation 3) ℂ a →ₗ[ℂ] ℂ,
      ∀ (L : FramedLink (collarModel 2) (complement hc hp₀).carrier) (hL hL0)
        (K : FramedLink (collarModel 2) (reverseDomain (p₀ := p₀) hc).Space) (hK),
        θ (((fillingPair hc hp₀ w).withLink L hL).comp
          ((testPair (p₀ := p₀) hc w').withLink K hK)) =
          β (SkeinModule.unionMap ℂ a (contMDiff_subtype_val.comp (contMDiff_nearMap hc))
            (Subtype.val_injective.comp (injective_nearMap hc))
            (isOrientationPreserving_val_nearMap (p₀ := p₀) hc)
            (farLink hc hp₀ L hL hL0) (disjoint_farLink_nearMap hc hp₀ L)
            (SkeinModule.mk (I := collarModel 2) (reverseDomain (p₀ := p₀) hc).orientation ℂ a
              K)) := by
  have hconn : ConnectedSpace orientedSphereThree.carrier := Subtype.connectedSpace
    (isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0
      zero_le_one)
  obtain ⟨Φ, hΦ⟩ := hlin orientedSphereThree hconn
  obtain ⟨Ψ, hΨ, hΨo⟩ := exists_diffeomorph_sphere hc hp₀
  let σ : EuclideanSpace ℝ (Fin 3) → SphereThree := sphereShift p₀
  have hσl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ σ := isLocalDiffeomorph_sphereShift _
  have hσi : Injective σ := injective_sphereShift _
  have hσo : IsOrientationPreserving (standardOrientation 3) (ManifoldOrientation.sphere 3) σ :=
    isOrientationPreserving_sphereShift _
  refine ⟨LinkDiagram.bhmvKappa p a ^
      ((fillingPair hc hp₀ w).comp (testPair (p₀ := p₀) hc w')).weight •
    Φ.comp (SkeinModule.map ℂ a hσl.contMDiff hσi hσo), fun L hL hL0 K hK => ?_⟩
  set W := ((fillingPair hc hp₀ w).withLink L hL).comp ((testPair (p₀ := p₀) hc w').withLink K hK)
  set X := (K.map (I := collarModel 2)
      (f := fun z : (reverseDomain (p₀ := p₀) hc).Space =>
        (nearMap hc z : EuclideanSpace ℝ (Fin 3)))
      (contMDiff_subtype_val.comp (contMDiff_nearMap hc))
      (Subtype.val_injective.comp (injective_nearMap hc))
      (isOrientationPreserving_val_nearMap (p₀ := p₀) hc).injective_mfderiv).union
    (farLink hc hp₀ L hL hL0) (K.disjoint_image_map _ _ _ (disjoint_farLink_nearMap hc hp₀ L))
    with hX
  let Ψ' : W.bordism.carrier ≃ₘ^∞⟮collarModel 2, 𝓡 3⟯ SphereThree := Ψ
  have hsupp : tangentMap (collarModel 2) (𝓡 3) Ψ' '' W.link.support =
      (X.map hσl.contMDiff hσi hσo.injective_mfderiv).support := by
    have hσd : ∀ v, MDifferentiableAt (𝓡 3) (𝓡 3) σ v := hσl.mdifferentiable (by simp)
    rw [FramedLink.support_map, hX, FramedLink.support_union, FramedLink.support_map, image_union]
    refine (LinkedBordism.image_support_comp _ _ (g := Ψ')
      fun x _ => Ψ'.mdifferentiable (by simp) x).trans ?_
    refine (union_comm _ _).trans ?_
    congr 1
    · refine Eq.trans ?_ (image_image_tangentMap (fun v _ =>
        ((contMDiff_subtype_val.comp (contMDiff_nearMap (p₀ := p₀) hc)) v.proj).mdifferentiableAt
          (by simp)) fun v _ => hσd _).symm
      refine image_tangentMap_congr fun v _ => .of_forall fun z => ?_
      show Ψ (((complement hc hp₀).gluing (handlebodies (p₀ := p₀) hc)).inr z) =
        toSphereThree (_ + _ - _)
      rw [hΨ, add_sub_cancel_right]
      rfl
    · rw [show (farLink hc hp₀ L hL hL0).support = tangentMap (collarModel 2) (𝓡 3)
        (farMap hc hp₀ : (complement hc hp₀).carrier → EuclideanSpace ℝ (Fin 3)) '' L.support from
          FramedLink.support_mapAt L _ _]
      refine Eq.trans ?_ (image_image_tangentMap (fun v hv => ?_) fun v _ => hσd _).symm
      swap
      · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hv
        exact (isLocalDiffeomorphAt_farMap hc hp₀ (hL i t) (hL0 i t)).mdifferentiableAt (by simp)
      refine image_tangentMap_congr fun v hv => ?_
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hv
      filter_upwards [((reverseDomain hc).outside (zero_mem_carrier hc hp₀)
        (zero_notMem_range hc hp₀)).continuous_val.continuousAt.preimage_mem_nhds
          (isOpen_compl_singleton.mem_nhds (hL0 i t))] with z hz
      show Ψ (((complement hc hp₀).gluing (handlebodies (p₀ := p₀) hc)).inl z) =
        toSphereThree (_ + _ - _)
      rw [hΨ, add_sub_cancel_right, Tie.toSphereThree_inversion hz]
      rfl
  have hW : W.link.support = tangentMap (𝓡 3) (collarModel 2) Ψ'.symm ''
      (X.map hσl.contMDiff hσi hσo.injective_mfderiv).support := by
    rw [← hsupp, image_image_tangentMap (fun v _ => Ψ'.mdifferentiable (by simp) _)
      fun v _ => Ψ'.symm.mdifferentiable (by simp) _]
    conv_lhs => rw [← image_id W.link.support]
    refine image_congr fun v _ => ?_
    rw [show ⇑Ψ'.symm ∘ ⇑Ψ' = id from funext Ψ'.symm_apply_apply, tangentMap_id]
  obtain ⟨v, hv, hθv⟩ := (LinkedBordism.isThetaValue_iff_of_diffeomorph (W := W)
    (X := orientedSphereThree) (φ := Ψ'.symm)
    (IsOrientationPreserving.symm_diffeomorph (φ := Ψ') hΨo) hW).1 (hθ W)
  rw [hθv, hΦ _ v hv, SkeinModule.unionMap_mk, LinearMap.smul_apply, LinearMap.comp_apply,
    smul_eq_mul]
  exact congrArg (fun x => LinkDiagram.bhmvKappa p a ^ W.weight * Φ x)
    (SkeinModule.map_mk hσl.contMDiff hσi hσo X).symm

/-- If the vectors of links in the complement span the space of the surface and the links of the
handlebodies separate its vectors, the space is finite-dimensional whenever the state space of
the handlebodies is. -/
theorem finite_bhmvSpace [Nonempty S.surface.carrier]
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    (hlin : ∀ A : ClosedOrientedManifold 3, ConnectedSpace A.carrier →
      ∃ Φ : SkeinModule A.orientation ℂ a →ₗ[ℂ] ℂ, ∀ (K : FramedLink (𝓡 3) A.carrier) v,
        A.IsPairValue p a K v → v = Φ (SkeinModule.mk A.orientation ℂ a K)) (w w' : ℤ)
    (hspan : Submodule.span ℂ {u | ∃ (L : FramedLink (collarModel 2) (complement hc hp₀).carrier)
      (hL : ∀ i t, (L.band i t).proj ∈ (collarModel 2).interior (complement hc hp₀).carrier),
      (∀ i t, ((reverseDomain hc).outside (zero_mem_carrier hc hp₀)
        (zero_notMem_range hc hp₀)).val (L.band i t).proj ≠ 0) ∧
      u = bhmvSpace.vector θ ((fillingPair hc hp₀ w).withLink L hL)} = ⊤)
    (hsep : ∀ v : bhmvSpace θ S,
      (∀ (K : FramedLink (collarModel 2) (handlebodies (p₀ := p₀) hc).carrier) (hK),
        bhmvSpace.evaluate θ ((testPair (p₀ := p₀) hc w').withLink K hK) v = 0) → v = 0)
    [Module.Finite ℂ (bhmvStateSpace ℂ a genera)] :
    Module.Finite ℂ (bhmvSpace θ S) := by
  obtain ⟨β, hβ⟩ := exists_theta_comp hc hp₀ hθ hlin w w'
  have : Nonempty S.surface.reverse.carrier := ‹Nonempty S.surface.carrier›
  let Test := {K : FramedLink (collarModel 2) (handlebodies (p₀ := p₀) hc).carrier //
    ∀ i t, (K.band i t).proj ∈ (collarModel 2).interior (handlebodies (p₀ := p₀) hc).carrier}
  let T : (Test →₀ ℂ) →ₗ[ℂ] Module.Dual ℂ (bhmvSpace θ S) := Finsupp.linearCombination ℂ
    fun K => bhmvSpace.evaluate θ ((testPair (p₀ := p₀) hc w').withLink K.1 K.2)
  let skein : (Test →₀ ℂ) →ₗ[ℂ]
      SkeinModule (I := collarModel 2) (reverseDomain (p₀ := p₀) hc).orientation ℂ a :=
    Finsupp.linearCombination ℂ fun K =>
      SkeinModule.mk (I := collarModel 2) (reverseDomain (p₀ := p₀) hc).orientation ℂ a K.1
  let state : (Test →₀ ℂ) →ₗ[ℂ] bhmvStateSpace ℂ a genera :=
    (Submodule.mkQ _).comp ((SkeinModule.map ℂ a (contMDiff_nearMap hc) (injective_nearMap hc)
      (isOrientationPreserving_nearMap (p₀ := p₀) hc)).comp skein)
  have hker : LinearMap.ker state ≤ LinearMap.ker T := fun x hx => by
    refine LinearMap.mem_ker.2 (LinearMap.ext_on hspan ?_)
    rintro _ ⟨L, hL, hL0, rfl⟩
    rw [LinearMap.zero_apply]
    have key : ∀ y, T y (bhmvSpace.vector θ ((fillingPair hc hp₀ w).withLink L hL)) =
        β (SkeinModule.unionMap ℂ a (contMDiff_subtype_val.comp (contMDiff_nearMap hc))
          (Subtype.val_injective.comp (injective_nearMap hc))
          (isOrientationPreserving_val_nearMap (p₀ := p₀) hc)
          (farLink hc hp₀ L hL hL0) (disjoint_farLink_nearMap hc hp₀ L) (skein y)) := by
      intro y
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
      | single K r =>
        simp only [T, skein, Finsupp.linearCombination_single, LinearMap.smul_apply, map_smul,
          bhmvSpace.evaluate_vector, hβ L hL hL0 K.1 K.2]
    rw [key x]
    have hrad := (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.mem_ker.1 hx)
    rw [IsBoundaryCollar.unionMap_eq_zero_of_mem_pairingRadical hc
      (contMDiff_nearMap hc) (injective_nearMap hc) (isOrientationPreserving_nearMap (p₀ := p₀) hc)
      (nearMap_mem_lowerPart hc) hrad (farLink hc hp₀ L hL hL0)
      (disjoint_farLink_lowerPart hc hp₀ L) (isOrientationPreserving_val_nearMap hc)
      (disjoint_farLink_nearMap hc hp₀ L), map_zero]
  have : Module.Finite ℂ ((Test →₀ ℂ) ⧸ LinearMap.ker state) :=
    Module.Finite.equiv state.quotKerEquivRange.symm
  have hfin : Module.Finite ℂ (LinearMap.range T) := by
    rw [← Submodule.range_liftQ (LinearMap.ker state) T hker]
    infer_instance
  refine Module.Finite.of_injective
    ((LinearMap.range T).subtype.dualMap.comp (Module.Dual.eval ℂ (bhmvSpace θ S)))
    (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun v hv => hsep v fun K hK => ?_))
  exact LinearMap.congr_fun hv ⟨bhmvSpace.evaluate θ ((testPair (p₀ := p₀) hc w').withLink K hK),
    Finsupp.single (⟨K, hK⟩ : Test) 1, by simp [T]⟩

end Canon.StandardPair
