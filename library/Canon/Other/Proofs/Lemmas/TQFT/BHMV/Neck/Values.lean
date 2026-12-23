import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Plane
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SphereValues
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ConnectedFiniteness
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.FieldTheory.Theta
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.JoinSpan
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Neck.BallSpan
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Neck.Filling
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ReverseValue
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ThetaExistence
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ThetaInvariance
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Units
import Canon.Other.Proofs.Lemmas.TQFT.Surface.DiscCaps

/-!
# The vector of the neck

The neck glued to its reverse has value one, the neck glued to two balls has value `η` and two
balls glued to their reverses `η²`. The space of two spheres is spanned by the neck and the two
balls, so the vector of the neck is a multiple of that of the two balls.

## Main results

* `Canon.Neck.exists_vector_shellFilling`
-/

noncomputable section

open Set Function Module Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

namespace LinkedBordism

variable {p : ℕ} {a : ℂˣ}

/-- A closed bordism of weight zero without link that is diffeomorphic, in either orientation, to a
manifold with a real invariant has that value. -/
theorem thetaValue_eq_of_diffeomorph_closed (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
    (hval : ∀ W, IsThetaValue p a W (θ W))
    (huniq : ∀ (W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty) (x y : ℂ),
      W.IsThetaValue p a x → W.IsThetaValue p a y → x = y)
    {W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty} (hw : W.weight = 0)
    (hs : W.link.support = ∅) {X : ClosedOrientedManifold 3} [ConnectedSpace X.carrier]
    (Φ : W.bordism.carrier ≃ₘ^∞⟮collarModel 2, 𝓡 3⟯ X.carrier) {L : FramedLink (𝓡 3) X.carrier}
    (hL : L.support = ∅) {v : ℂ} (hv : X.IsPairValue p a L v) (hreal : conj v = v) : θ W = v := by
  set φ := Φ.symm
  have hb : ∀ x, Bijective (differential (𝓡 3) (collarModel 2) φ x) := fun x =>
    bijective_differential (φ.isLocalDiffeomorph x) (by simp)
  obtain ⟨x₀⟩ : Nonempty X.carrier := inferInstance
  have hall : ∀ {o' : ManifoldOrientation (collarModel 2) W.bordism.carrier},
      PreservesOrientationAt X.orientation o' φ x₀ →
      IsOrientationPreserving X.orientation o' φ := fun h x =>
    h.of_isPreconnected isPreconnected_univ
      (fun y _ => (φ.isLocalDiffeomorph y).contMDiffAt.of_le (by simp)) (fun y _ => hb y)
      (mem_univ _) (mem_univ x)
  have key : ∀ V : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty,
      V.weight = 0 → V.IsThetaValue p a (LinkDiagram.bhmvKappa p a ^ V.weight * v) → θ V = v :=
    fun V hV h => by
      rw [hV, zpow_zero, one_mul] at h
      exact huniq V _ _ (hval V) h
  rcases preservesOrientationAt_or_neg (o := X.orientation) (o' := W.bordism.orientation) (hb x₀)
    with h | h
  · exact key W hw ((isThetaValue_iff_of_diffeomorph (φ := φ) (hall h)
      (by rw [hs, hL, image_empty])).2 ⟨v, hv, rfl⟩)
  · have hrev : θ W.reverse = v := key W.reverse (by show -W.weight = 0; rw [hw, neg_zero])
      ((isThetaValue_iff_of_diffeomorph (W := W.reverse) (φ := φ) (hall h)
        (hs.trans (by rw [hL, image_empty]; rfl))).2 ⟨v, hv, rfl⟩)
    rw [thetaValue_reverse ha hp hval huniq W] at hrev
    rw [← hreal, ← hrev, Complex.conj_conj]

/-- Reversal respects disjoint unions. -/
theorem reverse_sum {S T S' T' : ExtendedSurface} (M : LinkedBordism S T)
    (N : LinkedBordism S' T') : (M.sum N).reverse.IsEquivalent (M.reverse.sum N.reverse) := by
  refine isEquivalent_of_support_eq (neg_add _ _) (Diffeomorph.refl _ _ _) ?_ (fun _ => .rfl)
    (fun _ => .rfl) ?_
  · have h : -(M.bordism.orientation.sum N.bordism.orientation) =
        (-M.bordism.orientation).sum (-N.bordism.orientation) := by
      ext (x | x) <;> rfl
    show IsOrientationPreserving (-(M.bordism.orientation.sum N.bordism.orientation))
      ((-M.bordism.orientation).sum (-N.bordism.orientation)) id
    rw [h]
    exact isOrientationPreserving_id _
  · show tangentMap (collarModel 2) (collarModel 2) id '' (M.sum N).link.support = _
    rw [tangentMap_id, image_id]
    exact (support_sum M N).trans (support_sum M.reverse N.reverse).symm

/-- The reversed cylinder of empty surfaces is the cylinder of the inverse. -/
theorem reverse_cylinder_of_isEmpty {S T : ExtendedSurface} [IsEmpty S.surface.carrier]
    [IsEmpty T.surface.carrier] (φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hφ : IsOrientationPreserving S.surface.orientation T.surface.orientation φ) :
    (cylinder φ hφ).reverse.IsEquivalent (cylinder φ.symm hφ.symm_diffeomorph) := by
  have : IsEmpty (cylinder φ hφ).reverse.bordism.carrier :=
    inferInstanceAs (IsEmpty (S.surface.carrier × Icc (0 : ℝ) 1))
  have : IsEmpty (cylinder φ.symm hφ.symm_diffeomorph).bordism.carrier :=
    inferInstanceAs (IsEmpty (T.surface.carrier × Icc (0 : ℝ) 1))
  refine isEquivalent_of_support_eq (show -(0 : ℤ) = 0 from neg_zero)
    { toEquiv := Equiv.equivOfIsEmpty _ _
      contMDiff_toFun := fun z => isEmptyElim z
      contMDiff_invFun := fun z => isEmptyElim z }
    (fun z => isEmptyElim z) (fun x => isEmptyElim x) (fun y => isEmptyElim y) ?_
  ext v
  exact isEmptyElim v.proj

end LinkedBordism

namespace Neck

open Canon.Manifold
open SphereCurves (sphere₂)

variable {p : ℕ} {a : ℂˣ} {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}

theorem maslovIndex_twoSpheres (A B C : Submodule ℝ
      (RealFirstCohomology (sphere.disjointUnion sphere).surface.carrier)) :
    maslovIndex (sphere.disjointUnion sphere).surface.cupForm A B C = 0 := by
  have := subsingleton_realFirstCohomology_sphere
  have : Subsingleton (RealFirstCohomology (sphere.disjointUnion sphere).surface.carrier) :=
    RealFirstCohomology.subsingleton_sum (A := sphere₂.carrier) (B := sphere₂.carrier)
  rw [Subsingleton.elim B A]
  exact maslovIndex_self (sphere.disjointUnion sphere).surface.cupForm_isAlt A C

theorem maslovIndex_sphere (A B C : Submodule ℝ (RealFirstCohomology sphere.surface.carrier)) :
    maslovIndex sphere.surface.cupForm A B C = 0 := by
  have := subsingleton_realFirstCohomology_sphere
  have : Subsingleton (RealFirstCohomology sphere.surface.carrier) := this
  rw [Subsingleton.elim B A]
  exact maslovIndex_self sphere.surface.cupForm_isAlt A C

theorem support_link_ballFilling : ballFilling.link.support = ∅ :=
  iUnion_eq_empty.2 fun i => i.elim0

theorem support_link_shellFilling : shellFilling.link.support = ∅ :=
  iUnion_eq_empty.2 fun i => i.elim0

/-- The two balls on the precomposed disjoint union. -/
def ballPairFilling : LinkedBordism ExtendedSurface.empty (sphere.disjointUnion sphere) :=
  LinkedBordism.precomp LinkedBordism.emptyDouble (fun z => isEmptyElim z)
    (ballFilling.sum ballFilling)

theorem isEquivalent_join_ballFilling :
    (ballFilling.join ballFilling).IsEquivalent ballPairFilling :=
  LinkedBordism.cylinder_comp _ _ (LinkedBordism.preservesLagrangian_of_isEmpty
    (inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)) _) _

theorem connectedSpace_sphereThree : ConnectedSpace orientedSphereThree.carrier :=
  Subtype.connectedSpace (isConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)

theorem connectedSpace_ball : ConnectedSpace BallArc.bordism.carrier :=
  isConnected_iff_connectedSpace.1 ((convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).isConnected
    (Metric.nonempty_closedBall.2 zero_le_one))

variable (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
  (hval : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
  (huniq : ∀ (W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty) (x y : ℂ),
    W.IsThetaValue p a x → W.IsThetaValue p a y → x = y)

include hp ha hval huniq in
/-- The value of a ball glued to its reverse is `η`. -/
theorem thetaValue_ball_double :
    θ (ballFilling.comp ballFilling.reverse) = LinkDiagram.so3Eta p a := by
  obtain ⟨Φ⟩ := exists_diffeomorph_ball_double
  obtain ⟨L, hL, hv⟩ := orientedSphereThree_isPairValue_empty hp ha
  have := connectedSpace_sphereThree
  refine LinkedBordism.thetaValue_eq_of_diffeomorph_closed hp ha hval huniq ?_ ?_
    (X := orientedSphereThree) Φ hL hv (conj_so3Eta ha (by omega))
  · show (0 : ℤ) + -0 - maslovIndex sphere.surface.cupForm _ _ _ = 0
    rw [maslovIndex_sphere]
    norm_num
  · rw [LinkedBordism.support_comp]
    show _ '' ballFilling.link.support ∪ _ '' ballFilling.link.support = ∅
    exact union_empty_iff.2
      ⟨image_eq_empty.2 support_link_ballFilling, image_eq_empty.2 support_link_ballFilling⟩

include hp ha hval huniq in
/-- The value of the neck glued to two balls turned round is `η`. -/
theorem thetaValue_shell_balls :
    θ (shellFilling.comp ballPairFilling.reverse) = LinkDiagram.so3Eta p a := by
  obtain ⟨Φ⟩ := exists_diffeomorph_shell_balls
  obtain ⟨L, hL, hv⟩ := orientedSphereThree_isPairValue_empty hp ha
  have := connectedSpace_sphereThree
  refine LinkedBordism.thetaValue_eq_of_diffeomorph_closed hp ha hval huniq ?_ ?_
    (X := orientedSphereThree) Φ hL hv (conj_so3Eta ha (by omega))
  · show (0 : ℤ) + -(0 + 0) - maslovIndex (sphere.disjointUnion sphere).surface.cupForm _ _ _ = 0
    rw [maslovIndex_twoSpheres]
    norm_num
  · rw [LinkedBordism.support_comp]
    show _ '' shellFilling.link.support ∪ _ '' (ballFilling.sum ballFilling).link.support = ∅
    refine union_empty_iff.2
      ⟨image_eq_empty.2 support_link_shellFilling, image_eq_empty.2 ?_⟩
    exact (LinkedBordism.support_sum _ _).trans (union_empty_iff.2
      ⟨image_eq_empty.2 support_link_ballFilling, image_eq_empty.2 support_link_ballFilling⟩)

include hp ha hval huniq in
/-- The value of the neck glued to its reverse is one. -/
theorem thetaValue_shell_double : θ (shellFilling.comp shellFilling.reverse) = 1 := by
  obtain ⟨Φ⟩ := exists_diffeomorph_shell_double
  have : ConnectedSpace (UnitSphere 2) := SpherePlane.connectedSpace
  have : ConnectedSpace CircleSurgery.circleTimesSphereManifold.carrier :=
    inferInstanceAs (ConnectedSpace (Circle × UnitSphere 2))
  refine LinkedBordism.thetaValue_eq_of_diffeomorph_closed hp ha hval huniq ?_ ?_
    (X := CircleSurgery.circleTimesSphereManifold) Φ (iUnion_eq_empty.2 fun i => i.elim0)
    (circleTimesSphereManifold_isPairValue_empty hp ha) (map_one _)
  · show (0 : ℤ) + -0 - maslovIndex (sphere.disjointUnion sphere).surface.cupForm _ _ _ = 0
    rw [maslovIndex_twoSpheres]
    norm_num
  · rw [LinkedBordism.support_comp]
    show _ '' shellFilling.link.support ∪ _ '' shellFilling.link.support = ∅
    exact union_empty_iff.2
      ⟨image_eq_empty.2 support_link_shellFilling, image_eq_empty.2 support_link_shellFilling⟩

include hp ha hval huniq in
/-- The value of two balls glued to their reverses is `η²`. -/
theorem thetaValue_ballPair_double
    (hθ : ∀ {W W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty},
      W.IsEquivalent W' → θ W = θ W') :
    θ ((ballFilling.join ballFilling).comp (ballFilling.join ballFilling).reverse) =
      LinkDiagram.so3Eta p a ^ 2 := by
  have : IsEmpty ExtendedSurface.empty.surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  have : IsEmpty (ExtendedSurface.empty.disjointUnion ExtendedSurface.empty).surface.carrier :=
    LinkedBordism.emptyDouble.symm.toEquiv.isEmpty
  have hs : IsOrientationPreserving
      (ExtendedSurface.empty.disjointUnion ExtendedSurface.empty).surface.orientation
      ExtendedSurface.empty.surface.orientation LinkedBordism.emptyDouble.symm :=
    fun z => isEmptyElim z
  have e : (ballFilling.join ballFilling).reverse.IsEquivalent
      ((ballFilling.reverse.sum ballFilling.reverse).comp
        (LinkedBordism.cylinder LinkedBordism.emptyDouble.symm hs)) :=
    (LinkedBordism.reverse_comp _ _).trans ((LinkedBordism.reverse_sum _ _).comp
      ((LinkedBordism.reverse_cylinder_of_isEmpty LinkedBordism.emptyDouble _).trans
        (LinkedBordism.isEquivalent_cylinder_of_isEmpty inferInstance)))
  have hb : (ballFilling.comp ballFilling.reverse).IsThetaValue p a (LinkDiagram.so3Eta p a) :=
    thetaValue_ball_double hp ha hval huniq ▸ hval _
  rw [hθ ((LinkedBordism.IsEquivalent.refl _).comp e),
    ← hθ (LinkedBordism.comp_assoc _ _ _),
    hθ ((LinkedBordism.join_comp_sum _ _ _ _).comp (LinkedBordism.IsEquivalent.refl _)), sq]
  exact huniq _ _ _ (hval _)
    (LinkedBordism.IsThetaValue.join (LinkDiagram.bhmvKappa_ne_zero ha hp) hs hb hb)

omit huniq in
include hp ha hval in
/-- The vector of the neck is a multiple of that of two balls side by side, when the links in one
connected filling reach every other. -/
theorem exists_vector_shellFilling
    (hlin : ∀ A : ClosedOrientedManifold 3, ConnectedSpace A.carrier →
      ∃ Φ : SkeinModule A.orientation ℂ a →ₗ[ℂ] ℂ, ∀ (K : FramedLink (𝓡 3) A.carrier) v,
        A.IsPairValue p a K v → v = Φ (SkeinModule.mk A.orientation ℂ a K))
    (hconn : ∀ (S : ExtendedSurface) (H : WeightedBordism ExtendedSurface.empty S)
      (x : LinkedBordism ExtendedSurface.empty S), ConnectedSpace H.bordism.carrier →
      ConnectedSpace x.bordism.carrier → Nonempty S.surface.carrier →
      bhmvSpace.vector θ x ∈ bhmvSpace.linkSpan θ H) :
    ∃ c : ℂ, bhmvSpace.vector θ shellFilling =
      c • bhmvSpace.vector θ (ballFilling.join ballFilling) := by
  have hκ := LinkDiagram.bhmvKappa_ne_zero ha hp
  have huniq : ∀ (W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty) (x y : ℂ),
      W.IsThetaValue p a x → W.IsThetaValue p a y → x = y := fun W x y =>
    LinkedBordism.IsThetaValue.unique fun A hA L s t hs ht => by
      obtain ⟨Φ, hΦ⟩ := hlin A hA
      exact (hΦ L s hs).trans (hΦ L t ht).symm
  have hθ : ∀ {W W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty},
      W.IsEquivalent W' → θ W = θ W' := fun {W W'} h =>
    huniq W' _ _ ((hval W).of_isEquivalent h) (hval W')
  have hmul : ∀ W V : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty,
      θ (W.comp V) = θ W * θ V := fun W V => huniq _ _ _ (hval _) ((hval W).comp hκ (hval V))
  have hweight : ∀ k : ℤ, ∃ c : ℂ,
      ∀ W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty,
        θ { W with weight := W.weight + k } = c * θ W := fun k =>
    ⟨_, fun W => huniq _ _ _ (hval _) ((hval W).add_weight hκ k)⟩
  have hconj := LinkedBordism.thetaValue_reverse ha hp hval huniq
  have : ConnectedSpace sphere.surface.carrier := SpherePlane.connectedSpace
  have hne : Nonempty sphere.surface.carrier := inferInstance
  have hball : ∀ x : LinkedBordism ExtendedSurface.empty sphere,
      bhmvSpace.vector θ x ∈ Submodule.span ℂ {bhmvSpace.vector θ ballFilling} := fun x =>
    linkSpan_ball_le hval (fun _ _ h => hθ h) hlin
      ((bhmvSpace.linkSpan_eq_top hθ hmul ballFilling.toWeightedBordism fun y hy =>
        hconn _ _ y connectedSpace_ball hy hne).ge trivial)
  set s := bhmvSpace.vector θ shellFilling with hs
  set b := bhmvSpace.vector θ (ballFilling.join ballFilling) with hb
  have hspan : ∀ v, v ∈ Submodule.span ℂ {s, b} := fun v => by
    refine (eq_top_iff.1 (bhmvSpace.linkSpan_sup_joinSpan_eq_top hθ hweight hmul
      shellFilling.toWeightedBordism fun y hy =>
        hconn _ _ y connectedSpace_shell hy (hne.map Sum.inl))).trans (sup_le ?_ ?_)
      (Submodule.mem_top (x := v))
    · exact (linkSpan_shell_le hval (fun _ _ h => hθ h) hlin).trans
        (Submodule.span_mono (singleton_subset_iff.2 (mem_insert _ _)))
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨x, y⟩, rfl⟩
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (hball x)
      obtain ⟨t', ht'⟩ := Submodule.mem_span_singleton.1 (hball y)
      show bhmvSpace.vector θ (x.join y) ∈ _
      rw [← bhmvSpace.joinMap_vector hθ, ← ht, ← ht', map_smul, map_smul, LinearMap.smul_apply,
        bhmvSpace.joinMap_vector, ← hb]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span (mem_insert_of_mem _ rfl)))
  obtain ⟨B, hB⟩ := bhmvSpace.exists_form (S := sphere.disjointUnion sphere) hθ hconj
  set η := LinkDiagram.so3Eta p a
  have h11 : B s s = 1 := (hB _ _).trans (thetaValue_shell_double hp ha hval huniq)
  have h12 : B s b = η := (hB _ _).trans
    ((hθ ((LinkedBordism.IsEquivalent.refl _).comp isEquivalent_join_ballFilling.reverse)).trans
      (thetaValue_shell_balls hp ha hval huniq))
  have h21 : B b s = η := by
    rw [hB, hθ ((LinkedBordism.IsEquivalent.refl _).comp
      (LinkedBordism.IsEquivalent.refl shellFilling.reverse)),
      ← Complex.conj_conj (θ _), ← hconj,
      hθ ((LinkedBordism.reverse_comp _ _).trans
        ((LinkedBordism.reverse_reverse _).comp (LinkedBordism.IsEquivalent.refl _))),
      ← hB, ← hs, ← hb, h12, conj_so3Eta ha (by omega)]
  have h22 : B b b = η ^ 2 := (hB _ _).trans (thetaValue_ballPair_double hp ha hval huniq hθ)
  have hη : η ≠ 0 := fun h => by
    have := LinkDiagram.bhmvKappa_ne_zero ha hp
    rw [LinkDiagram.bhmvKappa, show LinkDiagram.so3Eta p a = η from rfl, h, zero_mul] at this
    exact this rfl
  refine ⟨η⁻¹, bhmvSpace.ext_evaluate fun y => ?_⟩
  have hy : ∀ v, bhmvSpace.evaluate θ y v = B v (bhmvSpace.vector θ y.reverse) := fun v => by
    induction v using bhmvSpace.induction_vector with
    | h x =>
      rw [bhmvSpace.evaluate_vector, hB]
      exact hθ ((LinkedBordism.IsEquivalent.refl x).comp y.reverse_reverse.symm)
    | zero => simp
    | add u w hu hw => simp [hu, hw]
    | smul r u hu => simp [hu]
  obtain ⟨u, w, huw⟩ := Submodule.mem_span_pair.1 (hspan (bhmvSpace.vector θ y.reverse))
  rw [hy, hy, ← huw]
  simp only [map_smul, LinearMap.smul_apply, map_add, map_smulₛₗ, h11, h12, h21, h22,
    smul_eq_mul]
  field_simp

end Neck

end Canon

end
