import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.Cone
import Canon.Lemmas.BordismPresentation.Signature.FourBound.SignatureCover
import Canon.Lemmas.Kirby.ProjectivePlaneSignature
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.SphereBall
import Canon.Published2.Bordism.Composite.Sanity
import Canon.Published2.BordismGroup.Signature
import Canon.Published2.ClosedBordism.Sanity
import Canon.Published2.TwistedSphere

/-!
# Tests for twisted spheres

* A manifold is a twisted sphere exactly when two embedded balls cover it and meet in their
  boundaries.
* The sphere is a twisted sphere, every diffeomorphism of the sphere that preserves orientation is a
  twist, and every twisted sphere is homeomorphic to the sphere.
* In dimension four the classes that they generate have signature zero, so the complex projective
  plane is not among them.
-/

namespace Published2.TwistedSphere.Sanity

open BordismB Set Function
open scoped Manifold ContDiff

variable {m : ℕ}

/-- The point of the closed ball over a point of the unit sphere. -/
private theorem val_collar_zero (z : (ClosedManifold.sphere m).carrier) :
    (ClosedBall.collar (Manifold.halfLineMk 0, z)).val = z.1 := by
  rw [ClosedBall.val_collar]
  simp [Manifold.halfLineMk]

private theorem eq_collar_iff (x : ClosedBall (m + 1)) (z : (ClosedManifold.sphere m).carrier) :
    x = ClosedBall.collar (Manifold.halfLineMk 0, z) ↔ x.val = z.1 := by
  rw [← val_collar_zero]
  exact Subtype.ext_iff

/-- **Twisted spheres, without bordisms.**  A closed oriented manifold is a twisted sphere exactly
when it is the union of two smoothly embedded closed balls, the first with its orientation and the
second with the opposite one, that meet in their boundaries, where they are identified by a
diffeomorphism of the sphere that preserves orientation. -/
theorem isTwistedSphere_iff (M : ClosedOrientedManifold (m + 1)) :
    IsTwistedSphere M ↔
      ∃ (φ : (ClosedManifold.sphere m).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (ClosedManifold.sphere m).carrier)
        (i j : ClosedBall (m + 1) → M.carrier),
        (ClosedManifold.sphere m).orientation.Preserves (ClosedManifold.sphere m).orientation φ ∧
        ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ i ∧ ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ j ∧
        Injective i ∧ Injective j ∧
        (ClosedBall.orientation (m + 1)).Preserves M.orientation i ∧
        (ClosedBall.orientation (m + 1)).Reverses M.orientation j ∧
        range i ∪ range j = univ ∧
        ∀ x y, i x = j y ↔ ∃ z, x.val = z.1 ∧ y.val = (φ z).1 := by
  let e := Manifold.OverHalfSpace.diffeomorph (m + 1) M.carrier ∞
  have he : M.orientation.Preserves (ClosedBordism.toBordism M).orientation e :=
    Manifold.ModelChange.preserves_equiv _ _ _
  have he' := he.diffeomorph_symm
  constructor
  · rintro ⟨φ, hφ, i, j, h⟩
    refine ⟨φ, e.symm ∘ i, e.symm ∘ j, hφ, e.symm.contMDiff.comp h.contMDiff_left,
      e.symm.contMDiff.comp h.contMDiff_right, e.symm.injective.comp h.injective_left,
      e.symm.injective.comp h.injective_right, fun x => ?_, fun x => ?_, ?_, fun x y => ?_⟩
    · exact (he' _).comp (h.preserves_left x) (e.symm.mdifferentiable (by simp) _)
        ((h.contMDiff_left x).mdifferentiableAt (by simp))
    · exact Manifold.Orientation.PreservesAt.of_neg_left ((he' _).comp (h.preserves_right x)
        (e.symm.mdifferentiable (by simp) _) ((h.contMDiff_right x).mdifferentiableAt (by simp)))
    · refine eq_univ_of_forall fun p => ?_
      rcases (h.range_union.symm ▸ mem_univ (e p) : e p ∈ range i ∪ range j) with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact .inl ⟨x, (congrArg e.symm hx).trans (e.symm_apply_apply p)⟩
      · exact .inr ⟨x, (congrArg e.symm hx).trans (e.symm_apply_apply p)⟩
    · refine (e.symm.injective.eq_iff.trans (h.eq_iff x y)).trans (exists_congr fun z => ?_)
      exact and_congr (eq_collar_iff x z) (eq_collar_iff y (φ z))
  · rintro ⟨φ, i, j, hφ, hi, hj, hi', hj', hio, hjo, hc, hij⟩
    refine ⟨φ, hφ, e ∘ i, e ∘ j, e.contMDiff.comp hi, e.contMDiff.comp hj, e.injective.comp hi',
      e.injective.comp hj', fun x => ?_, fun x => ?_, ?_, fun x y => ?_, fun x => isEmptyElim x,
      fun x => isEmptyElim x⟩
    · exact (he _).comp (hio x) (e.mdifferentiable (by simp) _) ((hi x).mdifferentiableAt (by simp))
    · exact (he _).comp (Manifold.Orientation.PreservesAt.of_neg_right (hjo x))
        (e.mdifferentiable (by simp) _) ((hj x).mdifferentiableAt (by simp))
    · refine eq_univ_of_forall fun p => ?_
      rcases (hc.symm ▸ mem_univ (e.symm p) : e.symm p ∈ range i ∪ range j) with
        ⟨x, hx⟩ | ⟨x, hx⟩
      · exact .inl ⟨x, (congrArg e hx).trans (e.apply_symm_apply p)⟩
      · exact .inr ⟨x, (congrArg e hx).trans (e.apply_symm_apply p)⟩
    · refine (e.injective.eq_iff.trans (hij x y)).trans (exists_congr fun z => ?_)
      exact (and_congr (eq_collar_iff x z) (eq_collar_iff y (φ z))).symm

/-- The norm of the image of a vector under the inversion in the unit sphere. -/
private theorem norm_inversion {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x : V}
    (hx : x ≠ 0) : ‖EuclideanGeometry.inversion (0 : V) 1 x‖ = ‖x‖⁻¹ := by
  rw [Manifold.inversion_zero_one, norm_smul, norm_inv, norm_pow, norm_norm]
  field_simp [norm_ne_zero_iff.2 hx]

/-- The sphere is covered by two balls, one with its orientation and one with the opposite one, that
meet in their boundaries. -/
private theorem exists_balls (n : ℕ) [NeZero n] : ∃ a b : EuclideanSpace ℝ (Fin n) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ a ∧ IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ b ∧
    Injective a ∧ Injective b ∧
    (Manifold.Orientation.euclidean n).Preserves (Manifold.sphereOrientation n) a ∧
    (Manifold.Orientation.euclidean n).Reverses (Manifold.sphereOrientation n) b ∧
    (∀ p, (∃ x, ‖x‖ ≤ 1 ∧ a x = p) ∨ ∃ x, ‖x‖ ≤ 1 ∧ b x = p) ∧
    ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → (a x = b y ↔ x = y ∧ ‖x‖ = 1) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  let ι := EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin n)) 1
  let a := Manifold.sphereBall (n := n) v
  let b := Manifold.sphereBall' (n := n) v
  have ha : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ a := Manifold.isLocalDiffeomorph_sphereBall v
  have hb : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ b := Manifold.isLocalDiffeomorph_sphereBall' v
  have ha' : Injective a := Manifold.injective_sphereBall v
  have hb' : Injective b := Manifold.injective_sphereBall' v
  have hab : ∀ x, x ≠ 0 → a x = b (ι x) := fun x hx =>
    Manifold.sphereBall_eq_sphereBall'_inversion v hx
  have hι : ∀ x, ι (ι x) = x := EuclideanGeometry.inversion_inversion _ one_ne_zero
  have hι0 : ∀ x, x ≠ 0 → ι x ≠ 0 := fun x hx h => hx (by rw [← hι x, h]; simp [ι])
  have hfix : ∀ x, ‖x‖ = 1 → ι x = x := fun x hx => by
    simp [ι, Manifold.inversion_zero_one, hx]
  have hc : ∀ p, (∃ x, ‖x‖ ≤ 1 ∧ a x = p) ∨ ∃ x, ‖x‖ ≤ 1 ∧ b x = p := fun p => by
    by_cases hp : p = v
    · exact .inr ⟨0, by simp, hp ▸ Manifold.sphereBall'_zero v⟩
    · obtain ⟨x, rfl⟩ : p ∈ range a := by
        rw [show range a = {v}ᶜ from Manifold.range_sphereBall v]
        exact hp
      rcases le_or_gt ‖x‖ 1 with hx | hx
      · exact .inl ⟨x, hx, rfl⟩
      · have hx0 : x ≠ 0 := norm_pos_iff.1 (one_pos.trans hx)
        exact .inr ⟨ι x, (norm_inversion hx0).trans_le (inv_le_one_of_one_le₀ hx.le),
          (hab x hx0).symm⟩
  have hm : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → (a x = b y ↔ x = y ∧ ‖x‖ = 1) := fun x y hx hy => by
    constructor
    · intro h
      have hx0 : x ≠ 0 := by
        rintro rfl
        have h1 : b y ∈ range b := ⟨y, rfl⟩
        rw [show range b = {-v}ᶜ from Manifold.range_sphereBall' v, ← h,
          show a 0 = -v from Manifold.sphereBall_zero v] at h1
        exact h1 rfl
      have h1 : ι x = y := hb' ((hab x hx0).symm.trans h)
      have h2 : ‖x‖ = 1 := by
        refine hx.antisymm ?_
        rw [← h1, norm_inversion hx0] at hy
        exact (inv_le_one₀ (norm_pos_iff.2 hx0)).1 hy
      exact ⟨(hfix x h2).symm.trans h1, h2⟩
    · rintro ⟨rfl, h⟩
      rw [hab x (norm_pos_iff.1 (h ▸ one_pos)), hfix x h]
  let x₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  have hx₀ : ‖x₀‖ = 1 := by simp [x₀]
  have hx₀' : x₀ ≠ 0 := norm_pos_iff.1 (hx₀ ▸ one_pos)
  have key : ∀ o : Manifold.Orientation (𝓡 n)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      (Manifold.Orientation.euclidean n).PreservesAt o a x₀ →
        (Manifold.Orientation.euclidean n).Preserves o a ∧
          (Manifold.Orientation.euclidean n).Preserves (-o) b := fun o ho => by
    have h1 : (Manifold.Orientation.euclidean n).Preserves o a := fun x =>
      ho.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
        (fun y _ => ha y) (mem_univ _) (mem_univ _)
    have h2 : (Manifold.Orientation.euclidean n).PreservesAt (-o) (a ∘ ι) x₀ :=
      (h1 _).comp_inversion hx₀' ((ha _).mdifferentiableAt (by simp))
    have h3 : a ∘ ι =ᶠ[nhds x₀] b := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx₀'] with x hx
      exact (hab (ι x) (hι0 x hx)).trans (congrArg b (hι x))
    exact ⟨h1, fun x => (h2.congr_of_eventuallyEq h3).of_isPreconnected_of_isLocalDiffeomorphAt
      (n := ∞) (by simp) isPreconnected_univ (fun y _ => hb y) (mem_univ _) (mem_univ _)⟩
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean n)
    (Manifold.sphereOrientation n) ((ha x₀).mfderivToContinuousLinearEquiv (by simp)).bijective
    with h | h
  · exact ⟨a, b, ha, hb, ha', hb', (key _ h).1, (key _ h).2, hc, hm⟩
  · refine ⟨b, a, hb, ha, hb', ha', ?_, (key _ h).1, fun p => (hc p).symm, fun x y hx hy => ?_⟩
    · rw [← Manifold.Orientation.neg_neg (Manifold.sphereOrientation n)]
      exact (key _ h).2
    · rw [eq_comm, hm y x hy hx]
      exact ⟨fun h => ⟨h.1.symm, h.1 ▸ h.2⟩, fun h => ⟨h.1.symm, h.1 ▸ h.2⟩⟩

/-- **The sphere is a twisted sphere**, with the identity as its twist. -/
theorem isTwistedSphere_sphere (m : ℕ) : IsTwistedSphere (ClosedManifold.sphere (m + 1)) := by
  obtain ⟨a, b, ha, hb, ha', hb', hao, hbo, hc, hab⟩ := exists_balls (m + 1)
  have hval := (ClosedBall.isSmoothDomain (n := m + 1)).contMDiff
  have hd := fun x => (hval x).mdifferentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  refine (isTwistedSphere_iff _).2 ⟨Diffeomorph.refl _ _ _, a ∘ ClosedBall.val, b ∘ ClosedBall.val,
    fun x => Manifold.Orientation.preservesAt_id _ x, ha.contMDiff.comp hval,
    hb.contMDiff.comp hval, ha'.comp Subtype.val_injective, hb'.comp Subtype.val_injective,
    fun x => (hao _).comp (ClosedBall.preserves_val x) ((ha _).mdifferentiableAt (by simp)) (hd x),
    fun x => (hbo _).comp (ClosedBall.preserves_val x) ((hb _).mdifferentiableAt (by simp)) (hd x),
    eq_univ_of_forall fun p => ?_, fun x y => ?_⟩
  · rcases hc p with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact .inl ⟨⟨x, mem_closedBall_zero_iff.2 hx⟩, rfl⟩
    · exact .inr ⟨⟨x, mem_closedBall_zero_iff.2 hx⟩, rfl⟩
  · refine (hab _ _ (mem_closedBall_zero_iff.1 x.2) (mem_closedBall_zero_iff.1 y.2)).trans ?_
    constructor
    · rintro ⟨h, h1⟩
      exact ⟨⟨x.val, mem_sphere_zero_iff_norm.2 h1⟩, rfl, h.symm⟩
    · rintro ⟨z, hx, hy⟩
      exact ⟨hx.trans hy.symm, (congrArg norm hx).trans (mem_sphere_zero_iff_norm.1 z.2)⟩

/-- A homeomorphism of the sphere extends to the closed ball. -/
private theorem exists_extension (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    ∃ c : ClosedBall (m + 1) → ClosedBall (m + 1), Continuous c ∧ Bijective c ∧
      ∀ (x : ClosedBall (m + 1)) (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1),
        x.val = z.1 → (c x).val = (φ z).1 := by
  obtain ⟨Ψ, hs, -, hb, hi⟩ := BordismPresentation.Generation.exists_radialExtension
    (F := Unit) (E := EuclideanSpace ℝ (Fin (m + 1)))
    ⟨fun p => φ p.2, φ.continuous.comp continuous_snd⟩ (fun _ _ w => φ.surjective w)
    (fun _ _ _ _ _ h => φ.injective h)
  refine ⟨fun x => (Ψ ((), x)).2, continuous_snd.comp (Ψ.continuous.comp
    (continuous_const.prodMk continuous_id)), ⟨fun x y h => ?_, fun y => ?_⟩, fun x z hz => ?_⟩
  · rcases (hi ((), x) ((), y)).1 (Prod.ext rfl h) with h1 | ⟨_, v, v', h1, h2, h3⟩
    · exact (Prod.ext_iff.1 h1).2
    · have h4 : v = v' := φ.injective h3
      exact (Prod.ext_iff.1 h1).2.trans (h4 ▸ (Prod.ext_iff.1 h2).2.symm)
  · obtain ⟨p, hp⟩ := hs ((), y)
    exact ⟨p.2, congrArg Prod.snd hp⟩
  · have h1 : x = ⟨z, Metric.sphere_subset_closedBall z.2⟩ := Subtype.ext hz
    rw [h1]
    exact congrArg (fun q => (q.2 : EuclideanSpace ℝ (Fin (m + 1)))) (hb () z)

/-- **A twisted sphere is homeomorphic to the sphere.** -/
theorem nonempty_homeomorph_sphere {M : ClosedOrientedManifold (m + 1)} (h : IsTwistedSphere M) :
    Nonempty (M.carrier ≃ₜ (ClosedManifold.sphere (m + 1)).carrier) := by
  obtain ⟨φ, i, j, -, hi, hj, hi', hj', -, -, hc, hij⟩ := (isTwistedSphere_iff M).1 h
  obtain ⟨a, b, ha, hb, ha', hb', -, -, hab, hm⟩ := exists_balls (m + 1)
  obtain ⟨c, hcc, hcb, hcφ⟩ := exists_extension φ.symm.toHomeomorph
  have hval : Continuous (ClosedBall.val : ClosedBall (m + 1) → _) := continuous_subtype_val
  have hv1 : ∀ x : ClosedBall (m + 1), ‖x.val‖ ≤ 1 := fun x => mem_closedBall_zero_iff.1 x.2
  let q : ClosedBall (m + 1) ⊕ ClosedBall (m + 1) → M.carrier := Sum.elim i j
  let q' : ClosedBall (m + 1) ⊕ ClosedBall (m + 1) → (ClosedManifold.sphere (m + 1)).carrier :=
    Sum.elim (fun x => a x.val) fun y => b (c y).val
  have hqc : Continuous q := hi.continuous.sumElim hj.continuous
  have hqc' : Continuous q' := (ha.contMDiff.continuous.comp hval).sumElim
    (hb.contMDiff.continuous.comp (hval.comp hcc))
  have hqs : Surjective q := fun p => by
    rcases (hc.symm ▸ mem_univ p : p ∈ range i ∪ range j) with ⟨x, rfl⟩ | ⟨x, rfl⟩
    exacts [⟨.inl x, rfl⟩, ⟨.inr x, rfl⟩]
  have hqs' : Surjective q' := fun p => by
    rcases hab p with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨.inl ⟨x, mem_closedBall_zero_iff.2 hx⟩, rfl⟩
    · obtain ⟨y, hy⟩ := hcb.2 ⟨x, mem_closedBall_zero_iff.2 hx⟩
      exact ⟨.inr y, congrArg (fun w => b (ClosedBall.val w)) hy⟩
  -- the two balls are identified in the same way
  have hmeet : ∀ x y, a x.val = b (c y).val ↔ i x = j y := fun x y => by
    rw [hm _ _ (hv1 x) (hv1 (c y)), hij]
    constructor
    · rintro ⟨h1, h2⟩
      let z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
        ⟨x.val, mem_sphere_zero_iff_norm.2 h2⟩
      refine ⟨z, rfl, ?_⟩
      let y' : ClosedBall (m + 1) := ⟨(φ z).1, Metric.sphere_subset_closedBall (φ z).2⟩
      have h3 : (c y').val = z.1 := (hcφ y' (φ z) rfl).trans
        (congrArg Subtype.val (φ.symm_apply_apply z))
      exact congrArg ClosedBall.val (hcb.1 (Subtype.ext (h1.symm.trans h3.symm) : c y = c y'))
    · rintro ⟨z, hx, hy⟩
      have h3 : (c y).val = z.1 := (hcφ y (φ z) hy).trans
        (congrArg Subtype.val (φ.symm_apply_apply z))
      exact ⟨hx.trans h3.symm, (congrArg norm hx).trans (mem_sphere_zero_iff_norm.1 z.2)⟩
  have hker : ∀ s t, q' s = q' t ↔ q s = q t := by
    rintro (s | s) (t | t)
    · exact ⟨fun h => congrArg i (Subtype.ext (ha' h)),
        fun h => congrArg (fun w => a (ClosedBall.val w)) (hi' h)⟩
    · exact hmeet s t
    · exact (eq_comm.trans (hmeet t s)).trans eq_comm
    · exact ⟨fun h => congrArg j (hcb.1 (Subtype.ext (hb' h))),
        fun h => congrArg (fun w => b (ClosedBall.val (c w))) (hj' h)⟩
  have hk : Setoid.ker q' = Setoid.ker q := Setoid.ext fun s t => hker s t
  have h1 := (show Topology.IsQuotientMap (⟨q, hqc⟩ : C(_, _)) from
    hqc.isClosedMap.isQuotientMap hqc hqs).homeomorph
  have h2 := (show Topology.IsQuotientMap (⟨q', hqc'⟩ : C(_, _)) from
    hqc'.isClosedMap.isQuotientMap hqc' hqs').homeomorph
  have h3 : Quotient (Setoid.ker q) ≃ₜ (ClosedManifold.sphere (m + 1)).carrier := hk ▸ h2
  exact ⟨h1.symm.trans h3⟩

/-- **Every orientation-preserving diffeomorphism of the sphere is the twist of a twisted
sphere.** -/
theorem exists_isComposite
    (φ : (ClosedManifold.sphere m).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (ClosedManifold.sphere m).carrier)
    (hφ : (ClosedManifold.sphere m).orientation.Preserves
      (ClosedManifold.sphere m).orientation φ) :
    ∃ (M : ClosedOrientedManifold (m + 1))
      (i : (ClosedBall.fromEmpty m).carrier → (ClosedBordism.toBordism M).carrier)
      (j : (ClosedBall.toEmpty m).carrier → (ClosedBordism.toBordism M).carrier),
      Bordism.IsComposite (ClosedBall.fromEmpty m) (Bordism.reparamIn (ClosedBall.toEmpty m) φ hφ)
        (ClosedBordism.toBordism M) i j := by
  let W := Bordism.reparamIn (ClosedBall.toEmpty m) φ hφ
  obtain ⟨M, hM⟩ := ClosedBordism.Sanity.toHom_surjective
    (Hom.mk (glue (ClosedBall.fromEmpty m) W))
  obtain ⟨ψ, hψ, -⟩ := Quotient.exact hM
  exact ⟨M, _, _, Bordism.CompositeSanity.isComposite_of_diffeomorph
    (Bordism.CompositeSanity.isComposite_glue (ClosedBall.fromEmpty m) W)
    (Diffeomorph.refl _ _ _) (fun x => Manifold.Orientation.preservesAt_id _ x) (fun _ => rfl)
    (fun _ => rfl) (Diffeomorph.refl _ _ _) (fun x => Manifold.Orientation.preservesAt_id _ x)
    (fun _ => rfl) (fun _ => rfl) ψ.symm hψ.diffeomorph_symm (fun x => isEmptyElim x)
    fun x => isEmptyElim x⟩

/-- The complement of a point of the sphere is contractible. -/
private theorem contractibleSpace_compl (n : ℕ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ContractibleSpace ({v}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have h : Topology.IsOpenEmbedding (Manifold.sphereBall (n := n) v) :=
    .of_continuous_injective_isOpenMap
      (Manifold.isLocalDiffeomorph_sphereBall v).contMDiff.continuous
      (Manifold.injective_sphereBall v) (Manifold.isLocalDiffeomorph_sphereBall v).isOpenMap
  rw [← Manifold.range_sphereBall (n := n) v]
  exact h.isEmbedding.toHomeomorph.symm.contractibleSpace

/-- Twisted spheres of dimension four have signature zero. -/
theorem signature_eq_zero {M : ClosedOrientedManifold 4} (h : IsTwistedSphere (m := 3) M) :
    Published2.BordismGroup.signature (BordismGroup.mk M) = 0 := by
  obtain ⟨e⟩ := nonempty_homeomorph_sphere h
  let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hU (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1) :
      ContractibleSpace (e ⁻¹' {u}ᶜ : Set M.carrier) :=
    @Homeomorph.contractibleSpace _ _ _ _ (contractibleSpace_compl 4 u)
      (e.subtype (p := (· ∈ e ⁻¹' {u}ᶜ)) (q := (· ∈ ({u}ᶜ : Set _))) fun _ => Iff.rfl)
  have := hU v
  have := hU (-v)
  refine (BordismB.BordismGroup.lift_mk _ _ _ M).trans
    (BordismPresentation.Signature.signature_eq_zero_of_contractible_cover M (e ⁻¹' {v}ᶜ)
      (e ⁻¹' {-v}ᶜ) (isOpen_compl_singleton.preimage e.continuous)
      (isOpen_compl_singleton.preimage e.continuous) (eq_univ_of_forall fun x => ?_))
  by_cases hx : e x = v
  · exact .inr fun h => ne_neg_of_mem_unit_sphere ℝ v (hx.symm.trans h)
  · exact .inl hx

/-- The classes that the twisted spheres of dimension four generate have signature zero. -/
theorem bordismSubgroup_le_ker :
    bordismSubgroup 3 ≤ (Published2.BordismGroup.signature).ker := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨M, hM, rfl⟩
  exact signature_eq_zero hM

/-- The complex projective plane is not a twisted sphere, and its class is not generated by twisted
spheres. -/
theorem mk_projectivePlane_notMem :
    BordismGroup.mk (⟨Kirby.ProjectivePlane, Kirby.ProjectivePlane.orientation⟩ :
      ClosedOrientedManifold 4) ∉ bordismSubgroup 3 := fun h => by
  have h1 := bordismSubgroup_le_ker h
  have h2 := BordismPresentation.Signature.eq_signature
    (⟨Kirby.ProjectivePlane, Kirby.ProjectivePlane.orientation⟩ : ClosedOrientedManifold 4)
    Kirby.ProjectivePlane.isSignature_orientation
  exact one_ne_zero (h2.trans ((BordismB.BordismGroup.lift_mk _ _ _ _).symm.trans h1))

end Published2.TwistedSphere.Sanity
