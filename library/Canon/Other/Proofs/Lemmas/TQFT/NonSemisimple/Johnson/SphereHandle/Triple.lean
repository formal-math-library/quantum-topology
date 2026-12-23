import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Image
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MarkedDomain.Steps
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianUnique
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Class
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Pullback
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.Knot
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.Preimage
import Canon.Other.Proofs.Lemmas.Topology.PlaneWinding

/-!
# The triple on the surgery along a boxed circle

A graph with a compatible class in the sphere, whose class vanishes on the longitude of a boxed
circle off the graph, is carried by surgery along the circle to a triple read in space with any
degree of the circle.

## Main results

* `Canon.SphereHandle.exists_handleTriple`
-/

noncomputable section

open CategoryTheory Set Function Topology
open scoped Manifold ContDiff Real

namespace Canon.SphereHandle

open UnrolledWeightModule

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

/-- The degrees form a divisible group. -/
@[instance_reducible]
private def divisibleDegrees : DivisibleBy (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ℤ where
  div a n := QuotientAddGroup.mk (a.out / n)
  div_zero a := by simp
  div_cancel {n} a hn := by
    rw [← QuotientAddGroup.mk_zsmul]
    conv_rhs => rw [← a.out_eq']
    refine congrArg QuotientAddGroup.mk ?_
    rw [zsmul_eq_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 hn)]

/-- The class of the turns of `F`, times `c`. -/
private def turnHom {X : Type} [TopologicalSpace X] (F : C(X, {z : ℂ // z ≠ 0})) (c : ℂ) :
    singularHomology 1 X →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
  RelativeCohomologyOne.toHomologyHom (CircleWinding.logClass F Set.subsingleton_empty
    ((QuotientAddGroup.mk' _).comp (AddMonoidHom.mulLeft c)))

private lemma turnHom_loop {X : Type} [TopologicalSpace X] (F : C(X, {z : ℂ // z ≠ 0})) (c : ℂ)
    (γ : C(Circle, X)) :
    turnHom F c (loopHomologyClass γ) =
      QuotientAddGroup.mk (c * CircleWinding.increment (F.comp γ)) :=
  CircleWinding.toHomologyHom_logClass _ _ _ γ

/-- The graph is carried to the surgery along the boxed circle, and the class, turned round the
circle to make its degree `g`, extends over the new core. Classes are computed in the sphere, with
the turns of a function `F` of the circle's complement. -/
theorem exists_handleTriple {Φ : E3 → E3} (hΦ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ)
    (hinj : Injective Φ) {G : SpaceRibbonGraph r}
    {θ : singularHomology 1 ↥G.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hθ : (G.sphereTriple θ).IsCompatible) (htube : ∀ p, boxTube Φ 0 p ∉ G.1.image)
    (F : C(↥(boxKnot hΦ hinj).toLink.sphereImageᶜ, {z : ℂ // z ≠ 0}))
    {μ : C(Circle, ↥((boxKnot hΦ hinj).toLink.image ∪ G.1.image)ᶜ)}
    (hμ : IsMeridianLoop (standardOrientation 3) ((boxKnot hΦ hinj).toLink.image ∪ G.1.image)
      ((boxKnot hΦ hinj).curve (0 : Fin 1)) univ μ)
    (hμF : ∀ μS : C(Circle, ↥(boxKnot hΦ hinj).toLink.sphereImageᶜ),
      (∀ w, (μS w : SphereThree) = toSphereThree (μ w)) →
      ∃ k : ℤ, CircleWinding.increment (F.comp μS) = (2 * k + 1) * (2 * π * Complex.I))
    (hlong : ∀ (γ : C(Circle, ↥G.inSphere.imageᶜ))
      (γK : C(Circle, ↥(boxKnot hΦ hinj).toLink.sphereImageᶜ)),
      (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : SphereThree) = toSphereThree (boxTube Φ 0 (t, 1))) →
      (∀ w, (γK w : SphereThree) = γ w) →
      θ (loopHomologyClass γ) = 0 ∧ CircleWinding.increment (F.comp γK) = 0)
    (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) {N : ClosedOrientedManifold 3}
    {σ : Fin 1 → ℝ × ℂ → N.carrier} {ψ : SphereThree → N.carrier}
    (hex : IsSurgeryExchange (ManifoldOrientation.sphere 3) N.orientation
      (fun _ p ↦ toSphereThree (Φ (SliceBox.tube p))) σ ψ) :
    ∃ (T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        (𝓡 3) N.carrier) (hT : T.numEnds = 0)
      (η : singularHomology 1 ↥T.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      (⟨N, T, hT, η⟩ : ColouredTriple r).IsCompatible ∧
      (⟨N, T, hT, η⟩ : ColouredTriple r).IsReadBy (boxKnot hΦ hinj) ψ G (fun _ ↦ g) ∧
      T.image = ψ '' G.inSphere.image ∧
      T.couponsAlong id = G.1.couponsAlong (ψ ∘ toSphereThree) ∧
      T.strandsAlong (𝓡 3) id univ = G.1.strandsAlong (𝓡 3) (ψ ∘ toSphereThree) univ ∧
      ∃ c : ℂ, ∀ (Y : Type) [TopologicalSpace Y] (j : C(Y, ↥T.imageᶜ))
        (j₀ : C(Y, ↥G.inSphere.imageᶜ))
        (jK : C(Y, ↥(boxKnot hΦ hinj).toLink.sphereImageᶜ)),
        (∀ y, (jK y : SphereThree) = j₀ y) → (∀ y, (j y : N.carrier) = ψ (j₀ y)) →
        ∀ z, η (singularHomologyMap 1 j z) = θ (singularHomologyMap 1 j₀ z) +
          RelativeCohomologyOne.toHomologyHom (CircleWinding.logClass F Set.subsingleton_empty
            ((QuotientAddGroup.mk' _).comp (AddMonoidHom.mulLeft c)))
            (singularHomologyMap 1 jK z) := by
  have := divisibleDegrees
  have : Nonempty SphereThree := ⟨toSphereThree 0⟩
  set τS : Fin 1 → ℝ × ℂ → SphereThree := fun _ p ↦ toSphereThree (Φ (SliceBox.tube p))
  have hτ := (isTubeSystem_boxTube hΦ hinj).isOpenTubeFamily
  have hgl : (boxKnot hΦ hinj).toLink.IsSurgeryGluing N.orientation (boxTube Φ) ψ σ :=
    hτ.isSurgeryGluing_of_isSurgeryExchange hex
  have hcores : tubeCores τS = (boxKnot hΦ hinj).toLink.sphereImage := tubeCores_boxTube hΦ hinj
  have hd : Disjoint (boxKnot hΦ hinj).toLink.image G.1.image := disjoint_left.2 fun x hx hx' ↦ by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact htube (t, 0) hx'
  -- the graph
  set P := ψ ∘ toSphereThree
  obtain ⟨T, hTn, hTimg, hcar, hcou, hstr⟩ := EmbeddedRibbonGraph.exists_image_of_injOn
    (boxKnot hΦ hinj).toLink.isCompact_image.isClosed.isOpen_compl hgl.injOn_comp_toSphereThree
    (fun x hx ↦ (hgl.isLocalDiffeomorphAt_comp_toSphereThree hx).contMDiffAt.contMDiffWithinAt)
    (fun x hx ↦ (bijective_differential (hgl.isLocalDiffeomorphAt_comp_toSphereThree hx)
      (by simp)).1) G.1 (disjoint_right.1 hd)
  have hGimg : G.inSphere.image = toSphereThree '' G.1.image := EmbeddedRibbonGraph.image_map ..
  have himg : T.image = ψ '' G.inSphere.image := by rw [hTimg, hGimg, image_comp]
  have hGc : ∀ q ∈ G.inSphere.image, q ∉ tubeCores τS := fun q hq hq' ↦ by
    rw [hGimg] at hq
    rw [hcores] at hq'
    obtain ⟨x, hx, rfl⟩ := hq
    exact disjoint_left.1 hd (toSphereThree_injective.mem_set_image.1 hq') hx
  -- the complement of the core in that of the graph, read back in the sphere
  let Kc : Set ↥T.imageᶜ := Subtype.val ⁻¹' tubeCores σ
  have hKc : IsClosed Kc := (hex.target_tubes.isCompact_tubeCores.isClosed).preimage
    continuous_subtype_val
  have hpre : ∀ x : ↥Kcᶜ, ∃ q, q ∈ (tubeCores τS)ᶜ ∧ ψ q = x.1.1 := fun x ↦
    hex.image_compl.symm.subset x.2
  set back := invFunOn ψ (tubeCores τS)ᶜ
  have hback : ∀ x : ↥Kcᶜ, back x.1.1 ∈ (tubeCores τS)ᶜ ∧ ψ (back x.1.1) = x.1.1 := fun x ↦
    invFunOn_pos (hpre x)
  have hbackG : ∀ x : ↥Kcᶜ, back x.1.1 ∉ G.inSphere.image := fun x h ↦
    x.1.2 (himg.symm.subset ⟨_, h, (hback x).2⟩)
  have hbackc : Continuous fun x : ↥Kcᶜ ↦ back x.1.1 := continuous_iff_continuousAt.2 fun x ↦ by
    have hb : Bijective (differential (𝓡 3) (𝓡 3) ψ (back x.1.1)) :=
      bijective_differential (hex.isLocalDiffeomorphAt _ (hback x).1) (by simp)
    have h := (map_nhds_and_contMDiffAt_invFunOn (I := 𝓡 3) (J := 𝓡 3)
      hex.source_tubes.isOpen_compl_tubeCores
      (fun y hy ↦ (hex.isLocalDiffeomorphAt y hy).contMDiffAt.contMDiffWithinAt) hex.injOn
      (hback x).1 hb).2
    rw [(hback x).2] at h
    exact h.continuousAt.comp (f := fun x : ↥Kcᶜ ↦ x.1.1)
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt
  let qG : C(↥Kcᶜ, ↥G.inSphere.imageᶜ) := ⟨fun x ↦ ⟨_, hbackG x⟩, hbackc.subtype_mk _⟩
  have hbackK : ∀ x : ↥Kcᶜ, back x.1.1 ∈ (boxKnot hΦ hinj).toLink.sphereImageᶜ := fun x ↦ by
    rw [← hcores]; exact (hback x).1
  let qK : C(↥Kcᶜ, ↥(boxKnot hΦ hinj).toLink.sphereImageᶜ) :=
    ⟨fun x ↦ ⟨_, hbackK x⟩, hbackc.subtype_mk _⟩
  -- the scale of the turns
  have hμS : ∀ w, toSphereThree (μ w) ∈ (boxKnot hΦ hinj).toLink.sphereImageᶜ := fun w h ↦
    (μ w).2 (.inl (toSphereThree_injective.mem_set_image.1 h))
  let μS : C(Circle, ↥(boxKnot hΦ hinj).toLink.sphereImageᶜ) := ⟨fun w ↦ ⟨_, hμS w⟩,
    (contMDiff_toSphereThree.continuous.comp
      (continuous_subtype_val.comp μ.continuous)).subtype_mk _⟩
  obtain ⟨k, hk⟩ := hμF μS fun w ↦ rfl
  set c : ℂ := g.out / ((2 * k + 1) * (2 * π * Complex.I))
  have hcμ : QuotientAddGroup.mk (c * CircleWinding.increment (F.comp μS)) = g := by
    have h0 : ((2 * k + 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
    rw [hk, div_mul_cancel₀ _ (mul_ne_zero (by simpa using h0) (by simp [Real.pi_ne_zero]))]
    exact g.out_eq'
  -- the class off the core and its extension
  set u : singularHomology 1 ↥Kcᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
    θ.comp (singularHomologyMap 1 qG) + (turnHom F c).comp (singularHomologyMap 1 qK) with hu
  have hσe := hex.target_tubes.isOpenEmbedding_onSolidTorus (0 : Fin 1)
  have hσoff : ∀ p, σ 0 p ∉ T.image := fun p h ↦ by
    obtain ⟨t, z⟩ := p
    rw [himg] at h
    obtain ⟨q, hq, he⟩ := h
    by_cases hz : z = 0
    · refine (hex.image_compl.subset ⟨q, hGc q hq, he⟩) ?_
      exact hex.target_tubes.mem_tubeCores_iff.2 hz
    · set v : Circle := ⟨z / ‖z‖, by simp [Submonoid.unitSphere, norm_ne_zero_iff.2 hz]⟩
      set s := Complex.arg v / (2 * π)
      have hzv : (z : ℂ) = (‖z‖ : ℂ) * unitPoint s := by
        rw [show unitPoint s = (v : ℂ) from Link.unitPoint_arg v]
        show z = _ * (z / ‖z‖)
        rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))]
      rw [hzv, hex.exchange 0 t s ‖z‖ (norm_pos_iff.2 hz)] at he
      have hnc : τS 0 (s, ‖z‖ * unitPoint t) ∉ tubeCores τS := fun hm ↦ by
        have h0 := (hex.source_tubes.mem_tubeCores_iff (i := 0)
          (p := (s, ‖z‖ * unitPoint t))).1 hm
        simp [hz, unitPoint] at h0
      rw [hex.injOn (hGc q hq) hnc he, hGimg, toSphereThree_injective.mem_set_image] at hq
      exact htube _ hq
  let e : Circle × ℂ → ↥T.imageᶜ := fun p ↦ ⟨Link.onSolidTorus (σ 0) p, hσoff _⟩
  have he : IsOpenEmbedding e :=
    IsOpenEmbedding.of_comp e T.isCompact_image.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal
      hσe
  have hmem : ∀ p, e p ∈ Kc ↔ p.2 = 0 := fun p ↦ hex.target_tubes.mem_tubeCores_iff
  have hsub : Kc ⊆ range e := fun x hx ↦ by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hx
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
    exact ⟨Link.tubeCover (t, 0), Subtype.ext
      ((Link.onSolidTorus_tubeCover (hex.target_tubes.periodic 0) (t, 0)).trans ht)⟩
  let m : C(Circle, ↥Kcᶜ) := ⟨fun w ↦ ⟨e (1, w), fun h ↦ Circle.coe_ne_zero w ((hmem _).1 h)⟩,
    (he.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hm : ∀ t : ℝ, back (m (Circle.exp (2 * π * t))).1.1 =
      toSphereThree (boxTube Φ 0 (t, 1)) := fun t ↦ by
    have he' : ((m (Circle.exp (2 * π * t))).1.1 : N.carrier) =
        ψ (toSphereThree (boxTube Φ 0 (t, 1))) := by
      show σ 0 (Complex.arg (1 : Circle) / (2 * π), ((Circle.exp (2 * π * t) : Circle) : ℂ)) = _
      have h := hex.exchange 0 0 t 1 one_pos
      simp only [Complex.ofReal_one, one_mul, unitPoint, mul_zero, Circle.exp_zero,
        Circle.coe_one] at h
      simpa [τS, boxTube] using h
    rw [he']
    refine hex.injOn.leftInvOn_invFunOn fun hm' ↦ ?_
    exact one_ne_zero ((hex.source_tubes.mem_tubeCores_iff (i := 0) (p := (t, 1))).1 hm')
  have hu0 : u (loopHomologyClass m) = 0 := by
    obtain ⟨h1, h2⟩ := hlong (qG.comp m) (qK.comp m) (fun t ↦ hm t) fun w ↦ rfl
    rw [hu, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      singularHomologyMap_loopHomologyClass, singularHomologyMap_loopHomologyClass, h1,
      turnHom_loop, h2, mul_zero, QuotientAddGroup.mk_zero, add_zero]
  obtain ⟨η, hη⟩ := exists_hom_extend_of_tube he hKc hmem hsub u m (fun w ↦ rfl) hu0
  -- its values
  have key : ∀ (Y : Type) [TopologicalSpace Y] (j : C(Y, ↥T.imageᶜ))
      (j₀ : C(Y, ↥G.inSphere.imageᶜ)) (jK : C(Y, ↥(boxKnot hΦ hinj).toLink.sphereImageᶜ)),
      (∀ y, (jK y : SphereThree) = j₀ y) → (∀ y, (j y : N.carrier) = ψ (j₀ y)) →
      ∀ z, η (singularHomologyMap 1 j z) = θ (singularHomologyMap 1 j₀ z) +
        turnHom F c (singularHomologyMap 1 jK z) := by
    intro Y _ j j₀ jK hK hj z
    have hoff : ∀ y, (j₀ y : SphereThree) ∈ (tubeCores τS)ᶜ := fun y ↦ by
      rw [hcores, ← hK]; exact (jK y).2
    let l : C(Y, ↥Kcᶜ) := ⟨fun y ↦ ⟨j y, fun h ↦
      hex.image_compl.subset ⟨_, hoff y, (hj y).symm⟩ h⟩, j.continuous.subtype_mk _⟩
    have hl : ∀ y, back (l y).1.1 = (j₀ y : SphereThree) := fun y ↦ by
      show back (j y : N.carrier) = _
      rw [hj]
      exact hex.injOn.leftInvOn_invFunOn (hoff y)
    rw [show j = (subtypeInclusion Kcᶜ).comp l from rfl, singularHomologyMap_comp, hη, hu,
      AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      ← singularHomologyMap_comp, ← singularHomologyMap_comp,
      show qG.comp l = j₀ from ContinuousMap.ext fun y ↦ Subtype.ext (hl y),
      show qK.comp l = jK from ContinuousMap.ext fun y ↦ Subtype.ext ((hl y).trans (hK y).symm)]
  -- read off loops in space
  obtain ⟨jX, hjX⟩ : ∃ jX : C(↥((boxKnot hΦ hinj).toLink.image ∪ G.1.image)ᶜ, ↥T.imageᶜ),
      ∀ p, (jX p : N.carrier) = ψ (toSphereThree p) := ColouredTriple.exists_exteriorMap (X :=
        ⟨N, T, hTn.trans G.2, η⟩) hgl hd hcar
  let jG : C(↥((boxKnot hΦ hinj).toLink.image ∪ G.1.image)ᶜ, ↥G.inSphere.imageᶜ) :=
    ⟨fun p ↦ ⟨toSphereThree p, fun h ↦
      p.2 (.inr (toSphereThree_injective.mem_set_image.1 (hGimg.subset h)))⟩,
      (contMDiff_toSphereThree.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let jK : C(↥((boxKnot hΦ hinj).toLink.image ∪ G.1.image)ᶜ,
    ↥(boxKnot hΦ hinj).toLink.sphereImageᶜ) :=
    ⟨fun p ↦ ⟨toSphereThree p, fun h ↦ p.2 (.inl (toSphereThree_injective.mem_set_image.1 h))⟩,
      (contMDiff_toSphereThree.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨T, hTn.trans G.2, η, fun e γ hγ ↦ ?_, ⟨hd, hcar, fun i γ γ' hγ hγ' ↦ ?_⟩, himg, hcou,
    hstr, c, key⟩
  · obtain ⟨e₀, γ₀, hcol, hγ₀, hclass⟩ := hgl.exists_meridian_preimage hd hcar (e := e) hγ
    have hGW : G.inSphere.image ⊆ (toSphereThree '' ((boxKnot hΦ hinj).toLink.image ∪ G.1.image)) :=
      hGimg ▸ image_mono subset_union_right
    let fG : C(↥(toSphereThree '' ((boxKnot hΦ hinj).toLink.image ∪ G.1.image))ᶜ,
      ↥G.inSphere.imageᶜ) := ContinuousMap.inclusion (compl_subset_compl.2 hGW)
    let fK : C(↥(toSphereThree '' ((boxKnot hΦ hinj).toLink.image ∪ G.1.image))ᶜ,
      ↥(boxKnot hΦ hinj).toLink.sphereImageᶜ) :=
      ContinuousMap.inclusion (compl_subset_compl.2 (image_mono subset_union_left))
    have hXc : ∀ w, ψ (γ₀ w) ∈ T.imageᶜ := fun w h ↦ by
      rw [himg] at h
      obtain ⟨q, hq, e'⟩ := h
      have hq' : (γ₀ w : SphereThree) ∉ tubeCores τS :=
        hcores ▸ fun h ↦ (γ₀ w).2 (image_mono subset_union_left h)
      exact (fG (γ₀ w)).2 (hex.injOn (hGc q hq) hq' e' ▸ hq)
    let γ' : C(Circle, ↥T.imageᶜ) := ⟨fun w ↦ ⟨_, hXc w⟩,
      (continuous_iff_continuousAt.2 fun w ↦
        (hgl.exterior_localDiffeomorph _ fun h ↦ (γ₀ w).2
          (image_mono subset_union_left h)).contMDiffAt.continuousAt.comp
            (f := fun w ↦ (γ₀ w : SphereThree))
            (continuous_subtype_val.comp γ₀.continuous).continuousAt).subtype_mk _⟩
    have hK0 : loopHomologyClass (fK.comp γ₀) = 0 :=
      hγ₀.loopHomologyClass_eq_zero (image_mono subset_union_left) (fun t ht h ↦
        disjoint_left.1 hd (toSphereThree_injective.mem_set_image.1 h)
          (.inl (mem_iUnion.2 ⟨e₀, t, ht, rfl⟩))) fK fun _ ↦ rfl
    show weightDegree (η (loopHomologyClass γ)) (T.strandColour e)
    rw [← hclass γ' fun w ↦ rfl, ← hcol, loopHomologyClass_eq_map γ',
      key Circle γ' (fG.comp γ₀) (fK.comp γ₀) (fun _ ↦ rfl) (fun _ ↦ rfl),
      ← loopHomologyClass_eq_map, ← loopHomologyClass_eq_map, hK0, map_zero, add_zero]
    have hkey := hγ₀.restrict hGW
      (fun t ht ↦ hGimg ▸ mem_image_of_mem toSphereThree (.inl (mem_iUnion.2 ⟨e₀, t, ht, rfl⟩)))
      fG fun _ ↦ rfl
    have hc₀ : G.inSphere.curve e₀ = fun t ↦ toSphereThree (G.1.curve e₀ t) := by
      funext t; rcases e₀ with i | i <;> rfl
    exact hθ e₀ (fG.comp γ₀) (show IsMeridianLoop (ManifoldOrientation.sphere 3)
      G.inSphere.image (G.inSphere.curve e₀) (G.inSphere.domain e₀) (fG.comp γ₀) from hc₀ ▸ hkey)
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    let γ₁ : C(Circle, ↥T.imageᶜ) := γ'
    show g = η (loopHomologyClass γ₁)
    rw [show γ₁ = jX.comp γ from ContinuousMap.ext fun w ↦ Subtype.ext
        ((hγ' w).trans (hjX _).symm),
      ← singularHomologyMap_loopHomologyClass]
    refine Eq.trans ?_ (congrArg (fun z ↦ η (singularHomologyMap 1 jX z))
      (hτ.loopHomologyClass_eq G.1.isCompact_image.isClosed hd hγ hμ)).symm
    show g = η (singularHomologyMap 1 jX (loopHomologyClass μ))
    have hG0 : loopHomologyClass (jG.comp μ) = 0 := by
      let toG : C(↥(G.1.image)ᶜ, ↥G.inSphere.imageᶜ) :=
        ⟨fun p ↦ ⟨toSphereThree p, fun h ↦
          p.2 (toSphereThree_injective.mem_set_image.1 (hGimg.subset h))⟩,
          (contMDiff_toSphereThree.continuous.comp continuous_subtype_val).subtype_mk _⟩
      have h0 := hμ.loopHomologyClass_eq_zero (C := G.1.image) subset_union_right
        (fun t _ h ↦ disjoint_left.1 hd (mem_iUnion.2 ⟨(0 : Fin 1), t, rfl⟩) h)
        (ContinuousMap.inclusion (compl_subset_compl.2 subset_union_right)) fun _ ↦ rfl
      have h1 := congrArg (singularHomologyMap 1 toG) h0
      rw [singularHomologyMap_loopHomologyClass, map_zero] at h1
      exact h1
    rw [singularHomologyMap_loopHomologyClass, loopHomologyClass_eq_map,
      key Circle (jX.comp μ) (jG.comp μ) (jK.comp μ) (fun _ ↦ rfl) (fun w ↦ hjX _),
      ← loopHomologyClass_eq_map, ← loopHomologyClass_eq_map, turnHom_loop, hG0, map_zero,
      zero_add]
    exact hcμ.symm

end Canon.SphereHandle

end
