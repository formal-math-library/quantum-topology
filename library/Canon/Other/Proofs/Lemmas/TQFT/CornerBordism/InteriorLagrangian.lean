import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelationLagrangian
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Capped
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.InteriorRelationComp
import Canon.Other.Proofs.Lemmas.TQFT.Surface.DiscCaps
import Canon.Other.Proofs.TQFT.CornerBordism.Horizontal

/-!
# Half lives, half dies for bordisms with corners

Capping the sides of a bordism with corners by discs times an interval gives a bordism of closed
surfaces. So its interior relation is Lagrangian, and the form on the interior classes of a
surface with boundary is non-degenerate.

## Main results

* `Canon.CornerBordism.isLagrangian_interiorRelation`;
* `Canon.Bordism.interiorCupForm_nondegenerate`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

/-- A bijective isometry carries Lagrangians to Lagrangians. -/
theorem IsLagrangian.map_of_bijective {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] {b₁ : LinearMap.BilinForm ℝ V} {b₂ : LinearMap.BilinForm ℝ V'}
    {f : V →ₗ[ℝ] V'} (hf : Function.Bijective f) (hiso : ∀ a b, b₂ (f a) (f b) = b₁ a b)
    {L : Submodule ℝ V} (hL : IsLagrangian b₁ L) : IsLagrangian b₂ (L.map f) := by
  refine Submodule.ext fun p ↦ ?_
  obtain ⟨a, rfl⟩ := hf.2 p
  constructor
  · intro h
    refine Submodule.mem_map_of_mem ?_
    rw [← hL]
    exact fun b hb ↦ show b₁ b a = 0 from
      (hiso b a).symm.trans (h (f b) (Submodule.mem_map_of_mem hb))
  · rintro ⟨a', ha', e⟩ _ ⟨b, hb, rfl⟩
    show b₂ (f b) (f a) = 0
    rw [← e, hiso]
    rw [← hL] at ha'
    exact ha' b hb

open FiniteGauge

namespace Bordism

variable {X Y E F : ClosedOrientedManifold 1} (D : Bordism E X) (W : Bordism X Y)
  (D' : Bordism Y F) [Subsingleton (RealFirstCohomology D.carrier)]
  [Subsingleton (RealFirstCohomology D'.carrier)]
  {C : ClosedOrientedManifold 2}
  (κ : C.carrier ≃ₘ^∞⟮𝓡 2, collarModel 1⟯ ((D.comp W).comp D').carrier)

/-- Classes of a closed capped surface restricted to the surface in the middle. -/
def cappedRestriction : RealFirstCohomology C.carrier →ₗ[ℝ] W.interiorCohomology :=
  ((RealFirstCohomology.map (cappedInclusion D W D')).comp
    (RealFirstCohomology.map
      (⟨κ.symm, κ.symm.continuous⟩ : C(((D.comp W).comp D').carrier, C.carrier)))).codRestrict _
    fun _ ↦ map_cappedInclusion_mem D W D' _

theorem cappedRestriction_bijective
    (hD : Function.Injective (reducedMap (outInclusion D) 0))
    (hD' : Function.Injective (reducedMap (inInclusion D') 0)) :
    Function.Bijective (cappedRestriction D W D' κ) := by
  let k : C(C.carrier, ((D.comp W).comp D').carrier) := ⟨κ, κ.continuous⟩
  let g : C(((D.comp W).comp D').carrier, C.carrier) := ⟨κ.symm, κ.symm.continuous⟩
  refine ⟨fun u v h ↦ ?_, fun u ↦ ?_⟩
  · have h' := map_cappedInclusion_injective D W D' hD hD' (congrArg Subtype.val h)
    rw [← RealFirstCohomology.map_map_of_leftInverse k g κ.symm_apply_apply u,
      ← RealFirstCohomology.map_map_of_leftInverse k g κ.symm_apply_apply v]
    exact congrArg (RealFirstCohomology.map k) h' 
  · obtain ⟨w, hw⟩ := exists_map_cappedInclusion_eq D W D' u.2
    refine ⟨RealFirstCohomology.map k w, Subtype.ext ?_⟩
    show RealFirstCohomology.map (cappedInclusion D W D')
      (RealFirstCohomology.map g (RealFirstCohomology.map k w)) = _
    rw [RealFirstCohomology.map_map_of_leftInverse g k κ.apply_symm_apply w, hw]

theorem interiorCupForm_cappedRestriction [IsEmpty E.carrier] [IsEmpty F.carrier]
    (hκ : IsOrientationPreserving C.orientation ((D.comp W).comp D').orientation κ)
    (u v : RealFirstCohomology C.carrier) :
    W.interiorCupForm (cappedRestriction D W D' κ u) (cappedRestriction D W D' κ v) =
      C.cupForm u v := by
  let g : C(((D.comp W).comp D').carrier, C.carrier) := ⟨κ.symm, κ.symm.continuous⟩
  refine (interiorCupForm_eq_cupForm D W D' κ hκ (RealFirstCohomology.map g u)
    (RealFirstCohomology.map g v) (u := cappedRestriction D W D' κ u)
    (v := cappedRestriction D W D' κ v) rfl rfl).trans ?_
  rw [RealFirstCohomology.map_map_of_leftInverse _ g κ.symm_apply_apply u,
    RealFirstCohomology.map_map_of_leftInverse _ g κ.symm_apply_apply v]

end Bordism

namespace CornerBordism

variable {X Y E F : ClosedOrientedManifold 1} {W W' : Bordism X Y}

/-- The bordism with corners in its composite with identity cylinders on both sides. -/
def cappedInclusion (D : Bordism E X) (M : CornerBordism W W') (D' : Bordism Y F) :
    C(M.carrier, (((refl D).hcomp M).hcomp (refl D')).carrier) :=
  (⟨(((refl D).hcomp M).hgluing (refl D')).inl,
      (((refl D).hcomp M).hgluing (refl D')).continuous_inl⟩ :
    C(((refl D).hcomp M).carrier, (((refl D).hcomp M).hcomp (refl D')).carrier)).comp
    ⟨((refl D).hgluing M).inr, ((refl D).hgluing M).continuous_inr⟩

variable (D : Bordism E X) (M : CornerBordism W W') (D' : Bordism Y F)

theorem cappedInclusion_comp_botInclusion :
    (cappedInclusion D M D').comp M.botInclusion =
      (((refl D).hcomp M).hcomp (refl D')).botInclusion.comp
        (Bordism.cappedInclusion D W D') := ContinuousMap.ext fun w ↦
  ((congrArg (((refl D).hcomp M).hgluing (refl D')).inl
    ((botFace (refl D) M).collar_zero_inr w).symm).trans
      ((botFace ((refl D).hcomp M) (refl D')).collar_zero_inl ((D.gluing W).inr w)).symm)

theorem cappedInclusion_comp_topInclusion :
    (cappedInclusion D M D').comp M.topInclusion =
      (((refl D).hcomp M).hcomp (refl D')).topInclusion.comp
        (Bordism.cappedInclusion D W' D') := ContinuousMap.ext fun w ↦
  ((congrArg (((refl D).hcomp M).hgluing (refl D')).inl
    ((topFace (refl D) M).collar_zero_inr w).symm).trans
      ((topFace ((refl D).hcomp M) (refl D')).collar_zero_inl ((D.gluing W').inr w)).symm)

/-- A cylinder over a space without first cohomology has none. -/
theorem subsingleton_refl (V : Bordism X Y) [Subsingleton (RealFirstCohomology V.carrier)] :
    Subsingleton (RealFirstCohomology (refl V).carrier) :=
  subsingleton_of_forall_eq 0 fun _ ↦
    RealFirstCohomology.eq_zero_of_map_slice (Z := V.carrier) (Subsingleton.elim _ _)

/-- A class of the capped bordism with corners vanishes on the sides of the one in the middle. -/
theorem map_cappedInclusion_mem [Subsingleton (RealFirstCohomology D.carrier)]
    [Subsingleton (RealFirstCohomology D'.carrier)]
    (z : RealFirstCohomology (((refl D).hcomp M).hcomp (refl D')).carrier) :
    RealFirstCohomology.map (cappedInclusion D M D') z ∈ M.sideNullCohomology := by
  have := subsingleton_refl D
  have := subsingleton_refl D'
  let N₁ := ((refl D).hcomp M).hgluing (refl D')
  let i : C(((refl D).hcomp M).carrier, (((refl D).hcomp M).hcomp (refl D')).carrier) :=
    ⟨N₁.inl, N₁.continuous_inl⟩
  let l : C((refl D).carrier, (((refl D).hcomp M).hcomp (refl D')).carrier) :=
    i.comp ⟨((refl D).hgluing M).inl, ((refl D).hgluing M).continuous_inl⟩
  let r : C((refl D').carrier, (((refl D).hcomp M).hcomp (refl D')).carrier) :=
    ⟨N₁.inr, N₁.continuous_inr⟩
  have hl : (cappedInclusion D M D').comp M.inSideInclusion =
      l.comp (refl D).outSideInclusion := ContinuousMap.ext fun p ↦
    congrArg N₁.inl (((refl D).hgluing M).inl_collar_zero p).symm
  have hr : (cappedInclusion D M D').comp M.outSideInclusion =
      r.comp (refl D').inSideInclusion := ContinuousMap.ext fun p ↦ N₁.inl_collar_zero p
  refine ⟨?_, ?_⟩
  · show RealFirstCohomology.map _ _ = 0
    rw [RealFirstCohomology.map_map, hl, ← RealFirstCohomology.map_map,
      Subsingleton.elim (RealFirstCohomology.map l z) 0, map_zero]
  · show RealFirstCohomology.map _ _ = 0
    rw [RealFirstCohomology.map_map, hr, ← RealFirstCohomology.map_map,
      Subsingleton.elim (RealFirstCohomology.map r z) 0, map_zero]

/-- A class that vanishes on the sides extends to the capped bordism with corners. -/
theorem exists_map_cappedInclusion_eq {m : RealFirstCohomology M.carrier}
    (hm : m ∈ M.sideNullCohomology) :
    ∃ z, RealFirstCohomology.map (cappedInclusion D M D') z = m := by
  obtain ⟨z₁, -, hz₁⟩ := ((refl D).hgluing M).exists_hom_extension (A := ℝ) 0 m
    (refl D).outSideInclusion M.inSideInclusion (fun _ ↦ rfl) (fun _ ↦ rfl) fun x ↦
      (DFunLike.congr_fun hm.1 x).symm
  obtain ⟨z, hz, -⟩ := (((refl D).hcomp M).hgluing (refl D')).exists_hom_extension (A := ℝ) z₁ 0
    ((refl D).hcomp M).outSideInclusion (refl D').inSideInclusion (fun _ ↦ rfl) (fun _ ↦ rfl)
    fun y ↦ by
      refine (congrArg z₁ (singularHomologyMap_comp
        (⟨((refl D).hgluing M).inr, ((refl D).hgluing M).continuous_inr⟩ :
          C(M.carrier, ((refl D).hcomp M).carrier)) M.outSideInclusion y)).trans ?_
      exact (hz₁ _).trans (DFunLike.congr_fun hm.2 y)
  exact ⟨z, AddMonoidHom.ext fun x ↦ ((congrArg z
    (singularHomologyMap_comp
      (⟨(((refl D).hcomp M).hgluing (refl D')).inl,
          (((refl D).hcomp M).hgluing (refl D')).continuous_inl⟩ :
        C(((refl D).hcomp M).carrier, (((refl D).hcomp M).hcomp (refl D')).carrier))
      ⟨((refl D).hgluing M).inr, ((refl D).hgluing M).continuous_inr⟩ x)).trans
        (hz _)).trans (hz₁ x)⟩

/-- Half lives, half dies: the interior relation of a bordism with corners is Lagrangian. -/
theorem isLagrangian_interiorRelation (M : CornerBordism W W') :
    IsLagrangian (V := W.interiorCohomology × W'.interiorCohomology)
      (relationForm (V := W.interiorCohomology) (W := W'.interiorCohomology)
        W.interiorCupForm W'.interiorCupForm) M.interiorRelation := by
  obtain ⟨E, _, D, -, hD₁, -, hD₀, -⟩ := TQFT.exists_disc_bordisms X
  obtain ⟨F, _, -, D', -, hD'₁, -, hD'₀⟩ := TQFT.exists_disc_bordisms Y
  obtain ⟨C, κ, hκ⟩ := ((D.comp W).comp D').exists_closedOrientedManifold_diffeomorph
  obtain ⟨C', κ', hκ'⟩ := ((D.comp W').comp D').exists_closedOrientedManifold_diffeomorph
  set N := ((refl D).hcomp M).hcomp (refl D') with hN
  obtain ⟨B, φ, hb, ht⟩ := N.exists_bordism_homeomorph κ hκ κ' hκ'
  set r := Bordism.cappedRestriction D W D' κ
  set r' := Bordism.cappedRestriction D W' D' κ'
  let φc : C(N.carrier, B.carrier) := ⟨φ, φ.continuous⟩
  have hbot : φc.comp ((cappedInclusion D M D').comp M.botInclusion) =
      (inInclusion B).comp ((⟨κ.symm, κ.symm.continuous⟩ :
        C(((D.comp W).comp D').carrier, C.carrier)).comp (Bordism.cappedInclusion D W D')) := by
    rw [cappedInclusion_comp_botInclusion]
    refine ContinuousMap.ext fun w ↦ ((hb (κ.symm _, 0)).trans ?_).symm
    exact congrArg (fun a ↦ φ (N.botCollar (a, 0))) (κ.apply_symm_apply _)
  have htop : φc.comp ((cappedInclusion D M D').comp M.topInclusion) =
      (outInclusion B).comp ((⟨κ'.symm, κ'.symm.continuous⟩ :
        C(((D.comp W').comp D').carrier, C'.carrier)).comp (Bordism.cappedInclusion D W' D')) := by
    rw [cappedInclusion_comp_topInclusion]
    refine ContinuousMap.ext fun w ↦ ((ht (κ'.symm _, 0)).trans ?_).symm
    exact congrArg (fun a ↦ φ (N.topCollar (a, 0))) (κ'.apply_symm_apply _)
  have hres : ∀ z : RealFirstCohomology B.carrier,
      RealFirstCohomology.map M.botInclusion (RealFirstCohomology.map (cappedInclusion D M D')
        (RealFirstCohomology.map φc z)) = (r (RealFirstCohomology.map (inInclusion B) z)).1 ∧
      RealFirstCohomology.map M.topInclusion (RealFirstCohomology.map (cappedInclusion D M D')
        (RealFirstCohomology.map φc z)) = (r' (RealFirstCohomology.map (outInclusion B) z)).1 := by
    intro z
    refine ⟨?_, ?_⟩ <;> simp only [RealFirstCohomology.map_map]
    · rw [ContinuousMap.comp_assoc, hbot]
      simp only [← RealFirstCohomology.map_map]
      rfl
    · rw [ContinuousMap.comp_assoc, htop]
      simp only [← RealFirstCohomology.map_map]
      rfl
  have hR : B.boundaryRelation.map (r.prodMap r') = M.interiorRelation := by
    ext p
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨z, hz₁, hz₂⟩ := Bordism.mem_boundaryRelation.1 hq
      refine M.mem_interiorRelation.2
        ⟨_, map_cappedInclusion_mem D M D' (RealFirstCohomology.map φc z), ?_, ?_⟩
      · rw [(hres z).1, hz₁]; rfl
      · rw [(hres z).2, hz₂]; rfl
    · intro hp
      obtain ⟨m, hm, h₁, h₂⟩ := M.mem_interiorRelation.1 hp
      obtain ⟨z, hz⟩ := exists_map_cappedInclusion_eq D M D' hm
      let zB : RealFirstCohomology B.carrier :=
        RealFirstCohomology.map (⟨φ.symm, φ.symm.continuous⟩ : C(B.carrier, N.carrier)) z
      have hzB : RealFirstCohomology.map φc zB = z :=
        RealFirstCohomology.map_map_of_leftInverse φc _ φ.symm_apply_apply z
      refine ⟨(RealFirstCohomology.map (inInclusion B) zB,
          RealFirstCohomology.map (outInclusion B) zB),
        Bordism.mem_boundaryRelation.2 ⟨zB, rfl, rfl⟩, Prod.ext (Subtype.ext ?_)
        (Subtype.ext ?_)⟩
      · refine (hres zB).1.symm.trans ?_
        rw [hzB, hz, h₁]
      · refine (hres zB).2.symm.trans ?_
        rw [hzB, hz, h₂]
  rw [← hR]
  refine (Bordism.isLagrangian_boundaryRelation B).map_of_bijective
    ((Bordism.cappedRestriction_bijective D W D' κ hD₀ hD'₀).prodMap
      (Bordism.cappedRestriction_bijective D W' D' κ' hD₀ hD'₀)) fun a b ↦ ?_
  simp only [relationForm_apply, LinearMap.prodMap_apply]
  rw [Bordism.interiorCupForm_cappedRestriction D W D' κ hκ,
    Bordism.interiorCupForm_cappedRestriction D W' D' κ' hκ']

end CornerBordism

/-- The cup product form on the classes of a surface with boundary that vanish on the boundary is
non-degenerate. -/
theorem Bordism.interiorCupForm_nondegenerate {X Y : ClosedOrientedManifold 1}
    (W : Bordism X Y) :
    (W.interiorCupForm : LinearMap.BilinForm ℝ W.interiorCohomology).Nondegenerate := by
  obtain ⟨E, _, D, -, hD₁, -, hD₀, -⟩ := TQFT.exists_disc_bordisms X
  obtain ⟨F, _, -, D', -, hD'₁, -, hD'₀⟩ := TQFT.exists_disc_bordisms Y
  obtain ⟨C, κ, hκ⟩ := ((D.comp W).comp D').exists_closedOrientedManifold_diffeomorph
  have hr := Bordism.cappedRestriction_bijective D W D' κ hD₀ hD'₀
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩ <;> obtain ⟨w, rfl⟩ := hr.2 u
  · rw [C.cupForm_nondegenerate.1 w fun w' ↦
      (Bordism.interiorCupForm_cappedRestriction D W D' κ hκ w w').symm.trans (hu _), map_zero]
  · rw [C.cupForm_nondegenerate.2 w fun w' ↦
      (Bordism.interiorCupForm_cappedRestriction D W D' κ hκ w' w).symm.trans (hu _), map_zero]

end Canon

end
