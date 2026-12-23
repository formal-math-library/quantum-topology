import Canon.Other.Proofs.Lemmas.TQFT.Bordism.GluingInclusions
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.MeridianLift
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.SeamGraph
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Class
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.CollarGluing

/-!
# Composites of decorated cobordisms exist

Two decorated cobordisms whose collars of the middle surface are adapted are glued along these
collars: the graphs make up one graph, the class is the one that restricts to the two, a meridian is
moved off the seam into a half, and what makes a component admissible is found in a half that it
meets. As every cobordism is diffeomorphic to one with adapted collars, any two composable
cobordisms have a composite.

## Main results

* `Canon.DecoratedCobordism.exists_isCollarGluing`, `exists_isGluing`;
* `Canon.DecoratedCobordism.exists_isComposite`.
-/

noncomputable section

open CategoryTheory Set Function Topology
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

open Canon.Manifold

variable {r : ℕ} [r.AtLeastTwo] {S T U S' T' : DecoratedSurface r}

section Half

variable (M : DecoratedCobordism S' T') {W : Type} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
  [IsManifold (collarModel 2) ∞ W]
  {H : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (collarModel 2) W}
  {j : M.Carrier → W} {f : C(M.Complement, ↥H.imageᶜ)} {s : Set ↥H.imageᶜ}
  {cl : RelativeCohomologyOne ↥H.imageᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) s}

/-- A component that meets a half in a component missing the incoming surface of that half holds
what makes the latter admissible. -/
theorem admissible_of_half (hj : Continuous j)
    (hf : ∀ p, (f p : W) = j p.1)
    (hs : M.graph.strandsAlong (collarModel 2) j univ ⊆ H.strandsAlong (collarModel 2) id univ)
    (hω : ∀ γ : C(Circle, M.Complement),
      RelativeCohomologyOne.toHomologyHom cl (loopHomologyClass (f.comp γ)) =
        RelativeCohomologyOne.toHomologyHom M.omega (loopHomologyClass γ))
    {x : W} {p : M.Carrier} (hp : j p ∈ connectedComponent x)
    (hd : Disjoint (connectedComponent p) M.bordism.inBoundary) :
    (∃ e, Projective (H.strandColour e) ∧ H.curve e 0 ∈ connectedComponent x) ∨
      ∃ γ : C(Circle, ↥H.imageᶜ), (γ 1 : W) ∈ connectedComponent x ∧
        ∀ m : ℤ, RelativeCohomologyOne.toHomologyHom cl (loopHomologyClass γ) ≠
          QuotientAddGroup.mk (m : ℂ) := by
  have hsub : j '' connectedComponent p ⊆ connectedComponent x :=
    connectedComponent_eq hp ▸ hj.image_connectedComponent_subset p
  rcases M.admissible p hd with ⟨e₁, hP, he₁⟩ | ⟨γ, hγ, hm⟩
  · have h₀ : (0 : ℝ) ∈ M.graph.domain e₁ := by
      rcases e₁ with e₁ | e₁
      · trivial
      · exact left_mem_Icc.2 zero_le_one
    obtain ⟨e, t, ht, -, hq⟩ := hs ⟨e₁, 0, h₀, mem_univ _, rfl⟩
    have hcol : M.graph.strandColour e₁ = H.strandColour e := congrArg Prod.fst hq
    refine Or.inl ⟨e, hcol ▸ hP, ?_⟩
    have hc : IsPreconnected (H.curve e '' H.domain e) := by
      rcases e with e | e
      · exact isPreconnected_univ.image _ ((Bundle.contMDiff_proj (n := ∞) (IB := collarModel 2)
          (TangentSpace (collarModel 2) : W → Type)).continuous.comp
            (H.isFramedLinkBand.smooth e).continuous).continuousOn
      · exact isPreconnected_Icc.image _ ((Bundle.contMDiff_proj (n := ∞) (IB := collarModel 2)
          (TangentSpace (collarModel 2) : W → Type)).continuous.comp_continuousOn
            (H.smooth_edge e).continuousOn)
    have hx : H.curve e t ∈ connectedComponent x :=
      (congrArg (fun q => q.2.1.proj) hq : j (M.graph.curve e₁ 0) = H.curve e t) ▸
        hsub ⟨_, he₁, rfl⟩
    have h0 : (0 : ℝ) ∈ H.domain e := by
      rcases e with e | e
      · trivial
      · exact left_mem_Icc.2 zero_le_one
    rw [connectedComponent_eq hx]
    exact hc.subset_connectedComponent ⟨t, ht, rfl⟩ ⟨0, h0, rfl⟩
  · exact Or.inr ⟨f.comp γ, (hf (γ 1)).symm ▸ hsub ⟨_, hγ, rfl⟩, fun m => by
      rw [hω]; exact hm m⟩

/-- A meridian about a point outside the other half has the degree of its colour, if it is a
meridian of the graph of which one half is `M`. -/
private lemma weightDegree_of_half {oW : ManifoldOrientation (collarModel 2) W} {C : Set W}
    (hC : IsClosed C) (hi : Injective j) (hjC : Cᶜ ⊆ range j)
    (hl : ∀ p, j p ∉ C → IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ j p)
    (ho : IsOrientationPreserving M.bordism.orientation oW j) (hf : ∀ p, (f p : W) = j p.1)
    (hK : ∀ p, j p ∈ H.image ↔ p ∈ M.graph.image)
    (hcp : M.graph.couponsAlong j ⊆ H.couponsAlong id)
    (hs : ∀ q ∈ H.strandsAlong (collarModel 2) id univ, q.2.1.proj ∉ C →
      q ∈ M.graph.strandsAlong (collarModel 2) j univ)
    (hω : ∀ γ : C(Circle, M.Complement),
      RelativeCohomologyOne.toHomologyHom cl (loopHomologyClass (f.comp γ)) =
        RelativeCohomologyOne.toHomologyHom M.omega (loopHomologyClass γ))
    {e : H.Strand} {φ : EuclideanSpace ℝ (Fin 3) → W} {u : ℝ → ℝ}
    (hφ : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (collarModel 2) ∞ φ x) (hinj : Injective φ)
    (hor : IsOrientationPreserving (standardOrientation 3) oW φ)
    (haxis : ∀ x, φ x ∈ H.image ↔ x 0 = 0 ∧ x 1 = 0) (hu : StrictMono u) (huc : Continuous u)
    (hua : ∀ z, u z ∈ H.domain e ∧ φ !₂[0, 0, z] = H.curve e (u z))
    {z₀ : ℝ} (hz₀ : φ !₂[0, 0, z₀] ∉ C) {γ : C(Circle, ↥H.imageᶜ)}
    (hw : ∀ w : Circle, (γ w : W) = φ !₂[(w : ℂ).re, (w : ℂ).im, 0]) :
    UnrolledWeightModule.weightDegree
      (RelativeCohomologyOne.toHomologyHom cl (loopHomologyClass γ)) (H.strandColour e) := by
  obtain ⟨e₁, γ₁, hcol, hγ₁, hhom⟩ := IsMeridianLoop.exists_lift (G := M.graph) hC hi hjC hl
    (fun p _ => ho p) hK (fun _ _ _ => M.free_mem_boundary)
    (fun c p hp => by
      obtain ⟨c', hc'⟩ := hcp ⟨c, rfl⟩
      exact ⟨c', p, hp, ((congrFun (congrArg Prod.snd hc') ⟨p, hp⟩).symm :)⟩)
    hs hφ hinj hor haxis hu huc hua hz₀ hw f hf
  rw [← hhom, hω, ← hcol]
  exact M.omega_meridian e₁ γ₁ hγ₁

end Half

variable (M₁ : DecoratedCobordism S T) (M₂ : DecoratedCobordism T U)

/-- Cobordisms with adapted collars of their common surface are glued along them, the outer
collars being kept. -/
theorem exists_isCollarGluing (h₁ : M₁.HasAdaptedCollar) (h₂ : M₂.HasAdaptedInCollar) :
    ∃ C φ, IsCollarGluing M₁ M₂ C φ := by
  classical
  set B : Bordism S.surface U.surface := M₁.bordism.comp M₂.bordism
  set Γ := M₁.bordism.gluing M₂.bordism
  let j₁ : M₁.Carrier → B.carrier := Γ.inl
  let j₂ : M₂.Carrier → B.carrier := Γ.inr
  have hj₁ : ContMDiff (collarModel 2) (collarModel 2) ∞ j₁ :=
    M₁.bordism.contMDiff_gluing_inl M₂.bordism
  have hj₂ : ContMDiff (collarModel 2) (collarModel 2) ∞ j₂ :=
    M₁.bordism.contMDiff_gluing_inr M₂.bordism
  have ho₁ : IsOrientationPreserving M₁.bordism.orientation B.orientation j₁ :=
    M₁.bordism.isOrientationPreserving_gluing_inl M₂.bordism
  have ho₂ : IsOrientationPreserving M₂.bordism.orientation B.orientation j₂ :=
    M₁.bordism.isOrientationPreserving_gluing_inr M₂.bordism
  have hi₁ : Injective j₁ := Γ.inl_injective
  have hi₂ : Injective j₂ := Γ.inr_injective
  have hd₁ : ∀ p, Injective (differential (collarModel 2) (collarModel 2) j₁ p) := fun p =>
    (PreservesOrientation.bijective (ho₁ p)).injective
  have hd₂ : ∀ p, Injective (differential (collarModel 2) (collarModel 2) j₂ p) := fun p =>
    (PreservesOrientation.bijective (ho₂ p)).injective
  have hu : range j₁ ∪ range j₂ = univ := eq_univ_of_forall Γ.exists_inl_or_inr
  have hface : ∀ y, j₁ (M₁.bordism.outFace y) = j₂ (M₂.bordism.inFace y) := Γ.inl_collar_zero
  have hn : range j₁ ∩ range j₂ = j₁ '' M₁.bordism.outBoundary := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨p, rfl⟩, q, hq⟩
      obtain ⟨y, rfl, -⟩ := Γ.inl_eq_inr_iff.1 hq.symm
      exact ⟨_, ⟨y, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨⟨_, rfl⟩, _, (hface y).symm⟩
  obtain ⟨H, himg, hcpn, hstr, eq, hend⟩ := M₁.exists_seamGraph M₂ (W := B.carrier)
    h₁.endsAlongLines h₂.endsAlongLines hj₁ hi₁ hd₁ hj₂ hi₂ hd₂ hn (σ := Γ.seam)
    Γ.isLocalDiffeomorph_seam Γ.inl_collar₁ Γ.inr_collar₂
  have hmem₁ : ∀ p, j₁ p ∈ H.image ↔ p ∈ M₁.graph.image := fun p =>
    himg ▸ apply_left_mem_iff hi₁ hi₂ hn hface
  have hmem₂ : ∀ q, j₂ q ∈ H.image ↔ q ∈ M₂.graph.image := fun q =>
    himg ▸ apply_right_mem_iff hi₁ hi₂ hn hface
  -- the class
  have hs : B.inFace '' range S.basePoint ∪ B.outFace '' range U.basePoint ∪
      j₁ '' (M₁.bordism.outFace '' range T.basePoint) =
        j₁ '' M₁.basePoints ∪ j₂ '' M₂.basePoints := by
    simp only [basePoints, image_union, image_image, hface]
    show (fun a => j₁ (M₁.bordism.inFace a)) '' _ ∪ (fun a => j₂ (M₂.bordism.outFace a)) '' _ ∪ _ =
      _
    ext w
    simp only [mem_union]
    tauto
  obtain ⟨f₁, hf₁s, f₂, hf₂s, hf₁, hf₂, c, hc₁, hc₂⟩ :=
    M₁.exists_class_of_halves M₂ hj₁.continuous hi₁ hj₂.continuous hi₂ hu hn hface himg hs
  have hsub : MapsTo (ContinuousMap.id ↥H.imageᶜ)
      (Subtype.val ⁻¹' (B.inFace '' range S.basePoint ∪ B.outFace '' range U.basePoint))
      (Subtype.val ⁻¹' (B.inFace '' range S.basePoint ∪ B.outFace '' range U.basePoint ∪
        j₁ '' (M₁.bordism.outFace '' range T.basePoint))) := fun _ h => Or.inl h
  set cl := RelativeCohomologyOne.map (ContinuousMap.id ↥H.imageᶜ) hsub c
  have hω : ∀ γ : C(Circle, ↥H.imageᶜ),
      RelativeCohomologyOne.toHomologyHom cl (loopHomologyClass γ) =
        RelativeCohomologyOne.toHomologyHom c (loopHomologyClass γ) := fun γ => by
    rw [RelativeCohomologyOne.toHomologyHom_map, singularHomologyMap_loopHomologyClass]
    rfl
  have hω₁ : ∀ γ : C(Circle, M₁.Complement),
      RelativeCohomologyOne.toHomologyHom cl (loopHomologyClass (f₁.comp γ)) =
        RelativeCohomologyOne.toHomologyHom M₁.omega (loopHomologyClass γ) := fun γ => by
    rw [hω, ← hc₁, RelativeCohomologyOne.toHomologyHom_map, singularHomologyMap_loopHomologyClass]
  have hω₂ : ∀ γ : C(Circle, M₂.Complement),
      RelativeCohomologyOne.toHomologyHom cl (loopHomologyClass (f₂.comp γ)) =
        RelativeCohomologyOne.toHomologyHom M₂.omega (loopHomologyClass γ) := fun γ => by
    rw [hω, ← hc₂, RelativeCohomologyOne.toHomologyHom_map, singularHomologyMap_loopHomologyClass]
  have hcl₁ : IsClosed (range j₁) := (isCompact_range hj₁.continuous).isClosed
  have hcl₂ : IsClosed (range j₂) := (isCompact_range hj₂.continuous).isClosed
  have hjC₁ : (range j₂)ᶜ ⊆ range j₁ := fun w hw => (hu.ge (mem_univ w)).resolve_right hw
  have hjC₂ : (range j₁)ᶜ ⊆ range j₂ := fun w hw => (hu.ge (mem_univ w)).resolve_left hw
  have haway₁ : ∀ p, j₁ p ∉ range j₂ →
      IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ j₁ p :=
    fun p hp => Γ.isLocalDiffeomorphAt_inl fun ⟨y, hy⟩ => hp ⟨M₂.bordism.inFace y, by
      rw [← hy]; exact (hface y).symm⟩
  have haway₂ : ∀ q, j₂ q ∉ range j₁ →
      IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ j₂ q :=
    fun q hq => Γ.isLocalDiffeomorphAt_inr fun ⟨y, hy⟩ => hq ⟨M₁.bordism.outFace y, by
      rw [← hy]; exact hface y⟩
  let M : DecoratedCobordism S U :=
    { toWeightedBordism := M₁.toWeightedBordism.comp M₂.toWeightedBordism
      graph := H
      endEquiv := eq
      isMarkedEnd := fun i b e h => hend i b e h
      image_inter_boundary := by
        show H.image ∩ (collarModel 2).boundary B.carrier =
          B.inFace '' S.points ∪ B.outFace '' U.points
        rw [B.boundary_eq]
        refine Subset.antisymm ?_ ?_
        · rintro w ⟨hw, ⟨⟨a, t⟩, ht, rfl⟩ | ⟨⟨a, t⟩, ht, rfl⟩⟩ <;> cases ht
          · exact Or.inl ⟨a, by_contra fun ha =>
              M₁.inFace_notMem_image ha ((hmem₁ _).1 hw), rfl⟩
          · exact Or.inr ⟨a, by_contra fun ha =>
              M₂.outFace_notMem_image ha ((hmem₂ _).1 hw), rfl⟩
        · rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
          · exact ⟨(hmem₁ _).2 (M₁.image_inter_boundary.ge (Or.inl ⟨a, ha, rfl⟩)).1,
              Or.inl ⟨(a, 0), rfl, rfl⟩⟩
          · exact ⟨(hmem₂ _).2 (M₂.image_inter_boundary.ge (Or.inr ⟨a, ha, rfl⟩)).1,
              Or.inr ⟨(a, 0), rfl, rfl⟩⟩
      omega := cl
      omega_inFace := fun g h hg => map_inFace_of_halves hf₁ hc₁ hsub g h hg
      omega_outFace := fun g h hg => map_outFace_of_halves hf₂ hc₂ hsub g h hg
      omega_meridian := fun e γ hγ => by
        obtain ⟨φ, hφ, hinj, hor, haxis, ⟨u, hus, huc, hua⟩, hw⟩ := hγ
        -- a height at which the axis is off the seam
        have hfin : {z : ℝ | φ !₂[0, 0, z] ∈ range j₁ ∩ range j₂}.Finite := by
          refine Finite.subset (((finite_range fun i => (T.point i).proj).image
            fun y => j₁ (M₁.bordism.outFace y)).preimage (f := fun z : ℝ => φ !₂[0, 0, z])
              fun a _ b _ hab => by simpa using congrArg (fun x => x 2) (hinj hab))
            fun z hz => ?_
          obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hn.subset hz
          refine ⟨y, by_contra fun hyp => M₁.outFace_notMem_image hyp ((hmem₁ _).1 ?_), hy⟩
          exact (congrArg (· ∈ H.image) hy).mpr ((haxis _).2 (by simp))
        obtain ⟨z₀, hz₀⟩ := hfin.infinite_compl.nonempty
        by_cases hz : φ !₂[0, 0, z₀] ∈ range j₂
        · exact M₂.weightDegree_of_half hcl₁ hi₂ hjC₂ haway₂ ho₂ hf₂ hmem₂
            (subset_union_right.trans hcpn.superset)
            (fun q hq hqC => (hstr.subset hq).resolve_left (by
              rintro ⟨_, _, _, _, hq'⟩
              exact hqC ⟨_, (congrArg (fun q => q.2.1.proj) hq').symm⟩))
            hω₂ hφ hinj hor haxis hus huc hua (fun h => hz₀ ⟨h, hz⟩) hw
        · exact M₁.weightDegree_of_half hcl₂ hi₁ hjC₁ haway₁ ho₁ hf₁ hmem₁
            (subset_union_left.trans hcpn.superset)
            (fun q hq hqC => (hstr.subset hq).resolve_right (by
              rintro ⟨_, _, _, _, hq'⟩
              exact hqC ⟨_, (congrArg (fun q => q.2.1.proj) hq').symm⟩))
            hω₁ hφ hinj hor haxis hus huc hua hz hw
      admissible := fun x hx => by
        by_cases h : ∃ p, j₁ p ∈ connectedComponent x
        · obtain ⟨p, hp⟩ := h
          refine M₁.admissible_of_half hj₁.continuous hf₁ (subset_union_left.trans hstr.superset)
            hω₁ hp
            (disjoint_left.2 fun q hq ⟨a, ha⟩ => disjoint_left.1 hx
              (connectedComponent_eq hp ▸ hj₁.continuous.image_connectedComponent_subset p
                ⟨q, hq, rfl⟩) ⟨a, congrArg j₁ ha⟩)
        · obtain ⟨q, hq⟩ : ∃ q, j₂ q = x := (hu.ge (mem_univ x)).resolve_left
            fun ⟨p, hp⟩ => h ⟨p, hp.symm ▸ mem_connectedComponent⟩
          refine M₂.admissible_of_half (p := q) hj₂.continuous hf₂
            (subset_union_right.trans hstr.superset)
            hω₂ (hq.symm ▸ mem_connectedComponent) (disjoint_left.2 fun q' hq' ⟨y, hy⟩ => h
              ⟨M₁.bordism.outFace y, ?_⟩)
          rw [hface, ← hq]
          exact hj₂.continuous.image_connectedComponent_subset q ⟨q', hq', congrArg j₂ hy.symm⟩ }
  exact ⟨M, Diffeomorph.refl (collarModel 2) M.Carrier ∞,
    { isOrientationPreserving := isOrientationPreserving_id _
      inCollar := fun _ => rfl
      outCollar := fun _ => rfl
      weight := rfl
      image := himg
      coupons := hcpn
      strands := hstr
      exists_class := ⟨c, ⟨f₁, hf₁s, hf₁, hc₁⟩, ⟨f₂, hf₂s, hf₂, hc₂⟩, rfl⟩ }⟩

/-- Cobordisms with adapted collars of their common surface have a gluing. -/
theorem exists_isGluing (h₁ : M₁.HasAdaptedCollar) (h₂ : M₂.HasAdaptedInCollar) :
    ∃ M, IsGluing M₁ M₂ M :=
  have ⟨M, _, hM⟩ := exists_isCollarGluing M₁ M₂ h₁ h₂
  ⟨M, hM.isGluing⟩

/-- Composable decorated cobordisms have a composite. -/
theorem exists_isComposite : ∃ C, IsComposite M₁ M₂ C := by
  obtain ⟨N₁, hN₁, h₁, -⟩ := exists_adaptedCollars M₁
  obtain ⟨N₂, hN₂, -, h₂⟩ := exists_adaptedCollars M₂
  obtain ⟨C, hC⟩ := exists_isGluing N₁ N₂ h₁ h₂
  exact ⟨C, N₁, N₂, C, hN₁, hN₂, isDiffeomorphic_refl C, hC⟩

end Canon.DecoratedCobordism

end
