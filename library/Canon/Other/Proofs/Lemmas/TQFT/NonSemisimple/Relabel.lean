import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RightUnit

/-!
# Reparametrising the outgoing surface of a decorated cobordism

A diffeomorphism of decorated surfaces that carries the decorations of one to those of the other
turns a cobordism into the first into one into the second, compatibly with diffeomorphisms and
composites. An identity turns into the mapping cylinder of the diffeomorphism.

## Main definitions

* `Canon.DecoratedSurface.Relabelling`, `Canon.DecoratedCobordism.relabel`.

## Main results

* `Canon.DecoratedCobordism.IsComposite.relabel`, `Canon.DecoratedCobordism.IsIdentity.relabel`;
* `Canon.DecoratedCobordism.isComposite_relabel_identityCylinder`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

namespace DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo]

/-- A diffeomorphism of decorated surfaces that carries the decorations of `S` to those of `T`;
the points may be numbered differently. -/
structure Relabelling (S T : DecoratedSurface r) where
  /-- The diffeomorphism. -/
  toDiffeomorph : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier
  preserves : IsOrientationPreserving S.surface.orientation T.surface.orientation toDiffeomorph
  /-- The correspondence of the points. -/
  pointEquiv : Fin S.numPoints ≃ Fin T.numPoints
  range_basePoint : toDiffeomorph '' range S.basePoint = range T.basePoint
  point_eq : ∀ p, T.point (pointEquiv p) =
    ⟨toDiffeomorph (S.point p).proj,
      differential (𝓡 2) (𝓡 2) toDiffeomorph (S.point p).proj (S.point p).2⟩
  sign_eq : ∀ p, T.sign (pointEquiv p) = S.sign p
  colour_eq : ∀ p, T.colour (pointEquiv p) = S.colour p
  omega_eq : ∀ (g : C(T.Punctured, S.Punctured)) (h : MapsTo g T.baseSet S.baseSet),
    (∀ y, (g y : S.surface.carrier) = toDiffeomorph.symm y) →
      RelativeCohomologyOne.map g h S.omega = T.omega
  lagrangian_eq : T.lagrangian = S.lagrangian.comap
    (RealFirstCohomology.map ⟨toDiffeomorph, toDiffeomorph.continuous⟩)

namespace Relabelling

variable {S T : DecoratedSurface r} (L : Relabelling S T)

lemma image_points : L.toDiffeomorph '' S.points = T.points := by
  ext y
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨L.pointEquiv p, congrArg Bundle.TotalSpace.proj (L.point_eq p)⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨p, rfl⟩ := L.pointEquiv.surjective q
    exact ⟨_, ⟨p, rfl⟩, (congrArg Bundle.TotalSpace.proj (L.point_eq p)).symm⟩

/-- The inverse diffeomorphism off the points. -/
def punctured : C(T.Punctured, S.Punctured) :=
  ⟨fun y ↦ ⟨L.toDiffeomorph.symm y, fun h ↦ y.2 (L.image_points.subset
      ⟨_, h, L.toDiffeomorph.apply_symm_apply y.1⟩)⟩,
    (L.toDiffeomorph.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩

lemma mapsTo_punctured : MapsTo L.punctured T.baseSet S.baseSet := fun y hy ↦ by
  obtain ⟨x, hx, e⟩ := L.range_basePoint.superset hy
  show L.toDiffeomorph.symm y.1 ∈ range S.basePoint
  rwa [← e, L.toDiffeomorph.symm_apply_apply]

end Relabelling

end DecoratedSurface

namespace RelativeCohomologyOne

/-- A compatibility of relative classes persists after the relative sets are changed by
identities. -/
lemma map_map_id {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Type}
    [AddCommGroup A] {s s' : Set X} {t t' : Set Y} {φ : C(X, Y)} {hφ : MapsTo φ s t}
    {c : RelativeCohomologyOne X A s} {d : RelativeCohomologyOne Y A t} (e : map φ hφ d = c)
    (hφ' : MapsTo φ s' t') (ht : MapsTo (ContinuousMap.id Y) t' t)
    (hs : MapsTo (ContinuousMap.id X) s' s) :
    map φ hφ' (map (ContinuousMap.id Y) ht d) = map (ContinuousMap.id X) hs c := by
  subst e
  rw [map_map, map_map]
  rfl

end RelativeCohomologyOne

namespace DecoratedCobordism

open DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {R S T : DecoratedSurface r}

lemma image_outFace_postcomp (W : Bordism R.surface S.surface) (L : Relabelling S T)
    (s : Set S.surface.carrier) :
    (W.postcomp L.toDiffeomorph L.preserves).outFace '' (L.toDiffeomorph '' s) =
      W.outFace '' s :=
  (image_image _ _ _).trans (image_congr fun x _ ↦
    congrArg W.outFace (L.toDiffeomorph.symm_apply_apply x))

lemma postcomp_basePoints (W : Bordism R.surface S.surface) (L : Relabelling S T) :
    (W.postcomp L.toDiffeomorph L.preserves).inFace '' range R.basePoint ∪
        (W.postcomp L.toDiffeomorph L.preserves).outFace '' range T.basePoint =
      W.inFace '' range R.basePoint ∪ W.outFace '' range S.basePoint :=
  congrArg₂ (· ∪ ·) rfl
    ((congrArg _ L.range_basePoint.symm).trans (image_outFace_postcomp W L _))

lemma pullLagrangian_postcomp (W : Bordism R.surface S.surface) (L : Relabelling S T) :
    (W.postcomp L.toDiffeomorph L.preserves).pullLagrangian T.lagrangian =
      W.pullLagrangian S.lagrangian := by
  unfold Bordism.pullLagrangian
  congr 1
  rw [L.lagrangian_eq, ← Submodule.comap_comp]
  congr 1
  refine LinearMap.ext fun u ↦ AddMonoidHom.ext fun a ↦ ?_
  show u (singularHomologyMap 1 _ (singularHomologyMap 1 _ a)) = u (singularHomologyMap 1 _ a)
  rw [← singularHomologyMap_comp]
  refine congrArg u ?_
  exact congrArg (singularHomologyMap 1 · a) (ContinuousMap.ext fun x ↦
    congrArg (fun y ↦ W.outCollar (y, 0)) (L.toDiffeomorph.symm_apply_apply x))

/-- A decorated cobordism with its outgoing surface reparametrised. -/
def relabel (M : DecoratedCobordism R S) (L : Relabelling S T) : DecoratedCobordism R T where
  bordism := M.bordism.postcomp L.toDiffeomorph L.preserves
  weight := M.weight
  graph := M.graph
  endEquiv := M.endEquiv.trans (Equiv.sumCongr (Equiv.refl _) L.pointEquiv)
  isMarkedEnd i b e h := by
    have h0 := M.isMarkedEnd i b e h
    rw [Equiv.trans_apply]
    revert h0
    rcases M.endEquiv e with p | p
    · exact id
    rintro ⟨⟨hc, hp, hv, a, ha, he⟩, hs⟩
    show IsMarkedEnd _ _ (T.point (L.pointEquiv p)) (T.sign _) (T.colour _) i b ∧ _
    rw [L.sign_eq, L.colour_eq, L.point_eq]
    refine ⟨⟨hc, hp.trans (congrArg M.bordism.outFace
      (L.toDiffeomorph.symm_apply_apply _).symm), ?_, a, ha, he.trans ?_⟩, hs⟩
    · rintro ⟨u, hu⟩
      refine hv ⟨differential (𝓡 2) (𝓡 2) L.toDiffeomorph.symm
        (L.toDiffeomorph (S.point p).proj) u, Eq.trans ?_ hu⟩
      have h := mfderiv_comp (L.toDiffeomorph (S.point p).proj)
        ((M.bordism.contMDiff_outFace.mdifferentiable (by simp)) _)
        ((L.toDiffeomorph.symm.mdifferentiable (by simp)) _)
      rw [L.toDiffeomorph.symm_apply_apply] at h
      exact (DFunLike.congr_fun h u).symm
    · have h := mfderiv_comp (S.point p).proj
        ((((M.bordism.postcomp L.toDiffeomorph L.preserves).contMDiff_outFace).mdifferentiable
          (by simp)) _) ((L.toDiffeomorph.mdifferentiable (by simp)) _)
      rw [show (M.bordism.postcomp L.toDiffeomorph L.preserves).outFace ∘ L.toDiffeomorph =
        M.bordism.outFace from funext fun x ↦
          congrArg M.bordism.outFace (L.toDiffeomorph.symm_apply_apply x)] at h
      refine congrArg (a • ·) ((DFunLike.congr_fun h _).trans ?_)
      exact congrArg (fun v ↦ differential (𝓡 2) (collarModel 2) _ _ v)
        (map_smul (differential (𝓡 2) (𝓡 2) L.toDiffeomorph (S.point p).proj) _ _)
  image_inter_boundary := M.image_inter_boundary.trans (congrArg₂ (· ∪ ·) rfl
    ((image_outFace_postcomp M.bordism L _).symm.trans (congrArg _ L.image_points)))
  omega := RelativeCohomologyOne.map (ContinuousMap.id ↥M.graph.imageᶜ)
    (fun _ h ↦ (postcomp_basePoints M.bordism L).subset h) M.omega
  omega_inFace f h hf := (RelativeCohomologyOne.map_map _ _ _ _ _).trans
    (M.omega_inFace f (fun _ hx ↦ (postcomp_basePoints M.bordism L).subset (h hx)) hf)
  omega_outFace f h hf := by
    refine Eq.trans ?_ (L.omega_eq L.punctured L.mapsTo_punctured fun _ ↦ rfl)
    rw [← M.map_outPunctured_omega]
    refine (RelativeCohomologyOne.map_map _ _ _ _ _).trans
      (Eq.trans ?_ (RelativeCohomologyOne.map_map _ _ _ _ _).symm)
    exact RelativeCohomologyOne.map_congr (ContinuousMap.ext fun y ↦ Subtype.ext (hf y)) _ _ _
  omega_meridian e γ hγ := by
    refine (congrArg (UnrolledWeightModule.weightDegree · (M.graph.strandColour e)) ?_).mpr
      (M.omega_meridian e γ hγ)
    exact (RelativeCohomologyOne.toHomologyHom_map _ _ _ _).trans
      (congrArg _ (singularHomologyMap_id _))
  admissible x hx := (M.admissible x hx).imp id fun ⟨γ, hγ, hn⟩ ↦ ⟨γ, hγ, fun m hm ↦ hn m
    (((RelativeCohomologyOne.toHomologyHom_map _ _ _ _).trans
      (congrArg _ (singularHomologyMap_id _))).symm.trans hm)⟩

variable {U : DecoratedSurface r}

theorem IsDiffeomorphic.relabel {M N : DecoratedCobordism R S} (h : M.IsDiffeomorphic N)
    (L : Relabelling S T) : (M.relabel L).IsDiffeomorphic (N.relabel L) := by
  obtain ⟨hw, φ, hφ, hin, hout, hg, f, hf, hfv, hm⟩ := h
  refine ⟨hw, φ, hφ, hin, fun y ↦ hout _, hg, f, fun p hp ↦
    (postcomp_basePoints N.bordism L).superset
      (hf ((postcomp_basePoints M.bordism L).subset hp)), hfv, ?_⟩
  exact RelativeCohomologyOne.map_map_id hm _ _ _

theorem IsGluing.relabel {M₁ : DecoratedCobordism R S} {M₂ : DecoratedCobordism S U}
    {M : DecoratedCobordism R U} (h : IsGluing M₁ M₂ M) (L : Relabelling U T) :
    IsGluing M₁ (M₂.relabel L) (M.relabel L) := by
  obtain ⟨hw, j₁, j₂, h₁, h₂, hu, hi, hmid, hin, hout, himg, hcp, hst, c, ⟨f₁, k₁, e₁, c₁⟩,
    ⟨f₂, k₂, e₂, c₂⟩, cM⟩ := h
  refine ⟨?_, j₁, j₂, h₁, h₂, hu, hi, hmid, hin, fun z ↦ hout _, himg, hcp, hst,
    RelativeCohomologyOne.map (ContinuousMap.id M.Complement) (fun p hp ↦ hp.imp_left
      fun hb ↦ (postcomp_basePoints M.bordism L).subset hb) c,
    ⟨f₁, fun p hp ↦ (k₁ hp).imp_left fun hb ↦ (postcomp_basePoints M.bordism L).superset hb,
      e₁, ?_⟩,
    ⟨f₂, fun p hp ↦ (k₂ ((postcomp_basePoints M₂.bordism L).subset hp)).imp_left fun hb ↦
      (postcomp_basePoints M.bordism L).superset hb, e₂, ?_⟩, ?_⟩
  · show M.weight = _
    rw [hw]
    exact congrArg (fun l ↦ M₁.weight + M₂.weight - maslovIndex S.surface.cupForm
      (M₁.bordism.pushLagrangian R.lagrangian) S.lagrangian l)
      (pullLagrangian_postcomp M₂.bordism L).symm
  · exact (RelativeCohomologyOne.map_map _ _ _ _ _).trans c₁
  · exact RelativeCohomologyOne.map_map_id c₂ _ _ _
  · exact RelativeCohomologyOne.map_map_id cM _ _ _

/-- A composite with the second factor reparametrised. -/
theorem IsComposite.relabel {M₁ : DecoratedCobordism R S} {M₂ : DecoratedCobordism S U}
    {M : DecoratedCobordism R U} (h : IsComposite M₁ M₂ M) (L : Relabelling U T) :
    IsComposite M₁ (M₂.relabel L) (M.relabel L) := by
  obtain ⟨N₁, N₂, N, h₁, h₂, hN, hg⟩ := h
  exact ⟨N₁, N₂.relabel L, N.relabel L, h₁, h₂.relabel L, hN.relabel L, hg.relabel L⟩

/-- An identity with its outgoing surface reparametrised is a mapping cylinder. -/
theorem IsIdentity.relabel {I : DecoratedCobordism S S} (hI : I.IsIdentity)
    (L : Relabelling S T) : (I.relabel L).IsMappingCylinder L.toDiffeomorph L.preserves := by
  obtain ⟨-, ψ, ⟨hw, hl, hc, hψ, hin, hout, himg, hband⟩, π, hπ, hπv, hom⟩ := hI
  refine ⟨⟨L.image_points, fun p ↦ ⟨L.pointEquiv p, ?_, L.sign_eq p, L.colour_eq p, 1, one_pos, ?_⟩,
    L.range_basePoint, L.omega_eq⟩, ψ,
    ⟨hw, hl, hc, hψ, hin, fun y ↦ hout (L.toDiffeomorph.symm y), himg, hband⟩, π,
    fun p hp ↦ hπ ((postcomp_basePoints I.bordism L).subset hp), hπv, ?_⟩
  · rw [L.point_eq]
  · rw [one_smul, L.point_eq]
  exact (congrArg (RelativeCohomologyOne.map (ContinuousMap.id I.Complement)
    fun _ h ↦ (postcomp_basePoints I.bordism L).subset h) hom).trans
      (RelativeCohomologyOne.map_map _ _ _ _ _)

/-- A reparametrised cobordism is its composite with the mapping cylinder. -/
theorem isComposite_relabel_identityCylinder (W : DecoratedCobordism R S) (L : Relabelling S T) :
    IsComposite W (S.identityCylinder.relabel L) (W.relabel L) :=
  (isComposite_identityCylinder W).relabel L

end DecoratedCobordism

end Canon

end
