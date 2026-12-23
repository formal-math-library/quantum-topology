import Canon.Published5.StatedSkeinMap
import Canon.Lemmas.FurtherTheory.CornerGeneration.Bigon
import Canon.Lemmas.Published5.StatedSkeinMap.EdgeOrder
import Canon.Lemmas.QuantumTrace.BadArc.CornerInverse
import Canon.Lemmas.QuantumTrace.ModelTriangle
import Canon.Lemmas.Skein.BigonPunctured
import Canon.Lemmas.Skein.DiagramClass.BoundaryLine
import Canon.Lemmas.Skein.F9
import Canon.Lemmas.Skein.HalfPlaneJacobian
import Canon.Lemmas.Skein.PuncturedInversion
import Canon.Lemmas.Skein.PuncturedStateSum
import Canon.Lemmas.Skein.ReturnArcValue
import Canon.Lemmas.Skein.StatedEndWeight

namespace Published5.StatedSkeinMapSanity

open Skein Set
open scoped Manifold ContDiff

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [SecondCountableTopology S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S'] [T2Space S'] [SecondCountableTopology S']
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) S'} {f : S → S'}
  (R : Type*) [CommRing R] (r : Rˣ)

/-- The induced map is the only linear map that sends the class of every stated tangle to the class
of its image. -/
theorem eq_statedSkeinMap (h : IsEdgeEmbedding o o' f)
    (F : StatedSkein o R r →ₗ[R] StatedSkein o' R r)
    (hF : ∀ T T', IsOrderedImage o' f T T' →
      F (StatedSkein.mk o R r T) = StatedSkein.mk o' R r T') :
    F = statedSkeinMap h R r :=
  (existsUnique_linearMap h R r).unique hF fun _ _ hT => statedSkeinMap_mk h R r hT

/-- If different boundary edges of `S` go to different boundary edges of `S'`, then the induced map
sends the class of a stated tangle to the class of its image under `(x, t) ↦ (f x, t)`. -/
theorem statedSkeinMap_mk_mapEmbedding (h : IsEdgeEmbedding o o' f)
    (h' : IsMarkedEmbedding o o' ((𝓡∂ 2).boundary S) ((𝓡∂ 2).boundary S') f)
    (T : StatedSurfaceTangle (𝓡∂ 2) S) :
    statedSkeinMap h R r (StatedSkein.mk o R r T) = StatedSkein.mk o' R r (T.mapEmbedding h') :=
  statedSkeinMap_mk h R r (isOrderedImage_mapEmbedding h' T)

/-- **The induced map is a homomorphism of algebras if every boundary edge of `S'` contains the
image of at most one boundary edge of `S`.** -/
theorem exists_algHom_of_separated (h : IsEdgeEmbedding o o' f)
    (hsep : ∀ x ∈ (𝓡∂ 2).boundary S, ∀ y ∈ (𝓡∂ 2).boundary S,
      connectedComponentIn ((𝓡∂ 2).boundary S') (f x) =
        connectedComponentIn ((𝓡∂ 2).boundary S') (f y) →
      connectedComponentIn ((𝓡∂ 2).boundary S) x = connectedComponentIn ((𝓡∂ 2).boundary S) y) :
    ∃ F : StatedSkein o R r →ₐ[R] StatedSkein o' R r, ∀ x, F x = statedSkeinMap h R r x := by
  have h' : IsMarkedEmbedding o o' ((𝓡∂ 2).boundary S) ((𝓡∂ 2).boundary S') f :=
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.1, hsep⟩
  have hF := statedSkeinMap_mk_mapEmbedding R r h h'
  refine ⟨AlgHom.ofLinearMap (statedSkeinMap h R r) ((hF _).trans (congrArg
    (StatedSkein.mk o' R r) (StatedTangle.mapEmbedding_empty h'))) fun x y => ?_, fun _ => rfl⟩
  induction x using StatedSkein.induction_on with
  | hmk T₁ =>
    induction y using StatedSkein.induction_on with
    | hmk T₂ => simp only [StatedSkein.mk_mul_mk, hF, StatedTangle.mapEmbedding_stack]
    | hzero => simp
    | hadd y₁ y₂ h₁ h₂ => rw [mul_add, map_add, map_add, mul_add, h₁, h₂]
    | hsmul c y hy => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hy]
  | hzero => simp
  | hadd x₁ x₂ h₁ h₂ => rw [add_mul, map_add, map_add, add_mul, h₁, h₂]
  | hsmul c x hx => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hx]

/-- The induced map sends the unit, the class of the empty tangle, to the unit. -/
theorem statedSkeinMap_one (h : IsEdgeEmbedding o o' f) : statedSkeinMap h R r 1 = 1 :=
  statedSkeinMap_mk h R r ⟨Prod.snd, contMDiff_snd, fun _ _ => by simp, (image_empty _).symm,
    fun _ => (image_empty _).symm, fun _ hp => hp.elim⟩

/-- The identity of a surface induces the identity of its stated skein algebra. -/
theorem statedSkeinMap_id (o : Manifold.Orientation (𝓡∂ 2) S) :
    ∃ h : IsEdgeEmbedding o o id, statedSkeinMap h R r = LinearMap.id := by
  have h : IsMarkedEmbedding o o ((𝓡∂ 2).boundary S) ((𝓡∂ 2).boundary S) id :=
    ⟨contMDiff_id, Function.injective_id, fun x => Manifold.Orientation.preservesAt_id _ x,
      fun _ hx => hx, fun _ hx => hx, fun _ _ _ _ e => e⟩
  have hE : IsEdgeEmbedding o o id :=
    ⟨h.contMDiff, h.injective, h.preserves, h.boundary, fun _ _ _ _ _ e => e⟩
  refine ⟨hE, StatedSkein.linearMap_ext o R r fun T => ?_⟩
  rw [statedSkeinMap_mk_mapEmbedding R r hE h]
  refine congrArg (StatedSkein.mk o R r) (Subtype.ext (Prod.ext ?_ (funext fun l => ?_)))
  · exact image_id _
  · exact image_id _

/-- **An orientation-preserving diffeomorphism induces an isomorphism of stated skein algebras.**
The inverse diffeomorphism induces the inverse map. -/
theorem exists_algEquiv_of_diffeomorph (φ : Diffeomorph (𝓡∂ 2) (𝓡∂ 2) S S' ∞)
    (hφ : o.Preserves o' φ) (hφ' : o'.Preserves o φ.symm) :
    ∃ (h : IsEdgeEmbedding o o' φ) (h' : IsEdgeEmbedding o' o φ.symm)
      (e : StatedSkein o R r ≃ₐ[R] StatedSkein o' R r),
      (∀ x, e x = statedSkeinMap h R r x) ∧ ∀ y, e.symm y = statedSkeinMap h' R r y := by
  have h : IsMarkedEmbedding o o' ((𝓡∂ 2).boundary S) ((𝓡∂ 2).boundary S') φ :=
    .of_inverse φ.symm_apply_apply φ.apply_symm_apply φ.contMDiff φ.symm.contMDiff hφ hφ'
  have h' : IsMarkedEmbedding o' o ((𝓡∂ 2).boundary S') ((𝓡∂ 2).boundary S) φ.symm :=
    .of_inverse φ.apply_symm_apply φ.symm_apply_apply φ.symm.contMDiff φ.contMDiff hφ' hφ
  obtain ⟨e, he, he'⟩ := StatedSkein.exists_algEquiv_mapEmbedding h h' φ.symm_apply_apply
    φ.apply_symm_apply R r
  have hE : IsEdgeEmbedding o o' φ :=
    ⟨h.contMDiff, h.injective, h.preserves, h.boundary, fun x hx y hy _ => h.component x hx y hy⟩
  have hE' : IsEdgeEmbedding o' o φ.symm :=
    ⟨h'.contMDiff, h'.injective, h'.preserves, h'.boundary,
      fun x hx y hy _ => h'.component x hx y hy⟩
  refine ⟨hE, hE', e, fun x => ?_, fun y => ?_⟩
  · refine DFunLike.congr_fun (f := e.toLinearMap) (StatedSkein.linearMap_ext o R r fun T => ?_) x
    exact (he T).trans (statedSkeinMap_mk_mapEmbedding R r hE h T).symm
  · refine DFunLike.congr_fun (f := e.symm.toLinearMap)
      (StatedSkein.linearMap_ext o' R r fun T => ?_) y
    exact (he' T).trans (statedSkeinMap_mk_mapEmbedding R r hE' h' T).symm

/-- **The class of a tangle in the positive order goes to the class of its image, which is in the
positive order**, for punctured bordered surfaces: if on every boundary edge of `S` the ends of `T`
are the higher the later they come, then so are the ends of its image on every boundary edge of
`S'`. -/
theorem isPositivelyOrdered_and_statedSkeinMap_mk (hS : Surface.IsPuncturedBordered o)
    (hS' : Surface.IsPuncturedBordered o') (h : IsEdgeEmbedding o o' f)
    {T : StatedSurfaceTangle (𝓡∂ 2) S} {T' : StatedSurfaceTangle (𝓡∂ 2) S'}
    (hT : IsOrderedImage o' f T T') (hpos : T.IsPositivelyOrdered o) :
    T'.IsPositivelyOrdered o' ∧
      statedSkeinMap h R r (StatedSkein.mk o R r T) = StatedSkein.mk o' R r T' := by
  refine ⟨?_, statedSkeinMap_mk h R r hT⟩
  obtain ⟨φ, -, -, hB, -, hle⟩ := hT
  intro p' hp' q' hq' hpq
  rw [hB] at hp' hq'
  obtain ⟨p, hp, rfl⟩ := hp'
  obtain ⟨q, hq, rfl⟩ := hq'
  have hf := h.isMarkedEmbedding
  have hcomp := mem_connectedComponentIn_of_precedes hpq
  have hpb : p.1 ∈ (𝓡∂ 2).boundary S := hf.mem_boundary_iff.1 hcomp.1
  have hqb : q.1 ∈ (𝓡∂ 2).boundary S :=
    hf.mem_boundary_iff.1 (connectedComponentIn_subset _ _ hcomp.2)
  by_cases e : connectedComponentIn ((𝓡∂ 2).boundary S) p.1 =
      connectedComponentIn ((𝓡∂ 2).boundary S) q.1
  · exact (hle p hp q hq hpb hqb).1 e (hpos p hp q hq (precedes_of_precedes_map hf hpb
      (not_isCompact_boundaryEdge hS hpb) (not_isCompact_boundaryEdge hS' hcomp.1)
      (e ▸ mem_connectedComponentIn hqb) hpq))
  · exact (hle p hp q hq hpb hqb).2 e hpq

/-- **The description by diagrams in the positive order.**  Let `S` be a punctured bordered surface,
let `T` be a stated tangle of `S` in the positive order, and let `T'` be a stated tangle of `S'` in
the positive order over the image of its diagram: the image of `T` under
`(x, t) ↦ (f x, φ (x, t))` for a smooth function `φ` that increases in the height.  Then the induced
map sends the class of `T` to the class of `T'`. -/
theorem statedSkeinMap_of_isPositivelyOrdered (hS : Surface.IsPuncturedBordered o)
    (h : IsEdgeEmbedding o o' f) {T : StatedSurfaceTangle (𝓡∂ 2) S}
    {T' : StatedSurfaceTangle (𝓡∂ 2) S'}
    (hT : T.IsPositivelyOrdered o) (hT' : T'.IsPositivelyOrdered o') {φ : S × ℝ → ℝ}
    (hφ : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ φ)
    (hd : ∀ x t, 0 < deriv (fun s => φ (x, s)) t)
    (hB : T'.1.1 = (fun p => (f p.1, φ p)) '' T.1.1)
    (he : ∀ l, T'.1.2 l = (fun p => (f p.1, φ p)) '' T.1.2 l) :
    statedSkeinMap h R r (StatedSkein.mk o R r T) = StatedSkein.mk o' R r T' := by
  have hmem : ∀ p ∈ T.1.1, (f p.1, φ p) ∈ T'.1.1 := fun p hp => hB ▸ mem_image_of_mem _ hp
  refine statedSkeinMap_mk h R r ⟨φ, hφ, hd, hB, he, fun p hp q hq hpb hqb =>
    ⟨fun e hlt => ?_, fun _ => hT' _ (hmem p hp) _ (hmem q hq)⟩⟩
  by_cases hpq : p.1 = q.1
  · have h1 := strictMono_of_deriv_pos (hd p.1) hlt
    rwa [show (p.1, q.2) = q from Prod.ext hpq rfl] at h1
  · have h1 := (precedes_or_of_mem_edge o hpb (not_isCompact_boundaryEdge hS hpb)
      (e ▸ mem_connectedComponentIn hqb) hpq).resolve_right fun h1 =>
        (hT q hq p hp h1).not_gt hlt
    have h2 : BoundaryPrecedes o' (f p.1) (f q.1) := precedes_map h.isMarkedEmbedding h1
    exact hT' _ (hmem p hp) _ (hmem q hq) h2

/-- For a punctured bordered surface `S'`, whose boundary edges are lines, *every* smooth injective
orientation-preserving map into `S'` that sends boundary points to boundary points induces a map of
stated skein algebras. -/
theorem exists_statedSkeinMap_of_isPuncturedBordered (h' : Surface.IsPuncturedBordered o')
    (hf : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f) (hinj : Function.Injective f) (ho : o.Preserves o' f)
    (hb : ∀ x ∈ (𝓡∂ 2).boundary S, f x ∈ (𝓡∂ 2).boundary S') :
    ∃ h : IsEdgeEmbedding o o' f, statedSkeinMap h R r 1 = 1 :=
  ⟨⟨hf, hinj, ho, hb, fun x hx _ _ hc => absurd hc (not_isCompact_boundaryEdge h' (hb x hx))⟩,
    statedSkeinMap_one R r _⟩

/-- **The induced map does not change under isotopy of the embedding**: the two ends of a smooth
family of embeddings induce the same map. -/
theorem statedSkeinMap_eq_of_isotopy {F : ℝ → S → S'}
    (hF : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun z : ℝ × S => F z.1 z.2)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsEdgeEmbedding o o' (F u)) :
    statedSkeinMap (h 0 (left_mem_Icc.2 zero_le_one)) R r =
      statedSkeinMap (h 1 (right_mem_Icc.2 zero_le_one)) R r := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hm : ∀ u ∈ Icc (0 : ℝ) 1, IsMarkedEmbedding o o' ∅ ∅ (F u) := fun u hu =>
    (h u hu).isMarkedEmbedding
  obtain ⟨φ, hφ⟩ := exists_isHeightFunction o' (hm 0 h0) (h 0 h0).2.2.2.2
  have hφu : ∀ u ∈ Icc (0 : ℝ) 1, IsHeightFunction o' (F u) φ := fun u hu =>
    hφ.of_isotopy hF.continuous hm (h 0 h0).2.2.2.2 hu
  refine StatedSkein.linearMap_ext o R r fun T => ?_
  rw [statedSkeinMap_mk (h 0 h0) R r (isOrderedImage_heightImage (hm 0 h0) (hφu 0 h0) T),
    statedSkeinMap_mk (h 1 h1) R r (isOrderedImage_heightImage (hm 1 h1) (hφu 1 h1) T)]
  refine StatedSkein.mk_eq_of_isotopic ?_
  obtain ⟨n, m, c, a, σ, hc, hB, he⟩ := T.2
  have hT : T.1 = (bandSystemSet c a, bandEnds a σ) := Prod.ext hB he
  have hfst : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.fst : ℝ × ℝ × ℝ → ℝ) :=
    contDiff_fst.contMDiff
  have hsnd : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (Prod.snd : ℝ × ℝ × ℝ → ℝ × ℝ) :=
    contDiff_snd.contMDiff
  have hG : ContMDiff (𝓘(ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ))) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞
      (fun z : ℝ × S × ℝ => heightMap (F z.1) φ z.2) :=
    (hF.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (hφ.1.comp contMDiff_snd)
  exact ⟨n, m, fun u i => heightMap (F u) φ ∘ c i, fun u k => heightMap (F u) φ ∘ a k, σ,
    ⟨fun i => hG.comp (hfst.prodMk ((hc.1.1.1 i).comp hsnd)),
      fun k => hG.comp_contMDiffOn (hfst.contMDiffOn.prodMk
        ((hc.1.2.1 k).comp hsnd.contMDiffOn fun p hp => hp.2))⟩,
    fun u hu => isTangleParam_heightMap (hm u hu) hφ.1 hφ.2.1 hc
      fun _ hp _ hq => eq_of_heightFunction_eq (hφu u hu) hc hp hq,
    image_heightMap_param hT, image_heightMap_param hT⟩

/-- Example: the inclusion of an open part `U` of a punctured bordered surface induces a map; for
instance the inclusion of the surface without some points of its boundary edges, under which several
edges go to one. -/
theorem exists_statedSkeinMap_opens (hS : Surface.IsPuncturedBordered o)
    (U : TopologicalSpace.Opens S) : ∃ h : IsEdgeEmbedding (o.restrictOpens U) o
      (Subtype.val : U → S), statedSkeinMap h R r 1 = 1 :=
  exists_statedSkeinMap_of_isPuncturedBordered R r hS contMDiff_subtype_val Subtype.val_injective
    (o.restrictOpens_preserves U) fun _ hx => hx

/-- The composite of two embeddings induces the composite of the two maps. -/
theorem statedSkeinMap_comp {S'' : Type*} [TopologicalSpace S'']
    [ChartedSpace (EuclideanHalfSpace 2) S''] [IsManifold (𝓡∂ 2) ∞ S''] [T2Space S'']
    [SecondCountableTopology S''] {o'' : Manifold.Orientation (𝓡∂ 2) S''} {g : S' → S''}
    (hg : IsEdgeEmbedding o' o'' g) (hf : IsEdgeEmbedding o o' f)
    (h : IsEdgeEmbedding o o'' (g ∘ f)) :
    statedSkeinMap h R r = statedSkeinMap hg R r ∘ₗ statedSkeinMap hf R r := by
  obtain ⟨φ, hφ⟩ := exists_isHeightFunction o' hf.isMarkedEmbedding hf.2.2.2.2
  obtain ⟨ψ, hψ⟩ := exists_isHeightFunction o'' hg.isMarkedEmbedding hg.2.2.2.2
  refine StatedSkein.linearMap_ext o R r fun T => ?_
  rw [LinearMap.comp_apply,
    statedSkeinMap_mk hf R r (isOrderedImage_heightImage hf.isMarkedEmbedding hφ T),
    statedSkeinMap_mk hg R r (isOrderedImage_heightImage hg.isMarkedEmbedding hψ _)]
  refine statedSkeinMap_mk h R r ⟨fun p => ψ (heightMap f φ p),
    hψ.1.comp (contMDiff_heightMap hf.isMarkedEmbedding hφ), fun x t => ?_, image_image _ _ _,
    fun _ => image_image _ _ _, fun p hp q hq hpb hqb => ?_⟩
  · have h1 := (differentiableAt_of_deriv_ne_zero (hψ.2.1 (f x) (φ (x, t))).ne').hasDerivAt
    have h2 := (differentiableAt_of_deriv_ne_zero (hφ.2.1 x t).ne').hasDerivAt
    rw [show (fun s => ψ (heightMap f φ (x, s))) = (fun s => ψ (f x, s)) ∘ fun s => φ (x, s) from
      rfl, (h1.comp t h2).deriv]
    exact mul_pos (hψ.2.1 _ _) (hφ.2.1 _ _)
  · have hpb' := hf.2.2.2.1 _ hpb
    have hqb' := hf.2.2.2.1 _ hqb
    -- over one edge of the middle surface the second map keeps the order
    have hsame : connectedComponentIn ((𝓡∂ 2).boundary S') (f p.1) =
        connectedComponentIn ((𝓡∂ 2).boundary S') (f q.1) → φ p < φ q →
          ψ (heightMap f φ p) < ψ (heightMap f φ q) := fun e hlt =>
      ((hψ.2.2 _ hpb' _ hqb').1 e (φ p)).trans_lt (hψ.strictMono (f q.1) hlt)
    refine ⟨fun e hlt => hsame ?_ (((hφ.2.2 p.1 hpb q.1 hqb).1 e p.2).trans_lt
      (hφ.strictMono q.1 hlt)), fun hne hpq => ?_⟩
    · exact connectedComponentIn_eq (mem_connectedComponentIn_map hf.isMarkedEmbedding hpb
        (e ▸ mem_connectedComponentIn hqb))
    · by_cases e : connectedComponentIn ((𝓡∂ 2).boundary S') (f p.1) =
          connectedComponentIn ((𝓡∂ 2).boundary S') (f q.1)
      · refine hsame e (((hφ.2.2 p.1 hpb q.1 hqb).2 hne).2 ?_ p.2 q.2)
        refine precedes_of_precedes_map hg.isMarkedEmbedding hpb'
          (fun hc => hne (hf.2.2.2.2 _ hpb _ hqb hc e))
          (fun hc => hne (h.2.2.2.2 _ hpb _ hqb hc ?_)) (e ▸ mem_connectedComponentIn hqb') hpq
        exact connectedComponentIn_eq (mem_connectedComponentIn_of_precedes hpq).2
      · exact ((hψ.2.2 _ hpb' _ hqb').2 e).2 hpq _ _

end General

section Puncture

open PuncturedHalfPlane HalfPlaneBoundary FurtherTheory.CornerGeneration

/-- The half-plane is a Hausdorff space. -/
local instance t2Space_halfPlane : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- The topology of the half-plane has a countable basis. -/
local instance secondCountable_halfPlane : SecondCountableTopology (EuclideanHalfSpace 2) :=
  inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- The half-plane without the origin has two boundary edges, `x₁ < 0` and `0 < x₁`, which go to the
one boundary edge of the half-plane under the inclusion. -/
theorem isEdgeEmbedding_puncturedHalfPlane :
    IsEdgeEmbedding (halfPlaneOrientation.restrictOpens puncturedHalfPlane) halfPlaneOrientation
      (Subtype.val : puncturedHalfPlane → EuclideanHalfSpace 2) :=
  (exists_statedSkeinMap_opens ℤ 1 (isPuncturedBordered_halfPlane _) _).fst

/-- The arc of parabola does not meet the origin. -/
theorem ne_zero_of_parabola {x : EuclideanHalfSpace 2} (h : 4 * x.val 0 = 1 - x.val 1 ^ 2) :
    x ≠ 0 := by
  rintro rfl
  have h' : 4 * (0 : ℝ) = 1 - (0 : ℝ) ^ 2 := h
  norm_num at h'

/-- The points of the arc around the origin. -/
theorem mem_cornerTangle_bands {μ ν : ℤˣ} {p : puncturedHalfPlane × ℝ} :
    p ∈ (cornerTangle μ ν).1.1 ↔
      4 * (p.1 : EuclideanHalfSpace 2).val 0 = 1 - (p.1 : EuclideanHalfSpace 2).val 1 ^ 2 ∧
        |p.2 - (1 + (p.1 : EuclideanHalfSpace 2).val 1) / 2| ≤ 1 / 4 := by
  rw [cornerTangle_bands]
  constructor
  · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
    simp only [Prod.map, coe_incl (ne_zero_of_parabola h1), id]
    exact ⟨h1, h2⟩
  · exact fun h => ⟨((p.1 : EuclideanHalfSpace 2), p.2), h, Prod.ext (incl_coe p.1) rfl⟩

/-- The ends of the arc around the origin. -/
theorem mem_cornerTangle_ends {μ ν l : ℤˣ} {p : puncturedHalfPlane × ℝ} :
    p ∈ (cornerTangle μ ν).1.2 l ↔
      ((p.1 : EuclideanHalfSpace 2).val 0 = 0 ∧ (p.1 : EuclideanHalfSpace 2).val 1 = -1 ∧
          |p.2| ≤ 1 / 4) ∧ μ = l ∨
        ((p.1 : EuclideanHalfSpace 2).val 0 = 0 ∧ (p.1 : EuclideanHalfSpace 2).val 1 = 1 ∧
          |p.2 - 1| ≤ 1 / 4) ∧ ν = l := by
  have key : ∀ {a b : ℝ}, a ≠ 0 → (p ∈ Prod.map incl (id : ℝ → ℝ) ''
      {q : EuclideanHalfSpace 2 × ℝ | q.1.1 0 = 0 ∧ q.1.1 1 = a ∧ |q.2 - b| ≤ 1 / 4} ↔
        (p.1 : EuclideanHalfSpace 2).val 0 = 0 ∧ (p.1 : EuclideanHalfSpace 2).val 1 = a ∧
          |p.2 - b| ≤ 1 / 4) := by
    intro a b ha
    constructor
    · rintro ⟨q, ⟨h1, h2, h3⟩, rfl⟩
      simp only [Prod.map, coe_incl (ne_zero_of_val (x := q.1) (Or.inr (h2.trans_ne ha))), id]
      exact ⟨h1, h2, h3⟩
    · exact fun h => ⟨((p.1 : EuclideanHalfSpace 2), p.2), h, Prod.ext (incl_coe p.1) rfl⟩
  have h1 := key (a := -1) (b := 0) (by norm_num)
  have h2 := key (a := 1) (b := 1) (by norm_num)
  simp only [sub_zero] at h1
  rw [cornerTangle_ends]
  simp only [addEnds, mem_union, mem_empty_iff_false, false_or, mem_ofPred_eq, h1, h2]

/-- **The values of the induced map.**  The half-plane without the origin has two boundary edges,
`x₁ < 0` and `0 < x₁`, which go to one edge under the inclusion into the half-plane.  The induced
map sends the class of the arc around the origin to the class of the trivial arc in the positive
order: the end over `x₁ < 0`, with the state `μ`, is the higher one, although it was the lower one
before. -/
theorem exists_statedSkeinMap_mk_cornerTangle (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ h : IsEdgeEmbedding (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
        halfPlaneOrientation (Subtype.val : puncturedHalfPlane → EuclideanHalfSpace 2),
      ∀ μ ν : ℤˣ, statedSkeinMap h R r (StatedSkein.mk _ R r (cornerTangle μ ν)) =
        StatedSkein.mk halfPlaneOrientation R r (returnTangle μ ν) := by
  refine ⟨isEdgeEmbedding_puncturedHalfPlane, fun μ ν => ?_⟩
  have himg : ∀ (P : EuclideanHalfSpace 2 × ℝ → Prop) (A : Set (puncturedHalfPlane × ℝ)),
      (∀ p, P p → p.1 ≠ 0) → (∀ p : puncturedHalfPlane × ℝ, p ∈ A ↔
        P ((p.1 : EuclideanHalfSpace 2), p.2 + -(p.1 : EuclideanHalfSpace 2).val 1)) →
      {p | P p} = heightMap (Subtype.val : puncturedHalfPlane → EuclideanHalfSpace 2)
        (fun p => p.2 + -(p.1 : EuclideanHalfSpace 2).val 1) '' A := by
    intro P A hP hA
    ext p
    constructor
    · intro hp
      exact ⟨(⟨p.1, (mem_iff _).2 (hP p hp)⟩, p.2 + p.1.val 1), (hA _).2 (by simpa using hp),
        Prod.ext rfl (add_neg_cancel_right _ _)⟩
    · rintro ⟨q, hq, rfl⟩
      exact (hA q).1 hq
  refine statedSkeinMap_mk _ R r ⟨fun p => p.2 + -(p.1 : EuclideanHalfSpace 2).val 1,
    contMDiff_snd.add (contMDiff_neg_val_one.comp (contMDiff_subtype_val.comp contMDiff_fst)),
    fun _ _ => by simp, ?_, fun l => ?_, fun p hp q hq hpb hqb => ?_⟩
  · rw [returnTangle_bands]
    refine himg (fun p => 4 * p.1.1 0 = 1 - p.1.1 1 ^ 2 ∧ |p.2 - (1 - p.1.1 1) / 2| ≤ 1 / 4) _
      (fun p hp => ne_zero_of_parabola hp.1) fun p => ?_
    rw [mem_cornerTangle_bands]
    refine and_congr_right fun _ => ?_
    rw [show p.2 + -(p.1 : EuclideanHalfSpace 2).val 1 -
      (1 - (p.1 : EuclideanHalfSpace 2).val 1) / 2 =
        p.2 - (1 + (p.1 : EuclideanHalfSpace 2).val 1) / 2 by ring]
  · refine himg (fun p => p ∈ (returnTangle μ ν).1.2 l) _ (fun p hp => ?_) fun p => ?_
    · rcases (mem_returnTangle_ends _ _ _ _).1 hp with ⟨⟨-, h, -⟩, -⟩ | ⟨⟨-, h, -⟩, -⟩
      · exact ne_zero_of_val (Or.inr (h.trans_ne (by norm_num)))
      · exact ne_zero_of_val (Or.inr (h.trans_ne one_ne_zero))
    · rw [mem_returnTangle_ends, mem_cornerTangle_ends]
      refine or_congr (and_congr_left fun _ => and_congr_right fun _ => and_congr_right fun h => ?_)
        (and_congr_left fun _ => and_congr_right fun _ => and_congr_right fun h => ?_)
      · simp only [h, neg_neg, add_sub_cancel_right]
      · simp only [h, sub_eq_add_neg]
  · obtain ⟨hp1, hp2⟩ := mem_cornerTangle_bands.1 hp
    obtain ⟨hq1, hq2⟩ := mem_cornerTangle_bands.1 hq
    rw [ne_eq, connectedComponentIn_eq_iff hpb hqb]
    have hcases : ∀ {x : ℝ}, 4 * (0 : ℝ) = 1 - x ^ 2 → x = 1 ∨ x = -1 := fun h =>
      mul_self_eq_one_iff.1 (by linarith)
    rw [(mem_boundary_iff _).1 hpb] at hp1
    rw [(mem_boundary_iff _).1 hqb] at hq1
    rw [abs_le] at hp2 hq2
    rcases hcases hp1 with h1 | h1 <;> rcases hcases hq1 with h2 | h2 <;> rw [h1] at hp2 ⊢ <;>
      rw [h2] at hq2 ⊢
    · exact ⟨fun _ h => by linarith, fun h => absurd Iff.rfl h⟩
    · exact ⟨fun h => absurd (h.1 one_pos) (by norm_num), fun _ _ => by linarith⟩
    · refine ⟨fun h => absurd (h.2 one_pos) (by norm_num), fun _ h => ?_⟩
      have h3 := val_one_lt_of_boundaryPrecedes h
      rw [h1, h2] at h3
      norm_num at h3
    · exact ⟨fun _ h => by linarith, fun h => absurd Iff.rfl h⟩

/-- The induced map sends the class of the arc around the origin with the states `+` over `x₁ < 0`
and `-` over `x₁ > 0` to `q^(-1/2) = r⁻¹`, and with the states `-` and `+` to `-q^(-5/2) = -r⁻⁵`. -/
theorem exists_statedSkeinMap_mk_cornerTangle_eq (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ h : IsEdgeEmbedding (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
        halfPlaneOrientation (Subtype.val : puncturedHalfPlane → EuclideanHalfSpace 2),
      statedSkeinMap h R r (StatedSkein.mk _ R r (cornerTangle 1 (-1))) = ((r⁻¹ : Rˣ) : R) • 1 ∧
        statedSkeinMap h R r (StatedSkein.mk _ R r (cornerTangle (-1) 1)) =
          -((((r ^ 5)⁻¹ : Rˣ) : R) • 1) := by
  obtain ⟨h, hv⟩ := exists_statedSkeinMap_mk_cornerTangle R r
  simp only [hv]
  exact ⟨h, StatedSkein.mk_returnTangle_pos_neg R r, StatedSkein.mk_returnTangle_neg_pos R r⟩

/-- **The induced map need not be injective.**  It sends the class of the arc around the origin with
two equal states to zero, although this class is not zero over the field with nine elements, for
`r² = -1`. -/
theorem exists_not_injective_statedSkeinMap :
    ∃ h : IsEdgeEmbedding (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
        halfPlaneOrientation (Subtype.val : puncturedHalfPlane → EuclideanHalfSpace 2),
      ¬ Function.Injective (statedSkeinMap h F9 F9.i) := by
  obtain ⟨h, hv⟩ := exists_statedSkeinMap_mk_cornerTangle F9 F9.i
  refine ⟨h, fun hi => mk_cornerTangle_ne_zero F9.three_eq_zero F9.i_sq 1 1 (hi ?_)⟩
  rw [hv, map_zero, StatedSkein.mk_returnTangle_eq_zero]

open QuantumGroup in
/-- The relation `a d - q⁻² b c = 1` between the classes of the arcs around the origin. -/
theorem mk_cornerTangle_mul_sub (R : Type*) [CommRing R] (r : Rˣ) :
    StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r (cornerTangle 1 1) *
        StatedSkein.mk _ R r (cornerTangle (-1) (-1)) -
      (((r ^ 4)⁻¹ : Rˣ) : R) • (StatedSkein.mk _ R r (cornerTangle 1 (-1)) *
        StatedSkein.mk _ R r (cornerTangle (-1) 1)) = 1 := by
  have hne : connectedComponentIn ((𝓡∂ 2).boundary puncturedHalfPlane)
        (incl (halfPlanePt 0 (-1))) ≠
      connectedComponentIn ((𝓡∂ 2).boundary puncturedHalfPlane) (incl (halfPlanePt 0 1)) := by
    rw [← arch_zero_eq_halfPlanePt, ← arch_one_eq_halfPlanePt, ← curve_eq, ← curve_eq]
    exact PuncturedInversion.connectedComponentIn_boundary_ne
  have hψ := PuncturedBoundary.isOrientedCorner_incl
  have e : ∀ μ ν : ℤˣ, arcTangle hψ.isTangleParam_arch μ ν = cornerTangle μ ν := fun μ ν =>
    Subtype.ext (Prod.ext ((arcTangle_arch_bands _ μ ν).trans (cornerTangle_bands μ ν).symm)
      ((arcTangle_arch_ends _ μ ν).trans (cornerTangle_ends μ ν).symm))
  obtain ⟨G, hG⟩ := StatedSkein.exists_algHom_mapEmbedding R r
    (hψ.isMarkedEmbedding_comp_bigonCorner hne)
  obtain ⟨φ, ha, hb, hc, hd⟩ := Bigon.exists_algHom_oqSL2_gen R r
  have key : ∀ s t : ℤˣ, G (Bigon.arcs R r ![s] ![t]) = StatedSkein.mk _ R r (cornerTangle s t) :=
    fun s t => by
      rw [Bigon.arcs, hG, ← e]
      exact hψ.mk_mapEmbedding_arcs_tangle hne hψ.isTangleParam_arch R r s t
  have e1 := congrArg (fun x => G (φ x)) (OqSL2.a_mul_d_sub (R := R) (q := r ^ 4))
  simpa only [Units.smul_def, map_sub, map_mul, map_smul, map_one, ha, hb, hc, hd, key] using e1

/-- **The induced map need not be a homomorphism of algebras** if several boundary edges go to one:
for the inclusion of the half-plane without the origin into the half-plane it is none over the field
with nine elements, for `r² = -1`. -/
theorem exists_not_map_mul_statedSkeinMap :
    ∃ h : IsEdgeEmbedding (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
        halfPlaneOrientation (Subtype.val : puncturedHalfPlane → EuclideanHalfSpace 2),
      ¬ ∀ x y, statedSkeinMap h F9 F9.i (x * y) =
        statedSkeinMap h F9 F9.i x * statedSkeinMap h F9 F9.i y := by
  obtain ⟨h, hv⟩ := exists_statedSkeinMap_mk_cornerTangle F9 F9.i
  refine ⟨h, fun hm => ?_⟩
  have h1 := congrArg (statedSkeinMap h F9 F9.i) (mk_cornerTangle_mul_sub F9 F9.i)
  rw [map_sub, map_smul, hm, hm] at h1
  simp only [hv, StatedSkein.mk_returnTangle_eq_zero,
    StatedSkein.mk_returnTangle_pos_neg, StatedSkein.mk_returnTangle_neg_pos,
    statedSkeinMap_one] at h1
  have hone : StatedSkein.mk halfPlaneOrientation F9 F9.i (emptyHalfPlaneTangle ℤˣ) = 1 := rfl
  have hi : F9.i ^ 2 = -1 := Units.ext F9.i_sq
  have hc : (F9.i ^ 4)⁻¹ * (F9.i⁻¹ * (F9.i ^ 5)⁻¹) = -1 := by
    rw [← mul_inv, ← mul_inv, show F9.i ^ 4 * (F9.i * F9.i ^ 5) = (F9.i ^ 2) ^ 5 by group, hi]
    norm_num
  simp only [hone, smul_mul_assoc, mul_neg, smul_neg, one_mul, smul_smul, sub_neg_eq_add, zero_mul,
    zero_add] at h1
  rw [← Units.val_mul, ← Units.val_mul, hc, ← hone] at h1
  have h2 := congrArg (StatedSkein.endWeightFunctional halfPlaneOrientation
    isPreconnected_boundary_halfPlane F9.i F9.three_eq_zero F9.i_sq) h1
  rw [map_smul, StatedSkein.endWeightFunctional_mk, StatedTangle.endWeight_eq_one _
    isPreconnected_boundary_halfPlane _ fun _ => rfl, smul_eq_mul, mul_one, Units.val_neg,
    Units.val_one] at h2
  exact one_ne_zero (α := F9) (by linear_combination F9.three_eq_zero + h2)

/-- The map `(x₀, x₁) ↦ (x₀, (1 - u) x₁ + u exp x₁)` of the half-plane: the identity for `u = 0`,
and a diffeomorphism onto the part `0 < x₁` for `u = 1`. -/
noncomputable def push (u : ℝ) (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  ⟨!₂[x.val 0, (1 - u) * x.val 1 + u * Real.exp (x.val 1)], x.2⟩

/-- The maps `push u` are a smooth family. -/
theorem contMDiff_push : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
    fun z : ℝ × EuclideanHalfSpace 2 => push z.1 z.2 := by
  refine contMDiff_halfPlane_of_val ?_
  have h1 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun z : EuclideanHalfSpace 2 => z.val) := (𝓡∂ 2).contMDiff
  have h2 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
      (!₂[p.2 0, (1 - p.1) * p.2 1 + p.1 * Real.exp (p.2 1)] : EuclideanSpace ℝ (Fin 2)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · show ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 0
      fun_prop
    · show ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
        (1 - p.1) * p.2 1 + p.1 * Real.exp (p.2 1)
      fun_prop
  exact h2.contMDiff.comp (contMDiff_fst.prodMk_space (h1.comp contMDiff_snd))

/-- The maps `push u` are embeddings that send boundary edges into boundary edges. -/
theorem isEdgeEmbedding_push {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsEdgeEmbedding halfPlaneOrientation halfPlaneOrientation (push u) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => (1 - u) * t + u * Real.exp t)
      (1 - u + u * Real.exp t) t := fun t =>
    (((hasDerivAt_id' t).const_mul (1 - u)).add
      ((Real.hasDerivAt_exp t).const_mul u)).congr_deriv (by rw [mul_one])
  have hpos : ∀ t : ℝ, 0 < 1 - u + u * Real.exp t := fun t => by
    rcases hu.1.eq_or_lt with h | h
    · rw [← h]
      norm_num
    · linarith [hu.2, mul_pos h (Real.exp_pos t)]
  refine (exists_statedSkeinMap_of_isPuncturedBordered (f := push u) ℤ 1
    (isPuncturedBordered_halfPlane _) (contMDiff_push.comp (contMDiff_const.prodMk contMDiff_id))
    (fun x y hxy => ?_) (fun x => ?_) fun x hx => ?_).fst
  · have h0 : (push u x).val 0 = (push u y).val 0 := by rw [hxy]
    have h1 : (push u x).val 1 = (push u y).val 1 := by rw [hxy]
    exact ext_val h0 ((strictMono_of_deriv_pos fun t => (hd t).deriv ▸ hpos t).injective h1)
  · have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) => (1 - u) * v 1 + u * Real.exp (v 1))
        ((1 - u + u * Real.exp (x.val 1)) •
          (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x.val :=
      HasDerivAt.comp_hasFDerivAt (f := fun v : EuclideanSpace ℝ (Fin 2) => v 1) x.val
        (hd (x.val 1)) (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    refine (preservesAt_halfPlane_of_hasFDerivAt
      (Q := fun v => !₂[v 0, (1 - u) * v 1 + u * Real.exp (v 1)]) (fun _ => rfl) x
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt h1 ?_).2
    simpa using hpos (x.val 1)
  · rw [Surface.HalfSpace.mem_boundary_iff] at hx ⊢
    exact hx

/-- The map `push 1` does not meet the origin. -/
theorem push_one_ne_zero (x : EuclideanHalfSpace 2) : push 1 x ≠ 0 :=
  ne_zero_of_val (Or.inr (by simp [push, Real.exp_ne_zero]))

/-- The half-plane embeds into the half-plane without the origin, onto the part `0 < x₁`. -/
theorem isEdgeEmbedding_incl_push :
    IsEdgeEmbedding halfPlaneOrientation (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
      (incl ∘ push 1) := by
  have hp := isEdgeEmbedding_push (right_mem_Icc.2 zero_le_one)
  refine ⟨contMDiffOn_incl.comp_contMDiff hp.1 push_one_ne_zero, fun x y hxy => hp.2.1 ?_,
    fun x => ?_, fun x hx => ?_, fun x hx y hy _ _ => ?_⟩
  · simpa only [Function.comp_apply, coe_incl (push_one_ne_zero _)] using congrArg Subtype.val hxy
  · exact (preservesAt_incl _ (push_one_ne_zero x)).comp (hp.2.2.1 x)
      ((contMDiffOn_incl.contMDiffAt (isOpen_compl_zero.mem_nhds
        (push_one_ne_zero x))).mdifferentiableAt (by simp)) (hp.1.mdifferentiableAt (by simp))
  · rw [Surface.HalfSpace.mem_boundary_iff] at hx
    exact (incl_mem_boundary_iff (push_one_ne_zero x)).2 hx
  · rw [isPreconnected_boundary_halfPlane.connectedComponentIn hx,
      isPreconnected_boundary_halfPlane.connectedComponentIn hy]

/-- **Filling a puncture of a boundary edge.**  The half-plane embeds onto the part `0 < x₁` of the
half-plane without the origin.  This embedding, followed by the inclusion into the half-plane, is
isotopic to the identity, so the composite of the two induced maps is the identity. -/
theorem exists_statedSkeinMap_comp_eq_id (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ (h : IsEdgeEmbedding (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
          halfPlaneOrientation (Subtype.val : puncturedHalfPlane → EuclideanHalfSpace 2))
      (h' : IsEdgeEmbedding halfPlaneOrientation
        (halfPlaneOrientation.restrictOpens puncturedHalfPlane) (incl ∘ push 1)),
      statedSkeinMap h R r ∘ₗ statedSkeinMap h' R r = LinearMap.id := by
  have hcongr : ∀ {f f' : EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
      (hf : IsEdgeEmbedding halfPlaneOrientation halfPlaneOrientation f)
      (hf' : IsEdgeEmbedding halfPlaneOrientation halfPlaneOrientation f'), f = f' →
        statedSkeinMap hf R r = statedSkeinMap hf' R r := by
    rintro f _ hf hf' rfl
    rfl
  have hp := isEdgeEmbedding_push (right_mem_Icc.2 zero_le_one)
  have hcoe : Subtype.val ∘ (incl ∘ push 1) = push 1 :=
    funext fun x => coe_incl (push_one_ne_zero x)
  have hc : IsEdgeEmbedding halfPlaneOrientation halfPlaneOrientation
      (Subtype.val ∘ (incl ∘ push 1)) := by rwa [hcoe]
  obtain ⟨hid, e⟩ := statedSkeinMap_id R r halfPlaneOrientation
  refine ⟨isEdgeEmbedding_puncturedHalfPlane, isEdgeEmbedding_incl_push, ?_⟩
  rw [← statedSkeinMap_comp R r _ _ hc, ← e, hcongr hc hp hcoe,
    ← statedSkeinMap_eq_of_isotopy R r contMDiff_push fun u => isEdgeEmbedding_push]
  exact hcongr _ _ (funext fun x => ext_val rfl (by simp [push]))

/-- **The inclusion of the half-plane without the origin into the half-plane induces a surjective
map.** -/
theorem exists_surjective_statedSkeinMap (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ h : IsEdgeEmbedding (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
        halfPlaneOrientation (Subtype.val : puncturedHalfPlane → EuclideanHalfSpace 2),
      Function.Surjective (statedSkeinMap h R r) := by
  obtain ⟨h, h', e⟩ := exists_statedSkeinMap_comp_eq_id R r
  exact ⟨h, fun y => ⟨_, DFunLike.congr_fun e y⟩⟩

/-- **The embedding of the half-plane onto the part `0 < x₁` of the half-plane without the origin
induces an injective map**, which need not be surjective: it is not over the field with nine
elements, for `r² = -1`. -/
theorem exists_injective_statedSkeinMap :
    ∃ h : IsEdgeEmbedding halfPlaneOrientation
        (halfPlaneOrientation.restrictOpens puncturedHalfPlane) (incl ∘ push 1),
      (∀ (R : Type*) [CommRing R] (r : Rˣ), Function.Injective (statedSkeinMap h R r)) ∧
        ¬ Function.Surjective (statedSkeinMap h F9 F9.i) := by
  refine ⟨isEdgeEmbedding_incl_push, fun R _ r x y hxy => ?_, fun hs => ?_⟩
  · obtain ⟨h, h', e⟩ := exists_statedSkeinMap_comp_eq_id R r
    exact (DFunLike.congr_fun e x).symm.trans ((congrArg _ hxy).trans (DFunLike.congr_fun e y))
  · obtain ⟨h, h', e⟩ := exists_statedSkeinMap_comp_eq_id F9 F9.i
    obtain ⟨h₀, hn⟩ := exists_not_injective_statedSkeinMap
    refine hn fun x y hxy => ?_
    obtain ⟨a, rfl⟩ := hs x
    obtain ⟨b, rfl⟩ := hs y
    exact congrArg _ ((DFunLike.congr_fun e a).symm.trans (hxy.trans (DFunLike.congr_fun e b)))

/-- The half turn of the half-plane without the origin, which is a bigon with the punctures `0` and
infinity: the map `z ↦ 1 / z`. -/
noncomputable def halfTurn (x : puncturedHalfPlane) : puncturedHalfPlane :=
  incl (PuncturedInversion.inv x)

/-- The half turn is an involution. -/
theorem halfTurn_halfTurn (x : puncturedHalfPlane) : halfTurn (halfTurn x) = x := by
  have hx : (x : EuclideanHalfSpace 2) ≠ 0 := (mem_iff _).1 x.2
  rw [halfTurn, halfTurn, coe_incl (PuncturedInversion.inv_ne_zero hx),
    PuncturedInversion.inv_inv hx, incl_coe]

/-- **Example: the half turn of the bigon** exchanges its two edges, and the induced map exchanges
the two states of the arc that joins them.  Orientations matter: for the opposite orientation of the
target the half turn is no embedding of the kind in question. -/
theorem exists_statedSkeinMap_halfTurn (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ h : IsEdgeEmbedding (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
        (halfPlaneOrientation.restrictOpens puncturedHalfPlane) halfTurn,
      (∀ μ ν : ℤˣ, statedSkeinMap h R r (StatedSkein.mk _ R r (cornerTangle μ ν)) =
        StatedSkein.mk _ R r (cornerTangle ν μ)) ∧
      ¬ IsEdgeEmbedding (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
        (-halfPlaneOrientation.restrictOpens puncturedHalfPlane) halfTurn := by
  obtain ⟨h1, h2, -⟩ := PuncturedInversion.isOrientedCorner_incl_comp_inv
  have hne : ∀ x : puncturedHalfPlane, (x : EuclideanHalfSpace 2) ≠ 0 := fun x => (mem_iff _).1 x.2
  have hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ halfTurn := h1.comp_contMDiff contMDiff_subtype_val hne
  have ho : (halfPlaneOrientation.restrictOpens puncturedHalfPlane).Preserves
      (halfPlaneOrientation.restrictOpens puncturedHalfPlane) halfTurn := fun x =>
    (h2 x (hne x)).comp (halfPlaneOrientation.restrictOpens_preserves puncturedHalfPlane x)
      ((h1.contMDiffAt (isOpen_compl_zero.mem_nhds (hne x))).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
  have h' : IsMarkedEmbedding _ _ ((𝓡∂ 2).boundary puncturedHalfPlane)
      ((𝓡∂ 2).boundary puncturedHalfPlane) halfTurn :=
    .of_inverse halfTurn_halfTurn halfTurn_halfTurn hsm hsm ho ho
  have hE : IsEdgeEmbedding (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
      (halfPlaneOrientation.restrictOpens puncturedHalfPlane) halfTurn :=
    ⟨hsm, h'.injective, ho, h'.boundary, fun x hx y hy _ => h'.component x hx y hy⟩
  refine ⟨hE, fun μ ν => ?_, fun h => (ho (curve 0)).not_neg (h.2.2.1 (curve 0))⟩
  have himg : ∀ A : Set (EuclideanHalfSpace 2 × ℝ), (∀ p ∈ A, p.1 ≠ 0) →
      Prod.map halfTurn (id : ℝ → ℝ) '' (Prod.map incl (id : ℝ → ℝ) '' A) =
        Prod.map (incl ∘ PuncturedInversion.inv) (id : ℝ → ℝ) '' A := fun A hA => by
    rw [image_image]
    refine image_congr fun p hp => Prod.ext ?_ rfl
    simp only [Prod.map, halfTurn, coe_incl (hA p hp), Function.comp_apply]
  have hfar : (cornerTangle μ ν).mapEmbedding h' = farTangle μ ν := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · refine Eq.trans (congrArg (_ '' ·) (cornerTangle_bands μ ν))
        ((himg _ fun p hp => ne_zero_of_parabola hp.1).trans
          (PuncturedInversion.farTangle_bands μ ν).symm)
    · rw [PuncturedInversion.farTangle_ends]
      funext l
      refine (congrArg (fun e : ℤˣ → Set (puncturedHalfPlane × ℝ) =>
        Prod.map halfTurn (id : ℝ → ℝ) '' e l) (cornerTangle_ends μ ν)).trans ?_
      rw [image_addEnds, himg _ fun p hp => ne_zero_of_val (Or.inr (hp.2.1.trans_ne (by norm_num))),
        himg _ fun p hp => ne_zero_of_val (Or.inr (hp.2.1.trans_ne one_ne_zero))]
      simp only [image_empty]
  rw [statedSkeinMap_mk_mapEmbedding R r hE h', hfar]
  unfold StatedSkein.mk
  rw [PuncturedInversion.class_farTangle_eq]

end Puncture

end Published5.StatedSkeinMapSanity
