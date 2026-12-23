import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Along
import Canon.Other.Proofs.Lemmas.Manifold.Relative.PathInterval
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Finger.Piece
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Finger.Unique
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Split
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PlainTube
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PlanarClass

/-!
# The class of a cobordism with fingers on a finger cap

The class of a cobordism with fingers extends to one relative also to the base points at height
one of the collar that restricts on the upper piece to the class of the finger cap: it is taken
zero on the vertical paths over the base points, and on the meridians of the arches both classes
have the degree of the colour.

## Main results

* `Canon.DecoratedCobordism.HasFinger.exists_collarPiece_class`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon

open CollarStretch DecoratedSurface DecoratedSurface.IsFingerPlanes

variable {r : ℕ} [r.AtLeastTwo]

/-- A class extends to one relative to a finite set of further points that is zero on one path from
each of them to old ones. -/
private theorem exists_extension_zero_on_paths {X : Type} [TopologicalSpace X] [T1Space X]
    {A : Type} [AddCommGroup A] {ι : Type} {s t : Set X} (ht : t.Finite) (hst : s ⊆ t)
    {x y : ι → X} (seg : ∀ k, Path (x k) (y k)) (hx : Injective x) (hxt : ∀ k, x k ∈ t)
    (hxs : ∀ k, x k ∉ s) (hys : ∀ k, y k ∈ s) (w₀ : RelativeCohomologyOne X A s) :
    ∃ c : RelativeCohomologyOne X A t, (∀ hm : MapsTo (ContinuousMap.id X) s t,
      RelativeCohomologyOne.map (ContinuousMap.id X) hm c = w₀) ∧
      ∀ k, RelativeCohomologyOne.pathValue (seg k) (hxt k) (hst (hys k)) c = 0 := by
  obtain ⟨c₀, hc₀⟩ := RelativeCohomologyOne.surjective_map_id (A := A) (t := t)
    (fun u hu hc ↦ not_nontrivial_iff.1 fun hn ↦ hc.infinite_of_nontrivial hn (ht.subset hu))
    (hst : MapsTo (ContinuousMap.id X) s t) w₀
  have : Finite ↥t := ht.to_subtype
  let φ : LocallyConstant ↥t A := ⟨fun p ↦ Function.extend x
      (fun k ↦ RelativeCohomologyOne.pathValue (seg k) (hxt k) (hst (hys k)) c₀) (fun _ ↦ 0) p.1,
    IsLocallyConstant.of_discrete _⟩
  have hφ : ∀ p : t, p.1 ∈ s → φ p = 0 := fun p hp ↦
    extend_apply' (f := x) (fun k ↦ RelativeCohomologyOne.pathValue (seg k) (hxt k)
      (hst (hys k)) c₀) (fun _ ↦ (0 : A)) p.1 fun ⟨k, hk⟩ ↦ hxs k (hk.symm ▸ hp)
  refine ⟨c₀ + RelativeCohomologyOne.connecting φ, fun hm ↦ ?_, fun k ↦ ?_⟩
  · rw [map_add, hc₀, PlainTube.map_connecting_eq_zero (ContinuousMap.id X) hm φ 0
      fun p hp ↦ hφ _ hp, add_zero]
  · have hk : φ ⟨x k, hxt k⟩ =
        RelativeCohomologyOne.pathValue (seg k) (hxt k) (hst (hys k)) c₀ :=
      hx.extend_apply (fun k ↦ RelativeCohomologyOne.pathValue (seg k) (hxt k) (hst (hys k)) c₀)
        (fun _ ↦ (0 : A)) k
    rw [map_add, PlainTube.pathValue_connecting, hφ ⟨y k, hst (hys k)⟩ (hys k), zero_sub, hk,
      add_neg_cancel]

namespace DecoratedSurface.IsFingerPlanes

variable {S : DecoratedSurface r} {n : ℕ}
  {κ : Fin n → EuclideanSpace ℝ (Fin 2) → S.surface.carrier}

/-- The base points of the tube are the ends of the segments over the base points. -/
lemma mem_tubeBasePoints_iff {p : S.Tube} : p ∈ tubeBasePoints S ↔
    ∃ k, p = (S.basePoint k, 0) ∨ p = (S.basePoint k, 1) := by
  constructor
  · rintro (⟨_, ⟨k, rfl⟩, rfl⟩ | ⟨_, ⟨k, rfl⟩, rfl⟩)
    exacts [⟨k, Or.inl (S.identityBordism_inFace _)⟩, ⟨k, Or.inr (S.identityBordism_outFace _)⟩]
  · rintro ⟨k, rfl | rfl⟩
    exacts [Or.inl ⟨_, ⟨k, rfl⟩, S.identityBordism_inFace _⟩,
      Or.inr ⟨_, ⟨k, rfl⟩, S.identityBordism_outFace _⟩]

variable (hκ : S.IsFingerPlanes κ) (V : UnrolledWeightModule r)

lemma basePoint_notMem_image (k : Fin S.numComponents) (s : Icc (0 : ℝ) 1) :
    (S.basePoint k, s) ∉ (hκ.fingerGraph V).image := fun h ↦ by
  rcases (hκ.image_fingerGraph V).subset h with ⟨⟨i, hi⟩, -⟩ | h
  · exact S.point_ne_basePoint i k hi
  · obtain ⟨j, ⟨y, u⟩, -, hy⟩ := mem_iUnion.1 h
    exact (hκ.disjoint_basePoints j).notMem_of_mem_left ⟨y, congrArg Prod.fst hy⟩ ⟨k, rfl⟩

/-- The segment over a base point, off the graph. -/
def basePath (k : Fin S.numComponents) :
    Path (⟨(S.basePoint k, 0), hκ.basePoint_notMem_image V k 0⟩ : ↥(hκ.fingerGraph V).imageᶜ)
      ⟨(S.basePoint k, 1), hκ.basePoint_notMem_image V k 1⟩ where
  toFun t := ⟨(S.basePoint k, t), hκ.basePoint_notMem_image V k t⟩
  continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _
  source' := rfl
  target' := rfl

end DecoratedSurface.IsFingerPlanes

namespace DecoratedCobordism

variable {R S T : DecoratedSurface r} {n : ℕ}
  {W : DecoratedCobordism R S} {C : DecoratedCobordism T S}
  {κ : Fin n → EuclideanSpace ℝ (Fin 2) → S.surface.carrier} {V : UnrolledWeightModule r}
  {θ : S.Tube → C.Carrier}

/-- On the model the two classes agree. -/
private theorem map_model_eq [Nontrivial V.obj] (hW : W.HasFinger κ V)
    (hθ : ContMDiff (collarModel 2) (collarModel 2) ∞ θ) (hbij : Bijective θ)
    (hθb : ∀ p, Bijective (differential (collarModel 2) (collarModel 2) θ p))
    (hor : IsOrientationPreserving S.identityBordism.orientation C.bordism.orientation θ)
    (htop : ∀ y, θ (y, 1) = C.bordism.outFace y)
    (hbot : ∀ x, ∃ y, θ (y, 0) = C.bordism.inFace x)
    (himg : C.graph.image = θ '' (hW.planes.fingerGraph V).image)
    (hstr : C.graph.strandsAlong (collarModel 2) id univ =
      (hW.planes.fingerGraph V).strandsAlong (collarModel 2) θ univ)
    (hpath : ∀ (p q : C.Complement) (γ : Path p q) (hp : p ∈ Subtype.val ⁻¹' C.basePoints)
      (hq : q ∈ Subtype.val ⁻¹' C.basePoints),
      (∀ t, ∃ k s, (γ t : C.Carrier) = θ (S.basePoint k, s)) →
        RelativeCohomologyOne.pathValue γ hp hq C.omega = 0)
    {Λ : C(↥(hW.planes.fingerGraph V).imageᶜ, W.Complement)}
    (hΛv : ∀ p, (Λ p : W.Carrier) = cylinderPart W.bordism.outCollar p.1)
    {τ : C(↥(hW.planes.fingerGraph V).imageᶜ, C.Complement)} (hτv : ∀ p, (τ p : C.Carrier) = θ p.1)
    {t : Set W.Complement} (hΛ : MapsTo Λ (Subtype.val ⁻¹' tubeBasePoints S) t)
    (hτ : MapsTo τ (Subtype.val ⁻¹' tubeBasePoints S) (Subtype.val ⁻¹' C.basePoints))
    (c : RelativeCohomologyOne W.Complement (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) t)
    (hc : RelativeCohomologyOne.toHomologyHom c = RelativeCohomologyOne.toHomologyHom W.omega)
    (hseg : ∀ k, RelativeCohomologyOne.pathValue (hW.planes.basePath V k)
      (mem_tubeBasePoints_iff.2 ⟨k, Or.inl rfl⟩) (mem_tubeBasePoints_iff.2 ⟨k, Or.inr rfl⟩)
      (RelativeCohomologyOne.map Λ hΛ c) = 0) :
    RelativeCohomologyOne.map Λ hΛ c = RelativeCohomologyOne.map τ hτ C.omega := by
  set L := cylinderPart W.bordism.outCollar
  have hLi : Injective L := injective_cylinderPart W.bordism.isOpenEmbedding_outCollar
  have hLimg : ∀ p, L p ∈ W.graph.image ↔ p ∈ (hW.planes.fingerGraph V).image := fun p ↦
    ⟨fun h ↦ (hLi.mem_set_image).1 (hW.image_inter.subset ⟨h, ⟨p, rfl⟩⟩),
      fun h ↦ (hW.image_inter.superset ⟨p, h, rfl⟩).1⟩
  have hθimg : ∀ p, θ p ∈ C.graph.image ↔ p ∈ (hW.planes.fingerGraph V).image := fun p ↦ by
    rw [himg]
    exact hbij.1.mem_set_image
  have hLtop : ∀ y, L (y, 1) = W.bordism.outFace y := fun y ↦ by
    show W.bordism.outCollar (y, cylinderCoord 1) = W.bordism.outCollar (y, 0)
    congr 2
    exact Manifold.halfLineCoord_eq_zero.1 (by rw [halfLineCoord_cylinderCoord]; simp)
  let top : C(S.Punctured, ↥(hW.planes.fingerGraph V).imageᶜ) :=
    ⟨fun x ↦ ⟨(x.1, 1), fun h ↦ W.outFace_notMem_image x.2 (hLtop x.1 ▸ (hLimg _).2 h)⟩,
      (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩
  refine hW.planes.eq_of_top_of_meridians_of_paths V top (fun _ ↦ rfl) (fun z ↦ ?_)
    (fun i γ hγ ↦ ?_) fun {p q} γ hp hq hγ ↦ ?_
  · rw [RelativeCohomologyOne.toHomologyHom_map, RelativeCohomologyOne.toHomologyHom_map,
      ← singularHomologyMap_comp, ← singularHomologyMap_comp, hc,
      show Λ.comp top = W.outPunctured from
        ContinuousMap.ext fun x ↦ Subtype.ext ((hΛv _).trans (hLtop x.1)),
      show τ.comp top = C.outPunctured from
        ContinuousMap.ext fun x ↦ Subtype.ext ((hτv _).trans (htop x.1)),
      ← RelativeCohomologyOne.toHomologyHom_map W.outPunctured W.mapsTo_outPunctured,
      W.map_outPunctured_omega, ← RelativeCohomologyOne.toHomologyHom_map C.outPunctured
        C.mapsTo_outPunctured, C.map_outPunctured_omega]
  · rw [RelativeCohomologyOne.toHomologyHom_map, RelativeCohomologyOne.toHomologyHom_map,
      singularHomologyMap_loopHomologyClass, singularHomologyMap_loopHomologyClass, hc]
    have hcol : (hW.planes.fingerGraph V).strandColour (Sum.inr (finSumFinEquiv (Sum.inr i))) =
        V := by
      show Sum.elim _ _ (finSumFinEquiv.symm _) = V
      rw [Equiv.symm_apply_apply]
      rfl
    have hsub : (hW.planes.fingerGraph V).strandsAlong (collarModel 2) L univ ⊆
        W.graph.strandsAlong (collarModel 2) id univ := fun q hq ↦ by
      obtain ⟨s, t, ht, -, e⟩ := hW.strandsAlong_eq.superset hq
      exact ⟨s, t, ht, trivial, e⟩
    obtain ⟨e₁, he₁, hm₁⟩ := hγ.exists_strand_along (T := W.graph)
      W.bordism.contMDiff_cylinderPart hLi
      (fun p ↦ ⟨W.bordism.injective_differential_cylinderPart p,
        (LinearMap.injective_iff_surjective
          (f := (differential (collarModel 2) (collarModel 2) L p).toLinearMap)).1
            (W.bordism.injective_differential_cylinderPart p)⟩)
      W.bordism.isOrientationPreserving_cylinderPart
      (fun p ↦ W.bordism.isInteriorPoint_cylinderPart) hsub hLimg (k := Λ) hΛv
    have hint : ∀ p : S.Tube, (collarModel 2).IsInteriorPoint p →
        (collarModel 2).IsInteriorPoint (θ p) := fun p hp ↦ by
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at hp ⊢
      refine fun h ↦ hp (Manifold.boundary_cylinder.ge ?_)
      rcases C.bordism.boundary_eq.le h with ⟨⟨x, z⟩, hz, hx⟩ | ⟨⟨y, z⟩, hz, hy⟩ <;>
        obtain rfl : z = 0 := hz
      · obtain ⟨y, hy⟩ := hbot x
        exact Or.inl ⟨y, (Manifold.cylinderCollarBot_zero _).trans (hbij.1 (hy.trans hx))⟩
      · exact Or.inr ⟨y, (Manifold.cylinderCollarTop_zero _).trans (hbij.1 ((htop y).trans hy))⟩
    obtain ⟨e₂, he₂, hm₂⟩ := hγ.exists_strand_along (T := C.graph) hθ hbij.1 hθb hor hint
      hstr.ge hθimg (k := τ) hτv
    have h1 := W.omega_meridian e₁ _ hm₁
    have h2 := C.omega_meridian e₂ _ hm₂
    rw [he₁, hcol] at h1
    rw [he₂, hcol] at h2
    exact UnrolledWeightModule.weightDegree_inj h1 h2
  · -- the paths run in one segment
    obtain ⟨k, hk⟩ := hγ 0
    have hconst : ∀ t, (γ t : S.Tube).1 = S.basePoint k := fun t ↦ by
      have hsub : (range fun t ↦ (γ t : S.Tube).1).Subsingleton := not_nontrivial_iff.1 fun hn ↦
        (isPreconnected_range (f := fun t ↦ (γ t : S.Tube).1) ((continuous_fst.comp
          continuous_subtype_val).comp γ.continuous)).infinite_of_nontrivial hn
            ((finite_range S.basePoint).subset (range_subset_iff.2 hγ))
      exact (hsub ⟨t, rfl⟩ ⟨0, rfl⟩).trans hk.symm
    let height : C(I, I) := ⟨fun t ↦ (γ t : S.Tube).2,
      (continuous_snd.comp continuous_subtype_val).comp γ.continuous⟩
    have hend : ∀ t, γ t ∈ Subtype.val ⁻¹' tubeBasePoints S →
        height t = 0 ∨ height t = 1 := fun t ht ↦ by
      obtain ⟨j, hj | hj⟩ := mem_tubeBasePoints_iff.1 ht
      exacts [Or.inl (congrArg Prod.snd hj), Or.inr (congrArg Prod.snd hj)]
    have hC0 : RelativeCohomologyOne.pathValue γ hp hq
        (RelativeCohomologyOne.map τ hτ C.omega) = 0 := by
      rw [RelativeCohomologyOne.pathValue_map]
      exact hpath _ _ _ _ _ fun t ↦ ⟨k, height t, (hτv _).trans
        (congrArg θ (Prod.ext (hconst t) rfl : (γ t).1 = (S.basePoint k, height t)))⟩
    rw [hC0]
    exact RelativeCohomologyOne.pathValue_eq_zero_of_segment (seg := hW.planes.basePath V k)
      (mem_tubeBasePoints_iff.2 ⟨k, Or.inl rfl⟩) (mem_tubeBasePoints_iff.2 ⟨k, Or.inr rfl⟩)
      (hseg k) hp hq height (fun t ↦ Subtype.ext (Prod.ext (hconst t) rfl))
      (hend 0 (γ.source.symm ▸ hp)) (hend 1 (γ.target.symm ▸ hq))

/-- The finger cap sits in the collar, and a class of the cobordism relative also to the level
restricts to the class of the cap. -/
theorem HasFinger.exists_collarPiece_class [Nontrivial V.obj] (hW : W.HasFinger κ V)
    (hC : C.IsFingerCap κ V) :
    ∃ (ι : T.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S.surface.carrier) (Φ : C.Carrier → W.Carrier),
      W.IsCollarPiece C ι Φ ∧ ι '' range T.basePoint = range S.basePoint ∧
      ∃ c : W.LevelClass T fun x ↦ cylinderPart W.bordism.outCollar (ι x, 0),
        RelativeCohomologyOne.map (ContinuousMap.id _) (W.mapsTo_levelBasePoints _) c = W.omega ∧
        ∀ (k : C(C.Complement, W.Complement))
          (hk : MapsTo k (Subtype.val ⁻¹' C.basePoints) (Subtype.val ⁻¹' (W.basePoints ∪
            (fun x ↦ cylinderPart W.bordism.outCollar (ι x, 0)) '' range T.basePoint))),
          (∀ p, (k p : W.Carrier) = Φ p) → RelativeCohomologyOne.map k hk c = C.omega := by
  obtain ⟨ι, θ, Φ, hΦ, hθ, hbij, hθb, hor, htop, hbot, hbase, hΦθ, himg, hstr, hpath⟩ :=
    hW.exists_isCollarPiece hC
  refine ⟨ι, Φ, hΦ, hbase, ?_⟩
  set hκ := hW.planes
  set L := cylinderPart W.bordism.outCollar
  set e : T.surface.carrier → W.Carrier := fun x ↦ L (ι x, 0)
  have hLi : Injective L := injective_cylinderPart W.bordism.isOpenEmbedding_outCollar
  have hLimg : ∀ p, L p ∈ W.graph.image ↔ p ∈ (hκ.fingerGraph V).image := fun p ↦
    ⟨fun h ↦ (hLi.mem_set_image).1 (hW.image_inter.subset ⟨h, ⟨p, rfl⟩⟩),
      fun h ↦ (hW.image_inter.superset ⟨p, h, rfl⟩).1⟩
  have hθimg : ∀ p, θ p ∈ C.graph.image ↔ p ∈ (hκ.fingerGraph V).image := fun p ↦ by
    rw [himg]
    exact hbij.1.mem_set_image
  let Λ : C(↥(hκ.fingerGraph V).imageᶜ, W.Complement) :=
    ⟨fun p ↦ ⟨L p.1, fun h ↦ p.2 ((hLimg _).1 h)⟩,
      (W.bordism.contMDiff_cylinderPart.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let τ : C(↥(hκ.fingerGraph V).imageᶜ, C.Complement) :=
    ⟨fun p ↦ ⟨θ p.1, fun h ↦ p.2 ((hθimg _).1 h)⟩,
      (hθ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hLtop : ∀ y, L (y, 1) = W.bordism.outFace y := fun y ↦ by
    rw [← hΦ.apply_outFace, ← htop, hΦθ]
  have hΛ : MapsTo Λ (Subtype.val ⁻¹' tubeBasePoints S)
      (Subtype.val ⁻¹' (W.basePoints ∪ e '' range T.basePoint)) := fun p hp ↦ by
    obtain ⟨k, hk | hk⟩ := mem_tubeBasePoints_iff.1 hp
    · obtain ⟨x, hx, hxk⟩ := hbase.superset ⟨k, rfl⟩
      exact Or.inr ⟨x, hx, by show L (ι x, 0) = L p.1; rw [hk, hxk]⟩
    · exact Or.inl (Or.inr ⟨_, ⟨k, rfl⟩, by show _ = L p.1; rw [hk, hLtop]⟩)
  have hτ : MapsTo τ (Subtype.val ⁻¹' tubeBasePoints S) (Subtype.val ⁻¹' C.basePoints) :=
    fun p hp ↦ by
    obtain ⟨k, hk | hk⟩ := mem_tubeBasePoints_iff.1 hp
    · obtain ⟨x, hx, hxk⟩ := hbase.superset ⟨k, rfl⟩
      exact Or.inl ⟨x, hx, by show _ = θ p.1; rw [← hbot, hk, hxk]⟩
    · exact Or.inr ⟨_, ⟨k, rfl⟩, by show _ = θ p.1; rw [← htop, hk]⟩
  let x₀ : Fin S.numComponents → W.Complement := fun k ↦
    Λ ⟨(S.basePoint k, 0), hκ.basePoint_notMem_image V k 0⟩
  have hx₀ : Injective x₀ := fun a b h ↦ S.bijective_component.1
    (congrArg (ConnectedComponents.mk ∘ Prod.fst) (hLi (congrArg Subtype.val h)) :)
  have hxs : ∀ k, x₀ k ∉ Subtype.val ⁻¹' W.basePoints := fun k hk ↦ by
    have h0 : W.bordism.outLevel (L (S.basePoint k, 0)) = 0 := by simp [L]
    rcases hk with ⟨x, -, hx⟩ | ⟨y, -, hy⟩
    · exact (W.bordism.outLevel_inFace_neg x).ne ((congrArg _ hx).trans h0)
    · exact (W.bordism.outLevel_outFace_pos y).ne' ((congrArg _ hy).trans h0)
  obtain ⟨c, hc, hzero⟩ := exists_extension_zero_on_paths
    (A := ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (s := Subtype.val ⁻¹' W.basePoints)
    (t := Subtype.val ⁻¹' (W.basePoints ∪ e '' range T.basePoint))
    (((((finite_range R.basePoint).image _).union ((finite_range S.basePoint).image _)).union
      ((finite_range T.basePoint).image e)).preimage Subtype.val_injective.injOn)
    (fun _ h ↦ Or.inl h) (fun k ↦ (hκ.basePath V k).map Λ.continuous) hx₀
    (fun k ↦ hΛ (mem_tubeBasePoints_iff.2 ⟨k, Or.inl rfl⟩)) hxs
    (fun k ↦ Or.inr ⟨_, ⟨k, rfl⟩, (hLtop _).symm⟩) W.omega
  refine ⟨c, hc _, fun k hk hkΦ ↦ ?_⟩
  have hhom : RelativeCohomologyOne.toHomologyHom c =
      RelativeCohomologyOne.toHomologyHom W.omega := AddMonoidHom.ext fun a ↦ by
    rw [← hc (W.mapsTo_levelBasePoints e), RelativeCohomologyOne.toHomologyHom_map,
      singularHomologyMap_id]
  have hmodel := map_model_eq hW hθ hbij hθb hor htop (fun x ↦ ⟨ι x, hbot x⟩) himg hstr hpath
    (Λ := Λ) (fun _ ↦ rfl) (τ := τ) (fun _ ↦ rfl) hΛ hτ c hhom fun j ↦
      (RelativeCohomologyOne.pathValue_map Λ hΛ _ _ _ c).trans (hzero j)
  -- back to the cap
  have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  let h : S.Tube ≃ₜ C.Carrier := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective θ hbij) hθ.continuous
  let back : C(C.Complement, ↥(hκ.fingerGraph V).imageᶜ) :=
    ⟨fun p ↦ ⟨h.symm p.1, fun hp ↦ p.2 (h.apply_symm_apply p.1 ▸ (hθimg _).2 hp)⟩,
      (h.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hback : MapsTo back (Subtype.val ⁻¹' C.basePoints) (Subtype.val ⁻¹' tubeBasePoints S) := by
    rintro p (⟨x, hx, hxp⟩ | ⟨y, ⟨j, rfl⟩, hyp⟩) <;> refine mem_tubeBasePoints_iff.2 ?_
    · obtain ⟨j, hj⟩ := hbase.subset ⟨x, hx, rfl⟩
      exact ⟨j, Or.inl (h.injective ((h.apply_symm_apply _).trans
        (hxp.symm.trans ((hbot x).symm.trans (congrArg (fun y ↦ θ (y, 0)) hj.symm)))))⟩
    · exact ⟨j, Or.inr (h.injective ((h.apply_symm_apply _).trans
        (hyp.symm.trans (htop _).symm)))⟩
  have key := congrArg (RelativeCohomologyOne.map back hback) hmodel
  rw [RelativeCohomologyOne.map_map, RelativeCohomologyOne.map_map] at key
  refine ((RelativeCohomologyOne.map_congr (ContinuousMap.ext fun p ↦ Subtype.ext ?_) _ _ c).trans
    key).trans ?_
  · show (k p : W.Carrier) = L (h.symm p.1)
    rw [hkΦ, ← hΦθ]
    exact congrArg Φ (h.apply_symm_apply p.1).symm
  · rw [RelativeCohomologyOne.map_congr (g := ContinuousMap.id C.Complement)
      (ContinuousMap.ext fun p ↦ Subtype.ext (h.apply_symm_apply p.1)) _ (mapsTo_id _)]
    exact RelativeCohomologyOne.map_id _

end DecoratedCobordism

end Canon

end
