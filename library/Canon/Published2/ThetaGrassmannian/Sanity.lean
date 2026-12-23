import Canon.CobordismProgram.MadsenTillmann
import Canon.CobordismProgram.TangentialStructure
import Canon.Lemmas.Links2.Analysis.DualFrame
import Canon.Published.Bordism.StructuredPlane.Sanity
import Canon.Published2.ThetaGrassmannian

/-!
# Tests for planes with a tangential structure

* Over a part of the base where a vector bundle is trivialised, the structured planes are the pairs
  of a point and a frame of `d` vectors of `V` (`homeomorph`), so that their space is a bundle with
  the Stiefel manifold as its fibre. For the trivial bundle over a point they are the framings
  (`framingHomeomorph`).
* The linear isomorphisms act by homeomorphisms (`map_map`, `mapHomeomorph`); the multiplication by
  a number divides the structures by it (`smul_equiv_map`). The map of an injective linear map is an
  embedding (`isEmbedding_map`). A plane of `ℝ^(N + 1)` comes from `ℝ^N` exactly when its last
  coordinate vanishes (`mem_range_stabilise`).
* For a vector bundle of rank `d` the structured planes are the classes of the pairs of a frame of a
  plane and a frame of a fibre (`structuredPlanesHomeomorph`): this is the space
  `Published.Bordism.structuredPlanes` for the frame bundle, with the same maps.
* For a map `θ` to `BO(d)`, the points with a plane in `ℝ^N` have it as a structured plane, with the
  identity as the structure (`exists_identity_iff`), and stabilisation respects this
  (`vec_equiv_stabilise`).
-/

namespace Published2.ThetaGrassmannianSanity

open Bundle
open scoped RealInnerProductSpace

noncomputable section

variable {B : Type*} {d : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-! ### The topology -/

/-- The span of a frame. -/
def spanPlane (v : {v : Fin d → V // LinearIndependent ℝ v}) : RealGrassmannian d V :=
  ⟨(Submodule.span ℝ (Set.range v.1)).starProjection, isStarProjection_starProjection, by
    rw [Submodule.range_starProjection, finrank_span_eq_card v.2, Fintype.card_fin]⟩

theorem toSubmodule_spanPlane (v : {v : Fin d → V // LinearIndependent ℝ v}) :
    (spanPlane v).toSubmodule = Submodule.span ℝ (Set.range v.1) :=
  Submodule.range_starProjection _

theorem plane_ext {P Q : RealGrassmannian d V} (h : P.toSubmodule = Q.toSubmodule) : P = Q := by
  obtain ⟨_, hP⟩ := isStarProjection_iff_eq_starProjection_range.1 P.2.1
  obtain ⟨_, hQ⟩ := isStarProjection_iff_eq_starProjection_range.1 Q.2.1
  refine Subtype.ext (hP.trans (.trans ?_ hQ.symm))
  change P.toSubmodule.starProjection = Q.toSubmodule.starProjection
  simp only [h]

theorem spanPlane_eq {P : RealGrassmannian d V} {v : {v : Fin d → V // LinearIndependent ℝ v}}
    (h : ∀ i, v.1 i ∈ P.toSubmodule) : spanPlane v = P := by
  refine plane_ext ((toSubmodule_spanPlane v).trans (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.2 (Set.range_subset_iff.2 h)) ?_))
  rw [finrank_span_eq_card v.2, Fintype.card_fin]
  exact P.2.2.symm

omit [FiniteDimensional ℝ V] in
theorem continuous_dualFrame :
    Continuous fun v : {v : Fin d → V // LinearIndependent ℝ v} => dualFrame v.1 :=
  continuousOn_iff_continuous_domRestrict.1 continuousOn_dualFrame

theorem continuous_spanPlane : Continuous (spanPlane (d := d) (V := V)) := by
  refine .subtype_mk (continuous_clm_apply.2 fun x => ?_) _
  refine Continuous.congr (f := fun v : {v : Fin d → V // LinearIndependent ℝ v} =>
    ∑ i, ⟪dualFrame v.1 i, x⟫ • v.1 i) ?_ fun v => (starProjection_span v.2 x).symm
  exact continuous_finsetSum _ fun i _ => (((continuous_apply i).comp continuous_dualFrame).inner
    continuous_const).smul ((continuous_apply i).comp continuous_subtype_val)

section Topology

variable [TopologicalSpace B] {E : B → Type*} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin d)) E)]
  (e : Trivialization (EuclideanSpace ℝ (Fin d)) (π (EuclideanSpace ℝ (Fin d)) E)) [e.IsLinear ℝ]

/-- The coordinates of the projection of a vector to a structured plane are its products with the
dual frame. -/
theorem coord_eq {p : StructuredPlane d (EuclideanSpace ℝ (Fin d)) E V} (hp : p.point ∈ e.baseSet)
    {v : {v : Fin d → V // LinearIndependent ℝ v}} (hv : ∀ i, v.1 i ∈ p.plane.toSubmodule)
    (h : ∀ i, (e ⟨p.point, p.equiv ⟨v.1 i, hv i⟩⟩).2 = EuclideanSpace.single i 1) (x : V) :
    (e ⟨p.point, p.equiv (p.plane.1.rangeRestrict x)⟩).2 =
      WithLp.toLp 2 fun i => ⟪dualFrame v.1 i, x⟫ := by
  have hx : p.plane.1.rangeRestrict x =
      ∑ i, ⟪dualFrame v.1 i, x⟫ • (⟨v.1 i, hv i⟩ : p.plane.toSubmodule) := by
    refine Subtype.ext ?_
    rw [Submodule.coe_sum]
    exact congr($(spanPlane_eq hv).1 x).symm.trans (starProjection_span v.2 x)
  have h' (i) : e.linearEquivAt ℝ p.point hp (p.equiv ⟨v.1 i, hv i⟩) = EuclideanSpace.single i 1 :=
    h i
  rw [hx]
  change (e.linearEquivAt ℝ p.point hp) _ = _
  simp only [map_sum, map_smul, h']
  ext k
  simp [Pi.single_apply]

/-- The frame of a structured plane over a trivialised part of the base. -/
def frame (p : {p : StructuredPlane d (EuclideanSpace ℝ (Fin d)) E V // p.point ∈ e.baseSet}) :
    {v : Fin d → V // LinearIndependent ℝ v} :=
  ⟨fun i => p.1.equiv.symm ((e.linearEquivAt ℝ _ p.2).symm (EuclideanSpace.single i 1)), by
    have h := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.linearIndependent
    have h' := h.map' ((p.1.plane.toSubmodule.subtype ∘ₗ p.1.equiv.symm.toLinearMap) ∘ₗ
      (e.linearEquivAt ℝ _ p.2).symm.toLinearMap) (LinearMap.ker_eq_bot.2
        ((Subtype.val_injective.comp p.1.equiv.symm.injective).comp (LinearEquiv.injective _)))
    simpa [Function.comp_def] using h'⟩

/-- The structured plane of a frame. -/
def ofFrame (q : e.baseSet × {v : Fin d → V // LinearIndependent ℝ v}) :
    {p : StructuredPlane d (EuclideanSpace ℝ (Fin d)) E V // p.point ∈ e.baseSet} :=
  ⟨{plane := spanPlane q.2
    point := q.1
    equiv := (LinearEquiv.ofEq _ _ (toSubmodule_spanPlane q.2)).trans
      ((Module.Basis.span q.2.2).equivFun.trans
        ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.trans (e.linearEquivAt ℝ _ q.1.2).symm)) },
    q.1.2⟩

theorem frame_mem (p : {p : StructuredPlane d (EuclideanSpace ℝ (Fin d)) E V //
    p.point ∈ e.baseSet}) (i : Fin d) : (frame e p).1 i ∈ p.1.plane.toSubmodule :=
  Subtype.prop _

theorem coord_frame (p : {p : StructuredPlane d (EuclideanSpace ℝ (Fin d)) E V //
    p.point ∈ e.baseSet}) (i : Fin d) :
    (e ⟨p.1.point, p.1.equiv ⟨(frame e p).1 i, frame_mem e p i⟩⟩).2 =
      EuclideanSpace.single i 1 := by
  change e.linearEquivAt ℝ _ p.2 (p.1.equiv (p.1.equiv.symm _)) = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem frame_ofFrame (q : e.baseSet × {v : Fin d → V // LinearIndependent ℝ v}) :
    frame e (ofFrame (E := E) e q) = q.2 := by
  refine Subtype.ext (funext fun i => ?_)
  have h : (ofFrame (E := E) e q).1.equiv ⟨q.2.1 i, toSubmodule_spanPlane q.2 ▸
      Submodule.subset_span ⟨i, rfl⟩⟩ =
        (e.linearEquivAt ℝ _ q.1.2).symm (EuclideanSpace.single i 1) := by
    refine congrArg (e.linearEquivAt ℝ _ q.1.2).symm ?_
    refine congrArg (WithLp.toLp 2) (Eq.trans (congrArg (Module.Basis.span q.2.2).equivFun
      (Module.Basis.span_apply q.2.2 i).symm) (funext fun j => ?_))
    rw [(Module.Basis.span q.2.2).equivFun_self]
    simp [Pi.single_apply, eq_comm]
  exact congrArg Subtype.val ((LinearEquiv.symm_apply_eq _).2 h.symm)

/-- The image of the projection of a vector, in the trivialisation. -/
theorem apply_value (p : {p : StructuredPlane d (EuclideanSpace ℝ (Fin d)) E V //
    p.point ∈ e.baseSet}) (x : V) : e ⟨p.1.point, p.1.equiv (p.1.plane.1.rangeRestrict x)⟩ =
      (p.1.point, WithLp.toLp 2 fun i => ⟪dualFrame (frame e p).1 i, x⟫) :=
  Prod.ext (e.coe_fst' p.2) (coord_eq e p.2 (frame_mem e p) (coord_frame e p) x)

omit [e.IsLinear ℝ] in
theorem continuous_value (x : V) :
    Continuous fun p : {p : StructuredPlane d (EuclideanSpace ℝ (Fin d)) E V //
      p.point ∈ e.baseSet} => e ⟨p.1.point, p.1.equiv (p.1.plane.1.rangeRestrict x)⟩ :=
  e.continuousOn.comp_continuous ((continuous_apply x).comp
    (StructuredPlane.isEmbedding.continuous.snd.comp continuous_subtype_val))
    fun p => e.mem_source.2 p.2

/-- Over a trivialised part of the base the structured planes are the frames of `d` vectors. -/
def homeomorph : {p : StructuredPlane d (EuclideanSpace ℝ (Fin d)) E V // p.point ∈ e.baseSet} ≃ₜ
    e.baseSet × {v : Fin d → V // LinearIndependent ℝ v} where
  toFun p := (⟨p.1.point, p.2⟩, frame e p)
  invFun := ofFrame e
  left_inv p := by
    refine Subtype.ext (StructuredPlane.isEmbedding.injective (Prod.ext (spanPlane_eq
      (frame_mem e p)) (funext fun x => ?_)))
    refine e.injOn (e.mem_source.2 p.2) (e.mem_source.2 p.2)
      ((apply_value e (ofFrame e _) x).trans (.trans ?_ (apply_value e p x).symm))
    rw [frame_ofFrame]
    rfl
  right_inv q := Prod.ext rfl (frame_ofFrame e q)
  continuous_toFun := by
    refine .prodMk (.subtype_mk ?_ _) (.subtype_mk ?_ _)
    · exact (continuous_value e 0).fst.congr fun p => e.coe_fst' p.2
    · let b := stdOrthonormalBasis ℝ V
      have h (p : {p : StructuredPlane d (EuclideanSpace ℝ (Fin d)) E V // p.point ∈ e.baseSet}) :
          dualFrame (frame e p).1 = fun i => ∑ k,
            (e ⟨p.1.point, p.1.equiv (p.1.plane.1.rangeRestrict (b k))⟩).2 i • b k := by
        funext i
        rw [← b.sum_repr' (dualFrame (frame e p).1 i)]
        simp only [apply_value, real_inner_comm]
      have h' : Continuous fun p : {p : StructuredPlane d (EuclideanSpace ℝ (Fin d)) E V //
          p.point ∈ e.baseSet} => dualFrame (frame e p).1 := by
        simp only [h]
        exact continuous_pi fun i => continuous_finsetSum _ fun k _ =>
          ((PiLp.continuous_apply 2 _ i).comp (continuous_value e (b k)).snd).smul continuous_const
      exact (continuousOn_dualFrame.comp_continuous h' fun p =>
        linearIndependent_dualFrame (frame e p).2).congr fun p => dualFrame_dualFrame (frame e p).2
  continuous_invFun := by
    refine .subtype_mk (StructuredPlane.isEmbedding.continuous_iff.2
      (.prodMk (continuous_spanPlane.comp continuous_snd) (continuous_pi fun x => ?_))) _
    have h : Continuous fun q : e.baseSet × {v : Fin d → V // LinearIndependent ℝ v} =>
        (q.1.1, WithLp.toLp 2 fun i => ⟪dualFrame q.2.1 i, x⟫) :=
      (continuous_subtype_val.comp continuous_fst).prodMk ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i => ((continuous_apply i).comp
          (continuous_dualFrame.comp continuous_snd)).inner continuous_const))
    refine (e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous h fun q =>
      e.mem_target.2 q.1.2).congr fun q => ?_
    have h' := apply_value e (ofFrame e q) x
    rw [frame_ofFrame] at h'
    exact (congrArg e.toOpenPartialHomeomorph.symm h').symm.trans
      (e.toOpenPartialHomeomorph.left_inv (e.mem_source.2 q.1.2))

end Topology

/-- The structures for the trivial bundle over a point are the framings of the planes. -/
def framingHomeomorph : StructuredPlane d (EuclideanSpace ℝ (Fin d))
    (Trivial Unit (EuclideanSpace ℝ (Fin d))) V ≃ₜ {v : Fin d → V // LinearIndependent ℝ v} :=
  (Homeomorph.Set.univ _).symm.trans ((homeomorph (Trivial.trivialization Unit _)).trans
    ((Homeomorph.prodCongr (Homeomorph.Set.univ _) (.refl _)).trans (Homeomorph.punitProd _)))

theorem equiv_framingHomeomorph (p : StructuredPlane d (EuclideanSpace ℝ (Fin d))
    (Trivial Unit (EuclideanSpace ℝ (Fin d))) V) (i : Fin d)
    (h : (framingHomeomorph p).1 i ∈ p.plane.toSubmodule) :
    p.equiv ⟨_, h⟩ = EuclideanSpace.single i (1 : ℝ) :=
  coord_frame (Trivial.trivialization Unit _) ⟨p, trivial⟩ i

/-! ### Maps of structured planes -/

section Map

variable {F : Type*} {E : B → Type*} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)]

theorem eq_of_equiv_eq {p q : StructuredPlane d F E V}
    (h : p.plane.toSubmodule = q.plane.toSubmodule) (hpq : ∀ v hp hq,
      (⟨p.point, p.equiv ⟨v, hp⟩⟩ : TotalSpace F E) = ⟨q.point, q.equiv ⟨v, hq⟩⟩) : p = q := by
  have h' := plane_ext h
  refine StructuredPlane.isEmbedding.injective (Prod.ext h' (funext fun x => ?_))
  refine (hpq _ _ (h ▸ LinearMap.mem_range_self _ x)).trans ?_
  exact congrArg (fun v => TotalSpace.mk' F q.point (q.equiv v)) (Subtype.ext congr($(h').1 x))

variable [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

theorem mk_equiv_map {f : V →ₗ[ℝ] W} (hf : Function.Injective f) (p : StructuredPlane d F E V)
    {v : V} (hv : v ∈ p.plane.toSubmodule)
    (h : f v ∈ (StructuredPlane.map f hf p).plane.toSubmodule) :
    (⟨(StructuredPlane.map f hf p).point, (StructuredPlane.map f hf p).equiv ⟨f v, h⟩⟩ :
      TotalSpace F E) = ⟨p.point, p.equiv ⟨v, hv⟩⟩ :=
  congrArg (TotalSpace.mk' F p.point) (StructuredPlane.equiv_map f hf p ⟨v, hv⟩)

theorem map_id (p : StructuredPlane d F E V) :
    StructuredPlane.map .id Function.injective_id p = p :=
  eq_of_equiv_eq ((StructuredPlane.toSubmodule_map _ _ p).trans (Submodule.map_id _))
    fun _ h hv => mk_equiv_map Function.injective_id p hv h

theorem map_map {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    {f : V →ₗ[ℝ] W} (hf : Function.Injective f) {g : W →ₗ[ℝ] U} (hg : Function.Injective g)
    (p : StructuredPlane d F E V) :
    StructuredPlane.map g hg (StructuredPlane.map f hf p) =
      StructuredPlane.map (g ∘ₗ f) (hg.comp hf) p := by
  have h := StructuredPlane.toSubmodule_map f hf p
  refine eq_of_equiv_eq ?_ fun v hv hv' => ?_
  · rw [StructuredPlane.toSubmodule_map, h, StructuredPlane.toSubmodule_map, Submodule.map_comp]
  · obtain ⟨u, hu, rfl⟩ := (StructuredPlane.toSubmodule_map _ _ p).le hv'
    have h1 : f u ∈ (StructuredPlane.map f hf p).plane.toSubmodule := h ▸ ⟨u, hu, rfl⟩
    exact (mk_equiv_map hg _ h1 hv).trans ((mk_equiv_map hf p hu h1).trans
      (mk_equiv_map (f := g ∘ₗ f) (hg.comp hf) p hu hv').symm)

/-- The multiplication by `c` divides the structures by `c`. -/
theorem smul_equiv_map {c : ℝ} (hc : Function.Injective (c • .id : V →ₗ[ℝ] V))
    (p : StructuredPlane d F E V) {v : V} (hv : v ∈ p.plane.toSubmodule)
    (h : v ∈ (StructuredPlane.map (c • .id) hc p).plane.toSubmodule) :
    c • (StructuredPlane.map (c • .id) hc p).equiv ⟨v, h⟩ = p.equiv ⟨v, hv⟩ :=
  ((StructuredPlane.map (c • .id) hc p).equiv.map_smul c _).symm.trans
    (StructuredPlane.equiv_map _ hc p ⟨v, hv⟩)

/-- The map of a linear isomorphism is a homeomorphism. -/
def mapHomeomorph (f : V ≃ₗ[ℝ] W) : StructuredPlane d F E V ≃ₜ StructuredPlane d F E W where
  toFun := StructuredPlane.map f.toLinearMap f.injective
  invFun := StructuredPlane.map f.symm.toLinearMap f.symm.injective
  left_inv p := by
    refine (map_map f.injective f.symm.injective p).trans ?_
    simp only [LinearEquiv.comp_coe, LinearEquiv.self_trans_symm]
    exact map_id p
  right_inv p := by
    refine (map_map f.symm.injective f.injective p).trans ?_
    simp only [LinearEquiv.comp_coe, LinearEquiv.symm_trans_self]
    exact map_id p
  continuous_toFun := (StructuredPlane.map _ _).continuous
  continuous_invFun := (StructuredPlane.map _ _).continuous

theorem isEmbedding_map_isometry (f : V →ₗᵢ[ℝ] W) : Topology.IsEmbedding
    (StructuredPlane.map f.toLinearMap f.injective : StructuredPlane d F E V → _) := by
  let a := f.toContinuousLinearMap
  have h : Continuous fun q : StructuredPlane d F E W => (a.adjoint ∘L q.plane.1 ∘L a,
      fun v => (⟨q.point, q.equiv (q.plane.1.rangeRestrict (f v))⟩ : TotalSpace F E)) := by
    have hp : Continuous fun q : StructuredPlane d F E W => q.plane.1 :=
      continuous_subtype_val.comp StructuredPlane.isEmbedding.continuous.fst
    exact (continuous_const.clm_comp (hp.clm_comp continuous_const)).prodMk
      (continuous_pi fun v => (continuous_apply (f v)).comp
        StructuredPlane.isEmbedding.continuous.snd)
  refine .of_comp (StructuredPlane.map f.toLinearMap f.injective).continuous h ?_
  have hf (v : V) : a.adjoint (f v) = v := congr($(f.adjoint_comp_self) v)
  have hp (p : StructuredPlane d F E V) (v : V) :
      (StructuredPlane.map f.toLinearMap f.injective p).plane.1 (f v) = f (p.plane.1 v) := by
    obtain ⟨_, hP⟩ := isStarProjection_iff_eq_starProjection_range.1 p.plane.2.1
    refine (f.map_starProjection' p.plane.toSubmodule v).symm.trans (congrArg f ?_)
    exact congr($hP v).symm
  convert (Topology.IsEmbedding.subtypeVal.prodMap .id).comp
    (StructuredPlane.isEmbedding (d := d) (F := F) (E := E) (V := V)) using 1
  refine funext fun p => Prod.ext ?_ (funext fun v => ?_)
  · ext v
    exact (congrArg a.adjoint (hp p v)).trans (hf _)
  · have h1 : p.plane.1 v ∈ p.plane.toSubmodule := ⟨v, rfl⟩
    have h2 : f.toLinearMap (p.plane.1 v) ∈
        (StructuredPlane.map f.toLinearMap f.injective p).plane.toSubmodule :=
      (StructuredPlane.toSubmodule_map _ _ p).ge ⟨_, h1, rfl⟩
    refine Eq.trans (congrArg (fun u => TotalSpace.mk' F _ ((StructuredPlane.map _ _ p).equiv u))
      (Subtype.ext (hp p v) : _ = ⟨f.toLinearMap (p.plane.1 v), h2⟩)) ?_
    exact mk_equiv_map f.injective p h1 h2

theorem isEmbedding_map {f : V →ₗ[ℝ] W} (hf : Function.Injective f) :
    Topology.IsEmbedding (StructuredPlane.map f hf : StructuredPlane d F E V → _) := by
  let i : V ≃ₗᵢ[ℝ] f.range := (stdOrthonormalBasis ℝ V).equiv (stdOrthonormalBasis ℝ f.range)
    (finCongr (LinearMap.finrank_range_of_inj hf).symm)
  let j : V →ₗᵢ[ℝ] W := f.range.subtypeₗᵢ.comp i.toLinearIsometry
  let A : V ≃ₗ[ℝ] V := (LinearEquiv.ofInjective f hf).trans i.symm.toLinearEquiv
  have h : j.toLinearMap ∘ₗ A.toLinearMap = f := by
    ext v
    exact congrArg Subtype.val (i.apply_symm_apply (LinearEquiv.ofInjective f hf v))
  convert (isEmbedding_map_isometry j).comp (mapHomeomorph (d := d) (F := F) (E := E) A).isEmbedding
    using 1
  refine funext fun p => .trans ?_ (map_map A.injective j.injective p).symm
  simp only [h]

theorem mem_range_stabilise {N : ℕ}
    {q : StructuredPlane d F E (EuclideanSpace ℝ (Fin (N + 1)))} :
    q ∈ Set.range (StructuredPlane.stabilise N) ↔
      ∀ v ∈ q.plane.toSubmodule, v (Fin.last N) = 0 := by
  let f := (EuclideanSpace.stageInclusion N).toLinearMap
  have hf : Function.Injective f := (EuclideanSpace.stageInclusion N).injective
  constructor
  · rintro ⟨p, rfl⟩ v hv
    obtain ⟨u, -, rfl⟩ := (StructuredPlane.toSubmodule_map f hf p).le hv
    simp [f, EuclideanSpace.stageInclusion]
  · intro h
    have hL : (q.plane.toSubmodule.comap f).map f = q.plane.toSubmodule := by
      refine Submodule.map_comap_eq_of_le fun v hv => ⟨WithLp.toLp 2 fun i => v i.castSucc, ?_⟩
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [f, EuclideanSpace.stageInclusion, h v hv]
      · simp [f, EuclideanSpace.stageInclusion]
    let L := q.plane.toSubmodule.comap f
    let i := Submodule.equivMapOfInjective f hf L
    let p : StructuredPlane d F E (EuclideanSpace ℝ (Fin N)) :=
      { plane := ⟨L.starProjection, isStarProjection_starProjection, by
          rw [Submodule.range_starProjection, i.finrank_eq, hL]
          exact q.plane.2.2⟩
        point := q.point
        equiv := (LinearEquiv.ofEq _ _ L.range_starProjection).trans
          (i.trans ((LinearEquiv.ofEq _ _ hL).trans q.equiv)) }
    refine ⟨p, eq_of_equiv_eq ((StructuredPlane.toSubmodule_map f hf p).trans
      ((congrArg (Submodule.map f) L.range_starProjection).trans hL)) fun v hv hv' => ?_⟩
    obtain ⟨u, hu, rfl⟩ := (StructuredPlane.toSubmodule_map f hf p).le hv
    exact mk_equiv_map hf p hu hv

end Map

/-! ### Classes of pairs of frames -/

section Frames

open Matrix Topology Published.Bordism

variable {E : B → Type*} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]

variable (d E) in
/-- The frames of the fibres of a vector bundle. -/
def FrameBundle : Type _ :=
  Σ b, PlaneFrame d (E b)

instance : MulAction (GL (Fin d) ℝ) (FrameBundle d E) :=
  inferInstanceAs (MulAction _ (Σ b, PlaneFrame d (E b)))

variable [TopologicalSpace B] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin d)) E)]

instance : TopologicalSpace (FrameBundle d E) :=
  .induced (fun p => (p.1, fun i => (⟨p.1, p.2.1 i⟩ : TotalSpace (EuclideanSpace ℝ (Fin d)) E)))
    inferInstance

theorem isInducing_frameBundle : IsInducing fun p : FrameBundle d E =>
    (p.1, fun i => (⟨p.1, p.2.1 i⟩ : TotalSpace (EuclideanSpace ℝ (Fin d)) E)) :=
  .induced _

variable [∀ b, TopologicalSpace (E b)] [FiberBundle (EuclideanSpace ℝ (Fin d)) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin d)) E]

theorem span_frame (p : FrameBundle d E) : Submodule.span ℝ (Set.range p.2.1) = ⊤ := by
  let e := (trivializationAt (EuclideanSpace ℝ (Fin d)) E p.1).linearEquivAt ℝ p.1
    (mem_baseSet_trivializationAt _ E _)
  have := Module.Finite.equiv e.symm
  exact p.2.2.span_eq_top_of_card_eq_finrank' (by
    rw [Fintype.card_fin, e.finrank_eq, finrank_euclideanSpace_fin])

/-- The structured plane of a pair of frames: the vectors of the first one go to those of the second
one. -/
def ofPair (x : PlaneFrame d V × FrameBundle d E) :
    StructuredPlane d (EuclideanSpace ℝ (Fin d)) E V where
  plane := spanPlane x.1
  point := x.2.1
  equiv := (LinearEquiv.ofEq _ _ (toSubmodule_spanPlane x.1)).trans
    ((Module.Basis.span x.1.2).equiv (.mk x.2.2.2 (span_frame x.2).ge) (.refl _))

theorem equiv_ofPair (x : PlaneFrame d V × FrameBundle d E) (i : Fin d)
    (h : x.1.1 i ∈ (ofPair x).plane.toSubmodule) : (ofPair x).equiv ⟨x.1.1 i, h⟩ = x.2.2.1 i := by
  refine (congrArg ((Module.Basis.span x.1.2).equiv (.mk x.2.2.2 (span_frame x.2).ge) (.refl _))
    (Module.Basis.span_apply x.1.2 i).symm).trans ?_
  rw [Module.Basis.equiv_apply]
  exact Module.Basis.mk_apply _ _ _

theorem equiv_ofPair_rangeRestrict (x : PlaneFrame d V × FrameBundle d E) (v : V) :
    (ofPair x).equiv ((ofPair x).plane.1.rangeRestrict v) =
      Fintype.linearCombination ℝ x.2.2.1 fun i => ⟪dualFrame x.1.1 i, v⟫ := by
  have h (i : Fin d) : x.1.1 i ∈ (ofPair x).plane.toSubmodule :=
    toSubmodule_spanPlane x.1 ▸ Submodule.subset_span ⟨i, rfl⟩
  have hv : (ofPair x).plane.1.rangeRestrict v =
      ∑ i, ⟪dualFrame x.1.1 i, v⟫ • (⟨x.1.1 i, h i⟩ : (ofPair x).plane.toSubmodule) := by
    refine Subtype.ext ?_
    rw [Submodule.coe_sum]
    exact starProjection_span x.1.2 v
  rw [hv, map_sum]
  simp only [map_smul, equiv_ofPair]
  rfl

theorem mem_ofPair (x : PlaneFrame d V × FrameBundle d E) (i : Fin d) :
    x.1.1 i ∈ (ofPair x).plane.toSubmodule :=
  toSubmodule_spanPlane x.1 ▸ Submodule.subset_span ⟨i, rfl⟩

theorem ofPair_eq {q : StructuredPlane d (EuclideanSpace ℝ (Fin d)) E V} {b : PlaneFrame d V}
    {p : PlaneFrame d (E q.point)} (h : ∀ i, b.1 i = q.equiv.symm (p.1 i)) :
    ofPair (b, ⟨q.point, p⟩) = q := by
  have hb (i : Fin d) : b.1 i ∈ q.plane.toSubmodule := h i ▸ Subtype.prop _
  refine StructuredPlane.isEmbedding.injective (Prod.ext (spanPlane_eq hb)
    (funext fun v => congrArg (TotalSpace.mk q.point) ?_))
  refine (equiv_ofPair_rangeRestrict _ v).trans ((LinearEquiv.symm_apply_eq _).1 ?_)
  refine Subtype.ext (Eq.trans ?_ congr($(spanPlane_eq hb).1 v))
  refine Eq.trans ?_ (starProjection_span b.2 v).symm
  change (q.equiv.symm (∑ i, ⟪dualFrame b.1 i, v⟫ • p.1 i) : V) = _
  simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, ← h]

theorem continuous_ofPair : Continuous (ofPair : PlaneFrame d V × FrameBundle d E → _) := by
  refine StructuredPlane.isEmbedding.continuous_iff.2
    (.prodMk (continuous_spanPlane.comp continuous_fst) (continuous_pi fun v => ?_))
  have h : Continuous fun x : PlaneFrame d V × FrameBundle d E => (x.2.1,
      fun i => (⟨x.2.1, x.2.2.1 i⟩ : TotalSpace (EuclideanSpace ℝ (Fin d)) E)) :=
    isInducing_frameBundle.continuous.comp continuous_snd
  refine (continuous_linearMap_apply (Pi.basisFun ℝ (Fin d)) h.fst
    (L := fun x => Fintype.linearCombination ℝ x.2.2.1) (fun i => ?_)
    (u := fun x i => ⟪dualFrame x.1.1 i, v⟫) (continuous_pi fun i => ?_)).congr fun x =>
      congrArg (TotalSpace.mk' _ x.2.1) (equiv_ofPair_rangeRestrict x v).symm
  · simpa [Function.comp_def] using (continuous_apply i).comp h.snd
  · exact ((continuous_apply i).comp (continuous_dualFrame.comp continuous_fst)).inner
      continuous_const

/-- The frame of a fibre that a trivialisation gives. -/
def bundleFrame (e : Trivialization (EuclideanSpace ℝ (Fin d)) (π (EuclideanSpace ℝ (Fin d)) E))
    [e.IsLinear ℝ] (b : e.baseSet) : FrameBundle d E :=
  ⟨b, fun i => (e.linearEquivAt ℝ b b.2).symm (EuclideanSpace.single i 1), by
    have h := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.linearIndependent.map'
      (e.linearEquivAt ℝ b b.2).symm.toLinearMap (LinearMap.ker_eq_bot.2 (LinearEquiv.injective _))
    simpa [Function.comp_def] using h⟩

omit [∀ b, TopologicalSpace (E b)] [FiberBundle (EuclideanSpace ℝ (Fin d)) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin d)) E] in
theorem continuous_bundleFrame
    (e : Trivialization (EuclideanSpace ℝ (Fin d)) (π (EuclideanSpace ℝ (Fin d)) E))
    [e.IsLinear ℝ] : Continuous (bundleFrame (E := E) e) := by
  refine isInducing_frameBundle.continuous_iff.2
    (continuous_subtype_val.prodMk (continuous_pi fun i => ?_))
  refine (e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
    (f := fun b : e.baseSet => (b.1, EuclideanSpace.single i (1 : ℝ)))
    (continuous_subtype_val.prodMk continuous_const) fun b => e.mem_target.2 b.2).congr fun b =>
      (e.mk_symm b.2 _).symm

theorem ofPair_frame
    (e : Trivialization (EuclideanSpace ℝ (Fin d)) (π (EuclideanSpace ℝ (Fin d)) E)) [e.IsLinear ℝ]
    (p : {p : StructuredPlane d (EuclideanSpace ℝ (Fin d)) E V // p.point ∈ e.baseSet}) :
    ofPair (frame e p, bundleFrame e ⟨p.1.point, p.2⟩) = p :=
  ofPair_eq fun _ => rfl

theorem isQuotientMap_ofPair :
    IsQuotientMap (ofPair : PlaneFrame d V × FrameBundle d E → _) := by
  have h (p : StructuredPlane d (EuclideanSpace ℝ (Fin d)) E V) :=
    mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin d)) E p.point
  refine ⟨.of_isOpen_preimage_iff_isOpen fun U => ⟨fun hU => isOpen_iff_mem_nhds.2 fun p hp => ?_,
    fun hU => hU.preimage continuous_ofPair⟩, fun p => ⟨_, ofPair_frame _ ⟨p, h p⟩⟩⟩
  let e := trivializationAt (EuclideanSpace ℝ (Fin d)) E p.point
  have hs : Continuous fun q : {q : StructuredPlane d (EuclideanSpace ℝ (Fin d)) E V //
      q.point ∈ e.baseSet} => (frame e q, bundleFrame e ⟨q.1.point, q.2⟩) :=
    (homeomorph e).continuous.snd.prodMk
      ((continuous_bundleFrame e).comp (homeomorph e).continuous.fst)
  have hb : Continuous fun q : StructuredPlane d (EuclideanSpace ℝ (Fin d)) E V => q.point :=
    (FiberBundle.continuous_proj _ E).comp
      ((continuous_apply 0).comp StructuredPlane.isEmbedding.continuous.snd)
  filter_upwards [((e.open_baseSet.preimage hb).isOpenMap_subtype_val _ (hU.preimage hs)).mem_nhds
    ⟨⟨p, h p⟩, (congrArg (· ∈ U) (ofPair_frame e ⟨p, h p⟩)).mpr hp, rfl⟩]
  rintro _ ⟨q, hq, rfl⟩
  exact (congrArg (· ∈ U) (ofPair_frame e q)).mp hq

theorem symm_ofPair (x : PlaneFrame d V × FrameBundle d E) (i : Fin d) :
    x.1.1 i = (ofPair x).equiv.symm (x.2.2.1 i) :=
  congrArg Subtype.val ((LinearEquiv.eq_symm_apply _).2 (equiv_ofPair x i (mem_ofPair x i)))

theorem ofPair_smul (g : GL (Fin d) ℝ) (x : PlaneFrame d V × FrameBundle d E) :
    ofPair (g • x) = ofPair x := by
  have h {q : StructuredPlane d (EuclideanSpace ℝ (Fin d)) E V} {b : PlaneFrame d V}
      {p : PlaneFrame d (E q.point)} (h : ∀ i, b.1 i = q.equiv.symm (p.1 i)) (j : Fin d) :
      (g • b).1 j = q.equiv.symm ((g • p).1 j) := by
    change ∑ i, (g⁻¹).1 i j • b.1 i = q.equiv.symm (∑ i, (g⁻¹).1 i j • p.1 i)
    simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, ← h]
  exact ofPair_eq (h (symm_ofPair x))

theorem ofPair_left_injective {b c : PlaneFrame d V} {p : FrameBundle d E}
    (h : ofPair (b, p) = ofPair (c, p)) : b = c := by
  refine Subtype.ext (funext fun i => ?_)
  obtain ⟨h1, h2⟩ : ∃ h : b.1 i ∈ (ofPair (c, p)).plane.toSubmodule,
      (⟨_, (ofPair (c, p)).equiv ⟨b.1 i, h⟩⟩ : TotalSpace (EuclideanSpace ℝ (Fin d)) E) =
        ⟨p.1, p.2.1 i⟩ :=
    h ▸ ⟨mem_ofPair (b, p) i, congrArg (TotalSpace.mk p.1) (equiv_ofPair (b, p) i _)⟩
  have h3 := TotalSpace.mk_injective p.1 h2
  exact congrArg Subtype.val ((ofPair (c, p)).equiv.injective
    (h3.trans (equiv_ofPair (c, p) i (mem_ofPair (c, p) i)).symm))

theorem exists_smul_eq {x y : PlaneFrame d V × FrameBundle d E} (h : ofPair x = ofPair y) :
    ∃ g : GL (Fin d) ℝ, g • y = x := by
  obtain ⟨b, z, p⟩ := x
  obtain ⟨c, w, q⟩ := y
  obtain rfl : z = w := congrArg StructuredPlane.point h
  obtain ⟨g, rfl⟩ := Published.Bordism.StructuredPlaneSanity.exists_smul_eq q p
    ((span_frame ⟨z, q⟩).trans (span_frame ⟨z, p⟩).symm)
  exact ⟨g, Prod.ext (ofPair_left_injective ((ofPair_smul g (c, ⟨z, q⟩)).trans h.symm)) rfl⟩

/-- The structured planes for a vector bundle of rank `d` are the classes of the pairs of a frame of
a plane and a frame of a fibre. -/
def structuredPlanesHomeomorph : structuredPlanes d (FrameBundle d E) V ≃ₜ
    StructuredPlane d (EuclideanSpace ℝ (Fin d)) E V :=
  (Equiv.ofBijective (Quotient.lift ofPair (by
    rintro _ x ⟨g, rfl⟩
    exact ofPair_smul g x)) ⟨by
      rintro ⟨x⟩ ⟨y⟩ h
      exact Quotient.sound (exists_smul_eq h), fun p => by
      obtain ⟨x, rfl⟩ := isQuotientMap_ofPair.surjective p
      exact ⟨Quotient.mk _ x, rfl⟩⟩).toHomeomorph fun U =>
    isQuotientMap_quotient_mk'.isOpen_preimage.symm.trans isQuotientMap_ofPair.isOpen_preimage

theorem structuredPlanesHomeomorph_mk (b : PlaneFrame d V) (p : FrameBundle d E) :
    structuredPlanesHomeomorph (structuredPlanes.mk b p) = ofPair (b, p) :=
  rfl

/-- The maps of both descriptions agree. -/
theorem structuredPlanesHomeomorph_map {f : V →ₗ[ℝ] W} (hf : Function.Injective f)
    (c : structuredPlanes d (FrameBundle d E) V) :
    structuredPlanesHomeomorph (structuredPlanes.map f hf c) =
      StructuredPlane.map f hf (structuredPlanesHomeomorph c) := by
  obtain ⟨x⟩ := c
  let q := StructuredPlane.map f hf (ofPair x)
  have h (i : Fin d) : f (x.1.1 i) ∈ q.plane.toSubmodule :=
    (StructuredPlane.toSubmodule_map f hf (ofPair x)).ge ⟨_, mem_ofPair x i, rfl⟩
  have h1 (i : Fin d) : (⟨f (x.1.1 i), h i⟩ : q.plane.toSubmodule) = q.equiv.symm (x.2.2.1 i) :=
    (LinearEquiv.eq_symm_apply _).2 ((StructuredPlane.equiv_map f hf (ofPair x)
      ⟨_, mem_ofPair x i⟩).trans (equiv_ofPair x i _))
  exact ofPair_eq (q := q) (b := x.1.map f hf) fun i => congrArg Subtype.val (h1 i)

end Frames

/-! ### Structures given by a map to the Grassmannian -/

section Theta

open CobordismProgram

variable {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}

/-- A point has a plane of `ℝ^N` with the identity as its structure exactly when its plane lies in
`ℝ^N`. -/
theorem exists_identity_iff {x : X} {N : ℕ} :
    (∃ p : StructuredPlane d (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)
      (EuclideanSpace ℝ (Fin N)), p.point = x ∧
        ∀ v, (p.equiv v).vec = TopCat.finiteCoordinates N v) ↔ x ∈ MadsenTillmann.stage θ N := by
  constructor
  · rintro ⟨p, rfl, h⟩ w hw
    exact ⟨p.equiv.symm ⟨w, hw⟩, (h _).symm.trans (congrArg TangentialFibre.vec
      (p.equiv.apply_symm_apply ⟨w, hw⟩))⟩
  · intro hx
    let f := TopCat.finiteCoordinates N
    let L := (θ x).1.comap f
    have hL : L.map f = (θ x).1 := Submodule.map_comap_eq_of_le hx
    let i := Submodule.equivMapOfInjective f (TopCat.finiteCoordinates_injective N) L
    refine ⟨⟨⟨L.starProjection, isStarProjection_starProjection, ?_⟩, x,
      (LinearEquiv.ofEq _ _ L.range_starProjection).trans (i.trans (LinearEquiv.ofEq _ _ hL))⟩, rfl,
      fun v => rfl⟩
    rw [Submodule.range_starProjection, i.finrank_eq, hL]
    exact TangentialFibre.finrank_eq x

theorem finiteCoordinates_stageInclusion (N : ℕ) (u : EuclideanSpace ℝ (Fin N)) :
    TopCat.finiteCoordinates (N + 1) (EuclideanSpace.stageInclusion N u) =
      TopCat.finiteCoordinates N u := by
  ext i
  rw [TopCat.finiteCoordinates_apply, TopCat.finiteCoordinates_apply]
  rcases lt_trichotomy i N with h | rfl | h
  · rw [dif_pos h, dif_pos (h.trans N.lt_succ_self)]
    exact Fin.snoc_castSucc (α := fun _ => ℝ) 0 (fun i => u i) ⟨i, h⟩
  · rw [dif_neg (lt_irrefl i), dif_pos i.lt_succ_self]
    exact Fin.snoc_last (α := fun _ => ℝ) 0 fun i => u i
  · rw [dif_neg h.not_gt, dif_neg (by omega)]

/-- The identity structure stabilises to the identity structure. -/
theorem vec_equiv_stabilise {N : ℕ} (p : StructuredPlane d (EuclideanSpace ℝ (Fin d))
    (TangentialFibre θ) (EuclideanSpace ℝ (Fin N)))
    (h : ∀ v, (p.equiv v).vec = TopCat.finiteCoordinates N v)
    (v : EuclideanSpace ℝ (Fin (N + 1)))
    (hv : v ∈ (StructuredPlane.stabilise N p).plane.toSubmodule) :
    ((StructuredPlane.stabilise N p).equiv ⟨v, hv⟩).vec = TopCat.finiteCoordinates (N + 1) v := by
  obtain ⟨u, hu, rfl⟩ := (StructuredPlane.toSubmodule_map _ _ p).le hv
  have h1 := StructuredPlane.equiv_map _ (EuclideanSpace.stageInclusion N).injective p ⟨u, hu⟩
  have h2 := finiteCoordinates_stageInclusion N u
  exact (congrArg TangentialFibre.vec h1).trans ((h ⟨u, hu⟩).trans h2.symm)

end Theta

/-! ### Dimensions -/

section Dimension

variable {F : Type*} {E : B → Type*} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]

theorem finrank_fibre (p : StructuredPlane d F E V) : Module.finrank ℝ (E p.point) = d :=
  p.equiv.finrank_eq.symm.trans p.plane.2.2

theorem isEmpty_of_lt (h : Module.finrank ℝ V < d) : IsEmpty (StructuredPlane d F E V) :=
  ⟨fun p => h.not_ge (p.plane.2.2 ▸ Submodule.finrank_le _)⟩

end Dimension

end

end Published2.ThetaGrassmannianSanity
