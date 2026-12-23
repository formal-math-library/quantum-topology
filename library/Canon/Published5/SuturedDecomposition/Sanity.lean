/-
Tests for components of decompositions and for taut decompositions of sutured manifolds.
-/
import Canon.Lemmas.Checks.SuturedTori
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.Surface.Annulus
import Canon.Lemmas.Topology.SumComponent
import Canon.Models.Published5.SuturedDecomposition.Closed
import Canon.Models.Published5.SuturedDecomposition.Cylinder
import Canon.Models.Published5.SuturedDecomposition.MiddleDisc
import Canon.Published5.SuturedDecomposition
import Canon.Manifold.Orientation.Sanity
import Canon.Sutured.Basic.Sanity
import Canon.Sutured.DecomposingSurface.Sanity

/-!
# Tests for taut decompositions

The ball with one suture is cut by a product disc into two such balls.  Each of them is a piece of
the decomposition, which is taut; the pair of them is not a piece, not being connected, and cut
along the empty surface the ball has no piece but itself, with its suture.  The equatorial disc
with its rim in `R₊` also decomposes a taut ball into two taut ones, but the decomposition is not
taut: the surface is not reduced.
-/

namespace Published5.SuturedDecomposition.Test

open Function Set Topology Manifold Sutured Sutured.Test
open scoped Manifold ContDiff

section Components

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}

/-- A connected sutured manifold is the only component of itself. -/
theorem isComponent_refl [ConnectedSpace M] (γ : SuturedManifold o) : IsComponent γ γ := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  exact ⟨id, id, (Diffeomorph.refl (𝓡∂ 3) M ∞).isLocalDiffeomorph, injective_id,
    o.preserves_id_self, ⟨x, by rw [range_id, PreconnectedSpace.connectedComponent_eq_univ]⟩,
    fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

/-- A component is connected. -/
theorem connectedSpace_of_isComponent {γ' : SuturedManifold o'} {γ : SuturedManifold o}
    (h : IsComponent γ' γ) : ConnectedSpace M' := by
  obtain ⟨f, -, hf, hi, -, ⟨x, hx⟩, -⟩ := h
  have he : IsOpenEmbedding f :=
    .of_continuous_injective_isOpenMap hf.contMDiff.continuous hi hf.isLocalHomeomorph.isOpenMap
  obtain ⟨y, -⟩ : x ∈ range f := hx ▸ mem_connectedComponent
  have : PreconnectedSpace M' := ⟨he.isInducing.isPreconnected_image.1 (by
    rw [image_univ, hx]; exact isPreconnected_connectedComponent)⟩
  exact ⟨⟨y⟩⟩

/-- A piece is connected. -/
theorem connectedSpace_of_isPiece {γ : SuturedManifold o} {S : DecomposingSurface γ}
    {γ' : SuturedManifold o'} (h : IsPiece S γ') : ConnectedSpace M' := by
  obtain ⟨_, _, _, _, _, _, _, _, -, h⟩ := h
  exact connectedSpace_of_isComponent h

/-- Cut along the empty surface, a connected sutured manifold is a piece. -/
theorem isPiece_emptySurface [ConnectedSpace M] (γ : SuturedManifold o) :
    IsPiece (Checks.SuturedTori.emptySurface γ) γ :=
  ⟨M, _, _, inferInstance, inferInstance, inferInstance, o, γ,
    Checks.SuturedTori.isDecomposition_emptySurface γ, isComponent_refl γ⟩

/-- Conversely, it is the only piece: cutting along the empty surface changes neither the annuli and
tori nor `R₊` and `R₋`. -/
theorem exists_homeomorph_of_isPiece_emptySurface [ConnectedSpace M] {γ : SuturedManifold o}
    {γ' : SuturedManifold o'} (h : IsPiece (Checks.SuturedTori.emptySurface γ) γ') :
    ∃ f : M' ≃ₜ M, f ⁻¹' (γ.annuli ∪ γ.tori) = γ'.annuli ∪ γ'.tori ∧
      f ⁻¹' γ.rPlus = γ'.rPlus ∧ f ⁻¹' γ.rMinus = γ'.rMinus := by
  obtain ⟨N, _, _, _, _, _, p, δ, ⟨h, he, hr, -, -, d, -, -, -, -, hA, hp, hm⟩, g, -, hg, hgi, -,
    ⟨x, hx⟩, -, ga, gt, gp, gm⟩ := h
  have ht (s : Set ((Checks.SuturedTori.emptySurface γ).Surface × ℝ)) :
      (Checks.SuturedTori.emptySurface γ).tube '' s = ∅ :=
    eq_empty_of_forall_notMem fun _ ⟨p, _, _⟩ => p.1.elim
  have hcut : (Checks.SuturedTori.emptySurface γ).cut = univ :=
    (congrArg _ (ht _)).trans compl_empty
  have hside (σ : ℤˣ) : (Checks.SuturedTori.emptySurface γ).side σ = ∅ := ht _
  have hd : range d = ∅ := range_eq_empty_iff.2 ⟨fun z => by simpa [hside] using z.1.2⟩
  rw [hd, hcut, inter_univ, union_empty] at hA hp hm
  rw [hside, inter_univ, union_empty] at hp hm
  rw [Checks.SuturedTori.closure_sdiff_annuli γ (one_mul 1) γ.isClosed_rPlus subset_union_left
    fun i p => by rw [γ.mem_rPlus_iff, one_mul]] at hp
  rw [Checks.SuturedTori.closure_sdiff_annuli γ (σ := -1) (by norm_num) γ.isClosed_rMinus
    subset_union_right fun i p => by rw [γ.mem_rMinus_iff, neg_one_mul, le_neg]] at hm
  have hs : Surjective h := range_eq_univ.1 (hr.trans hcut)
  have : PreconnectedSpace N := ⟨he.isInducing.isPreconnected_image.1 (by
    rw [image_univ, hs.range_eq]; exact isPreconnected_univ)⟩
  have hgs : Surjective g := range_eq_univ.1 (by
    rw [hx, PreconnectedSpace.connectedComponent_eq_univ])
  have hc : Continuous (h ∘ g) := he.continuous.comp hg.contMDiff.continuous
  refine ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (h ∘ g) ⟨he.injective.comp hgi, hs.comp hgs⟩) hc, ?_, ?_, ?_⟩
  · rw [← hA]
    change (h ∘ g) ⁻¹' _ = _
    rw [preimage_comp, preimage_image_eq _ he.injective, preimage_union, ga, gt]
  · rw [← hp]
    change (h ∘ g) ⁻¹' _ = _
    rw [preimage_comp, preimage_image_eq _ he.injective, gp]
  · rw [← hm]
    change (h ∘ g) ⁻¹' _ = _
    rw [preimage_comp, preimage_image_eq _ he.injective, gm]

end Components

section Balls

variable {a e a' e' : ℝ} (h : a < e) (h' : a' < e')

/-- The first of two balls is a component of their disjoint union. -/
theorem isComponent_inl : IsComponent (bandBall h) (bandPair h h') := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (ClosedBall 3))
  refine ⟨Sum.inl, fun _ => (0 : Fin 2), isLocalDiffeomorphAt_inl, Sum.inl_injective,
    Orientation.preserves_inl _ _, ⟨Sum.inl x, ?_⟩, fun _ _ => rfl, ?_, rfl, ?_, ?_⟩
  · rw [connectedComponent_sumInl, PreconnectedSpace.connectedComponent_eq_univ, image_univ]
  · ext x; simp [annuli_bandPair]
  · ext x; simp [bandPair]
  · ext x; simp [bandPair]

/-- So is the second. -/
theorem isComponent_inr : IsComponent (bandBall h') (bandPair h h') := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (ClosedBall 3))
  refine ⟨Sum.inr, fun _ => (1 : Fin 2), isLocalDiffeomorphAt_inr, Sum.inr_injective,
    Orientation.preserves_inr _ _, ⟨Sum.inr x, ?_⟩, fun _ _ => rfl, ?_, rfl, ?_, ?_⟩
  · rw [connectedComponent_sumInr, PreconnectedSpace.connectedComponent_eq_univ, image_univ]
  · ext x; simp [annuli_bandPair]
  · ext x; simp [bandPair]
  · ext x; simp [bandPair]

end Balls

/-- A ball cut off by a product disc is a piece. -/
theorem isPiece_meridianDisc :
    IsPiece meridianDisc (bandBall (show (-1 : ℝ) < 1 by norm_num)) :=
  ⟨_, _, _, _, _, _, _, _, isDecomposition_meridianDisc, isComponent_inl _ _⟩

/-- The two balls together are not a piece. -/
theorem not_isPiece_productPair : ¬ IsPiece meridianDisc productPair := fun h => by
  have := connectedSpace_of_isPiece h
  obtain ⟨x⟩ := (inferInstance : Nonempty (ClosedBall 3))
  have hx : (Sum.inr x : ClosedBall 3 ⊕ ClosedBall 3) ∈ connectedComponent (Sum.inl x) := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial
  rw [connectedComponent_sumInl] at hx
  simp at hx

/-- So the result of a decomposition need not be a piece. -/
theorem exists_isDecomposition_and_not_isPiece :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (S : DecomposingSurface γ)
      (X' : Type) (_ : TopologicalSpace X') (_ : ChartedSpace (EuclideanHalfSpace 3) X')
      (_ : IsManifold (𝓡∂ 3) ∞ X') (_ : CompactSpace X') (_ : T2Space X')
      (o' : Manifold.Orientation (𝓡∂ 3) X') (γ' : SuturedManifold o'),
      S.IsDecomposition γ' ∧ ¬ IsPiece S γ' :=
  ⟨_, _, _, inferInstance, inferInstance, inferInstance, _, _, meridianDisc,
    _, _, _, inferInstance, inferInstance, inferInstance, _, _, isDecomposition_meridianDisc,
    not_isPiece_productPair⟩

/-- The `R₊` of a piece comes from the `R₊` of the manifold: the ball whose boundary is `R₊` is a
piece of itself. -/
theorem exists_isPiece_of_rMinus_eq_empty :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (S : DecomposingSurface γ),
      γ.rPlus.Nonempty ∧ γ.rMinus = ∅ ∧ IsEmpty S.Surface ∧ IsPiece S γ :=
  ⟨_, _, _, inferInstance, inferInstance, inferInstance, _, ballNoSuture,
    Checks.SuturedTori.emptySurface _, ⟨_, pole_mem_rPlus_ballNoSuture⟩, rfl,
    inferInstanceAs (IsEmpty Empty), isPiece_emptySurface _⟩

/-- So the ball whose boundary is `R₊` is no piece of the ball with one suture. -/
theorem not_isPiece_ballNoSuture :
    ¬ IsPiece (Checks.SuturedTori.emptySurface ballSutured) ballNoSuture := fun h => by
  obtain ⟨f, hf, -⟩ := exists_homeomorph_of_isPiece_emptySurface h
  have h1 : ballSutured.collar ⟨0, Nat.one_pos⟩ (1, 0) ∈ ballSutured.annuli :=
    mem_iUnion.2 ⟨_, _, by simp, rfl⟩
  obtain ⟨y, hy⟩ := f.surjective (ballSutured.collar ⟨0, Nat.one_pos⟩ (1, 0))
  have h2 : y ∈ ballNoSuture.annuli ∪ ballNoSuture.tori := hf ▸ Or.inl (hy ▸ h1)
  rw [annuli_ballNoSuture, empty_union] at h2
  exact h2

/-- So of two sutured manifolds with one underlying manifold only one may be a piece. -/
theorem exists_not_isPiece_of_empty :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ γ' : SuturedManifold o) (S : DecomposingSurface γ),
      IsEmpty S.Surface ∧ IsPiece S γ ∧ ¬ IsPiece S γ' :=
  ⟨_, _, _, inferInstance, inferInstance, inferInstance, _, ballSutured, ballNoSuture,
    Checks.SuturedTori.emptySurface _, inferInstanceAs (IsEmpty Empty), isPiece_emptySurface _,
    not_isPiece_ballNoSuture⟩

/-! ### Reduced surfaces -/

theorem isEmbedding_rimPoint : IsEmbedding rimPoint := by
  have hc : Continuous rimPoint := Continuous.subtype_mk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i
      exacts [Complex.continuous_re.comp continuous_subtype_val,
        Complex.continuous_im.comp continuous_subtype_val])) _
  refine (hc.isClosedEmbedding fun z w h => ?_).isEmbedding
  have h' := congrArg ClosedBall.val h
  exact Subtype.ext (Complex.ext (congrFun (congrArg WithLp.ofLp h') 0)
    (congrFun (congrArg WithLp.ofLp h') 1))

theorem norm_rimPoint (z : Circle) : ‖(rimPoint z).val‖ = 1 :=
  (norm_slice_eq_one_iff (rimPoint z, 0)).1 (by rw [slice_rimPoint]; exact norm_bandPoint _)

/-- The closed disc in the plane and in the complex numbers. -/
theorem nonempty_homeomorph_disc : Nonempty (ClosedBall 2 ≃ₜ Metric.closedBall (0 : ℂ) 1) :=
  ⟨Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.subtype fun x => by
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff]
    exact (congrArg (· ≤ 1) (Complex.orthonormalBasisOneI.repr.symm.norm_map x)).to_iff.symm⟩

section Disc

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ} {f : ClosedBall 2 → M} (hf : IsEmbedding f)
  (hS : S.carrier = range f) (hb : ∀ x, f x ∈ (𝓡∂ 3).boundary M ↔ ‖x.val‖ = 1)

include hS hb in
/-- The rim of a disc. -/
theorem rim_eq : S.carrier ∩ (𝓡∂ 3).boundary M = range (f ∘ rimPoint) := by
  rw [hS]
  ext y
  constructor
  · rintro ⟨⟨x, rfl⟩, hx⟩
    obtain ⟨z, hz⟩ := exists_circle_eq ((hb x).1 hx)
    exact ⟨z, congrArg f (ClosedBall.ext hz.symm)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨mem_range_self _, (hb _).2 (norm_rimPoint z)⟩

include hf hS hb in
/-- A disc whose rim leaves `R(γ)` is reduced. -/
theorem isReduced_of_disc {z₀ : Circle} (h₀ : f (rimPoint z₀) ∉ γ.surfaceR) : IsReduced S := by
  have hrim := rim_eq hS hb
  have : PreconnectedSpace Circle :=
    Circle.exp_surjective.denseRange.preconnectedSpace Circle.exp.continuous
  have hfr := hf.comp isEmbedding_rimPoint
  refine ⟨fun x hx _ h => h₀ (h ⟨?_, (hrim.ge (mem_range_self z₀)).2⟩), fun y hy h => h₀ ?_⟩
  · rw [hS] at hx ⊢
    rw [(isPreconnected_range hf.continuous).connectedComponentIn hx]
    exact mem_range_self _
  · rw [hrim] at hy h
    rw [(isPreconnected_range hfr.continuous).connectedComponentIn hy] at h
    have h1 := (h.image IsEmbedding.subtypeVal).isSimpleClosedCurve
    have h2 := Surface.Annulus.eq_of_subset ⟨_, hfr, rfl⟩ h1 (image_preimage_subset _ _)
    obtain ⟨w, -, hw⟩ := h2.ge (mem_range_self z₀)
    exact (hw ▸ w.2 : (f ∘ rimPoint) z₀ ∈ γ.surfaceR)

include hf hS hb in
/-- A disc with its rim in `R(γ)` is not reduced. -/
theorem not_isReduced_of_disc (h : ∀ z, f (rimPoint z) ∈ γ.surfaceR) : ¬ IsReduced S := by
  intro hr
  obtain ⟨e⟩ := nonempty_homeomorph_disc
  obtain ⟨x⟩ := (inferInstance : Nonempty (ClosedBall 2))
  have hx : f x ∈ S.carrier := hS ▸ mem_range_self x
  have hC : connectedComponentIn S.carrier (f x) = range f := by
    rw [hS] at hx ⊢
    exact (isPreconnected_range hf.continuous).connectedComponentIn hx
  refine hr.1 (f x) hx ⟨(Homeomorph.setCongr hC).trans (hf.toHomeomorph.symm.trans e)⟩ ?_
  rw [hC, ← hS, rim_eq hS hb]
  rintro _ ⟨z, rfl⟩
  exact h z

include hf hS in
/-- A disc is incompressible. -/
theorem isPi1Injective_of_disc : Manifold3.IsPi1Injective S.carrier := by
  obtain ⟨e⟩ := nonempty_homeomorph_disc
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace S.carrier :=
    ((Homeomorph.setCongr hS).trans (hf.toHomeomorph.symm.trans e)).contractibleSpace
  exact Manifold3.isPi1Injective_of_simplyConnectedSpace

end Disc

/-- The product disc of the ball is reduced: its rim crosses the suture. -/
theorem isReduced_meridianDisc : IsReduced meridianDisc :=
  isReduced_of_disc (f := fun x => meridianMap (x, 0))
    (isOpenEmbedding_meridianMap.isEmbedding.comp (isEmbedding_prodMkLeft 0)) (by
      ext q; simp [DecomposingSurface.carrier, meridianDisc]) (fun x => by
      rw [meridianMap_mem_boundary_iff, ClosedBall.boundary_eq]; rfl) (z₀ := 1) (by
      have h2 : (meridianMap (rimPoint 1, 0)).val 2 = 0 := by simp [meridianMap_zero, rimPoint]
      have hp : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
      rintro (⟨-, h⟩ | ⟨-, h⟩) <;> rw [h2, mul_zero] at h <;> linarith)

/-- The equatorial disc is reduced: its rim is the suture. -/
theorem isReduced_equatorSurface : IsReduced equatorSurface :=
  isReduced_of_disc (f := fun x => sliceMap 2⁻¹ 0 (x, 0))
    ((isOpenEmbedding_sliceMap (by norm_num) 0).isEmbedding.comp (isEmbedding_prodMkLeft 0)) (by
      ext q; simp [DecomposingSurface.carrier, equatorSurface]) (fun x => by
      rw [sliceMap_mem_boundary_iff, ClosedBall.boundary_eq]; rfl) (z₀ := 1) (by
      have h0 : sliceMap 2⁻¹ 0 (rimPoint 1, 0) = band (1, 0) := by
        simp [sliceMap, slice_rimPoint]
      rw [h0]
      rintro (h | h)
      · linarith [(band_mem_cap_one _).1 h]
      · linarith [(band_mem_cap_neg _).1 h])

/-- So a disc may have its boundary in the annuli. -/
theorem exists_isReduced_disc_of_subset_annuli :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (S : DecomposingSurface γ),
      Nonempty (S.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧
        S.carrier ∩ (𝓡∂ 3).boundary X ⊆ γ.annuli ∧ IsReduced S := by
  let f : ClosedBall 2 → ClosedBall 3 := fun x => sliceMap 2⁻¹ 0 (x, 0)
  have hf : IsEmbedding f :=
    (isOpenEmbedding_sliceMap (by norm_num) 0).isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hS : equatorSurface.carrier = range f := by
    ext q; simp [DecomposingSurface.carrier, equatorSurface, f]
  obtain ⟨e⟩ := nonempty_homeomorph_disc
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, _, _, equatorSurface,
    ⟨(Homeomorph.setCongr hS).trans (hf.toHomeomorph.symm.trans e)⟩, ?_, isReduced_equatorSurface⟩
  rw [rim_eq hS fun x => by rw [sliceMap_mem_boundary_iff, ClosedBall.boundary_eq]; rfl]
  rintro _ ⟨z, rfl⟩
  exact mem_iUnion.2 ⟨⟨0, Nat.one_pos⟩, (z, 0), by simp, by simp [f, sliceMap, slice_rimPoint]; rfl⟩

/-- The equatorial disc with its rim in `R₊` is not reduced. -/
theorem not_isReduced_lowDisc : ¬ IsReduced lowDisc :=
  not_isReduced_of_disc (f := fun x => sliceMap 2⁻¹ 0 (x, 0))
    ((isOpenEmbedding_sliceMap (by norm_num) 0).isEmbedding.comp (isEmbedding_prodMkLeft 0)) (by
      ext q; simp [DecomposingSurface.carrier, lowDisc]) (fun x => by
      rw [sliceMap_mem_boundary_iff, ClosedBall.boundary_eq]; rfl) fun z => Or.inl
        (sliceMap_strata_low (by
          rw [ClosedBall.boundary_eq]
          exact norm_rimPoint z) (t := 0) (by norm_num)).1

/-- A disc with its rim in an annulus of `R(γ)` is not reduced, though the rim bounds no disc
there. -/
theorem not_isReduced_middleDisc : ¬ IsReduced middleDisc :=
  not_isReduced_of_disc (f := fun x => narrowMap 1 0 (x, 0))
    ((isOpenEmbedding_narrowMap 1 0).isEmbedding.comp (isEmbedding_prodMkLeft 0)) (by
      ext q; simp [DecomposingSurface.carrier, middleDisc]) (fun x => by
      rw [narrowMap_mem_boundary_iff, ClosedBall.boundary_eq]; rfl) fun z => Or.inr
        (narrowMap_strata (by
          rw [ClosedBall.boundary_eq]
          exact norm_rimPoint z) 0).1

/-- A surface that is not reduced need not have a curve that bounds a disc in `R(γ)`. -/
theorem exists_not_isReduced_of_not_boundsDisk :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (S : DecomposingSurface γ),
      (∀ C ⊆ S.carrier, ¬ Surface.BoundsDisk (X := ↥γ.surfaceR) (Subtype.val ⁻¹' C)) ∧
        ¬ IsReduced S :=
  ⟨_, _, _, inferInstance, inferInstance, inferInstance, _, _, middleDisc,
    fun _ => not_boundsDisk_of_subset_middleDisc, not_isReduced_middleDisc⟩

/-- A vertical cylinder in the ball is not reduced: its boundary circles bound discs in `R(γ)`. -/
theorem exists_not_isReduced_cylinder : ∃ S : DecomposingSurface ballSutured,
    S.carrier = {q | q.val 0 ^ 2 + q.val 1 ^ 2 = (3 / 5) ^ 2} ∧ ¬ IsReduced S := by
  obtain ⟨S, hS⟩ := exists_cylinder
  obtain ⟨y, hy, hy2⟩ := exists_mem_upperCircle
  refine ⟨S, hS, fun h => h.2 y ?_ ?_⟩
  · rw [hS, cylinder_inter_boundary]
    exact ⟨hy, Or.inl hy2⟩
  · rw [hS, component_cylinder hy hy2]
    exact boundsDisk_upperCircle

/-- So a surface that is not reduced need not have a disc among its components. -/
theorem exists_not_isReduced_of_isEmpty_homeomorph :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (S : DecomposingSurface γ),
      (∀ x, IsEmpty (connectedComponentIn S.carrier x ≃ₜ Metric.closedBall (0 : ℂ) 1)) ∧
        ¬ IsReduced S := by
  obtain ⟨S, hS, h⟩ := exists_not_isReduced_cylinder
  exact ⟨_, _, _, inferInstance, inferInstance, inferInstance, _, _, S,
    hS ▸ isEmpty_component_cylinder_homeomorph, h⟩

/-! ### Taut decompositions -/

/-- The decomposition along a product disc is taut. -/
theorem isTaut_meridianDisc : IsTaut meridianDisc productPair :=
  ⟨isDecomposition_meridianDisc, isReduced_meridianDisc, isTaut_ballSutured, isTaut_bandPair _ _⟩

/-- So is the decomposition along a disc bounded by the suture. -/
theorem isTaut_equatorSurface : IsTaut equatorSurface twoBalls :=
  ⟨isDecomposition_equatorSurface, isReduced_equatorSurface, isTaut_ballSutured,
    isTaut_bandPair _ _⟩

/-- A decomposition of one taut sutured manifold into another is not taut when the surface is a disc
with its rim in `R₊`. -/
theorem not_isTaut_lowDisc : lowDisc.IsDecomposition cornerPair ∧ lowBall.IsTaut ∧
    cornerPair.IsTaut ∧ ¬ IsTaut lowDisc cornerPair :=
  ⟨isDecomposition_lowDisc, isTaut_bandBall _, isTaut_bandPair _ _,
    fun h => not_isReduced_lowDisc h.2.1⟩

/-- So a decomposition of one taut sutured manifold into another need not be taut. -/
theorem exists_isDecomposition_and_not_isTaut :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (S : DecomposingSurface γ)
      (X' : Type) (_ : TopologicalSpace X') (_ : ChartedSpace (EuclideanHalfSpace 3) X')
      (_ : IsManifold (𝓡∂ 3) ∞ X') (_ : CompactSpace X') (_ : T2Space X')
      (o' : Manifold.Orientation (𝓡∂ 3) X') (γ' : SuturedManifold o'),
      S.IsDecomposition γ' ∧ γ.IsTaut ∧ γ'.IsTaut ∧ ¬ IsTaut S γ' :=
  ⟨_, _, _, inferInstance, inferInstance, inferInstance, _, _, lowDisc,
    _, _, _, inferInstance, inferInstance, inferInstance, _, _, not_isTaut_lowDisc⟩

/-! ### Cutting into pieces with sutures -/

/-- Every component of two balls with sutures meets an annulus. -/
theorem nonempty_component_inter_annuli {a e a' e' : ℝ} (h : a < e) (h' : a' < e')
    (x : ClosedBall 3 ⊕ ClosedBall 3) :
    (connectedComponent x ∩ (bandPair h h').annuli).Nonempty := by
  have key : ∀ {a e : ℝ} (h : a < e), (bandBall h).annuli.Nonempty := fun {a e} h =>
    ⟨bandBetween a e (1, 0), mem_iUnion.2 ⟨⟨0, Nat.one_pos⟩, (1, 0), by simp, rfl⟩⟩
  rw [annuli_bandPair]
  rcases x with x | x
  · obtain ⟨y, hy⟩ := key h
    exact ⟨Sum.inl y, by
      simp [connectedComponent_sumInl, PreconnectedSpace.connectedComponent_eq_univ],
      Or.inl ⟨y, hy, rfl⟩⟩
  · obtain ⟨y, hy⟩ := key h'
    exact ⟨Sum.inr y, by
      simp [connectedComponent_sumInr, PreconnectedSpace.connectedComponent_eq_univ],
      Or.inr ⟨y, hy, rfl⟩⟩

/-- A product disc cuts the ball. -/
theorem isCutting_meridianDisc : IsCutting meridianDisc productPair := by
  refine ⟨isTaut_meridianDisc, ?_, nonempty_component_inter_annuli _ _⟩
  exact isPi1Injective_of_disc (f := fun x => meridianMap (x, 0))
    (isOpenEmbedding_meridianMap.isEmbedding.comp (isEmbedding_prodMkLeft 0)) (by
      ext q; simp [DecomposingSurface.carrier, meridianDisc])

/-! ### Closed manifolds -/

/-- Cut along the empty surface, the 3-sphere is itself.  This decomposition is taut, but leaves a
component without sutures. -/
theorem exists_isTaut_and_not_isCutting :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (S : DecomposingSurface γ),
      IsEmpty S.Surface ∧ IsTaut S γ ∧ ¬ IsCutting S γ := by
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, _, closedSphere,
    Checks.SuturedTori.emptySurface closedSphere, inferInstanceAs (IsEmpty Empty), ?_⟩
  have hS : (Checks.SuturedTori.emptySurface closedSphere).carrier = ∅ :=
    eq_empty_of_forall_notMem fun _ ⟨p, _, _⟩ => p.1.elim
  refine ⟨⟨Checks.SuturedTori.isDecomposition_emptySurface _,
    ⟨fun x hx => ?_, fun y hy => ?_⟩, isTaut_closedSphere, isTaut_closedSphere⟩, fun h => ?_⟩
  · simp [hS] at hx
  · simp [hS] at hy
  · obtain ⟨y, -, hy⟩ := h.2.2 (Manifold.OverHalfSpace.diffeomorph 3 _ ∞
      ⟨EuclideanSpace.single 0 1, by simp⟩)
    rw [(FurtherNotions.ClosedSutured.eq_empty boundary_closedSphere closedSphere).1] at hy
    exact hy

section Lens

open Manifold3 FurtherNotions.ClosedSutured FurtherNotions.MirrorDecomposition

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- **A piece has the orientation of the manifold.**  Cut along the empty surface, a closed
connected 3-manifold is a piece, but its mirror image need not be: the lens space `L(4, 1)` is an
example. -/
theorem exists_not_isPiece_mirror :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X) (_ : ConnectedSpace X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (γ' : SuturedManifold (-o))
      (S : DecomposingSurface γ), (𝓡∂ 3).boundary X = ∅ ∧ IsEmpty S.Surface ∧
        IsPiece S γ ∧ ¬ IsPiece S γ' := by
  have hX : (𝓡∂ 3).boundary (Manifold.OverHalfSpace 3 (SphereQuotient Quaternion.quarterSubgroup)) =
      ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  have : ConnectedSpace (Manifold.OverHalfSpace 3 (SphereQuotient Quaternion.quarterSubgroup)) :=
    inferInstance
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
    Manifold.OverHalfSpace.orientation 3 (SphereQuotient.orientation Quaternion.quarterSubgroup),
    noSutures hX _, noSutures hX _, Checks.SuturedTori.emptySurface _, hX,
    inferInstanceAs (IsEmpty Empty), isPiece_emptySurface _, ?_⟩
  rintro ⟨_, _, _, _, _, _, _, _, hδ, f, -, hf, hi, ho, -⟩
  have : IsEmpty (Checks.SuturedTori.emptySurface (noSutures hX
    (Manifold.OverHalfSpace.orientation 3
      (SphereQuotient.orientation Quaternion.quarterSubgroup)))).Surface :=
    inferInstanceAs (IsEmpty Empty)
  exact not_preserves_of_isDecomposition hX
    (not_preservesAt_neg Kirby.SurgerySanity.not_preservesAt_neg_lens) _ hδ hf hi ho

end Lens

end Published5.SuturedDecomposition.Test
