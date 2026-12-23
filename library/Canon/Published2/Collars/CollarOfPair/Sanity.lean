/-
Tests for collar neighbourhoods of a pair.
-/
import Canon.Published2.Collars.CollarOfPair
import Canon.Geometry.Manifold.ProperlyEmbedded.Sanity
import Canon.Lemmas.Links2.Manifold.HalfCylinder
import Canon.Lemmas.Links2.Manifold.ImmersionWithin
import Canon.Lemmas.Manifold.IccCollar
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Manifold.CollarNeighbourhood.Sanity

/-!
# Tests for `Published2.Collars.IsCollarOfPair`

General properties.  The collar neighbourhood `N` meets `S` in the image of `[0, ε] × (S ∩ ∂M)`,
and this characterises the collars of a pair among the collars of the boundary of `M`; in other
words `S` is vertical over its trace for the projection along the collar.  The collar restricts to
a collar of `S ∩ ∂M` in `S`: topologically for every `S`, and smoothly, in the sense of
`Manifold.IsCollarNeighbourhood`, when `S` is a properly embedded submanifold.  Diffeomorphisms
that fix the boundary carry collars of pairs to collars of pairs.

Examples.  For a manifold `P` without boundary and a subset `T`, the identity collar of the
half-open cylinder `[0, ∞) × P` is a collar of the pair formed with `[0, ∞) × T`; in particular
for the properly embedded annulus `[0, ∞) × S¹ × {1}` in the 3-manifold `[0, ∞) × S¹ × S¹`.  A
spiralling annulus with the same boundary is not vertical in the identity collar, and it is
vertical in a twisted one.

Non-example.  A curve that touches the boundary of the half-plane from inside, and so is not
properly embedded, has no such collar at all.
-/

namespace Published2.Collars.CollarOfPairSanity

open scoped Manifold ContDiff Topology
open Set

noncomputable section

section General

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ChartedSpace H' (I.boundary M)] [IsManifold J ∞ (I.boundary M)] {S T : Set M}
  {ε : ℝ} [Fact (0 < ε)] {N : Set M} {φ : Icc (0 : ℝ) ε × I.boundary M → M}

/-- Property. The part of `S` in the collar neighbourhood is the image of the product of
`[0, ε]` and the boundary `S ∩ ∂M` of `S`. -/
theorem inter_eq_image (h : IsCollarOfPair I J S ε N φ) :
    N ∩ S = φ '' {p | (p.2 : M) ∈ S} := by
  rw [← h.range_eq]
  ext y
  constructor
  · rintro ⟨⟨p, rfl⟩, hp⟩
    exact ⟨p, (h.apply_mem_iff p.1 p.2).1 hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨mem_range_self p, (h.apply_mem_iff p.1 p.2).2 hp⟩

/-- Property. A collar neighbourhood of the boundary of `M` is one of the pair `(M, S)` exactly
when its intersection with `S` is the image of the product of `[0, ε]` and `S ∩ ∂M`. -/
theorem isCollarOfPair_iff_inter_eq_image :
    IsCollarOfPair I J S ε N φ ↔ Manifold.IsCollarNeighbourhood I J (I.boundary M) ε N φ ∧
      N ∩ S = φ '' {p | (p.2 : M) ∈ S} := by
  refine ⟨fun h => ⟨h.toIsCollarNeighbourhood, inter_eq_image h⟩, fun ⟨h, hS⟩ =>
    { toIsCollarNeighbourhood := h, apply_mem_iff := fun t x => ⟨fun hx => ?_, fun hx => ?_⟩ }⟩
  · have hmem : φ (t, x) ∈ N ∩ S := ⟨h.range_eq ▸ mem_range_self _, hx⟩
    rw [hS] at hmem
    obtain ⟨p, hp, hpx⟩ := hmem
    rw [h.injective hpx] at hp
    exact hp
  · have hmem : φ (t, x) ∈ φ '' {p | (p.2 : M) ∈ S} := ⟨(t, x), hx, rfl⟩
    rw [← hS] at hmem
    exact hmem.2

/-- Property. In the collar neighbourhood `S` is vertical over its trace on the boundary: for the
smooth projection `π` of the neighbourhood onto the boundary along the collar, a point `y` of the
neighbourhood lies in `S` exactly when `π y` does. -/
theorem exists_projection [Nonempty (I.boundary M)] (h : IsCollarOfPair I J S ε N φ) :
    ∃ π : M → I.boundary M, ContMDiffOn I J ∞ π N ∧ (∀ p, π (φ p) = p.2) ∧
      ∀ y ∈ N, y ∈ S ↔ (π y : M) ∈ S := by
  obtain ⟨ψ, hψ, hinv⟩ := h.exists_inverse inferInstance
  refine ⟨fun y => (ψ y).2, contMDiff_snd.comp_contMDiffOn hψ,
    fun p => congrArg Prod.snd (hinv p), fun y hy => ?_⟩
  rw [← h.range_eq] at hy
  obtain ⟨p, rfl⟩ := hy
  show φ p ∈ S ↔ ((ψ (φ p)).2 : M) ∈ S
  rw [hinv]
  exact h.apply_mem_iff p.1 p.2

/-- Property. The collar restricts to a collar of the boundary of `S` in `S`: it maps the product
of `[0, ε]` and `S ∩ ∂M` homeomorphically onto `N ∩ S`, which is a neighbourhood of `S ∩ ∂M` in
`S`. -/
theorem isEmbedding_restrict (h : IsCollarOfPair I J S ε N φ) :
    Topology.IsEmbedding (fun p : Icc (0 : ℝ) ε × {x : I.boundary M // (x : M) ∈ S} =>
      φ (p.1, p.2.1)) ∧
    range (fun p : Icc (0 : ℝ) ε × {x : I.boundary M // (x : M) ∈ S} => φ (p.1, p.2.1)) =
      N ∩ S ∧
    {y : S | (y : M) ∈ N} ∈ 𝓝ˢ {y : S | (y : M) ∈ I.boundary M} := by
  refine ⟨h.isEmbedding.comp (Topology.IsEmbedding.id.prodMap Topology.IsEmbedding.subtypeVal),
    ?_, ?_⟩
  · rw [inter_eq_image h]
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(p.1, p.2.1), p.2.2, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, ⟨p.2, hp⟩), rfl⟩
  · have hN := h.mem_nhdsSet
    rw [mem_nhdsSet_iff_forall] at hN ⊢
    intro y hy
    exact continuous_subtype_val.continuousAt (hN y hy)

/-- Property. A diffeomorphism of `M` that fixes the boundary pointwise carries a collar
neighbourhood of the pair `(M, S)` to one of the pair formed by `M` and the image of `S`. -/
theorem image_diffeomorph (Φ : M ≃ₘ^∞⟮I, I⟯ M) (hΦ : ∀ x ∈ I.boundary M, Φ x = x)
    (h : IsCollarOfPair I J S ε N φ) : IsCollarOfPair I J (Φ '' S) ε (Φ '' N) (Φ ∘ φ) := by
  refine { contMDiff := Φ.contMDiff.comp h.contMDiff, range_eq := ?_, exists_inverse := fun hn => ?_,
           mem_nhdsSet := ?_, apply_zero := fun t x ht => ?_, apply_mem_iff := fun t x => ?_ }
  · rw [range_comp, h.range_eq]
  · obtain ⟨ψ, hψ, hinv⟩ := h.exists_inverse hn
    refine ⟨ψ ∘ Φ.symm, hψ.comp Φ.symm.contMDiff.contMDiffOn ?_, fun p => ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      show Φ.symm (Φ y) ∈ N
      rwa [Φ.symm_apply_apply]
    · show ψ (Φ.symm (Φ (φ p))) = p
      rw [Φ.symm_apply_apply, hinv]
  · have hN := h.mem_nhdsSet
    rw [mem_nhdsSet_iff_forall] at hN ⊢
    intro x hx
    have h1 : Φ '' N ∈ 𝓝 (Φ x) := Φ.toHomeomorph.isOpenMap.image_mem_nhds (hN x hx)
    rwa [hΦ x hx] at h1
  · show Φ (φ (t, x)) = x
    rw [h.apply_zero t x ht, hΦ x x.2]
  · have hx : (x : M) ∈ Φ '' S ↔ (x : M) ∈ S := by
      conv_lhs => rw [← hΦ x x.2]
      exact Φ.injective.mem_set_image
    rw [hx, ← h.apply_mem_iff t x]
    exact Φ.injective.mem_set_image

section Submanifold

variable {EA HA EB HB : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [TopologicalSpace HA]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {K : ModelWithCorners ℝ EA HA} {L : ModelWithCorners ℝ EB HB}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold K ∞ A]
  [ChartedSpace HB (K.boundary A)] [IsManifold L ∞ (K.boundary A)]

/-- Property. **The source's condition.**  Let `A` be a smooth manifold with boundary that is
properly embedded in `M` by `f`, and let its boundary carry a smooth structure for which it is
smoothly embedded in `A`.  A collar neighbourhood of the pair `(M, f A)` restricts to a smooth
collar neighbourhood of the boundary of `A` in `A`. -/
theorem exists_isCollarNeighbourhood_boundary
    (hA : Manifold.IsSmoothEmbedding L K ∞ (Subtype.val : K.boundary A → A)) {f : A → M}
    (hf : Manifold.IsProperlyEmbedded K I f) (h : IsCollarOfPair I J (range f) ε N φ) :
    ∃ φA : Icc (0 : ℝ) ε × K.boundary A → A,
      Manifold.IsCollarNeighbourhood K L (K.boundary A) ε (f ⁻¹' N) φA ∧
        ∀ t (a : K.boundary A) (ha : f a ∈ I.boundary M), f (φA (t, a)) = φ (t, ⟨f a, ha⟩) := by
  have hpre : ∀ a : A, f a ∈ I.boundary M ↔ a ∈ K.boundary A := fun a =>
    Set.ext_iff.1 hf.preimage_boundary a
  have hb : ∀ a : K.boundary A, f a ∈ I.boundary M := fun a => (hpre a).2 a.2
  have hemb : Topology.IsEmbedding f := hf.isSmoothEmbedding.isEmbedding
  have hfs : ContMDiff K I ∞ f := hf.isSmoothEmbedding.contMDiff
  -- the restricted collar map
  have hex : ∀ p : Icc (0 : ℝ) ε × K.boundary A, ∃ a : A, f a = φ (p.1, ⟨f p.2, hb p.2⟩) :=
    fun p => (h.apply_mem_iff p.1 ⟨f p.2, hb p.2⟩).2 (mem_range_self _)
  choose φA hφA using hex
  refine ⟨φA, ⟨?_, ?_, fun hne => ?_, ?_, fun t a ht => ?_⟩, fun t a ha => hφA (t, a)⟩
  · -- it is smooth
    have hr : ContMDiff L J ∞ fun a : K.boundary A => (⟨f a, hb a⟩ : I.boundary M) := by
      rcases isEmpty_or_nonempty (K.boundary A) with he | ⟨⟨a₀⟩⟩
      · exact fun a => (he.false a).elim
      · have : Nonempty (I.boundary M) := ⟨⟨f a₀, hb a₀⟩⟩
        obtain ⟨r, hr, hrx⟩ := h.exists_contMDiffOn_retraction
        have h1 : ContMDiff L J ∞ fun a : K.boundary A => r (f a) :=
          hr.comp_contMDiff (hfs.comp hA.contMDiff) fun a => h.subset (hb a)
        exact h1.congr fun a => (hrx ⟨f a, hb a⟩).symm
    have hc : ContMDiff ((𝓡∂ 1).prod L) I ∞ (f ∘ φA) :=
      (h.contMDiff.comp (contMDiff_fst.prodMk (hr.comp contMDiff_snd))).congr hφA
    exact (ContMDiff.iff_comp_isImmersion hf.isSmoothEmbedding.isImmersion).2
      ⟨hemb.continuous_iff.2 hc.continuous, hc⟩
  · -- its image
    ext a
    constructor
    · rintro ⟨p, rfl⟩
      show f (φA p) ∈ N
      rw [hφA, ← h.range_eq]
      exact mem_range_self _
    · intro ha
      have ha' : f a ∈ range φ := h.range_eq ▸ ha
      obtain ⟨⟨t, x⟩, hp⟩ := ha'
      obtain ⟨a', ha'⟩ := (h.apply_mem_iff t x).1 (hp ▸ mem_range_self a)
      have hmem : a' ∈ K.boundary A := (hpre a').1 (ha' ▸ x.2)
      refine ⟨(t, ⟨a', hmem⟩), hemb.injective ?_⟩
      rw [hφA, ← hp]
      exact congrArg (fun y => φ (t, y)) (Subtype.ext ha')
  · -- its inverse
    obtain ⟨ψ, hψ, hinv⟩ := h.exists_inverse ⟨⟨f hne.some, hb hne.some⟩⟩
    have hex : ∀ a : A, ∃ b : K.boundary A, f a ∈ N → f b = (ψ (f a)).2 := by
      intro a
      by_cases ha : f a ∈ N
      · rw [← h.range_eq] at ha
        obtain ⟨⟨t, x⟩, hp⟩ := ha
        obtain ⟨b, hb'⟩ := (h.apply_mem_iff t x).1 (hp ▸ mem_range_self a)
        refine ⟨⟨b, (hpre b).1 (hb' ▸ x.2)⟩, fun _ => ?_⟩
        rw [← hp, hinv]
        exact hb'
      · exact ⟨hne.some, fun h => (ha h).elim⟩
    choose q hq using hex
    have hψf : ContMDiffOn K ((𝓡∂ 1).prod J) ∞ (fun a => ψ (f a)) (f ⁻¹' N) :=
      hψ.comp hfs.contMDiffOn subset_rfl
    have h1 : ContMDiffOn K I ∞ (fun a => f (q a)) (f ⁻¹' N) :=
      ((h.contMDiff_subtypeVal.comp contMDiff_snd).comp_contMDiffOn hψf).congr hq
    have h2 : ContMDiffOn K K ∞ (fun a => (q a : A)) (f ⁻¹' N) :=
      contMDiffOn_of_comp_isImmersion hf.isSmoothEmbedding.isImmersion
        (hemb.isInducing.continuousOn_iff.2 h1.continuousOn) h1
    have h3 : ContMDiffOn K L ∞ q (f ⁻¹' N) :=
      contMDiffOn_of_comp_isImmersion hA.isImmersion
        (hA.isEmbedding.isInducing.continuousOn_iff.2 h2.continuousOn) h2
    refine ⟨fun a => ((ψ (f a)).1, q a), (contMDiff_fst.comp_contMDiffOn hψf).prodMk h3,
      fun p => ?_⟩
    have hmem : f (φA p) ∈ N := by
      rw [hφA, ← h.range_eq]
      exact mem_range_self _
    have hψp : ψ (f (φA p)) = (p.1, ⟨f p.2, hb p.2⟩) := by rw [hφA, hinv]
    refine Prod.ext ?_ (Subtype.ext (hemb.injective ?_))
    · show (ψ (f (φA p))).1 = p.1
      rw [hψp]
    · show f (q (φA p)) = f p.2
      rw [hq _ hmem, hψp]
  · -- its image is a neighbourhood of the boundary
    have hN := h.mem_nhdsSet
    rw [mem_nhdsSet_iff_forall] at hN ⊢
    intro a ha
    exact hfs.continuous.continuousAt (hN (f a) ((hpre a).2 ha))
  · -- it is the inclusion on the boundary
    refine hemb.injective ?_
    rw [hφA]
    exact h.apply_zero t _ ht

end Submanifold

end General

section Product

variable {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  (JP : ModelWithCorners ℝ EP HP) (P : Type) [TopologicalSpace P] [ChartedSpace HP P]
  [IsManifold JP ∞ P] [BoundarylessManifold JP P]

/-- Example. For a manifold `P` without boundary and a subset `T` of `P`, the identity collar
`(t, (0, y)) ↦ (t, y)` of the half-open cylinder `[0, ∞) × P` is a collar neighbourhood of the
pair formed with `[0, ∞) × T`. -/
theorem isCollarOfPair_prod (T : Set P) :
    letI : ChartedSpace HP (((𝓡∂ 1).prod JP).boundary (EuclideanHalfSpace 1 × P)) :=
      (boundaryHomeomorph JP P).chartedSpacePullback
    haveI : IsManifold JP ∞ (((𝓡∂ 1).prod JP).boundary (EuclideanHalfSpace 1 × P)) :=
      (boundaryHomeomorph JP P).isManifold_pullback JP ∞
    IsCollarOfPair ((𝓡∂ 1).prod JP) JP {p : EuclideanHalfSpace 1 × P | p.2 ∈ T} 1
      {p | Manifold.halfLineCoord p.1 ≤ 1}
      (fun q => (Manifold.halfLineMk q.1, q.2.1.2)) := by
  let _ : ChartedSpace HP (((𝓡∂ 1).prod JP).boundary (EuclideanHalfSpace 1 × P)) :=
    (boundaryHomeomorph JP P).chartedSpacePullback
  have : IsManifold JP ∞ (((𝓡∂ 1).prod JP).boundary (EuclideanHalfSpace 1 × P)) :=
    (boundaryHomeomorph JP P).isManifold_pullback JP ∞
  exact { toIsCollarNeighbourhood := isCollarNeighbourhood_boundary_halfLine_prod JP P
          apply_mem_iff := fun t x => Iff.rfl }

end Product

section Torus

/-- The half-open cylinder `[0, ∞) × S¹ × S¹` over the torus, a 3-manifold with boundary. -/
abbrev ThickTorus : Type := EuclideanHalfSpace 1 × (Circle × Circle)

/-- The model with corners of `ThickTorus`. -/
abbrev torusModel : ModelWithCorners ℝ
    (EuclideanSpace ℝ (Fin 1) × (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
    (ModelProd (EuclideanHalfSpace 1)
      (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))) :=
  (𝓡∂ 1).prod ((𝓡 1).prod (𝓡 1))

/-- The map `(s, z, w) ↦ (s, z, w exp (i c s))` of the thickened torus is smooth. -/
theorem contMDiff_twist (c : ℝ) : ContMDiff torusModel torusModel ∞ fun p : ThickTorus =>
    ((p.1, p.2.1, p.2.2 * Circle.exp (c * Manifold.halfLineCoord p.1)) : ThickTorus) := by
  have h1 : ContMDiff torusModel (𝓡∂ 1) ∞ fun p : ThickTorus => p.1 := contMDiff_fst
  have h2 : ContMDiff torusModel (𝓡 1) ∞ fun p : ThickTorus => p.2.1 :=
    contMDiff_fst.comp contMDiff_snd
  have h3 : ContMDiff torusModel (𝓡 1) ∞ fun p : ThickTorus => p.2.2 :=
    contMDiff_snd.comp contMDiff_snd
  have h4 : ContMDiff torusModel 𝓘(ℝ) ∞ fun p : ThickTorus => c * Manifold.halfLineCoord p.1 :=
    contMDiff_const.mul (Manifold.contMDiff_halfLineCoord.comp h1)
  exact h1.prodMk (h2.prodMk (h3.mul (contMDiff_circleExp.comp h4)))

/-- The diffeomorphism `(s, z, w) ↦ (s, z, w exp (i π s))` of the thickened torus. -/
def twist : ThickTorus ≃ₘ^∞⟮torusModel, torusModel⟯ ThickTorus where
  toFun p := (p.1, p.2.1, p.2.2 * Circle.exp (Real.pi * Manifold.halfLineCoord p.1))
  invFun p := (p.1, p.2.1, p.2.2 * Circle.exp (-Real.pi * Manifold.halfLineCoord p.1))
  left_inv p := by
    simp [mul_assoc]
  right_inv p := by
    simp [mul_assoc]
  contMDiff_toFun := contMDiff_twist _
  contMDiff_invFun := contMDiff_twist _

/-- A point of the circle is smoothly embedded. -/
theorem isSmoothEmbedding_const_circle :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (𝓡 1) ∞
      (fun _ : EuclideanSpace ℝ (Fin 0) => (1 : Circle)) :=
  Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) contMDiff_const
    (Function.injective_of_subsingleton _)
    (fun _ => Function.injective_of_subsingleton (α := EuclideanSpace ℝ (Fin 0)) _)


/-- The smooth structure of the boundary of the thickened torus, the one of the torus. -/
@[reducible] def boundaryChartedSpace :
    ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
      (torusModel.boundary ThickTorus) :=
  (boundaryHomeomorph ((𝓡 1).prod (𝓡 1)) (Circle × Circle)).chartedSpacePullback

/-- The boundary of the thickened torus is a smooth surface. -/
theorem isManifold_boundary :
    letI := boundaryChartedSpace
    IsManifold ((𝓡 1).prod (𝓡 1)) ∞ (torusModel.boundary ThickTorus) :=
  (boundaryHomeomorph ((𝓡 1).prod (𝓡 1)) (Circle × Circle)).isManifold_pullback _ ∞

/-- Example. The annulus `[0, ∞) × S¹ × {1}` is a properly embedded surface of the 3-manifold
`[0, ∞) × S¹ × S¹`, and the identity collar of the boundary is a collar neighbourhood of this
pair. -/
theorem isCollarOfPair_annulus :
    (∃ f : EuclideanHalfSpace 1 × (Circle × EuclideanSpace ℝ (Fin 0)) → ThickTorus,
      Manifold.IsProperlyEmbedded
        ((𝓡∂ 1).prod ((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)))) torusModel f ∧
      range f = {p | p.2.2 = 1}) ∧
    letI := boundaryChartedSpace
    haveI := isManifold_boundary
    IsCollarOfPair torusModel ((𝓡 1).prod (𝓡 1)) {p : ThickTorus | p.2.2 = 1} 1
      {p | Manifold.halfLineCoord p.1 ≤ 1} (fun q => (Manifold.halfLineMk q.1, q.2.1.2)) := by
  refine ⟨⟨Prod.map id (Prod.map id fun _ => 1), ?_, ?_⟩,
    isCollarOfPair_prod ((𝓡 1).prod (𝓡 1)) (Circle × Circle) {z | z.2 = 1}⟩
  · exact Manifold.ProperlyEmbeddedSanity.isProperlyEmbedded_prodMap
      Manifold.ProperlyEmbeddedSanity.isProperlyEmbedded_id
      (Manifold.ProperlyEmbeddedSanity.isProperlyEmbedded_prodMap
        Manifold.ProperlyEmbeddedSanity.isProperlyEmbedded_id
        (Manifold.ProperlyEmbeddedSanity.isProperlyEmbedded_of_boundaryless
          isSmoothEmbedding_const_circle))
  · ext p
    constructor
    · rintro ⟨q, rfl⟩
      rfl
    · intro hp
      exact ⟨(p.1, p.2.1, 0), Prod.ext rfl (Prod.ext rfl (Eq.symm hp))⟩

/-- Non-example. The spiralling annulus `w = exp (i π s)` has the same boundary as the annulus
`w = 1`, but it is not vertical in the identity collar: this is a collar neighbourhood of the
boundary of the 3-manifold and not of the pair. -/
theorem not_isCollarOfPair_spiral :
    letI := boundaryChartedSpace
    haveI := isManifold_boundary
    ¬ IsCollarOfPair torusModel ((𝓡 1).prod (𝓡 1))
      {p : ThickTorus | p.2.2 = Circle.exp (Real.pi * Manifold.halfLineCoord p.1)} 1
      {p | Manifold.halfLineCoord p.1 ≤ 1} (fun q => (Manifold.halfLineMk q.1, q.2.1.2)) := by
  let _ := boundaryChartedSpace
  have := isManifold_boundary
  intro h
  have hx : ((Manifold.halfLineMk 0, (1, 1)) : ThickTorus) ∈ torusModel.boundary ThickTorus := by
    rw [boundary_halfLine_prod]
    exact Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have h1 := (h.apply_mem_iff 1 ⟨_, hx⟩).2 (by
    show (1 : Circle) = Circle.exp (Real.pi * Manifold.halfLineCoord (Manifold.halfLineMk 0))
    rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, mul_zero, Circle.exp_zero])
  have h2 : (1 : Circle) = Circle.exp (Real.pi * Manifold.halfLineCoord
      (Manifold.halfLineMk ((1 : Icc (0 : ℝ) 1) : ℝ))) := h1
  rw [Manifold.halfLineCoord_mk_of_nonneg (by simp)] at h2
  have h3 := congrArg (Subtype.val : Circle → ℂ) h2
  simp only [Icc.coe_one, mul_one, Circle.coe_one, Circle.coe_exp, Complex.exp_pi_mul_I] at h3
  norm_num at h3

/-- Example. The spiralling annulus `w = exp (i π s)` is vertical in the twisted collar
`(t, (0, z, w)) ↦ (t, z, w exp (i π t))`. -/
theorem isCollarOfPair_spiral :
    letI := boundaryChartedSpace
    haveI := isManifold_boundary
    IsCollarOfPair torusModel ((𝓡 1).prod (𝓡 1))
      {p : ThickTorus | p.2.2 = Circle.exp (Real.pi * Manifold.halfLineCoord p.1)} 1
      {p | Manifold.halfLineCoord p.1 ≤ 1}
      (fun q => (Manifold.halfLineMk q.1, q.2.1.2.1, q.2.1.2.2 * Circle.exp (Real.pi * q.1))) := by
  let _ := boundaryChartedSpace
  have := isManifold_boundary
  have hfix : ∀ x ∈ torusModel.boundary ThickTorus, twist x = x := by
    intro x hx
    rw [boundary_halfLine_prod] at hx
    have hx' : Manifold.halfLineCoord x.1 = 0 := hx
    show ((x.1, x.2.1, x.2.2 * Circle.exp (Real.pi * Manifold.halfLineCoord x.1)) :
      ThickTorus) = x
    rw [hx', mul_zero, Circle.exp_zero, mul_one]
  have h := image_diffeomorph twist hfix isCollarOfPair_annulus.2
  have hS : twist '' {p : ThickTorus | p.2.2 = 1} =
      {p : ThickTorus | p.2.2 = Circle.exp (Real.pi * Manifold.halfLineCoord p.1)} := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hq' : q.2.2 = 1 := hq
      show q.2.2 * Circle.exp (Real.pi * Manifold.halfLineCoord q.1) =
        Circle.exp (Real.pi * Manifold.halfLineCoord q.1)
      rw [hq', one_mul]
    · intro hp
      have hp' : p.2.2 = Circle.exp (Real.pi * Manifold.halfLineCoord p.1) := hp
      refine ⟨(p.1, p.2.1, 1), rfl, ?_⟩
      show ((p.1, p.2.1, 1 * Circle.exp (Real.pi * Manifold.halfLineCoord p.1)) :
        ThickTorus) = p
      rw [one_mul, ← hp']
  have hN : twist '' {p : ThickTorus | Manifold.halfLineCoord p.1 ≤ 1} =
      {p : ThickTorus | Manifold.halfLineCoord p.1 ≤ 1} := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hp
      exact ⟨twist.symm p, hp, twist.apply_symm_apply p⟩
  rw [hS, hN] at h
  have hφ : (twist ∘ fun q : Icc (0 : ℝ) 1 × torusModel.boundary ThickTorus =>
      ((Manifold.halfLineMk q.1, q.2.1.2) : ThickTorus)) = fun q =>
      (Manifold.halfLineMk q.1, q.2.1.2.1, q.2.1.2.2 * Circle.exp (Real.pi * q.1)) := by
    funext q
    show ((Manifold.halfLineMk q.1, q.2.1.2.1, q.2.1.2.2 * Circle.exp (Real.pi *
      Manifold.halfLineCoord (Manifold.halfLineMk q.1))) : ThickTorus) = _
    rw [Manifold.halfLineCoord_mk_of_nonneg q.1.2.1]
  rw [hφ] at h
  exact h

end Torus

section Parabola

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']

/-- Non-example. The parabola `s = x²` of the half-plane `[0, ∞) × ℝ` touches the boundary from
inside, in the point `(0, 0)`, so that it is not properly embedded.  The half-plane has no collar
neighbourhood that restricts to the parabola, whatever the smooth structure of the boundary, the
width, the neighbourhood and the collar map. -/
theorem not_isCollarOfPair_parabola (J : ModelWithCorners ℝ E' H')
    [ChartedSpace H' (((𝓡∂ 1).prod 𝓘(ℝ)).boundary (EuclideanHalfSpace 1 × ℝ))]
    [IsManifold J ∞ (((𝓡∂ 1).prod 𝓘(ℝ)).boundary (EuclideanHalfSpace 1 × ℝ))]
    (ε : ℝ) [Fact (0 < ε)] (N : Set (EuclideanHalfSpace 1 × ℝ))
    (φ : Icc (0 : ℝ) ε × ((𝓡∂ 1).prod 𝓘(ℝ)).boundary (EuclideanHalfSpace 1 × ℝ) →
      EuclideanHalfSpace 1 × ℝ) :
    ¬ IsCollarOfPair ((𝓡∂ 1).prod 𝓘(ℝ)) J
      {p : EuclideanHalfSpace 1 × ℝ | Manifold.halfLineCoord p.1 = p.2 ^ 2} ε N φ := by
  intro h
  have hε : (0 : ℝ) ≤ ε := (Fact.out : (0 : ℝ) < ε).le
  have hb := boundary_halfLine_prod 𝓘(ℝ) ℝ
  have h0 : ((Manifold.halfLineMk 0, 0) : EuclideanHalfSpace 1 × ℝ) ∈
      ((𝓡∂ 1).prod 𝓘(ℝ)).boundary (EuclideanHalfSpace 1 × ℝ) := by
    rw [hb]
    exact Manifold.halfLineCoord_mk_of_nonneg le_rfl
  -- the points of the collar over the point of contact lie on the parabola
  have hS : ∀ t, Manifold.halfLineCoord (φ (t, ⟨_, h0⟩)).1 = (φ (t, ⟨_, h0⟩)).2 ^ 2 := fun t =>
    (h.apply_mem_iff t ⟨_, h0⟩).2 (by
      show Manifold.halfLineCoord (Manifold.halfLineMk 0) = (0 : ℝ) ^ 2
      rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
      norm_num)
  have hc : Continuous fun t : Icc (0 : ℝ) ε => (φ (t, ⟨_, h0⟩)).2 :=
    continuous_snd.comp (h.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
  have hi : Function.Injective fun t : Icc (0 : ℝ) ε => (φ (t, ⟨_, h0⟩)).2 := by
    intro s t hst
    have hst' : (φ (s, ⟨_, h0⟩)).2 = (φ (t, ⟨_, h0⟩)).2 := hst
    have : φ (s, ⟨_, h0⟩) = φ (t, ⟨_, h0⟩) :=
      Prod.ext (Manifold.halfLine_ext (by rw [hS, hS, hst'])) hst'
    exact congrArg Prod.fst (h.injective this)
  refine Manifold.range_notMem_nhds_of_injective hε hc hi ?_
  have hz : (φ (⟨0, left_mem_Icc.2 hε⟩, ⟨_, h0⟩)).2 = 0 := by
    rw [h.apply_zero _ _ rfl]
  show _ ∈ 𝓝 (φ (⟨0, left_mem_Icc.2 hε⟩, ⟨_, h0⟩)).2
  rw [hz]
  have hN : N ∈ 𝓝 ((Manifold.halfLineMk 0, 0) : EuclideanHalfSpace 1 × ℝ) :=
    mem_nhdsSet_iff_forall.1 h.mem_nhdsSet _ h0
  have hcont : Continuous fun x : ℝ =>
      ((Manifold.halfLineMk (x ^ 2), x) : EuclideanHalfSpace 1 × ℝ) :=
    (Manifold.continuous_halfLineMk.comp (continuous_pow 2)).prodMk continuous_id
  have h1 : (fun x : ℝ => ((Manifold.halfLineMk (x ^ 2), x) : EuclideanHalfSpace 1 × ℝ)) ⁻¹' N ∈
      𝓝 (0 : ℝ) := by
    refine hcont.continuousAt ?_
    show N ∈ 𝓝 ((Manifold.halfLineMk ((0 : ℝ) ^ 2), 0) : EuclideanHalfSpace 1 × ℝ)
    rwa [zero_pow two_ne_zero]
  filter_upwards [h1] with x hx
  have hx' : ((Manifold.halfLineMk (x ^ 2), x) : EuclideanHalfSpace 1 × ℝ) ∈ range φ :=
    h.range_eq ▸ hx
  obtain ⟨⟨t, y⟩, hy⟩ := hx'
  have hyS := (h.apply_mem_iff t y).1 (by
    rw [hy]
    exact Manifold.halfLineCoord_mk_of_nonneg (sq_nonneg x))
  have hy0 : Manifold.halfLineCoord y.1.1 = 0 := (Set.ext_iff.1 hb y.1).1 y.2
  have hy1 : y = ⟨_, h0⟩ := by
    refine Subtype.ext (Prod.ext (Manifold.halfLine_ext ?_) ?_)
    · rw [hy0]
      exact (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm
    · have h2 : Manifold.halfLineCoord y.1.1 = y.1.2 ^ 2 := hyS
      rw [hy0] at h2
      exact pow_eq_zero_iff two_ne_zero |>.1 h2.symm
  refine ⟨t, ?_⟩
  show (φ (t, ⟨_, h0⟩)).2 = x
  rw [← hy1, hy]

end Parabola

end

end Published2.Collars.CollarOfPairSanity
