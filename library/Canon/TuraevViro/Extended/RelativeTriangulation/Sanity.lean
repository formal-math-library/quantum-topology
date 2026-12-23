import Canon.Lemmas.FurtherNotions.TuraevViro.DiscTube
import Canon.Lemmas.FurtherNotions.TuraevViro.RelativeTriangulation
import Canon.Lemmas.FurtherNotions.TuraevViro.ValueComposition
import Canon.Lemmas.ShortProofs.TuraevViro.Bridge.ColourMap
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.Closure
import Canon.TuraevViro.Extended.LabelledCylinder.Sanity
import Canon.TuraevViro.Extended.RelativeTriangulation
import Canon.TuraevViro.Extended.StateVector.Sanity
import Canon.TuraevViro.Extended.TriangulatedBordism.Sanity
import Canon.Lemmas.Supplements.TuraevViro.Layers
import Canon.Lemmas.Supplements.TuraevViro.SolidTubes

/-!
# Tests for triangulated cobordisms with tubes and their state sums

* `S³` with the boundary of the 4-simplex, and the closed ball with one tetrahedron, from the empty
  surface to `S²` and back, are examples.  So is the cylinder over the disc, with one tetrahedron
  and one tube.  With its corners permuted the tetrahedron is no triangulation of the ball.
* The triangles of the source and of the target are those of the cobordism on its two collars, and
  every tetrahedron has a positive ordering; in the round ball the even orderings are positive.
* The cobordism with tubes is the cobordism with solid tubes `D² × [0, 1]` glued to its sides.  Its
  3-cells are the tetrahedra, the prisms over the triangles of the target and one tube over every
  circle.  The decomposition follows from the other properties of the triangulation.
* Vertices on the boundary count half.
* On a closed manifold the contraction of the tetrahedra, the factors and the state sum are those of
  Barrett and Westbury; the value of `S³` is `(dim C)⁻¹`.
* The collar glued to the triangulation: the state sum is the map of the triangulation relative to
  its boundary, followed by the operator of the cylinder over the target.  So its image lies in the
  space of the theory.
* In the ball with one tetrahedron the contraction takes the basis vectors of the triangles of `S²`
  to the 6j-symbols, and backwards its vector has the 6j-symbols as coordinates.
* In a composition of two state sums the collar between the two is absorbed.
* Morphisms of the colours slide along the tubes.
-/

namespace TuraevViro.RelativeTriangulationSanity

open scoped Manifold TensorProduct
open FurtherNotions BordismB Manifold TriangulationB CategoryTheory MonoidalCategory TensorCat
open SphereTriangulation TriangulatedBordismSanity

/-! ### Examples -/

/-- The triangulated `S³`, between empty surfaces. -/
noncomputable abbrev sphere :=
  threeSphereCobordism.toRelativeTriangulation

/-- **Examples.**  The closed unit ball with one tetrahedron is a triangulated cobordism from the
empty surface to `S²` and, backwards, from `S²` to the empty surface. -/
theorem exists_ball : ∃ V : TwoBordism (emptyBordism (ClosedOrientedManifold.empty 1)
    (ClosedOrientedManifold.empty 1)) (BordismB.sphere 1),
    Nonempty (V.carrier ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      (∃ (m : ℕ) (L : AbstractSimplicialComplex (Fin m)) (Q : Set (Fin 4 → Fin m)),
        {s ∈ L.faces | s.card = 4}.ncard = 1 ∧
          Nonempty (RelativeTriangulation V emptySurface sphereSurface L Q)) ∧
      ∃ (m : ℕ) (L : AbstractSimplicialComplex (Fin m)) (Q : Set (Fin 4 → Fin m)),
        {s ∈ L.faces | s.card = 4}.ncard = 1 ∧ Nonempty (RelativeTriangulation
          (BordismPresentation.timeReverse V) sphereSurface emptySurface L Q) :=
  let ⟨V, hV, ⟨K, hK⟩, K', hK'⟩ := TriangulatedBordismSanity.exists_ball
  ⟨V, hV, ⟨_, _, _, hK, ⟨K.toRelativeTriangulation⟩⟩, _, _, _, hK', ⟨K'.toRelativeTriangulation⟩⟩

/-- **One tetrahedron and one tube.**  For the unit disc, marked at a point of its circle, the
cylinder over it is triangulated by one tetrahedron, from one triangle to the other three, with a
tube along its side. -/
theorem exists_tube {W : BordismB (ClosedOrientedManifold.empty 1) circle} {ι : W.carrier → ℂ}
    (h : IsStandardDisc W ι) :
    ∃ (T T' : SurfaceTriangulation false W fun _ : Fin 1 => (1 : Circle)) (Q : Set (Fin 4 → Fin 4)),
      {s ∈ T.triangulation.faces | s.card = 3}.ncard = 1 ∧
        {s ∈ T'.triangulation.faces | s.card = 3}.ncard = 3 ∧
          Nonempty (RelativeTriangulation (TwoBordism.cylinder W) T T' ⊤ Q) := by
  have h1 : {s : Finset (Fin 3) | s.Nonempty ∧ s.card = 3}.ncard = 1 := by
    rw [Set.ncard_eq_toFinset_card']
    decide +kernel
  have h3 : {s : Finset (Fin 4) | (s.Nonempty ∧ ¬ {0, 1, 2} ⊆ s) ∧ s.card = 3}.ncard = 3 := by
    rw [Set.ncard_eq_toFinset_card']
    decide +kernel
  exact ⟨RoundTriangle.triangleSurface h, RoundTriangle.coneSurface h, _, h1, h3,
    ⟨RoundTriangle.discTube h⟩⟩

open BallTriangulation in
/-- **Non-examples.**  With its corners permuted the tetrahedron is no triangulation of the ball
that restricts to that of `S²`, whether `S²` is the target or the source. -/
theorem not_exists_permuted {V : TwoBordism (emptyBordism (ClosedOrientedManifold.empty 1)
    (ClosedOrientedManifold.empty 1)) (BordismB.sphere 1)}
    {ι : V.carrier → EuclideanSpace ℝ (Fin (2 + 1))} (h : IsBall V ι) {σ : Equiv.Perm (Fin 4)}
    (hσ : σ ≠ 1) {Q : Set (Fin 4 → Fin 4)} :
    (¬ ∃ K : RelativeTriangulation V emptySurface sphereSurface ⊤ Q, ofHomeomorph ⊤ K.toHomeomorph =
      ballTriangulation h σ _ fun _ _ ⟨_, _, y, _⟩ => isEmptyElim y) ∧
    ¬ ∃ K : RelativeTriangulation (BordismPresentation.timeReverse V) sphereSurface emptySurface
      ⊤ Q, ofHomeomorph ⊤ K.toHomeomorph =
        ballTriangulation h σ _ fun _ _ ⟨_, _, y, _⟩ => isEmptyElim y := by
  constructor
  · rintro ⟨⟨e, _, _, t, _, ht, _, hp, _⟩, hK⟩
    injection hK with _ _ he
    obtain rfl : e = _ := he
    exact hσ (eq_one_of_toHomeomorph h σ _ _ ht fun x hx _ => (hp x hx).2)
  · rintro ⟨⟨e, _, s, _, hs, _, hp, _, _⟩, hK⟩
    injection hK with _ _ he
    obtain rfl : e = _ := he
    exact hσ (eq_one_of_toHomeomorph h σ _ _ hs fun x hx _ => (hp x hx).2)

open BallTriangulation in
/-- **Orientation.**  The corners of the tetrahedron in the ball, in their order, are positive in
space, so the positive orderings are the even ones. -/
theorem mem_ball_iff {V : TwoBordism (emptyBordism (ClosedOrientedManifold.empty 1)
    (ClosedOrientedManifold.empty 1)) (BordismB.sphere 1)}
    {ι : V.carrier → EuclideanSpace ℝ (Fin (2 + 1))} (h : IsBall V ι) {Q : Set (Fin 4 → Fin 4)}
    (K : RelativeTriangulation V emptySurface sphereSurface ⊤ Q)
    (hK : ofHomeomorph ⊤ K.toHomeomorph =
      ballTriangulation h 1 _ fun _ _ ⟨_, _, y, _⟩ => isEmptyElim y) (v : Equiv.Perm (Fin 4)) :
    ⇑v ∈ Q ↔ v.sign = 1 := by
  obtain ⟨e, ho, _⟩ := K
  injection hK with _ _ he
  obtain rfl : e = _ := he
  rw [ho.2.trans (setOf_isPositiveOrderingOver h 1 _ _)]
  exact ⟨fun ⟨π, hπ, hv⟩ => DFunLike.coe_injective hv ▸ hπ, fun hv => ⟨v, hv, rfl⟩⟩

/-! ### The cells -/

section Cells

variable {N : ClosedOrientedManifold 1} {reversed : Bool}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N} {ι : Type} {p : ι → N.carrier}
  {W : TwoBordism S S'} {T : SurfaceTriangulation reversed S p}
  {T' : SurfaceTriangulation reversed S' p} {m : ℕ} {L : AbstractSimplicialComplex (Fin m)}
  {Q : Set (Fin 4 → Fin m)} (K : RelativeTriangulation W T T' L Q)

include K in
/-- Every tetrahedron has a positive ordering. -/
theorem exists_positive {s : Finset (Fin m)} (hs : s ∈ L.faces) (h : s.card = 4) :
    ∃ v ∈ Q, Finset.univ.image v = s := by
  obtain ⟨v, hv, hpos⟩ := (K.isOriented.1 s hs).2 h
  exact ⟨v, K.isOriented.2 ▸ hpos, hv⟩

/-- **The source.**  The closed simplices of the triangulated source are those of the cobordism on
the collar of the source. -/
theorem simplex_source {s : Finset (Fin T.triangulation.numVertices)}
    (hs : s ∈ T.triangulation.faces) : (ofHomeomorph L K.toHomeomorph).simplex (s.image K.source) =
      (fun q => Quot.mk _ (W.sourceCollar (⟨0, le_rfl⟩, q))) '' T.triangulation.simplex s :=
  BallTriangulation.simplex_image_eq _ (ofHomeomorph L K.toHomeomorph)
    K.source_strictMono.injective (fun x hx _ => (K.source_point x hx).2) hs
    (by convert K.image_source_mem s hs)

/-- **The target.**  The closed simplices of the triangulated target are those of the cobordism on
the collar of the target. -/
theorem simplex_target {s : Finset (Fin T'.triangulation.numVertices)}
    (hs : s ∈ T'.triangulation.faces) : (ofHomeomorph L K.toHomeomorph).simplex (s.image K.target) =
      (fun q => Quot.mk _ (W.targetCollar (⟨0, le_rfl⟩, q))) '' T'.triangulation.simplex s :=
  BallTriangulation.simplex_image_eq _ (ofHomeomorph L K.toHomeomorph)
    K.target_strictMono.injective (fun x hx _ => (K.target_point x hx).2) hs
    (by convert K.image_target_mem s hs)

open Set Topology Supplements.Tubes

/-- **The 3-cells.**  They are the tetrahedra, one prism over every triangle of the target and one
tube over every circle. -/
theorem ncard_threeCells : {e | (3, e) ∈ K.exists_decomposition.choose.cells}.ncard =
    {s ∈ L.faces | s.card = 4}.ncard + {s ∈ T'.triangulation.faces | s.card = 3}.ncard +
      Nat.card ι := by
  have hg := K.target_strictMono.injective
  have : Finite ι := Finite.of_injective T.closure.discBase fun i j h => Sum.inr_injective
    ((T.closure.face_discBase i).symm.trans ((congrArg _ h).trans (T.closure.face_discBase j)))
  let F : {s ∈ L.faces | s.card = 4} ⊕ {s ∈ T'.triangulation.faces | s.card = 3} ⊕ ι →
      Set (TubedCobordism W) := Sum.elim (fun s => layer (openSimplex K.toHomeomorph s) {0})
    (Sum.elim (fun s => layer (openSimplex K.toHomeomorph (s.1.image K.target)) (Ioo 0 1))
      fun j => layer (openDisc (p j)) (Ioo 0 1))
  -- the prisms stand on the target
  have hB : ∀ s ∈ T'.triangulation.faces, ∀ z : L.stdRealization,
      (∀ i, 0 < (z : Fin m → ℝ) i ↔ i ∈ s.image K.target) →
        K.toHomeomorph z ∈ range fun q => Quot.mk _ (W.targetCollar (⟨0, le_rfl⟩, q)) := by
    intro s hs z hz
    obtain ⟨t, -, hz1, -⟩ := mem_iUnion₂.1 z.2
    have h1 : K.toHomeomorph z ∈ (ofHomeomorph L K.toHomeomorph).simplex (s.image K.target) :=
      ⟨z, ⟨hz1, fun i hi => le_antisymm (not_lt.1 fun h => hi ((hz i).1 h)) (hz1.1 i)⟩, rfl⟩
    rw [simplex_target K hs] at h1
    exact image_subset_range _ _ h1
  have hh : (1 / 2 : ℝ) ∈ unitInterval := by norm_num
  have hJ : (⟨1 / 2, hh⟩ : unitInterval) ∈ Ioo 0 1 := by
    constructor <;> refine Subtype.coe_lt_coe.1 ?_ <;> norm_num
  have hF : Function.Injective F := by
    rintro (s | s | i) (s' | s' | i') h
    · exact congrArg _ (Subtype.ext (eq_of_layer_eq s.2.1 0 (mem_singleton 0) (Or.inl rfl) h))
    · have h1 := eq_of_layer_eq s.2.1 0 (mem_singleton 0) (Or.inl rfl) h
      have h2 := s.2.2
      rw [h1, Finset.card_image_of_injective _ hg, s'.2.2] at h2
      exact absurd h2 (by decide)
    · exact (layer_openDisc_ne ⟨_, hJ⟩ h.symm).elim
    · have h1 := eq_of_layer_eq s'.2.1 0 (mem_singleton 0) (Or.inl rfl) h.symm
      have h2 := s'.2.2
      rw [h1, Finset.card_image_of_injective _ hg, s.2.2] at h2
      exact absurd h2 (by decide)
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (Finset.image_injective hg (eq_of_layer_eq
        (K.image_target_mem _ s.2.1) _ hJ (Or.inr (hB _ s.2.1)) h)))
    · exact (layer_openDisc_ne ⟨_, hJ⟩ h.symm).elim
    · exact (layer_openDisc_ne ⟨_, hJ⟩ h).elim
    · exact (layer_openDisc_ne ⟨_, hJ⟩ h).elim
    · exact congrArg (Sum.inr ∘ Sum.inr) ((FurtherNotions.SurfaceCircles.bijective_mk_marked T).1
        (mk_eq_of_layer_eq (circlePoint_injective W) ⟨_, hJ⟩ h))
  have hr : range F = {e | (3, e) ∈ K.exists_decomposition.choose.cells} := by
    ext e
    rw [mem_ofPred_eq, K.exists_decomposition.choose_spec.1]
    simp only [mem_union, mem_iUnion, mem_singleton_iff, mem_insert_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨s | s | i, rfl⟩
      · exact Or.inl (Or.inl ⟨s, s.2.1, by rw [s.2.2], rfl⟩)
      · exact Or.inl (Or.inr ⟨s, s.2.1, Or.inl ⟨s.2.2.symm, rfl⟩⟩)
      · exact Or.inr ⟨i, Or.inl ⟨trivial, rfl⟩⟩
    · rintro ((⟨s, hs, h, rfl⟩ | ⟨s, hs, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩) | ⟨i, ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩)
      · exact ⟨.inl ⟨s, hs, by omega⟩, rfl⟩
      · exact ⟨.inr (.inl ⟨s, hs, h.symm⟩), rfl⟩
      · have := (T'.smooth s hs).1
        omega
      · exact ⟨.inr (.inr i), rfl⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
  rw [← hr, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hF, Nat.card_sum, Nat.card_sum,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq, add_assoc]

/-- **No further condition.**  The decomposition follows from the other properties: it exists for
every triangulation of the collapsed cobordism that restricts to that of the target. -/
theorem exists_decomposition_of_target_point {h : L.stdRealization ≃ₜ W.Collapsed}
    {target : Fin T'.triangulation.numVertices → Fin m} (htarget : StrictMono target)
    (hpoint : ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
      (hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization),
      ∃ hy : (stdSimplex.map target x : Fin m → ℝ) ∈ L.stdRealization, h ⟨_, hy⟩ =
        Quot.mk _ (W.targetCollar (⟨0, le_rfl⟩, T'.triangulation.toHomeomorph ⟨_, hx⟩))) :
    ∃ D : CellDecomposition (TubedCobordism W),
      D.cells = (⋃ s ∈ L.faces, {(s.card - 1, layer (openSimplex h s) {0})}) ∪
        (⋃ s ∈ T'.triangulation.complex.faces,
          {(s.card, layer (openSimplex h (s.image target)) (Ioo 0 1)),
            (s.card - 1, layer (openSimplex h (s.image target)) {1})}) ∪
        (⋃ j : ι, {(3, layer (openDisc (p j)) (Ioo 0 1)), (2, layer (openDisc (p j)) {0}),
          (2, layer (openDisc (p j)) {1})}) ∧
      ∀ j : ι, ∀ t ∈ ({0, 1} : Set unitInterval),
        (0, layer {Sum.inl (circlePoint W (p j))} {t}) ∈ D.cells :=
  exists_decomposition_tubedCobordism T' h htarget.injective hpoint

open ShortProofs.TuraevViroExtended (sidePoint) in
/-- **The tubes.**  The cobordism with tubes is `W` with a solid tube `D² × [0, 1]` glued to each of
its sides: the point `(z, t)` with `z` on the rim is the point over `(t, z)` of the side.  The
homeomorphism keeps the source and the target and takes the discs to those of the solid tubes, at
every height. -/
theorem exists_homeomorph_solidTubes [TopologicalSpace ι] [DiscreteTopology ι]
    (c : ι × Circle ≃ₜ N.carrier) :
    ∃ f : TubedCobordism W ≃ₜ
        Quot fun a b : W.carrier ⊕ (ι × Metric.closedBall (0 : ℂ) 1) × unitInterval =>
          ∃ (j : ι) (z : Metric.closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1) (t : unitInterval),
            a = .inl (sidePoint W t (c (j, ⟨z, mem_sphere_zero_iff_norm.2 hz⟩))) ∧
              b = .inr ((j, z), t),
      (∀ q h, f ⟨(Quot.mk _ (.inl (Quot.mk _ (W.sourceCollar (⟨0, le_rfl⟩, q)))), 0), h⟩ =
        Quot.mk _ (.inl (W.sourceCollar (⟨0, le_rfl⟩, q)))) ∧
      (∀ q h, f ⟨(Quot.mk _ (.inl (Quot.mk _ (W.targetCollar (⟨0, le_rfl⟩, q)))), 1), h⟩ =
        Quot.mk _ (.inl (W.targetCollar (⟨0, le_rfl⟩, q)))) ∧
      ∀ (j : ι) (t : unitInterval), f '' layer (openDisc (c (j, 1))) {t} =
        (fun z => Quot.mk _ (.inr ((j, z), t))) '' {z | ‖z.1‖ < 1} :=
  exists_homeomorph_withSolidTubes c

end Cells

section Values

open PreAbstractSimplicialComplex

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

section Closed

variable {W : TwoBordism
    (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))
    (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))} {m : ℕ}
  {L : AbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  (K : RelativeTriangulation W emptySurface emptySurface L Q)

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **Closed manifolds: the factors.**  Every vertex counts `(dim C)⁻¹` and every edge the dimension
of its label. -/
theorem weight_closed (ℓ : K.Edge → SimpleClass C) :
    K.weight k r.1 D.1 ℓ =
      (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹ ^ m *
        ∏ᶠ e : L.OrdEdge, PivotalCategoryB.scalarDim k (ℓ (Sum.inl e)).out := by
  classical
  have hD : D.1⁻¹ ^ 2 = (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹ := by
    rw [inv_pow, show D.1 ^ 2 = _ from D.2]
    rfl
  have hv : ∀ x : Fin m, ¬ K.IsBoundaryVertex (Sum.inl x) := fun x ⟨y, _⟩ => y.elim0
  have he : ∀ e : L.OrdEdge, ¬ K.IsBoundaryEdge (Sum.inl e) := fun e ⟨a, _⟩ => a.1.1.elim0
  have : IsEmpty (Fin emptySurface.triangulation.numVertices) := ⟨fun x => x.elim0⟩
  have : IsEmpty emptySurface.triangulation.complex.OrdEdge := ⟨fun a => a.1.1.elim0⟩
  refine congrArg₂ (· * ·) ?_ ?_
  · refine (Fintype.prod_sum_type _).trans ((congrArg₂ (· * ·) (Finset.prod_congr rfl fun x _ =>
      if_neg (hv x)) (Fintype.prod_empty _)).trans ?_)
    rw [mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hD]
  · refine (finprod_comp_equiv (Equiv.sumEmpty L.OrdEdge _).symm).symm.trans ?_
    exact finprod_congr fun e => if_neg (he e)

/-- **Closed manifolds: the tetrahedra.**  Their contraction is that of Barrett and Westbury. -/
theorem contraction_closed (ℓ : L.OrdEdge → SimpleClass C) : ∀ a b,
    K.contraction k ℓ (PiTensorProduct.tprod k a) =
      (StateSum.categoryModel k C).contraction (fun a b c => modelBasis k a b c)
          L.toPreAbstractSimplicialComplex Qᶜ (fun e => label k (ℓ e)) •
        PiTensorProduct.tprod k b := by
  intro a b
  have : Finite L.OrdTriangle := Subtype.finite
  have : IsEmpty emptySurface.triangulation.complex.OrdTriangle := ⟨fun t => t.1.1.elim0⟩
  let _ : Fintype (∀ t, DiscClosure.State k ℓ t) := Fintype.ofFinite _
  unfold RelativeTriangulation.contraction StateSum.Model.contraction
  rw [finsum_eq_sum_of_fintype, LinearMap.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) ((Finset.sum_smul).symm.trans
    (congrArg (· • _) (finsum_eq_sum_of_fintype _).symm))
  refine (LinearMap.smul_apply _ _ _).trans (congrArg (_ • ·) ?_)
  refine (congrArg (LinearMap.toSpanSingleton k _ _) (PiTensorProduct.lift.tprod _)).trans ?_
  refine (congrArg₂ (· • ·) (Finset.prod_of_isEmpty _) (congrArg _ (funext isEmptyElim))).trans
    (one_smul k _)

/-- The vector of all cells of a closed manifold is the number that its tetrahedra give. -/
theorem labelledValue_closed (Y : Fin 0 → Center C) (ℓ : K.Edge → SimpleClass C) : ∀ a b,
    K.labelledValue k Y ℓ (PiTensorProduct.tprod k a) =
      (StateSum.categoryModel k C).contraction (fun a b c => modelBasis k a b c)
          L.toPreAbstractSimplicialComplex Qᶜ (fun e => label k (ℓ (Sum.inl e))) •
        PiTensorProduct.tprod k b := by
  intro a b
  have : IsEmpty emptySurface.triangulation.complex.OrdEdge := ⟨fun a => a.1.1.elim0⟩
  have : IsEmpty emptySurface.triangulation.complex.OrdTriangle := ⟨fun t => t.1.1.elim0⟩
  unfold RelativeTriangulation.labelledValue
  let NS : emptySurface.triangulation.complex.OrdTriangle ⊕ Fin 0 → Type _ := fun f =>
    (𝟙_ C ⟶ StringNet.discWord (emptySurface.closure.colours Y f) (StringNet.boundaryWord
      emptySurface.closure.toMap emptySurface.closure.orientation emptySurface.closure.base.1
        (fun e => (ℓ (Sum.inl (K.sourceEdge e))).out) f))
  let NT : emptySurface.triangulation.complex.OrdTriangle ⊕ Fin 0 → Type _ := fun f =>
    (𝟙_ C ⟶ StringNet.discWord (emptySurface.closure.colours Y f) (StringNet.boundaryWord
      emptySurface.closure.toMap emptySurface.closure.orientation emptySurface.closure.base.1
        (fun e => (ℓ (Sum.inl (K.targetEdge e))).out) f))
  let _ : ∀ f, AddCommMonoid (NS f) := fun f => inferInstanceAs (AddCommMonoid (_ ⟶ _))
  let _ : ∀ f, Module k (NS f) := fun f => inferInstanceAs (Module k (_ ⟶ _))
  let _ : ∀ f, AddCommMonoid (NT f) := fun f => inferInstanceAs (AddCommMonoid (_ ⟶ _))
  let _ : ∀ f, Module k (NT f) := fun f => inferInstanceAs (Module k (_ ⟶ _))
  have hmid : PiTensorProduct.tmulEquivDep k NT (TensorProduct.map (K.contraction k (ℓ ∘ Sum.inl))
        (PiTensorProduct.map fun j : Fin 0 => Linear.rightComp k (𝟙_ C)
          ((Y j).1 ◁ eqToHom (K.boundaryWord_disc (fun e => (ℓ (Sum.inl e)).out) j)))
        ((PiTensorProduct.tmulEquivDep k NS).symm (PiTensorProduct.tprod k a))) =
      (StateSum.categoryModel k C).contraction (fun a b c => modelBasis k a b c)
          L.toPreAbstractSimplicialComplex Qᶜ (fun e => label k (ℓ (Sum.inl e))) •
        PiTensorProduct.tprod k (isEmptyElim : ∀ f, NT f) := by
    rw [PiTensorProduct.tmulEquivDep_symm_apply k NS a]
    have h := contraction_closed k K (ℓ ∘ Sum.inl) (fun t => a (Sum.inl t)) fun t => isEmptyElim t
    refine Eq.trans (congrArg (PiTensorProduct.tmulEquivDep k NT)
      ((TensorProduct.map_tmul _ _ _ _).trans
        (congrArg₂ (fun x y => x ⊗ₜ[k] y) h (PiTensorProduct.map_tprod _ _)))) ?_
    refine Eq.trans (congrArg (PiTensorProduct.tmulEquivDep k NT)
      (TensorProduct.smul_tmul' _ _ _).symm) ?_
    refine (map_smul _ _ _).trans (congrArg (_ • ·) ?_)
    exact (PiTensorProduct.tmulEquivDep_apply k NT _ _).trans
      (congrArg (PiTensorProduct.tprod k) (funext fun f => isEmptyElim f))
  let A := labelledCylinder k emptySurface.closure.toMap emptySurface.closure.orientation
    emptySurface.closure.base (emptySurface.closure.colours Y)
    (fun e => (ℓ (Sum.inl (K.targetEdge e))).out) (fun x => (ℓ (Sum.inr (Sum.inr x))).out)
    fun e => (ℓ (Sum.inr (Sum.inl e))).out
  refine Eq.trans (congrArg A hmid) ((map_smul A _ _).trans (congrArg (_ • ·) ?_))
  exact LabelledCylinderSanity.labelledCylinder_tprod_of_isEmpty k _ _ _ _ _ _ _ _ _

/-- **Closed manifolds: the state sum.**  It is that of Barrett and Westbury. -/
theorem value_closed (Y : Fin 0 → Center C) :
    K.value k Y r D =
      ((PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹ ^ m *
        ∑ᶠ ℓ : L.OrdEdge → SimpleClass C,
          (StateSum.categoryModel k C).contraction (fun a b c => modelBasis k a b c)
              L.toPreAbstractSimplicialComplex Qᶜ (fun e => label k (ℓ e)) *
            ∏ᶠ e, PivotalCategoryB.scalarDim k (ℓ e).out) • LinearMap.id := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite L.OrdEdge := Subtype.finite
  have : IsEmpty (Fin emptySurface.triangulation.numVertices) := ⟨fun x => x.elim0⟩
  have : IsEmpty emptySurface.triangulation.complex.OrdEdge := ⟨fun a => a.1.1.elim0⟩
  have : IsEmpty emptySurface.triangulation.complex.OrdTriangle := ⟨fun t => t.1.1.elim0⟩
  let _ : Fintype (L.OrdEdge → SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype (K.Edge → SimpleClass C) := Fintype.ofFinite _
  let d := (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹
  let g : (L.OrdEdge → SimpleClass C) → k := fun ℓ =>
    (StateSum.categoryModel k C).contraction (fun a b c => modelBasis k a b c)
        L.toPreAbstractSimplicialComplex Qᶜ (fun e => label k (ℓ e)) *
      ∏ᶠ e, PivotalCategoryB.scalarDim k (ℓ e).out
  refine @DirectSum.linearMap_ext _ _ _ _ _ _ (fun a b => Classical.propDecidable _) _ _ _ _ _
    fun l => PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
  let z := emptySurface.closure.include_ k Y l (PiTensorProduct.tprod k a)
  show K.value k Y r D z = (d ^ m * ∑ᶠ ℓ, g ℓ) • z
  have hterm : ∀ ℓ : K.Edge → SimpleClass C, (K.weight k r.1 D.1 ℓ •
      (emptySurface.closure.include_ k Y (ℓ ∘ Sum.inr ∘ Sum.inl) ∘ₗ K.labelledValue k Y ℓ ∘ₗ
        DirectSum.component k (emptySurface.triangulation.complex.OrdEdge → SimpleClass C)
          (fun l => StringNet.extendedLabelledStateSpace k emptySurface.closure.toMap
            emptySurface.closure.orientation emptySurface.closure.base
            (emptySurface.closure.colours Y) fun e => (l e).out) (ℓ ∘ Sum.inl ∘ K.sourceEdge))) z =
      (d ^ m * g (ℓ ∘ Sum.inl)) • z := by
    intro ℓ
    have hinc : ∀ (l l' : emptySurface.triangulation.complex.OrdEdge → SimpleClass C) (a b),
        emptySurface.closure.include_ k Y l (PiTensorProduct.tprod k a) =
          emptySurface.closure.include_ k Y l' (PiTensorProduct.tprod k b) := by
      intro l l' a b
      obtain rfl : l = l' := Subsingleton.elim _ _
      exact congrArg _ (congrArg _ (funext fun f => isEmptyElim f))
    have hz : z = emptySurface.closure.include_ k Y (ℓ ∘ Sum.inl ∘ K.sourceEdge)
      (PiTensorProduct.tprod k fun f => isEmptyElim f) := hinc _ _ _ _
    have hl : K.labelledValue k Y ℓ (DirectSum.component k
        (emptySurface.triangulation.complex.OrdEdge → SimpleClass C)
          (fun l => StringNet.extendedLabelledStateSpace k emptySurface.closure.toMap
            emptySurface.closure.orientation emptySurface.closure.base
            (emptySurface.closure.colours Y) fun e => (l e).out) (ℓ ∘ Sum.inl ∘ K.sourceEdge) z) =
        (StateSum.categoryModel k C).contraction (fun a b c => modelBasis k a b c)
            L.toPreAbstractSimplicialComplex Qᶜ (fun e => label k (ℓ (Sum.inl e))) •
          PiTensorProduct.tprod k fun f => isEmptyElim f := by
      rw [hz]
      exact (congrArg _ (RelativeComplexSanity.component_include k Y _ _)).trans
        (labelledValue_closed k K Y ℓ _ _)
    refine (LinearMap.smul_apply _ _ _).trans ?_
    refine (congrArg₂ (· • ·) (weight_closed k r D K ℓ) ((congrArg
      (emptySurface.closure.include_ k Y (ℓ ∘ Sum.inr ∘ Sum.inl)) hl).trans
        ((map_smul _ _ _).trans (congrArg (_ • ·) (hinc _ l _ a))))).trans ?_
    rw [smul_smul]
    exact congrArg (· • z) ((mul_assoc _ _ _).trans (congrArg (_ * ·) (mul_comm _ _)))
  refine (RelativeComplexSanity.finsum_apply (k := k) _ z).trans
    ((Finset.sum_congr rfl fun ℓ _ => hterm ℓ).trans ?_)
  rw [← Finset.sum_smul, ← Finset.mul_sum, finsum_eq_sum_of_fintype]
  congr 2
  exact Fintype.sum_equiv ((Equiv.sumEmpty L.OrdEdge _).arrowCongr (Equiv.refl _)) _ _ fun ℓ => rfl

end Closed

section Ball

open RelativeComplex (mapTriangle)

/-- The tetrahedron on four vertices. -/
abbrev tetrahedron : PreAbstractSimplicialComplex (Fin 4) :=
  (⊤ : AbstractSimplicialComplex (Fin 4)).toPreAbstractSimplicialComplex

/-- The triangles of the tetrahedron are those of `S²`. -/
theorem mapTriangle_surjective {f : Fin 4 → Fin 4} (hf : StrictMono f)
    (hA : ∀ s ∈ sphereComplex.faces, s.image f ∈ tetrahedron.faces) :
    Function.Surjective (mapTriangle f hf hA) := by
  obtain rfl : f = id := (StrictMono.range_inj hf strictMono_id).1
    ((Finite.surjective_of_injective hf.injective).range_eq.trans Set.range_id.symm)
  refine fun t => ⟨⟨t.1, t.2.1, t.2.2.1, mem_sphereComplex.2
    ⟨Finset.insert_nonempty _ _, fun h => ?_⟩⟩, rfl⟩
  exact absurd ((congrArg Finset.card h).symm.trans_le Finset.card_le_three) (by decide)

/-- Its vertices have one increasing order. -/
theorem subsingleton_ordTetrahedron : Subsingleton tetrahedron.OrdTetrahedron := by
  have key : ∀ a b c d : Fin 4, a < b → b < c → c < d → (a, b, c, d) = (0, 1, 2, 3) := by decide
  exact ⟨fun σ σ' => Subtype.ext ((key _ _ _ _ σ.2.1 σ.2.2.1 σ.2.2.2.1).trans
    (key _ _ _ _ σ'.2.1 σ'.2.2.1 σ'.2.2.2.1).symm)⟩

variable {V : TwoBordism (emptyBordism (ClosedOrientedManifold.empty 1)
    (ClosedOrientedManifold.empty 1)) (BordismB.sphere 1)} {Q : Set (Fin 4 → Fin 4)}

/-- **One tetrahedron.**  The ball with `S²` as source takes the basis vectors of its four triangles
to the partition function of the tetrahedron between them, its 6j-symbol. -/
theorem contraction_ball_tprod
    (K : RelativeTriangulation (BordismPresentation.timeReverse V) sphereSurface emptySurface ⊤ Q)
    (ℓ : tetrahedron.OrdEdge → SimpleClass C)
    (s : ∀ t, DiscClosure.State k ℓ t) (σ) (b) :
    K.contraction k ℓ (PiTensorProduct.tprod k fun t =>
      sphereSurface.closure.triangleStateVector k (ℓ ∘ K.sourceEdge) t
        (s (mapTriangle K.source K.source_strictMono K.image_source_mem t))) =
      (StateSum.categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c) Qᶜ
        (fun e => label k (ℓ e)) s σ • PiTensorProduct.tprod k b := by
  classical
  have : Finite tetrahedron.OrdTriangle := Subtype.finite
  have : IsEmpty emptySurface.triangulation.complex.OrdTriangle := ⟨fun t => t.1.1.elim0⟩
  let _ : Fintype (∀ t, DiscClosure.State k ℓ t) := Fintype.ofFinite _
  let _ : Unique tetrahedron.OrdTetrahedron :=
    ⟨⟨σ⟩, fun σ' => subsingleton_ordTetrahedron.elim σ' σ⟩
  unfold RelativeTriangulation.contraction
  have hc : ∀ (s' : ∀ t, DiscClosure.State k ℓ t) t,
      sphereSurface.closure.triangleCoordinates k (ℓ ∘ K.sourceEdge) t
        (sphereSurface.closure.triangleStateVector k (ℓ ∘ K.sourceEdge) t
          (s (mapTriangle K.source K.source_strictMono K.image_source_mem t)))
        (s' (mapTriangle K.source K.source_strictMono K.image_source_mem t)) =
      if s' (mapTriangle K.source K.source_strictMono K.image_source_mem t) =
        s (mapTriangle K.source K.source_strictMono K.image_source_mem t) then 1 else 0 :=
    fun s' t => (congrFun (StateVectorSanity.triangleCoordinates_triangleVector k
      sphereSurface.closure (ℓ ∘ K.sourceEdge) t _) _).trans (Pi.single_apply _ _ _)
  rw [finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_eq_single s]
  · refine (LinearMap.smul_apply _ _ _).trans (congrArg₂ (· • ·) ?_ ?_)
    · exact (finprod_unique _).trans (congrArg _ (Subsingleton.elim _ _))
    · refine (congrArg (LinearMap.toSpanSingleton k _ _) (PiTensorProduct.lift.tprod _)).trans ?_
      refine (congrArg₂ (· • ·) (Finset.prod_eq_one fun t _ => (hc s t).trans (if_pos rfl))
        (congrArg _ (funext isEmptyElim))).trans (one_smul k _)
  · intro s' _ hs'
    obtain ⟨t', ht'⟩ := Function.ne_iff.1 hs'
    obtain ⟨t, rfl⟩ := mapTriangle_surjective K.source_strictMono K.image_source_mem t'
    refine (LinearMap.smul_apply _ _ _).trans ?_
    refine (congrArg (_ • ·) (congrArg (LinearMap.toSpanSingleton k _ _)
      ((PiTensorProduct.lift.tprod _).trans
        (Finset.prod_eq_zero (@Finset.mem_univ _ (_) t) ((hc s' t).trans (if_neg ht')))))).trans ?_
    exact (congrArg (_ • ·) (zero_smul k _)).trans (smul_zero _)
  · exact fun h => absurd (Finset.mem_univ s) h

/-- The vector of the ball with `S²` as target has the 6j-symbols as coordinates. -/
theorem coordinates_contraction_ball [Fintype sphereSurface.triangulation.complex.OrdTriangle]
    (K : RelativeTriangulation V emptySurface sphereSurface ⊤ Q)
    (ℓ : tetrahedron.OrdEdge → SimpleClass C)
    (s : ∀ t, DiscClosure.State k ℓ t) (σ) (a) :
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k _ k).compLinearMap fun t =>
        LinearMap.proj (s (mapTriangle K.target K.target_strictMono K.image_target_mem t)) ∘ₗ
          sphereSurface.closure.triangleCoordinates k (ℓ ∘ K.targetEdge) t)
      (K.contraction k ℓ (PiTensorProduct.tprod k a)) =
      (StateSum.categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c) Qᶜ
        (fun e => label k (ℓ e)) s σ := by
  classical
  have : Finite tetrahedron.OrdTriangle := Subtype.finite
  have : IsEmpty emptySurface.triangulation.complex.OrdTriangle := ⟨fun t => t.1.1.elim0⟩
  let _ : Fintype (∀ t, DiscClosure.State k ℓ t) := Fintype.ofFinite _
  let _ : Unique tetrahedron.OrdTetrahedron :=
    ⟨⟨σ⟩, fun σ' => subsingleton_ordTetrahedron.elim σ' σ⟩
  have hc : ∀ (s' : ∀ t, DiscClosure.State k ℓ t) t,
      sphereSurface.closure.triangleCoordinates k (ℓ ∘ K.targetEdge) t
        (sphereSurface.closure.triangleStateVector k (ℓ ∘ K.targetEdge) t
          (s' (mapTriangle K.target K.target_strictMono K.image_target_mem t)))
        (s (mapTriangle K.target K.target_strictMono K.image_target_mem t)) =
      if s (mapTriangle K.target K.target_strictMono K.image_target_mem t) =
        s' (mapTriangle K.target K.target_strictMono K.image_target_mem t) then 1 else 0 :=
    fun s' t => (congrFun (StateVectorSanity.triangleCoordinates_triangleVector k
      sphereSurface.closure (ℓ ∘ K.targetEdge) t _) _).trans (Pi.single_apply _ _ _)
  have hv : K.contraction k ℓ (PiTensorProduct.tprod k a) = ∑ s' : ∀ t, DiscClosure.State k ℓ t,
      (StateSum.categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c) Qᶜ
        (fun e => label k (ℓ e)) s' σ • PiTensorProduct.tprod k fun t =>
          sphereSurface.closure.triangleStateVector k (ℓ ∘ K.targetEdge) t
            (s' (mapTriangle K.target K.target_strictMono K.image_target_mem t)) := by
    unfold RelativeTriangulation.contraction
    rw [finsum_eq_sum_of_fintype, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun s' _ => (LinearMap.smul_apply _ _ _).trans
      (congrArg₂ (· • ·) ((finprod_unique _).trans (congrArg _ (Subsingleton.elim _ _))) ?_)
    exact (congrArg (LinearMap.toSpanSingleton k _ _) ((PiTensorProduct.lift.tprod _).trans
      (Finset.prod_of_isEmpty _))).trans (one_smul k _)
  rw [hv, map_sum, Finset.sum_eq_single s]
  · rw [map_smul, PiTensorProduct.lift.tprod]
    exact (congrArg (_ • ·) (Finset.prod_eq_one fun t _ => (hc s t).trans (if_pos rfl))).trans
      (mul_one _)
  · intro s' _ hs'
    obtain ⟨t', ht'⟩ := Function.ne_iff.1 hs'
    obtain ⟨t, rfl⟩ := mapTriangle_surjective K.target_strictMono K.image_target_mem t'
    rw [map_smul, PiTensorProduct.lift.tprod]
    exact (congrArg (_ • ·) (Finset.prod_eq_zero (@Finset.mem_univ _ (_) t)
      ((hc s' t).trans (if_neg (Ne.symm ht'))))).trans (smul_zero _)
  · exact fun h => absurd (Finset.mem_univ s) h

end Ball

section Weight

variable {N : ClosedOrientedManifold 1} {reversed : Bool}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N} {ι : Type} {p : ι → N.carrier}
  {W : TwoBordism S S'} {T : SurfaceTriangulation reversed S p}
  {T' : SurfaceTriangulation reversed S' p} {m : ℕ} {L : AbstractSimplicialComplex (Fin m)}
  {Q : Set (Fin 4 → Fin m)} (K : RelativeTriangulation W T T' L Q)

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **Trivial labels.**  Vertices on the boundary count half: with `n` vertices in the source, `n'`
in the target and `m` below the collar, the factors of the trivial labelling multiply to
`D ^ (n - n' - 2 m)`. -/
theorem weight_unit :
    D.1⁻¹ ^ T.triangulation.numVertices * K.weight k r.1 D.1 (fun _ => SimpleClass.unit k C) =
      D.1⁻¹ ^ (2 * m + T'.triangulation.numVertices) := by
  classical
  have hone : ∀ e : K.Edge, (if K.IsBoundaryEdge e then r.1 (SimpleClass.unit k C) else
      PivotalCategoryB.scalarDim k (SimpleClass.unit k C).out) = 1 := fun e => by
    rw [r.2.2.2, scalarDim_unit_out, ite_self]
  unfold RelativeTriangulation.weight
  rw [finprod_congr hone, finprod_one, mul_one, Fintype.prod_sum_type]
  have hs : (Finset.univ.filter fun x : Fin m => K.IsBoundaryVertex (Sum.inl x)).card =
      T.triangulation.numVertices := by
    rw [show (Finset.univ.filter fun x : Fin m => K.IsBoundaryVertex (Sum.inl x)) =
      Finset.univ.image K.source from by ext; simp [RelativeTriangulation.IsBoundaryVertex],
      Finset.card_image_of_injective _ K.source_strictMono.injective, Finset.card_univ,
      Fintype.card_fin]
  have hn : D.1⁻¹ ^ T.triangulation.numVertices =
      ∏ x : Fin m, if K.IsBoundaryVertex (Sum.inl x) then D.1⁻¹ else 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hs]
  rw [hn, ← mul_assoc, ← Finset.prod_mul_distrib, pow_add, pow_mul]
  refine congrArg₂ (· * ·) ((Finset.prod_congr rfl fun x _ => ?_).trans (Fin.prod_const m _))
    ((Finset.prod_congr rfl fun x _ => if_pos trivial).trans (Fin.prod_const _ _))
  split_ifs <;> ring

end Weight

/-- **The 3-sphere.**  The state sum of the boundary of the 4-simplex is `(dim C)⁻¹`. -/
theorem value_sphere (Y : Fin 0 → Center C)
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0) :
    sphere.value k Y r D =
      (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹ • LinearMap.id :=
  (threeSphereCobordism.value_toRelativeTriangulation k Y r D).trans
    (value_threeSphere k Y r D hdim)

variable {N : ClosedOrientedManifold 1} {reversed : Bool}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N} {ι : Type} {p : ι → N.carrier}
  {W : TwoBordism S S'} {T : SurfaceTriangulation reversed S p}
  {T' : SurfaceTriangulation reversed S' p} (K : CobordismTriangulation W T T')

/-- **Gluing.**  The state sum is the map of the triangulation relative to its boundary, followed by
the operator of the cylinder over the target: the collar glued to the triangulation. -/
theorem value_eq_projector_comp (Y : ι → Center C) : K.toRelativeTriangulation.value k Y r D =
    T'.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D :=
  K.value_toRelativeTriangulation k Y r D

/-- The image of the state sum lies in the space of the theory: the operator of the cylinder over
the target fixes it. -/
theorem projector_comp_value (Y : ι → Center C)
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0) :
    T'.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.toRelativeTriangulation.value k Y r D =
      K.toRelativeTriangulation.value k Y r D := by
  rw [value_eq_projector_comp]
  exact (LinearMap.comp_assoc _ _ _).symm.trans (congrArg (· ∘ₗ _)
    (ShortProofs.TuraevViroExtended.projector_comp_self k T'.closure ⟨r.1, r.2.1⟩ hdim Y))

/-- **Composition.**  When a second cobordism is glued to the target, the operator of the collar
between the two is absorbed: one collar, over the last surface, is enough. -/
theorem value_comp_value [Fintype ι] {S'' : BordismB (ClosedOrientedManifold.empty 1) N}
    {W' : TwoBordism S' S''} {T'' : SurfaceTriangulation reversed S'' p}
    (K' : CobordismTriangulation W' T' T'') (Y : ι → Center C) (hD : D.1 ≠ 0) :
    K'.toRelativeTriangulation.value k Y r D ∘ₗ K.toRelativeTriangulation.value k Y r D =
      T''.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K'.relative.map k Y r D ∘ₗ
        K.relative.map k Y r D := by
  rw [K.value_toRelativeTriangulation, K'.value_toRelativeTriangulation]
  exact TuraevViro.value_comp_value k K K' Y r D hD

/-- **The tubes.**  Morphisms of the colours slide along the tubes: the state sum commutes with the
maps that they induce on the spaces of the two surfaces. -/
theorem value_comp_colourMap [Fintype ι] {Y Y' : ι → Center C} (g : ∀ j, Y j ⟶ Y' j) :
    K.toRelativeTriangulation.value k Y' r D ∘ₗ T.closure.colourMap k g =
      T'.closure.colourMap k g ∘ₗ K.toRelativeTriangulation.value k Y r D := by
  open ShortProofs.TuraevViroExtended in
  rw [value_eq_projector_comp, value_eq_projector_comp, LinearMap.comp_assoc]
  refine (congrArg _ (map_comp_colourMap k K.relative g r D)).trans ?_
  rw [← LinearMap.comp_assoc, ← colourMap_comp_projector, LinearMap.comp_assoc]

end Values

end TuraevViro.RelativeTriangulationSanity
