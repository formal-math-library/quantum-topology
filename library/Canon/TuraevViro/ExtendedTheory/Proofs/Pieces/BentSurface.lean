/-
Triangulated surfaces out of the empty curve and their bent copies.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.BendTwo
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelDiscs
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelRange
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelReindex
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.Copy
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.PositiveOrdering
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.Proofs.RangeValue
import Canon.Lemmas.Triangulation.CellBarycentre

/-!
# Bending surfaces out of the empty curve

A surface out of the empty curve and the same surface bent have the same triangulations, up to
the names of the discs, so their closures by discs are relabellings of each other.  The
collapsed cobordism of a bent cobordism is the collapsed cobordism, so the relabelling carries
state sums of cobordisms to state sums of bent cobordisms.

## Main results

* `ShortProofs.TuraevViroExtended.isRelabelling_bendIn`: the two closures by discs.
* `ShortProofs.TuraevViroExtended.rangeRelabel_rangeValue_bendTwo`: **state sums correspond.**
-/

universe w v u

open Function CategoryTheory MonoidalCategory TensorCat BordismB TuraevViro TuraevViro.Excision
open ShortProofs.TuraevViroExtended.Pieces (IsRelabelling)
open ShortProofs.TuraevViro (bendTwo rangeValue)
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {N : ClosedOrientedManifold 1} {S S' : BordismB (ClosedOrientedManifold.empty 1) N}
  {ι ι' : Type} {p : ι → N.carrier}
  {p' : ι' → (N.sum (ClosedOrientedManifold.empty 1).reverse).carrier}
  {T : SurfaceTriangulation false S p} {T₁ : SurfaceTriangulation false S.bendIn p'}

/-- The outgoing side of a bent cobordism out of the empty curve is that of the cobordism. -/
theorem sameSegment_bendTwo_iff (W : TwoBordism S S') (a b : W.carrier) :
    (bendTwo W).SameSegment a b ↔ W.SameSegment a b := by
  constructor
  · rintro ⟨u, u', y | y, ha, hb⟩
    · exact ⟨u, u', y, ha, hb⟩
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) y
  · rintro ⟨u, u', y, ha, hb⟩
    exact ⟨u, u', Sum.inl y, ha, hb⟩

/-- The collapsed cobordism of a bent one. -/
def collapsedBendTwo (W : TwoBordism S S') : W.Collapsed ≃ₜ (bendTwo W).Collapsed where
  toEquiv := Quot.congr (Equiv.refl W.carrier) fun a b => (sameSegment_bendTwo_iff W a b).symm
  continuous_toFun := continuous_quot_lift _ continuous_quot_mk
  continuous_invFun := continuous_quot_lift _ continuous_quot_mk

variable (hT : T₁.triangulation = T.triangulation) (e : ι ≃ ι')
  (hp : ∀ a, p' (e a) = Sum.inl (p a))

include hp in
/-- **The closures by discs of a surface and of its bent copy.** -/
theorem isRelabelling_bendIn :
    IsRelabelling T.closure T₁.closure
      (finCongr (congrArg TriangulationB.numVertices hT).symm) e := by
  obtain ⟨K, sm, mk, sim, D⟩ := T
  obtain ⟨K₁, sm₁, mk₁, sim₁, D₁⟩ := T₁
  dsimp only at hT
  subst hT
  refine IsRelabelling.of_marked_eq D D₁ rfl rfl e fun a => ?_
  have h : K₁.simplex {mk₁ (e a)} = K₁.simplex {mk a} := by
    refine (sim₁ (e a)).trans (Eq.trans ?_ (sim a).symm)
    rw [hp a]
    rfl
  exact Finset.singleton_injective
    (TriangulationB.eq_of_simplex_eq (K₁.singleton_mem _) (K₁.singleton_mem _) h)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) (Y : ι' → Center C)

omit Y in
/-- The state sum of a relative complex read with an equal set of positive orderings. -/
theorem map_copyRelative_refl {n n' m : ℕ} {κ : Type} [Fintype κ]
    {A : PreAbstractSimplicialComplex (Fin n)} {O : Set (Fin 3 → Fin n)} {v : κ → Fin n}
    {A' : PreAbstractSimplicialComplex (Fin n')} {O' : Set (Fin 3 → Fin n')} {v' : κ → Fin n'}
    {L : PreAbstractSimplicialComplex (Fin m)} {Q Q₁ : Set (Fin 4 → Fin m)}
    {U : DiscClosure A O v} {U' : DiscClosure A' O' v'} (R : RelativeComplex U U' L Q)
    (hQ : Q = Q₁) (X : κ → Center C)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) :
    (show RelativeComplex U U' L Q₁ from copyRelative rfl rfl hQ R).map k X r D =
      R.map k X r D := by
  subst hQ
  rfl

variable {T' : SurfaceTriangulation false S' p} {T₁' : SurfaceTriangulation false S'.bendIn p'}
  (hT' : T₁'.triangulation = T'.triangulation) [Fintype ι] [Fintype ι']

include hp hT hT' in
/-- A triangulation of a cobordism gives one of the bent cobordism between the bent surfaces, with
the renamed state sum. -/
theorem exists_bentTriangulation {W : TwoBordism S S'} (K : CobordismTriangulation W T T') :
    ∃ K₁ : CobordismTriangulation (bendTwo W) T₁ T₁',
      K₁.relative.map k Y r D ∘ₗ
          ((isRelabelling_bendIn hT e hp).relabel k Y ⟨r.1, r.2.1⟩).toLinearMap =
        ((isRelabelling_bendIn hT' e hp).relabel k Y ⟨r.1, r.2.1⟩).toLinearMap ∘ₗ
          K.relative.map k (Y ∘ e) r D := by
  obtain ⟨A, sm, mk, sim, D₀⟩ := T
  obtain ⟨A₁, sm₁, mk₁, sim₁, D₁⟩ := T₁
  obtain ⟨A', sm', mk', sim', D₀'⟩ := T'
  obtain ⟨A₁', sm₁', mk₁', sim₁', D₁'⟩ := T₁'
  dsimp only at hT hT'
  subst hT hT'
  let c := collapsedBendTwo W
  have h : IsRelabelling D₀ D₁ (Equiv.refl _) e := isRelabelling_bendIn
    (T := (⟨A₁, sm, mk, sim, D₀⟩ : SurfaceTriangulation false S p))
    (T₁ := (⟨A₁, sm₁, mk₁, sim₁, D₁⟩ : SurfaceTriangulation false S.bendIn p')) rfl e hp
  have h' : IsRelabelling D₀' D₁' (Equiv.refl _) e := isRelabelling_bendIn
    (T := (⟨A₁', sm', mk', sim', D₀'⟩ : SurfaceTriangulation false S' p))
    (T₁ := (⟨A₁', sm₁', mk₁', sim₁', D₁'⟩ : SurfaceTriangulation false S'.bendIn p')) rfl e hp
  have hQ : {s : Fin 4 → Fin K.triangulation.numVertices |
      (K.triangulation.mapHomeomorph c).IsPositiveOrderingOver
        (orientBy false (bendTwo W).orientation) (Quot.mk _) s} =
      {s | K.triangulation.IsPositiveOrderingOver (orientBy false W.orientation) (Quot.mk _) s} :=
    Set.ext fun s => isPositiveOrderingOver_mapHomeomorph_iff K.triangulation c
      (Diffeomorph.refl _ W.carrier _) (fun x => W.orientation.preservesAt_id x) (fun _ => rfl) s
  have hw : ∀ {n : ℕ} {L : PreAbstractSimplicialComplex (Fin n)} {O : Set (Fin 3 → Fin n)}
      {v : ι → Fin n} {v' : ι' → Fin n} {U : DiscClosure L O v} {U' : DiscClosure L O v'}
      (hU : IsRelabelling U U' (Equiv.refl _) e) (a : ι),
      StringNet.walk U'.toMap (U'.base.1 (Sum.inr (e a))) =
        StringNet.walk U.toMap (U.base.1 (Sum.inr a)) := fun hU a =>
    ((hU.isPart.embedding.walk_map (Sum.inr a)).symm.trans (List.map_id' _) :)
  let R := K.relative
  let R₁ : RelativeComplex D₁ D₁' K.triangulation.complex.toPreAbstractSimplicialComplex
      {s | K.triangulation.IsPositiveOrderingOver (orientBy false W.orientation) (Quot.mk _) s} :=
    { source := R.source
      target := R.target
      source_strictMono := R.source_strictMono
      target_strictMono := R.target_strictMono
      singleton_mem := R.singleton_mem
      isManifold := R.isManifold
      isOrientation := R.isOrientation
      boundary_faces := R.boundary_faces
      common_faces := fun a ha a' ha' he => by
        obtain ⟨j, d, hd, hj⟩ := R.common_faces a ha a' ha' he
        exact ⟨e j, d, (hw h j).symm ▸ hd, hj⟩
      source_orientation := R.source_orientation
      target_orientation := R.target_orientation
      disc_sides := fun j => by
        obtain ⟨a, rfl⟩ := e.surjective j
        exact (congrArg (List.map _) (hw h a)).trans
          ((R.disc_sides a).trans (congrArg (List.map _) (hw h' a)).symm) }
  refine ⟨{
    triangulation := K.triangulation.mapHomeomorph c
    relative := copyRelative (P := _) (P' := _) rfl rfl hQ.symm R₁
    source_point := fun x hx hy => ?_
    target_point := fun x hx hy => ?_ }, ?_⟩
  · have key : ∀ f, f = R.source → ∀ hy : (stdSimplex.map f x :
        Fin K.triangulation.numVertices → ℝ) ∈ K.triangulation.complex.stdRealization,
        c (K.triangulation.toHomeomorph ⟨_, hy⟩) =
          Quot.mk _ (W.sourceCollar (⟨0, le_rfl⟩, A₁.toHomeomorph ⟨_, hx⟩)) := by
      rintro f rfl hy
      exact congrArg c (K.source_point x hx hy)
    exact key _ (source_copyRelative rfl rfl hQ.symm R₁) hy
  · have key : ∀ f, f = R.target → ∀ hy : (stdSimplex.map f x :
        Fin K.triangulation.numVertices → ℝ) ∈ K.triangulation.complex.stdRealization,
        c (K.triangulation.toHomeomorph ⟨_, hy⟩) =
          Quot.mk _ (W.targetCollar (⟨0, le_rfl⟩, A₁'.toHomeomorph ⟨_, hx⟩)) := by
      rintro f rfl hy
      exact congrArg c (K.target_point x hx hy)
    exact key _ (target_copyRelative rfl rfl hQ.symm R₁) hy
  · refine Eq.trans ?_ (h.map_comp_relabel_discs k Y h' R R₁ rfl rfl r D)
    exact congrArg (fun f => f ∘ₗ (h.relabel k Y ⟨r.1, r.2.1⟩).toLinearMap)
      (map_copyRelative_refl k R₁ hQ.symm Y r D)

variable (hD₀ : D.1 ≠ 0)

include hD₀ in
/-- **State sums correspond**, for every triangulation of a cobordism of the bent class. -/
theorem rangeRelabel_rangeValue_bendTwo {W : TwoBordism S S'} (K : CobordismTriangulation W T T')
    {W₁ : TwoBordism S.bendIn S'.bendIn}
    (hW : TwoBordism.Class.mk W₁ = TwoBordism.Class.mk (bendTwo W))
    (K₁ : CobordismTriangulation W₁ T₁ T₁')
    (x : LinearMap.range (T.closure.projector k (Y ∘ e) ⟨r.1, r.2.1⟩)) :
    (isRelabelling_bendIn hT' e hp).rangeRelabel k ⟨r.1, r.2.1⟩ Y (rangeValue k r D K (Y ∘ e) x) =
      rangeValue k r D K₁ Y
        ((isRelabelling_bendIn hT e hp).rangeRelabel k ⟨r.1, r.2.1⟩ Y x) := by
  obtain ⟨K₂, hK₂⟩ := exists_bentTriangulation hT e hp k r D Y hT' K
  rw [ShortProofs.TuraevViro.rangeValue_eq_of_mk_eq_mk k r D hD₀ hW K₁ K₂]
  refine Subtype.ext ?_
  exact (LinearMap.congr_fun ((isRelabelling_bendIn hT' e hp).relabel_comp_projector k Y
    ⟨r.1, r.2.1⟩) (K.relative.map k (Y ∘ e) r D x.1)).trans
    (congrArg (T₁'.closure.projector k Y ⟨r.1, r.2.1⟩) (LinearMap.congr_fun hK₂ x.1).symm)

end ShortProofs.TuraevViroExtended

end
