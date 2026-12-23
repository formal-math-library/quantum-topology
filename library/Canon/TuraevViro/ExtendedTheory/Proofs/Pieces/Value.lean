/-
The state sums of classes of cobordisms between pieces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BentDiffeo
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.Proofs.RangeValue
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Piece

/-!
# The values of classes between pieces

The surfaces of two pieces between the same marked curves cut the circles in the same way, so a
class of cobordisms between their surfaces, bent, has a state sum between their spaces.  The one
of an isomorphism is the same for every cobordism of its class, isomorphisms compose and the
identity is the identity, when state sums commute with the operators of the cylinders and these
absorb the identity class.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.Piece.value`: the value of a class.

## Main results

* `Piece.agreeOnCircles_surface`: the surfaces agree on the circles.
* `Piece.value_eq_rangeValue`: the value is the state sum of every triangulation.
* `Piece.value_ofDiffeo`, `Piece.value_id`, `Piece.value_trans`: isomorphisms, identity,
  composition.
-/

universe w v u

open Set Function CategoryTheory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open ShortProofs.TuraevViro (bendTwo rangeValue)
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)

namespace Piece

variable {M N : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {f g h : BordismB M N}

/-- The surface of a piece has exactly the simplices of the bent piece, and its point with given
coordinates on the end is that point of the end. -/
theorem exists_endMap (P : Piece A B f) :
    ∃ ι : Fin (B.sum A.reverse).triangulation.numVertices →
        Fin P.surface.triangulation.numVertices, StrictMono ι ∧
      ∀ (y : (B.sum A.reverse).triangulation.complex.stdRealization),
        P.surface.IsCirclePoint (stdSimplex.map ι
          ⟨y, (B.sum A.reverse).triangulation.complex.realization_subset_stdSimplex y.2⟩)
          ((B.sum A.reverse).triangulation.toHomeomorph y) := by
  classical
  obtain ⟨T, hT, hTP⟩ : ∃ T, T = P.surface ∧ T.triangulation = P.bend.T :=
    ⟨_, rfl, P.surface_triangulation⟩
  rw [← hT]
  obtain ⟨K, sm, mk', sim, D⟩ := T
  dsimp only at hTP
  subst hTP
  refine ⟨P.bend.ι₁, P.bend.strictMono₁, fun y => ?_⟩
  obtain ⟨y', hy'⟩ := HQFT.StateSum.exists_extend_mem_stdRealization
    P.bend.strictMono₁.injective (fun s hs => (P.bend.mem_iff₁ s).2 hs) y
  have he : (stdSimplex.map P.bend.ι₁ ⟨y,
      (B.sum A.reverse).triangulation.complex.realization_subset_stdSimplex y.2⟩ :
        Fin P.bend.T.numVertices → ℝ) = y'.1 := by
    rw [hy']
    funext w
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    by_cases hw : w ∈ range P.bend.ι₁
    · obtain ⟨u, rfl⟩ := hw
      rw [P.bend.strictMono₁.injective.extend_apply, Finset.sum_eq_single u
        (fun b hb hne => absurd (P.bend.strictMono₁.injective (Finset.mem_filter.1 hb).2) hne)
        (by simp)]
      rfl
    · rw [Function.extend_apply' _ _ _ hw]
      exact Finset.sum_eq_zero fun b hb => absurd ⟨b, (Finset.mem_filter.1 hb).2⟩ hw
  have hm : (stdSimplex.map P.bend.ι₁ ⟨y,
      (B.sum A.reverse).triangulation.complex.realization_subset_stdSimplex y.2⟩ :
        Fin P.bend.T.numVertices → ℝ) ∈ P.bend.T.complex.stdRealization := he ▸ y'.2
  refine ⟨hm, (P.bend.apply₁ y ⟨_, hm⟩ fun w => ?_).trans ?_⟩
  · exact (congrFun he _).trans ((congrFun hy' _).trans
      (P.bend.strictMono₁.injective.extend_apply _ _ w))
  · show f.bendIn.outCollar _ = f.bendIn.outCollar _
    rw [halfLineMk_zero_eq (t := (⟨0, le_rfl⟩ : EuclideanHalfSpace 1)) rfl]

/-- The surface of a piece agrees on the circles with every surface that has the points of the
marked curves at increasing vertices. -/
theorem agreeOnCircles_of_points (P : Piece A B f)
    {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) (N.sum M.reverse)}
    {U : SurfaceTriangulation false S (B.sum A.reverse).point}
    {κ : Fin (B.sum A.reverse).triangulation.numVertices → Fin U.triangulation.numVertices}
    (hκ : StrictMono κ)
    (hpt : ∀ y : (B.sum A.reverse).triangulation.complex.stdRealization,
      U.IsCirclePoint (stdSimplex.map κ
        ⟨y, (B.sum A.reverse).triangulation.complex.realization_subset_stdSimplex y.2⟩)
        ((B.sum A.reverse).triangulation.toHomeomorph y)) :
    P.surface.AgreeOnCircles U := by
  classical
  intro hne
  obtain ⟨ι, hι, hpt₀⟩ := P.exists_endMap
  have : Nonempty (Fin U.triangulation.numVertices) := U.nonempty_vertices hne.some
  refine ⟨Function.extend ι κ fun _ => Classical.arbitrary _, fun a ha b hb hab => ?_,
    fun x q hx => ?_⟩
  · have key : ∀ w ∈ {v | P.surface.OnCircles {v}}, w ∈ range ι := fun w hw => by
      obtain ⟨x, q, hxq, hpos⟩ := hw
      obtain ⟨y, rfl⟩ := (B.sum A.reverse).triangulation.toHomeomorph.surjective q
      obtain rfl := hxq.unique (hpt₀ y)
      by_contra hr
      refine (hpos w (Finset.mem_singleton_self w)).ne' ?_
      rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      exact Finset.sum_eq_zero fun c hc => absurd ⟨c, (Finset.mem_filter.1 hc).2⟩ hr
    obtain ⟨u, rfl⟩ := key a ha
    obtain ⟨u', rfl⟩ := key b hb
    rw [hι.injective.extend_apply, hι.injective.extend_apply]
    exact hκ (hι.lt_iff_lt.1 hab)
  · obtain ⟨y, rfl⟩ := (B.sum A.reverse).triangulation.toHomeomorph.surjective q
    obtain rfl := hx.unique (hpt₀ y)
    rw [stdSimplex.map_comp_apply,
      show Function.extend ι κ _ ∘ ι = κ from funext fun u => hι.injective.extend_apply _ _ u]
    exact hpt y

/-- The surfaces of two pieces between the same marked curves agree on the circles. -/
theorem agreeOnCircles_surface (P : Piece A B f) (Q : Piece A B g) :
    P.surface.AgreeOnCircles Q.surface := by
  obtain ⟨κ, hκ, hpt⟩ := Q.exists_endMap
  exact P.agreeOnCircles_of_points hκ hpt

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) (P : Piece A B f) (Q : Piece A B g)
  (R : Piece A B h) (Y : B.Letter → Center C) (X : A.Letter → Center C)

/-- A cobordism of the bent class between the surfaces of two pieces has a triangulation. -/
theorem nonempty_triangulation (W : TwoBordism f.bendIn g.bendIn) :
    Nonempty (CobordismTriangulation W P.surface Q.surface) :=
  nonempty_cobordismTriangulation W (P.agreeOnCircles_surface Q)
    P.isChordFree_surface.haveNoCommonChord

/-- The bent class of cobordisms has a state sum between the spaces of two pieces. -/
theorem exists_value (c : Class f g) :
    ∃ L : P.space k ⟨r.1, r.2.1⟩ Y X →ₗ[k] Q.space k ⟨r.1, r.2.1⟩ Y X,
      ∃ K : CobordismTriangulation (bendTwo c.exists_rep.choose) P.surface Q.surface,
        L = rangeValue k r D K (Sum.elim Y X) :=
  ⟨_, (P.nonempty_triangulation Q _).some, rfl⟩

/-- The state sum of a class of cobordisms, bent, between the spaces of two pieces. -/
def value (c : Class f g) :
    P.space k ⟨r.1, r.2.1⟩ Y X →ₗ[k] Q.space k ⟨r.1, r.2.1⟩ Y X :=
  (exists_value k r D P Q Y X c).choose

variable {P Q R} (hD₀ : D.1 ≠ 0)

include hD₀ in
/-- The value of a class is that of every triangulated cobordism in the bent class. -/
theorem value_eq_rangeValue {c : Class f g} {V : TwoBordism f g} (hV : Class.mk V = c)
    {W : TwoBordism f.bendIn g.bendIn} (hW : Class.mk W = Class.mk (bendTwo V))
    (K : CobordismTriangulation W P.surface Q.surface) :
    P.value k r D Q Y X c = rangeValue k r D K (Sum.elim Y X) := by
  obtain ⟨K', hK'⟩ := (exists_value k r D P Q Y X c).choose_spec
  exact hK'.trans (ShortProofs.TuraevViro.rangeValue_eq_of_mk_eq_mk k r D hD₀
    ((Class.mk_eq_mk_iff.2 (ShortProofs.TuraevViro.equiv_bendTwo
      (Class.mk_eq_mk_iff.1 (c.exists_rep.choose_spec.trans hV.symm)))).trans hW.symm) K' K)

include hD₀ in
/-- The value of an isomorphism is that of every triangulated cobordism in the bent class. -/
theorem value_ofDiffeo {q : CollarDiffeo f g} {W : TwoBordism f.bendIn g.bendIn}
    (hW : Class.mk W = Class.ofDiffeo (bendInDiffeo q))
    (K : CobordismTriangulation W P.surface Q.surface) :
    P.value k r D Q Y X (Class.ofDiffeo q) = rangeValue k r D K (Sum.elim Y X) := by
  obtain ⟨V, hV⟩ := (Class.ofDiffeo q).exists_rep
  exact value_eq_rangeValue k r D Y X hD₀ hV (hW.trans (mk_bendTwo_eq_ofDiffeo hV).symm) K

variable
  (hproj : ∀ {L : BordismB.ClosedOrientedManifold 1}
    {S S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) L} {W : TwoBordism S S'} {ι : Type}
    [Fintype ι] {p : ι → L.carrier} {T : SurfaceTriangulation false S p}
    {T' : SurfaceTriangulation false S' p} (K : CobordismTriangulation W T T')
    (Y : ι → Center C),
    T'.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
      K.relative.map k Y r D ∘ₗ T.closure.projector k Y ⟨r.1, r.2.1⟩)
  (hid : ∀ {L : BordismB.ClosedOrientedManifold 1}
    {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) L} {W : TwoBordism S S} {ι : Type}
    [Fintype ι] {p : ι → L.carrier}, Class.mk W = Class.id S →
    ∀ {T : SurfaceTriangulation false S p} (K : CobordismTriangulation W T T) (Y : ι → Center C),
      T.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
        T.closure.projector k Y ⟨r.1, r.2.1⟩)

include hD₀ hproj in
/-- Isomorphisms compose. -/
theorem value_trans (p : CollarDiffeo f g) (q : CollarDiffeo g h) :
    Q.value k r D R Y X (Class.ofDiffeo q) ∘ₗ P.value k r D Q Y X (Class.ofDiffeo p) =
      P.value k r D R Y X (Class.ofDiffeo (p.trans q)) := by
  obtain ⟨W, hW⟩ := (Class.ofDiffeo (bendInDiffeo p)).exists_rep
  obtain ⟨W', hW'⟩ := (Class.ofDiffeo (bendInDiffeo q)).exists_rep
  obtain ⟨W'', hW''⟩ := (Class.ofDiffeo (bendInDiffeo (p.trans q))).exists_rep
  obtain ⟨K⟩ := P.nonempty_triangulation Q W
  obtain ⟨K'⟩ := Q.nonempty_triangulation R W'
  obtain ⟨K''⟩ := P.nonempty_triangulation R W''
  rw [value_ofDiffeo k r D Y X hD₀ hW K, value_ofDiffeo k r D Y X hD₀ hW' K',
    value_ofDiffeo k r D Y X hD₀ hW'' K'']
  refine ShortProofs.TuraevViro.rangeValue_comp k r D hD₀ K K' K'' (hproj K' _) ?_
  rw [hW, hW', hW'', bendInDiffeo_trans, ← Class.vcomp_ofDiffeo]
  exact Class.isVComp_vcomp _ _

include hD₀ hid in
/-- The identity acts as the identity. -/
theorem value_id : P.value k r D P Y X (Class.id f) = LinearMap.id := by
  obtain ⟨W, hW⟩ := (Class.id f.bendIn).exists_rep
  obtain ⟨K⟩ := P.nonempty_triangulation P W
  rw [← Class.ofDiffeo_refl f]
  rw [value_ofDiffeo k r D Y X hD₀ (W := W) (hW.trans ?_) K]
  · exact ShortProofs.TuraevViro.rangeValue_eq_id k r D hD₀ K (hid hW K _)
  · exact (Class.ofDiffeo_refl _).symm.trans (congrArg Class.ofDiffeo (CollarDiffeo.ext fun _ => rfl))

include hD₀ hproj hid in
/-- The inverse isomorphism is inverse. -/
theorem value_symm (p : CollarDiffeo f g) :
    Q.value k r D P Y X (Class.ofDiffeo p.symm) ∘ₗ P.value k r D Q Y X (Class.ofDiffeo p) =
      LinearMap.id := by
  rw [value_trans k r D Y X hD₀ hproj, ← Class.vcomp_ofDiffeo, Class.vcomp_ofDiffeo_symm]
  exact value_id k r D Y X hD₀ hid

end Piece

end ShortProofs.TuraevViroExtended.Pieces

end
