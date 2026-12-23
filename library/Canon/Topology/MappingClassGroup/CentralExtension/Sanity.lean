/-
Tests for orientations by positive discs, for labeled surfaces and for the twisted central
extension.
-/
import Canon.Lemmas.ComplementaryLemmas.CharacterExtension
import Canon.Lemmas.ComplementaryLemmas.TorusCharacter.Functor
import Canon.Lemmas.ComplementaryLemmas.TwistedExtension
import Canon.Lemmas.Topology.TorusAnnulus
import Canon.Topology.MappingClassGroup.CentralExtension
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Tests for orientations by positive discs, labeled surfaces and central extensions by `ℤ`

## Orientations

* General properties: a positive disc is not constant; the mirrors of the positive discs form the
  opposite orientation, which differs from the orientation and has it as its own opposite; an
  orientation is transported along homeomorphisms; a positive disc stays positive under an
  isotopy of the space, under a reparametrisation of the square through injective maps, on the
  quarter of the square and under the quarter turn of the square, and it becomes negative under
  the reflection of the square in an axis.
* Spaces without orientation: a one-point space has none, and the empty space has exactly one.
* The torus `(ℝ/ℤ)²` with its standard orientation, the embedded discs that wind once
  counterclockwise: the disc `(s, t) ↦ (s / 2, -t / 2)` is not positive; the homeomorphisms `S`
  and `T` preserve the standard orientation and the flip `(x, y) ↦ (y, x)` reverses it; the
  translations preserve every orientation; the embedded discs are not the positive discs of an
  orientation.

## Labeled surfaces

* General properties: the distinguished points lie on the boundary, every boundary circle
  carries exactly one of them, there are as many of them as boundary circles, and there is none
  exactly when the boundary is empty; a labeled surface is not a point, and a continuous real
  function on it attains its maximum.
* The closed annulus `ℝ/ℤ × [0, 1]` with its two boundary circles labeled by their side: its
  distinguished points are `(0, 0)` and `(0, 1)`, so that a labeled surface may have a boundary;
  one point cannot serve for both circles.
* The torus `(ℝ/ℤ)²` with its standard orientation, a labeled surface without holes.

## Central extensions by `ℤ`

* For groups they are the group extensions by `ℤ` with central image: the reduction of the integers
  modulo `n` is one, and no homomorphism on the infinite dihedral group is.
-/

noncomputable section

open Set Topology unitInterval
open scoped Manifold

namespace DiscOrientation

section General

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An orientation is determined by its positive discs. -/
theorem eq_of_discs_eq {o o' : DiscOrientation X} (h : o.discs = o'.discs) : o = o' := by
  cases o
  cases o'
  cases h
  rfl

/-- A positive disc is injective, so it is not constant. -/
theorem ne_of_mem (o : DiscOrientation X) {φ : C(I × I, X)} (h : φ ∈ o.discs) :
    φ (0, 0) ≠ φ (1, 1) := fun e => by
  have := congrArg Prod.fst ((o.isEmbedding φ h).injective e)
  exact zero_ne_one this

/-- The mirror `(s, t) ↦ (t, s)` of the square, as a continuous map. -/
def swapSquare : C(I × I, I × I) := ⟨Prod.swap, continuous_swap⟩

/-- The mirrors of the positive discs of an orientation are the positive discs of another
orientation, the opposite one. -/
def opposite (o : DiscOrientation X) : DiscOrientation X where
  discs := {φ | φ.comp swapSquare ∈ o.discs}
  isEmbedding φ h := by
    have h1 := (o.isEmbedding _ h).comp (Homeomorph.prodComm I I).isEmbedding
    exact h1
  isotopy_mem H hH h0 :=
    o.isotopy_mem (H.comp ⟨fun p => (p.1, p.2.swap), by fun_prop⟩)
      (fun t => (hH t).comp (Homeomorph.prodComm I I).isEmbedding) h0
  covers x := by
    obtain ⟨φ, hφ, hj⟩ := o.covers x
    exact ⟨φ.comp swapSquare, hφ, hj⟩
  swap_notMem φ h h' := o.swap_notMem _ h h'

/-- The opposite of the opposite orientation is the orientation. -/
theorem opposite_opposite (o : DiscOrientation X) : o.opposite.opposite = o :=
  eq_of_discs_eq rfl

/-- No disc is positive for an orientation and for its opposite. -/
theorem disjoint_opposite (o : DiscOrientation X) : Disjoint o.discs o.opposite.discs :=
  Set.disjoint_left.2 fun φ h h' => o.swap_notMem φ h h'

/-- On a nonempty space an orientation has a positive disc. -/
theorem discs_nonempty (o : DiscOrientation X) [Nonempty X] : o.discs.Nonempty := by
  obtain ⟨φ, hφ, -⟩ := o.covers (Classical.arbitrary X)
  exact ⟨φ, hφ⟩

/-- On a nonempty space an orientation differs from its opposite. -/
theorem opposite_ne (o : DiscOrientation X) [Nonempty X] : o.opposite ≠ o := fun h => by
  obtain ⟨φ, hφ⟩ := o.discs_nonempty
  exact Set.disjoint_left.1 o.disjoint_opposite hφ (h ▸ hφ)

/-- The image of an orientation under a homeomorphism: the positive discs are the images of the
positive discs. -/
def transport (o : DiscOrientation X) (e : X ≃ₜ Y) : DiscOrientation Y where
  discs := {ψ | (e.symm : C(Y, X)).comp ψ ∈ o.discs}
  isEmbedding ψ h := IsEmbedding.of_comp ψ.continuous e.symm.continuous (o.isEmbedding _ h)
  isotopy_mem H hH h0 := o.isotopy_mem ((e.symm : C(Y, X)).comp H)
    (fun t => e.symm.isEmbedding.comp (hH t)) h0
  covers y := by
    obtain ⟨φ, hφ, hj⟩ := o.covers (e.symm y)
    refine ⟨(e : C(X, Y)).comp φ, ?_, ?_⟩
    · have : (e.symm : C(Y, X)).comp ((e : C(X, Y)).comp φ) = φ := by
        ext x
        simp
      show (e.symm : C(Y, X)).comp ((e : C(X, Y)).comp φ) ∈ o.discs
      rw [this]
      exact hφ
    · have h := hj.map (f := e) e.continuous
      rwa [e.apply_symm_apply] at h
  swap_notMem ψ h h' := o.swap_notMem _ h h'

/-- The image of a positive disc under a homeomorphism is positive for the transported
orientation. -/
theorem comp_mem_transport (o : DiscOrientation X) (e : X ≃ₜ Y) {φ : C(I × I, X)}
    (h : φ ∈ o.discs) : (e : C(X, Y)).comp φ ∈ (o.transport e).discs := by
  have : (e.symm : C(Y, X)).comp ((e : C(X, Y)).comp φ) = φ := by
    ext x
    simp
  show (e.symm : C(Y, X)).comp ((e : C(X, Y)).comp φ) ∈ o.discs
  rw [this]
  exact h

/-- Transporting an orientation along the identity does nothing. -/
theorem transport_refl (o : DiscOrientation X) : o.transport (Homeomorph.refl X) = o :=
  eq_of_discs_eq rfl

/-- Transporting along a homeomorphism and back along its inverse gives the orientation. -/
theorem transport_symm (o : DiscOrientation X) (e : X ≃ₜ Y) :
    (o.transport e).transport e.symm = o := by
  refine eq_of_discs_eq (Set.ext fun φ => ?_)
  have : (e.symm : C(Y, X)).comp ((e.symm.symm : C(X, Y)).comp φ) = φ := by
    ext x
    simp
  show (e.symm : C(Y, X)).comp ((e.symm.symm : C(X, Y)).comp φ) ∈ o.discs ↔ φ ∈ o.discs
  rw [this]

/-- Transport along a homeomorphism commutes with taking the opposite orientation. -/
theorem transport_opposite (o : DiscOrientation X) (e : X ≃ₜ Y) :
    o.opposite.transport e = (o.transport e).opposite :=
  eq_of_discs_eq rfl

/-- A positive disc stays positive when it is moved by an isotopy of the space that starts at
the identity. -/
theorem comp_mem_of_ambient (o : DiscOrientation X) (F : C(I × X, X))
    (hF : ∀ t, IsEmbedding fun x => F (t, x)) (h0 : ∀ x, F (0, x) = x) {φ : C(I × I, X)}
    (h : φ ∈ o.discs) : (F.curry 1).comp φ ∈ o.discs := by
  have key := o.isotopy_mem (F.comp ⟨fun p => (p.1, φ p.2), by fun_prop⟩)
    (fun t => (hF t).comp (o.isEmbedding φ h))
  have e0 : (F.comp ⟨fun p : I × (I × I) => (p.1, φ p.2), by fun_prop⟩).curry 0 = φ := by
    ext x
    exact h0 (φ x)
  rw [e0] at key
  exact key h

/-- A positive disc stays positive when the square is reparametrised by a family of injective
maps of the square into itself that starts at the identity. -/
theorem comp_mem_of_reparam (o : DiscOrientation X) (G : C(I × (I × I), I × I))
    (hG : ∀ t, Function.Injective fun x => G (t, x)) (h0 : ∀ x, G (0, x) = x) {φ : C(I × I, X)}
    (h : φ ∈ o.discs) : φ.comp (G.curry 1) ∈ o.discs := by
  have key := o.isotopy_mem (φ.comp G)
    (fun t => (o.isEmbedding φ h).comp
      (TorusWinding.isEmbedding_of_injective (G.curry t) (hG t)))
  have e0 : (φ.comp G).curry 0 = φ := by
    ext x
    exact congrArg φ (h0 x)
  rw [e0] at key
  exact key h

/-- The restriction of a positive disc to the quarter `[0, 1/2]²` of the square, rescaled, is
positive. -/
theorem comp_quarter_mem (o : DiscOrientation X) {φ : C(I × I, X)} (h : φ ∈ o.discs) :
    φ.comp TorusWinding.quarter ∈ o.discs := by
  have key := o.comp_mem_of_reparam TorusWinding.shrink TorusWinding.shrink_injective
    TorusWinding.shrink_zero h
  have e : TorusWinding.shrink.curry 1 = TorusWinding.quarter :=
    ContinuousMap.ext TorusWinding.shrink_one
  rwa [e] at key

/-- A positive disc precomposed with the quarter turn `(u, v) ↦ (1 - v, u)` of the square is
positive. -/
theorem comp_turn_mem (o : DiscOrientation X) {φ : C(I × I, X)} (h : φ ∈ o.discs) :
    φ.comp TorusWinding.turn ∈ o.discs := by
  have key := o.comp_mem_of_reparam TorusWinding.turning TorusWinding.turning_injective
    TorusWinding.turning_zero h
  have e : TorusWinding.turning.curry 1 = TorusWinding.turn :=
    ContinuousMap.ext TorusWinding.turning_one
  rwa [e] at key

/-- A positive disc precomposed with the reflection `(u, v) ↦ (1 - u, v)` of the square is not
positive: the mirror of the definition may be taken in either diagonal or axis. -/
theorem comp_reflect_notMem (o : DiscOrientation X) {φ : C(I × I, X)} (h : φ ∈ o.discs) :
    φ.comp ⟨fun x : I × I => (σ x.1, x.2), by fun_prop⟩ ∉ o.discs :=
  o.swap_notMem _ (o.comp_turn_mem h)

/-- A space with exactly one point has no orientation: no disc embeds in it. -/
theorem isEmpty_of_subsingleton [Subsingleton X] [Nonempty X] : IsEmpty (DiscOrientation X) :=
  ⟨fun o => by
    obtain ⟨φ, hφ⟩ := o.discs_nonempty
    exact o.ne_of_mem hφ (Subsingleton.elim _ _)⟩

/-- An orientation of the empty space has no positive disc. -/
theorem discs_eq_empty [IsEmpty X] (o : DiscOrientation X) : o.discs = ∅ :=
  Set.eq_empty_of_forall_notMem fun φ _ => isEmptyElim (φ (0, 0))

end General

/-- The one-point space has no orientation. -/
theorem isEmpty_punit : IsEmpty (DiscOrientation PUnit) :=
  isEmpty_of_subsingleton

/-- The empty space has exactly one orientation. -/
theorem existsUnique_pempty : ∃ o : DiscOrientation PEmpty, ∀ o' : DiscOrientation PEmpty, o' = o :=
  ⟨⟨∅, fun _ h => h.elim, fun _ _ h => h.elim, fun x => x.elim, fun _ h => h.elim⟩,
    fun o' => eq_of_discs_eq o'.discs_eq_empty⟩

section Torus

open TorusWinding

/-- The standard orientation of the torus `(ℝ/ℤ)²`: the positive discs are the embedded discs
that wind once counterclockwise around their centre, read in a lift to the plane. -/
def torus : DiscOrientation T2 where
  discs := posSquares
  isEmbedding _ h := h.1
  isotopy_mem := posSquares_isotopy
  covers _ := ⟨halfSquare, halfSquare_mem, PathConnectedSpace.joined _ _⟩
  swap_notMem _ h := posSquares_swap h

/-- The torus has two different orientations: the standard one and its opposite. -/
theorem opposite_torus_ne : torus.opposite ≠ torus :=
  torus.opposite_ne

/-- The disc `(s, t) ↦ (s / 2, -t / 2)` of the torus, the standard disc reflected in the first
axis, winds clockwise: it is not positive for the standard orientation. -/
theorem reflected_notMem_torus :
    (⟨fun p => ((((p.1 : ℝ) / 2 : ℝ) : UnitAddCircle), ((-((p.2 : ℝ) / 2) : ℝ) : UnitAddCircle)),
      by fun_prop⟩ : C(I × I, T2)) ∉ torus.discs := by
  intro h
  have h1 : wind ((Homeomorph.torusS : C(T2, T2)).comp halfSquare) = 2 * Real.pi :=
    (wind_rot halfSquare_injective fun _ => rfl).trans wind_halfSquare
  have h2 := wind_flip (φ := (Homeomorph.torusS : C(T2, T2)).comp halfSquare)
    (ψ := ⟨fun p => ((((p.1 : ℝ) / 2 : ℝ) : UnitAddCircle),
      ((-((p.2 : ℝ) / 2) : ℝ) : UnitAddCircle)), by fun_prop⟩)
    (Homeomorph.torusS.injective.comp halfSquare_injective) fun _ => rfl
  rw [h1, h.2] at h2
  linarith [Real.pi_pos]

/-- The homeomorphism `S : (x, y) ↦ (-y, x)` of the torus preserves the standard orientation. -/
theorem torusS_comp_mem_torus_iff (φ : C(I × I, T2)) :
    (Homeomorph.torusS : C(T2, T2)).comp φ ∈ torus.discs ↔ φ ∈ torus.discs :=
  ⟨fun h => ⟨IsEmbedding.of_comp φ.continuous Homeomorph.torusS.continuous h.1,
      (wind_rot (IsEmbedding.of_comp φ.continuous Homeomorph.torusS.continuous h.1).injective
        fun _ => rfl).symm.trans h.2⟩,
    fun h => ⟨Homeomorph.torusS.isEmbedding.comp h.1,
      (wind_rot h.1.injective fun _ => rfl).trans h.2⟩⟩

/-- The homeomorphism `T : (x, y) ↦ (x + y, y)` of the torus preserves the standard
orientation. -/
theorem torusT_comp_mem_torus_iff (φ : C(I × I, T2)) :
    (Homeomorph.torusT : C(T2, T2)).comp φ ∈ torus.discs ↔ φ ∈ torus.discs :=
  ⟨fun h => ⟨IsEmbedding.of_comp φ.continuous Homeomorph.torusT.continuous h.1,
      (wind_shear (IsEmbedding.of_comp φ.continuous Homeomorph.torusT.continuous h.1).injective
        fun _ => rfl).symm.trans h.2⟩,
    fun h => ⟨Homeomorph.torusT.isEmbedding.comp h.1,
      (wind_shear h.1.injective fun _ => rfl).trans h.2⟩⟩

/-- The flip `(x, y) ↦ (y, x)` of the torus reverses the standard orientation: it carries the
positive discs to the positive discs of the opposite orientation. -/
theorem flip_comp_mem_opposite_torus {φ : C(I × I, T2)} (h : φ ∈ torus.discs) :
    ((Homeomorph.prodComm UnitAddCircle UnitAddCircle : T2 ≃ₜ T2) : C(T2, T2)).comp φ ∈
      torus.opposite.discs := by
  have he : IsEmbedding
      (((Homeomorph.prodComm UnitAddCircle UnitAddCircle : T2 ≃ₜ T2) : C(T2, T2)).comp φ) :=
    (Homeomorph.prodComm UnitAddCircle UnitAddCircle).isEmbedding.comp h.1
  refine ⟨he.comp (Homeomorph.prodComm I I).isEmbedding, ?_⟩
  have h1 := wind_swap _ he.injective
  have h2 := wind_flip (ψ := ((Homeomorph.prodComm UnitAddCircle UnitAddCircle : T2 ≃ₜ T2) :
    C(T2, T2)).comp φ) h.1.injective fun _ => rfl
  rw [h2, h.2, neg_neg] at h1
  exact h1

/-- Every orientation of the torus is preserved by the translations: a translate of a positive
disc is positive. -/
theorem add_mem_torus (o : DiscOrientation T2) (a : T2) (φ ψ : C(I × I, T2)) (h : φ ∈ o.discs)
    (hψ : ∀ x, ψ x = φ x + a) : ψ ∈ o.discs := by
  obtain ⟨a₁, ha₁⟩ := QuotientAddGroup.mk_surjective a.1
  obtain ⟨a₂, ha₂⟩ := QuotientAddGroup.mk_surjective a.2
  have key := o.comp_mem_of_ambient (sliding a₁ a₂) (isEmbedding_sliding a₁ a₂)
    (sliding_zero a₁ a₂) h
  have e : ((sliding a₁ a₂).curry 1).comp φ = ψ := by
    ext1 x
    rw [hψ]
    exact (sliding_one a₁ a₂ (φ x)).trans (congrArg (fun z => φ x + z) (Prod.ext ha₁ ha₂))
  rwa [e] at key

/-- The embedded discs of the torus are not the positive discs of an orientation: an orientation
never contains a disc together with its mirror. -/
theorem not_all_embedded_torus :
    ¬ ∃ o : DiscOrientation T2, o.discs = {φ : C(I × I, T2) | IsEmbedding φ} := by
  rintro ⟨o, ho⟩
  have he : IsEmbedding halfSquare := isEmbedding_of_injective _ halfSquare_injective
  have h1 : halfSquare ∈ o.discs := by
    rw [ho]
    exact he
  have h2 : halfSquare.comp ⟨Prod.swap, continuous_swap⟩ ∈ o.discs := by
    rw [ho]
    exact he.comp (Homeomorph.prodComm I I).isEmbedding
  exact o.swap_notMem _ h1 h2

end Torus

end DiscOrientation

namespace LabeledSurface

universe u v

section General

variable {C : Type v} (S : LabeledSurface.{u} C)

/-- The distinguished points of a labeled surface lie on its boundary. -/
theorem points_subset_boundary : S.points ⊆ (𝓡∂ 2).boundary S := by
  rintro _ ⟨i, rfl⟩
  exact (S.point i).2

/-- Every boundary circle of a labeled surface carries a distinguished point. -/
theorem exists_mem_points (i : ConnectedComponents ((𝓡∂ 2).boundary S)) :
    ∃ x : (𝓡∂ 2).boundary S, (x : S) ∈ S.points ∧ ConnectedComponents.mk x = i :=
  ⟨S.point i, ⟨i, rfl⟩, S.mk_point i⟩

/-- Two distinguished points of a labeled surface on the same boundary circle are equal. -/
theorem eq_of_mem_points (x y : (𝓡∂ 2).boundary S) (hx : (x : S) ∈ S.points)
    (hy : (y : S) ∈ S.points) (h : ConnectedComponents.mk x = ConnectedComponents.mk y) :
    x = y := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  have hi' : S.point i = x := Subtype.ext hi
  have hj' : S.point j = y := Subtype.ext hj
  rw [← hi', ← hj', S.mk_point, S.mk_point] at h
  rw [← hi', ← hj', h]

/-- The distinguished points of different boundary circles are different. -/
theorem point_injective : Function.Injective S.point := fun i j h => by
  rw [← S.mk_point i, ← S.mk_point j, h]

/-- A labeled surface has no distinguished point exactly when it has no boundary. -/
theorem points_eq_empty_iff : S.points = ∅ ↔ (𝓡∂ 2).boundary S = ∅ := by
  constructor
  · intro h
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have : ((S.point (ConnectedComponents.mk ⟨x, hx⟩) : _) : S) ∈ S.points := ⟨_, rfl⟩
    rw [h] at this
    exact this
  · intro h
    exact Set.subset_empty_iff.1 (h ▸ S.points_subset_boundary)

/-- A labeled surface is not a point: the one-point space has no orientation. -/
theorem isEmpty_homeomorph_punit : IsEmpty (S ≃ₜ PUnit.{u + 1}) :=
  ⟨fun e => DiscOrientation.isEmpty_punit.false (S.orientation.transport e)⟩

/-- A labeled surface has as many distinguished points as boundary circles. -/
theorem card_points :
    Nat.card S.points = Nat.card (ConnectedComponents ((𝓡∂ 2).boundary S)) :=
  (Nat.card_congr (Equiv.ofInjective _ (Subtype.val_injective.comp S.point_injective))).symm

/-- A continuous real function on a non-empty labeled surface attains its maximum: the surface
is compact. -/
theorem exists_forall_le [Nonempty S] (f : C(S, ℝ)) : ∃ x, ∀ y, f y ≤ f x := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty f.continuous.continuousOn
  exact ⟨x, fun y => hx (mem_univ y)⟩

end General

section Annulus

open TorusWinding

attribute [local instance] annulusCharted

/-- The closed annulus `ℝ/ℤ × [0, 1]` as a labeled surface: it is oriented by the squares that
wind once counterclockwise in the torus, its two boundary circles are labeled by their side
(`true` for the circle of height `1`), and the distinguished points are `(0, 0)` and
`(0, 1)`. -/
def annulus : LabeledSurface.{0} Bool where
  carrier := Annulus
  chartedSpace := annulusCharted
  orientation :=
    { discs := annSquares
      isEmbedding := fun _ h => isEmbedding_of_mem_annSquares h
      isotopy_mem := annSquares_isotopy
      covers := annSquares_covers
      swap_notMem := fun _ h => annSquares_swap h }
  label := sideOf
  point i := marked (sideOf i)
  mk_point := mk_marked_sideOf

/-- The distinguished points of the annulus are `(0, 0)` and `(0, 1)`. -/
theorem points_annulus :
    annulus.points = {((0 : UnitAddCircle), (0 : I)), ((0 : UnitAddCircle), (1 : I))} :=
  range_marked_sideOf

/-- The annulus has exactly two distinguished points. -/
theorem ncard_points_annulus : annulus.points.ncard = 2 := by
  rw [points_annulus]
  refine Set.ncard_pair fun h => ?_
  have := congrArg (fun p : UnitAddCircle × I => (p.2 : ℝ)) h
  simp at this

/-- Some labeled surface has exactly two distinguished points: the annulus, a surface with
boundary. -/
theorem exists_ncard_points_eq_two : ∃ S : LabeledSurface.{0} Bool, S.points.ncard = 2 :=
  ⟨annulus, ncard_points_annulus⟩

/-- The boundary of the annulus consists of the points of height `0` or `1`, and the square
`(s, t) ↦ (s / 2, t)` is positive. -/
theorem boundary_annulus :
    (𝓡∂ 2).boundary annulus = {p : Annulus | (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1} ∧
      annSquare ∈ annulus.orientation.discs :=
  ⟨Set.ext fun _ => mem_boundary_annulus, annSquare_mem⟩

/-- The labels of the annulus: a boundary point of height `1` lies on the circle labeled `true`,
and a boundary point of height `0` on the circle labeled `false`. -/
theorem label_annulus (p : (𝓡∂ 2).boundary Annulus) :
    annulus.label (ConnectedComponents.mk p) = decide ((p.1.2 : ℝ) = 1) := by
  have h : annulus.label (ConnectedComponents.mk p) = topSide p := sideOf_mk p
  rw [h]
  rcases height_boundary p with h0 | h1
  · norm_num [topSide, h0]
  · norm_num [topSide, h1]

/-- The annulus has exactly two boundary circles. -/
theorem card_components_annulus :
    Nat.card (ConnectedComponents ((𝓡∂ 2).boundary annulus)) = 2 :=
  (Nat.card_congr (Equiv.ofBijective sideOf bijective_sideOf)).trans
    (by rw [Nat.card_eq_fintype_card, Fintype.card_bool])

/-- On the annulus the point `(0, 0)` cannot be the distinguished point of both boundary
circles: it does not lie on the circle of height `1`. -/
theorem not_mk_marked_false :
    ¬ ∀ i : ConnectedComponents ((𝓡∂ 2).boundary Annulus),
      ConnectedComponents.mk (marked false) = i :=
  fun h => by
    have := congrArg sideOf (h (ConnectedComponents.mk (marked true)))
    rw [sideOf_mk, sideOf_mk, topSide_marked, topSide_marked] at this
    exact Bool.false_ne_true this

/-- The half-turn `(θ, s) ↦ (-θ, 1 - s)` of the closed annulus. -/
def halfTurn : Annulus ≃ₜ Annulus where
  toFun p := (-p.1, σ p.2)
  invFun p := (-p.1, σ p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- The half-turn preserves the orientation of the annulus. -/
theorem halfTurn_comp_mem {φ : C(I × I, Annulus)} (h : φ ∈ annSquares) :
    (halfTurn : C(Annulus, Annulus)).comp φ ∈ annSquares := by
  have h1 := (DiscOrientation.torusS_comp_mem_torus_iff _).2
    ((DiscOrientation.torusS_comp_mem_torus_iff (annToTorus.comp φ)).2 h)
  refine DiscOrientation.add_mem_torus .torus (0, ((1 / 2 : ℝ) : UnitAddCircle)) _ _ h1 fun x => ?_
  refine Prod.ext (add_zero _).symm ?_
  change (((1 - (φ x).2 : ℝ) / 2 : ℝ) : UnitAddCircle) =
    -((((φ x).2 : ℝ) / 2 : ℝ) : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle)
  rw [← AddCircle.coe_neg, ← AddCircle.coe_add]
  congr 1
  ring

/-- The half-turn as a map of the annulus without its labels. -/
def halfTurnHom : annulus.unlabel ⟶ annulus.unlabel where
  toHomeomorph := halfTurn
  comp_mem _ := halfTurn_comp_mem
  mem_boundary p := by
    refine mem_boundary_annulus.trans (Iff.trans ?_ mem_boundary_annulus.symm)
    change (1 - p.2 : ℝ) = 0 ∨ (1 - p.2 : ℝ) = 1 ↔ (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1
    constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith
  label_mk _ _ := rfl
  image_points := by
    have h : halfTurn '' {((0 : UnitAddCircle), (0 : I)), ((0 : UnitAddCircle), (1 : I))} =
        {((0 : UnitAddCircle), (0 : I)), ((0 : UnitAddCircle), (1 : I))} := by
      rw [image_pair, pair_comm]
      simp [halfTurn]
    exact (congrArg (halfTurn '' ·) points_annulus).trans (h.trans points_annulus.symm)

open CategoryTheory in
/-- The half-turn is an element of the larger group, and no mapping class that preserves the labels
gives it: it exchanges the two circles of the annulus, which have different labels. -/
theorem exists_notMem_range_toExtended :
    ∃ x : annulus.ExtendedMappingClassGroup, x.hom = toSurf.map halfTurnHom ∧
      x ∉ (MappingClassGroup.toExtended annulus).range := by
  have h2 : halfTurnHom ≫ halfTurnHom = 𝟙 _ := Hom.ext (Homeomorph.ext halfTurn.left_inv)
  refine ⟨⟨toSurf.map halfTurnHom, toSurf.map halfTurnHom, ?_, ?_⟩, rfl, ?_⟩
  · rw [← Functor.map_comp, h2, CategoryTheory.Functor.map_id]
  · rw [← Functor.map_comp, h2, CategoryTheory.Functor.map_id]
  · rintro ⟨⟨x, y, h1, h3⟩, hx⟩
    obtain ⟨f, rfl⟩ := toSurf.map_surjective x
    have h0 : ((0 : UnitAddCircle), (0 : I)) ∈ annulus.points :=
      (Set.ext_iff.1 points_annulus _).2 (Or.inl rfl)
    have key : f.toHomeomorph ((0 : UnitAddCircle), (0 : I)) = ((-0 : UnitAddCircle), σ (0 : I)) :=
      congrArg (fun y => (ExtendedMappingClassGroup.proj annulus y ⟨_, h0⟩).1) hx
    have hb : ((0 : UnitAddCircle), (0 : I)) ∈ (𝓡∂ 2).boundary annulus :=
      annulus.points_subset_boundary h0
    have hl := (label_annulus _).symm.trans ((f.label_mk _ hb).trans (label_annulus _))
    have h4 := congrArg (fun p : Annulus => decide ((p.2 : ℝ) = 1)) key
    have h5 : decide (((σ (0 : I) : I) : ℝ) = 1) = decide (((0 : I) : ℝ) = 1) := h4.symm.trans hl
    simp at h5

end Annulus

section Torus

open TorusWinding

/-- The torus `(ℝ/ℤ)²` with its standard orientation, as a labeled surface without holes. -/
def torusSurface (C : Type v) : LabeledSurface.{0} C where
  carrier := T2
  chartedSpace := torusCharted
  orientation := DiscOrientation.torus
  label i := isEmpty_components_boundary_torus.elim i
  point i := isEmpty_components_boundary_torus.elim i
  mk_point i := isEmpty_components_boundary_torus.elim i

end Torus

end LabeledSurface

namespace CategoryTheory.Functor.CentralExtension

universe u v

variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- The automorphisms of an object of the category of a group, as elements of the group. -/
def autHom (X : SingleObj G) : Aut X →* G where
  toFun a := a.hom
  map_one' := rfl
  map_mul' _ _ := rfl

/-- For groups the notion is that of a group extension by `ℤ` with central image. -/
theorem nonempty_iff_groupExtension (f : G →* H) :
    Nonempty f.toFunctor.CentralExtension ↔
      ∃ S : GroupExtension (Multiplicative ℤ) G H, S.rightHom = f ∧
        S.inl.range ≤ Subgroup.center G := by
  constructor
  · rintro ⟨c⟩
    let X : SingleObj G := SingleObj.star G
    let u : G := (c.center X).hom
    have hu : ∀ n : ℤ, (c.center X ^ n).hom = (u ^ n : G) := fun n => map_zpow (autHom X) _ n
    have hf : ∀ g : G, f g = 1 ↔ ∃ n : ℤ, u ^ n = g := fun g => by
      constructor
      · intro hg
        obtain ⟨n, hn⟩ := c.exists_zpow (X := X) (Y := X) (1 : G) g ((map_one f).trans hg.symm)
        rw [hu] at hn
        exact ⟨n, (one_mul _).symm.trans hn.symm⟩
      · rintro ⟨n, rfl⟩
        have h1 : f u = 1 := c.map_center X
        rw [map_zpow, h1, one_zpow]
    refine ⟨⟨zpowersHom G u, f, ?_, ?_, c.map_surjective (X := X) (Y := X)⟩, rfl, ?_⟩
    · refine (injective_iff_map_eq_one _).2 fun n hn => ?_
      have h1 : (u ^ n.toAdd : G) = 1 := hn
      exact c.zpow_comp (X := X) (Y := X) (1 : G) n.toAdd ((hu _).symm ▸ (one_mul _).trans h1)
    · exact Subgroup.ext fun g => ⟨fun ⟨n, hn⟩ => (hf g).2 ⟨n.toAdd, hn⟩, fun hg =>
        ((hf g).1 hg).imp fun n hn => hn⟩
    · rintro _ ⟨n, rfl⟩
      exact Subgroup.zpow_mem _
        (Subgroup.mem_center_iff.2 fun g => c.center_comm (X := X) (Y := X) g) _
  · rintro ⟨S, rfl, hS⟩
    let u : G := S.inl (.ofAdd 1)
    let c : ∀ X : SingleObj G, Aut X := fun X =>
      ⟨u, (u⁻¹ : G), inv_mul_cancel u, mul_inv_cancel u⟩
    have hc : ∀ (X : SingleObj G) (n : ℤ), (c X ^ n).hom = S.inl (.ofAdd n) := fun X n => by
      refine (map_zpow (autHom X) _ n).trans ((map_zpow S.inl _ n).symm.trans ?_)
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
    exact ⟨{ center := c
             center_comm := fun f => Subgroup.mem_center_iff.1 (hS ⟨_, rfl⟩) f
             map_center := fun _ => MonoidHom.mem_ker.1 (S.range_inl_eq_ker_rightHom.le ⟨_, rfl⟩)
             bijective_obj := ⟨fun _ _ _ => rfl, fun X => ⟨SingleObj.star G, rfl⟩⟩
             map_surjective := S.rightHom_surjective
             exists_zpow := fun {X Y} (f g : G) h => by
              have h' : S.rightHom f = S.rightHom g := h
              obtain ⟨n, hn⟩ := S.range_inl_eq_ker_rightHom.ge (x := f⁻¹ * g)
                (by rw [MonoidHom.mem_ker, map_mul, _root_.map_inv, h', inv_mul_cancel])
              refine ⟨n.toAdd, ?_⟩
              rw [hc]
              exact (mul_inv_cancel_left f g).symm.trans (congrArg (f * ·) hn.symm)
             zpow_comp := fun {X Y} (f : G) n h => by
              rw [hc] at h
              exact Multiplicative.ofAdd.injective (S.inl_injective
                ((mul_eq_left.1 (h : f * _ = f)).trans (map_one _).symm)) }⟩

/-- Example: the reduction of the integers modulo `n` is a central extension by `ℤ`. -/
theorem nonempty_reduction (n : ℕ) [NeZero n] :
    Nonempty (AddMonoidHom.toMultiplicative
      (Int.castAddHom (ZMod n))).toFunctor.CentralExtension := by
  refine (nonempty_iff_groupExtension _).2 ⟨⟨AddMonoidHom.toMultiplicative
    (AddMonoidHom.mulLeft (n : ℤ)), _, fun a b h => ?_, Subgroup.ext fun a => ?_,
      ZMod.intCast_surjective⟩, rfl, fun a _ => Subgroup.mem_center_iff.2 fun b => mul_comm b a⟩
  · have h1 : (n : ℤ) * a.toAdd = n * b.toAdd := h
    exact Multiplicative.toAdd.injective
      (mul_left_cancel₀ (Int.natCast_ne_zero.2 (NeZero.ne n)) h1)
  · have h1 : ((a.toAdd : ℤ) : ZMod n) = 0 ↔ (n : ℤ) ∣ a.toAdd :=
      ZMod.intCast_zmod_eq_zero_iff_dvd _ _
    exact ⟨fun ⟨b, hb⟩ => h1.2 ⟨b.toAdd, hb.symm⟩, fun h => (h1.1 h).imp fun b hb => hb.symm⟩

/-- The infinite dihedral group is not a central extension by `ℤ` of any group: its centre is
trivial. -/
theorem isEmpty_dihedral (f : DihedralGroup 0 →* H) : IsEmpty f.toFunctor.CentralExtension := by
  refine ⟨fun c => ?_⟩
  obtain ⟨S, -, hS⟩ := (nonempty_iff_groupExtension f).1 ⟨c⟩
  have h1 := Subgroup.mem_center_iff.1 (hS ⟨.ofAdd 1, rfl⟩)
  have h2 : S.inl (.ofAdd 1) ≠ 1 := fun h => one_ne_zero (α := ℤ)
    (Multiplicative.ofAdd.injective (S.inl_injective (h.trans (map_one _).symm)))
  have key : ∀ i : ℤ, (0 + i = 0 - i → i = 0) ∧ i - 1 ≠ i + 1 := fun i => by omega
  rcases hu : S.inl (.ofAdd 1) with i | i <;> rw [hu] at h1 h2
  · exact h2 (congrArg DihedralGroup.r ((key i).1 (DihedralGroup.sr.inj (h1 (.sr 0)))))
  · exact (key i).2 (DihedralGroup.sr.inj (h1 (.r 1)))

end CategoryTheory.Functor.CentralExtension

end
