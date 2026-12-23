import Canon.Topology.Stratified.VariFraming.Fibration
import Mathlib.CategoryTheory.Localization.Predicate

open CategoryTheory MonoidalCategory SimplicialCategory

namespace VectInj.Framed

/-- The Moore-path model of `ε : ℤ≥0 → Vectinj` is fibrant over `Vectinj`: its endpoint functor is
a Dwyer–Kan fibration.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.10 and Remark 2.25, pdf p. 10, 14.

Catalogue: qt-def-vari-framing. -/
def IsFibrantModel : Prop :=
  (EnrichedFunctor.transport TopCat.toSSet endpointTop).IsDwyerKanFibration

/-- See more: Ayala–Francis, The cobordism hypothesis, Definition 2.24 and display (2), pdf p. 14.

Catalogue: qt-def-vari-framing. -/
def IsFibrantModelAtMost (n : ℕ) : Prop :=
  (EnrichedFunctor.transport TopCat.toSSet (endpointAtMostTop n)).IsDwyerKanFibration

end VectInj.Framed

namespace Stratified

/-- The universal constructible tangent bundle of Theorem 2.9, taken as given: the exit-path
∞-category `Exit` (constructible bundles with a section), `Bun`, the projection `Exit → Bun`, the
classes of closed and of embedding morphisms of `Exit` (in its homotopy category), the
constructible tangent bundle `T : Exit → Vectinj` with the printed clause that it is a
localization with respect to the closed and the embedding morphisms (bound on homotopy
categories), and the functor `dim : Exit → ℤ≥0` of Remark 2.25, whose value at a point is the rank
of its tangent space. The projection is presented by a fibration of simplicial categories, as every
functor of ∞-categories can be; so strict pullbacks along it are pullbacks of ∞-categories. Not
bound: that `T` is symmetric monoidal (the library has no symmetric monoidal simplicially enriched
functors here). Uniqueness of `T` is not bound; Theorem 2.9 as printed states none.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
structure ExitTangent : Type 1 where
  /-- The objects of the ∞-category `Exit`. -/
  Exit : Type
  /-- The simplicial enrichment of `Exit`. -/
  [enrichedExit : EnrichedCategory SSet.{0} Exit]
  /-- The objects of the ∞-category `Bun`. -/
  Bun : Type
  /-- The simplicial enrichment of `Bun`. -/
  [enrichedBun : EnrichedCategory SSet.{0} Bun]
  /-- The projection `Exit → Bun`, forgetting the section. -/
  proj : EnrichedFunctor SSet.{0} Exit Bun
  /-- The projection is a fibration. -/
  isDwyerKanFibration_proj : proj.IsDwyerKanFibration
  /-- The closed morphisms of `Exit`, as a class of morphisms of its homotopy category. -/
  closed : MorphismProperty (HomotopyCategory Exit)
  /-- The embedding morphisms of `Exit`, as a class of morphisms of its homotopy category. -/
  embedding : MorphismProperty (HomotopyCategory Exit)
  /-- The constructible tangent bundle `T : Exit → Vectinj`. -/
  tangent : EnrichedFunctor SSet.{0} Exit VectInj.Simplicial
  /-- Theorem 2.9: `T` is a localization with respect to closed and embedding morphisms. -/
  isLocalization : tangent.homotopyCategoryMap.IsLocalization (closed ⊔ embedding)
  /-- The functor `dim : Exit → ℤ≥0`, a point to the dimension of its stratum. -/
  dim : EnrichedFunctor SSet.{0} Exit NatPoset.Simplicial
  /-- The tangent space at a point has the dimension of its stratum. -/
  dim_tangent (e : Exit) : (tangent.obj e).dim = (dim.obj e).val

namespace ExitTangent

attribute [instance] enrichedExit enrichedBun

/-- The localization clause reaches every rank: for every `n` some object of `Exit` has a tangent
space of rank `n` (a localization is essentially surjective, and isomorphic objects of `Vectinj`
have equal rank). So `Exit` cannot be the exit-path category of one stratified space of bounded
dimension: the record is the universal one of Theorem 2.9, and a stratified space enters as a
bundle over it.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.

Catalogue: qt-def-vari-framing. -/
theorem exists_tangent_obj_dim (U : ExitTangent) (n : ℕ) :
    ∃ e : U.Exit, (U.tangent.obj e).dim = n := by
  have := U.isLocalization
  have := Localization.essSurj U.tangent.homotopyCategoryMap (U.closed ⊔ U.embedding)
  let V : HomotopyCategory VectInj.Simplicial := (⟨n⟩ : VectInj)
  let i := U.tangent.homotopyCategoryMap.objObjPreimageIso V
  have key : ∀ (A B : HomotopyCategory VectInj.Simplicial) (_ : A ⟶ B),
      (show VectInj from A).dim ≤ (show VectInj from B).dim := fun A B g => by
    induction g using SSet.π₀.rec with
    | mk w =>
      let z : stdSimplex ℝ (Fin 1) := default
      exact VectInj.Framed.dim_le_of_injective (TopCat.toSSetObjEquiv _ _ w z).2
  exact ⟨U.tangent.homotopyCategoryMap.objPreimage V,
    le_antisymm (key _ _ i.hom) (key _ _ i.inv)⟩

/-- A constructible bundle `π : X → K` seen through exit paths, over the universal example: the
exit-path ∞-category `Exit(X)`, the functor `Exit(K) → Bun` classifying `π`, the functor
`Exit(X) → Exit(K)`, the functor `Exit(X) → Exit` classifying `X ×_K X ⇄ X`, and the printed
canonical pullback square `Exit(X) = Exit(K) ×_Bun Exit`, bound as a strict pullback (on objects
and on every mapping space). Since the projection `Exit → Bun` is a fibration, the strict pullback
is the one of ∞-categories: equivalent classifying functors have equivalent pullbacks. `K` stands
for `Exit(K)`.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9 and the paragraph after it, pdf p. 10.

Catalogue: qt-def-vari-framing. -/
structure Bundle (U : ExitTangent) (K : Type) [EnrichedCategory SSet.{0} K] : Type 1 where
  /-- The objects of the ∞-category `Exit(X)`. -/
  ExitX : Type
  /-- The simplicial enrichment of `Exit(X)`. -/
  [enrichedX : EnrichedCategory SSet.{0} ExitX]
  /-- The functor `Exit(K) → Bun` classifying `π`. -/
  classify : EnrichedFunctor SSet.{0} K U.Bun
  /-- The functor `Exit(X) → Exit(K)` induced by `π`. -/
  base : EnrichedFunctor SSet.{0} ExitX K
  /-- The functor `Exit(X) → Exit` classifying `X ×_K X ⇄ X`. -/
  fiberwise : EnrichedFunctor SSet.{0} ExitX U.Exit
  /-- The square commutes on objects. -/
  comm_obj (x : ExitX) : U.proj.obj (fiberwise.obj x) = classify.obj (base.obj x)
  /-- The square is a pullback on objects. -/
  existsUnique_obj (k : K) (e : U.Exit) (h : U.proj.obj e = classify.obj k) :
    ∃! x : ExitX, base.obj x = k ∧ fiberwise.obj x = e
  /-- The square is a pullback on every mapping space. -/
  isPullback_map (x y : ExitX) :
    IsPullback (fiberwise.map x y) (base.map x y)
      (U.proj.map (fiberwise.obj x) (fiberwise.obj y) ≫
        eqToHom (by rw [comm_obj x, comm_obj y]))
      (classify.map (base.obj x) (base.obj y))

namespace Bundle

attribute [instance] enrichedX

variable {U : ExitTangent} {K : Type} [EnrichedCategory SSet.{0} K]

/-- The fiberwise constructible tangent bundle `Tπ : Exit(X) → Exit → Vectinj`, the composite of
the functor classifying `X ×_K X ⇄ X` with `T`.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9 and the paragraph after it, pdf p. 10.

Catalogue: qt-def-vari-framing. -/
noncomputable def tangent (π : U.Bundle K) : EnrichedFunctor SSet.{0} π.ExitX VectInj.Simplicial :=
  EnrichedFunctor.comp SSet.{0} π.fiberwise U.tangent

/-- The fiberwise dimension bundle `ε_π : Exit(X) → Exit → ℤ≥0 → Vectinj`, through the printed
`dim` (not through the rank of `T`, as `Stratified.dimensionBundle` goes).
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable def dimensionBundle (π : U.Bundle K) :
    EnrichedFunctor SSet.{0} π.ExitX VectInj.Simplicial :=
  EnrichedFunctor.comp SSet.{0} (EnrichedFunctor.comp SSet.{0} π.fiberwise U.dim)
    NatPoset.euclidean

/-- On objects, `ε_π` is `Tπ`: the tangent space at a point has the dimension of its stratum. (On
mapping spaces they may still differ.)
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem dimensionBundle_obj_eq_tangent_obj (π : U.Bundle K) (x : π.ExitX) :
    π.dimensionBundle.obj x = π.tangent.obj x :=
  congrArg VectInj.mk (U.dim_tangent _).symm

end Bundle

/-- A stratified space `X`, read as the constructible bundle `X → ∗`: `Exit(∗)` is the one-object
simplicial category with the point as endomorphisms.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.10 (last sentence), pdf p. 10.

Catalogue: qt-def-vari-framing. -/
abbrev Space (U : ExitTangent) : Type 1 :=
  @Bundle U Unit TangentialStructure.pointEnriched

end ExitTangent

/-- A vari-framing of a constructible bundle `π : X → K`: a lift of the fiberwise constructible
tangent bundle `Tπ` along `ε : ℤ≥0 → Vectinj`, carried as data. On objects
the frame at `x` has the dimension of `Tπ(x)` (`VariFraming.dim_functor_obj`), which is `dim` at `x`
(`dim_functor_obj_eq`), and the lift followed by the model's endpoint is `ε_π` on objects
(`toVectInj_obj_eq_dimensionBundle_obj`). That it gives `ε_π ≃ Tπ` as functors is not derived
here. `StrictVariFraming` is a special case (`VariFraming.ofStrict`), not invariant under
equivalence of `Tπ`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
See more: Ayala–Francis, The cobordism hypothesis, Definitions 2.10 and 2.24, pdf p. 10, 14.
Catalogue: qt-def-vari-framing. -/
abbrev VariFraming {U : ExitTangent} {K : Type} [EnrichedCategory SSet.{0} K]
    (π : U.Bundle K) : Type 1 :=
  TangentialStructure.Lift VectInj.Framed.tangential π.tangent

/-- An `n`-vari-framing of a constructible bundle `π`: a lift of `Tπ` along
`[n] → ℤ≥0 → Vectinj` (display (2)), presented by the Moore-path model of `[n]`; `Mfdᵛᶠʳₙ` is
`Bun^[n]` (not built here).
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.24 and display (2), pdf p. 14.
Catalogue: qt-def-vari-framing. -/
abbrev VariFramingAtMost (n : ℕ) {U : ExitTangent} {K : Type} [EnrichedCategory SSet.{0} K]
    (π : U.Bundle K) : Type 1 :=
  TangentialStructure.Lift (VectInj.Framed.tangentialAtMost n) π.tangent

/-- See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25 (last sentence), pdf p. 14.
Catalogue: qt-def-vari-framing. -/
abbrev VariFramingOfSpace {U : ExitTangent} (X : U.Space) : Type 1 :=
  @VariFraming U Unit TangentialStructure.pointEnriched X

namespace VariFraming

variable {U : ExitTangent} {K : Type} [EnrichedCategory SSet.{0} K] {π : U.Bundle K}

/-- A strict identification `ε_{Tπ} ≅ Tπ` gives a vari-framing: the lift is `Exit(X) → ℤ≥0`
followed by `ℤ≥0 → Framed`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable def ofStrict (φ : StrictVariFraming π.tangent) : VariFraming π :=
  VectInj.Framed.liftOfStrict φ

/-- The unwinding, on objects: a vari-framing sends a point `x` of `Exit(X)` to a frame of
dimension the rank of `Tπ(x)`: read through the dimension of frames, the lift `Exit(X) → Framed`
is the rank of `Tπ` on objects.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem dim_functor_obj (L : VariFraming π) (x : L.source) :
    (L.functor.obj x).dim = (π.tangent.obj (L.proj.obj x)).dim :=
  L.dim_eq x

/-- See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem dim_functor_obj_eq (L : VariFraming π) (x : L.source) :
    (L.functor.obj x).dim = (U.dim.obj (π.fiberwise.obj (L.proj.obj x))).val :=
  (dim_functor_obj L x).trans (U.dim_tangent _)

/-- See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem toVectInj_obj_eq_dimensionBundle_obj (L : VariFraming π) (x : L.source) :
    VectInj.Framed.tangential.toVectInj.obj (L.functor.obj x) =
      π.dimensionBundle.obj (L.proj.obj x) :=
  congrArg VectInj.mk (dim_functor_obj_eq L x)

end VariFraming

namespace VariFramingAtMost

variable {n : ℕ} {U : ExitTangent} {K : Type} [EnrichedCategory SSet.{0} K] {π : U.Bundle K}

/-- The unwinding of an `n`-vari-framing, on objects: it sends a point `x` of `Exit(X)` to a frame
of dimension the rank of `Tπ(x)`, which is therefore at most `n`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.24 and display (2), pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem dim_functor_obj (L : VariFramingAtMost n π) (x : L.source) :
    (L.functor.obj x).1.dim = (π.tangent.obj (L.proj.obj x)).dim :=
  L.dim_eq x

/-- An `n`-vari-framing bounds the rank of `Tπ` by `n`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.24 and display (2), pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem tangent_dim_le (L : VariFramingAtMost n π) (x : L.source) :
    (π.tangent.obj (L.proj.obj x)).dim ≤ n :=
  dim_functor_obj L x ▸ (L.functor.obj x).2

/-- An `n`-vari-framing is a vari-framing: the lift into the model of `[n]` followed by its full
inclusion into the model of `ℤ≥0`, with the same identification.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.24 and display (2), pdf p. 14.

Catalogue: qt-def-vari-framing. -/
def toVariFraming (L : VariFramingAtMost n π) : VariFraming π where
  source := L.source
  proj := L.proj
  isDwyerKanEquivalence_proj := L.isDwyerKanEquivalence_proj
  functor :=
    { obj x := (L.functor.obj x).1
      map x y := L.functor.map x y
      map_id x := L.functor.map_id x
      map_comp x y z := L.functor.map_comp x y z }
  homotopy := L.homotopy
  homotopy_zero := L.homotopy_zero
  hom := L.hom
  inv := L.inv
  hom_inv_id := L.hom_inv_id
  inv_hom_id := L.inv_hom_id

end VariFramingAtMost

namespace VariFraming

variable {U : ExitTangent} {K : Type} [EnrichedCategory SSet.{0} K] {π : U.Bundle K}

/-- A vari-framing of a bundle whose tangent spaces have dimension at most `n` is an
`n`-vari-framing: its frames have dimension at most `n` (`dim_functor_obj`), so it lands in the
model of `[n]`, with the same identification. With `VariFramingAtMost.toVariFraming`, the
`n`-vari-framings are the vari-framings when the dimension is at most `n`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.24 and display (2), pdf p. 14.

Catalogue: qt-def-vari-framing. -/
def toAtMost (n : ℕ) (L : VariFraming π) (h : ∀ x, (π.tangent.obj x).dim ≤ n) :
    VariFramingAtMost n π where
  source := L.source
  proj := L.proj
  isDwyerKanEquivalence_proj := L.isDwyerKanEquivalence_proj
  functor :=
    { obj x := ⟨L.functor.obj x, (dim_functor_obj L x).trans_le (h _)⟩
      map x y := L.functor.map x y
      map_id x := L.functor.map_id x
      map_comp x y z := L.functor.map_comp x y z }
  homotopy := L.homotopy
  homotopy_zero := L.homotopy_zero
  hom := L.hom
  inv := L.inv
  hom_inv_id := L.hom_inv_id
  inv_hom_id := L.inv_hom_id

/-- Where the tangent spaces of `π` have dimension at most `n`, the `n`-vari-framings of `π` are
exactly its vari-framings: `VariFramingAtMost.toVariFraming` and `toAtMost` are inverse.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.24 and display (2), pdf p. 14.

Catalogue: qt-def-vari-framing. -/
def equivAtMost (n : ℕ) (h : ∀ x, (π.tangent.obj x).dim ≤ n) :
    VariFramingAtMost n π ≃ VariFraming π where
  toFun L := L.toVariFraming
  invFun L := L.toAtMost n h
  left_inv _ := rfl
  right_inv _ := rfl

end VariFraming

end Stratified
