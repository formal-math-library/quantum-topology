/-
The modular functor of a modular category after Turaev, and that of SU(N) at level K from skein
theory.
-/
import Canon.Bordism.ModularFunctor
import Canon.TopologicalTheories.ConformalBlocks.Labels
import Canon.TopologicalTheories.ConformalBlocks.MarkedCurve
import Canon.Homfly.SUNSkein
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.RealLagrangian
import Canon.ReshetikhinTuraev.GraphTQFT
import Canon.TensorCat.AdditiveCompletion
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The skein modular functor of `SU(N)` at level `K`

Turaev's construction makes a modular functor of a modular category.  A labelled marked surface
becomes a decorated surface: its marked points are positive, framed by their directions and
coloured by the simple objects of their labels.  The space is that of the field theory of
Reshetikhin and Turaev, a morphism `(f, s)` acts by the mapping cylinder of `f` of weight `-s`, a
disjoint union by the product of the theory, and a glueing by the cobordism which adds a handle
between the two marked points, with an arc through it.

## Main definitions

* `FarTopology.ConformalBlocks.SurfaceDecoration.decorate`: the decorated surface of a marked
  surface for colours and framing vectors of the marked points.
* `FarTopology.ConformalBlocks.IsMorphismCobordism`: the cobordism of a morphism.
* `FarTopology.ConformalBlocks.IsGlueingDiscs`, `FarTopology.ConformalBlocks.handleFigure`:
  the discs at the points of a glueing and the graph of the handle over them.
* `FarTopology.ConformalBlocks.IsTuraevModularFunctor`: the functor of a modular category.
* `FarTopology.ConformalBlocks.IsSkeinModularFunctor`: that of Blanchet's category of `SU(N)` at
  level `K`.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory Set
open ModularFunctor (LabelSet)
open scoped Manifold ContDiff TensorProduct DirectSum

noncomputable section

universe u

namespace FarTopology.ConformalBlocks

/-- Framing vectors for a marked surface: at each marked point a non-zero tangent vector which
spans the ray of the point. -/
def SurfaceDecoration (S : MarkedSurface) : Type :=
  ∀ p : S.points,
    {v : TangentSpace (𝓡 2) (p : S.surface.carrier) // ∃ h : v ≠ 0, rayOfNeZero ℝ v h = S.ray p}

namespace SurfaceDecoration

variable {C : Type u} {S : MarkedSurface}

/-- The positive marked point at `p` with the colour of `p`. -/
def mark (δ : SurfaceDecoration S) (col : S.points → C) (p : S.points) :
    MarkedPoint C S.surface where
  pt := p
  positive := true
  vec := (δ p).1
  vec_ne_zero := (δ p).2.1
  colour := col p

/-- The decorated surface of a marked surface and colours of its marked points, keeping the
points in `kept`: the surface, positive points framed along their rays, and the real span of the
Lagrangian subgroup.  `FarTopology.ConformalBlocks.SurfaceDecoration.exists_decorate_eq_iff` says
which decorated surfaces arise so, over all choices of framing vectors.  Under Poincaré duality this
is the real span of the Lagrangian subgroup of the first homology
(`FarTopology.ConformalBlocks.SurfaceDecoration.map_lagrangian_decorate`).  The framing vectors do
not matter: a cylinder of the identity joins the decorated surfaces for two choices
(`FarTopology.ConformalBlocks.SurfaceDecoration.exists_isMappingCylinder_decorate`), and every graph
functor takes it to an isomorphism
(`FarTopology.ConformalBlocks.SurfaceDecoration.map_comp_map_decorate`).

See more: cmrss-reshetikhin-turaev-tqfts p.12
See more: andersen-ueno-rt-from-cft p.4
Convention: the points are positive, and those outside `kept` are forgotten; the framing vectors are the given ones, of any lengths; the Lagrangian subgroup is in `H¹` by Poincaré duality. -/
def decorate (δ : SurfaceDecoration S) (col : S.points → C) (kept : Set S.points) :
    DecoratedSurface C where
  surface := S.surface
  lagrangian := Submodule.span ℝ (intClassMap S.surface.carrier 1 '' S.lagrangian)
  isLagrangian := isLagrangianB_span_intClassMap S
  marks := δ.mark col '' kept
  finite_marks := (toFinite kept).image _
  injOn_pt := by
    rintro _ ⟨p, -, rfl⟩ _ ⟨q, -, rfl⟩ h
    rw [show p = q from Subtype.ext h]

end SurfaceDecoration

/-- The coordinates about the arc of a handle: at the height `t ≤ 1` over the disc `P`, and
afterwards at the height `2 - t` over the disc `Q`, the discs being met by conjugation. -/
def arcMap {X Z : Type} (q : ℝ → X → Z) (P Q : ℂ → X) (v : ℝ × ℂ) : Z :=
  if v.1 ≤ 1 then q v.1 (P v.2) else q (2 - v.1) (Q (starRingEnd ℂ v.2))

/-- The radial map which opens the puncture at the centre of the disc of radius `2` to the unit
disc: it sends the length `ρ` to `1 + ρ / 2`. -/
def openDisc (z : ℂ) : ℂ :=
  ((1 + ‖z‖ / 2) / ‖z‖ : ℝ) • z

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- `P` is a disc about the marked point `x`: an embedding of the plane, positive for the
orientation of the surface, which takes `0` to `x` and `1` along the ray of `x` and whose image
holds no other marked point. -/
def IsMarkedDisc (S : MarkedSurface) (x : S.points) (P : ℂ → S.surface.carrier) : Prop :=
  P 0 = x ∧
  (∀ z, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ P z) ∧
  Function.Injective P ∧
  planeOrientation.PreservesAt S.surface.orientation P 0 ∧
  (∃ h : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) P 0 (1 : ℂ) : EuclideanSpace ℝ (Fin 2)) ≠ 0,
    rayOfNeZero ℝ (M := EuclideanSpace ℝ (Fin 2)) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) P 0 (1 : ℂ)) h =
      S.ray x) ∧
  ∀ y : S.points, (y : S.surface.carrier) ∈ range P → y = x

/-- Coordinates for a glueing, an auxiliary construction: `P` and `Q` are disjoint discs about two
marked points `p` and `q` in which the map `c` of rays is conjugation, that is, `c` takes the ray
of `dP z` to that of `dQ (conj z)`. For a glueing there are such discs
(`FarTopology.ConformalBlocks.exists_isGlueingDiscs`), and any two pairs are isotopic
(`FarTopology.ConformalBlocks.Skein.exists_isotopy_isGlueingDiscs`).

See more: standard textbooks
Convention: for `c` a glueing map, which reverses orientation and takes the ray of `p` to that of `q`, these are the discs along which a handle realises the glueing; a disc is the image of the plane and holds no other marked point. -/
def IsGlueingDiscs (c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier)))
    (P Q : ℂ → S.surface.carrier) : Prop :=
  IsMarkedDisc S p P ∧ IsMarkedDisc S q Q ∧ Disjoint (range P) (range Q) ∧
  ∀ (z : ℂ) (hP : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) P 0 z : EuclideanSpace ℝ (Fin 2)) ≠ 0)
      (hQ : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Q 0 (starRingEnd ℂ z) : EuclideanSpace ℝ (Fin 2)) ≠ 0),
    c (rayOfNeZero ℝ (M := EuclideanSpace ℝ (Fin 2)) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) P 0 z) hP) =
      rayOfNeZero ℝ (M := EuclideanSpace ℝ (Fin 2))
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Q 0 (starRingEnd ℂ z)) hQ

/-- The map `j` shows the bordism `W` as the space of the handle of the glueing `G`: the cylinder
over `S` in which, at the top, the unit discs about the two points of the glueing are
identified by conjugation and nothing else is, so that the rest of the top is the glued surface.
It is regular inside and about the arc; near the bottom it is the incoming collar, near the top
and outside the discs of radius `2` the outgoing one, and inside them the punctures of the glued
surface are opened to the unit discs. -/
def IsHandleMap (G : S.Glueing p q c S') (W : BordismB S.surface S'.surface)
    (P Q : ℂ → S.surface.carrier) (j : ℝ → S.surface.carrier → W.carrier) : Prop :=
  IsGlueingDiscs c P Q ∧
  ContinuousOn (Function.uncurry j) (Icc 0 1 ×ˢ univ) ∧
  SurjOn (Function.uncurry j) (Icc 0 1 ×ˢ univ) univ ∧
  (∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, ∀ x x', j t x = j t' x' ↔
    t = t' ∧ x = x' ∨ t = 1 ∧ t' = 1 ∧ ∃ z ∈ Metric.closedBall (0 : ℂ) 1,
      x = P z ∧ x' = Q (starRingEnd ℂ z) ∨ x' = P z ∧ x = Q (starRingEnd ℂ z)) ∧
  (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (Function.uncurry j) (t, x)) ∧
  (∀ v ∈ Ioo (0 : ℝ) 2 ×ˢ Metric.ball (0 : ℂ) 1,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) ∞ (arcMap j P Q) v) ∧
  (∃ ε > (0 : ℝ), ∀ t ∈ Ico 0 ε, ∀ x, j t x = W.inCollar (Manifold.halfLineMk t, x)) ∧
  (∃ ε > (0 : ℝ), ∀ u ∈ Ico 0 ε, ∀ y ∉ range G.seam,
    G.collapse y ∉ P '' Metric.ball 0 2 ∪ Q '' Metric.ball 0 2 →
      W.outCollar (Manifold.halfLineMk u, y) = j (1 - u) (G.collapse y)) ∧
  ∀ y ∉ range G.seam, ∀ z ∈ Metric.ball (0 : ℂ) 2, z ≠ 0 →
    (G.collapse y = P z → W.outEnd y = j 1 (P (openDisc z))) ∧
      (G.collapse y = Q z → W.outEnd y = j 1 (Q (openDisc z)))

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The figure of a handle read by `j`: the vertical ribbons of `D`, and the arc which rises over
the first point with the colour `V` to a coupon coloured `φ` and runs on backwards with the colour
`V'` over the handle and down to the second point. Over each of the two points the arc is the
vertical ribbon of the point, with its colour and framing, over the first up to the coupon
(`QuantisationTheory.SkeinFunctor.handleFigure_over_left`,
`QuantisationTheory.SkeinFunctor.handleFigure_over_right`).  Other choices of `j` and of the discs
give the same figure, up to a homeomorphism of the handles
(`FarTopology.ConformalBlocks.IsHandleMap.exists_homeomorph_map_handleFigure`).

See more: standard textbooks
Convention: Turaev, Quantum invariants of knots and 3-manifolds, ribbon graphs in handlebodies: tangent vectors are read up to positive factors and framing vectors, normal to the band, also up to the tangent; the coupon sits at the heights from 1/3 to 2/3. -/
def handleFigure {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Z] (D : DecoratedSurface C)
    (j : ℝ → D.surface.carrier → Z) (P Q : ℂ → D.surface.carrier) {V V' : C}
    (φ : V ⟶ V'ᘁ) : BordismFigure C Z :=
  let χ : ℝ × ℂ → Z := arcMap j P Q
  let dχ (t : ℝ) (v : ℝ × ℂ) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) χ (t, 0) v
  ((verticalFigure D j).1 ∪
      {z | ∃ t ∈ Ioc (0 : ℝ) (1 / 3), ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ,
        z = ⟨χ (t, 0), a • dχ t (1, 0), b • dχ t (0, 1) + e • dχ t (1, 0), V⟩} ∪
      {z | ∃ t ∈ Ico (2 / 3 : ℝ) 2, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ,
        z = ⟨χ (t, 0), (-a) • dχ t (1, 0), b • dχ t (0, 1) + e • dχ t (1, 0), V'⟩},
    {w | w.2 = Arrow.mk φ ∧ RibbonGraphB.IsSameCoupon
      (fun u : RibbonGraphB.unitSquare =>
        χ ((1 + (u : ℝ × ℝ).2) / 3, ((u : ℝ × ℝ).1 - 1 / 2 : ℝ) • Complex.I)) w.1})

/-- `M` is the cobordism of the glueing `G` for the colours `col` of the points of `S`, `col'` of
those of `S'` and the morphism `φ` on the arc: weight `0`, the space of a handle, and as graph
the vertical ribbons at the other points and the arc with its coupon. -/
def IsHandleCobordism (G : S.Glueing p q c S') {δ : SurfaceDecoration S}
    {δ' : SurfaceDecoration S'} {col : S.points → C} {col' : S'.points → C}
    (φ : col p ⟶ (col q)ᘁ)
    (M : DecoratedCobordism (δ.decorate col univ) (δ'.decorate col' univ)) : Prop :=
  M.weight = 0 ∧ ∃ (P Q : ℂ → S.surface.carrier)
    (j : ℝ → S.surface.carrier → M.toBordismB.carrier),
      IsHandleMap G M.toBordismB P Q j ∧
        M.graph.figure = handleFigure (δ.decorate col {p, q}ᶜ) j P Q φ

variable [BraidedCategory C] [Preadditive C] [Linear ℂ C] {Λ : Type} [LabelSet Λ] [Finite Λ]

/-- The decorated surface of a labelled marked surface for framing vectors `δ` and colours `col`
of the labels. -/
abbrev decorationOf (δ : ∀ S, SurfaceDecoration S) (col : Λ → C) (X : Labeled Λ) :
    DecoratedSurface C :=
  (δ X.toMarkedSurface).decorate (fun p => col (X.label p)) univ

/-- `M` is a cobordism of the morphism `(f, s)`: a mapping cylinder of a diffeomorphism in the
class `f`, with the weight `-s` in place of `0`. Every morphism has such a cobordism
(`FarTopology.ConformalBlocks.exists_isMorphismCobordism`), and its map does not depend on the
representative (`FarTopology.ConformalBlocks.map_eq_of_isMorphismCobordism`). With this sign the
cobordisms of two morphisms glue to a cobordism of the composite
(`FarTopology.ConformalBlocks.isMorphismCobordism_of_isGluing`).

See more: andersen-ueno-rt-from-cft p.5
See more: cmrss-reshetikhin-turaev-tqfts p.12
Convention: with the gluing law `n + n' - μ` of cobordisms the integer `s` is the weight `-s`, as `μ(A, B, C) = -σ(A, B, C)`. -/
def IsMorphismCobordism (δ : ∀ S, SurfaceDecoration S) (col : Λ → C) {X Y : Labeled Λ}
    (f : X ⟶ Y) (M : DecoratedCobordism (decorationOf δ col X) (decorationOf δ col Y)) : Prop :=
  M.weight = -f.toMorphism.weight ∧
    ∃ h : Morphism.MarkedDiffeo X.toMarkedSurface Y.toMarkedSurface,
      Quot.mk _ h = f.toMorphism.isotopyClass ∧
        DecoratedCobordism.IsMappingCylinder h.1 { M with weight := 0 }

open Classical in
/-- **The modular functor `V` is the one that Turaev's construction gives for the modular category
with twist `θ`, the square root `D` of its dimension and the object `col λ` of each label.**
When these objects are the simple objects of the modular category, each one once, with the unit and
the duals at their labels, there is one with symmetric glueing, unique up to isomorphism
(`FarTopology.ConformalBlocks.exists_turaevModularFunctor_unique`); for other objects there is none
(`FarTopology.ConformalBlocks.exists_isTuraevModularFunctor_iff`). One scalar for each label is free
in the glueings: up to these scalars any two are isomorphic
(`FarTopology.ConformalBlocks.isTuraevModularFunctor_iff_exists_equiv`).

`V(Σ, λ)` is the space of the decorated surface in the Reshetikhin–Turaev field theory, its marked
points positive, framed along their rays and coloured by `col`; `col μ` is the dual of `col μ̂`; and

* `(f, s)` acts as a mapping cylinder of a diffeomorphism of `f` with the weight `-s`;
* the isomorphism of a disjoint union is the product of the theory;
* a glueing adds a handle at the two points, with an arc and the isomorphism of `col μ` on it.

See more: andersen-ueno-rt-from-cft p.2
See more: andersen-ueno-rt-from-cft p.5
See more: cmrss-reshetikhin-turaev-tqfts p.13
Convention: `s` is the weight `-s` under the law `n + n' - μ`, as `μ = -σ`; framings matter up to positive factors; any label isomorphisms do, each one up to a scalar for simple `col μ`, and scalars equal at dual labels give isomorphic functors; the space is up to isomorphism; existence not built in. -/
def IsTuraevModularFunctor (θ : 𝟭 C ≅ 𝟭 C) (D : ℂ) (col : Λ → C)
    (V : BordismB.ModularFunctor Λ) : Prop :=
  ∃ (obj : DecoratedSurface C → ModuleCat.{0} ℂ)
    (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
    (m : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T))
    (η : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty),
    ReshetikhinTuraev.IsGraphTQFT ℂ θ D obj map m η ∧
    ∃ (δ : ∀ S, SurfaceDecoration S) (e : ∀ X : Labeled Λ, V.obj X ≃ₗ[ℂ] obj (decorationOf δ col X))
      (φ : ∀ μ : Λ, col μ ≅ (col (LabelSet.dual μ))ᘁ),
      (∀ (X Y : Labeled Λ) (f : X ⟶ Y),
        ∃ M : DecoratedCobordism (decorationOf δ col X) (decorationOf δ col Y),
          IsMorphismCobordism δ col f M ∧ ∀ x, e Y (V.map f x) = (map M).hom (e X x)) ∧
      (∀ X Y : Labeled Λ,
        ∃ M : DecoratedCobordism ((decorationOf δ col X).sum (decorationOf δ col Y))
            (decorationOf δ col (X.sum Y)),
          M.IsMappingCylinder (Diffeomorph.refl _ (X.sum Y).toMarkedSurface.surface.carrier _) ∧
          ∀ (x : V.obj X) (y : V.obj Y),
            e (X.sum Y) ((V.unionIso X Y).symm (x ⊗ₜ y)) =
              (map M).hom ((m _ _).hom.hom (e X x ⊗ₜ e Y y))) ∧
      ∀ {S S' : MarkedSurface} {p q : S.points}
        {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
          Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
        (G : S.Glueing p q c S') (l : S'.points → Λ) (μ : Λ),
        ∃ M : DecoratedCobordism (decorationOf δ col (Labeled.mk S (G.label l μ)))
            (decorationOf δ col (Labeled.mk S' l)),
          IsHandleCobordism G (δ := δ S) (δ' := δ S') (col := fun x => col (G.label l μ x))
            (col' := fun y => col (l y))
            (eqToHom (congrArg col (G.label_left l μ)) ≫ (φ μ).hom ≫
              eqToHom (congrArg (fun a => (col a)ᘁ) (G.label_right l μ).symm)) M ∧
          ∀ y : V.obj (Labeled.mk S (G.label l μ)),
            e (Labeled.mk S' l) ((V.glueIso G l).symm
                (DirectSum.lof ℂ Λ (fun ν => V.obj (Labeled.mk S (G.label l ν))) μ y)) =
              (map M).hom (e (Labeled.mk S (G.label l μ)) y)

/-- The quantum parameter `s = q^(1/2) = exp(πi/(N+K))` of `SU(N)` at level `K`. -/
def levelParameter (N K : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (Real.pi * Complex.I / (N + K))) (Complex.exp_ne_zero _)

/-- The framing parameter `x = q^(-1/2N) = exp(-πi/(N(N+K)))` of `SU(N)` at level `K`, the inverse
of `q^(1/2N)`: the crossing relation of the skein category is `x⁻¹ L₊ - x L₋ = (s - s⁻¹) L₀`. -/
def levelFraming (N K : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (-(Real.pi * Complex.I) / (N * (N + K)))) (Complex.exp_ne_zero _)

/-- The positive square root of a positive real number given as a complex one; in general that of
the real part, read as `0` when this is negative. -/
def positiveRoot (z : ℂ) : ℝ :=
  Real.sqrt z.re

/-- **The skein modular functor `V^{SU(N)}_K`**: the modular functor of Turaev's construction from
Blanchet's category `H^{SU(N)}_K`, the completed purified Hecke category at `q = exp(2πi/(N+K))`,
with the positive square root of its dimension, which is a positive real number, and with the
Young diagram of each label as the object of the label.  Every level `K ≥ 1` has one
(`FarTopology.ConformalBlocks.exists_isSkeinModularFunctor_level`), and two of them with symmetric
glueing are isomorphic
(`FarTopology.ConformalBlocks.nonempty_isomorphism_of_isTuraevModularFunctor`).

See more: andersen-ueno-rt-from-cft p.2
See more: andersen-ueno-rt-from-cft p.8
See more: andersen-ueno-rt-from-cft p.11
Convention: finite direct sums are added for Turaev's construction; `q^(1/2N)` is `exp(πi/(N(N+K)))`, so the category's parameter `x` is `q^(-1/2N)`, its relation being `x⁻¹σ - xσ⁻¹ = s - s⁻¹`; the root of the dimension is the positive one; label isomorphisms are any, one per label; `K = 0` is allowed. -/
def IsSkeinModularFunctor {N : ℕ} (hN : 2 ≤ N) (K : ℕ)
    (V : BordismB.ModularFunctor (LevelLabel hN K)) : Prop :=
  let x := levelFraming N K
  let s := levelParameter N K
  let θ : 𝟭 (TensorCat.additiveCompletion (Homfly.SUNSkeinCategory ℂ N x s)) ≅
      𝟭 (TensorCat.additiveCompletion (Homfly.SUNSkeinCategory ℂ N x s)) :=
    TensorCat.additiveTwist (Homfly.SUNSkeinCategory.twist x s)
  let D : ℝ := positiveRoot (TensorCat.premodularDim ℂ θ)
  IsTuraevModularFunctor θ (D : ℂ)
      (fun a : LevelLabel hN K =>
        (TensorCat.additiveCompletion.embedding (Homfly.SUNSkeinCategory ℂ N x s)).obj
          (Homfly.SUNSkeinCategory.young x s a.diagram)) V

end FarTopology.ConformalBlocks

end
