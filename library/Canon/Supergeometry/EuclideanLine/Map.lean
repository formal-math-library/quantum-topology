/-
Maps of supermanifolds to manifolds, and maps of families of super Euclidean lines.
-/
import Canon.Supergeometry.EuclideanLine

/-!
# Maps to a manifold

A map from a supermanifold to a manifold is given by the pullback of smooth functions, and a map
from `S × ℝ^{1|1}` by its values on the points of that product: for each morphism `T → S` and each
point of `ℝ^{1|1}` over `T`, a map from `T`, naturally in `T`.

## Main definitions

* `Supermanifold.MapToManifold I X S`: maps `S → X`.
* `Supermanifold.LineMap I X S`: maps `S × ℝ^{1|1} → X`, with translation by isometries, base
  change and composition with smooth maps.
* `Supermanifold.LineMap.EqNear`: agreement of maps near a set of points.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (LinePoint LineIsometry)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [FiniteDimensional ℝ E]
  [I.Boundaryless] [T2Space X] [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {Y : Type u} [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y] [FiniteDimensional ℝ F]
  [J.Boundaryless] [T2Space Y] [SecondCountableTopology Y]

/-- A smooth map from a supermanifold `S`, with real or with complex functions, to a manifold `X`,
given by the pullback of smooth real functions on `X` to even functions on `S`.

See more: stolz-teichner-supersymmetric-field-theories p.45
See more: stolz-teichner-supersymmetric-field-theories p.46
Convention: morphisms of ringed spaces into a manifold are given by the pullback of global functions, which determines them, the manifold being as in the source finite dimensional, Hausdorff, second countable and without boundary. -/
@[ext]
structure MapToManifold (I : ModelWithCorners ℝ E H) (X : Type u) [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] [FiniteDimensional ℝ E]
    [I.Boundaryless] [T2Space X] [SecondCountableTopology X] {𝕜 : Type} [RCLike 𝕜]
    (S : Supermanifold.{u} 𝕜) where
  /-- The pullback of functions. -/
  pullback : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] S.functions ⊤
  parity_pullback : ∀ f, (S.functions ⊤).parity (pullback f) = pullback f

namespace MapToManifold

variable {𝕜 : Type} [RCLike 𝕜] {S T : Supermanifold.{u} 𝕜}

/-- The composite with a morphism of supermanifolds. -/
def comp (φ : MapToManifold I X S) (h : Supermanifold.Hom T S) : MapToManifold I X T where
  pullback := h.onGlobal.toAlgHom.comp φ.pullback
  parity_pullback f :=
    (h.onGlobal.map_parity _).symm.trans (congrArg h.onGlobal.toAlgHom (φ.parity_pullback f))

/-- The composite with a smooth map of manifolds. -/
def push (φ : MapToManifold J Y S) (g : C^∞⟮J, Y; I, X⟯) : MapToManifold I X S where
  pullback := φ.pullback.comp
    { toFun := fun f => f.comp g
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  parity_pullback f := φ.parity_pullback (f.comp g)

theorem push_comp (φ : MapToManifold J Y S) (g : C^∞⟮J, Y; I, X⟯) (h : Supermanifold.Hom T S) :
    (φ.push g).comp h = (φ.comp h).push g := rfl

end MapToManifold

/-- A smooth map `S × ℝ^{1|1} → X`, given by the functor of points: to a morphism `f : T → S` and
a point of `ℝ^{1|1}` over `T` it assigns a map `T → X`, naturally in `T`.

See more: stolz-teichner-supersymmetric-field-theories p.47
See more: stolz-teichner-supersymmetric-field-theories p.46
Convention: the product enters only through its points, which are pairs of points of the factors; by Yoneda's lemma natural maps on them are its maps to the manifold. -/
@[ext]
structure LineMap (I : ModelWithCorners ℝ E H) (X : Type u) [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] [FiniteDimensional ℝ E]
    [I.Boundaryless] [T2Space X] [SecondCountableTopology X]
    (S : Supermanifold.{u}) where
  /-- The composite with each point of `S × ℝ^{1|1}`. -/
  onPoints : ∀ {T : Supermanifold.{u}}, Supermanifold.Hom T S → LinePoint (T.functions ⊤) →
    MapToManifold I X T
  natural : ∀ {T T' : Supermanifold.{u}} (h : Supermanifold.Hom T' T) (f : Supermanifold.Hom T S)
    (p : LinePoint (T.functions ⊤)),
    onPoints (f.comp h) (p.map h.onGlobal) = (onPoints f p).comp h

namespace LineMap

variable {S T : Supermanifold.{u}}

/-- The base change along a morphism of parameter supermanifolds. -/
def comp (φ : LineMap I X S) (f : Supermanifold.Hom T S) : LineMap I X T where
  onPoints g p := φ.onPoints (f.comp g) p
  natural h g p := φ.natural h (f.comp g) p

theorem map_isometry (g : LineIsometry (S.functions ⊤)) {T T' : Supermanifold.{u}}
    (h : Supermanifold.Hom T' T) (f : Supermanifold.Hom T S) :
    g.map (f.comp h).onGlobal = (g.map f.onGlobal).map h.onGlobal :=
  LineIsometry.ext (onGlobal_comp f h _)
    (SuperCommAlgebra.OddIsometry.ext (onGlobal_comp f h _) (onGlobal_comp f h _))

/-- The composite with the isometry `g` of the lines, `(x, p) ↦ (x, g p)`. -/
def translate (φ : LineMap I X S) (g : LineIsometry (S.functions ⊤)) : LineMap I X S where
  onPoints f p := φ.onPoints f ((g.map f.onGlobal).apply p)
  natural h f p := by
    rw [map_isometry, ← φ.natural h f, LineIsometry.map_apply]

theorem translate_one (φ : LineMap I X S) : φ.translate 1 = φ := by
  have key : ∀ {T : Supermanifold.{u}} (f : Supermanifold.Hom T S) p,
      φ.onPoints f (((1 : LineIsometry (S.functions ⊤)).map f.onGlobal).apply p) =
        φ.onPoints f p := by
    intro T f p
    rw [show (1 : LineIsometry (S.functions ⊤)).map f.onGlobal = 1 from
      LineIsometry.ext (map_zero f.onGlobal.toAlgHom)
        (SuperCommAlgebra.OddIsometry.map_identity _), LineIsometry.apply_one]
  exact LineMap.ext (funext fun {T} => funext fun f => funext fun p => key f p)

/-- The composite with a smooth map of manifolds. -/
def push (φ : LineMap J Y S) (g : C^∞⟮J, Y; I, X⟯) : LineMap I X S where
  onPoints f p := (φ.onPoints f p).push g
  natural h f p := by rw [φ.natural, MapToManifold.push_comp]

/-- Two maps `S × ℝ^{1|1} → X` agree on a neighbourhood of a set of points of the reduced space
`S × ℝ`: they agree on all points whose bodies lie in some open set around it. -/
def EqNear (φ ψ : LineMap I X S) (K : Set (S.space × ℝ)) : Prop :=
  ∃ W : Set (S.space × ℝ), IsOpen W ∧ K ⊆ W ∧
    ∀ {T : Supermanifold.{u}} (f : Supermanifold.Hom T S) (p : LinePoint (T.functions ⊤)),
      (∀ x, (f.toContinuousMap x, body p.time x) ∈ W) → φ.onPoints f p = ψ.onPoints f p

theorem EqNear.refl (φ : LineMap I X S) (K : Set (S.space × ℝ)) : φ.EqNear φ K :=
  ⟨univ, isOpen_univ, subset_univ K, fun _ _ _ => rfl⟩

theorem EqNear.push {φ ψ : LineMap J Y S} {K : Set (S.space × ℝ)} (h : φ.EqNear ψ K)
    (g : C^∞⟮J, Y; I, X⟯) : (φ.push g).EqNear (ψ.push g) K := by
  obtain ⟨W, hW, hK, h⟩ := h
  exact ⟨W, hW, hK, fun f p hp => congrArg (MapToManifold.push · g) (h f p hp)⟩

end LineMap

end Supermanifold

end
