/-
Pullbacks and homotopies of tangential structures.
-/
import Canon.Lemmas.Links3.Submanifold.BundleMap
import Canon.Published3.Submanifold.TangentialStructure

/-!
# Pullbacks and homotopies of tangential structures

An `(X, E)`-structure on a submanifold `N` can be pulled back along a continuous map `M → N` covered
by an isomorphism of tangent bundles, for example an open embedding with its derivative.  A homotopy
of `(X, E)`-structures on `M` is a continuous family of such structures over the unit interval.

## Main definitions

* `Published3.Submanifold.TangentialStructure.pullback`: the pullback of an `(X, E)`-structure.
* `Published3.Submanifold.TangentialStructure.Homotopy`: the homotopies of `(X, E)`-structures.
-/

open Bundle HigherBord

noncomputable section

namespace Published3.Submanifold

namespace TangentialStructure

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {M : {M : Set V // IsSubmanifold n M}}

/-- The map from the tangent bundle of `M` to the total space of `E` given by an
`(X, E)`-structure: a tangent vector at `x` goes to its image in the fibre over `f x`. -/
def total (σ : TangentialStructure F E M) (p : TangentBundle M) : TotalSpace F E :=
  ⟨σ.base p.1.1, σ.triv p.1.1 ⟨p.1.2, p.2⟩⟩

/-- The map from the tangent bundle to the total space of `E` is continuous. -/
theorem continuous_total (σ : TangentialStructure F E M) : Continuous σ.total :=
  (Pullback.continuous_lift F E σ.base).comp σ.isHomeomorph_triv.continuous

/-- The *pullback* of an `(X, E)`-structure on a submanifold `N`, with map `f : N → X`, to a
submanifold `M` of the same dimension, along a continuous map `φ : M → N` covered by an isomorphism
of tangent bundles: linear isomorphisms `Φ x` from the tangent space of `M` at `x` onto that of `N`
at `φ x` which depend continuously on the tangent vector.  Its map is `f ∘ φ`, and it sends a
tangent vector `v` at `x` to the image of `Φ x v` under the given structure.  If `φ` is a local
diffeomorphism, `Φ x` can be its derivative at `x`.

See more: grady-pavlov-extended-field-theories-local p.3
See more: freed-teleman-gapped-boundary-3d p.34
Convention: `φ` is any continuous map covered by an isomorphism of tangent bundles; for the sources it is an open embedding or a diffeomorphism, with its derivative. -/
def pullback {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ V]
    {N : {N : Set W // IsSubmanifold n N}} (σ : TangentialStructure F E N) (φ : C(M.1, N.1))
    (Φ : ∀ x : M.1, tangentSpace M.1 (x : V) ≃ₗ[ℝ] tangentSpace N.1 (φ x : W))
    (hΦ : Continuous fun p : TangentBundle M => (Φ p.1.1 ⟨p.1.2, p.2⟩ : W)) :
    TangentialStructure F E M where
  base := σ.base.comp φ
  triv x := (Φ x).trans (σ.triv (φ x))
  isHomeomorph_triv := isHomeomorph_of_continuous
    (fun y hy => let ⟨c, G, _, hG⟩ := M.2 y hy; ⟨c, G, hG⟩) (σ.base.comp φ)
    (fun x => (Φ x).trans (σ.triv (φ x)))
    (σ.continuous_total.comp (Continuous.subtype_mk
      ((φ.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk hΦ)
      fun p => (Φ p.1.1 ⟨p.1.2, p.2⟩).2))

/-- A *homotopy* between the `(X, E)`-structures `σ` and `τ` on the submanifold `M`: a family of
`(X, E)`-structures on `M`, one for each time `t` in the unit interval, from `σ` at time `0` to `τ`
at time `1`.  The image in the total space of `E` of a tangent vector of `M` depends continuously on
the time and the vector together, and so do the maps to `X`.

See more: standard textbooks
See more: schommer-pries-tori-detect-invertibility p.16
Convention: an `(X, E)`-structure is the bundle map `TM → E` given by `f` and `triv`; the homotopy is one of bundle maps. -/
structure Homotopy (σ τ : TangentialStructure F E M) where
  /-- The structure at time `t`. -/
  stage (t : unitInterval) : TangentialStructure F E M
  /-- The homotopy starts at `σ`. -/
  stage_zero : stage 0 = σ
  /-- The homotopy ends at `τ`. -/
  stage_one : stage 1 = τ
  /-- The images of the tangent vectors depend continuously on the time and the vector. -/
  continuous_total : Continuous fun p : unitInterval × TangentBundle M => (stage p.1).total p.2

end TangentialStructure

end Published3.Submanifold
