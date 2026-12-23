/-
The universal family of Euclidean odd lines over a manifold, parametrised by the parity-reversed
tangent bundle, and the closed forms of a given parity.
-/
import Canon.Supergeometry.EuclideanFieldTheory
import Canon.Manifold.DeRham
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# The mapping supermanifold `SM(ℝ^{0|1}, X) ≅ ΠTX`

The mapping supermanifold of the odd line into a manifold `X` carries the universal family
`SM(ℝ^{0|1}, X) × ℝ^{0|1} → X`, and its algebra of functions is the algebra of differential
forms on `X`, the evaluation pulling a function `f` back to `f + θ df`.

## Main definitions

* `Supermanifold.MappingSupermanifold I X`: a universal family of maps `S × ℝ^{0|1} → X`.
* `Supermanifold.UniversalOddPath I X`: a universal family, with the identification of its
  functions with the forms on `X`.
* `Supermanifold.closedFormsOfParity I X n`: the closed forms that are sums of forms whose
  degrees have the parity of `n`.
* `Supermanifold.pullbackForms g η`: the pullback of a form, given by its parts in all degrees.
* `Supermanifold.EuclideanFieldTheory.HasValue Φ η`: the form `η` is the partition function of
  the field theory `Φ`.
-/

open TopologicalSpace CategoryTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace Supermanifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (X : Type u) [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- The real vector space `Ω^*(X)` of the smooth differential forms on `X` of all degrees, a form
being given by its homogeneous parts.

See more: stolz-teichner-supersymmetric-field-theories p.9
Convention: a form is the family of its parts in all degrees; on a manifold of finite dimension only finitely many can be non-zero. -/
def allForms : Submodule ℝ (∀ q : ℕ, (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) where
  carrier := {η | ∀ q, η q ∈ Manifold.smoothForms I X q}
  zero_mem' _ := zero_mem _
  add_mem' h h' q := add_mem (h q) (h' q)
  smul_mem' c _ h q := Submodule.smul_mem _ c (h q)

/-- The real vector space `Ω^ev_cl(X)`, for `n` even, or `Ω^odd_cl(X)`, for `n` odd, of the
closed differential forms on `X` that are sums of forms of degrees of the parity of `n`.

See more: stolz-teichner-supersymmetric-field-theories p.10 -/
def closedFormsOfParity (n : ℤ) :
    Submodule ℝ (∀ q : ℕ, (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) where
  carrier := {η | η ∈ allForms I X ∧
    ∀ q, Manifold.extDeriv I (η q) = 0 ∧ (¬Even ((q : ℤ) - n) → η q = 0)}
  zero_mem' := ⟨zero_mem _, fun q =>
    ⟨map_zero (Manifold.extDerivLinear I X q), fun _ => rfl⟩⟩
  add_mem' {η η'} h h' := ⟨add_mem h.1 h'.1, fun q =>
    ⟨(Manifold.extDeriv_add (h.1 q) (h'.1 q)).trans (by rw [(h.2 q).1, (h'.2 q).1, add_zero]),
      fun hq => by rw [Pi.add_apply, (h.2 q).2 hq, (h'.2 q).2 hq, add_zero]⟩⟩
  smul_mem' c η h := ⟨Submodule.smul_mem _ c h.1, fun q =>
    ⟨(Manifold.extDeriv_smul c (η q)).trans (by rw [(h.2 q).1, smul_zero]),
      fun hq => by rw [Pi.smul_apply, (h.2 q).2 hq, smul_zero]⟩⟩

variable {I X} in
/-- The pullback of a differential form, given by its parts in all degrees, along a smooth map of
manifolds: `(g^* η)_y (v₁, …, v_q) = η_{g y} (dg v₁, …, dg v_q)`.

See more: standard textbooks -/
def pullbackForms {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*}
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace G Y] [IsManifold J ∞ Y] (g : C^∞⟮J, Y; I, X⟯)
    (η : ∀ q : ℕ, (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :
    ∀ q : ℕ, (y : Y) → TangentSpace J y [⋀^Fin q]→L[ℝ] ℝ :=
  fun q => Manifold.pullback J I g (η q)

variable {I X} in
/-- The differential form of degree zero of a smooth function. -/
def zeroForm (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) : (x : X) → TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ :=
  fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (f x)

/-- A universal family `SM(ℝ^{0|1}, X) × ℝ^{0|1} → X`: every family `S × ℝ^{0|1} → X` is its base
change along exactly one morphism of `S` to the parameter supermanifold.

See more: stolz-teichner-supersymmetric-field-theories p.9 -/
structure MappingSupermanifold where
  /-- The parameter supermanifold. -/
  base : Supermanifold.{u}
  /-- The evaluation. -/
  eval : OddPath I X base
  existsUnique_classify : ∀ {S : Supermanifold.{u}} (P : OddPath I X S),
    ∃! f : Supermanifold.Hom S base, eval.comp f = P

/-- A universal family with the identification of the functions on its parameter supermanifold
`SM(ℝ^{0|1}, X) ≅ ΠTX` with the forms `Ω^*(X)`, under which multiplication by the two parts of
the pullback `f₀ + θ f₁` of a function `f` becomes multiplication by `f` and `df ∧ ·`.

See more: stolz-teichner-supersymmetric-field-theories p.9
See more: stolz-teichner-supersymmetric-field-theories p.45
Convention: the identification is a datum of the family, not a hypothesis on `X`: every manifold without boundary has one and it is unique; the isomorphism of algebras with `Ω^*(X)` is given as a linear one with the value at `1` and the effect of multiplying by `f₀` and `f₁`, so every product of such generators goes to the wedge product of their forms. -/
structure UniversalOddPath extends MappingSupermanifold I X where
  /-- The functions as differential forms. -/
  forms : base.functions ⊤ ≃ₗ[ℝ] allForms I X
  forms_one : (forms 1).1 0 = zeroForm 1 ∧ ∀ q, (forms 1).1 (q + 1) = 0
  forms_const_mul : ∀ (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) a q x,
    (forms ((eval.onGlobal f).const * a)).1 q x = f x • (forms a).1 q x
  forms_coeff_mul : ∀ (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) a,
    (forms ((eval.onGlobal f).coeff * a)).1 0 = 0 ∧
      ∀ q, (forms ((eval.onGlobal f).coeff * a)).1 (q + 1) =
        Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (Manifold.extDeriv I (zeroForm f))
          ((forms a).1 q)

namespace UniversalOddPath

variable {I X} (U : UniversalOddPath I X)

/-- A function on the universal base that every isometry of the universal family multiplies by
the degree `n` twist: a section of the dual of the twist's line over the moduli stack of connected
closed families, as the partition function of a theory of degree `n` is.  For `n = 0` it is a
function invariant under `Iso(ℝ^{0|1})`.

See more: stolz-teichner-supersymmetric-field-theories p.9
See more: stolz-teichner-supersymmetric-field-theories p.8
See more: stolz-teichner-supersymmetric-field-theories p.55
Convention: invariance under the symmetries as twisted field theories have it, so with the degree as a parameter; degree zero is the plain invariance. -/
def IsTwistInvariant (n : ℤ) (a : U.base.functions ⊤) : Prop :=
  ∀ {S : Supermanifold.{u}} (f f' : Supermanifold.Hom S U.base)
    (h : EuclideanBordism.single (U.eval.comp f') ⟶ EuclideanBordism.single (U.eval.comp f)),
    f'.onGlobal a = EuclideanBordism.twist h n * f.onGlobal a

end UniversalOddPath

namespace EuclideanFieldTheory

variable {I X} {n : ℤ}

/-- The field theory has the differential form `η` as its value on the universal family of
connected closed `0|1`-dimensional Euclidean supermanifolds over `X`: its partition function.  All
universal families give the same form, so where there is one, every theory has exactly one value.

See more: stolz-teichner-supersymmetric-field-theories p.55
Convention: read on every universal family; one exists over each manifold in the source's sense (finite dimensional, without boundary, Hausdorff, second countable), and where none does every form is a value by default. -/
def HasValue (Φ : EuclideanFieldTheory n I X)
    (η : ∀ q : ℕ, (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) : Prop :=
  ∀ U : UniversalOddPath I X, (U.forms (Φ.value (EuclideanBordism.single U.eval))).1 = η

end EuclideanFieldTheory

end Supermanifold
