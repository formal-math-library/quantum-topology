import Canon.ClassicalLanglands.Deformation
import Mathlib.Algebra.DualNumber

/-!
# The Lie algebra of the automorphism group of a point of a stack

The infinitesimal automorphisms of the trivial deformation over the dual numbers are the kernel
of `Aut P (k[ε]) → Aut P (k)`. A scalar `a` acts on them through `ε ↦ a ε`, and their bracket is
read from commutators over the algebra `k[ε, ε']` of pairs of dual numbers.

## Main definitions

* `StatementNotions.IsInfinitesimalSMul`: the action of a scalar.
* `StatementNotions.IsInfinitesimalBracket`: the bracket.
-/

noncomputable section

universe w v u

open CategoryTheory AlgebraicGeometry ClassicalLanglands

namespace StatementNotions

variable (k : Type u) [Field k]

/-- The scheme `Spec k[ε, ε']` over `k`, where `ε` and `ε'` have square zero. -/
abbrev dualNumberPairBase : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (R := k) (S := DualNumber (DualNumber k))
    (algebraMap k (DualNumber (DualNumber k)))))

/-- The map `Spec k[ε, ε'] ⟶ Spec k[ε]` that pulls `ε` back to an element `x` of square zero. -/
def pairToDualNumbers (x : DualNumber (DualNumber k)) (hx : x * x = 0) :
    dualNumberPairBase k ⟶ squareZeroBase k k :=
  let f : DualNumber k →ₐ[k] DualNumber (DualNumber k) :=
    DualNumber.lift ⟨(Algebra.ofId k _, x), hx, fun a => (Algebra.commutes a x).symm⟩
  Over.homMk (Spec.map (CommRingCat.ofHom (R := DualNumber k)
    (S := DualNumber (DualNumber k)) f.toRingHom)) (by
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show f.toRingHom.comp (algebraMap k (DualNumber k)) =
        algebraMap k (DualNumber (DualNumber k)) from RingHom.ext f.commutes])

/-- The first parameter `ε`. -/
def firstParameter : DualNumber (DualNumber k) :=
  TrivSqZeroExt.inl DualNumber.eps

/-- The second parameter `ε'`. -/
def secondParameter : DualNumber (DualNumber k) :=
  DualNumber.eps

theorem firstParameter_mul_self : firstParameter k * firstParameter k = 0 := by
  rw [firstParameter, ← TrivSqZeroExt.inl_mul, DualNumber.eps_mul_eps, TrivSqZeroExt.inl_zero]

theorem secondParameter_mul_self : secondParameter k * secondParameter k = 0 :=
  DualNumber.eps_mul_eps

theorem parameters_mul_self :
    firstParameter k * secondParameter k * (firstParameter k * secondParameter k) = 0 := by
  calc _ = firstParameter k * firstParameter k * (secondParameter k * secondParameter k) := by ring
    _ = 0 := by rw [firstParameter_mul_self, zero_mul]

/-- The projection `Spec k[ε, ε'] ⟶ Spec k`. -/
def pairToPoint : dualNumberPairBase k ⟶ pointBase k :=
  Over.homMk (dualNumberPairBase k).hom (Category.comp_id _)

variable {k} {𝒳 : Type w} [Category.{v} 𝒳] {p : 𝒳 ⥤ Over (Spec (CommRingCat.of k))} {P : 𝒳}
  (t : TrivialDeformation (M := k) p P)

/-- `τ` is the multiple `a σ` in the Lie algebra of the automorphism group of `P`: it is the
inverse image of `σ` along the map `Spec k[ε] ⟶ Spec k[ε]` with `ε ↦ a ε`, carried to the trivial
deformation itself by the identification of both with the pullback of `P`.

Original citation: Demazure, Gabriel, Groupes algébriques.
See more: standard notion (Gille, Introduction to reductive group schemes over rings, Section 8.2, paragraph
after Lemma 8.2.5) -/
def IsInfinitesimalSMul (a : k) (σ τ : t.toDeformation.infinitesimalAut) : Prop :=
  ∃ φ : t.obj ⟶ t.obj, p.IsHomLift (squareZeroMap k (a • LinearMap.id (R := k) (M := k))) φ ∧
    φ ≫ t.retraction = t.retraction ∧ τ.1.hom ≫ φ = φ ≫ σ.1.hom

/-- `τ` is the bracket `[σ, σ']` in the Lie algebra of the automorphism group of `P`: over
`k[ε, ε']` the commutator of the inverse image of `σ` along `ε ↦ ε` and of `σ'` along `ε ↦ ε'` is
the inverse image of `τ` along `ε ↦ ε ε'`.

Original citation: Demazure, Gabriel, Groupes algébriques.
See more: standard notion (Wiese, The Lie algebra of an algebraic group, Section 3; Freed, Differential
geometry)
Convention: the commutator of `a` and `b` is `a b a⁻¹ b⁻¹`, with `a b` the composite that applies `b` first; this gives the matrix commutator for the automorphisms of a vector space. -/
def IsInfinitesimalBracket (σ σ' τ : t.toDeformation.infinitesimalAut) : Prop :=
  ∃ (D : 𝒳) (r : D ⟶ P) (φ φ' φ'' : D ⟶ t.obj) (a b c : Aut D),
    p.IsStronglyCartesian (pairToPoint k) r ∧
    p.IsHomLift (pairToDualNumbers k (firstParameter k) (firstParameter_mul_self k)) φ ∧
    p.IsHomLift (pairToDualNumbers k (secondParameter k) (secondParameter_mul_self k)) φ' ∧
    p.IsHomLift (pairToDualNumbers k (firstParameter k * secondParameter k)
      (parameters_mul_self k)) φ'' ∧
    φ ≫ t.retraction = r ∧ φ' ≫ t.retraction = r ∧ φ'' ≫ t.retraction = r ∧
    p.IsHomLift (𝟙 (dualNumberPairBase k)) a.hom ∧ a.hom ≫ φ = φ ≫ σ.1.hom ∧
    p.IsHomLift (𝟙 (dualNumberPairBase k)) b.hom ∧ b.hom ≫ φ' = φ' ≫ σ'.1.hom ∧
    p.IsHomLift (𝟙 (dualNumberPairBase k)) c.hom ∧ c.hom ≫ φ'' = φ'' ≫ τ.1.hom ∧
    a * b * a⁻¹ * b⁻¹ = c

end StatementNotions
