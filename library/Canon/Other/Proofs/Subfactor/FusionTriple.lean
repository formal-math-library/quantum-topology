import Canon.Other.Proofs.Category.Fusion.ModuleCategory
import Canon.Other.Proofs.Category.TensorPower
import Canon.Other.Proofs.Category.Unitary
import Canon.Other.Proofs.Subfactor.LambdaLattice

/-!
# The standard λ-lattice of a fusion category, a module category and an object

For an object `X` of a unitary module category `M` over a unitary category `C`, with internal
endomorphism object `A = Hom(X, X)`, the lattice of the triple has as first row the endomorphism
algebras of `X`, `A`, `A ⊙ X`, `A ⊗ A`, `(A ⊗ A) ⊙ X`, ….

## Main definitions

* `Canon.UnitaryModuleStructure C M`: compatible daggers on `C` and on `M`.
* `Canon.IsInternalEnd X A`: the object `A` of `C` is the internal `Hom(X, X)`.
* `Canon.Subfactor.StandardLambdaLattice.IsLatticeOfTriple U X A L`: `L` is a lattice of the
  triple.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction ComplexConjugate

universe v₁ u₁ u₂

namespace Canon

section

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₁} M] [MonoidalLeftAction C M]

/-- The object `A` of `C` is the internal `Hom(X, X)` of an object `X` of a module category: it
represents the functor sending `c` to the morphisms `c ⊙ X ⟶ X`.


-/
def IsInternalEnd (X : M) (A : C) : Prop :=
  Nonempty (((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy A)

end

variable (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  (M : Type u₂) [Category.{v₁} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]

/-- A unitary structure on a module category `M` over a `ℂ`-linear monoidal category `C`: a
unitary structure on `C` and an antilinear, involutive, positive dagger on `M`, with which the
action is compatible and has unitary coherences.


-/
structure UnitaryModuleStructure extends MonoidalUnitaryStructure C where
  /-- The adjoint of a morphism of `M`. -/
  moduleDagger : ∀ {m n : M}, (m ⟶ n) → (n ⟶ m)
  moduleDagger_comp : ∀ {l m n : M} (f : l ⟶ m) (g : m ⟶ n),
    moduleDagger (f ≫ g) = moduleDagger g ≫ moduleDagger f
  moduleDagger_moduleDagger : ∀ {m n : M} (f : m ⟶ n), moduleDagger (moduleDagger f) = f
  moduleDagger_add : ∀ {m n : M} (f g : m ⟶ n),
    moduleDagger (f + g) = moduleDagger f + moduleDagger g
  moduleDagger_smul : ∀ {m n : M} (z : ℂ) (f : m ⟶ n),
    moduleDagger (z • f) = conj z • moduleDagger f
  eq_zero_of_moduleDagger_comp_self : ∀ {m n : M} (f : m ⟶ n), moduleDagger f ≫ f = 0 → f = 0
  moduleDagger_actionHom : ∀ {c c' : C} {m m' : M} (f : c ⟶ c') (g : m ⟶ m'),
    moduleDagger (f ⊙ₗₘ g) = dagger f ⊙ₗₘ moduleDagger g
  moduleDagger_actionAssocIso : ∀ (c c' : C) (m : M),
    moduleDagger (αₗ c c' m).hom = (αₗ c c' m).inv
  moduleDagger_actionUnitIso : ∀ m : M, moduleDagger (λₗ[C] m).hom = (λₗ[C] m).inv

namespace Subfactor.StandardLambdaLattice

variable {C M}

/-- The map `A^⊗(n+1) ⊙ X ⟶ A^⊗n ⊙ X` that evaluates the last factor on `X` by the counit of a
representation of `c ↦ (c ⊙ X ⟶ X)` by `A`. -/
def evalLast {X : M} {A : C}
    (e : ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy A) (n : ℕ) :
    tensorPow A (n + 1) ⊙ₗ X ⟶ tensorPow A n ⊙ₗ X :=
  (tensorPowSuccIso A n).inv ⊵ₗ X ≫ (αₗ (tensorPow A n) A X).hom ≫
    tensorPow A n ⊴ₗ (e.homEquiv (𝟙 A) : A ⊙ₗ X ⟶ X)

/-- The map `A^⊗n ⟶ A^⊗(n+1)` that appends the unit `𝟙 ⟶ A`, the transpose of `𝟙 ⊙ X ≅ X`, as
a last factor. -/
def insertLast {X : M} {A : C}
    (e : ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy A) (n : ℕ) :
    tensorPow A n ⟶ tensorPow A (n + 1) :=
  (ρ_ (tensorPow A n)).inv ≫ tensorPow A n ◁ e.homEquiv.symm (λₗ[C] X).hom ≫
    (tensorPowSuccIso A n).hom

/-- The multiplication of `A = Hom(X, X)`, the transpose of evaluating twice on `X`, applied to
the first two factors of `A ⊗ A^⊗(n+1)`: the left action of `A` on `A^⊗(n+1)`. -/
def mulFirst {X : M} {A : C}
    (e : ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy A) (n : ℕ) :
    A ⊗ tensorPow A (n + 1) ⟶ tensorPow A (n + 1) :=
  (α_ A A (tensorPow A n)).inv ≫ e.homEquiv.symm ((αₗ A A X).hom ≫
    A ⊴ₗ (e.homEquiv (𝟙 A) : A ⊙ₗ X ⟶ X) ≫ e.homEquiv (𝟙 A)) ▷ tensorPow A n

/-- The standard λ-lattice `L` is the lattice of the triple through the representation `e` of
`c ↦ (c ⊙ X ⟶ X)` by `A`: isomorphisms `g`, `g'` turn its first row into the endomorphism algebras
of `A^⊗n` and `A^⊗n ⊙ X`, its second row at even places into those commuting with `A` on the left,
and its Jones projections into those onto the unit and onto the evaluation, for the algebra
structure and evaluation of `e`. They carry the rest of the lattice too: `λ` is the inverse of the
product of the squared norms of the unit and the evaluation, the expectations along the first row
are the partial traces by the evaluation and by the unit, each odd algebra is where the next even
one meets the first row, and a row two further down is `A ⊗ -` of the one two places earlier. The
trace is the categorical one: the scalar on `A^⊗0 = 𝟙`, unchanged by the partial traces. -/
def IsLatticeOfTripleVia (U : UnitaryModuleStructure C M) {X : M} {A : C}
    (e : ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy A)
    (L : StandardLambdaLattice) : Prop :=
  ∃ (g : ∀ n, L.alg 0 (2 * n) ≃ₐ[ℂ] End (tensorPow A n))
    (g' : ∀ n, L.alg 0 (2 * n + 1) ≃ₐ[ℂ] End (tensorPow A n ⊙ₗ X)),
    (∀ n x, (g n (star x) : tensorPow A n ⟶ tensorPow A n) = U.dagger (g n x)) ∧
    (∀ n x, (g' n (star x) : tensorPow A n ⊙ₗ X ⟶ tensorPow A n ⊙ₗ X) =
      U.moduleDagger (g' n x)) ∧
    (∀ (n : ℕ) (x : L.alg 0 (2 * n)),
      g' n (StarSubalgebra.inclusion (L.alg_mono _ _ _ _ le_rfl (Nat.le_succ _)) x) =
        (g n x ⊵ₗ X : tensorPow A n ⊙ₗ X ⟶ tensorPow A n ⊙ₗ X)) ∧
    (∀ (n : ℕ) (x : L.alg 0 (2 * n)),
      g (n + 1) (StarSubalgebra.inclusion
          (L.alg_mono _ _ _ _ le_rfl (Nat.mul_le_mul_left 2 (Nat.le_succ n))) x) =
        ((tensorPowSuccIso A n).inv ≫ (g n x : tensorPow A n ⟶ tensorPow A n) ▷ A ≫
          (tensorPowSuccIso A n).hom : tensorPow A (n + 1) ⟶ tensorPow A (n + 1))) ∧
    (∀ n : ℕ,
      (∀ x : L.alg 0 (2 * (n + 1)), (x : L.Alg) ∈ L.alg 1 (2 * (n + 1)) ↔
        A ◁ (g (n + 1) x : tensorPow A (n + 1) ⟶ tensorPow A (n + 1)) ≫ mulFirst e n =
          mulFirst e n ≫ (g (n + 1) x : tensorPow A (n + 1) ⟶ tensorPow A (n + 1))) ∧
      (∀ y : L.alg 0 (2 * n + 1),
        (g (n + 1) (StarSubalgebra.inclusion (L.alg_mono _ _ _ _ le_rfl (Nat.le_succ _)) y) :
            tensorPow A (n + 1) ⟶ tensorPow A (n + 1)) ⊵ₗ X ≫ evalLast e n =
          evalLast e n ≫ (g' n y : tensorPow A n ⊙ₗ X ⟶ tensorPow A n ⊙ₗ X)) ∧
      (∀ p : L.alg 0 (2 * (n + 1)), (p : L.Alg) = L.proj (2 * n) →
        insertLast e n ≫ (g (n + 1) p : tensorPow A (n + 1) ⟶ tensorPow A (n + 1)) =
          insertLast e n ∧
        ∃ f, f ≫ insertLast e n = (g (n + 1) p : tensorPow A (n + 1) ⟶ tensorPow A (n + 1))) ∧
      ∀ p : L.alg 0 (2 * (n + 1) + 1), (p : L.Alg) = L.proj (2 * n + 1) →
        (g' (n + 1) p : tensorPow A (n + 1) ⊙ₗ X ⟶ tensorPow A (n + 1) ⊙ₗ X) ≫ evalLast e n =
          evalLast e n ∧
        ∃ f, evalLast e n ≫ f =
          (g' (n + 1) p : tensorPow A (n + 1) ⊙ₗ X ⟶ tensorPow A (n + 1) ⊙ₗ X)) ∧
    (∀ n : ℕ,
      (L.lam : ℂ) • (U.moduleDagger (evalLast e n) ≫ evalLast e n ≫
          (insertLast e n ≫ U.dagger (insertLast e n)) ⊵ₗ X) = 𝟙 (tensorPow A n ⊙ₗ X) ∧
      (∀ (x : L.alg 0 (2 * (n + 1))) (y : L.alg 0 (2 * n + 1)),
        IsTraceExpectation L.tr (L.alg 0 (2 * n + 1)) x y →
        U.moduleDagger (evalLast e n) ≫
            (g (n + 1) x : tensorPow A (n + 1) ⟶ tensorPow A (n + 1)) ⊵ₗ X ≫ evalLast e n =
          U.moduleDagger (evalLast e n) ≫ evalLast e n ≫
            (g' n y : tensorPow A n ⊙ₗ X ⟶ tensorPow A n ⊙ₗ X)) ∧
      (∀ (x : L.alg 0 (2 * n + 1)) (y : L.alg 0 (2 * n)),
        IsTraceExpectation L.tr (L.alg 0 (2 * n)) x y →
        insertLast e n ≫
            (g (n + 1) (StarSubalgebra.inclusion (L.alg_mono _ _ _ _ le_rfl (Nat.le_succ _)) x) :
              tensorPow A (n + 1) ⟶ tensorPow A (n + 1)) ≫ U.dagger (insertLast e n) =
          (g n y : tensorPow A n ⟶ tensorPow A n) ≫ insertLast e n ≫
            U.dagger (insertLast e n)) ∧
      (∀ (i : ℕ) (x : L.alg 0 (2 * n + 1)),
        (x : L.Alg) ∈ L.alg i (2 * n + 1) ↔ (x : L.Alg) ∈ L.alg i (2 * (n + 1))) ∧
      ∀ (i : ℕ) (x : L.alg 0 (2 * (n + 1))), (x : L.Alg) ∈ L.alg (i + 2) (2 * (n + 1)) ↔
        ∃ y : L.alg 0 (2 * n), (y : L.Alg) ∈ L.alg i (2 * n) ∧
          (g (n + 1) x : tensorPow A (n + 1) ⟶ tensorPow A (n + 1)) =
            A ◁ (g n y : tensorPow A n ⟶ tensorPow A n)) ∧
    (∀ x : L.alg 0 (2 * 0), (g 0 x : tensorPow A 0 ⟶ tensorPow A 0) =
      L.tr x • 𝟙 (tensorPow A 0)) ∧
    ∀ n : ℕ,
      (∀ (x : L.alg 0 (2 * (n + 1))) (y : L.alg 0 (2 * n + 1)),
        U.moduleDagger (evalLast e n) ≫
            (g (n + 1) x : tensorPow A (n + 1) ⟶ tensorPow A (n + 1)) ⊵ₗ X ≫ evalLast e n =
          U.moduleDagger (evalLast e n) ≫ evalLast e n ≫
            (g' n y : tensorPow A n ⊙ₗ X ⟶ tensorPow A n ⊙ₗ X) →
        L.tr x = L.tr y) ∧
      ∀ (x : L.alg 0 (2 * n + 1)) (y : L.alg 0 (2 * n)),
        insertLast e n ≫
            (g (n + 1) (StarSubalgebra.inclusion (L.alg_mono _ _ _ _ le_rfl (Nat.le_succ _)) x) :
              tensorPow A (n + 1) ⟶ tensorPow A (n + 1)) ≫ U.dagger (insertLast e n) =
          (g n y : tensorPow A n ⟶ tensorPow A n) ≫ insertLast e n ≫
            U.dagger (insertLast e n) →
        L.tr x = L.tr y

/-- A standard λ-lattice is a lattice of the triple `(C, M, X)`, where `A` is the internal
`Hom(X, X)`, if its first row consists of the endomorphism algebras of the alternating products
`A^⊗n` and `A^⊗n ⊙ X`, the involution being the dagger, the inclusion of the `2n`-th algebra
in the next the action on `X`, that of the `2n`-th in the `(2n+2)`-th tensoring with `A`, and that
of the `(2n+1)`-th in the next the functor `Hom(X, -)` applied to an endomorphism: composed with
the evaluation of the last factor on `X` it is that endomorphism after the evaluation. The Jones
projections are the projections onto `A^⊗n ⊗ 𝟙` in `A^⊗(n+1)`, through the unit of `A`, and onto
`A^⊗n ⊙ X` in `A^⊗(n+1) ⊙ X`, through the evaluation. In the second row the `(2n+2)`-nd algebra
consists of the endomorphisms of `A^⊗(n+1)` that commute with the left action of `A`; the odd
algebras of the lower rows are those of the first row lying in the next even one, and the
`(2n+2)`-nd of the `(i+2)`-nd row is `A ⊗ -` of the `2n`-th of the `i`-th, rows counted from `0`.
The trace is the categorical one: the scalar on `End 𝟙`, unchanged by the normalised partial
traces by the evaluation and by the unit, which are its conditional expectations; and `λ` is
fixed by the adjoints of these two.


-/
def IsLatticeOfTriple (U : UnitaryModuleStructure C M) (X : M) (A : C)
    (L : StandardLambdaLattice) : Prop :=
  ∃ e : ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy A, L.IsLatticeOfTripleVia U e

end Subfactor.StandardLambdaLattice

end Canon
