import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Finsupp.SMul
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Algebraic structures, powers of the augmentation ideal and expansions

The general framework of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects
II*, Section 2: algebraic structures with objects of several kinds and operations between
them (Section 2.1), the filtration of the formal linear combinations of objects by the powers
of the augmentation ideal (Section 2.2), and expansions and homomorphic expansions with
values in the associated graded structure `I^m / I^(m+1)` or in a candidate for it
(Section 2.3).
-/

universe u w x y

/-- The signature of an algebraic structure: the kinds of objects, the symbols for the
operations, and for every operation symbol the list of the kinds of its inputs and the kind
of its output, in this order. An operation symbol with no inputs stands for a constant. -/
def AlgSignature : Type (u + 1) :=
  Σ (Kind : Type u) (Op : Type u), (Op → List Kind) × (Op → Kind)

namespace AlgSignature

/-- The signature with the given kinds, operation symbols, kinds of the inputs and kinds of
the outputs of the operations. -/
def mk (Kind Op : Type u) (dom : Op → List Kind) (cod : Op → Kind) : AlgSignature.{u} :=
  ⟨Kind, Op, dom, cod⟩

/-- The kinds of objects. -/
def Kind (S : AlgSignature.{u}) : Type u :=
  S.1

/-- The symbols for the operations. -/
def Op (S : AlgSignature.{u}) : Type u :=
  S.2.1

/-- The kinds of the inputs of an operation, in order. -/
def dom (S : AlgSignature.{u}) : S.Op → List S.Kind :=
  S.2.2.1

/-- The kind of the output of an operation. -/
def cod (S : AlgSignature.{u}) : S.Op → S.Kind :=
  S.2.2.2

end AlgSignature

/-- An **algebraic structure**: a set of objects for every kind and, for every operation
symbol of its signature `S`, a map from the product of the sets of objects of its input kinds
to the set of objects of its output kind. No axioms are imposed.

See more: bar-natan-dancso-w-knotted-ii p.8
Convention: the kinds of objects and the shapes of the operations are given first, as the signature S, which stands for the structure multicategory of the source's footnote, so that two structures with the same kinds and operations can be compared. -/
structure AlgStructure (S : AlgSignature.{u}) where
  /-- The objects of each kind. -/
  Obj : S.Kind → Type w
  /-- The operations. -/
  op : ∀ β : S.Op, (∀ i : Fin (S.dom β).length, Obj ((S.dom β).get i)) → Obj (S.cod β)

namespace AlgStructure

variable {S : AlgSignature.{u}}

/-- A family of maps between the objects of two algebraic structures with the same
signature, one map for each kind, is a **morphism** when it commutes with every operation.

See more: bar-natan-dancso-w-knotted-ii p.8
See more: bar-natan-dancso-w-knotted-ii p.10 -/
def IsHom (O : AlgStructure.{u, w} S) (O' : AlgStructure.{u, x} S)
    (Z : ∀ α, O.Obj α → O'.Obj α) : Prop :=
  ∀ (β : S.Op) (a : ∀ i : Fin (S.dom β).length, O.Obj ((S.dom β).get i)),
    Z (S.cod β) (O.op β a) = O'.op β (fun i => Z ((S.dom β).get i) (a i))

variable (O : AlgStructure.{u, w} S) (k : Type x) [CommRing k]

/-- The extension of an operation to formal linear combinations of objects, linear in each
input: a family of combinations is sent to the sum, over all choices of one object from each
of them, of the value of the operation with the product of the coefficients. -/
noncomputable def opLin (β : S.Op)
    (f : ∀ i : Fin (S.dom β).length, O.Obj ((S.dom β).get i) →₀ k) : O.Obj (S.cod β) →₀ k :=
  ∑ a ∈ Fintype.piFinset (fun i => (f i).support),
    (∏ i, f i (a i)) • Finsupp.single (O.op β a) 1

/-- The **powers of the augmentation ideal**: `AugPow O k m α f` says that the formal linear
combination `f` of objects of kind `α`, with coefficients in `k`, lies in the `m`-th power
`I^m` of the augmentation ideal. The augmentation ideal `I` consists of the combinations
whose coefficients add up to zero, and `I^m` is spanned by the outputs of compositions of the
operations, extended linearly in each input, that have at least `m` inputs in `I`.

See more: bar-natan-dancso-w-knotted-ii p.9
Convention: the m-th power is the linear span of the outputs of the expressions with at least m inputs in the augmentation ideal, so that the quotients of consecutive powers are modules. -/
inductive AugPow : ℕ → ∀ α : S.Kind, (O.Obj α →₀ k) → Prop
  | zero (m : ℕ) (α : S.Kind) : AugPow m α 0
  | all (α : S.Kind) (f : O.Obj α →₀ k) : AugPow 0 α f
  | aug (α : S.Kind) (f : O.Obj α →₀ k) (h : (f.sum fun _ c => c) = 0) : AugPow 1 α f
  | op (β : S.Op) (m : Fin (S.dom β).length → ℕ)
      (f : ∀ i : Fin (S.dom β).length, O.Obj ((S.dom β).get i) →₀ k)
      (h : ∀ i, AugPow (m i) ((S.dom β).get i) (f i)) :
      AugPow (∑ i, m i) (S.cod β) (O.opLin k β f)
  | add (m : ℕ) (α : S.Kind) (f g : O.Obj α →₀ k) (hf : AugPow m α f) (hg : AugPow m α g) :
      AugPow m α (f + g)
  | smul (m : ℕ) (α : S.Kind) (c : k) (f : O.Obj α →₀ k) (hf : AugPow m α f) :
      AugPow m α (c • f)
  | anti (m : ℕ) (α : S.Kind) (f : O.Obj α →₀ k) (hf : AugPow (m + 1) α f) : AugPow m α f

/-- The `m`-th power of the augmentation ideal in kind `α`, as a submodule of the formal
linear combinations of objects. -/
def augSubmodule (m : ℕ) (α : S.Kind) : Submodule k (O.Obj α →₀ k) where
  carrier := {f | AugPow O k m α f}
  add_mem' hf hg := AugPow.add _ _ _ _ hf hg
  zero_mem' := AugPow.zero m α
  smul_mem' c _ hf := AugPow.smul _ _ c _ hf

set_option maxSynthPendingDepth 5 in
/-- The **degree `m` piece of the associated graded structure** in kind `α`: the quotient
`I^m / I^(m+1)` of two consecutive powers of the augmentation ideal.

See more: bar-natan-dancso-w-knotted-ii p.9
Convention: coefficients are taken in any commutative ring k; each kind and each degree gives a module. -/
def GradPiece (m : ℕ) (α : S.Kind) : Type (max w x) :=
  O.augSubmodule k m α ⧸
    (O.augSubmodule k (m + 1) α).comap (O.augSubmodule k m α).subtype

set_option maxSynthPendingDepth 5 in
/-- The additive group of the degree `m` piece of the associated graded structure. -/
noncomputable instance GradPiece.addCommGroup (m : ℕ) (α : S.Kind) :
    AddCommGroup (O.GradPiece k m α) :=
  Submodule.Quotient.addCommGroup _

set_option maxSynthPendingDepth 5 in
/-- The module structure of the degree `m` piece of the associated graded structure. -/
noncomputable instance GradPiece.module (m : ℕ) (α : S.Kind) : Module k (O.GradPiece k m α) :=
  Submodule.Quotient.module _

set_option maxSynthPendingDepth 5 in
/-- The projection of `I^m` onto the degree `m` piece of the associated graded structure. -/
noncomputable def gradMk (m : ℕ) (α : S.Kind) :
    O.augSubmodule k m α →ₗ[k] O.GradPiece k m α where
  toFun := Submodule.Quotient.mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {A : ℕ → S.Kind → Type y} [∀ m α, AddCommGroup (A m α)] [∀ m α, Module k (A m α)]

/-- The linear extension of a family of maps `Z` from the objects of each kind `α` to the
sequences of elements of the modules `A m α`: the part of degree `m` of the value on a formal
linear combination of objects. -/
noncomputable def extend (Z : ∀ α, O.Obj α → ∀ m, A m α) (α : S.Kind) (f : O.Obj α →₀ k)
    (m : ℕ) : A m α :=
  f.sum fun a c => c • Z α a m

/-- An **expansion** of an algebraic structure: a kind preserving map `Z` from its objects to
its associated graded structure, given by the part `Z α a m` of each degree, such that the
linear extension of `Z` kills, on `I^m`, all degrees below `m` and is, in degree `m`, the
projection of `I^m` onto `I^m / I^(m+1)`. The first condition says that `Z` respects the
filtrations and the second that it has the universality property.

See more: bar-natan-dancso-w-knotted-ii p.10
Convention: values lie in the degree completion of grad O, one part in every degree, as the series Q[[c]] and e^c of the source's own example require, although its formula (1) writes a direct sum. -/
def IsExpansion (Z : ∀ α, O.Obj α → ∀ m, O.GradPiece k m α) : Prop :=
  ∀ m α (f : O.augSubmodule k m α),
    (∀ j < m, O.extend k Z α f j = 0) ∧ O.extend k Z α f m = O.gradMk k m α f

/-- An **`A`-expansion**, for graded modules `A` with linear maps `π` to the associated graded
structure: the maps `π` are surjective, so that `A` is a candidate for the associated graded
structure, and `Z` respects the filtrations and satisfies `gr Z ∘ π = id`: whenever the class
of `f ∈ I^m` is the image of `a` under `π`, the part of degree `m` of the value of `Z` on `f`
is `a`.

See more: bar-natan-dancso-w-knotted-ii p.11
Convention: an element of A is the sequence of its parts by degree; the operations of A do not enter, since the definition of an A-expansion uses of π only that it is linear, graded and surjective. -/
def IsAExpansion (π : ∀ m α, A m α →ₗ[k] O.GradPiece k m α)
    (Z : ∀ α, O.Obj α → ∀ m, A m α) : Prop :=
  (∀ m α, Function.Surjective (π m α)) ∧
    ∀ m α (f : O.augSubmodule k m α), (∀ j < m, O.extend k Z α f j = 0) ∧
      ∀ a, π m α a = O.gradMk k m α f → O.extend k Z α f m = a

end AlgStructure
