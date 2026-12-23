import Canon.CategoryTheory.Monoidal.Semisimplification
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.Data.Matrix.Mul
import Mathlib.RepresentationTheory.Rep.Basic

universe u

namespace CategoryTheory
namespace PartitionDiagram
variable {n m l : ℕ}

/-- The identity diagram `[n] → [n]`: blocks `{i, i'}`.
See more: SW, Confluence theory for graphs, §8.1, unnumbered.
Catalogue: qt-def-partition-category. -/
@[instance_reducible]
def identity (n : ℕ) : PartitionDiagram n n := Setoid.ker (Sum.elim id id)

/-- Juxtaposition `p ⊗ q : [n₁ + n₂] → [m₁ + m₂]` (`q` shifted by `n₁`, `m₁`; blocks kept apart).
See more: SW, Confluence theory for graphs, §8.1, unnumbered.
Catalogue: qt-def-partition-category. -/
@[instance_reducible]
def tensor {n₁ m₁ n₂ m₂ : ℕ} (p : PartitionDiagram n₁ m₁) (q : PartitionDiagram n₂ m₂) :
    PartitionDiagram (n₁ + n₂) (m₁ + m₂) :=
  Setoid.ker fun x => Sum.map (_root_.Quotient.mk p) (_root_.Quotient.mk q)
    (Equiv.sumSumSumComm _ _ _ _ (Sum.map finSumFinEquiv.symm finSumFinEquiv.symm x))

/-- The symmetry `[n + m] → [m + n]`: input `i < n` to output `m + i`, input `n + j` to output `j`.
See more: EGNO, Tensor categories, §9.12.1, unnumbered.
Catalogue: qt-def-deligne-category-of-the-symmetric-group. -/
@[instance_reducible]
def braid (n m : ℕ) : PartitionDiagram (n + m) (m + n) :=
  Setoid.ker (Sum.elim finSumFinEquiv.symm fun j => (finSumFinEquiv.symm j).swap)

/-- `f : [n] → [m]` then `g : [m] → [l]`: the bilinear extension of `(p, q) ↦ w p q • p.comp q`.
See more: SW, Confluence theory for graphs, §8.1, unnumbered.
Catalogue: qt-def-partition-category. -/
noncomputable def linComp {R : Type*} [CommRing R]
    (w : PartitionDiagram n m → PartitionDiagram m l → R)
    (f : PartitionDiagram n m →₀ R) (g : PartitionDiagram m l →₀ R) : PartitionDiagram n l →₀ R :=
  f.sum fun p a => g.sum fun q b => Finsupp.single (p.comp q) (w p q * a * b)

/-- `b₁` of the graph gluing `p` to `q` along `[m]`: `m + #blocks(stack) − #blocks p − #blocks q`.
See more: SW, Confluence theory for graphs, §8.1, unnumbered, and Lemma 8.4.
Catalogue: qt-def-partition-category. -/
noncomputable def cycleRank (p : PartitionDiagram n m) (q : PartitionDiagram m l) : ℤ :=
  m + Nat.card (_root_.Quotient (p.stack q)) - Nat.card (_root_.Quotient p) -
    Nat.card (_root_.Quotient q)

/-- Boundary position in `[0,1]²`, counterclockwise: inputs left to right, outputs right to left.
See more: SW, Confluence theory for graphs, §8.1, unnumbered.
Catalogue: qt-def-planar-partition-category. -/
def boundaryPos : Fin n ⊕ Fin m → ℕ := Sum.elim (fun i => (i : ℕ)) fun j => n + (m - 1 - j)

/-- `p` is noncrossing: `a < b < c < d` on the boundary with `a ∼ c`, `b ∼ d` forces `a ∼ b`.
See more: SW, Confluence theory for graphs, §8.1, unnumbered, and Theorem 8.3(2).
Catalogue: qt-def-planar-partition-category. -/
def IsNoncrossing (p : PartitionDiagram n m) : Prop :=
  ∀ a b c d : Fin n ⊕ Fin m, boundaryPos a < boundaryPos b → boundaryPos b < boundaryPos c →
    boundaryPos c < boundaryPos d → p a c → p b d → p a b

/-- `P` refines `P'` (`P'` is a union of blocks of `P`): EGNO's `P ≥ P'`, Mathlib's `P ≤ P'`.
See more: EGNO, Tensor categories, §9.12.1, unnumbered.
Catalogue: qt-def-set-partition-basis-of-hom-v-m-v-k-the-ep-elements. -/
def IsRefinementOf (P P' : PartitionDiagram m n) : Prop := P ≤ P'

open Classical in
/-- `e_P : V^{⊗m} → V^{⊗n}` (`V = k^X`) as a matrix: `1` at `(y, x)` iff `(x, y)` is constant on
the blocks of `P`.
See more: EGNO, Tensor categories, §9.12.1, unnumbered.
Catalogue: qt-def-set-partition-basis-of-hom-v-m-v-k-the-ep-elements. -/
noncomputable def toMatrix (k : Type*) [Zero k] [One k] (X : Type*) (P : PartitionDiagram m n) :
    Matrix (Fin n → X) (Fin m → X) k :=
  Matrix.of fun y x => if ∀ a b, P a b → Sum.elim x y a = Sum.elim x y b then 1 else 0
end PartitionDiagram

/-- Objects `[n]` of the `R`-linear category of partition diagrams with composite weights `w`.
See more: SW, Confluence theory for graphs, §8.1, unnumbered.
Catalogue: qt-def-partition-category. -/
structure WeightedPartitionCategory (R : Type u) [CommRing R]
    (w : ∀ n m l : ℕ, PartitionDiagram n m → PartitionDiagram m l → R) where
  /-- The number of points. -/
  n : ℕ

namespace WeightedPartitionCategory
variable {R : Type u} [CommRing R]
  {w : ∀ n m l : ℕ, PartitionDiagram n m → PartitionDiagram m l → R}

/-- `Hom([n], [m])` is free on `PartitionDiagram n m`; composition is `linComp`.
See more: SW, Confluence theory for graphs, §8.1, unnumbered.
Catalogue: qt-def-partition-category. -/
noncomputable instance : CategoryStruct.{u} (WeightedPartitionCategory R w) where
  Hom X Y := PartitionDiagram X.n Y.n →₀ R
  id X := Finsupp.single (PartitionDiagram.identity X.n) 1
  comp f g := PartitionDiagram.linComp (w _ _ _) f g

/-- The hom groups: `R`-linear combinations of diagrams.
See more: SW, Confluence theory for graphs, §8.1, unnumbered.
Catalogue: qt-def-partition-category. -/
noncomputable instance (X Y : WeightedPartitionCategory R w) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (PartitionDiagram X.n Y.n →₀ R))

/-- The hom modules: `R`-linear combinations of diagrams.
See more: SW, Confluence theory for graphs, §8.1, unnumbered.
Catalogue: qt-def-partition-category. -/
noncomputable instance (X Y : WeightedPartitionCategory R w) : Module R (X ⟶ Y) :=
  inferInstanceAs (Module R (PartitionDiagram X.n Y.n →₀ R))

/-- The tensor product of morphisms: juxtaposition (objects add, unit `[0]`).
See more: SW, Confluence theory for graphs, §8.1, unnumbered.
Catalogue: qt-def-partition-category. -/
noncomputable def tensorHom {X₁ Y₁ X₂ Y₂ : WeightedPartitionCategory R w} (f : X₁ ⟶ Y₁)
    (g : X₂ ⟶ Y₂) : (⟨X₁.n + X₂.n⟩ : WeightedPartitionCategory R w) ⟶ ⟨Y₁.n + Y₂.n⟩ :=
  f.sum fun p a => g.sum fun q b => Finsupp.single (p.tensor q) (a * b)

/-- The symmetric braiding `[n] ⊗ [m] ⟶ [m] ⊗ [n]`.
See more: EGNO, Tensor categories, §9.12.1, unnumbered.
Catalogue: qt-def-deligne-category-of-the-symmetric-group. -/
noncomputable def braiding (X Y : WeightedPartitionCategory R w) :
    (⟨X.n + Y.n⟩ : WeightedPartitionCategory R w) ⟶ ⟨Y.n + X.n⟩ :=
  Finsupp.single (PartitionDiagram.braid X.n Y.n) 1

/-- Composition is `linComp` with weight `w`.
See more: SW, Confluence theory for graphs, §8.1, unnumbered.
Catalogue: qt-def-partition-category. -/
@[simp] lemma comp_def {X Y Z : WeightedPartitionCategory R w} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = PartitionDiagram.linComp (w _ _ _) f g := rfl
/-- The identity is the identity diagram.
See more: SW, Confluence theory for graphs, §8.1, unnumbered.
Catalogue: qt-def-partition-category. -/
@[simp] lemma id_def (X : WeightedPartitionCategory R w) :
    𝟙 X = Finsupp.single (PartitionDiagram.identity X.n) 1 := rfl
end WeightedPartitionCategory

/-- The symmetric partition category over `R`, `δ` invertible: a composite carries `δ ^ b₁`.
See more: SW, Confluence theory for graphs, §8.1, unnumbered.
Catalogue: qt-def-partition-category. -/
abbrev PartitionCategory (R : Type u) [CommRing R] (δ : Rˣ) : Type :=
  WeightedPartitionCategory R fun _ _ _ p q => ((δ ^ p.cycleRank q : Rˣ) : R)

/-- `Mor^p([n], [m])`: the span of the noncrossing diagrams (the planar graphs in the square).
See more: SW, Confluence theory for graphs, §8.1, unnumbered.
Catalogue: qt-def-planar-partition-category. -/
def PartitionCategory.planarHom (R : Type u) [CommRing R] (n m : ℕ) :
    Submodule R (PartitionDiagram n m →₀ R) :=
  Finsupp.supported R R {p | p.IsNoncrossing}

/-- Pre-Karoubian `Rep(S_t)`: `Hom([m], [k])` free on the `e_P`, `e_Q ∘ e_P = t^{N} e_{Q*P}`.
See more: EGNO, Tensor categories, §9.12.1, unnumbered.
Catalogue: qt-def-deligne-category-of-the-symmetric-group. -/
abbrev DeligneCategory.Pre (k : Type u) [CommRing k] (t : k) : Type :=
  WeightedPartitionCategory k fun _ _ _ p q => t ^ p.loops q

/-- The partition algebra `P_{m,t} = End_{Rep(S_t)}([m])`: Mathlib's `End`, `f * g = g ≫ f`.
See more: EGNO, Tensor categories, Remark 9.12.3.
See more: SW, Confluence theory for graphs, §8.1, unnumbered, prose.
Catalogue: qt-def-partition-algebra. -/
abbrev PartitionAlgebra (k : Type u) [CommRing k] (t : k) (m : ℕ) : Type u :=
  End (⟨m⟩ : DeligneCategory.Pre k t)

variable (k : Type u) [Field k] (X : Type u)
/-- The permutation representation `V = k[X]` of `S_X` (EGNO's `Fun(X, k)`, `X = {1, …, n}`).
See more: EGNO, Tensor categories, §9.12.1, unnumbered.
Catalogue: qt-con-karoubian-envelope-reformulation-of-rep-sn. -/
noncomputable abbrev permRep : Rep.{u} k (Equiv.Perm X) := Rep.ofMulAction k (Equiv.Perm X) X

/-- `C_n`: objects `m ∈ ℕ` standing for `V^{⊗m}`, with the `S_X`-maps as morphisms.
See more: EGNO, Tensor categories, §9.12.1, unnumbered.
Catalogue: qt-con-karoubian-envelope-reformulation-of-rep-sn. -/
abbrev PermTensorCategory := InducedCategory (Rep.{u} k (Equiv.Perm X)) (tensorPow (permRep k X))

/-- `Rep(S_n)`: the Karoubi envelope of the additive (matrix) envelope `Mat_` of the category
`C_n` (here `PermTensorCategory k X`).
EGNO's Chapter 9 works over an algebraically closed field of characteristic 0; here `k` is any
field and `X` any type, with no characteristic or finiteness hypothesis. That this recovers the
usual representation category of `S_X` is an informal consequence, not formalised here: it needs
`Fintype X` and `char k = 0` or `char k > |X|`, and it fails for `k = ZMod 3`, `X = Fin 3`.
See more: EGNO, Tensor categories, §9.12.1, unnumbered.
Catalogue: qt-con-karoubian-envelope-reformulation-of-rep-sn. -/
abbrev RepSymmetricGroup := Idempotents.Karoubi (Mat_ (PermTensorCategory k X))

end CategoryTheory
