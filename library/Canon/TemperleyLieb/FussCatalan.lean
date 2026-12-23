/-
The Fuss–Catalan algebras: Temperley–Lieb diagrams whose strings carry `k` colours, the points
of an edge being coloured in the pattern `1 2 … k k … 2 1 1 2 …`, with one loop value for each
colour.
-/
import Canon.TemperleyLieb.ColouredDiagram
import Canon.Lemmas.TemperleyLieb.ColouredAlgebra
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

namespace TemperleyLiebB

open CategoryTheory

universe u

/-- The colour of the place `t` of an edge in the Fuss–Catalan colouring with `k` colours,
places and colours being counted from `0`. The places are taken from the left in blocks of `k`;
in the blocks `0`, `2`, `4`, … the colours run upwards, `0, 1, …, k - 1`, and in the blocks `1`,
`3`, `5`, … they run downwards, `k - 1, …, 1, 0`. -/
def FussCatalan.colour (k : ℕ) [NeZero k] (t : ℕ) : Fin k :=
  if Even (t / k) then Fin.ofNat k t else (Fin.ofNat k t).rev

/-- The Fuss–Catalan category over a commutative ring `K` with a loop value `a i` for each of
`k` colours. Its objects are the natural numbers; a morphism from `m` to `n` is a formal
`K`-linear combination of the diagrams with `m` points on the bottom and `n` points on the top
in which every string joins two points of one colour of the Fuss–Catalan colouring; the
identity of `n` is the diagram of `n` vertical strands; composition stacks diagrams and replaces
each closed loop of colour `i` by `a i`. -/
noncomputable def FussCatalanCat (K : Type u) [CommRing K] {k : ℕ} [NeZero k] (a : Fin k → K) :
    Cat.{u, 0} :=
  @Cat.of ℕ
    { Hom := fun m n => ColouredDiagram (FussCatalan.colour k) m n →₀ K
      id := fun n => Finsupp.single (ColouredDiagram.id (FussCatalan.colour k) n) 1
      comp := fun f g => colouredCompose (FussCatalan.colour k) a f g
      id_comp := colouredCompose_id_left (FussCatalan.colour k) a
      comp_id := colouredCompose_id_right (FussCatalan.colour k) a
      assoc := colouredCompose_assoc (FussCatalan.colour k) a }

/-- The natural number `n` as an object of the Fuss–Catalan category. -/
def FussCatalanCat.obj (K : Type u) [CommRing K] {k : ℕ} [NeZero k] (a : Fin k → K) (n : ℕ) :
    FussCatalanCat K a :=
  n

variable {K : Type u} [CommRing K] {k : ℕ} [NeZero k] {a : Fin k → K}

noncomputable instance : Preadditive (FussCatalanCat K a) where
  homGroup m n :=
    (Finsupp.instAddCommGroup : AddCommGroup (ColouredDiagram (FussCatalan.colour k) m n →₀ K))
  add_comp := fun m n p (f f' : ColouredDiagram (FussCatalan.colour k) m n →₀ K)
      (g : ColouredDiagram (FussCatalan.colour k) n p →₀ K) =>
    LinearMap.map_add₂ (colouredCompose _ _) f f' g
  comp_add := fun m n p (f : ColouredDiagram (FussCatalan.colour k) m n →₀ K)
      (g g' : ColouredDiagram (FussCatalan.colour k) n p →₀ K) =>
    map_add (colouredCompose _ _ f) g g'

noncomputable instance : Linear K (FussCatalanCat K a) where
  homModule m n := (Finsupp.module (ColouredDiagram (FussCatalan.colour k) m n) K :
    Module K (ColouredDiagram (FussCatalan.colour k) m n →₀ K))
  smul_comp := fun m n p (r : K) (f : ColouredDiagram (FussCatalan.colour k) m n →₀ K)
      (g : ColouredDiagram (FussCatalan.colour k) n p →₀ K) =>
    LinearMap.map_smul₂ (colouredCompose _ _) r f g
  comp_smul := fun m n p (f : ColouredDiagram (FussCatalan.colour k) m n →₀ K) (r : K)
      (g : ColouredDiagram (FussCatalan.colour k) n p →₀ K) =>
    map_smul (colouredCompose _ _ f) r g

/-- The Fuss–Catalan algebra `FC(n, a₁, …, a_k)` over a commutative ring `K`. Its elements are
the formal `K`-linear combinations of the admissible diagrams: the Temperley–Lieb diagrams with
`n * k` points on the bottom and `n * k` points on the top, without closed loops, in which every
string joins two points of one colour, the points of each edge being coloured from the left by
the `k` colours in the pattern `1, 2, …, k, k, …, 2, 1, 1, 2, …`. A string has the colour of its
two ends. The product stacks diagrams; each closed loop that appears is made of strings of one
colour `i` and is removed for a factor `a i`. The unit is the diagram of `n * k` vertical
strands.

See more: jones-planar-algebras-i p.30
Convention: colours and places count from `0`: place `t` has colour `t % k` if `t / k` is even, else `k - 1 - t % k`; `a i` is the source's `a_{i+1}`. `x * y` has `x` on top. Any commutative ring `K`, any `a` (also `0`), any `n` (also `0`); the source has a field, nonzero `a_i`, `n ≥ 1`. -/
noncomputable def FussCatalan (K : Type u) [CommRing K] {k : ℕ} [NeZero k] (a : Fin k → K)
    (n : ℕ) : AlgCat.{u} K :=
  AlgCat.of K (End (FussCatalanCat.obj K a (n * k)))

namespace FussCatalan

variable (K) (a)

/-- The basis of the Fuss–Catalan algebra given by the admissible diagrams. -/
noncomputable def basis (n : ℕ) :
    Module.Basis (ColouredDiagram (FussCatalan.colour k) (n * k) (n * k)) K (FussCatalan K a n) :=
  Finsupp.basisSingleOne

end FussCatalan

end TemperleyLiebB
