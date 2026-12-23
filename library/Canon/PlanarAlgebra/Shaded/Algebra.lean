/-
Shaded planar star algebras, after V. F. R. Jones.
-/
import Canon.PlanarAlgebra.Shaded.Tangle
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Shaded planar ∗-algebras

A shaded planar ∗-algebra has a complex vector space for every colour, a multilinear map for
every shaded planar tangle, depending on it only up to isotopy and compatible with gluing, and a
conjugate-linear involution which is compatible with mirror images of tangles.

## Main definitions

* `ShadedPlanar.Operations`: the data of an action of tangles and of an involution.
* `ShadedPlanar.IsPlanarAlgebra`, `ShadedPlanar.IsPlanarStarAlgebra`: the axioms.
* `ShadedPlanar.HasLoopValue`: the value of contractible closed strings.
* `ShadedPlanar.IsStarHom`: homomorphisms of planar ∗-algebras.
-/

open scoped ComplexConjugate

namespace ShadedPlanar

universe u v

/-- Auxiliary data: an operation on a family of spaces for every tangle, and a map of every space
to itself which is to be the involution.

See more: standard textbooks
Convention: auxiliary data with no laws; a shaded planar (∗-)algebra is such data with the laws `IsPlanarAlgebra` (`IsPlanarStarAlgebra`). -/
structure Operations (P : Colour → Type u) where
  /-- The operation of a tangle on elements for its input discs. -/
  act : ∀ {ι : Type} {X : ι → Colour} {Y : Colour}, Picture X Y → (∀ i, P (X i)) → P Y
  /-- The involution of every space. -/
  star : ∀ {c : Colour}, P c → P c

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]

/-- A shaded planar algebra in the general sense: every tangle acts by a multilinear map, which
only depends on its isotopy class, renaming the input discs renames the arguments, gluing of
tangles is composition of maps, and identity tangles act as identities. The spaces without marked
points may have any dimension; those of a subfactor planar algebra (`IsSubfactor`) are lines.

See more: jones-planar-algebras-i p.4
See more: jones-morrison-snyder-index-5 p.12
Convention: the ground field is the complex numbers; tangles act on families indexed by the names of their input discs; the operations of tangles are given on standard forms and asked to be invariant under isotopy. -/
structure IsPlanarAlgebra (O : Operations P) : Prop where
  multilinear : ∀ {ι : Type} {X : ι → Colour} {Y : Colour} (T : Picture X Y),
    ∃ f : MultilinearMap ℂ (fun i => P (X i)) (P Y), ∀ x, f x = O.act T x
  isotopic : ∀ {ι : Type} {X : ι → Colour} {Y : Colour} {T T' : Picture X Y},
    Isotopic T T' → ∀ x, O.act T x = O.act T' x
  act_one : ∀ {c : Colour} (x : Unit → P c), O.act (Picture.one c) x = x ()
  act_relabel : ∀ {ι κ : Type} {X : κ → Colour} {Y : Colour} (T : Picture X Y) (e : ι ≃ κ)
    (x : ∀ i, P (X i)), O.act (T.relabel e) (fun i => x (e i)) = O.act T x
  act_glue : ∀ {J : Type} {I : J → Type} {X : ∀ j, I j → Colour} {Y : J → Colour} {Z : Colour}
    (T : Picture Y Z) (S : ∀ j, Picture (X j) (Y j)) (x : ∀ q : Σ j, I j, P (X q.1 q.2)),
    O.act (T.glue S) x = O.act T fun j => O.act (S j) fun i => x ⟨j, i⟩

/-- A shaded planar ∗-algebra: a shaded planar algebra with a conjugate-linear involution on
every space such that the mirror image of a tangle, fed with the adjoints of some elements, gives
the adjoint of what the tangle gives on the elements.

See more: jones-morrison-snyder-index-5 p.12
See more: jones-penneys-embedding-theorem-finite p.21 -/
structure IsPlanarStarAlgebra (O : Operations P) : Prop extends IsPlanarAlgebra O where
  star_star : ∀ {c : Colour} (x : P c), O.star (O.star x) = x
  star_add : ∀ {c : Colour} (x y : P c), O.star (x + y) = O.star x + O.star y
  star_smul : ∀ {c : Colour} (a : ℂ) (x : P c), O.star (a • x) = conj a • O.star x
  act_mirror : ∀ {ι : Type} {X : ι → Colour} {Y : Colour} (T : Picture X Y) (x : ∀ i, P (X i)),
    O.act T.mirror (fun i => O.star (x i)) = O.star (O.act T x)

/-- The loop value is `δ`: a contractible closed string, in a region of either shading, may be
removed from any tangle at the cost of the factor `δ`.

See more: jones-morrison-snyder-index-5 p.14
Convention: a contractible closed string is drawn as a minimum directly followed by the maximum on the same two strands; every contractible one is isotopic to this form once those inside it are removed. -/
def HasLoopValue (O : Operations P) (δ : ℂ) : Prop :=
  ∀ {ι : Type} {X : ι → Colour} {Y : Colour} (T T' : Picture X Y) (u v : List (Slice ι)) (p : ℕ),
    T'.word = u ++ [Slice.min p, Slice.max p] ++ v → T.word = u ++ v →
      ∀ x, O.act T' x = δ • O.act T x

variable {Q : Colour → Type v} [∀ c, AddCommGroup (Q c)] [∀ c, Module ℂ (Q c)]

/-- A homomorphism of planar ∗-algebras: linear maps which commute with the operation of every
tangle and with the involutions.

See more: jones-penneys-embedding-theorem-finite p.2
Convention: stated for the raw operations; for shaded planar ∗-algebras it is the usual notion. -/
def IsStarHom (O : Operations P) (O' : Operations Q) (Φ : ∀ c, P c →ₗ[ℂ] Q c) : Prop :=
  (∀ {ι : Type} {X : ι → Colour} {Y : Colour} (T : Picture X Y) (x : ∀ i, P (X i)),
      Φ Y (O.act T x) = O'.act T fun i => Φ (X i) (x i)) ∧
    ∀ {c : Colour} (x : P c), Φ c (O.star x) = O'.star (Φ c x)

end ShadedPlanar
