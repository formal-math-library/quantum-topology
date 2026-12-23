/-
The associativity isomorphism of the action of annuli on a marked disc.
-/
import Canon.Published5.IsotopyIsomorphism

/-!
# The action of annuli on a marked disc

An annulus put around a marked disc gives a marked disc, and an annulus put around an annulus gives
an annulus.  A functor on marked surfaces makes of this an action of the category of the annulus on
that of the marked disc.  Two annuli can be put in each other first, or around the disc one after
the other; the results are isotopic, and the isotopy is the associativity of the action.

## Main definitions

* `Published5.annulus`: the annulus.
* `Published5.IsAnnulusAssociator 𝔾 stack first act α`: `α` is the associativity isomorphism of the
  action that `𝔾` gives.
-/

universe u w

open CategoryTheory
open FactorizationHomology FactorizationHomology.MarkedPointSurface
open InfinityCat.OperadicNerve

noncomputable section

namespace Published5

/-- The annulus: the plane without its origin. -/
def annulus : Surface.{u} false :=
  (Surface.plane.{u} false).restrict
    ⟨{p | ModelDisk.toPlane p ≠ 0}, isOpen_ne_fun ModelDisk.continuous_toPlane continuous_const⟩

/-- The marked disc (`0`), the plane with its origin marked, and the annulus (a positive number). -/
def piece : ℕ → MarkedPointSurface.{u}
  | 0 => markedPlane
  | _ + 1 => unmarked annulus

/-- The position in the plane of a point of the marked disc or of the annulus. -/
def position : ∀ {i : ℕ}, (piece.{u} i).surface → EuclideanSpace ℝ (Fin 2)
  | 0, x => ModelDisk.toPlane x
  | _ + 1, x => ModelDisk.toPlane x.1

/-- The marked disc with `n` annuli beside it. -/
def discRings (n : ℕ) : Families.{u} :=
  ⟨n + 1, fun i => piece i⟩

/-- The morphism `F` puts the `i`-th piece in the piece of number `(f i).1` by the map `(f i).2` of
the plane. -/
def IsGivenBy {m n : ℕ} (F : discRings.{u} m ⟶ discRings n)
    (f : Fin (m + 1) → Fin (n + 1) × (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) :
    Prop :=
  ∀ i : Fin (m + 1), ∃ e : piece i ⟶ piece (f i).1, F.1 i = Sum.inr ⟨(f i).1, e⟩ ∧
    ∀ x, position (MarkedPointSurface.forget.map e x) = (f i).2 (position x)

/-- The map of the plane onto the open unit disc that keeps the directions. -/
def shrink (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  OpenPartialHomeomorph.univUnitBall p

/-- The map that moves every point but the origin away from the origin by the distance `1`. -/
def push (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 + ‖p‖⁻¹) • p

variable {k : Type w} [CommRing k]

/-- The isomorphism `α` *is the associativity isomorphism of the action of the category of the
annulus on the category of the marked disc* for the map `𝔾` from marked surfaces to locally
presentable `k`-linear categories.  On objects `m` of the category of the disc and `z₁`, `z₂` of
that of the annulus, the values of `𝔾` are:

* `act`, on an annulus put around the marked disc: the action `(m, z) ↦ m ⊙ z`;
* `stack`, on two annuli put in each other beside the disc: `(m, z₁, z₂) ↦ (m, z₁ ⊗ z₂)`, with the
  stacking product;
* `first`, on the first of two annuli put around the disc: `(m, z₁, z₂) ↦ (m ⊙ z₁, z₂)`;
* `α`, on the straight isotopy between the two ways to put both annuli around the disc, along which
  no annulus turns: the isomorphisms `m ⊙ (z₁ ⊗ z₂) ≅ (m ⊙ z₁) ⊙ z₂`.

See more: bzbj-quantum-character-varieties p.16 ; bzbj-quantum-character-varieties p.15 ; bzbj-integrating-quantum-groups p.24
Convention: a right action, `z₁` being the inner annulus, which acts first; the annulus is open, the plane without its origin; `𝔾` is any map of simplicial sets, in the source factorization homology; there is exactly one such `α` if `stack`, `first` and `act` are the values of `𝔾`, and none otherwise. -/
def IsAnnulusAssociator (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k)
    {X Y M : PrTensor.PrOp.Fam.{w} k} (stack first : X ⟶ Y) (act : Y ⟶ M)
    (α : stack ≫ act ⟶ first ≫ act) : Prop :=
  ∃ (F F' : discRings 2 ⟶ discRings 1) (G : discRings 1 ⟶ discRings 0)
    (γ : Path (F ≫ G) (F' ≫ G)),
    IsGivenBy F ![(0, id), (1, shrink), (1, push)] ∧
    IsGivenBy F' ![(0, shrink), (0, push), (1, id)] ∧
    IsGivenBy G ![(0, shrink), (0, push)] ∧
    (∀ t : unitInterval, IsGivenBy (γ t)
      ![(0, fun p => AffineMap.lineMap (shrink p) (shrink (shrink p)) t.1),
        (0, fun p => AffineMap.lineMap (push (shrink p)) (shrink (push p)) t.1),
        (0, fun p => AffineMap.lineMap (push (push p)) (push p) t.1)]) ∧
    IsInducedByIsotopy 𝔾 γ stack act first act α

end Published5
