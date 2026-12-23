/-
The fourth k-invariant of the Picard 2-group over the braided autoequivalences.
-/
import Canon.Lemmas.FurtherTheory.FourthInvariant.SectorNerve
import Canon.TensorCat.Picard.ClassifyingCohomology

/-!
# The k-invariant `k₄ ∈ H⁴(BAut^br(C), k^×)`

The Picard 2-group of a non-degenerate braided fusion category `C` consists of the invertible module
categories, their equivalences and the isomorphisms of these.  Its classifying space `BPic(C)` has
three homotopy groups, the third is `k^×`, and `BAut^br(C)` is its 2-truncation.  The projection to
`BAut^br(C)` has a k-invariant.

* `FurtherTheory.FourthInvariant.IsFourthKInvariant C κ`: `κ` is the k-invariant of the projection.
-/

noncomputable section

namespace FurtherTheory.FourthInvariant

open TensorCat CategoryTheory MonoidalCategory Simplicial

universe w

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] (C : FinTensorCat.{w, w, w + 1} k)
  [BraidedCategory C.carrier] [IsFusion k C.carrier]

/-- The class `κ ∈ H⁴(BAut^br(C), k^×)` is the **k-invariant `k₄`** of the classifying space
`BPic(C)` of the Picard 2-group of a non-degenerate braided fusion category `C`: its projection to
`BAut^br(C)`, the 2-truncation, is the pullback of the path fibration over `K(k^×, 4)` along `κ`.
So there is a map from `BPic(C)` to that pullback over `BAut^br(C)` that is the identity on the
third homotopy group `k^×`, which makes it an equivalence.  It consists of a cocycle `c` of `κ` and
a cochain `u` on the 3-simplices of `BPic(C)` whose coboundary is the pullback of `c`, and `u` grows
by `z` when the associativity isomorphism of a 3-simplex is multiplied by `z ∈ k^×`.

The space `BBrPic(C)` of all invertible bimodule categories is larger: `BPic(C)` is its part on the
module categories, and this class is the pullback of its k-invariant.  The whole space `BBrPic(D)`
of a fusion category `D` is `BPic(Z(D))`, which is the case `C = Z(D)`.  Here `BPic(C)` is the nerve
of the flux sectors, in which a module category occurs as every flux sector that it is; products are
those over the reversed braiding, and the cochains are those of the unnormalised nerves, with
trivial coefficients `k^×`.

Davis and Kirk define the k-invariant as the primary obstruction to a section and identify it with
the class that classifies the fibration.  Both hold of this class, and only of it: by
`KInvariantSanity.exists_cocycle_iff` it is the class of the phases by which a section over the
3-skeleton fails to extend, and by `KInvariantSanity.isFourthKInvariant_iff` it is the one along
which `BPic(C)` is the pullback of the path fibration.  `KInvariantSanity.exists_projection` shows
that the projection is that to the 2-truncation.

See more: bbcw-symmetry-fractionalization-defects p.164
See more: egno-tensor-categories p.282
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.206.
See more: Friedl, Algebraic topology I-VI; Miller, Lectures on Algebraic Topology
Convention: the k-invariant (davis-kirk p.206) of `BPic(C)`, only the part of `BBrPic(C)` (egno p.282) on module categories, over `BAut^br(C)`; bbcw p.164's class is its pullback. None if `C` is degenerate. Sign: `δu`, `u` scaling with associators. Objects: flux sectors; reversed braiding; unnormalised nerves. In full: it lies over all of `Aut^br(C)`; a symmetry group has its pullback. Sign: on `BPic(C)` it is `δu`, `u` scaling with the associators. None unless `C` has trivial Müger centre. Trivial coefficients `k^×`. A module category occurs as every flux sector it is; products are over the reversed braiding. Cochains are those of the unnormalised nerves; the flux sectors are those in `BPic(C)`. -/
def IsFourthKInvariant
    (κ : classifyingCohomology (BraidedAutGroupoid k C.carrier) (Additive kˣ) 4) : Prop :=
  ∃ (hC : HasTrivialMugerCenter C.carrier)
    (c : (coboundary (BraidedAutGroupoid k C.carrier) (Additive kˣ) 4).ker)
    (u : (sectorClass hC).sSet _⦋3⦌ → Additive kˣ),
    classifyingCohomology.mk c = κ ∧
      (∀ x, ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • u ((sectorClass hC).sSet.δ i x) =
        c.1 (projection x)) ∧
      ∀ (x : (sectorClass hC).Simplex (Fin 4)) (z : kˣ), u (x.scale z) = u x + Additive.ofMul z

end FurtherTheory.FourthInvariant

end
