import Canon.Braid.ExponentSum
import Canon.Lemmas.Soergel.YifiedOperators
import Canon.Soergel.Rouquier

/-!
# Homology at a base point and reduced HOMFLY-PT homology

The Hochschild cohomology of the terms of a complex modulo the variable of a base point `r` is a
complex, whose homology carries the tautological operators `F l` for `2 ≤ l` when the permutation
is a single cycle. For a braid word closing to a knot, leaving out the exterior generator of the
base point gives the reduced HOMFLY-PT homology of the knot, graded as by Dunfield, Gukov and
Rasmussen.

## Main definitions

* `Soergel.BimoduleComplex.BasepointHomology M S r`, with `basepointPiece`.
* `Soergel.TwistedAction.basepointClass`: the operators `F l` on it.
* `Soergel.ReducedHomology k n w r`, with `reducedPiece`.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n) (S : Finset (Fin n)) (r : Fin n)

/-- The boundaries of the complex at the base point. -/
def basepointBoundaries :
    Submodule k (M.HochschildTotal S ⧸ LinearMap.range (TwistedAction.hochschildX M S r)) :=
  LinearMap.range (TwistedAction.basepointD M S r)

set_option backward.inferInstanceAs.wrap false in
/-- The homology of the complex obtained from Hochschild cohomology with respect to the variables
in `S`, applied termwise to `M`, by dividing out the image of the variable `x r`.

See more: ghm-tautological-classes-symmetry p.5
Convention: `S` is either all the variables, which keeps the exterior generator of the base point, or all but `r`, which drops it; it is stated for any `S`. -/
def BasepointHomology : Type :=
  ↥(LinearMap.ker (TwistedAction.basepointD M S r)) ⧸
    (M.basepointBoundaries S r).submoduleOf (LinearMap.ker (TwistedAction.basepointD M S r))
deriving AddCommGroup, Module k

/-- The part of internal degree `a`, Hochschild degree `j` and homological degree `b`: the classes
of the cycles that are images of Hochschild classes of these degrees.

See more: ghm-tautological-classes-symmetry p.5
See more: hogancamp-mellit-torus-link-homology p.9
Convention: the homological degree is raised by the differential, the negative of that of Gorsky, Hogancamp and Mellit; no normalising shift is applied. -/
def basepointPiece (a j b : ℤ) : Submodule k (M.BasepointHomology S r) :=
  (((M.hochschildPiece S a j b).map
      (LinearMap.range (TwistedAction.hochschildX M S r)).mkQ).submoduleOf
      (LinearMap.ker (TwistedAction.basepointD M S r))).map
    ((M.basepointBoundaries S r).submoduleOf
      (LinearMap.ker (TwistedAction.basepointD M S r))).mkQ

end BimoduleComplex

namespace TwistedAction

variable {k : Type} [CommRing k] {n : ℕ} {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
  (T : TwistedAction M σ)

/-- For a permutation that is a single cycle, with base point `r`, and `2 ≤ l`: the operator that
the corrected homotopy `u l` induces on the homology at the base point.  The reduced homology is
taken modulo `x r`, and the homotopy is the value of `u l` under the homomorphism `β` of p.34.

See more: ghm-tautological-classes-symmetry p.6
See more: ghm-tautological-classes-symmetry p.34
Convention: `F̄ l` of p.6 (`l = 2` there), induced by `β(u l)` of p.34; as `HY` of a knot is reduced homology times `k[x, y]`, reduced homology is modulo `x r`; agrees with `F l` modulo `x`, `y` (test `basepointClass_eq_tautological`). Only `2 ≤ l`, where it descends, and `S` omitting at most `r`. -/
def basepointClass {S : Finset (Fin n)} (r : Fin n) (hS : Finset.univ.erase r ⊆ S)
    (hσ : ∀ i, σ.SameCycle r i) (l : ℕ) (hl : 2 ≤ l) :
    Module.End k (M.BasepointHomology S r) :=
  subquotientEnd (LinearMap.ker (basepointD M S r)) (M.basepointBoundaries S r)
    ⟨T.basepointU hS l,
      mem_stabilizer_ker (T.commute_basepointU_basepointD hS hσ hl).eq.symm,
      mem_stabilizer_range (T.commute_basepointU_basepointD hS hσ hl).eq⟩

end TwistedAction

/-- The reduced HOMFLY-PT homology at the base point `r` of a braid word on `n` strands whose
closure is a knot: the Hochschild cohomology with respect to all the variables but `x r` of the
Rouquier complex, modulo `x r`, and then the homology.

See more: ghm-tautological-classes-symmetry p.2
See more: hogancamp-mellit-torus-link-homology p.4
Convention: both `x r` and the exterior generator of `r` are removed; the three gradings are given by `reducedPiece`; the definition makes sense for any word, and is the reduced homology of the closure when that is a knot. -/
abbrev ReducedHomology (k : Type) [CommRing k] (n : ℕ) (w : List (Fin (n - 1) × Bool))
    (r : Fin n) : Type :=
  (rouquierEH k n w).BasepointHomology (Finset.univ.erase r) r

/-- The part of `a`-degree `a`, quantum degree `q` and homological degree `t`, in the normalisation
of Dunfield, Gukov and Rasmussen, of the reduced homology: with `e` the exponent sum of the word,
the part of internal degree `a'`, Hochschild degree `j` and homological degree `b` has
`a = 2 j - n + e + 1`, `q = a' + 2 j + n - 1` and `t = j - b + e`.

See more: ghm-tautological-classes-symmetry p.2
Convention: `a` even for knots, the unknot in degree `(0, 0, 0)` and the right-handed trefoil with `a`-degrees `2` and `4`; Hochschild cohomology and a differential raising `b`. -/
def reducedPiece (k : Type) [CommRing k] (n : ℕ) (w : List (Fin (n - 1) × Bool)) (r : Fin n)
    (a q t : ℤ) : Submodule k (ReducedHomology k n w r) :=
  ⨆ (a' : ℤ) (j : ℤ) (b : ℤ)
    (_ : 2 * j - n + Multiplicative.toAdd
        (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) + 1 = a)
    (_ : a' + 2 * j + n - 1 = q)
    (_ : j - b + Multiplicative.toAdd
        (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) = t),
    (rouquierEH k n w).basepointPiece (Finset.univ.erase r) r a' j b

end Soergel
