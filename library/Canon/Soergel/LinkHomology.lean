import Canon.Braid.Closure
import Canon.Soergel.Rouquier
import Canon.Soergel.Hochschild

/-!
# Triply graded homology of a link

The triply graded homology of the Rouquier complex of a braid word depends, up to a shift of its
three gradings, only on the closure of the braid (Khovanov). The triply graded homology of an
oriented link is therefore defined up to such a shift, as the homology of any braid word whose
braid closes to the link.

## Main definitions

* `Soergel.IsLinkHomology k L H`: the trigraded family `H` of modules over the ring of
  coefficients `k` is the triply graded homology of the oriented link `L`, up to a shift of the
  three gradings.

That any two braid words closing to the link give the same family up to a shift is proved in
`Canon.Lemmas.Soergel.LinkInvariance`.
-/

namespace Soergel

open scoped Manifold

/-- `IsLinkHomology k L H` says that the family `H` of modules over the commutative ring `k`,
indexed by three integers, is the triply graded (Khovanov–Rozansky) homology with coefficients in
`k` of the oriented link `L` in `ℝ³`, which is defined up to a shift of the three gradings: there
are a braid word `w`, on some number `n` of strands, whose braid closes to `L`, and integers `a`,
`b`, `c` such that for all `i`, `j`, `l` the module `H i j l` is isomorphic to the part of internal
degree `i + a`, Hochschild degree `j + b` and homological degree `l + c` of the triply graded
homology `HHH` of the Rouquier complex of `w` over `k`.

See more: hogancamp-mellit-torus-link-homology p.3
See more: elias-hogancamp-torus-link-homology p.37
See more: elias-hogancamp-torus-link-homology p.2
Convention: the homology is taken up to isomorphism in each tridegree and one shift of the three gradings; the Hochschild degree is that of Hochschild cohomology (reversed for Hochschild homology); the Rouquier complex is normalised as by Elias and Hogancamp; any commutative ring of coefficients is allowed. -/
def IsLinkHomology (k : Type) [CommRing k] {m : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (H : ℤ → ℤ → ℤ → Type) [∀ i j l, AddCommGroup (H i j l)] [∀ i j l, Module k (H i j l)] :
    Prop :=
  ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (a b c : ℤ),
    Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L ∧
      ∀ i j l : ℤ, Nonempty (H i j l ≃ₗ[k] HHH (rouquierEH k n w) (i + a) (j + b) (l + c))

end Soergel
