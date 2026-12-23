import Canon.Soergel.YifiedHomology

/-!
# Strict y-ifications with labelled strands

In a y-ification of a complex of bimodules `C` for a permutation `σ` there is one variable `y` for
each strand of `σ`. If the strands carry labels, strands with the same label share their variable.
This file contains the curvature, the strict curved differential and the endomorphism that it
induces on Hochschild cohomology, for any labels: the labels of one strand each give the
y-ification itself, and labels constant on the cycles of `σ` give the complex of y-ified homology.

## Main definitions

* `Published3.Soergel.yCurvature M σ c`: the curvature `∑ i, (x i - x' (σ i)) y (c i)`.
* `Published3.Soergel.labelledDifferential T c`: the differential `d + ∑ i, ξ i y (c i)`.
* `Published3.Soergel.labelledHochschildDifferential T c`: what it induces on Hochschild cohomology.
-/

open TensorProduct

noncomputable section

namespace Published3.Soergel

open _root_.Soergel

variable {k : Type} [CommRing k] {n : ℕ} {ι : Type}

/-- The curvature of the y-ifications of a complex of bimodules `M` for the permutation `σ`, when
the strand that joins the left strand `i` to the right strand `σ i` has the label `c i`: the
endomorphism of `k[y] ⊗ M` by which the element `∑ i, (x i - x' (σ i)) y (c i)` acts, `x` and `x'`
being the left and the right variables.

See more: gorsky-hogancamp-hilbert-schemes-y p.21
See more: gorsky-hogancamp-hilbert-schemes-y p.25
Convention: `σ` is the inverse of the permutation `w` of the source, whose `Z_w`, with one variable `y j` for each right strand `j`, is the case `c = σ`. -/
def yCurvature (M : BimoduleComplex k n) (σ : Equiv.Perm (Fin n)) (c : Fin n → ι) :
    Module.End k (MvPolynomial ι k ⊗[k] M.carrier) :=
  ∑ i, coeffMulX M.carrier (c i) * scalarEnd ι (M.xl i - M.xr (σ i))

variable {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)} {N : ℕ∞}

/-- The curved differential `d + ∑ i, ξ i y (c i)` on `k[y] ⊗ M` of the strict y-ification given by
homotopies `ξ i`, when the strand that joins the left strand `i` to the right strand `σ i` has the
label `c i`.

See more: gorsky-hogancamp-hilbert-schemes-y p.22
See more: gorsky-hogancamp-hilbert-schemes-y p.25
Convention: the homotopies are those of a twisted action; `σ` is the inverse of the permutation `w` of the source, and the source's differential, with one variable for each strand, is the case of an injective `c`. -/
def labelledDifferential (T : TwistedAction M σ N) (c : Fin n → ι) :
    Module.End k (MvPolynomial ι k ⊗[k] M.carrier) :=
  extensionDifferential c M.d T.ξ

/-- The endomorphism `HH(d) + ∑ i, HH(ξ i) y (c i)` of `k[y] ⊗ HH(M)` that the curved differential
`labelledDifferential T c` of a strict y-ification of `M` induces, where `HH(M)` is the Hochschild
cohomology of the terms of `M`.

See more: gorsky-hogancamp-hilbert-schemes-y p.28
See more: gorsky-hogancamp-hilbert-schemes-y p.29
Convention: the labels `c` are as in `labelledDifferential`; the source has first one variable for each strand and then, in the complex whose homology it takes, one for each cycle of the permutation. -/
def labelledHochschildDifferential (T : TwistedAction M σ N) (c : Fin n → ι) :
    Module.End k (MvPolynomial ι k ⊗[k] M.HochschildTotal Finset.univ) :=
  extensionDifferential c (M.hochschildDifferential Finset.univ) (T.hochschildXi Finset.univ)

end Published3.Soergel
