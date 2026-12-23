import Canon.Lemmas.Soergel.Hochschild
import Canon.Published3.Soergel.HochschildMap
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# The cochain complexes that compute Hochschild cohomology and triply graded homology

The Hochschild cohomology of a graded bimodule over a polynomial ring is the cohomology of the
Koszul complex. Applied to every term of a complex of graded bimodules it gives a new complex, for
each internal degree and each Hochschild degree, whose cohomology is the triply graded homology.

## Main definitions

* `Published3.koszulComplex M a b`: the Koszul cochain complex of the term of `M` in homological
  degree `b`, in internal degree `a`.
* `Published3.hochschildComplex M a j`: the complex of the groups `HH^{a,j}` of the terms of `M`.
* `Published3.hochschildComplexMap hf hd a j`: the map of complexes induced by a chain map.
-/

noncomputable section

namespace Published3

open CategoryTheory Soergel BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The **Koszul cochain complex** of the term `M^b` of a complex `M` of graded bimodules over the
polynomial ring `R` in `n` variables, in internal degree `a`: the part of degree `a` of the complex
of bimodule maps from the Koszul resolution of `R` to `M^b`. A cochain of degree `j` has one
component `φ I` for every `j`-element set `I` of variables, an element of `M^b` of internal degree
`a + 2 j`, and the component at `I` of the differential of `φ` is the sum over `i ∈ I` of
`± (x_i φ (I ∖ i) - φ (I ∖ i) x_i)`.

See more: khovanov-triply-graded p.2
See more: elias-hogancamp-torus-link-homology p.26
See more: gorsky-hogancamp-hilbert-schemes-y p.34
Convention: the sign is minus when `I` has an odd number of elements below `i`; the generator of the resolution indexed by `I` has internal degree `2 |I|`, so a cochain of degree `a` takes it into degree `a + 2 |I|`. -/
def koszulComplex (M : BimoduleComplex k n) (a b : ℤ) : CochainComplex (ModuleCat k) ℤ where
  X j := ModuleCat.of k (M.hochschildCochain a j b)
  d j j' := if h : j + 1 = j' then
    ModuleCat.ofHom (M.koszulD.restrict fun _ hφ => M.koszulD_mem_hochschildCochain h hφ) else 0
  shape _ _ h := dif_neg h
  d_comp_d' j j' j'' h h' := by
    rw [dif_pos (show j + 1 = j' from h), dif_pos (show j' + 1 = j'' from h')]
    exact ModuleCat.hom_ext (LinearMap.ext fun φ => Subtype.ext (M.koszulD_koszulD φ.1))

/-- The complex `⋯ → HH^{a,j}(M^b) → HH^{a,j}(M^{b+1}) → ⋯` that **Hochschild cohomology** makes of
a complex `M` of graded bimodules over a polynomial ring, for an internal degree `a` and a
Hochschild degree `j`: Hochschild cohomology is applied to every term and to the differential. Its
cohomology is the triply graded homology of `M`.

See more: hogancamp-mellit-torus-link-homology p.9
See more: elias-hogancamp-torus-link-homology p.25 -/
def hochschildComplex (M : BimoduleComplex k n) (a j : ℤ) : CochainComplex (ModuleCat k) ℤ where
  X b := ModuleCat.of k (M.hochschildCohomology a j b)
  d b b' := if h : b + 1 = b' then ModuleCat.ofHom (M.hochschildMap a j b b' h) else 0
  shape _ _ h := dif_neg h
  d_comp_d' b b' b'' h h' := by
    rw [dif_pos (show b + 1 = b' from h), dif_pos (show b' + 1 = b'' from h')]
    ext x
    exact M.hochschildMap_hochschildMap a j b b' b'' h h' x

/-- The map of complexes from `⋯ → HH^{a,j}(M^b) → ⋯` to `⋯ → HH^{a,j}(N^b) → ⋯` **induced by a
chain map** `f` from `M` to `N`, a homomorphism of graded bimodules that preserves both degrees and
commutes with the differentials.

See more: hogancamp-mellit-torus-link-homology p.9 -/
def hochschildComplexMap {M N : BimoduleComplex k n} {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsBimodHom M N 0 0 f) (hd : ∀ m, f (M.d m) = N.d (f m)) (a j : ℤ) :
    hochschildComplex M a j ⟶ hochschildComplex N a j where
  f b := ModuleCat.ofHom (hochschildCohomologyMap hf (add_zero a) (add_zero b) j)
  comm' b b' h := by
    change ModuleCat.ofHom _ ≫ dite _ _ _ = dite _ _ _ ≫ ModuleCat.ofHom _
    rw [dif_pos (show b + 1 = b' from h), dif_pos (show b + 1 = b' from h)]
    ext x
    obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a j b x
    exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun I => (hd (φ.1 I)).symm))

end Published3
