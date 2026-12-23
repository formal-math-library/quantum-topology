/-
Subspectra of sequential spectra.
-/
import Canon.AlgebraicTopology.StableHomotopy.Spectrum

/-!
# Subspectra

## Main definitions

* `Published2.Subspectrum X`: subsets of the spaces of a spectrum `X` that contain the base points
  and are closed under the structure maps.
* `Published2.Subspectrum.spectrum`: these subsets as a spectrum.
* `Published2.Subspectrum.restrict`: the restriction of a map of spectra to subspectra.
-/

universe u

open CategoryTheory

namespace Published2

variable {X Y : SequentialSpectrum.{u}}

/-- A **subspectrum** of a spectrum `X`: a subset `A_n` of every space `X_n`, such that `A_n`
contains the base point and the structure map `S¹ ∧ X_n → X_(n+1)` carries `S¹ ∧ A_n` to `A_(n+1)`.

Original citation: Adams, Stable Homotopy and Generalised Homology.
See more: Malkiewich, Spectra and stable homotopy theory, Definition 2.3.3
Convention: the spaces of a spectrum are arbitrary pointed spaces, and the `A_n` are arbitrary subsets; for a spectrum of CW complexes one usually takes subcomplexes. -/
structure Subspectrum (X : SequentialSpectrum.{u}) where
  /-- The subset `A_n` of the space `X_n`. -/
  carrier : ∀ n, Set (X.space n)
  /-- The subsets contain the base points. -/
  base_mem : ∀ n, X.base n ∈ carrier n
  /-- The subsets are closed under the structure maps. -/
  structMap_mem : ∀ n t, ∀ x ∈ carrier n, X.structMap n (t, x) ∈ carrier (n + 1)

namespace Subspectrum

/-- A subspectrum **as a spectrum**: the subsets `A_n` with the subspace topology, the base points
and the structure maps of `X`.

Original citation: Adams, Stable Homotopy and Generalised Homology.
See more: Malkiewich, Spectra and stable homotopy theory (draft, first 6 chapters, 2023), Definition
2.3.3 -/
def spectrum (A : Subspectrum X) : SequentialSpectrum.{u} where
  space n := A.carrier n
  base n := ⟨X.base n, A.base_mem n⟩
  structMap n := ⟨fun p => ⟨X.structMap n (p.1, p.2), A.structMap_mem n p.1 p.2 p.2.2⟩, by fun_prop⟩
  structMap_zero n x := Subtype.ext (X.structMap_zero n x)
  structMap_one n x := Subtype.ext (X.structMap_one n x)
  structMap_base n t := Subtype.ext (X.structMap_base n t)

/-- The **restriction** of a map `f : X → Y` of spectra to subspectra `A` of `X` and `B` of `Y`,
when every `f_n` carries `A_n` to `B_n`.

Original citation: Adams, Stable Homotopy and Generalised Homology.
See more: Malkiewich, Spectra and stable homotopy theory, Definition 2.3.3 -/
def restrict (f : X ⟶ Y) (A : Subspectrum X) (B : Subspectrum Y)
    (h : ∀ n, Set.MapsTo (f.app n) (A.carrier n) (B.carrier n)) : A.spectrum ⟶ B.spectrum where
  app n := ⟨(h n).restrict, (f.app n).continuous.restrict (h n)⟩
  app_base n := Subtype.ext (f.app_base n)
  app_structMap n t x := Subtype.ext (f.app_structMap n t x.1)

end Subspectrum

end Published2
