import Canon.Lemmas.Links2.LocalCoefficients.Map
import Canon.Lemmas.Links2.LocalCoefficients.Subspace
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Relative homology with local coefficients

Let `L` be a system of local coefficients on a space `X` and `A` a subspace of `X`.  The relative
homology `H_n(X, A; L)` is the homology of the quotient of the singular chain complex `S_*(X; L)`
by the subcomplex of the chains of `A`.  A map of pairs `f : (X, A) → (Y, B)`, together with a map
from `L` to the pullback along `f` of a system `M` on `Y`, gives maps from `H_n(X, A; L)` to
`H_n(Y, B; M)`.

## Main definitions

* `Published2.LocalCoefficients.relativeChainComplex L A`: the complex `S_*(X; L) / S_*(A; L)`.
* `Published2.LocalCoefficients.relativeHomology L A n`: the module `H_n(X, A; L)`.
* `Published2.LocalCoefficients.relativeChainMap f φ h`: the map `S_*(X, A; L) → S_*(Y, B; M)`.
* `Published2.LocalCoefficients.relativeHomologyMap f φ h n`: the map `H_n(X, A; L) → H_n(Y, B; M)`.
-/

universe u v w

open CategoryTheory

noncomputable section

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (L : LocalSystem.{u, v, w} R X) {M : LocalSystem.{u, v, w} R Y}

/-- The **relative singular chain complex** `S_*(X, A; L)` of a subspace `A` of a space `X` with a
system `L` of local coefficients: the quotient of the singular chain complex `S_*(X; L)` by the
subcomplex of the chains of `A`.

See more: costello-tcft-calabi-yau p.47
See more: costello-tcft-calabi-yau p.47
See more: costello-tcft-calabi-yau p.20 -/
def relativeChainComplex (A : Set X) : ChainComplex (ModuleCat.{max u w} R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R (Chain L n ⧸ chainsIn L A n))
    (fun n => ModuleCat.ofHom ((chainsIn L A (n + 1)).mapQ (chainsIn L A n) (boundary L n)
      fun _ => boundary_mem_chainsIn))
    fun n => ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| LinearMap.ext fun c =>
      congrArg (Submodule.Quotient.mk (p := chainsIn L A n))
        (LinearMap.congr_fun (boundary_comp_boundary L n) c)

/-- The differential of the relative chain complex is the map of quotients that the boundary
gives. -/
theorem relativeChainComplex_d (A : Set X) (n : ℕ) :
    (relativeChainComplex L A).d (n + 1) n = ModuleCat.ofHom ((chainsIn L A (n + 1)).mapQ
      (chainsIn L A n) (boundary L n) fun _ => boundary_mem_chainsIn) :=
  ChainComplex.of_d (fun n => ModuleCat.of R (Chain L n ⧸ chainsIn L A n))
    (fun n => ModuleCat.ofHom ((chainsIn L A (n + 1)).mapQ (chainsIn L A n) (boundary L n)
      fun _ => boundary_mem_chainsIn)) n

/-- The **relative homology with local coefficients** `H_n(X, A; L)` of a subspace `A` of a space
`X` with a system `L` of local coefficients: the homology in degree `n` of the quotient of the
singular chain complex `S_*(X; L)` by the subcomplex of the chains of `A`.

See more: costello-tcft-calabi-yau p.47
See more: costello-tcft-calabi-yau p.47
See more: costello-tcft-calabi-yau p.20 -/
def relativeHomology (A : Set X) (n : ℕ) : ModuleCat.{max u w} R :=
  (relativeChainComplex L A).homology n

variable {L}

/-- The **map of relative chain complexes** `S_*(X, A; L) → S_*(Y, B; M)` induced by a continuous
map `f : X → Y` which carries `A` into `B` and a map `φ : L → f*M` of systems of local coefficients.

See more: costello-tcft-calabi-yau p.47
See more: costello-tcft-calabi-yau p.46
See more: costello-tcft-calabi-yau p.47 -/
def relativeChainMap (f : C(X, Y)) (φ : L ⟶ pullback f M) {A : Set X} {B : Set Y}
    (h : Set.MapsTo f A B) : relativeChainComplex L A ⟶ relativeChainComplex M B :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom ((chainsIn L A n).mapQ (chainsIn M B n) (map f φ n)
    fun _ => map_mem_chainsIn φ h)) fun n => by
      rw [relativeChainComplex_d, relativeChainComplex_d]
      exact ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| LinearMap.ext fun c =>
        congrArg (Submodule.Quotient.mk (p := chainsIn M B n)) (boundary_map f φ n c)

/-- The **induced map of relative homology** `H_n(X, A; L) → H_n(Y, B; M)`, for a continuous map
`f : X → Y` which carries `A` into `B` and a map `φ : L → f*M` of systems of local coefficients.

See more: costello-tcft-calabi-yau p.47
See more: costello-tcft-calabi-yau p.46
See more: costello-tcft-calabi-yau p.47 -/
def relativeHomologyMap (f : C(X, Y)) (φ : L ⟶ pullback f M) {A : Set X} {B : Set Y}
    (h : Set.MapsTo f A B) (n : ℕ) : relativeHomology L A n ⟶ relativeHomology M B n :=
  HomologicalComplex.homologyMap (relativeChainMap f φ h) n

end Published2.LocalCoefficients
