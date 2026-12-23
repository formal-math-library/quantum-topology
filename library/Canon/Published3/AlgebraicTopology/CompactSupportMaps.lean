/-
Maps on cohomology with compact supports: forgetting supports, open embeddings and proper maps.
-/
import Canon.AlgebraicTopology.CompactSupportCohomology
import Canon.AlgebraicTopology.RelativePath
import Canon.Lemmas.Links3.AlgebraicTopology.CompactSupport
import Canon.Topology.ProperMap

/-!
# Maps on cohomology with compact supports

Cohomology with compact supports maps to cohomology, by forgetting supports.  It is covariant for
open embeddings, by extension by zero, and contravariant for proper maps.

## Main definitions

* `Published3.CompactSupport.toCohomology`: the homomorphism `H_c^q(X; A) → H^q(X; A)`.
* `Published3.CompactSupport.openMap`: the homomorphism `H_c^q(U; A) → H_c^q(X; A)` of an open
  embedding `U → X`.
* `Published3.CompactSupport.properMap`: the homomorphism `H_c^q(Y; A) → H_c^q(X; A)` of a proper
  map `X → Y`.
-/

universe u v w

open AlgebraicTopology TopologicalSpace Topology

noncomputable section

namespace Published3.CompactSupport

variable (R : Type w) [CommRing R] {U X Y : Type u} [TopologicalSpace U] [TopologicalSpace X]
  [TopologicalSpace Y] (A : Type v) [AddCommGroup A] [Module R A]

/-- The homomorphism **`H_c^q(X; A) → H^q(X; A)`** that forgets supports: on the classes that come
from a compact subset `K` it is the homomorphism `H^q(X, X - K; A) → H^q(X; A)` of the pair.

Original citation: Hatcher, Algebraic Topology, 3.3.
See more: standard notion (Møller, From singular chains to Alexander Duality, 4.81; Druţu, Kapovich, Geometric
Group Theory) -/
def toCohomology (q : ℕ) : compactSupportCohomology R X A q →ₗ[R] singularCohomologyB R X A q :=
  compactSupportCohomology.lift q (fun K => relativeCohomology.forget R X A (K : Set X)ᶜ q)
    fun _ _ h => forget_complRestrict q h

/-- The homomorphism **`H_c^q(U; A) → H_c^q(X; A)`** induced by an open embedding `i` of `U` into a
Hausdorff space `X`, the extension by zero: on the classes that come from a compact subset `K` of
`U` it is the excision isomorphism `H^q(U, U - K; A) → H^q(X, X - i(K); A)`, the inverse of the
restriction.

See more: standard textbooks
Convention: an open embedding stands for an open subspace with its inclusion; `X` is Hausdorff, as the manifolds of the source are, so that its compact subsets are closed. -/
def openMap [T2Space X] (i : C(U, X)) (hi : IsOpenEmbedding i) (q : ℕ) :
    compactSupportCohomology R U A q →ₗ[R] compactSupportCohomology R X A q :=
  compactSupportCohomology.lift q
    (fun K =>
      (compactSupportCohomology.ι R A q (K.map i i.continuous)).comp (compactExcision R A i hi q K))
    fun K L h c => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, compactExcision_complRestrict]
      exact compactSupportCohomology.ι_apply_complRestrict q (coe_map_subset_coe_map i h) _

/-- The homomorphism **`f^* : H_c^q(Y; A) → H_c^q(X; A)`** induced by a proper map `f : X → Y`: on
the classes that come from a compact subset `L` of `Y` it is the pull-back `H^q(Y, Y - L; A) →
H^q(X, X - f⁻¹(L); A)`, and `f⁻¹(L)` is compact.

See more: decataldo-migliorini-decomposition p.90
See more: standard textbooks -/
def properMap (f : C(X, Y)) (hf : f.IsProper) (q : ℕ) :
    compactSupportCohomology R Y A q →ₗ[R] compactSupportCohomology R X A q :=
  compactSupportCohomology.lift q
    (fun L => (compactSupportCohomology.ι R A q (properPreimage f hf L)).comp
      (relativeCohomology.map R A q f (mapsTo_compl_properPreimage f hf L)))
    fun K L h c => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, map_complRestrict]
      exact compactSupportCohomology.ι_apply_complRestrict q (properPreimage_subset f hf h) _

end Published3.CompactSupport
