import Canon.Cluster.Scattering.Wall
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The initial walls of a cluster scattering diagram

Gross, Hacking, Keel and Kontsevich start the scattering diagram of a seed from one wall for each
exchangeable index `j`, the hyperplane `e j ^⊥` with the function `1 + z ^ v j`, `v j = p*(e j)`;
every other wall of the diagram is outgoing.  Walls are those of `Cluster.Wall`, in the coordinates
explained there.

## Main definitions

* `Published5.Scattering.hyperplaneWall`: the wall that is supported on a whole hyperplane.
* `Published5.Scattering.initialWall`: the initial wall of an exchangeable index.
-/

namespace Published5.Scattering

open Cluster Module

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ}

/-- The hyperplane of a non-zero element of `N⁺` spans a subspace of codimension one. -/
theorem finrank_span_wallHyperplane {n : ex →₀ ℕ} (hn : n ≠ 0) :
    finrank ℝ (Submodule.span ℝ (wallHyperplane n)) + 1 = Fintype.card ι := by
  have h : wallHyperplane n =
      LinearMap.ker (dotProductBilin ℝ ℝ (Int.cast ∘ wallNormal n : ι → ℝ)) := rfl
  rw [h, Submodule.span_eq, Dual.finrank_ker_add_one_of_ne_zero, finrank_fintype_fun_eq_card]
  intro h0
  refine hn (Finsupp.ext fun j => ?_)
  have h1 := congrFun (dotProduct_eq_zero _ (DFunLike.congr_fun h0)) j
  simpa [wallNormal, Subtype.val_injective.extend_apply] using h1

/-- The wall `(n₀ ^⊥, f)` with normal `n₀` and wall function `f` whose support is the whole
hyperplane of its normal. -/
def hyperplaneWall {k : Type*} [CommRing k] (hB : ∀ i j : ex, B i j = -B j i)
    (hI : Function.Injective B.mulVec) (n : ex →₀ ℕ) (hn : Finset.univ.gcd n = 1)
    (f : PowerSeries k) (hf : PowerSeries.constantCoeff f = 1) : Wall B k where
  support := wallHyperplane n
  normal := n
  series := f
  skew := hB
  injective := hI
  normal_primitive := hn
  series_constantCoeff := hf
  support_polyhedral := ⟨∅, by simp⟩
  support_dim := finrank_span_wallHyperplane fun h =>
    one_ne_zero (hn.symm.trans (Finset.gcd_eq_zero_iff.2 fun j _ => DFunLike.congr_fun h j))

/-- The **initial wall** `(e j ^⊥, 1 + z ^ v j)` of the exchangeable index `j` in the scattering
diagram of a seed with the matrix `B`: its support is the whole hyperplane orthogonal to the basis
vector `e j`, and its wall function is `1 + X`, where `X` stands for the monomial of exponent
`v j = p*(e j)`.

See more: ghkk-canonical-bases-cluster p.21
Convention: the coordinates of `Cluster.Wall`, in which `e j ^⊥` is the coordinate hyperplane of `j` and `v j` is the column `j` of `B`; the matrix is skew-symmetric on `ex` and satisfies the Injectivity Assumption, as for every wall. -/
noncomputable def initialWall (hB : ∀ i j : ex, B i j = -B j i)
    (hI : Function.Injective B.mulVec) (k : Type*) [CommRing k] (j : ex) : Wall B k :=
  hyperplaneWall hB hI (Finsupp.single j 1)
    (Nat.dvd_one.1 ((Finset.gcd_dvd (Finset.mem_univ j)).trans (Finsupp.single_eq_same).dvd))
    (1 + PowerSeries.X) (by simp)

end Published5.Scattering
