/-
The embedding of the Drinfeld double of a quantum Borel subalgebra in a cluster quantum torus.
-/
import Canon.Cluster.CoordinateSequence
import Canon.QuantumGroup.BorelDouble.Chevalley
import Canon.QuantumGroup.ClusterRealisation
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The Schrader–Shapiro embedding

The statement of the embedding of `D_q(𝔟)`, and of `U_q(sl_(n+1))`, in the quantum torus of the
chart of framed `PGL_(n+1)` local systems on the punctured disc with two marked points.
-/

namespace QuantumGroup.ClusterRealisation

/-- Let `k = ℚ(v)` with `v` an indeterminate, `q = v ^ 2` and `n ≥ 1`.  Let `E i`, `F i` be the
Chevalley generators of the Drinfeld double `D_q(𝔟)` of the quantum Borel subalgebra of
`U_q(sl_(n+1))` (`BorelDouble.chevalleyE`, `chevalleyF`), which with the `K i`, `K' i` generate
it and have `[E i, F j] = δ i j (K i - K' i) / (q - q⁻¹)`.  There is an injective algebra
homomorphism `ι` from `D_q(𝔟)` to the quantum torus `D_n` of the cluster chart of framed
`PGL_(n+1)` local systems on the once punctured disc with two marked points, with the explicit
values of p.13 on the generators: `pathImage`, divided by `q - q⁻¹`, on `E i`, its negative on
`F (θ i)`, and `imageK`, `imageK'`.
The image of `ι` lies in the ring of universally Laurent elements of `D_n`: in a skew field that
contains `D_n`, it consists of Laurent polynomials in the quantum cluster coordinates after every
sequence `ks` of mutations at unfrozen vertices, those off the boundary of the disc (`0 < x`).
The images of the `K i K' i` are central monomials, and `ι` descends to an injective homomorphism
from `U_q(sl_(n+1))` into the quotient of `D_n` by the relations `ι (K i K' i) = 1`.

Catalogue: qt-thm-w-schradershapiro-cluster-embedding-of-u-q-sl-n-1
First proved or stated (we believe): Schrader, Shapiro (2019), A cluster realization of U_q(sl_n) from quantum character varieties.
See more: schrader-shapiro-cluster-realization-u p.13; schrader-shapiro-cluster-realization-u p.18
Convention: `E i`, `F i` are `BorelDouble.chevalleyE`, `chevalleyF`, those of p.9 (hatted on p.13) divided by `q - q⁻¹`; the two `√(-1)`, not in `ℚ(v)`, become `1`, `-1` (the signs of `c`); the chart: two triangles glued along both sides at the puncture; published target: the universally Laurent elements. -/
theorem clusterEmbedding (n : ℕ) (hn : 1 ≤ n) (v : (RatFunc ℚ)ˣ)
    (hv : (v : RatFunc ℚ) = RatFunc.X) :
    let c : RatFunc ℚ := (((v ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) - ((v ^ 2)⁻¹ : (RatFunc ℚ)ˣ))⁻¹
    let E := BorelDouble.chevalleyE (RatFunc ℚ) (v ^ 2) n
    let F := BorelDouble.chevalleyF (RatFunc ℚ) (v ^ 2) n
    (∀ i j, E i * F j - F j * E i =
      if i = j then c • (BorelDouble.K _ _ n i - BorelDouble.K' _ _ n i) else 0) ∧
    ∃ ι : BorelDouble (RatFunc ℚ) (v ^ 2) n →ₐ[RatFunc ℚ]
        DiscTorus (RatFunc ℚ) v n,
      Function.Injective ι ∧
      (∀ i, ι (E i) = c • pathImage v false i ∧
        ι (F i.rev) = (-c) • pathImage v true i ∧
        ι (BorelDouble.K _ _ n i) = imageK v i ∧
        ι (BorelDouble.K' _ _ n i) = imageK' v i) ∧
      (∀ (D : Type) [DivisionRing D] [Algebra (RatFunc ℚ) D]
        (j : DiscTorus (RatFunc ℚ) v n →ₐ[RatFunc ℚ] D), Function.Injective j →
        ∀ ks : List (DiscVertex n), (∀ a ∈ ks, 0 < a.point.x) →
          let X := Cluster.coordinatesAlong
            (algebraMap (RatFunc ℚ) D ((v ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ))
            (fun a b => (discMatrix n b a : ℚ) / 2)
            (fun a => j (DiscTorus.monomial v (Pi.single a 1))) ks
          ∀ x, j (ι x) ∈
            Algebra.adjoin (RatFunc ℚ) (Set.range X ∪ Set.range fun a => (X a)⁻¹)) ∧
      (∀ i, (∃ a, ι (BorelDouble.K _ _ n i * BorelDouble.K' _ _ n i) =
          DiscTorus.monomial v a) ∧
        ι (BorelDouble.K _ _ n i * BorelDouble.K' _ _ n i) ∈
          Subalgebra.center (RatFunc ℚ) (DiscTorus (RatFunc ℚ) v n)) ∧
      ∃ ι' : UqSlSucc (RatFunc ℚ) (v ^ 2) n →ₐ[RatFunc ℚ]
          RingQuot (fun a b : DiscTorus (RatFunc ℚ) v n =>
            ∃ i, a = ι (BorelDouble.K _ _ n i * BorelDouble.K' _ _ n i) ∧ b = 1),
        Function.Injective ι' ∧
          ∀ x, ι' (BorelDouble.toUq _ _ n x) = RingQuot.mkAlgHom (RatFunc ℚ) _ (ι x) :=
  sorry

end QuantumGroup.ClusterRealisation
