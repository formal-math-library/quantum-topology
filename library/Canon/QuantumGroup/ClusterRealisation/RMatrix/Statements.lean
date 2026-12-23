/-
The R-matrix of `U_q(sl_(n+1))` as the half Dehn twist, and its factorisation.
-/
import Canon.QuantumGroup.BorelDouble.Coproduct
import Canon.QuantumGroup.ClusterRealisation.Embedding.Rescaled
import Canon.QuantumGroup.ClusterRealisation.HalfTwist.Inclusion
import Canon.QuantumGroup.ClusterRealisation.HalfTwist.Mutations
import Canon.QuantumGroup.ClusterRealisation.RMatrix.Conjugation
import Canon.QuantumGroup.ClusterRealisation.UniversalRMatrix
import Canon.StatementNotions.ClusterRealisation.UniversalRMatrix

/-!
# The cluster realisation of the R-matrix

The statements that conjugation by the R-matrix followed by the flip is the cluster
transformation of the half Dehn twist, and that the image of the quasi R-matrix is the product
of the quantum dilogarithms of the c-vector monomials along its mutation sequence.
-/

universe u

namespace QuantumGroup.ClusterRealisation

open Cluster TensorProduct
open FurtherTheory.ClusterRealisation (rescaledEmbedding)
open StatementNotions.ClusterRealisation

/-- Let `n ≥ 1`, let `k` be a field, `v ∈ k` no root of unity and `q = v ^ 2`.  The Drinfeld double
form of the quantum group of `sl_(n+1)` is embedded in `D_n` by `ι = rescaledEmbedding v 1`, the
Schrader–Shapiro embedding with generators rescaled by `1`, which needs no `√(-1)` and is
injective; where `k` has a `√(-1)`, the `I`, also their map `embedding v I` itself is injective.  Let `R̄` be the quasi
R-matrix, formed with the values of `ι`, a unit of the extension of the tensor square in the
completion of `D_n ⊗ D_n`.  There are a permutation `σ` of the vertices of the `Z_n`-quiver, that of
the half Dehn twist, which is an isomorphism of this quiver with the mutated one, and an
automorphism `Φ` of the skew field of `Z_n`, the composite `μ_N ⋯ μ_1 ∘ σ` of `N = 4 C(n+2, 3)`
quantum mutations at mutable vertices and `σ`, such that `P ∘ Ad_R`, `Ad_R` the conjugation
`adRMatrix` by the Cartan factor and then by `R̄`, restricts to `Z_n` and is `Φ` there: for `x` in
`Z_n` the value `P (Ad_R x)` lies in the completion of `Z_n` inside that of `D_n ⊗ D_n`, the series
with all coefficients in `Z_n`; every `Φ x` is `A⁻¹ B` with `A ≠ 0` and `B` in `Z_n`, and then
`A · P (Ad_R x) = B`.

Catalogue: qt-thm-w-schradershapiro-the-r-matrix-of-u-q-sl-n-1-acts
First proved or stated (we believe): Schrader, Shapiro (2019), A cluster realization of U_q(sl_n) from quantum character varieties.
See more: schrader-shapiro-cluster-realization-u p.22; schrader-shapiro-cluster-realization-u p.21
Convention: mutations are birational, so `Z_n` is kept in completion and skew field, not literally: `P ∘ Ad_R` maps it into its completion and is `Φ` there, left denominators cleared; Cartan factor as in `adCartan`; any field, the two `√(-1)` becoming `1`, `-1`; where `√(-1) ∈ k`, `embedding v I` is the page's. -/
theorem rMatrix_eq_halfTwist (n : ℕ) (hn : 1 ≤ n) (k : Type u) [Field k] (v : kˣ)
    (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) :
    ∃ (σ : Equiv.Perm (TwiceVertex n)) (Φ : TwiceField k v n ≃ₐ[k] TwiceField k v n),
      Function.Injective (rescaledEmbedding (n := n) v 1).1 ∧
      (∀ I : {I : k // I * I = -1}, Function.Injective (embedding (n := n) v I).1) ∧
      IsHalfTwistPermutation n σ ∧
      (∀ a b, mutatedExchange (twiceExchange n) (halfTwistMutations n) (σ a) (σ b) =
        twiceExchange n a b) ∧
      (halfTwistMutations n).length = 4 * (n + 2).choose 3 ∧
      (∀ a ∈ halfTwistMutations n, ¬ IsFrozen a) ∧
      (∀ a, Φ (twiceCoordinate v a) =
        coordinatesAlong (algebraMap k _ ((v ^ 2 : kˣ) : k)) (twiceExchange n)
          (twiceCoordinate v) (halfTwistMutations n) (σ a)) ∧
      IsUnit (quasiRMatrix (n := n) v) ∧
      (∀ x : TwiceTorus k v n, ∃ A B : TwiceTorus k v n, A ≠ 0 ∧
        TwiceTorus.toField v n A * Φ (TwiceTorus.toField v n x) = TwiceTorus.toField v n B) ∧
      (∀ (x : TwiceTorus k v n) (d : ℤ),
        (flipCompletion v (FurtherTheory.ClusterRealisation.adRMatrix v hv
          (inclusion v n x))).coeff d ∈ (inclusion v n).range) ∧
      ∀ x A B : TwiceTorus k v n, A ≠ 0 →
        TwiceTorus.toField v n A * Φ (TwiceTorus.toField v n x) = TwiceTorus.toField v n B →
        toCompletion v (inclusion v n A) *
            flipCompletion v
              (FurtherTheory.ClusterRealisation.adRMatrix v hv (inclusion v n x)) =
          toCompletion v (inclusion v n B) :=
  sorry

/-- Let `n ≥ 1`, let `k` be a field, `v ∈ k` no root of unity, `q = v ^ 2` and `z` a unit of `k`.
Let `U` be the Drinfeld double form `D_q(𝔟)` of `U_q(sl_(n+1))` (the relations `K i K' i = 1` are
not imposed, as `D_n` contains the double), and `R = Θ R₀` its universal R-matrix in the completion
of `U ⊗ U`, with the Cartan factor `R₀ = q ^ (∑ c i j H i ⊗ H' j)`. The Schrader–Shapiro embedding
`ι` of `U` in `D_n` with generators rescaled by `z` is injective and sends `E i` to `z` times the
sum along the `V`-path of `i`, `F (θ i)` to `-z⁻¹` times that along the `Λ`-path of `i`, and `K i`,
`K' i` to the monomials of the whole paths; for `z = √(-1)`, where `-z⁻¹ = z`, these are the values
of Schrader and Shapiro. The completion of `D_n ⊗ D_n` consists of series over its extension by the
logarithms of the images of the `K i ⊗ 1` and `1 ⊗ K' i`, which contains `D_n ⊗ D_n`; the degree of
a series is the height of weights, `2` for `E i ⊗ F i` and for the arguments of all dilogarithms
below. The tensor square `ι ⊗ ι` and the flip `P` of the two factors of `D_n ⊗ D_n` extend to the
completions; `P` exchanges the logarithms too, and an `x` in `D_n ⊗ D_n` becomes the element
`P(P(x))` of the flipped completion.

With `ψ(x ⊗ y) = Ψ^q(-x ⊗ y)`, the image of `Θ` under `ι ⊗ ι` is the product of the
`ψ(E l ⊗ m (θ l) r)` in the rows of p.27, in the first half with `l` increasing and then with `l`
decreasing, and equally the product in which each of them is replaced by the `ψ(w l s ⊗ m (θ l) r)`,
`s` increasing; the `w l s` are the terms of `ι (E l)` and the `m (θ l) r` those of `ι (F l)`. The
amalgamation is compatible with the coproduct: `(ι ⊗ ι) ∘ Δ` has its values in the quantum torus of
the twice punctured disc, the first factor at the left puncture; `P` puts the first factor at the
right puncture. The sequence `k_1, …, k_N` of the four flips has the properties: (a) followed by the
permutation `σ` it realises the half Dehn twist; (b) the c-vectors `c_j` of the `k_j` are
nonnegative; (c) `P((ι ⊗ ι) Θ)` is the product `Ψ^q(X^(c_1)) ⋯ Ψ^q(X^(c_N))`, and hence
`P((ι ⊗ ι) R)` is this product times `P((ι ⊗ ι) R₀)`.

Catalogue: qt-thm-w-schradershapiro-factorisation-of-the-u-q-sl-n-1
First proved or stated (we believe): Schrader, Shapiro (2019), A cluster realization of U_q(sl_n) from quantum character varieties.
See more: schrader-shapiro-cluster-realization-u p.27; schrader-shapiro-cluster-realization-u p.23; schrader-shapiro-cluster-realization-u p.24
Convention: `P` puts the first factor at the right puncture, as on p.23; p.21 has `R = R̄ 𝒦` for p.9's coproduct; `ε` is as on p.5, `X a X b = q ^ (2 ε b a) X b X a`; any field, the two `√(-1)` become `z`, `-z⁻¹` for every unit `z`; `z = √(-1)` is the page's map, `z = 1` needs none. -/
theorem quasiRMatrix_eq_prod_dilog (n : ℕ) (hn : 1 ≤ n) (k : Type u) [Field k] (v z : kˣ)
    (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) :
    ∃ σ : Equiv.Perm (TwiceVertex n),
      let ι := (rescaledEmbedding (n := n) v z).1
      let e := fun i => ι (BorelDouble.E k _ n i)
      let w := fun (i : Fin n) (j : ℕ) => (z : k) • DiscTorus.monomial v
        (∑ l : Fin (2 * (i : ℕ) + 3) with l.val < j, Pi.single (pathVertex false i l) 1)
      let m := fun (i : Fin n) (j : ℕ) => (-((z⁻¹ : kˣ) : k)) • DiscTorus.monomial v
        (∑ l : Fin (2 * (i : ℕ) + 3) with l.val < j, Pi.single (pathVertex true i l) 1)
      let order : List (Fin n × ℕ) :=
          ((List.range n).flatMap fun t =>
            ((List.finRange n).filter fun i => i.val + t < n).map fun i => (i, t + 1)) ++
          (List.range n).flatMap fun t => ((List.finRange n).reverse.filter fun i => i.val ≤ t).map
            fun i => (i, t - i.val + i.rev.val + 2)
      let s := fun x => HahnSeries.single (2 : ℤ) (ofDoubleTorus v z x)
      let s' := fun x => LogExtension.seriesMap (flip v) (s (flip v x))
      Function.Injective ι ∧
      (∀ i, e i = (z : k) • pathImage v false i ∧
        ι (BorelDouble.F k _ n i.rev) = (-((z⁻¹ : kˣ) : k)) • pathImage v true i ∧
        ι (BorelDouble.K k _ n i) = imageK v i ∧ ι (BorelDouble.K' k _ n i) = imageK' v i) ∧
      (Function.Injective s ∧ Function.Injective s') ∧
      (LogExtension.seriesMap (tensorEmbedding v ι) (quasiR k (v ^ 2) n) =
          (order.map fun p => quantumDilog (v ^ 2)
            (s (-tensorEmbedding v (AlgHom.id k _) (e p.1 ⊗ₜ[k] m p.1.rev p.2)))).prod ∧
        LogExtension.seriesMap (tensorEmbedding v ι) (quasiR k (v ^ 2) n) =
          (order.flatMap fun p => (List.range' 1 (2 * p.1.val + 2)).map fun j =>
            quantumDilog (v ^ 2)
              (s (-tensorEmbedding v (AlgHom.id k _) (w p.1 j ⊗ₜ[k] m p.1.rev p.2)))).prod) ∧
      (∀ x, tensorEmbedding v ι (BorelDouble.comul k (v ^ 2) n x) ∈ (inclusion v n).range) ∧
      (IsHalfTwistPermutation n σ ∧
        (∀ a b, mutatedExchange (twiceExchange n) (halfTwistMutations n) (σ a) (σ b) =
          twiceExchange n a b) ∧
        ∀ a ∈ halfTwistMutations n, ¬ IsFrozen a) ∧
      (∀ c ∈ cVectorsAlong (twiceExchange n) (halfTwistMutations n), 0 ≤ c) ∧
      LogExtension.seriesMap (flip v)
          (LogExtension.seriesMap (tensorEmbedding v ι) (quasiR k (v ^ 2) n)) =
        ((cVectorsAlong (twiceExchange n) (halfTwistMutations n)).map fun c =>
          quantumDilog (v ^ 2) (s' (inclusion v n (TwiceTorus.monomial v c)))).prod ∧
      LogExtension.seriesMap (flip v)
          (LogExtension.seriesMap (tensorEmbedding v ι) (universalR k (v ^ 2) n)) =
        ((cVectorsAlong (twiceExchange n) (halfTwistMutations n)).map fun c =>
          quantumDilog (v ^ 2) (s' (inclusion v n (TwiceTorus.monomial v c)))).prod *
        LogExtension.seriesMap (flip v)
          (LogExtension.seriesMap (tensorEmbedding v ι) (cartanR k (v ^ 2) n)) :=
  sorry

end QuantumGroup.ClusterRealisation
