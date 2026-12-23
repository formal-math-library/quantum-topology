/-
Proofs of the cluster realisation of the R-matrix.
-/
import Canon.QuantumGroup.ClusterRealisation.RMatrix.Statements
import Canon.Lemmas.FurtherTheory.ClusterRealisation.AdRMatrix
import Canon.Lemmas.QuantumGroup.ClusterRealisation.EmbeddingValues
import Canon.Lemmas.QuantumGroup.ClusterRealisation.CoproductImage
import Canon.Lemmas.QuantumGroup.ClusterRealisation.HalfTwistArgs
import Canon.Lemmas.QuantumGroup.ClusterRealisation.HalfTwistMutable
import Canon.Lemmas.QuantumGroup.ClusterRealisation.HalfTwistRMatrix
import Canon.Lemmas.FurtherTheory.ClusterRealisation.RescaledValues
import Canon.Lemmas.StatementNotions.ClusterRealisation.CompletedFactorisation

/-!
# Proofs of the cluster realisation of the R-matrix
-/

universe u

namespace QuantumGroup.ClusterRealisation

open Cluster TensorProduct StatementNotions.ClusterRealisation
open FurtherTheory.ClusterRealisation (rescaledEmbedding rescaledEmbedding_values
  rescaledEmbedding_injective_of_generic flipCompletion_mul flipCompletion_one)

/-- The R-matrix acts as the half Dehn twist.

Route: as in the source, a sequence of mutations is a monomial map followed by the conjugation by
the quantum dilogarithms of its arguments (`QuasiRFactorisation.isImage_coordinatesAlong`), and
those of the four flips pull back to the pairs of partial path products
(`args_map_exponentPullback`). The quasi R-matrix is factored into the dilogarithms of these pairs
(`quasiRMatrix_image_eq_prod`) by the pentagon identity (`NoncommutativeDilog.dilog_pentagon`), and
their flips are put into the order of the mutations
(`flipCompletion_quasiRMatrix_image_eq_halfTwist`); the monomial map is the flipped conjugation by
the Cartan factor (`swapExponent_cartanShift_unit`). Departures: the seed along a flip is found in
closed form (`Cluster.FlipSeed.after`) in place of following pictures, and the birational map is
compared with the conjugation in Hahn series after clearing a left denominator. -/
theorem rMatrix_eq_halfTwist_proved (n : ℕ) (hn : 1 ≤ n) (k : Type u) [Field k] (v : kˣ)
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
          toCompletion v (inclusion v n B) := by
  obtain ⟨σ, hσ⟩ := exists_isHalfTwistPermutation n
  obtain ⟨Φ, hΦ, hdenom, hcompl, hrel⟩ :=
    exists_halfTwist_algEquiv hn hv hσ (args_map_exponentPullback hn)
  have : NeZero n := ⟨by omega⟩
  have hR := isUnit_quasiRMatrix_image (n := n) (isGeneric_sq hv)
  have hflip : ∀ z : DoubleTorus k v n,
      flipCompletion v (quasiRMatrix (n := n) v * toCompletion v (adCartan v z)) =
        flipCompletion v (FurtherTheory.ClusterRealisation.adRMatrix v hv z) *
          flipCompletion v (quasiRMatrix v) := fun z => by
    rw [← flipCompletion_mul]
    congr 1
    exact (FurtherTheory.ClusterRealisation.adRMatrix_mul_quasiRMatrix hv z).symm
  have hPR : IsUnit (flipCompletion v (quasiRMatrix (n := n) v)) := by
    refine ⟨⟨flipCompletion v (quasiRMatrix v), flipCompletion v ↑hR.unit⁻¹, ?_, ?_⟩, rfl⟩
    · rw [← flipCompletion_mul, hR.mul_val_inv, flipCompletion_one]
    · rw [← flipCompletion_mul, hR.val_inv_mul, flipCompletion_one]
  refine ⟨σ, Φ, ?_,
    fun I => embedding_injective_of_generic v I hv, hσ,
    mutatedExchange_halfTwist hn hσ, length_halfTwistMutations n,
    not_isFrozen_of_mem_halfTwistMutations, hΦ, hR, hdenom, fun x d => ?_,
    fun x A B _ h => ?_⟩
  · exact FurtherTheory.ClusterRealisation.rescaledEmbedding_injective_of_generic v 1 hv
  · obtain ⟨y, hy, e⟩ := hcompl x
    rw [hflip] at e
    rw [hPR.mul_right_cancel e]
    exact hy d
  · have e := hrel x A B h
    rw [hflip, ← mul_assoc] at e
    exact hPR.mul_right_cancel e

/-- The arguments of the half twist are nonnegative, and they are its c-vectors. -/
private theorem cVectorsAlong_halfTwist {n : ℕ} (hn : 1 ≤ n) :
    (∀ c ∈ cVectorsAlong (twiceExchange n) (halfTwistMutations n), 0 ≤ c) ∧
      (cVectorsAlong (twiceExchange n) (halfTwistMutations n)).map (exponentPullback n) =
        halfTwistPairs n := by
  have hargs := args_map_exponentPullback hn
  have hpos : ∀ c ∈ GreenRun.args (-quiverForm (twiceMatrix n)) (unitSeed n) (halfTwistMutations n),
      0 ≤ c := by
    intro c hc a
    have hc' : exponentPullback n c ∈ halfTwistPairs n := hargs ▸ List.mem_map_of_mem hc
    rw [halfTwistPairs_eq_map] at hc'
    obtain ⟨t, -, ht⟩ := List.mem_map.1 hc'
    have ha : amalgMap n a.val = a := by
      obtain ⟨u | u, h⟩ := a
      · rfl
      · exact dif_neg h
    have h0 : ∀ (s : Bool) (i : Fin n) (j : ℕ) u, 0 ≤ pathExponent s i j u := fun s i j u => by
      rw [pathExponent, Finset.sum_apply]
      exact Finset.sum_nonneg fun l _ => by rw [Pi.single_apply]; positivity
    show 0 ≤ c a
    rw [← ha, ← show exponentPullback n c a.val = c (amalgMap n a.val) from rfl, ← ht,
      tripleExponent]
    cases a.val <;> exact h0 ..
  have h : cVectorsAlong (twiceExchange n) (halfTwistMutations n) =
      GreenRun.args (-quiverForm (twiceMatrix n)) (unitSeed n) (halfTwistMutations n) :=
    QuasiRFactorisation.cVectorsAlong_eq_args (fun a b => quiverForm_twiceMatrix_skew b a) _
      (fun w hw i => twiceExchange_integral (not_isFrozen_of_mem_halfTwistMutations w hw) i)
      (fun i j => by
        rw [show quiverForm (twiceMatrix n) = TorusModel.form (twiceMatrix n) from rfl,
          TorusModel.form_single, twiceExchange]
        ring) hpos
  exact h ▸ ⟨hpos, hargs⟩

/-- The factorisation of the R-matrix along the half Dehn twist.

Route: as in the source, the product over root vectors, which is the definition of the quasi
R-matrix (`quasiR`), is expanded by pentagons (`QuasiRFactorisation.CanAbsorb.pentagon`) into the
displayed product (`rootVectorProduct_eq_prod`, with the source's induction on `n` replaced by one
on the word of terms); factors are reshuffled (`QuasiRFactorisation.CanAbsorb.pass`) by the
relations of root vectors with generators
(`QuantumGroup.TypeAStraightening.IsChainSerre.commute_rootVec_inside`,
`QuantumGroup.TypeAStraightening.IsChainSerre.rootVec_mul_right`). The coproducts of the generators
are sums of monomials that agree on the glued column (`tensorEmbedding_comul_mem`); the c-vectors of
the four flips are read off by the tropical rule, they pull back to the pairs of partial path
products (`args_map_exponentPullback`), and the flipped image of the quasi R-matrix is reordered
into the product of their dilogarithms along commuting factors (`seriesMap_flip_quasiR`). Departure:
the products are formed as Laurent series in the height of weights, whose degrees the embedding of
the tensor square keeps (`seriesMap_ofTensorSquare`), where the source computes in an extension that
it does not name; that `D_n ⊗ D_n` embeds in this extension is read off a representation
(`of_tensorEmbedding_injective`). -/
theorem quasiRMatrix_eq_prod_dilog_proved (n : ℕ) (hn : 1 ≤ n) (k : Type u) [Field k] (v z : kˣ)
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
          (LogExtension.seriesMap (tensorEmbedding v ι) (cartanR k (v ^ 2) n)) := by
  have hz : (z : k) * -((z⁻¹ : kˣ) : k) = -1 := by simp
  have hval := rescaledEmbedding_values (n := n) v z
  have hι : ∀ i, (rescaledEmbedding v z).1 (BorelDouble.E k (v ^ 2) n i) =
        (z : k) • pathImage v false i ∧
      (rescaledEmbedding v z).1 (BorelDouble.F k (v ^ 2) n i) =
        (-((z⁻¹ : kˣ) : k)) • pathImage v true i.rev ∧
      (rescaledEmbedding v z).1 (BorelDouble.K k (v ^ 2) n i) = imageK v i ∧
      (rescaledEmbedding v z).1 (BorelDouble.K' k (v ^ 2) n i) = imageK' v i := fun i =>
    ⟨(hval i).1, by simpa using (hval i.rev).2.1, (hval i).2.2⟩
  have hc := cVectorsAlong_halfTwist hn
  have hs := of_tensorEmbedding_injective hv fun i => (hι i).2.2
  have hR := (seriesMap_flip_quasiR (isGeneric_sq hv) hz hι hc.2).trans
    (congrArg List.prod (List.map_congr_left fun c _ => congrArg (quantumDilog _)
      (seriesMap_flip_single 2 (inclusion v n (TwiceTorus.monomial v c))).symm))
  refine (exists_isHalfTwistPermutation n).imp fun σ hσ =>
    ⟨rescaledEmbedding_injective_of_generic v z hv, hval,
    ⟨(HahnSeries.single_injective 2).comp hs.1, fun x y hxy => hs.2 (HahnSeries.single_injective 2
      ((seriesMap_flip_single 2 x).symm.trans (hxy.trans (seriesMap_flip_single 2 y))))⟩,
    ⟨seriesMap_quasiR_eq_rows_sum (isGeneric_sq hv) hz hι,
      seriesMap_quasiR_eq_rows (isGeneric_sq hv) hz hι⟩,
    tensorEmbedding_comul_mem v _ hι,
    ⟨hσ, mutatedExchange_halfTwist hn hσ, not_isFrozen_of_mem_halfTwistMutations⟩, hc.1, hR, ?_⟩
  exact (congrArg _ (map_mul _ _ _)).trans ((map_mul _ _ _).trans (congrArg (· * _) hR))

end QuantumGroup.ClusterRealisation
