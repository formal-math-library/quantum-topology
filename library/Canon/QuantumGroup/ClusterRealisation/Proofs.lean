/-
Proof of the embedding of the Drinfeld double of a quantum Borel subalgebra in a cluster quantum
torus.
-/
import Canon.QuantumGroup.ClusterRealisation.Statements
import Canon.Lemmas.FurtherNotions.ClusterLaurent.Disc
import Canon.Lemmas.QuantumGroup.ClusterRealisation.EmbeddingAssembly
import Canon.Lemmas.QuantumGroup.BorelDouble.Triangular

/-!
# Proof of the Schrader–Shapiro embedding
-/

namespace QuantumGroup.ClusterRealisation

/-- The Schrader–Shapiro embedding of `D_q(𝔟)`, and of `U_q(sl_(n+1))`, in the cluster quantum
torus of the punctured disc.

Route: as in the source, the relations are checked on the path sums through the form values of
the quiver (`ClusterRealisation.exists_algHom_image`), and injectivity compares the leading
exponents of the ordered monomials in the root vectors (`injective_of_values`).  Of the cited
Poincaré–Birkhoff–Witt basis only the spanning half is needed: it is
`TypeAStraightening.IsTriangular.span_eq_top` at `BorelDouble.isTriangular`.  The image is
universally Laurent by a Laurent phenomenon for quantum coordinates
(`FurtherNotions.ClusterLaurent.mem_laurent_coordinatesAlong`), as the generators stay Laurent after
every single mutation (`FurtherNotions.ClusterLaurent.map_mem_regular_disc`).  Departures: the leading
exponents are taken for one linear weight on the lattice, the descent to `U_q` is proved in the
torus of the quotient lattice (`exists_injective_descent`), and the two square roots of `-1` are
replaced by `1` and `-1`.  The Chevalley generators are those of p.9 divided by `q - q⁻¹`, so their
commutator and their images follow by linearity. -/
theorem clusterEmbedding_proved (n : ℕ) (hn : 1 ≤ n) (v : (RatFunc ℚ)ˣ)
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
          ∀ x, ι' (BorelDouble.toUq _ _ n x) = RingQuot.mkAlgHom (RatFunc ℚ) _ (ι x) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ι, hι⟩ := exists_algHom_image v (n := n)
  obtain ⟨h₁, h₂, h₃⟩ :=
    embedding_of_hom (ratFunc_X_fourth_ne hv).1 (ratFunc_X_fourth_ne hv).2 ι hι
  intro c E F
  refine ⟨fun i j => ?_, ι, h₁, fun i => ?_, fun D _ _ j hj ks hks =>
    FurtherNotions.ClusterLaurent.map_mem_laurent (FurtherNotions.ClusterLaurent.ratFunc_pow_ne_one hv) ι hι
      hj ks hks, fun i => ⟨⟨_, (h₂ i).1⟩, (h₂ i).2⟩, h₃⟩
  · simp only [E, F, BorelDouble.chevalleyE, BorelDouble.chevalleyF, smul_mul_smul_comm, ← smul_sub]
    rcases eq_or_ne i j with rfl | h
    · have hrel : BorelDouble.E _ (v ^ 2) n i * BorelDouble.F (RatFunc ℚ) (v ^ 2) n i -
          BorelDouble.F _ (v ^ 2) n i * BorelDouble.E _ (v ^ 2) n i =
            ((((v ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) - ((v ^ 2)⁻¹ : (RatFunc ℚ)ˣ))) •
              (BorelDouble.K _ _ n i - BorelDouble.K' _ _ n i) := by
        have h := BorelDouble.mk_eq_of_rel
          (BorelDouble.Rel.E_F (k := RatFunc ℚ) (q := v ^ 2) i)
        rw [map_sub, map_mul, map_mul, map_smul, map_sub] at h
        exact h
      rw [if_pos rfl, hrel, smul_smul]
      congr 1
      simp only [c]
      generalize (((v ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) - ((v ^ 2)⁻¹ : (RatFunc ℚ)ˣ)) = d
      by_cases hd : d = 0
      · simp [hd]
      · field_simp
    · have hrel : BorelDouble.E _ (v ^ 2) n i * BorelDouble.F (RatFunc ℚ) (v ^ 2) n j =
          BorelDouble.F _ (v ^ 2) n j * BorelDouble.E _ (v ^ 2) n i := by
        simpa [BorelDouble.E, BorelDouble.F] using
          BorelDouble.mk_eq_of_rel
            (BorelDouble.Rel.E_F_ne (k := RatFunc ℚ) (q := v ^ 2) i j h)
      rw [if_neg h, hrel, sub_self, smul_zero]
  · obtain ⟨e, f, hk⟩ := image_values ι hι i
    exact ⟨by simp [E, BorelDouble.chevalleyE, c, map_smul, e],
      by simp [F, BorelDouble.chevalleyF, c, map_smul, f], hk⟩

end QuantumGroup.ClusterRealisation
