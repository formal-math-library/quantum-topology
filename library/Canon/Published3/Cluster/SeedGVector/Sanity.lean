import Canon.Cluster.GVector.Sanity
import Canon.Lemmas.Checks.Cluster.AdjacentChamber
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.TropicalRun
import Canon.Published3.Cluster.RankTwoMatrix
import Canon.Published3.Cluster.SeedGVector

/-!
# Tests for the g-vectors of seeds

The g-vectors of a seed are the points that become the basis vectors after the mutations to it. For
the neighbours of the initial seed they are the degrees of the cluster variables with principal
coefficients. In type `A₂` there are five g-vectors, and five mutations exchange the two indices.
-/

namespace Published3.Cluster.SeedGVector.Sanity

open _root_.Cluster GarsideBaxter.DonaldsonThomas Matrix

variable {I : Type*} [DecidableEq I]

/-- Property. The g-vector of the `i`-th cluster variable is the only tropical point whose
coordinates after the mutations are those of the `i`-th basis vector. -/
theorem tropicalXRun_eq_iff (b : Matrix I I ℤ) (ks : List I) (i : I) (g : I → ℤ) :
    tropicalXRun b ks g = Pi.single i 1 ↔ g = seedGVector b ks i := by
  constructor
  · intro h
    rw [seedGVector, ← h, tropicalXRun_reverse]
  · rintro rfl
    have h := tropicalXRun_reverse (ks.foldl (matrixMutation id) b) ks.reverse (Pi.single i 1)
    rwa [foldl_matrixMutation_reverse, List.reverse_reverse] at h

/-- Property. After one mutation, in the direction `k`, the new variable has the g-vector
`-f k + ∑ [-b i k]₊ • f i`, and the other g-vectors are basis vectors. -/
theorem one_mutation (b : Matrix I I ℤ) (k : I) :
    (∀ i, seedGVector b [k] k i = if i = k then -1 else max (-b i k) 0) ∧
      ∀ i, i ≠ k → seedGVector b [k] i = Pi.single i 1 := by
  refine ⟨fun i => ?_, fun i hi => funext fun a => ?_⟩
  · by_cases hi : i = k
    · simp [seedGVector, tropicalXRun, tropicalXMutation, hi]
    · have h : matrixMutation id b k i k = -b i k := by simp [matrixMutation]
      simp only [seedGVector, List.foldl_cons, List.foldl_nil, List.reverse_singleton, tropicalXRun,
        tropicalXMutation, hi, if_false, h, Pi.single_eq_same, Pi.single_eq_of_ne hi, Int.sign_neg]
      rcases lt_trichotomy (b i k) 0 with hb | hb | hb
      · simp [Int.sign_eq_neg_one_of_neg hb, hb.le]
      · simp [hb]
      · simp [Int.sign_eq_one_of_pos hb, hb.le]
  · by_cases ha : a = k
    · subst ha
      simp [seedGVector, tropicalXRun, tropicalXMutation, Pi.single_eq_of_ne hi.symm]
    · simp [seedGVector, tropicalXRun, tropicalXMutation, ha, Pi.single_eq_of_ne hi.symm]

/-- Property. For the neighbours of the initial seed the g-vectors are those of Fomin and
Zelevinsky, the degrees of the cluster variables with principal coefficients. -/
theorem isGVector_neighbour {n : ℕ} (ε : Matrix (Fin n) (Fin n) ℤ) (k i : Fin n) (hε : ε k k = 0) :
    IsGVector ε ((Checks.ClusterChamber.adjacentSeed ε k).1 (Fin.castAdd n i))
      (seedGVector εᵀ [k] i) := by
  rcases eq_or_ne i k with rfl | hi
  · convert Checks.ClusterChamber.isGVector_mutationAt ε i using 1
    ext a
    rw [(one_mutation εᵀ i).1]
    rcases eq_or_ne a i with rfl | ha
    · simp [hε]
    · simp [ha]
  · rw [(one_mutation εᵀ k).2 i hi]
    convert (GVectorSanity.isGVector_variables (k := ℚ) (ε := ε) i).1 using 1
    have : Fin.castAdd n i ≠ Fin.castAdd n k := fun h => hi (Fin.castAdd_injective _ _ h)
    simp [Checks.ClusterChamber.adjacentSeed, SkewSymmetrizableSeed.mutationAt, this,
      principalInitialSeed]

/-- Property. The columns of indices at which no mutation takes place, such as frozen ones, play no
part. -/
theorem seedGVector_congr {b b' : Matrix I I ℤ} (ex : Set I) (ks : List I) (hks : ∀ k ∈ ks, k ∈ ex)
    (h : ∀ i, ∀ j ∈ ex, b i j = b' i j) : seedGVector b ks = seedGVector b' ks := by
  have hmut : ∀ {b b' : Matrix I I ℤ} (k : I), k ∈ ex → (∀ i, ∀ j ∈ ex, b i j = b' i j) →
      ∀ i, ∀ j ∈ ex, matrixMutation id b k i j = matrixMutation id b' k i j := by
    intro b b' k hk h i j hj
    simp [matrixMutation, h _ j hj, h _ k hk]
  have hfold : ∀ (ls : List I) (b b' : Matrix I I ℤ), (∀ k ∈ ls, k ∈ ex) →
      (∀ i, ∀ j ∈ ex, b i j = b' i j) →
        ∀ i, ∀ j ∈ ex, ls.foldl (matrixMutation id) b i j = ls.foldl (matrixMutation id) b' i j := by
    intro ls
    induction ls with
    | nil => exact fun _ _ _ h => h
    | cons k ls ih =>
      exact fun b b' hls h => ih _ _ (fun l hl => hls l (List.mem_cons_of_mem k hl))
        (hmut k (hls k List.mem_cons_self) h)
  have hrun : ∀ (ls : List I) (b b' : Matrix I I ℤ) (x : I → ℤ), (∀ k ∈ ls, k ∈ ex) →
      (∀ i, ∀ j ∈ ex, b i j = b' i j) → tropicalXRun b ls x = tropicalXRun b' ls x := by
    intro ls
    induction ls with
    | nil => exact fun _ _ _ _ _ => rfl
    | cons k ls ih =>
      intro b b' x hls h
      have hk := hls k List.mem_cons_self
      have hx : tropicalXMutation b k x = tropicalXMutation b' k x := by
        ext i
        simp [tropicalXMutation, h i k hk]
      rw [tropicalXRun, tropicalXRun, hx]
      exact ih _ _ _ (fun l hl => hls l (List.mem_cons_of_mem k hl)) (hmut k hk h)
  exact funext fun i => hrun _ _ _ _ (fun k hk => hks k (List.mem_reverse.1 hk))
    (hfold ks b b' hks h)

/-- Value. In type `A₂` the g-vectors of the five seeds, and after five mutations the basis vectors
in the other order. -/
theorem a2_values :
    (seedGVector (rankTwoMatrix 1 1 1) [] = ![![1, 0], ![0, 1]]) ∧
    (seedGVector (rankTwoMatrix 1 1 1) [0] = ![![-1, 0], ![0, 1]]) ∧
    (seedGVector (rankTwoMatrix 1 1 1) [0, 1] = ![![-1, 0], ![0, -1]]) ∧
    (seedGVector (rankTwoMatrix 1 1 1) [0, 1, 0] = ![![1, -1], ![0, -1]]) ∧
    (seedGVector (rankTwoMatrix 1 1 1) [0, 1, 0, 1] = ![![1, -1], ![1, 0]]) ∧
    (seedGVector (rankTwoMatrix 1 1 1) [0, 1, 0, 1, 0] = ![![0, 1], ![1, 0]]) := by
  decide

end Published3.Cluster.SeedGVector.Sanity
