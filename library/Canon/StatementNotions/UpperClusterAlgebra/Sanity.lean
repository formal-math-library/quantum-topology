import Canon.Cluster.LogCanonical
import Canon.Lemmas.Cluster.LaurentPhenomenon.Semifield
import Canon.Lemmas.Cluster.SemifieldSeed.Basic
import Canon.Lemmas.StatementNotions.UpperClusterAlgebra.AtOne
import Canon.Lemmas.StatementNotions.UpperClusterAlgebra.InitialSeed
import Canon.Lemmas.StatementNotions.UpperClusterAlgebra.IntegrallyClosed
import Canon.Lemmas.StatementNotions.UpperClusterAlgebra.Inverse
import Canon.Lemmas.StatementNotions.UpperClusterAlgebra.IsolatedPair
import Canon.Lemmas.StatementNotions.UpperClusterAlgebra.LaurentHom
import Canon.Lemmas.StatementNotions.UpperClusterAlgebra.LaurentRings
import Canon.Lemmas.StatementNotions.UpperClusterAlgebra.Markov
import Canon.Lemmas.StatementNotions.UpperClusterAlgebra.RankOne
import Canon.Lemmas.StatementNotions.UpperClusterAlgebra.ValuePair
import Canon.StatementNotions.UpperClusterAlgebra
import Canon.Lemmas.StatementNotions.UpperClusterAlgebra.Clusters

/-!
# Tests of upper cluster algebras
-/

namespace Supplements.UpperClusterAlgebraTest

open Cluster ClusterAlgebra StatementNotions StatementNotions.upperClusterAlgebra

/-! ### Seed mutation -/

section SeedMutation

variable {P : Type*} [CoefficientSemifield P] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {R K : Type*} [CommRing R] [Field K] [Algebra R K] {c : P →* R} {x : ι → K} {y : ι → P}
  {B : Matrix ι ι ℤ} {k : ι}

/-- On the seeds of a cluster algebra over `ℤP` it is their mutation. -/
theorem mutate_of_semifieldSeed {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
    (S : SemifieldSeed P F ι) (k : ι) :
    mutate (MonoidAlgebra.of ℤ P) (S.x, S.y, S.B) k =
      ((S.mutate k).x, (S.mutate k).y, (S.mutate k).B) := rfl

/-- Without coefficients it is the mutation of the pair `(x, B)`. -/
theorem mutate_one {m : ℕ} (x : Fin m → K) (y : Fin m → P) (B : Matrix (Fin m) (Fin m) ℤ)
    (k : Fin m) :
    ((mutate (1 : P →* R) (x, y, B) k).1,
        (mutate (1 : P →* R) (x, y, B) k).2.2.submatrix id Subtype.val) =
      SkewSymmetrizableSeed.mutationAt ⟨k, Finset.mem_univ k⟩ x (B.submatrix id Subtype.val) := by
  refine Prod.ext (by simp [mutate, SkewSymmetrizableSeed.mutationAt]) ?_
  ext i j
  simp [mutate, SkewSymmetrizableSeed.mutationAt, matrixMutation, Subtype.ext_iff]

/-- The exchange relation, and the variables that stay. -/
theorem mutate_x (hx : x k ≠ 0) :
    (mutate c (x, y, B) k).1 k * x k * algebraMap R K (c (y k + 1)) =
        algebraMap R K (c (y k)) * ∏ i, x i ^ (B i k).toNat + ∏ i, x i ^ (-B i k).toNat ∧
      ∀ j, j ≠ k → (mutate c (x, y, B) k).1 j = x j := by
  have hc : algebraMap R K (c (y k + 1)) ≠ 0 :=
    (((Group.isUnit _).map c).map (algebraMap R K)).ne_zero
  refine ⟨?_, fun j hj => Function.update_of_ne hj ..⟩
  rw [show (mutate c (x, y, B) k).1 k = _ from Function.update_self ..]
  field_simp

/-- A seed mutated twice in one direction comes back. -/
theorem mutate_mutate (hB : B k k = 0) (hx : x k ≠ 0) (hx' : (mutate c (x, y, B) k).1 k ≠ 0) :
    mutate c (mutate c (x, y, B) k) k = (x, y, B) := by
  obtain ⟨h1, h2⟩ := mutate_x (c := c) (y := y) (B := B) hx
  have hy : (y k)⁻¹ + 1 = (y k + 1) * (y k)⁻¹ := SemifieldSeed.inv_add_one _
  have hy' : (mutate c (x, y, B) k).2.1 k = (y k)⁻¹ := if_pos rfl
  have hy'' : ∀ j, j ≠ k → (mutate c (x, y, B) k).2.1 j =
    y j * y k ^ max (B k j) 0 * (y k + 1) ^ (-B k j) := fun j hj => if_neg hj
  have hB' : (mutate c (x, y, B) k).2.2 = matrixMutation id B k := rfl
  have hcol : ∀ i, (mutate c (x, y, B) k).2.2 i k = -B i k := fun i => by
    simp [hB', matrixMutation]
  have hrow : ∀ i, (mutate c (x, y, B) k).2.2 k i = -B k i := fun i => by
    simp [hB', matrixMutation]
  generalize mutate c (x, y, B) k = S at *
  obtain ⟨x', y', B'⟩ := S
  dsimp only at *
  obtain ⟨h3, h4⟩ := mutate_x (c := c) (y := y') (B := B') hx'
  have hprod : ∀ f : ι → ℕ, f k = 0 → ∏ l, x' l ^ f l = ∏ l, x l ^ f l := fun f hf =>
    Finset.prod_congr rfl fun l _ => by
      rcases eq_or_ne l k with rfl | hl
      · simp [hf]
      · rw [h2 l hl]
  simp only [hcol, neg_neg, hy', hy, map_mul] at h3
  rw [hprod _ (by simp [hB]), hprod _ (by simp [hB])] at h3
  have hc : ∀ p : P, algebraMap R K (c p) ≠ 0 := fun p =>
    (((Group.isUnit p).map c).map (algebraMap R K)).ne_zero
  have h5 : algebraMap R K (c (y k)) * algebraMap R K (c (y k)⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
  refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) ?_)
  · rcases eq_or_ne j k with rfl | hj
    · refine mul_right_cancel₀ (mul_ne_zero hx' (hc (y j + 1))) ?_
      dsimp only
      linear_combination algebraMap R K (c (y j)) * h3 - h1 + (∏ l, x l ^ (-B l j).toNat -
        (mutate c (x', y', B') j).1 j * x' j * algebraMap R K (c (y j + 1))) * h5
    · exact (h4 j hj).trans (h2 j hj)
  · rcases eq_or_ne j k with rfl | hj
    · refine (if_pos rfl).trans ?_
      rw [hy', inv_inv]
    · refine (if_neg hj).trans ?_
      simp only [hy', hy, hrow, hy'' j hj, neg_neg, mul_zpow, inv_zpow, zpow_neg]
      have : max (B k j) 0 = max (-B k j) 0 + B k j := by omega
      rw [this, zpow_add]
      simp [mul_comm, mul_left_comm, mul_assoc]
  · exact (congrArg (matrixMutation id · k) hB').trans (matrixMutation_matrixMutation id B k)

/-- Coefficients in a tropical semifield are further rows of the exchange matrix: their exponents
mutate with it, and its generators enter the exchange relation like the variables of the cluster. -/
theorem mutate_of_isTropicalSemifield {J : Type*} [Fintype J] [DecidableEq J] {u : J → P}
    (hu : IsTropicalSemifield u) (C : Matrix J ι ℤ) (hx : x k ≠ 0) :
    let S := mutate c (x, fun j => ∏ r, u r ^ C r j, B) k
    let z : ι ⊕ J → K := Sum.elim x fun r => algebraMap R K (c (u r))
    let A := Matrix.fromRows B C
    x k * S.1 k = ∏ l, z l ^ (A l k).toNat + ∏ l, z l ^ (-A l k).toNat ∧
      (∀ i j, S.2.2 i j = matrixMutation Sum.inl A k (.inl i) j) ∧
      ∀ j, S.2.1 j = ∏ r, u r ^ matrixMutation Sum.inl A k (.inr r) j := by
  intro S z A
  let φ : P →* K := (algebraMap R K).toMonoidHom.comp c
  have hφ : ∀ p, algebraMap R K (c p) = φ p := fun _ => rfl
  have hne : ∀ p, φ p ≠ 0 := fun p => ((Group.isUnit p).map φ).ne_zero
  refine ⟨?_, fun i j => by simp [S, A, mutate, matrixMutation], fun j => ?_⟩
  · have h1 := (mutate_x (c := c) (y := fun j => ∏ r, u r ^ C r j) (B := B) hx).1
    rw [UpperClusterAlgebra.prod_zpow_add_one hu] at h1
    simp only [hφ] at h1
    refine mul_right_cancel₀ (hne (∏ r, u r ^ min (C r k) 0)) (Eq.trans (by ring) (h1.trans ?_))
    simp only [Fintype.prod_sum_type, z, A, Sum.elim_inl, Sum.elim_inr, hφ, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr]
    have h2 : φ (∏ r, u r ^ C r k) =
        (∏ r, φ (u r) ^ (C r k).toNat) * φ (∏ r, u r ^ min (C r k) 0) := by
      rw [map_prod, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [map_zpow, map_zpow, ← zpow_natCast, ← zpow_add₀ (hne _)]
      congr 1
      omega
    have h3 : (∏ r, φ (u r) ^ (-C r k).toNat) * φ (∏ r, u r ^ min (C r k) 0) = 1 := by
      rw [map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun r _ => ?_
      rw [map_zpow, ← zpow_natCast, ← zpow_add₀ (hne _), show ((-C r k).toNat + min (C r k) 0) = 0 by
        omega, zpow_zero]
    rw [h2]
    linear_combination -(∏ i, x i ^ (-B i k).toNat) * h3
  · rcases eq_or_ne j k with rfl | hj
    · simp [S, A, mutate, matrixMutation]
    · simp only [S, A, mutate, matrixMutation, UpperClusterAlgebra.prod_zpow_add_one hu, if_neg hj,
        Matrix.of_apply, reduceCtorEq, false_or, Matrix.fromRows_apply_inr,
        Matrix.fromRows_apply_inl]
      rw [← Finset.prod_zpow, ← Finset.prod_zpow, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add]
      congr 1
      generalize C r k = a
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 (B k j) with hb | hb <;>
        simp only [abs_of_nonneg, abs_of_nonpos, max_eq_left, max_eq_right, min_eq_left,
          min_eq_right, ha, hb] <;> ring_nf <;> omega

/-- **The pentagon**: five alternate mutations of a seed of type `A₂` exchange its two labels,
whatever the coefficients, if no variable on the way is `0`. -/
theorem mutate_pentagon {x₀ x₁ : K} {y₀ y₁ : P}
    (h : ∀ (ks : List (Fin 2)) i,
      (ks.foldl (mutate c) (![x₀, x₁], ![y₀, y₁], !![0, 1; -1, 0])).1 i ≠ 0) :
    [0, 1, 0, 1, 0].foldl (mutate c) (![x₀, x₁], ![y₀, y₁], !![0, 1; -1, 0]) =
      (![x₁, x₀], ![y₁, y₀], !![0, -1; 1, 0]) := by
  have hM : matrixMutation id (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) 0 = !![0, -1; 1, 0] ∧
      matrixMutation id (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) 1 = !![0, 1; -1, 0] := by
    decide
  let φ : P →* K := (algebraMap R K).toMonoidHom.comp c
  have hφ : ∀ p, algebraMap R K (c p) = φ p := fun _ => rfl
  have hne : ∀ p, φ p ≠ 0 := fun p => ((Group.isUnit p).map φ).ne_zero
  have step0 : ∀ x₀ x₁ y₀ y₁, mutate c (![x₀, x₁], ![y₀, y₁], !![0, 1; -1, 0]) 0 =
      (![(φ y₀ + x₁) / (φ (y₀ + 1) * x₀), x₁], ![y₀⁻¹, y₁ * y₀ * (y₀ + 1)⁻¹],
        !![0, -1; 1, 0]) := fun x₀ x₁ y₀ y₁ => by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) hM.1) <;>
      fin_cases i <;> simp [mutate, Fin.prod_univ_two, hφ]
  have step1 : ∀ x₀ x₁ y₀ y₁, mutate c (![x₀, x₁], ![y₀, y₁], !![0, -1; 1, 0]) 1 =
      (![x₀, (φ y₁ + x₀) / (φ (y₁ + 1) * x₁)], ![y₀ * y₁ * (y₁ + 1)⁻¹, y₁⁻¹],
        !![0, 1; -1, 0]) := fun x₀ x₁ y₀ y₁ => by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) hM.2) <;>
      fin_cases i <;> simp [mutate, Fin.prod_univ_two, hφ]
  have add_one : ∀ p q : P, p * q⁻¹ + 1 = (p + q) * q⁻¹ := fun p q => by
    rw [CoefficientSemifield.add_mul, mul_inv_cancel]
  have inv_add_one : ∀ p : P, p⁻¹ + 1 = (1 + p) * p⁻¹ := fun p => by
    rw [← add_one, one_mul]
  have comm : ∀ {p q : P}, Additive.ofMul p = Additive.ofMul q → p = q := fun h => h
  obtain ⟨s, hs⟩ : ∃ s, y₀ + 1 = s := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, 1 + y₁ = t := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, y₁ * y₀ + s = d := ⟨_, rfl⟩
  have hdt : 1 + y₀ * t = d := by
    rw [← hd, ← hs, ← ht, mul_comm, CoefficientSemifield.add_mul, one_mul]
    ac_rfl
  have hst : y₁ + d = s * t := by
    rw [← hdt, ← hs, CoefficientSemifield.add_mul, one_mul, ← ht]
    ac_rfl
  have hx₀ : x₀ ≠ 0 := h [] 0
  have hx₁ : x₁ ≠ 0 := h [] 1
  let u := (φ y₀ + x₁) / (φ s * x₀)
  let v := (φ y₀ * (φ y₁ * x₀ + 1) + x₁) / (φ d * x₀ * x₁)
  let w := (φ y₁ * x₀ + 1) / (φ t * x₁)
  have e1 : mutate c (![x₀, x₁], ![y₀, y₁], !![0, 1; -1, 0]) 0 =
      (![u, x₁], ![y₀⁻¹, y₁ * y₀ * s⁻¹], !![0, -1; 1, 0]) := by
    rw [step0, hs]
  have hu : φ y₀ + x₁ ≠ 0 := fun h0 => h [0] 0 (by
    rw [List.foldl_cons, List.foldl_nil, e1]
    simp [u, h0])
  have e2 : mutate c (![u, x₁], ![y₀⁻¹, y₁ * y₀ * s⁻¹], !![0, -1; 1, 0]) 1 =
      (![u, v], ![y₁ * d⁻¹, s * (y₁ * y₀)⁻¹], !![0, 1; -1, 0]) := by
    have := hne y₀
    have := hne s
    have := hne d
    rw [step1, add_one, hd, show (φ (y₁ * y₀ * s⁻¹) + u) / (φ (d * s⁻¹) * x₁) = v by
      simp only [map_mul, map_inv, u, v]
      field_simp
      ring, show y₀⁻¹ * (y₁ * y₀ * s⁻¹) * (d * s⁻¹)⁻¹ = y₁ * d⁻¹ from comm (by
        simp only [ofMul_mul, ofMul_inv]; abel),
      show (y₁ * y₀ * s⁻¹)⁻¹ = s * (y₁ * y₀)⁻¹ from comm (by
        simp only [ofMul_mul, ofMul_inv]; abel)]
  have hv : φ y₀ * (φ y₁ * x₀ + 1) + x₁ ≠ 0 := fun h0 => h [0, 1] 1 (by
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, e1, e2]
    simp [v, h0])
  have e3 : mutate c (![u, v], ![y₁ * d⁻¹, s * (y₁ * y₀)⁻¹], !![0, 1; -1, 0]) 0 =
      (![w, v], ![d * y₁⁻¹, (y₀ * t)⁻¹], !![0, -1; 1, 0]) := by
    have := hne y₀
    have := hne s
    have := hne d
    have := hne t
    rw [step0, add_one, hst, show (φ (y₁ * d⁻¹) + v) / (φ (s * t * d⁻¹) * u) = w by
      simp only [map_mul, map_inv, u, v, w]
      field_simp
      ring, show (y₁ * d⁻¹)⁻¹ = d * y₁⁻¹ from comm (by
        simp only [ofMul_mul, ofMul_inv]; abel),
      show s * (y₁ * y₀)⁻¹ * (y₁ * d⁻¹) * (s * t * d⁻¹)⁻¹ = (y₀ * t)⁻¹ from comm (by
        simp only [ofMul_mul, ofMul_inv]; abel)]
  have hw : φ y₁ * x₀ + 1 ≠ 0 := fun h0 => h [0, 1, 0] 0 (by
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, e1, e2, e3]
    simp [w, h0])
  have e4 : mutate c (![w, v], ![d * y₁⁻¹, (y₀ * t)⁻¹], !![0, -1; 1, 0]) 1 =
      (![w, x₀], ![y₁⁻¹, y₀ * t], !![0, 1; -1, 0]) := by
    have := hne y₀
    have := hne d
    have := hne t
    rw [step1, inv_add_one, hdt, inv_inv, show (φ (y₀ * t)⁻¹ + w) / (φ (d * (y₀ * t)⁻¹) * v) = x₀ by
      simp only [map_mul, map_inv, v, w]
      field_simp
      ring, show d * y₁⁻¹ * (y₀ * t)⁻¹ * (d * (y₀ * t)⁻¹)⁻¹ = y₁⁻¹ from comm (by
        simp only [ofMul_mul, ofMul_inv]; abel)]
  have e5 : mutate c (![w, x₀], ![y₁⁻¹, y₀ * t], !![0, 1; -1, 0]) 0 =
      (![x₁, x₀], ![y₁, y₀], !![0, -1; 1, 0]) := by
    have := hne y₁
    have := hne t
    rw [step0, inv_add_one, ht, inv_inv, show (φ y₁⁻¹ + x₀) / (φ (t * y₁⁻¹) * w) = x₁ by
      simp only [map_mul, map_inv, w]
      field_simp
      ring, show y₀ * t * y₁⁻¹ * (t * y₁⁻¹)⁻¹ = y₀ from comm (by
        simp only [ofMul_mul, ofMul_inv]; abel)]
  simp only [List.foldl_cons, List.foldl_nil, e1, e2, e3, e4, e5]

end SeedMutation

end Supplements.UpperClusterAlgebraTest

namespace StatementNotions.UpperClusterAlgebraTest

open Cluster ClusterAlgebra
open UpperClusterAlgebra (mem_upperClusterAlgebra_iff)

/-! ### The definitions of the sources -/

section GroundRing

variable {P : Type*} [CoefficientSemifield P] {R K : Type*} [CommRing R] [Field K] [Algebra R K]

/-- The pairs `(x', B')` that mutations of pairs lead to from `(x, B)` are those that lists of
mutations of seeds make of `(x, y, B)`, without coefficients. -/
theorem labelledReachable_iff_exists_foldl {m : ℕ} {x : Fin m → K} (y : Fin m → P)
    {B : Matrix (Fin m) (Fin m) ℤ}
    {T : (Fin m → K) × Matrix (Fin m) (Finset.univ : Finset (Fin m)) ℤ} :
    SkewSymmetrizableSeed.LabelledReachable (x, B.submatrix id Subtype.val) T ↔
      ∃ ks : List (Fin m), T = ((ks.foldl (upperClusterAlgebra.mutate (1 : P →* R)) (x, y, B)).1,
        (ks.foldl (upperClusterAlgebra.mutate (1 : P →* R)) (x, y, B)).2.2.submatrix id
          Subtype.val) := by
  let f (t : (Fin m → K) × (Fin m → P) × Matrix (Fin m) (Fin m) ℤ) :
    (Fin m → K) × Matrix (Fin m) (Finset.univ : Finset (Fin m)) ℤ :=
    (t.1, t.2.2.submatrix id Subtype.val)
  have hf : ∀ t k, f (upperClusterAlgebra.mutate (1 : P →* R) t k) =
      SkewSymmetrizableSeed.mutationAt ⟨k, Finset.mem_univ k⟩ (f t).1 (f t).2 := fun t =>
    Supplements.UpperClusterAlgebraTest.mutate_one t.1 t.2.1 t.2.2
  constructor
  · intro hT
    induction hT with
    | refl => exact ⟨[], rfl⟩
    | tail _ h ih =>
      obtain ⟨⟨ks, rfl⟩, k, rfl⟩ := ih, h
      exact ⟨ks ++ [k.1], by rw [List.foldl_append]; exact (hf _ _).symm⟩
  · rintro ⟨ks, rfl⟩
    change SkewSymmetrizableSeed.LabelledReachable (f (x, y, B)) (f (ks.foldl _ _))
    induction ks using List.reverseRecOn with
    | nil => exact .refl
    | append_singleton ks k ih =>
      rw [List.foldl_append]
      exact ih.tail ⟨_, hf _ _⟩

/-- **The algebra of Moon and Wong**, without coefficients: the intersection of the rings
`R[y₁^±1, …, yₘ^±1]` over all pairs `(y, C)` that mutations of pairs lead to from `(x, B)`. -/
theorem mem_upperClusterAlgebra_iff_labelledReachable {m : ℕ} {x : Fin m → K}
    {hx : AlgebraicIndependent R x}
    {hK : Subfield.closure (Set.range (algebraMap R K) ∪ Set.range x) = ⊤} {y : Fin m → P}
    {B : Matrix (Fin m) (Fin m) ℤ} {hB : B.IsSkewSymmetrizable} {z : K} :
    z ∈ upperClusterAlgebra (1 : P →* R) hx hK y hB ↔
      ∀ T : (Fin m → K) × Matrix (Fin m) (Finset.univ : Finset (Fin m)) ℤ,
        SkewSymmetrizableSeed.LabelledReachable (x, B.submatrix id Subtype.val) T →
          z ∈ Algebra.adjoin R (Set.range T.1 ∪ Set.range fun i => (T.1 i)⁻¹) := by
  rw [upperClusterAlgebra, Algebra.mem_iInf]
  simp only [labelledReachable_iff_exists_foldl (R := R) y, forall_exists_index,
    forall_eq_apply_imp_iff]

/-- **The seeds of Moon and Wong**, whose exchange matrix `B` is skew-symmetric. A mutation of
`(x, B)` in direction `k` gives `(x', B')` with the exchange relation
`x_k x'_k = ∏_{b_jk > 0} x_j ^ b_jk + ∏_{b_jk < 0} x_j ^ (-b_jk)`, with `x'_i = x_i` for `i ≠ k` and with
their matrix mutation for `B'`. The upper cluster algebra of `(x, B)` is the intersection of the rings
`R[x'₁^±1, …, x'ₘ^±1]` over all pairs `(x', B')` that such mutations lead to. In characteristic two no
column of `B` may be zero, as the exchange relation would then say `x_k x'_k = 1 + 1 = 0`. -/
theorem mem_upperClusterAlgebra_iff_of_transpose_eq_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → K} (hx : AlgebraicIndependent R x)
    (hK : Subfield.closure (Set.range (algebraMap R K) ∪ Set.range x) = ⊤) (y : ι → P)
    {B : Matrix ι ι ℤ} (hB : B.transpose = -B) (h2 : (2 : R) ≠ 0 ∨ ∀ k, ∃ j, B j k ≠ 0) {z : K} :
    z ∈ upperClusterAlgebra (1 : P →* R) hx hK y
        (B := B) ⟨1, fun _ => one_pos, fun i j => by simpa using congrFun₂ hB j i⟩ ↔
      ∀ T : (ι → K) × Matrix ι ι ℤ,
        Relation.ReflTransGen (fun S T => ∃ k,
            S.1 k * T.1 k = ∏ j with 0 < S.2 j k, S.1 j ^ S.2 j k +
              ∏ j with S.2 j k < 0, S.1 j ^ (-S.2 j k) ∧
            (∀ i, i ≠ k → T.1 i = S.1 i) ∧
            ∀ i j, T.2 i j = if i = k ∨ j = k then -S.2 i j else
              S.2 i j + (|S.2 i k| * S.2 k j + S.2 i k * |S.2 k j|) / 2) (x, B) T →
          z ∈ Algebra.adjoin R (Set.range T.1 ∪ Set.range fun i => (T.1 i)⁻¹) := by
  have hB' : B.IsSkewSymmetrizable :=
    ⟨1, fun _ => one_pos, fun i j => by simpa using congrFun₂ hB j i⟩
  have := (algebraMap R K).domain_nontrivial
  let s (ks : List ι) := ks.foldl (upperClusterAlgebra.mutate (1 : P →* R)) (x, y, B)
  have hs (ks : List ι) (k : ι) :
      s (ks ++ [k]) = upperClusterAlgebra.mutate (1 : P →* R) (s ks) k := by
    simp only [s, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hne (ks : List ι) (k : ι) : (s ks).1 k ≠ 0 := by
    suffices h : AlgebraicIndependent R (s ks).1 ∧ (s ks).2.2.IsSkewSymmetrizable ∧
      ((2 : R) ≠ 0 ∨ ∀ k, ∃ j, (s ks).2.2 j k ≠ 0) from h.1.ne_zero k
    induction ks using List.reverseRecOn with
    | nil => exact ⟨hx, hB', h2⟩
    | append_singleton ks k ih =>
      rw [hs]
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨UpperClusterAlgebra.algebraicIndependent_mutate h1 h2 k ?_,
        isSkewSymmetrizable_matrixMutation h2 k, h3.imp_right fun h j => ?_⟩
      · simpa using UpperClusterAlgebra.prod_add_prod_ne_zero h1 (h3.imp_right fun h => h k)
      · by_contra! h0
        obtain ⟨i, hi⟩ := h j
        refine hi ((congrFun₂ (matrixMutation_matrixMutation id (s ks).2.2 k) i j).symm.trans ?_)
        change ∀ i, matrixMutation id (s ks).2.2 k i j = 0 at h0
        rw [matrixMutation, Matrix.of_apply]
        simp [h0]
  have hpos (v : ι → K) (b : ι → ℤ) : ∏ i, v i ^ (b i).toNat = ∏ i with 0 < b i, v i ^ b i := by
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [← zpow_natCast, Int.toNat_of_nonneg h.le]
    · rw [Int.toNat_of_nonpos (not_lt.1 h), pow_zero]
  have hex (t : (ι → K) × (ι → P) × Matrix ι ι ℤ) {k : ι} (hk : t.1 k ≠ 0) :
      t.1 k * (upperClusterAlgebra.mutate (1 : P →* R) t k).1 k =
        ∏ j with 0 < t.2.2 j k, t.1 j ^ t.2.2 j k +
          ∏ j with t.2.2 j k < 0, t.1 j ^ (-t.2.2 j k) := by
    have h1 := hpos t.1 fun j => t.2.2 j k
    have h2 := hpos t.1 fun j => -t.2.2 j k
    simp only [Left.neg_pos_iff] at h2
    rw [← h1, ← h2]
    simp only [upperClusterAlgebra.mutate, Function.update_self, MonoidHom.one_apply, map_one,
      one_mul]
    exact mul_div_cancel₀ _ hk
  refine Algebra.mem_iInf.trans ⟨fun hz T hT => ?_, fun hz ks => ?_⟩
  · suffices h : ∃ ks, T = ((s ks).1, (s ks).2.2) by
      obtain ⟨ks, rfl⟩ := h
      exact hz ks
    induction hT with
    | refl => exact ⟨[], rfl⟩
    | tail _ h ih =>
      obtain ⟨⟨ks, rfl⟩, k, h1, h2, h3⟩ := ih, h
      refine ⟨ks ++ [k], ?_⟩
      rw [hs]
      refine Prod.ext (funext fun i => ?_) (Matrix.ext h3)
      rcases eq_or_ne i k with rfl | hi
      · exact mul_left_cancel₀ (hne ks i) (h1.trans (hex _ (hne ks i)).symm)
      · exact (h2 i hi).trans (Function.update_of_ne hi ..).symm
  · refine hz ((s ks).1, (s ks).2.2) ?_
    induction ks using List.reverseRecOn with
    | nil => exact .refl
    | append_singleton ks k ih =>
      rw [hs]
      exact ih.tail ⟨k, hex _ (hne ks k), fun i hi => Function.update_of_ne hi .., fun _ _ => rfl⟩

/-- **These are rings of Laurent polynomials**: all these clusters are algebraically independent over
the ground ring, when `2` is not zero in it. -/
theorem algebraicIndependent_of_labelledReachable (h2 : (2 : R) ≠ 0) {m : ℕ} {x : Fin m → K}
    (hx : AlgebraicIndependent R x) {B : Matrix (Fin m) (Fin m) ℤ} (hB : B.IsSkewSymmetrizable)
    {T : (Fin m → K) × Matrix (Fin m) (Finset.univ : Finset (Fin m)) ℤ}
    (hT : SkewSymmetrizableSeed.LabelledReachable (x, B.submatrix id Subtype.val) T) :
    AlgebraicIndependent R T.1 := by
  obtain ⟨ks, rfl⟩ := (labelledReachable_iff_exists_foldl (R := R)
    (1 : Fin m → TropicalSemifield (Fin 0))).1 hT
  exact UpperClusterAlgebra.algebraicIndependent_foldl_mutate h2 hx hB ks

open UpperClusterAlgebra (value labelledReachable_valuePair_iff) in
/-- **The Laurent phenomenon over the ground ring**: without coefficients, the variables of all
clusters that mutations lead to lie in the upper cluster algebra, when `2` is not zero in the ground
ring. -/
theorem mem_upperClusterAlgebra_of_labelledReachable (h2 : (2 : R) ≠ 0) {m : ℕ} {x : Fin m → K}
    (hx : AlgebraicIndependent R x)
    (hK : Subfield.closure (Set.range (algebraMap R K) ∪ Set.range x) = ⊤) (y : Fin m → P)
    {B : Matrix (Fin m) (Fin m) ℤ} (hB : B.IsSkewSymmetrizable)
    {T : (Fin m → K) × Matrix (Fin m) (Finset.univ : Finset (Fin m)) ℤ}
    (hT : SkewSymmetrizableSeed.LabelledReachable (x, B.submatrix id Subtype.val) T) (i : Fin m) :
    T.1 i ∈ upperClusterAlgebra (1 : P →* R) hx hK y hB := by
  have := (algebraMap R K).domain_nontrivial
  obtain ⟨Q, _, _, F, _, _, S, rfl⟩ := exists_seed_of_subsingleton hB
  obtain ⟨φ, hf, hφ⟩ := exists_ringHom_laurentRing S
    ((Int.castRingHom K).comp (MonoidAlgebra.lift ℤ ℤ Q 1).toRingHom) hx.ne_zero
  let _ := φ.toAlgebra
  have hS : value K (.refl S) = x := funext fun i => hφ i _
  subst hS
  have h0 (U : SemifieldSeed Q F (Fin m)) (hU : S.Reachable U) (i : Fin m) : value K hU i ≠ 0 :=
    (UpperClusterAlgebra.algebraicIndependent_value K hx (.inl h2) hU).ne_zero i
  obtain ⟨U, hU, rfl⟩ := (labelledReachable_valuePair_iff K h0).1 hT
  refine mem_upperClusterAlgebra_iff_labelledReachable.2 fun _ h => ?_
  obtain ⟨V, hV, rfl⟩ := (labelledReachable_valuePair_iff K h0).1 h
  let A := Algebra.adjoin R (Set.range (value K hV) ∪ Set.range fun i => (value K hV i)⁻¹)
  let v (j : Fin m) : S.laurentRing := ⟨V.x j, SemifieldSeed.mem_laurentRing_of_reachable hV j⟩
  have hA (p : MvPolynomial (Fin m) (MonoidAlgebra ℤ Q)) : φ (MvPolynomial.aeval v p) ∈ A := by
    induction p using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.aeval_C, hf]; exact intCast_mem A _
    | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul, map_mul, MvPolynomial.aeval_X]
      exact mul_mem hp (Algebra.subset_adjoin (.inl ⟨j, rfl⟩))
  obtain ⟨N, p, hp⟩ := exists_mul_prod_pow_eq V
    (SemifieldSeed.mem_laurentRing_of_reachable (hV.symm.trans hU) i)
  have h1 : value K hU i * (∏ j, value K hV j) ^ N = φ (MvPolynomial.aeval v p) := by
    refine Eq.trans ?_ (congrArg φ (Subtype.ext (a1 := ⟨U.x i,
      SemifieldSeed.mem_laurentRing_of_reachable hU i⟩ * (∏ j, v j) ^ N) ?_))
    · rw [map_mul, map_pow, map_prod]
      rfl
    · simpa [v] using hp.trans (MvPolynomial.comp_aeval_apply (f := v) S.laurentRing.val p).symm
  have h2 : value K hU i = φ (MvPolynomial.aeval v p) * (∏ j, (value K hV j)⁻¹) ^ N := by
    rw [← h1, Finset.prod_inv_distrib, inv_pow, mul_inv_cancel_right₀]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun j _ => h0 V hV j)
  change value K hU i ∈ A
  rw [h2]
  exact A.mul_mem (hA p) (A.pow_mem (A.prod_mem fun j _ =>
    Algebra.subset_adjoin (.inr ⟨j, rfl⟩)) N)

end GroundRing

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The upper cluster algebra of a seed over the group ring of its coefficients. -/
noncomputable abbrev upper (S : SemifieldSeed P F ι) : Subalgebra (MonoidAlgebra ℤ P) F :=
  upperClusterAlgebra (MonoidAlgebra.of ℤ P) S.algebraicIndependent S.generates S.y
    S.skewSymmetrizable

/-- **The algebra of Berenstein, Fomin and Zelevinsky**, with coefficients: the intersection of the
rings `ℤP[x₁^±1, …, xₙ^±1]` over all seeds reached from the first one. -/
theorem upperClusterAlgebra_eq_iInf_laurentRing (S : SemifieldSeed P F ι) :
    upper S = ⨅ T : {T : SemifieldSeed P F ι // S.Reachable T}, T.1.laurentRing :=
  SetLike.ext fun _ => mem_upperClusterAlgebra_iff.trans (by simp [Algebra.mem_iInf])

/-! ### Properties -/

/-- All seeds of a cluster algebra give the same upper cluster algebra. -/
theorem upperClusterAlgebra_eq_of_reachable {S T : SemifieldSeed P F ι} (h : S.Reachable T) :
    upper T = upper S := by
  ext z
  simp_rw [mem_upperClusterAlgebra_iff]
  exact ⟨fun hz U hU => hz U (h.symm.trans hU), fun hz U hU => hz U (h.trans hU)⟩

/-- The upper cluster algebra contains the cluster algebra: this is the Laurent phenomenon. -/
theorem clusterAlgebra_le_upperClusterAlgebra (S : SemifieldSeed P F ι) :
    S.clusterAlgebra ≤ upper S := fun z hz => by
  refine mem_upperClusterAlgebra_iff.2 fun T hT => ?_
  refine Algebra.adjoin_le (fun z hz => ?_) hz
  obtain ⟨U, hU, i, rfl⟩ := SemifieldSeed.mem_clusterVariables.1 hz
  exact SemifieldSeed.mem_laurentRing_of_reachable (hT.symm.trans hU) i

/-- If the group ring of the coefficients is integrally closed, then so is the upper cluster
algebra. -/
theorem mem_upperClusterAlgebra_of_isIntegral [IsIntegrallyClosed (MonoidAlgebra ℤ P)]
    {S : SemifieldSeed P F ι} {z : F}
    (hz : IsIntegral (upper S) z) : z ∈ upper S := by
  refine mem_upperClusterAlgebra_iff.2 fun T hT => mem_laurentRing_of_isIntegral T ?_
  have hle : upper S ≤ T.laurentRing := fun w hw => mem_upperClusterAlgebra_iff.1 hw T hT
  obtain ⟨p, hp, h0⟩ := hz
  refine ⟨p.map (Subalgebra.inclusion hle).toRingHom, hp.map _, ?_⟩
  rwa [Polynomial.eval₂_map]

/-- No cluster variable has an inverse in the upper cluster algebra. -/
theorem inv_x_notMem_upperClusterAlgebra (S : SemifieldSeed P F ι) (k : ι) :
    (S.x k)⁻¹ ∉ upper S := fun h =>
  inv_x_notMem_laurentRing S k (mem_upperClusterAlgebra_iff.1 h _ (S.reachable_mutate k))

/-! ### Examples -/

/-- In rank one the upper cluster algebra is generated by the two cluster variables, so it is the
cluster algebra. -/
theorem upperClusterAlgebra_rank_one (S : SemifieldSeed P F (Fin 1)) :
    upper S = Algebra.adjoin (MonoidAlgebra ℤ P) {S.x 0, (S.mutate 0).x 0} ∧
      upper S = S.clusterAlgebra := by
  have h1 : upper S ≤ Algebra.adjoin (MonoidAlgebra ℤ P) {S.x 0, (S.mutate 0).x 0} := fun z hz =>
    mem_adjoin_pair_of_mem_laurentRing (mem_upperClusterAlgebra_iff.1 hz S (.refl S))
      (mem_upperClusterAlgebra_iff.1 hz _ (S.reachable_mutate 0))
  have h2 : Algebra.adjoin (MonoidAlgebra ℤ P) {S.x 0, (S.mutate 0).x 0} ≤ S.clusterAlgebra := by
    refine Algebra.adjoin_mono ?_
    rintro z (rfl | rfl)
    · exact SemifieldSeed.mem_clusterVariables.2 ⟨S, .refl S, 0, rfl⟩
    · exact SemifieldSeed.mem_clusterVariables.2 ⟨_, S.reachable_mutate 0, 0, rfl⟩
  have h3 := clusterAlgebra_le_upperClusterAlgebra S
  exact ⟨le_antisymm h1 (h2.trans h3), le_antisymm (h1.trans h2) h3⟩

/-- The cluster algebra of the once-punctured torus, without coefficients, is smaller than its upper
cluster algebra, which has the element `(x² + y² + z²) / (x y z)`. -/
theorem clusterAlgebra_lt_upperClusterAlgebra_markov [Subsingleton P]
    {S : SemifieldSeed P F (Fin 3)} (hB : S.B = !![0, 2, -2; -2, 0, 2; 2, -2, 0]) :
    (S.x 0 ^ 2 + S.x 1 ^ 2 + S.x 2 ^ 2) / (S.x 0 * S.x 1 * S.x 2) ∈
        upper S ∧ S.clusterAlgebra < upper S := by
  have h : markovElement S ∈ upper S :=
    mem_upperClusterAlgebra_iff.2 fun T hT => markovElement_mem_laurentRing hB hT
  exact ⟨h, (clusterAlgebra_le_upperClusterAlgebra S).lt_of_not_ge fun h' =>
    markovElement_notMem_clusterAlgebra hB (h' h)⟩

/-- There are seeds whose upper cluster algebra is not the cluster algebra. -/
theorem exists_clusterAlgebra_lt_upperClusterAlgebra :
    ∃ (P : Type) (_ : CoefficientSemifield P) (F : Type) (_ : Field F)
      (_ : Algebra (MonoidAlgebra ℤ P) F) (S : SemifieldSeed P F (Fin 3)),
      S.clusterAlgebra < upper S := by
  obtain ⟨P, _, _, F, _, _, S, hS⟩ := exists_seed_of_subsingleton
    (B := !![0, 2, -2; -2, 0, 2; 2, -2, 0])
    ⟨1, fun _ => one_pos, fun i j => by fin_cases i <;> fin_cases j <;> rfl⟩
  exact ⟨P, _, F, _, _, S, (clusterAlgebra_lt_upperClusterAlgebra_markov hS).2⟩

/-- It is not enough to be a Laurent polynomial in a cluster and in the clusters one mutation away:
with zero exchange matrix and no coefficients `2 / (x y)` is one, and it is no Laurent polynomial in
the cluster `2 / x, 2 / y`. -/
theorem notMem_upperClusterAlgebra_of_isolated [Subsingleton P] {S : SemifieldSeed P F (Fin 2)}
    (hB : S.B = 0) :
    2 / (S.x 0 * S.x 1) ∈ S.laurentRing ∧
      (∀ k, 2 / (S.x 0 * S.x 1) ∈ (S.mutate k).laurentRing) ∧
      2 / (S.x 0 * S.x 1) ∉ upper S :=
  ⟨isolatedElement_mem S, isolatedElement_mem_laurentRing hB, fun h =>
    isolatedElement_notMem_laurentRing hB (mem_upperClusterAlgebra_iff.1 h _
      ((S.reachable_mutate 0).trans ((S.mutate 0).reachable_mutate 1)))⟩

/-- The ground ring matters: where `2` is invertible, as in `ℚ` and in the field with three elements,
the upper cluster algebra of a single label has the inverse of its variable. -/
theorem upperClusterAlgebra_eq_adjoin_of_isUnit_two {P : Type*} [CoefficientSemifield P]
    {R K : Type*} [CommRing R] [Field K] [Algebra R K] (h2 : IsUnit (2 : R)) {x : Fin 1 → K}
    (hx : AlgebraicIndependent R x)
    (hK : Subfield.closure (Set.range (algebraMap R K) ∪ Set.range x) = ⊤) (y : Fin 1 → P)
    (hB : (0 : Matrix (Fin 1) (Fin 1) ℤ).IsSkewSymmetrizable) :
    upperClusterAlgebra (1 : P →* R) hx hK y hB = Algebra.adjoin R {x 0, (x 0)⁻¹} := by
  obtain ⟨t, ht⟩ := h2
  have ht' : (algebraMap R K t) = 2 := by rw [ht, map_ofNat]
  have hne : ∀ u : Rˣ, algebraMap R K u ≠ 0 := fun u => (u.isUnit.map (algebraMap R K)).ne_zero
  have h : ∀ ks : List (Fin 1), ∃ u : Rˣ, ∃ z ∈ ({x 0, (x 0)⁻¹} : Set K),
      ((ks.foldl (upperClusterAlgebra.mutate (1 : P →* R)) (x, y, 0)).1 0 = algebraMap R K u * z ∧
        (ks.foldl (upperClusterAlgebra.mutate (1 : P →* R)) (x, y, 0)).2.2 = 0) := fun ks => by
    induction ks using List.reverseRecOn with
    | nil => exact ⟨1, x 0, .inl rfl, by simp, rfl⟩
    | append_singleton ks k ih =>
      obtain ⟨u, z, hz, h1, h2⟩ := ih
      refine ⟨t * u⁻¹, z⁻¹, ?_, ?_⟩
      · rcases hz with rfl | rfl <;> simp
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize ks.foldl (upperClusterAlgebra.mutate (1 : P →* R)) (x, y, 0) = s at h1 h2
      obtain ⟨x', y', B⟩ := s
      obtain rfl : B = 0 := h2
      refine ⟨?_, ?_⟩
      · have h3 : (algebraMap R K (u⁻¹ : Rˣ)) = (algebraMap R K u)⁻¹ :=
          eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
        have h4 : x' 0 = algebraMap R K u * z := h1
        simp [upperClusterAlgebra.mutate, Subsingleton.elim k 0, one_add_one_eq_two, ht', h3, h4]
        ring
      · ext i j
        simp [upperClusterAlgebra.mutate, matrixMutation]
  refine le_antisymm (fun z hz => Algebra.adjoin_mono (Set.union_subset ?_ ?_)
    (Algebra.mem_iInf.1 hz [])) (le_iInf fun ks => Algebra.adjoin_le ?_)
  · rintro _ ⟨i, rfl⟩
    exact .inl (by rw [Subsingleton.elim i 0]; rfl)
  · rintro _ ⟨i, rfl⟩
    exact .inr (by rw [Subsingleton.elim i 0]; rfl)
  · obtain ⟨u, z, hz, h1, -⟩ := h ks
    let x' := (ks.foldl (upperClusterAlgebra.mutate (1 : P →* R)) (x, y, 0)).1
    let A := Algebra.adjoin R (Set.range x' ∪ Set.range fun i => (x' i)⁻¹)
    have h3 : x' 0 ∈ A := Algebra.subset_adjoin (.inl ⟨0, rfl⟩)
    have h4 : (x' 0)⁻¹ ∈ A := Algebra.subset_adjoin (.inr ⟨0, rfl⟩)
    replace h3 := A.mul_mem (A.algebraMap_mem (u⁻¹ : Rˣ)) h3
    replace h4 := A.mul_mem (A.algebraMap_mem u) h4
    rw [show x' 0 = _ from h1, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at h3
    rw [show x' 0 = _ from h1, mul_inv, mul_inv_cancel_left₀ (hne u)] at h4
    rcases hz with rfl | rfl
    · exact Set.insert_subset h3 (Set.singleton_subset_iff.2 h4)
    · exact Set.insert_subset (inv_inv (x 0) ▸ h4) (Set.singleton_subset_iff.2 h3)

/-- A seed of geometric type and full rank is a quantum seed for the parameter `1`, with the same
upper cluster algebra. -/
theorem exists_quantumSeed_upperClusterAlgebra_eq {J : Type*} [Fintype J] [DecidableEq J]
    {u : J → P} (hu : IsTropicalSemifield u) (S : SemifieldSeed P F ι)
    (hB : ∀ i j, S.B i j = -S.B j i) {C : Matrix J ι ℤ} (hy : ∀ j, S.y j = ∏ r, u r ^ C r j)
    (hrank : ((Matrix.fromRows S.B C).map (fun z : ℤ => (z : ℚ))).rank = Fintype.card ι) :
    ∃ (ex : Finset (ι ⊕ J)) (Q : QuantumSeed (1 : ℤˣ) F ex),
      (∀ i, Q.M (Pi.single (.inl i) 1) = S.x i) ∧
      (∀ r, Q.M (Pi.single (.inr r) 1) = SemifieldSeed.coeff (u r)) ∧
      (Q.upperClusterAlgebra : Set F) = upper S := by
  obtain ⟨Q, hQ⟩ := UpperClusterAlgebra.exists_isSeedAtOne hu S hB hy hrank
  refine ⟨_, Q, fun i => ?_, fun r => ?_, Set.ext fun z => ?_⟩
  · rw [hQ.M_eq, UpperClusterAlgebra.extendedMonomial, SemifieldSeed.monomial,
      Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  · rw [hQ.M_eq, UpperClusterAlgebra.extendedMonomial, SemifieldSeed.monomial,
      Finset.prod_eq_single r (fun j _ hj => by simp [hj]) (by simp)]
    simp
  · exact (hQ.mem_upperClusterAlgebra_iff hu).trans mem_upperClusterAlgebra_iff.symm

end StatementNotions.UpperClusterAlgebraTest
