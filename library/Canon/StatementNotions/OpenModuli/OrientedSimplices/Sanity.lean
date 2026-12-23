/-
Tests for chains with coefficients in a power of a local system of lines.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.OrientedChains

/-!
# Tests for simplicial sets with orientations

* The Möbius line on infinite real projective space: a vertex is a nonzero chain; with odd powers
  as coefficients it is the boundary of a chain, so there is no homology in degree `0`, and with
  even powers it is not.
* A simplex that is its own reverse is `0` in odd powers.
* The trivial line on a simplicial set: the chains are free on the nondegenerate simplices.
* A simplex of dimension `n` with a line of degree `e` is a chain of degree `n + d e`.
-/

noncomputable section

namespace StatementNotions.OpenModuli.OrientedSimplicesSanity

universe u

open CategoryTheory Simplicial Opposite OrientedSimplicialSet

section General

variable {K : Type*} [CommRing K] {d : ℤ} {X : OrientedSimplicialSet.{u}}

/-- The boundary of an edge is its end minus its start. -/
theorem boundary_edge (σ : X.simplices _⦋1⦌) : boundary K d X (chain K d σ) =
    chain K d (X.simplices.δ 0 σ) - chain K d (X.simplices.δ 1 σ) := by
  rw [boundary_chain, faceSum, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

/-- A simplex that is its own reverse is no chain with coefficients in an odd power. -/
theorem chain_eq_zero_of_reverse_eq [Invertible (2 : K)] (hd : Odd d) {n : ℕ}
    {σ : X.simplices _⦋n⦌} (h : X.reverse σ = σ) : chain K d σ = 0 := by
  have h1 := chain_reverse (K := K) (d := d) σ
  rw [h, Int.negOnePow_odd d hd, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
    neg_one_smul] at h1
  have h2 : (2 : K) • chain K d σ = 0 := by
    rw [two_smul]
    nth_rw 1 [h1]
    exact neg_add_cancel _
  simpa using congrArg (fun x => (⅟2 : K) • x) h2

/-- A simplex of dimension `n` with a line of degree `e` has degree `n + d e` and no other one. -/
theorem degree_eq_of_mem {n : ℕ} {σ : X.simplices _⦋n⦌} (h0 : chain K d σ ≠ 0) {m : ℤ}
    (h : chain K d σ ∈ X.ofDegree K d m) : m = n + d * X.degree σ :=
  DirectSum.degree_eq_of_mem_mem (X.ofDegree K d) h (chain_mem σ) h0

end General

section Moebius

/-- The oriented simplices of infinite real projective space with its Möbius line: lists of signs,
one at each vertex. -/
def moebius (e : ℤ) : OrientedSimplicialSet.{0} where
  simplices :=
    { obj := fun m => Fin (m.unop.len + 1) → ℤˣ
      map := fun θ => ↾fun σ => σ ∘ θ.unop.toOrderHom }
  reverse σ := -σ
  degree _ := e
  reverse_reverse σ := neg_neg σ
  map_reverse _ _ := rfl
  degree_reverse _ := rfl
  degree_map _ _ := rfl

variable {K : Type*} [CommRing K] {d e : ℤ}

/-- A vertex of projective space with an orientation of the line over it. -/
def vertex (e : ℤ) (s : ℤˣ) : (moebius e).simplices _⦋0⦌ := fun _ => s

/-- With odd powers of the Möbius line, a vertex is a boundary. -/
theorem exists_boundary_eq_vertex [Invertible (2 : K)] (hd : Odd d) :
    ∃ c, boundary K d (moebius e) c = chain K d (vertex e 1) := by
  let σ : (moebius e).simplices _⦋1⦌ := ![-1, 1]
  refine ⟨(⅟2 : K) • chain K d σ, ?_⟩
  have h0 : (moebius e).simplices.δ 0 σ = vertex e 1 := funext fun i => by fin_cases i; rfl
  have h1 : (moebius e).simplices.δ 1 σ = (moebius e).reverse (vertex e 1) :=
    funext fun i => by fin_cases i; rfl
  rw [map_smul, boundary_edge, h0, h1, chain_reverse, Int.negOnePow_odd d hd, Units.val_neg,
    Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul, sub_neg_eq_add, ← two_smul K,
    smul_smul, invOf_mul_self, one_smul]

/-- The value of a chain at its vertices, with signs for odd powers. -/
def vertexValue (hd : Odd d) : (moebius e).Chains K d →ₗ[K] K :=
  lift (fun n σ => if n = 0 then ((σ 0 : ℤˣ) : ℤ) else 0) (fun n σ => by
    rw [Int.negOnePow_odd d hd]
    split_ifs
    · change (((-σ 0 : ℤˣ) : ℤ) : K) = _
      simp
    · simp) fun n σ h => if_neg fun h0 => by
      subst h0
      simp at h

/-- The chain of a vertex is not zero. -/
theorem chain_vertex_ne_zero [Nontrivial K] (hd : Odd d) : chain K d (vertex e 1) ≠ 0 := fun h => by
  have h2 : vertexValue (K := K) (e := e) hd (chain K d (vertex e 1)) = 1 :=
    (lift_chain _ _ _ (vertex e 1)).trans (by simp [vertex])
  rw [h, map_zero] at h2
  exact zero_ne_one h2

/-- With even powers of the Möbius line, a vertex is no boundary. -/
theorem boundary_ne_vertex [Nontrivial K] (hd : Even d) (c : (moebius e).Chains K d) :
    boundary K d (moebius e) c ≠ chain K d (vertex e 1) := fun h => by
  let φ : (moebius e).Chains K d →ₗ[K] K := lift (fun n _ => if n = 0 then 1 else 0)
    (fun n σ => by simp [Int.negOnePow_even d hd]) fun n σ h => if_neg fun h0 => by
      subst h0
      simp at h
  have hφ : ∀ {n : ℕ} (σ : (moebius e).simplices _⦋n⦌), φ (chain K d σ) = if n = 0 then 1 else 0 :=
    fun σ => lift_chain _ _ _ σ
  have h0 : φ ∘ₗ boundary K d (moebius e) = 0 := chains_ext fun {n} σ => by
    rw [LinearMap.comp_apply, boundary_chain, LinearMap.zero_apply]
    rcases n with _ | _ | n
    · exact map_zero φ
    · rw [faceSum, Fin.sum_univ_two]
      simp [hφ]
    · simp [faceSum, hφ]
  have h1 := congrArg φ h
  rw [hφ, if_pos rfl] at h1
  exact zero_ne_one ((LinearMap.congr_fun h0 c).symm.trans h1)

end Moebius

section TrivialLine

variable {K : Type*} [CommRing K] {d e : ℤ} (X : SSet.{u})

/-- The trivial line in degree `e` on a simplicial set: each simplex has two orientations. -/
def trivialLine (X : SSet.{u}) (e : ℤ) : OrientedSimplicialSet.{u} where
  simplices :=
    { obj := fun m => X.obj m × ℤˣ
      map := fun θ => ↾fun σ => (X.map θ σ.1, σ.2)
      map_id := fun m => by ext σ <;> simp
      map_comp := fun θ θ' => by ext σ <;> simp }
  reverse σ := (σ.1, -σ.2)
  degree _ := e
  reverse_reverse σ := Prod.ext rfl (neg_neg σ.2)
  map_reverse _ _ := rfl
  degree_reverse _ := rfl
  degree_map _ _ := rfl

variable {X}

/-- A simplex with an orientation of the trivial line. -/
def orient {n : ℕ} (x : X _⦋n⦌) (s : ℤˣ) : (trivialLine X e).simplices _⦋n⦌ := (x, s)

/-- The trivial line on a simplicial set: a simplex is degenerate if it is so without its
orientation. -/
theorem mem_degenerate_trivialLine {n : ℕ} (σ : (trivialLine X e).simplices _⦋n⦌) :
    σ ∈ (trivialLine X e).simplices.degenerate n ↔ σ.1 ∈ X.degenerate n := by
  constructor
  · rintro ⟨m, hm, θ, τ, rfl⟩
    exact ⟨m, hm, θ, τ.1, rfl⟩
  · rintro ⟨m, hm, θ, τ, hτ⟩
    exact ⟨m, hm, θ, (τ, σ.2), Prod.ext hτ rfl⟩

variable (K d) in
/-- The `d`-th power of an orientation of the trivial line. -/
def power (s : ℤˣ) : K := if s = 1 then 1 else ((d.negOnePow : ℤˣ) : ℤ)

theorem power_neg (s : ℤˣ) : power K d (-s) = ((d.negOnePow : ℤ) : K) * power K d s := by
  have h : ((d.negOnePow : ℤ) : K) * ((d.negOnePow : ℤ) : K) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp [power]
  · simpa [power] using h.symm

open Classical in
/-- The simplex of a nondegenerate simplex with an orientation, and `0` for other simplices. -/
def simplexValue (n : ℕ) (σ : (trivialLine X e).simplices _⦋n⦌) :
    (Σ n : ℕ, X.nonDegenerate n) →₀ K :=
  if h : σ.1 ∈ X.nonDegenerate n then Finsupp.single ⟨n, σ.1, h⟩ (power K d σ.2) else 0

variable (K d e X) in
/-- The chain of a combination of nondegenerate simplices. -/
def ofNonDegenerate : ((Σ n : ℕ, X.nonDegenerate n) →₀ K) →ₗ[K] (trivialLine X e).Chains K d :=
  Finsupp.linearCombination K fun σ => chain K d (orient σ.2.1 1)

/-- The chains with coefficients in a power of the trivial line are the chains on the nondegenerate
simplices. -/
def trivialChains : (trivialLine X e).Chains K d ≃ₗ[K] (Σ n : ℕ, X.nonDegenerate n) →₀ K :=
  LinearEquiv.ofLinearMap
    (lift (simplexValue (K := K) (d := d))
      (fun n σ => by
        by_cases h : σ.1 ∈ X.nonDegenerate n
        · refine (dif_pos h).trans ((congrArg _ (power_neg σ.2)).trans ?_)
          rw [simplexValue, dif_pos h, Finsupp.smul_single, smul_eq_mul]
          rfl
        · refine (dif_neg h).trans ?_
          rw [simplexValue, dif_neg h, smul_zero])
      fun n σ h => dif_neg fun h' => h' ((mem_degenerate_trivialLine σ).1 h))
    (ofNonDegenerate K d e X)
    (Finsupp.lhom_ext' fun σ => LinearMap.ext_ring (by
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, ofNonDegenerate,
        Finsupp.linearCombination_single, one_smul, LinearMap.id_apply]
      refine (lift_chain _ _ _ _).trans ((dif_pos σ.2.2).trans ?_)
      simp [power, orient]))
    (chains_ext fun {n} σ => by
      refine (congrArg (ofNonDegenerate K d e X) (lift_chain _ _ _ σ)).trans ?_
      rw [simplexValue]
      split_ifs with h
      · rw [ofNonDegenerate, Finsupp.linearCombination_single]
        rcases Int.units_eq_one_or σ.2 with hs | hs
        · rw [show orient (e := e) σ.1 1 = σ from Prod.ext rfl hs.symm]
          simp [power, hs]
        · have h1 : (trivialLine X e).reverse (orient σ.1 1) = σ := Prod.ext rfl hs.symm
          refine Eq.trans ?_ ((chain_reverse (orient (e := e) σ.1 1)).symm.trans
            (congrArg (chain K d) h1))
          simp [power, hs]
      · rw [map_zero]
        exact (chain_degenerate ((mem_degenerate_trivialLine σ).2 (not_not.1 h))).symm)

end TrivialLine

end StatementNotions.OpenModuli.OrientedSimplicesSanity

end
