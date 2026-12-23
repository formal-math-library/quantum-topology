import Canon.Other.Proofs.Lemmas.Algebra.Adic.Sum
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.TwistForm

/-!
# Tensor twist values from approximations in each leg

When in each leg a functional agrees with the twist form, multiplied by a power of `√ℏ`, to a
precision that grows with that power, a functional that is their product on the rescaled monomials
gives the tensor twist value to a given precision.

## Main statements

* `Canon.pow_mul_dvd_prod_sub_prod`: products of congruent factors.
* `Canon.FormalQuantumGroup.IsTwistTensorValue.exists_bound_forall_dvd`: the approximation.
-/

open PowerSeries

noncomputable section

namespace Canon

/-- If `a` divides the factors and `a * b` their differences, `a ^ n * b` divides the difference
of the products. -/
theorem pow_mul_dvd_prod_sub_prod {R ι : Type*} [CommRing R] {a b : R} {s : Finset ι} {x y : ι → R}
    (hy : ∀ i ∈ s, a ∣ y i) (h : ∀ i ∈ s, a * b ∣ x i - y i) :
    a ^ s.card * b ∣ ∏ i ∈ s, x i - ∏ i ∈ s, y i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hy h
    have hx : ∀ j ∈ s, a ∣ x j := fun j hj ↦
      (dvd_iff_dvd_of_dvd_sub ((dvd_mul_right a b).trans (h.2 j hj))).2 (hy.2 j hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      show x i * ∏ j ∈ s, x j - y i * ∏ j ∈ s, y j =
        (x i - y i) * ∏ j ∈ s, x j + y i * (∏ j ∈ s, x j - ∏ j ∈ s, y j) by ring,
      pow_succ', mul_assoc]
    refine dvd_add ?_ (mul_dvd_mul hy.1 (ih hy.2 h.2))
    rw [mul_comm (a ^ s.card) b, ← mul_assoc]
    exact mul_dvd_mul h.1
      (by simpa using Finset.prod_dvd_prod_of_dvd (fun _ ↦ a) x hx)

namespace FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I}

/-- **Approximating the tensor twist value.** For every precision there is a bound on the degrees
such that a linear functional which on the rescaled monomials is a product of functionals of the
legs, each within a high enough power of `√ℏ` of `√ℏ ^ G` times the twist form on the monomials of
bounded degree, gives `√ℏ ^ (n G)` times the value. -/
theorem IsTwistTensorValue.exists_bound_forall_dvd {n : ℕ} {ε : Fin n → ℤˣ} {x : RootPower D.a d n}
    {z : PowerSeries k} (hz : IsTwistTensorValue D d w ε x z) (h : IsStandardData D d w) (N : ℕ) :
    ∃ M : ℕ, ∀ (G : ℕ) (L : Fin n → PBWIndex w → PowerSeries k)
      (Φ : RootPower D.a d n →ₗ[PowerSeries k] PowerSeries k),
      (∀ J, Φ (coreTensorBasis D d w h J) = ∏ i, L i (J i)) →
      (∀ i J t, IsTwistFormValue D d w (ε i) (coreTensorBasis D d w h fun _ ↦ J) t →
        X ^ G ∣ L i J - X ^ G * t ∧ (J.degree ≤ M → X ^ (G + N) ∣ L i J - X ^ G * t)) →
      X ^ (n * G + N) ∣ Φ x - X ^ (n * G) * z := by
  classical
  obtain ⟨_, c, t, hc, hx, ht, hsum⟩ := hz
  refine ⟨(hc N).toFinset.sup fun J ↦ Finset.univ.sup fun i ↦ (J i).degree,
    fun G L Φ hΦ hL ↦ ?_⟩
  obtain ⟨s₁, hs₁⟩ := (hx.map Φ) (n * G + N)
  obtain ⟨s₂, hs₂⟩ := hsum N
  obtain ⟨y₁, hy₁⟩ := hs₁ (s₁ ∪ s₂) Finset.subset_union_left
  obtain ⟨y₂, hy₂⟩ := hs₂ (s₁ ∪ s₂) Finset.subset_union_right
  have key : X ^ (n * G + N) ∣ ∑ J ∈ s₁ ∪ s₂, (c J * ∏ i, L i (J i) -
      X ^ (n * G) * (c J * ∏ i, t i (J i))) := by
    refine Finset.dvd_sum fun J _ ↦ ?_
    have h₀ : ∀ i, (X : PowerSeries k) ^ G ∣ X ^ G * t i (J i) := fun i ↦ dvd_mul_right _ _
    rw [show X ^ (n * G) * (c J * ∏ i, t i (J i)) = c J * ∏ i, X ^ G * t i (J i) by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← pow_mul, mul_comm n G]; ring, ← mul_sub, pow_add, mul_comm n G, pow_mul]
    by_cases hJ : J ∈ (hc N).toFinset
    · refine Dvd.dvd.mul_left ?_ _
      have := pow_mul_dvd_prod_sub_prod (s := Finset.univ) (a := (X : PowerSeries k) ^ G)
        (b := X ^ N) (x := fun i ↦ L i (J i)) (fun i _ ↦ h₀ i) fun i _ ↦ by
          rw [← pow_add]
          exact (hL i _ _ (ht i (J i))).2 ((Finset.le_sup (f := fun i ↦ (J i).degree)
            (Finset.mem_univ i)).trans
              (Finset.le_sup (f := fun J ↦ Finset.univ.sup fun i ↦ (J i).degree) hJ))
      simpa using this
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hJ
      obtain ⟨y, hy⟩ := hJ
      rw [mul_comm ((X ^ G) ^ n) (X ^ N), hy, smul_eq_mul, mul_assoc]
      refine mul_dvd_mul_left _ (Dvd.dvd.mul_left ?_ _)
      have := pow_mul_dvd_prod_sub_prod (s := Finset.univ) (a := (X : PowerSeries k) ^ G)
        (b := 1) (x := fun i ↦ L i (J i)) (fun i _ ↦ h₀ i) fun i _ ↦ by
          rw [mul_one]
          exact (hL i _ _ (ht i (J i))).1
      simpa using this
  have e₁ : ∑ J ∈ s₁ ∪ s₂, Φ (c J • coreTensorBasis D d w h J) =
      ∑ J ∈ s₁ ∪ s₂, c J * ∏ i, L i (J i) := Finset.sum_congr rfl fun J _ ↦ by
    rw [map_smul, hΦ, smul_eq_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at key
  simp only [smul_eq_mul] at hy₁ hy₂
  rw [e₁] at hy₁
  rw [show Φ x - X ^ (n * G) * z = (Φ x - ∑ J ∈ s₁ ∪ s₂, c J * ∏ i, L i (J i)) +
      (∑ J ∈ s₁ ∪ s₂, c J * ∏ i, L i (J i) - X ^ (n * G) * ∑ J ∈ s₁ ∪ s₂, c J * ∏ i, t i (J i)) -
      X ^ (n * G) * (z - ∑ J ∈ s₁ ∪ s₂, c J * ∏ i, t i (J i)) by ring, hy₁, hy₂]
  exact dvd_sub (dvd_add (dvd_mul_right _ _) key)
    (by rw [pow_add]; exact mul_dvd_mul_left _ (dvd_mul_right _ _))

end FormalQuantumGroup

end Canon

end
