import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.Scalar
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.TwistApproximation
import Mathlib.Combinatorics.Nullstellensatz

/-!
# The twist values of central elements of the core subalgebra

A central element of the core subalgebra acts on the colour of highest weight `m` by the value
`F (m)` of its Cartan part, so its quantum trace is `F (m)` times the quantum dimension, and its
twist value `z` satisfies `|W| δ_ε z = G_ε (Δ F)`, with `G_ε` the Gauss functional and `Δ` the
square of the Weyl denominator.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.rootTrace_of_commute`: the traces.
* `Canon.FormalQuantumGroup.IsStandardData.natCard_mul_twistDenominator_mul_eq`: the twist value.
-/

noncomputable section

open PowerSeries

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I}

omit [DecidableEq I] [CharZero k] [Algebra ℚ k] in
/-- Below `t ^ M` the Cartan part has degree at most a bound on the degrees of the indices of the
coefficients that `t ^ M` does not divide. -/
theorem totalDegree_coeff_cartanPart_le {c : PBWIndex w → PowerSeries k} {M G : ℕ}
    (hG : ∀ J, ¬ (X : PowerSeries k) ^ M ∣ c J → J.degree ≤ G) {p : ℕ} (hp : p < M) :
    (coeff p (cartanPart c)).totalDegree ≤ G := by
  classical
  rw [cartanPart, coeff_mk]
  refine finsum_induction (fun P : MvPolynomial I k ↦ P.totalDegree ≤ G)
    (by show MvPolynomial.totalDegree 0 ≤ G; simp)
    (fun P Q hP hQ ↦ (MvPolynomial.totalDegree_add P Q).trans (max_le hP hQ)) fun κ ↦ ?_
  by_cases h0 : coeff p (c (0, κ, 0)) = 0
  · show MvPolynomial.totalDegree _ ≤ G
    simp [h0]
  have hdeg : ∑ i, κ i ≤ G := by
    simpa [PBWIndex.degree] using hG (0, κ, 0) fun hd ↦ h0 (X_pow_dvd_iff.1 hd p hp)
  refine (MvPolynomial.totalDegree_smul_le _ _).trans
    (((MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)).trans hdeg)
  exact (MvPolynomial.totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left _ (MvPolynomial.totalDegree_X i).le).trans (mul_one _).le)

namespace IsStandardData

variable (h : IsStandardData D d w)

/-- **The quantum traces of a central element of the core subalgebra**: the value of its Cartan
part times the quantum dimension. -/
theorem rootTrace_of_commute {n : ℕ} {Λ : LatticeRep D (1 : k) d n} {top : Fin n} {m : I → ℤ}
    (hΛ : Λ.IsHighest top m) {c : (Fin 1 → PBWIndex w) → PowerSeries k}
    (hc : IsAdicNull (X : PowerSeries k) c) {x : RootPower D.a d 1}
    (hx : HasAdicSum (X : PowerSeries k) (fun J ↦ c J • coreTensorBasis D d w h J) x)
    (hcen : ∀ y, Commute x y) :
    Λ.toMatrixRep.rootTrace w x = Λ.toMatrixRep.rootTrace w 1 *
      cartanEval (fun j ↦ ((D.d j * m j : ℤ) : k)) (cartanPart fun J ↦ c fun _ ↦ J) := by
  rw [MatrixRep.rootTrace_apply, MatrixRep.rootTrace_apply, Finset.sum_mul, mul_one]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [MatrixRep.rootEntry_apply, MatrixRep.rootEntry_apply, map_mul,
    rootHom_eq_scalarSeries_cartanEval hΛ h hc hx hcen, matrixEntry_mul,
    Finset.sum_eq_single a (fun b _ hb ↦ by
      rw [LatticeRep.matrixEntry_scalarSeries, if_neg hb, mul_zero]) (by simp),
    LatticeRep.matrixEntry_scalarSeries, if_pos rfl]
  congr 3
  funext j
  push_cast
  rw [h.coe_scaling]

/-- **The twist value of a central element**, for a functional with the properties of a twist
form. -/
theorem natCard_mul_twistDenominator_mul_eq_of_functional (ε : ℤˣ)
    (τ : coreTensorPower D d w h 1 →ₗ[PowerSeries k] PowerSeries k)
    (hτK : ∀ y : I →₀ ℤ, D.weightLattice.IsDominant (D.weightLattice.rootHom y) → ∀ hy,
      τ ⟨rootLeg D.a d 0 (K D.a d (2 • (-y))), hy⟩ =
        ((rootParameter k ^ (-(ε : ℤ) * D.twistExponentOfRoot y) : (PowerSeries k)ˣ) :
          PowerSeries k))
    (hτtr : ∀ a ∈ h.defectLattice, ∀ b ∈ h.defectLattice, ∀ hab hba,
      τ ⟨rootLeg D.a d 0 (a * b * FormalQuantumGroup.mk D.a d (balancedSeries D d w (-1))), hab⟩ =
        τ ⟨rootLeg D.a d 0
          (b * a * FormalQuantumGroup.mk D.a d (balancedSeries D d w (-1))), hba⟩)
    {c : (Fin 1 → PBWIndex w) → PowerSeries k} (hc : IsAdicNull (X : PowerSeries k) c)
    {x : coreTensorPower D d w h 1}
    (hx : HasAdicSum (X : PowerSeries k) (fun J ↦ c J • coreTensorBasis D d w h J)
      (x : RootPower D.a d 1))
    (hcen : ∀ y, Commute (x : RootPower D.a d 1) y) :
    (Nat.card D.weightLattice.weylGroup : PowerSeries k) *
        D.twistDenominator (rootParameter k) ε * τ x =
      D.gaussSeries ε
        (D.cartanSeries k D.denominatorSquare * cartanPart fun J ↦ c fun _ ↦ J) := by
  classical
  have hD := h.isFiniteType
  set F := cartanPart fun J ↦ c fun _ ↦ J
  obtain ⟨z, hz⟩ := hD.exists_mul_eq_gaussSeries (k := k) ε F
  suffices τ x = z by rw [this, hz]
  rw [← sub_eq_zero]
  refine series_eq_zero _ fun M ↦ ?_
  set c1 : PBWIndex w → PowerSeries k := fun J ↦ c fun _ ↦ J with hc1
  have hnull : IsAdicNull (X : PowerSeries k) c1 := fun N ↦
    (hc N).preimage (f := fun J _ ↦ J) fun J _ J' _ e ↦ congrFun e 0
  have hx1 : HasAdicSum (X : PowerSeries k)
      (fun J ↦ c1 J • (h.coreMonomial J : RootPower D.a d 1)) (x : RootPower D.a d 1) :=
    hx.comp_equiv (Equiv.funUnique (Fin 1) (PBWIndex w)).symm
  set G := ((hnull M).toFinset.sup PBWIndex.degree) + M with hG
  -- colours with natural coordinates at most `G`
  set S : Finset (I → ℕ) := Fintype.piFinset fun _ ↦ Finset.range (G + 1)
  have hm : ∀ i : S, D.weightLattice.IsDominant fun j ↦ (i.1 j : ℤ) := fun i j ↦ by
    simp [CartanDatum.weightLattice]
  choose n Λ top hΛ _ hχ using fun i : S ↦ exists_colourRep h (hm i)
  have hsep : ∀ P : MvPolynomial I k, P.totalDegree ≤ G →
      (∀ i : S, MvPolynomial.eval (fun j ↦ (((i.1 j : ℕ) : ℤ) : k)) P = 0) → P = 0 := by
    intro P hP hvan
    refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P
      (fun _ ↦ (Finset.range (G + 1)).image (Nat.cast : ℕ → k)) (fun j ↦ ?_) fun y hy ↦ ?_
    · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      exact Nat.lt_succ_of_le ((MvPolynomial.degreeOf_le_totalDegree P j).trans hP)
    · choose q hq hqy using fun j ↦ Finset.mem_image.1 (hy j)
      have := hvan ⟨q, Fintype.mem_piFinset.2 hq⟩
      rw [← show (fun j ↦ ((q j : ℕ) : k)) = y from funext hqy]
      simpa using this
  obtain ⟨b, hb, happrox⟩ := h.exists_trace_approx_of_functional ε G
    (fun (i : S) j ↦ (i.1 j : ℤ)) hm hsep Λ top hχ
  have hJ := fun J ↦ h.X_pow_dvd_trace_approx (fun i ↦ (Λ i).toMatrixRep) b _ J
    (happrox τ hτK hτtr J)
  set σ : coreTensorPower D d w h 1 →ₗ[PowerSeries k] PowerSeries k :=
    ∑ i, b i • ((Λ i).toMatrixRep.rootTrace w ∘ₗ (coreTensorPower D d w h 1).subtype) -
      (X : PowerSeries k) ^ G • τ
  have hσ : ∀ u, σ u = (∑ i, b i * (Λ i).toMatrixRep.rootTrace w (u : RootPower D.a d 1)) -
      X ^ G * τ u := fun u ↦ by simp [σ, smul_eq_mul]
  have h1 : (X : PowerSeries k) ^ (G + M) ∣ σ x := by
    obtain ⟨s, hs⟩ := h.hasAdicSum_apply σ hnull hx1 (G + M)
    obtain ⟨y, hy⟩ := hs s subset_rfl
    rw [sub_eq_iff_eq_add] at hy
    rw [hy]
    refine dvd_add (dvd_mul_right _ _) (Finset.dvd_sum fun J _ ↦ ?_)
    rw [smul_eq_mul, hσ]
    by_cases hd : (X : PowerSeries k) ^ M ∣ c1 J
    · rw [add_comm, pow_add]
      exact mul_dvd_mul hd (hJ J).1
    · refine dvd_mul_of_dvd_right ((hJ J).2 M ?_) _
      have : J.degree ≤ (hnull M).toFinset.sup PBWIndex.degree :=
        Finset.le_sup (f := PBWIndex.degree) ((hnull M).mem_toFinset.2 fun ⟨u, hu⟩ ↦
          hd ⟨u, by simpa using hu⟩)
      omega
  have h2 := hb M F z (fun p hp ↦ totalDegree_coeff_cartanPart_le (fun J hd ↦
    (Finset.le_sup (f := PBWIndex.degree) ((hnull M).mem_toFinset.2 fun ⟨u, hu⟩ ↦
      hd ⟨u, by simpa using hu⟩)).trans (Nat.le_add_right _ _)) hp) hz
  have htrace : ∀ i : S, (Λ i).toMatrixRep.rootTrace w 1 *
      cartanEval (fun j ↦ ((D.d j * (i.1 j : ℤ) : ℤ) : k)) F =
        (Λ i).toMatrixRep.rootTrace w (x : RootPower D.a d 1) := fun i ↦
    (h.rootTrace_of_commute (hΛ i) hc hx hcen).symm
  rw [Finset.sum_congr rfl fun i _ ↦ congrArg (b i * ·) (htrace i)] at h2
  rw [hσ] at h1
  have h3 := dvd_sub h2 h1
  rw [sub_sub_sub_cancel_left, ← mul_sub, pow_add] at h3
  exact (mul_dvd_mul_iff_left (pow_ne_zero G (X_ne_zero (R := k)))).1 h3

/-- **The twist value of a central element of the core subalgebra.** -/
theorem natCard_mul_twistDenominator_mul_eq {ε : ℤˣ} {x : RootPower D.a d 1} {z : PowerSeries k}
    (hz : IsTwistFormValue D d w ε x z) {c : (Fin 1 → PBWIndex w) → PowerSeries k}
    (hc : IsAdicNull (X : PowerSeries k) c)
    (hx : HasAdicSum (X : PowerSeries k) (fun J ↦ c J • coreTensorBasis D d w h J) x)
    (hcen : ∀ y, Commute x y) :
    (Nat.card D.weightLattice.weylGroup : PowerSeries k) *
        D.twistDenominator (rootParameter k) ε * z =
      D.gaussSeries ε
        (D.cartanSeries k D.denominatorSquare * cartanPart fun J ↦ c fun _ ↦ J) := by
  obtain ⟨τ, hτ, hK, htr⟩ := h.exists_twistTraceFunctional ε
  have hmem : x ∈ coreTensorPower D d w h 1 := ⟨c, hc, hx⟩
  rw [← (hτ ⟨x, hmem⟩).unique h.isTopologicalBasis h.isUnit_det hz]
  exact h.natCard_mul_twistDenominator_mul_eq_of_functional ε τ hK htr hc
    (x := ⟨x, hmem⟩) hx hcen

end IsStandardData

end Canon.FormalQuantumGroup

end
