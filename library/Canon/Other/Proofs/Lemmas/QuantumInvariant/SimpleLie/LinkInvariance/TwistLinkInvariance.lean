import Canon.Other.Proofs.Lemmas.Algebra.TupleSeparation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.RibbonScalar
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.TwistApproximation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LinkInvariance.ColourValues
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LinkInvariance.ProductApproximation

/-!
# Link invariance of the products of twist forms

Bottom tangles whose closures draw one framed link, whatever the framings of corresponding
components, give one value to the products of twist forms: to every precision the twist form is a
combination of quantum traces of colours on which the ribbon element has distinct scalars, and
the values of products of such traces depend only on the framed closures.

## Main statements

* `Canon.CartanDatum.ribbonExponent_ne_C`: the exponent of the scalars is not constant.
* `Canon.FormalQuantumGroup.IsTwistTensorValue.eq_of_forall_representsFramed`: the invariance.
-/

open PowerSeries

noncomputable section

namespace Canon.CartanDatum

variable {I : Type*} [Fintype I] {D : CartanDatum I}

/-- In finite type the exponent of the ribbon scalars is not constant, as the sum of the positive
roots is not zero. -/
theorem ribbonExponent_ne_C [Nonempty I] (hD : D.IsFiniteType) {w : List I}
    (hw : D.IsLongestWord w) (c : ℚ) : D.ribbonExponent w ≠ MvPolynomial.C c := by
  classical
  intro hc
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨r, hr⟩ : Finsupp.single i 1 ∈ Set.range (D.wordRoot w) := by
    rw [hw.range_wordRoot hD]
    exact ⟨⟨1, one_mem _, i, rfl⟩, Finsupp.single_nonneg.2 zero_le_one⟩
  have hpos : (0 : ℤ) < ∑ r, D.wordRoot w r i :=
    Finset.sum_pos' (fun s _ ↦ hw.1.wordRoot_nonneg hD s i)
      ⟨r, Finset.mem_univ r, by simp [hr]⟩
  have heval : ∀ t : ℚ, MvPolynomial.eval (Pi.single i t) (D.ribbonExponent w) =
      -(1 / 2) * ((D.d i : ℚ) * D.dotMatrix⁻¹ i i * D.d i * (t * t) +
        ((∑ r, D.wordRoot w r i : ℤ) : ℚ) * D.d i * t) := fun t ↦ by
    simp [ribbonExponent, Pi.single_apply]
  have h1 := heval 1
  rw [hc, MvPolynomial.eval_C] at h1
  have h2 := heval (-1)
  rw [hc, MvPolynomial.eval_C] at h2
  have hne : ((∑ r, D.wordRoot w r i : ℤ) : ℚ) * D.d i ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.2 hpos.ne') (Nat.cast_ne_zero.2 (D.d_pos i).ne')
  exact hne (by linarith)

end Canon.CartanDatum

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {k : Type*} [Field k] [CharZero k]
  [Algebra ℚ k] {D : CartanDatum I} {d : I → kˣ} {w : List I}

omit [Nonempty I] [CharZero k] in
/-- A functional that is a product of traces on products of legs is one on the rescaled
monomials. -/
theorem map_coreTensorBasis_eq_prod_rootTrace (h : IsStandardData D d w) {n : ℕ} {size : Fin n → ℕ}
    (φ : ∀ i, MatrixRep D.a d (size i)) {Φ : RootPower D.a d n →ₗ[PowerSeries k] PowerSeries k}
    (hΦ : ∀ u : Fin n → FormalQuantumGroup D.a d,
      Φ (List.ofFn fun i ↦ rootLeg D.a d i (u i)).prod =
        HAdic.squareParameter (k := k) (List.ofFn fun i ↦ (φ i).balancedTrace w (u i)).prod)
    (J : Fin n → PBWIndex w) :
    Φ (coreTensorBasis D d w h J) =
      ∏ i, (φ i).rootTrace w (coreTensorBasis D d w h fun _ : Fin 1 ↦ J i) := by
  simp only [coreTensorBasis, map_smul, hΦ, List.prod_ofFn, map_prod, Fin.sum_univ_one,
    List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    MatrixRep.rootTrace_rootLeg, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- **Link invariance.** Bottom tangles whose closures with all corresponding framings draw one
framed link give one value to the products of twist forms, when the signs correspond. -/
theorem IsTwistTensorValue.eq_of_forall_representsFramed (h : IsStandardData D d w) {n n' : ℕ}
    {T : BottomTangleDiagram n} {T' : BottomTangleDiagram n'} (π : Fin n ≃ Fin n')
    (hTT : ∀ g : Fin n → ℤ, ∃ F : SpatialFramedLink,
      (T.framedClosure g).linkDiagram.RepresentsFramed F ∧
        (T'.framedClosure (g ∘ π.symm)).linkDiagram.RepresentsFramed F)
    {ε : Fin n → ℤˣ} {ε' : Fin n' → ℤˣ} (hε : ∀ i, ε' (π i) = ε i) {z z' : PowerSeries k}
    (hz : IsTwistTensorValue D d w ε (rootUniversalInvariant D d w h T) z)
    (hz' : IsTwistTensorValue D d w ε' (rootUniversalInvariant D d w h T') z') : z = z' := by
  classical
  have := h.isSymmetrisedCartan
  obtain rfl : n = n' := by simpa using Fintype.card_congr π
  refine sub_eq_zero.1 (PowerSeries.ext fun p ↦ ?_)
  obtain ⟨M, hM⟩ := hz.exists_bound_forall_dvd h (p + 1)
  obtain ⟨M', hM'⟩ := hz'.exists_bound_forall_dvd h (p + 1)
  set G := max M M' + (p + 1)
  -- colours with distinct scalars on which polynomials of degree `G` are determined
  have hev : ∀ x : I → ℕ, MvPolynomial.eval (fun i ↦ (x i : k))
      (MvPolynomial.map (algebraMap ℚ k) (D.ribbonExponent w)) =
        algebraMap ℚ k (MvPolynomial.eval (fun i ↦ (x i : ℚ)) (D.ribbonExponent w)) := fun x ↦ by
    rw [MvPolynomial.eval_map, show (fun i ↦ (x i : k)) = algebraMap ℚ k ∘ fun i ↦ (x i : ℚ) from
      funext fun i ↦ (map_natCast _ _).symm, MvPolynomial.eval₂_comp]
  obtain ⟨S, hinj, hsep⟩ := exists_finset_injOn_eval
    (q := MvPolynomial.map (algebraMap ℚ k) (D.ribbonExponent w)) (fun c e ↦ by
      obtain ⟨i⟩ := ‹Nonempty I›
      have e0 := congrArg MvPolynomial.constantCoeff e
      rw [MvPolynomial.constantCoeff_map, MvPolynomial.constantCoeff_C] at e0
      exact D.ribbonExponent_ne_C h.isFiniteType h.isLongestWord _
        (MvPolynomial.map_injective _ (algebraMap ℚ k).injective
          (e.trans (by rw [MvPolynomial.map_C, e0])))) G
  set m : S → I → ℤ := fun a j ↦ ((a : I → ℕ) j : ℤ)
  have hm : ∀ a, D.weightLattice.IsDominant (m a) := fun a j ↦ by
    simp [CartanDatum.weightLattice, m]
  choose size Λ top htop hsimple hchar using fun a ↦ exists_colourRep (k := k) h (hm a)
  have hθ : Function.Injective fun a ↦ ribbonScalar D w k (m a) := fun a a' e ↦
    Subtype.ext (hinj a.2 a'.2 (by
      have := congrArg (fun u : (PowerSeries k)ˣ ↦ coeff 1 (u : PowerSeries k)) e
      simpa [hev, ribbonScalar, QuantumGroup.formalExp, coeff_rescale, m] using this))
  -- on each monomial the twist form is a combination of the traces of the colours
  choose b hb using fun e : ℤˣ ↦ h.exists_trace_approx e G m hm
    (fun P hP hvan ↦ hsep P hP fun x hx ↦ by simpa [m] using hvan ⟨x, hx⟩) Λ top hchar
  set L : ℤˣ → PBWIndex w → PowerSeries k := fun e J ↦ ∑ a,
    b e a * (Λ a).toMatrixRep.rootTrace w (coreTensorBasis D d w h fun _ : Fin 1 ↦ J)
  choose Φ hΦ using fun g : Fin n → S ↦
    exists_rootCoordinate (fun i ↦ (Λ (g i)).toMatrixRep.balancedTrace w)
  set Ψ : (Fin n → ℤˣ) → RootPower D.a d n →ₗ[PowerSeries k] PowerSeries k :=
    fun δ ↦ ∑ g : Fin n → S, (∏ i, b (δ i) (g i)) • Φ g
  have hprod : ∀ δ J, Ψ δ (coreTensorBasis D d w h J) = ∏ i, L (δ i) (J i) := fun δ J ↦ by
    simp only [Ψ, L, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      map_coreTensorBasis_eq_prod_rootTrace h _ (hΦ _), ← Finset.prod_mul_distrib,
      Fintype.prod_sum]
  have h₁ := hM G (fun i ↦ L (ε i)) (Ψ ε) (hprod ε) fun i J t ht ↦
    ⟨(hb _ J t ht).1, fun hJ ↦ (hb _ J t ht).2 _ (by omega)⟩
  have h₂ := hM' G (fun i ↦ L (ε' i)) (Ψ ε') (hprod ε') fun i J t ht ↦
    ⟨(hb _ J t ht).1, fun hJ ↦ (hb _ J t ht).2 _ (by omega)⟩
  -- the products of traces depend only on the closures
  have key : Ψ ε (rootUniversalInvariant D d w h T) = Ψ ε' (rootUniversalInvariant D d w h T') := by
    simp only [Ψ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Fintype.sum_equiv (π.arrowCongr (Equiv.refl S)) _ _ fun g ↦ ?_
    rw [rootCoordinate_universalInvariant_eq h (fun N ↦ isRibbonElement_truncRibbon (N := N) h)
      (fun N ↦ balancedElement_truncRibbon (N := N) h) (fun a ↦ (Λ a).toMatrixRep.balancedTrace w)
      (fun a ↦ ribbonScalar D w k (m a)) hθ
      (fun a N ↦ MatrixRep.isAdInvariant_truncFunctional_balancedTrace _ h)
      (fun a N x ↦ truncFunctional_balancedTrace_truncRibbon_mul h (htop a) (hsimple a) (hm a) x)
      π hTT hΦ hΦ g]
    refine congrArg₂ (· * ·) ?_ rfl
    exact Fintype.prod_equiv π _ _ fun i ↦ by simp [hε]
  have hdvd : (X : PowerSeries k) ^ (n * G + (p + 1)) ∣ X ^ (n * G) * (z - z') := by
    have := dvd_sub h₂ h₁
    rwa [key, sub_sub_sub_cancel_left, ← mul_sub] at this
  rw [pow_add, mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at hdvd
  rw [map_zero]
  exact X_pow_dvd_iff.1 hdvd p (Nat.lt_succ_self p)

end Canon.FormalQuantumGroup

end
