import Canon.Published3.Soergel.LabelledYification
import Canon.Lemmas.Soergel.Yified.XIdentification

/-!
# Tests for strict y-ifications with labelled strands

Values on pure tensors, the squares of the differentials, the y-ification and the complex of
y-ified homology as special cases, the complex of a crossing, and the labels for which the
endomorphism of Hochschild cohomology is a differential.
-/

namespace Published3.Soergel.LabelledYificationSanity

open _root_.Soergel _root_.Soergel.BimoduleComplex
open scoped TensorProduct

variable {k : Type} [CommRing k] {n : ℕ} {ι : Type} {M : BimoduleComplex k n}
  {σ : Equiv.Perm (Fin n)} {N : ℕ∞}

/-! ### The curvature -/

/-- The curvature multiplies by the variable of a strand and by the difference of the variables at
its ends. -/
theorem yCurvature_tmul (c : Fin n → ι) (p : MvPolynomial ι k) (m : M.carrier) :
    yCurvature M σ c (p ⊗ₜ[k] m) =
      ∑ i, (MvPolynomial.X (c i) * p) ⊗ₜ[k] (M.xl i m - M.xr (σ i) m) := by
  simp only [yCurvature, LinearMap.sum_apply]
  rfl

/-- Every y-ification, strict or not, squares to the curvature. -/
theorem yification_D_mul_D (Y : Yification M σ) : Y.D * Y.D = yCurvature M σ id :=
  Y.D_mul_D

/-- On a bimodule whose left variables are its right variables permuted by `σ` the curvature for
`σ` is zero. -/
theorem yCurvature_eq_zero (h : ∀ i, M.xl i = M.xr (σ i)) (c : Fin n → ι) :
    yCurvature M σ c = 0 := by
  simp [yCurvature, h]

/-- On the polynomial ring the curvature for two strands that are exchanged is
`(x 0 - x 1) (y a - y b)`. -/
theorem yCurvature_swap (c : Fin 2 → ι) (p : MvPolynomial ι k) (f : (regular k 2).carrier) :
    yCurvature (regular k 2) (Equiv.swap 0 1) c (p ⊗ₜ[k] f) =
      ((MvPolynomial.X (c 0) - MvPolynomial.X (c 1)) * p) ⊗ₜ[k]
        ((regular k 2).xl 0 f - (regular k 2).xl 1 f) := by
  have h (i j : Fin 2) : (regular k 2).xl i f - (regular k 2).xr j f =
      (regular k 2).xl i f - (regular k 2).xl j f := rfl
  rw [yCurvature_tmul, Fin.sum_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right, h, h,
    sub_mul, TensorProduct.sub_tmul, ← neg_sub ((regular k 2).xl 0 f), TensorProduct.tmul_neg,
    ← sub_eq_add_neg]

/-! ### The strict differential -/

variable (T : TwistedAction M σ N)

/-- The differential is `d + ∑ i, ξ i y (c i)`. -/
theorem labelledDifferential_tmul (c : Fin n → ι) (p : MvPolynomial ι k) (m : M.carrier) :
    labelledDifferential T c (p ⊗ₜ[k] m) =
      p ⊗ₜ[k] M.d m + ∑ i, (MvPolynomial.X (c i) * p) ⊗ₜ[k] T.ξ i m := by
  simp only [labelledDifferential, extensionDifferential, LinearMap.add_apply, LinearMap.sum_apply]
  rfl

/-- With one variable for each strand it is the differential of the strict y-ification. -/
theorem labelledDifferential_id : labelledDifferential T id = T.yification.D :=
  rfl

/-- It squares to the curvature. -/
theorem labelledDifferential_mul_self (c : Fin n → ι) :
    labelledDifferential T c * labelledDifferential T c = yCurvature M σ c :=
  extensionDifferential_mul_self T.isTwistedAction c

/-- If all strands have the same label and the homotopies add up to zero, only the differential of
the complex is left. -/
theorem labelledDifferential_const (h : ∑ i, T.ξ i = 0) (a : ι) :
    labelledDifferential T (fun _ => a) = scalarEnd ι M.d := by
  rw [labelledDifferential, extensionDifferential, ← Finset.mul_sum, ← map_sum, h, map_zero,
    mul_zero, add_zero]

/-- For a crossing of two strands the differential is `d + ξ (y a - y b)`, where `ξ` is the
multiplication from the bimodule of the crossing to the polynomial ring. -/
theorem labelledDifferential_negative (c : Fin 2 → ι) (p : MvPolynomial ι k)
    (m : (negativeEH k 2 0).carrier) :
    labelledDifferential (TwistedAction.negative k 2 0) c (p ⊗ₜ[k] m) =
      p ⊗ₜ[k] (negativeEH k 2 0).d m +
        ((MvPolynomial.X (c 0) - MvPolynomial.X (c 1)) * p) ⊗ₜ[k]
          (TwistedAction.negative k 2 0).ξ 0 m := by
  have h0 : (TwistedAction.negative k 2 0).ξ 1 m = -(TwistedAction.negative k 2 0).ξ 0 m :=
    LinearMap.congr_fun (neg_smul (crossingCoeff (n := 2) 0 0) _) m
  rw [labelledDifferential_tmul, Fin.sum_univ_two, h0, sub_mul, TensorProduct.sub_tmul,
    TensorProduct.tmul_neg, sub_eq_add_neg]

/-! ### The endomorphism of Hochschild cohomology -/

/-- It is `HH(d) + ∑ i, HH(ξ i) y (c i)`. -/
theorem labelledHochschildDifferential_tmul (c : Fin n → ι) (p : MvPolynomial ι k)
    (z : M.HochschildTotal Finset.univ) :
    labelledHochschildDifferential T c (p ⊗ₜ[k] z) =
      p ⊗ₜ[k] M.hochschildDifferential Finset.univ z +
        ∑ i, (MvPolynomial.X (c i) * p) ⊗ₜ[k] T.hochschildXi Finset.univ i z := by
  simp only [labelledHochschildDifferential, extensionDifferential, LinearMap.add_apply,
    LinearMap.sum_apply]
  rfl

/-- With one variable for each cycle of the permutation it is the differential of the complex of
y-ified homology. -/
theorem labelledHochschildDifferential_cycle :
    labelledHochschildDifferential T (Quotient.mk (Equiv.Perm.SameCycle.setoid σ)) =
      T.yifiedDifferential :=
  rfl

/-- Its square is the curvature of Hochschild cohomology. -/
theorem labelledHochschildDifferential_mul_self (c : Fin n → ι) :
    labelledHochschildDifferential T c * labelledHochschildDifferential T c =
      ∑ i, coeffMulX _ (c i) * scalarEnd ι (TwistedAction.hochschildX M Finset.univ i -
        TwistedAction.hochschildX M Finset.univ (σ i)) := by
  rcases isEmpty_or_nonempty (Fin n) with h | ⟨⟨r⟩⟩
  · have hd : M.hochschildDifferential Finset.univ * M.hochschildDifferential Finset.univ = 0 :=
      (M.HochschildTotal Finset.univ).d_mul_d
    have h2 (D : Module.End k (M.HochschildTotal Finset.univ)) (ξ : Fin n → Module.End k _) :
        extensionDifferential c D ξ = scalarEnd ι D := by
      simp [extensionDifferential]
    rw [labelledHochschildDifferential, h2, ← map_mul, hd, map_zero]
    simp
  · exact extensionDifferential_mul_self
      (T.isTwistedAction_hochschild Finset.univ (r := r) (Finset.subset_univ _)) c

/-- It is a differential if the labels are constant on the cycles of the permutation. -/
theorem labelledHochschildDifferential_mul_self_eq_zero {c : Fin n → ι} (h : ∀ i, c (σ i) = c i) :
    labelledHochschildDifferential T c * labelledHochschildDifferential T c = 0 := by
  refine (labelledHochschildDifferential_mul_self T c).trans ?_
  simp only [map_sub]
  exact sum_mul_sub_comp_eq_zero σ (fun i => coeffMulX _ (c i)) _ fun i => by rw [h i]

/-- The coefficient of a curvature at the variable of the first of two strands. -/
theorem coeffPart_curvature {V : Type} [AddCommGroup V] [Module k V] {c : Fin 2 → ι}
    (hc : c 0 ≠ c 1) (g : Fin 2 → Module.End k V) (v : V) :
    coeffPart (Finsupp.single (c 0) 1)
      ((∑ i, coeffMulX V (c i) * scalarEnd ι (g i) : Module.End k _) (1 ⊗ₜ[k] v)) = g 0 v := by
  classical
  have h0 : (MvPolynomial.X (c 0) * 1 : MvPolynomial ι k).coeff (Finsupp.single (c 0) 1) = 1 := by
    rw [mul_one, MvPolynomial.coeff_X, if_pos rfl]
  have h1 : (MvPolynomial.X (c 1) * 1 : MvPolynomial ι k).coeff (Finsupp.single (c 0) 1) = 0 := by
    rw [mul_one, MvPolynomial.coeff_X, if_neg (by simp [Finsupp.single_left_inj, hc.symm])]
  rw [LinearMap.sum_apply, map_sum, Fin.sum_univ_two]
  exact (congrArg₂ (· + ·) ((coeffPart_tmul _ _ (g 0 v)).trans (congrArg (· • _) h0))
    ((coeffPart_tmul _ _ (g 1 v)).trans (congrArg (· • _) h1))).trans
      (by rw [one_smul, zero_smul, add_zero])

/-- If two variables act alike on Hochschild cohomology, they do on the elements on which the left
and the right actions agree. -/
theorem xl_eq_of_hochschildX_eq {i j : Fin n}
    (hij : TwistedAction.hochschildX M Finset.univ i = TwistedAction.hochschildX M Finset.univ j)
    {m : M.carrier} (h : ∀ i, M.theta i m = 0) : M.xl i m = M.xl j m := by
  let v : M.KoszulCochains Finset.univ := fun I => if I.1 = ∅ then m else 0
  have hv : v ∈ LinearMap.ker (M.koszulOn Finset.univ) := by
    rw [LinearMap.mem_ker, koszulOn, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => funext fun I => ?_
    have h' : M.theta i (v ⟨I.1.erase i, Finset.subset_univ _⟩) = 0 := by
      simp only [v]
      split_ifs
      exacts [h i, map_zero _]
    rw [Module.End.mul_apply, componentwise_apply, exteriorMul_apply]
    split_ifs
    · rw [map_zsmul, h', smul_zero, Pi.zero_apply]
    · rw [map_zero, Pi.zero_apply]
  obtain ⟨w, hw⟩ := (Submodule.Quotient.eq _).mp
    (LinearMap.congr_fun hij (Submodule.Quotient.mk ⟨v, hv⟩))
  have hm : v ⟨∅, Finset.empty_subset _⟩ = m := if_pos rfl
  have h0 : M.koszulOn Finset.univ w ⟨∅, Finset.empty_subset _⟩ = M.xl i m - M.xl j m :=
    (congrFun hw _).trans (congrArg (fun m => M.xl i m - M.xl j m) hm)
  have h1 : M.koszulOn Finset.univ w ⟨∅, Finset.empty_subset _⟩ = 0 := by
    rw [koszulOn, LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Module.End.mul_apply, componentwise_apply, exteriorMul_apply,
      if_neg (Finset.notMem_empty i), map_zero]
  exact sub_eq_zero.mp (h0.symm.trans h1)

/-- Two variables that do not act alike on an element of the first term of a cone do not act alike
on its Hochschild cohomology. -/
theorem hochschildX_cone_ne {A B : BimoduleComplex k n} {f : A.carrier →ₗ[k] B.carrier}
    {hf : A.IsHom B 1 f} {hd : B.d ∘ₗ f + f ∘ₗ A.d = 0} {i j : Fin n} {m : A.carrier}
    (h : ∀ l, A.theta l m = 0) (hm : A.xl i m ≠ A.xl j m) :
    TwistedAction.hochschildX (cone A B f hf hd) Finset.univ i ≠
      TwistedAction.hochschildX (cone A B f hf hd) Finset.univ j := fun hij =>
  hm <| congrArg Prod.fst <| xl_eq_of_hochschildX_eq hij (m := (m, 0)) fun l =>
    Prod.ext (h l) (B.theta l).map_zero

/-- For a crossing of two strands with different labels it is not a differential. -/
theorem labelledHochschildDifferential_negative [Nontrivial k] {c : Fin 2 → ι} (hc : c 0 ≠ c 1) :
    labelledHochschildDifferential (TwistedAction.negative k 2 0) c *
      labelledHochschildDifferential (TwistedAction.negative k 2 0) c ≠ 0 := fun h => by
  have h1 : ∀ l, ((regular k 2).shift 1 (-1)).theta l (1 : MvPolynomial (Fin 2) k) = 0 := fun l =>
    (theta_apply _ _ _).trans (sub_self _)
  have h2 : ((regular k 2).shift 1 (-1)).xl 0 (1 : MvPolynomial (Fin 2) k) ≠
      ((regular k 2).shift 1 (-1)).xl 1 (1 : MvPolynomial (Fin 2) k) := fun h => by
    have h3 : (MvPolynomial.X 0 * 1 : MvPolynomial (Fin 2) k) = MvPolynomial.X 1 * 1 := h
    rw [mul_one, mul_one] at h3
    exact zero_ne_one (MvPolynomial.X_injective h3)
  have h4 : TwistedAction.hochschildX (negativeEH k 2 0) Finset.univ 0 ≠
      TwistedAction.hochschildX (negativeEH k 2 0) Finset.univ 1 := by
    rw [negativeEH]
    exact hochschildX_cone_ne h1 h2
  refine h4 (LinearMap.ext fun z => sub_eq_zero.mp ?_)
  exact (coeffPart_curvature hc _ z).symm.trans ((congrArg _ (LinearMap.congr_fun
    ((labelledHochschildDifferential_mul_self _ c).symm.trans h) _)).trans (map_zero _))

end Published3.Soergel.LabelledYificationSanity
