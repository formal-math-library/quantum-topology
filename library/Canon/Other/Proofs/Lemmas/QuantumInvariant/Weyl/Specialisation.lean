import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Operator
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixWordIndependence
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModuleOperator
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylMultiplicity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredIntegral
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredModule
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ConstantColour
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Weyl.Product
import Canon.Other.Proofs.Lemmas.QuantumInvariant.YangBaxter

/-!
# Specialising the coloured numbers of Weyl modules

In the bases by global elements the R-matrix on sums of Weyl modules and the pivotal elements
have matrices of Laurent polynomials in `s`, the same at every parameter. So the coloured number
of a braid is one fraction of Laurent polynomials at every parameter, and two braids with the same
number at a transcendental parameter have the same number at every root of unity. The braid
relations between the matrices specialise too, so every coloured braid has a number at every
parameter.

## Main statements

* `Canon.LusztigSpecialisation.exists_fraction_isColouredInvariant`
* `Canon.LusztigSpecialisation.exists_isColouredInvariant_weylModule`: existence at every parameter.
* `Canon.LusztigSpecialisation.IsColouredInvariant.eq_of_generic`
* `Canon.LusztigSpecialisation.IsColouredInvariant.eq_zpow_mul_of_markovEquivalent`: the twist.
* `Canon.LusztigSpecialisation.IsColouredInvariant.eq_of_markovEquivalent`: with one Weyl module on
  every strand the number is an invariant of the closed braid and its exponent sum.
-/

noncomputable section

open TensorProduct

namespace Canon.LusztigSpecialisation

open lusztigForm (laurentQ evalLaurent_map_laurentQ globalMonomial labelWeight negativePart
  mem_span_globalMonomial exists_sub_mem_highestWeightIdeal)
open NegativeHalf (GlobalLabel)

variable {I : Type*} {D : CartanDatum I}

/-- The substitution `q ↦ s ^ L` of Laurent polynomials. -/
lemma exists_powerSubstitution (L : ℕ) :
    ∃ σ : LaurentPolynomial ℚ →+* LaurentPolynomial ℚ, ∀ {k : Type} [Field k] [CharZero k]
      (s : kˣ) (c : LaurentPolynomial ℚ), evalLaurent s (σ c) = evalLaurent (s ^ L) c := by
  refine ⟨LaurentPolynomial.eval₂ LaurentPolynomial.C (laurentQ ^ L), fun {k} _ _ s c => ?_⟩
  induction c using LaurentPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | C_mul_T n a =>
    rw [map_mul, map_mul, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
      evalLaurent_T]
    congr 1
    · simp [evalLaurent]
    · have h : ∀ u : (LaurentPolynomial ℚ)ˣ, evalLaurent s (u : LaurentPolynomial ℚ) =
          (Units.map (evalLaurent s : LaurentPolynomial ℚ →* k) u : k) := fun _ => rfl
      rw [h, map_zpow, map_pow, evalLaurent_map_laurentQ]

/-- An element of the integral form sends a basis vector by a global element to a combination of
them with coefficients that are one Laurent polynomial each at every parameter. -/
lemma exists_ofForm_smul_weylGlobalBasis (n : I → ℕ) (u : lusztigForm D) (b : weylLabels D n) :
    ∃ c : weylLabels D n →₀ LaurentPolynomial ℚ, ∀ {k : Type} [Field k] [CharZero k] (ζ : kˣ),
      ofForm D ζ u • weylGlobalBasis D ζ n b =
        c.sum fun b' r => evalLaurent ζ r • weylGlobalBasis D ζ n b' := by
  classical
  obtain ⟨g, hg, hug⟩ := exists_sub_mem_highestWeightIdeal n (u * globalMonomial b.1)
  suffices ∃ c : weylLabels D n →₀ LaurentPolynomial ℚ, ∀ {k : Type} [Field k] [CharZero k]
      (ζ : kˣ), ofForm D ζ g • weylVector D ζ n =
        c.sum fun b' r => evalLaurent ζ r • weylGlobalBasis D ζ n b' by
    obtain ⟨c, hc⟩ := this
    refine ⟨c, fun {k} _ _ ζ => ?_⟩
    have e := ofForm_smul_weylVector_eq_zero (ζ := ζ) hug
    rw [map_sub, sub_smul, sub_eq_zero, hc ζ, map_mul, mul_smul] at e
    rwa [weylGlobalBasis_apply]
  have hg' := mem_span_globalMonomial (show g ∈ negativePart D from hg)
  clear hug hg
  induction hg' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b', rfl⟩ := hx
    by_cases hb : b' ∈ weylLabels D n
    · refine ⟨Finsupp.single ⟨b', hb⟩ 1, fun {k} _ _ ζ => ?_⟩
      rw [Finsupp.sum_single_index (by simp), map_one, one_smul, weylGlobalBasis_apply]
      rfl
    · exact ⟨0, fun {k} _ _ ζ => by
        simp [globalMonomial_smul_eq_zero (fun i r hr => dividedF_smul_weylVector i hr) hb]⟩
  | zero => exact ⟨0, fun {k} _ _ ζ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨c', hc'⟩ := hy
    refine ⟨c + c', fun {k} _ _ ζ => ?_⟩
    rw [map_add, add_smul, hc, hc', Finsupp.sum_add_index' (by simp) fun a r r' => by
      rw [map_add, add_smul]]
  | smul r x _ hx =>
    obtain ⟨c, hc⟩ := hx
    refine ⟨r • c, fun {k} _ _ ζ => ?_⟩
    rw [ofForm_smul, smul_assoc, hc, Finsupp.sum_smul_index (by simp), Finsupp.smul_sum]
    exact Finsupp.sum_congr fun a _ => by rw [map_mul, mul_smul]

variable {J : Type*} [Fintype J] (g : J → I → ℕ)

variable (D) in
/-- The basis of a finite product of Weyl modules by global elements. -/
abbrev piGlobalBasis {k : Type} [Field k] [CharZero k] (ζ : kˣ) :
    Module.Basis ((j : J) × weylLabels D (g j)) k (∀ j, WeylModule D ζ (g j)) :=
  Pi.basis fun j => weylGlobalBasis D ζ (g j)

variable [∀ j, Fintype (weylLabels D (g j))]

/-- The matrices of the elements of the integral form on a sum of Weyl modules are matrices of
Laurent polynomials, the same at every parameter. -/
lemma exists_ofForm_matrix :
    ∃ X : lusztigForm D → Matrix ((j : J) × weylLabels D (g j)) ((j : J) × weylLabels D (g j))
        (LaurentPolynomial ℚ),
      ∀ {k : Type} [Field k] [CharZero k] (ζ : kˣ) (u : lusztigForm D) b,
        ofForm D ζ u • piGlobalBasis D g ζ b =
          ∑ b', evalLaurent ζ (X u b' b) • piGlobalBasis D g ζ b' := by
  classical
  choose c hc using fun u (b : (j : J) × weylLabels D (g j)) =>
    exists_ofForm_smul_weylGlobalBasis (g b.1) u b.2
  refine ⟨fun u b' b => if h : b'.1 = b.1 then c u b (h ▸ b'.2) else 0, fun {k} _ _ ζ u b => ?_⟩
  obtain ⟨j, b⟩ := b
  rw [Fintype.sum_sigma, Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp only [Pi.basis_apply, dite_true]
  rw [← Pi.single_smul, hc u ⟨j, b⟩ ζ, Finsupp.sum_fintype _ _ (by simp)]
  exact (map_sum (LinearMap.single k (fun i => WeylModule D ζ (g i)) j) _ _).trans
    (Finset.sum_congr rfl fun x _ => map_smul _ _ _)

variable [Fintype I]

/-- The matrix of the R-matrix on a sum of Weyl modules is one matrix of Laurent polynomials
in `s` at every parameter. -/
lemma exists_rMatrix_matrix (hD : D.IsFiniteType) :
    ∃ Q : Matrix (((j : J) × weylLabels D (g j)) × ((j : J) × weylLabels D (g j)))
        (((j : J) × weylLabels D (g j)) × ((j : J) × weylLabels D (g j))) (LaurentPolynomial ℚ),
      ∀ {k : Type} [Field k] [CharZero k] (ζ s : kˣ) (word : List I)
        (R : (∀ j, WeylModule D ζ (g j)) ⊗[k] (∀ j, WeylModule D ζ (g j)) →ₗ[k]
          (∀ j, WeylModule D ζ (g j)) ⊗[k] (∀ j, WeylModule D ζ (g j))),
        IsRMatrixAction D ζ s word (∀ j, WeylModule D ζ (g j)) (∀ j, WeylModule D ζ (g j)) R →
        ∀ p, R (piGlobalBasis D g ζ p.1 ⊗ₜ piGlobalBasis D g ζ p.2) =
          ∑ p', evalLaurent s (Q p' p) •
            (piGlobalBasis D g ζ p'.1 ⊗ₜ[k] piGlobalBasis D g ζ p'.2) := by
  classical
  obtain ⟨X, hX⟩ := exists_ofForm_matrix (D := D) g
  obtain ⟨σ, hσ⟩ := exists_powerSubstitution D.weightDenominator
  obtain ⟨w₀, hw₀⟩ := hD.exists_isLongestWord
  set ζ₀ : (RatFunc ℚ)ˣ := qVar ^ D.weightDenominator with hζ₀def
  have hζ₀ : Function.Injective (evalLaurent ζ₀) :=
    evalLaurent_qVar_pow_injective D.weightDenominator_pos
  have hq : Function.Injective (evalLaurent (qVar : (RatFunc ℚ)ˣ)) := by
    simpa using evalLaurent_qVar_pow_injective one_pos
  have : ∀ j, FiniteDimensional (RatFunc ℚ) (WeylModule D ζ₀ (g j)) := fun j =>
    finiteDimensional_weylModule hD
  have hT := isTypeOne_pi fun j => isTypeOne_weylModule D ζ₀ (g j)
  obtain ⟨R₀, hR₀, -, -⟩ := exists_isRMatrixAction hζ₀ hD (s := qVar) hζ₀def.symm hw₀ hT hT
  obtain ⟨-, -, -, -, hR₀⟩ := hR₀
  let wt : (j : J) × weylLabels D (g j) → I → ℤ := fun b => labelWeight (g b.1) b.2.1
  have hwt : ∀ {k : Type} [Field k] [CharZero k] (ζ : kˣ) b,
      piGlobalBasis D g ζ b ∈ weightSpace D ζ (∀ j, WeylModule D ζ (g j)) (wt b) := by
    intro k _ _ ζ b
    obtain ⟨j, b⟩ := b
    refine mem_weightSpace_pi.2 fun i => ?_
    rw [Pi.basis_apply]
    rcases eq_or_ne i j with rfl | hi
    · simpa [wt] using weylGlobalVector_mem_weightSpace ζ b.1
    · simp [hi]
  let T : (Fin w₀.length → ℕ) → Matrix (((j : J) × weylLabels D (g j)) ×
      ((j : J) × weylLabels D (g j))) (((j : J) × weylLabels D (g j)) ×
      ((j : J) × weylLabels D (g j))) (LaurentPolynomial ℚ) := fun m p' p =>
    LaurentPolynomial.T (D.symmetriserGcd * D.weightExponent (wt p.1 + monomialWeight D w₀ m)
        (wt p.2 - monomialWeight D w₀ m)) *
      σ (laurentRCoefficient D w₀ m * (X (formMonomialE D w₀ m) p'.1 p.1 *
        X (formMonomialF D w₀ m) p'.2 p.2))
  have hterm : ∀ {k : Type} [Field k] [CharZero k] (ζ s : kˣ), s ^ D.weightDenominator = ζ →
      ∀ m p, rMatrixTerm D ζ s w₀ (∀ j, WeylModule D ζ (g j)) (∀ j, WeylModule D ζ (g j))
          m (wt p.1) (wt p.2) (piGlobalBasis D g ζ p.1) (piGlobalBasis D g ζ p.2) =
        ∑ p', evalLaurent s (T m p' p) •
          (piGlobalBasis D g ζ p'.1 ⊗ₜ[k] piGlobalBasis D g ζ p'.2) := by
    intro k _ _ ζ s hs m p
    rw [rMatrixTerm, hX, hX, TensorProduct.sum_tmul, Finset.smul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [TensorProduct.tmul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [T, map_mul, hσ, hs, evalLaurent_laurentRCoefficient, evalLaurent_T,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
    congr 2
    ring
  let M : Finset (Fin w₀.length → ℕ) := Finset.univ.biUnion fun p =>
    (hR₀ _ _ _ (hwt ζ₀ (p : ((j : J) × weylLabels D (g j)) ×
      ((j : J) × weylLabels D (g j))).1) _ (hwt ζ₀ p.2)).1.toFinset
  have hM : ∀ m ∉ M, T m = 0 := by
    intro m hm
    refine Matrix.ext fun p' p => ?_
    have h0 : rMatrixTerm D ζ₀ qVar w₀ _ _ m (wt p.1) (wt p.2)
        (piGlobalBasis D g ζ₀ p.1) (piGlobalBasis D g ζ₀ p.2) = 0 := by
      by_contra h
      exact hm (Finset.mem_biUnion.2 ⟨p, Finset.mem_univ _, Set.Finite.mem_toFinset _ |>.2 h⟩)
    rw [hterm ζ₀ qVar hζ₀def.symm] at h0
    have := Fintype.linearIndependent_iff.1
      (((piGlobalBasis D g ζ₀)).tensorProduct ((piGlobalBasis D g ζ₀))).linearIndependent
      (fun p' => evalLaurent qVar (T m p' p)) (by
        simpa only [Module.Basis.tensorProduct_apply'] using h0) p'
    exact (map_eq_zero_iff _ hq).1 this
  refine ⟨∑ m ∈ M, T m, fun {k} _ _ ζ s word R hR p => ?_⟩
  obtain ⟨hs, hw, -, -, hR⟩ := hR
  obtain ⟨hfin', hval⟩ := hR _ _ _ (hwt ζ p.1) _ (hwt ζ p.2)
  have hzero : ∀ m ∉ M, rMatrixTerm D ζ s w₀ (∀ j, WeylModule D ζ (g j))
      (∀ j, WeylModule D ζ (g j)) m (wt p.1) (wt p.2) (piGlobalBasis D g ζ p.1)
      (piGlobalBasis D g ζ p.2) = 0 := fun m hm => by
    rw [hterm ζ s hs, hM m hm]
    simp
  have hfin : (Function.support fun m => rMatrixTerm D ζ s w₀ (∀ j, WeylModule D ζ (g j))
      (∀ j, WeylModule D ζ (g j)) m (wt p.1) (wt p.2) (piGlobalBasis D g ζ p.1)
      (piGlobalBasis D g ζ p.2)).Finite :=
    M.finite_toSet.subset fun m hm => by_contra fun h => hm (hzero m h)
  let Φ : lusztigForm D →+ lusztigForm D →+
      (∀ j, WeylModule D ζ (g j)) ⊗[k] (∀ j, WeylModule D ζ (g j)) :=
    AddMonoidHom.mk' (fun a => AddMonoidHom.mk'
        (fun b => (ofForm D ζ a • piGlobalBasis D g ζ p.1) ⊗ₜ
          (ofForm D ζ b • piGlobalBasis D g ζ p.2))
        fun b b' => by rw [map_add, add_smul, tmul_add])
      fun a a' => AddMonoidHom.ext fun b => by simp [add_smul, add_tmul]
  rw [hval]
  refine (finsum_rMatrixSum_eq hD hw hw₀ Φ
    (fun c a b => by simp [Φ, ofForm_smul, smul_tmul', smul_assoc])
    (fun γ => ((s ^ (D.symmetriserGcd * D.weightExponent (wt p.1 + γ) (wt p.2 - γ)) : kˣ) : k))
    (fun m => rfl) (fun m => rfl) hfin' hfin).trans ?_
  change (∑ᶠ m, rMatrixTerm D ζ s w₀ (∀ j, WeylModule D ζ (g j)) (∀ j, WeylModule D ζ (g j))
      m (wt p.1) (wt p.2) (piGlobalBasis D g ζ p.1) (piGlobalBasis D g ζ p.2)) = _
  rw [finsum_eq_sum_of_support_subset _ (s := M) fun m hm => by_contra fun h => hm (hzero m h),
    Finset.sum_congr rfl fun m _ => hterm ζ s hs m p, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [Matrix.sum_apply, map_sum, Finset.sum_smul]

open scoped Classical in
/-- A generator of the braid group has one matrix of Laurent polynomials at every parameter. -/
lemma exists_pairMap_matrix (hD : D.IsFiniteType) {n : ℕ} (i : Fin (n - 1)) :
    ∃ S : Matrix (Fin n → (j : J) × weylLabels D (g j)) (Fin n → (j : J) × weylLabels D (g j))
        (LaurentPolynomial ℚ),
      ∀ {k : Type} [Field k] [CharZero k] (ζ s : kˣ) (word : List I)
        (R : (∀ j, WeylModule D ζ (g j)) ⊗[k] (∀ j, WeylModule D ζ (g j)) →ₗ[k]
          (∀ j, WeylModule D ζ (g j)) ⊗[k] (∀ j, WeylModule D ζ (g j))),
        IsRMatrixAction D ζ s word (∀ j, WeylModule D ζ (g j)) (∀ j, WeylModule D ζ (g j)) R →
        LinearMap.toMatrix (Basis.piTensorProduct fun _ : Fin n => (piGlobalBasis D g ζ))
            (Basis.piTensorProduct fun _ : Fin n => (piGlobalBasis D g ζ))
            (pairMap ((TensorProduct.comm k _ _).toLinearMap ∘ₗ R)
              (EnhancedYangBaxterOperator.left_ne_right i)) = S.map (evalLaurent s) := by
  classical
  obtain ⟨Q, hQ⟩ := exists_rMatrix_matrix g hD
  refine ⟨Matrix.of fun f' f => ∑ p, if Function.update (Function.update f (BraidGroup.left i) p.2)
      (BraidGroup.right i) p.1 = f' then Q p (f (BraidGroup.left i), f (BraidGroup.right i))
    else 0, fun {k} _ _ ζ s word R hR => Matrix.ext fun f' f => ?_⟩
  rw [LinearMap.toMatrix_apply, Basis.piTensorProduct_apply, pairMap_tprod, LinearMap.comp_apply,
    hQ ζ s word R hR (f (BraidGroup.left i), f (BraidGroup.right i))]
  simp only [map_sum, map_smul, LinearEquiv.coe_coe, TensorProduct.comm_tmul, insertPair_tmul,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, Matrix.map_apply,
    Matrix.of_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  have e : Function.update (Function.update (fun q => piGlobalBasis D g ζ (f q)) (BraidGroup.left i)
      (piGlobalBasis D g ζ p.2)) (BraidGroup.right i) (piGlobalBasis D g ζ p.1) =
      fun q => piGlobalBasis D g ζ
        (Function.update (Function.update f (BraidGroup.left i) p.2) (BraidGroup.right i) p.1 q) := by
    funext q
    simp only [Function.update_apply]
    split_ifs <;> rfl
  rw [e, ← Basis.piTensorProduct_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> simp

open scoped Classical in
/-- The pivotal elements of a colouring have one matrix of Laurent polynomials at every
parameter. -/
lemma exists_colouredPivot_matrix {n : ℕ} (colour : Fin n → J) :
    ∃ C : Matrix (Fin n → (j : J) × weylLabels D (g j)) (Fin n → (j : J) × weylLabels D (g j))
        (LaurentPolynomial ℚ),
      ∀ {k : Type} [Field k] [CharZero k] (ζ s : kˣ), s ^ D.weightDenominator = ζ →
        LinearMap.toMatrix (Basis.piTensorProduct fun _ : Fin n => (piGlobalBasis D g ζ))
            (Basis.piTensorProduct fun _ : Fin n => (piGlobalBasis D g ζ))
            (PiTensorProduct.map fun p => colouredPivot D ζ (fun j => WeylModule D ζ (g j))
              (colour p)) = C.map (evalLaurent s) := by
  classical
  obtain ⟨X, hX⟩ := exists_ofForm_matrix (D := D) g
  obtain ⟨σ, hσ⟩ := exists_powerSubstitution D.weightDenominator
  refine ⟨Matrix.of fun f' f => ∏ p, if (f p).1 = colour p then
      σ (X (lusztigForm.K D D.twoRho) (f' p) (f p)) else 0,
    fun {k} _ _ ζ s hs => Matrix.ext fun f' f => ?_⟩
  rw [LinearMap.toMatrix_apply, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod,
    Basis.piTensorProduct_repr_tprod_apply, Matrix.map_apply, Matrix.of_apply, map_prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [colouredPivot_apply]
  have h : Pi.single (M := fun j => WeylModule D ζ (g j)) (colour p)
      (pivotalElement D ζ • piGlobalBasis D g ζ (f p) (colour p)) =
      if (f p).1 = colour p then pivotalElement D ζ • piGlobalBasis D g ζ (f p) else 0 := by
    split_ifs with h
    · funext j
      rcases eq_or_ne j (colour p) with rfl | hj
      · simp
      · simp [hj, Pi.basis_apply, h]
    · rw [Pi.basis_apply, Pi.single_eq_of_ne (Ne.symm h)]
      simp
  rw [h]
  split_ifs
  · rw [pivotalElement, hX, map_sum]
    simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    simp [hσ, hs]
  · simp

omit [Fintype J] in
/-- A braid has matrices that are one fraction of matrices of Laurent polynomials at every
parameter, once the generators have. -/
lemma exists_fraction_matrix {n : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    (S : Fin (n - 1) → Matrix F F (LaurentPolynomial ℚ)) (β : BraidGroup n) :
    ∃ (N : Matrix F F (LaurentPolynomial ℚ)) (d : LaurentPolynomial ℚ),
      ∀ {k : Type} [Field k] [CharZero k] (s : kˣ) (ρ : BraidGroup n →* (Matrix F F k)ˣ),
        (∀ i, (ρ (BraidGroup.σ i) : Matrix F F k) = (S i).map (evalLaurent s)) →
          evalLaurent s d ≠ 0 ∧
            evalLaurent s d • (ρ β : Matrix F F k) = N.map (evalLaurent s) := by
  induction β using BraidGroup.induction_on with
  | one => exact ⟨1, 1, fun {k} _ _ s ρ _ => by simp [Matrix.map_one]⟩
  | σ_mul i γ ih =>
    obtain ⟨N, d, h⟩ := ih
    refine ⟨S i * N, d, fun {k} _ _ s ρ hρ => ?_⟩
    obtain ⟨hd, he⟩ := h s ρ hρ
    refine ⟨hd, ?_⟩
    rw [map_mul, Units.val_mul, hρ, Matrix.map_mul, ← mul_smul_comm, he]
  | inv_σ_mul i γ ih =>
    obtain ⟨N, d, h⟩ := ih
    refine ⟨(S i).adjugate * N, (S i).det * d, fun {k} _ _ s ρ hρ => ?_⟩
    obtain ⟨hd, he⟩ := h s ρ hρ
    have hA : IsUnit ((S i).map (evalLaurent s)) := hρ i ▸ Units.isUnit _
    have hdet : IsUnit ((evalLaurent s) (S i).det) := by
      rw [RingHom.map_det]; exact (Matrix.isUnit_iff_isUnit_det _).1 hA
    refine ⟨by rw [map_mul]; exact mul_ne_zero hdet.ne_zero hd, ?_⟩
    have hinv : evalLaurent s (S i).det • ((ρ (BraidGroup.σ i))⁻¹ : (Matrix F F k)ˣ).val =
        (S i).adjugate.map (evalLaurent s) := by
      have := congrArg (fun A => A * ((ρ (BraidGroup.σ i))⁻¹ : (Matrix F F k)ˣ).val)
        (Matrix.adjugate_mul ((S i).map (evalLaurent s)))
      rw [← hρ, mul_assoc, Units.mul_inv, mul_one, smul_mul_assoc, one_mul, hρ] at this
      rw [show evalLaurent s (S i).det = ((S i).map (evalLaurent s)).det from RingHom.map_det _ _,
        ← this]
      exact (RingHom.map_adjugate (evalLaurent s) (S i)).symm
    rw [map_mul (evalLaurent s), map_mul ρ, map_inv ρ, Units.val_mul, Matrix.map_mul, ← hinv,
      ← he, smul_mul_smul_comm]

omit [∀ j, Fintype (weylLabels D (g j))] in
/-- At every parameter the coloured number of a braid in Weyl modules is the same fraction of
Laurent polynomials in `s`. -/
theorem exists_fraction_isColouredInvariant (hD : D.IsFiniteType) {n : ℕ}
    (β : BraidGroup n) (colour : Fin n → J) :
    ∃ P d : LaurentPolynomial ℚ, ∀ {k : Type} [Field k] [CharZero k] (ζ s : kˣ) (x : k),
      IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g j)) β colour x →
        evalLaurent s d ≠ 0 ∧ x * evalLaurent s d = evalLaurent s P := by
  classical
  have : ∀ j, Fintype (weylLabels D (g j)) := fun j =>
    have := finiteDimensional_weylModule (ζ := qVar) (n := g j) hD
    have := Module.Finite.finite_basis (weylGlobalBasis D qVar (g j))
    Fintype.ofFinite _
  choose S hS using fun i : Fin (n - 1) => exists_pairMap_matrix g hD i
  obtain ⟨C, hC⟩ := exists_colouredPivot_matrix (D := D) g colour
  obtain ⟨N, d, hN⟩ := exists_fraction_matrix S β
  refine ⟨(N * C).trace, d, fun {k} _ _ ζ s x hx => ?_⟩
  obtain ⟨-, hfd, -, -, word, R, ρ, hR, hρ, hx⟩ := hx.exists_eq_trace
  let b := Basis.piTensorProduct fun _ : Fin n => (piGlobalBasis D g ζ)
  let φ := LinearMap.toMatrixAlgEquiv b
  obtain ⟨hd, he⟩ := hN s ((Units.map (φ : _ →* _)).comp ρ) fun i => by
    simpa [φ, hρ, LinearMap.toMatrixAlgEquiv] using hS i ζ s word R hR
  refine ⟨hd, ?_⟩
  have he' : evalLaurent s d • φ (ρ β : Module.End k _) = N.map (evalLaurent s) := he
  rw [hx, LinearMap.trace_eq_matrix_trace k b, mul_comm, LinearMap.toMatrix_mul, ← smul_eq_mul,
    ← Matrix.trace_smul, ← smul_mul_assoc, hC ζ s hR.1]
  erw [he']
  rw [← Matrix.map_mul]
  exact (AddMonoidHom.map_trace (evalLaurent s).toAddMonoidHom _).symm

/-- Coloured numbers of Weyl modules that differ by a power of `s` at a transcendental parameter
differ by that power at every parameter. -/
theorem IsColouredInvariant.eq_zpow_mul_of_generic {J' : Type*} [Fintype J'] (hD : D.IsFiniteType)
    {g : J → I → ℕ} {g' : J' → I → ℕ} {n m : ℕ} {β : BraidGroup n} {γ : BraidGroup m}
    {colour : Fin n → J} {colour' : Fin m → J'} {k₀ : Type} [Field k₀] [CharZero k₀]
    {ζ₀ s₀ : k₀ˣ} (hs₀ : Function.Injective (evalLaurent s₀)) {e : ℤ} {z : k₀}
    (hβ : IsColouredInvariant D ζ₀ s₀ (fun j => WeylModule D ζ₀ (g j)) β colour
      (((s₀ ^ e : k₀ˣ) : k₀) * z))
    (hγ : IsColouredInvariant D ζ₀ s₀ (fun j => WeylModule D ζ₀ (g' j)) γ colour' z)
    {k : Type} [Field k] [CharZero k] {ζ s : kˣ} {x y : k}
    (hx : IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g j)) β colour x)
    (hy : IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g' j)) γ colour' y) :
    x = ((s ^ e : kˣ) : k) * y := by
  obtain ⟨P, d, hP⟩ := exists_fraction_isColouredInvariant g hD β colour
  obtain ⟨P', d', hP'⟩ := exists_fraction_isColouredInvariant g' hD γ colour'
  have hcross : P * d' = LaurentPolynomial.T e * P' * d := hs₀ <| by
    rw [map_mul, map_mul, map_mul, evalLaurent_T, ← (hP _ _ _ hβ).2, ← (hP' _ _ _ hγ).2]
    ring
  obtain ⟨hd, hxd⟩ := hP _ _ _ hx
  obtain ⟨hd', hyd⟩ := hP' _ _ _ hy
  refine mul_right_cancel₀ (mul_ne_zero hd hd') ?_
  calc x * (evalLaurent s d * evalLaurent s d') = evalLaurent s (P * d') := by
        rw [map_mul, ← hxd]; ring
    _ = evalLaurent s (LaurentPolynomial.T e * P' * d) := by rw [hcross]
    _ = _ := by rw [map_mul, map_mul, evalLaurent_T, ← hyd]; ring

/-- Coloured numbers of Weyl modules that agree at a transcendental parameter agree at every
parameter. -/
theorem IsColouredInvariant.eq_of_generic {J' : Type*} [Fintype J'] (hD : D.IsFiniteType)
    {g : J → I → ℕ} {g' : J' → I → ℕ} {n m : ℕ} {β : BraidGroup n} {γ : BraidGroup m}
    {colour : Fin n → J} {colour' : Fin m → J'} {k₀ : Type} [Field k₀] [CharZero k₀]
    {ζ₀ s₀ : k₀ˣ} (hs₀ : Function.Injective (evalLaurent s₀)) {z : k₀}
    (hβ : IsColouredInvariant D ζ₀ s₀ (fun j => WeylModule D ζ₀ (g j)) β colour z)
    (hγ : IsColouredInvariant D ζ₀ s₀ (fun j => WeylModule D ζ₀ (g' j)) γ colour' z)
    {k : Type} [Field k] [CharZero k] {ζ s : kˣ} {x y : k}
    (hx : IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g j)) β colour x)
    (hy : IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g' j)) γ colour' y) : x = y := by
  simpa using eq_zpow_mul_of_generic (e := 0) hD hs₀ (by simpa using hβ) hγ hx hy

omit [∀ j, Fintype (weylLabels D (g j))] in
/-- At every parameter the braid groups act on the tensor powers of a product of Weyl modules by
the R-matrix: their relations are equations between matrices of Laurent polynomials, and hold at a
transcendental parameter. -/
lemma IsRMatrixAction.exists_braidHom_weylProduct {k : Type} [Field k] [CharZero k] {ζ s : kˣ}
    (hD : D.IsFiniteType) {word : List I}
    {R : (∀ j, WeylModule D ζ (g j)) ⊗[k] (∀ j, WeylModule D ζ (g j)) →ₗ[k]
      (∀ j, WeylModule D ζ (g j)) ⊗[k] (∀ j, WeylModule D ζ (g j))}
    (hR : IsRMatrixAction D ζ s word (∀ j, WeylModule D ζ (g j)) (∀ j, WeylModule D ζ (g j)) R)
    (hbij : Function.Bijective R) (n : ℕ) :
    ∃ ρ : BraidGroup n →* (Module.End k (⨂[k] _ : Fin n, ∀ j, WeylModule D ζ (g j)))ˣ, ∀ i,
      (ρ (BraidGroup.σ i) : Module.End k (⨂[k] _ : Fin n, ∀ j, WeylModule D ζ (g j))) =
        pairMap ((TensorProduct.comm k _ _).toLinearMap ∘ₗ R)
          (EnhancedYangBaxterOperator.left_ne_right i) := by
  classical
  have : ∀ j, Fintype (weylLabels D (g j)) := fun j =>
    have := finiteDimensional_weylModule (ζ := qVar) (n := g j) hD
    have := Module.Finite.finite_basis (weylGlobalBasis D qVar (g j))
    Fintype.ofFinite _
  choose S hS using fun i : Fin (n - 1) => exists_pairMap_matrix g hD i
  -- the braid relations between the matrices hold at a transcendental parameter, hence always
  have hrel : ∀ i j : Fin (n - 1), (i : ℕ) + 1 = j → S i * S j * S i = S j * S i * S j := by
    intro i j hij
    set ζ₀ : (RatFunc ℚ)ˣ := qVar ^ D.weightDenominator with hζ₀def
    have hζ₀ : Function.Injective (evalLaurent ζ₀) :=
      evalLaurent_qVar_pow_injective D.weightDenominator_pos
    have hq : Function.Injective (evalLaurent (qVar : (RatFunc ℚ)ˣ)) := by
      simpa using evalLaurent_qVar_pow_injective one_pos
    have : ∀ j, FiniteDimensional (RatFunc ℚ) (WeylModule D ζ₀ (g j)) := fun j =>
      finiteDimensional_weylModule hD
    obtain ⟨w, hw⟩ := hD.exists_isLongestWord
    have hT := isTypeOne_pi fun j => isTypeOne_weylModule D ζ₀ (g j)
    obtain ⟨R₀, hR₀, hb₀, -⟩ := exists_isRMatrixAction hζ₀ hD (s := qVar) hζ₀def.symm hw hT hT
    obtain ⟨ρ₀, hρ₀⟩ := hR₀.exists_braidHom hζ₀ hD (isFGenerated_weylProduct hζ₀) hb₀ n
    have h : ∀ l, LinearMap.toMatrixAlgEquiv (Basis.piTensorProduct fun _ : Fin n =>
        piGlobalBasis D g ζ₀) (ρ₀ (BraidGroup.σ l)).val = (S l).map (evalLaurent qVar) := fun l => by
      simpa [hρ₀, LinearMap.toMatrixAlgEquiv] using hS l ζ₀ qVar w R₀ hR₀
    refine Matrix.map_injective hq ?_
    simp only [Matrix.map_mul, ← h, ← map_mul, ← Units.val_mul]
    rw [BraidGroup.σ_braid hij]
  let e := LinearEquiv.ofBijective ((TensorProduct.comm k _ _).toLinearMap ∘ₗ R)
    ((TensorProduct.comm k _ _).bijective.comp hbij)
  refine ⟨BraidGroup.lift
    (fun i => Units.map (pairHom (EnhancedYangBaxterOperator.left_ne_right i))
        (LinearMap.GeneralLinearGroup.ofLinearEquiv e))
    (fun i j h => Units.ext <| by
      apply pairMap_comm <;> simp [BraidGroup.left, BraidGroup.right, Fin.ext_iff] <;> omega)
    (fun i j hij => Units.ext <| (LinearMap.toMatrixAlgEquiv (Basis.piTensorProduct fun _ : Fin n =>
      piGlobalBasis D g ζ)).injective ?_), fun i => ?_⟩
  · have h : ∀ l, LinearMap.toMatrixAlgEquiv (Basis.piTensorProduct fun _ : Fin n =>
        piGlobalBasis D g ζ) (pairMap ((TensorProduct.comm k _ _).toLinearMap ∘ₗ R)
          (EnhancedYangBaxterOperator.left_ne_right l)) = (S l).map (evalLaurent s) :=
      fun l => hS l ζ s word R hR
    have he : (LinearMap.GeneralLinearGroup.ofLinearEquiv e).val =
        (TensorProduct.comm k _ _).toLinearMap ∘ₗ R := LinearMap.ext fun _ => rfl
    simp only [Units.val_mul, Units.coe_map, map_mul, pairHom_apply, he, h,
      ← Matrix.map_mul, hrel i j hij]
  · simp [e]
    rfl

omit [∀ j, Fintype (weylLabels D (g j))] in
/-- In finite type every coloured braid has a number in Weyl modules, at every parameter. -/
theorem exists_isColouredInvariant_weylModule {k : Type} [Field k] [CharZero k] {ζ s : kˣ}
    (hD : D.IsFiniteType) (hs : s ^ D.weightDenominator = ζ) {n : ℕ} (β : BraidGroup n)
    (colour : Fin n → J) (hcolour : ∀ p, colour (BraidGroup.toPerm β p) = colour p) :
    ∃ x, IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g j)) β colour x := by
  classical
  have : ∀ j, FiniteDimensional k (WeylModule D ζ (g j)) := fun j => finiteDimensional_weylModule hD
  obtain ⟨w, hw⟩ := hD.exists_isLongestWord
  have hT := isTypeOne_pi fun j => isTypeOne_weylModule D ζ (g j)
  have hR := isRMatrixAction_rMatrixOperator hD hw hT hT hs
  obtain ⟨ρ, hρ⟩ :=
    hR.exists_braidHom_weylProduct g hD (bijective_rMatrixOperator hD hw hT hT) n
  exact ⟨_, .of_trace ⟨hD, inferInstance, fun j => isTypeOne_weylModule D ζ _, hcolour, w, _, ρ, hR,
    hρ, rfl⟩⟩

omit [∀ j, Fintype (weylLabels D (g j))] in
/-- The coloured number with one Weyl module on every strand is the framed number of an operator
of that module. -/
lemma isColouredInvariant_framedInvariant {k : Type} [Field k] [CharZero k] {ζ s : kˣ}
    (hD : D.IsFiniteType)
    (hs : s ^ D.weightDenominator = ζ) {l : I → ℕ} [FiniteDimensional k (WeylModule D ζ l)]
    {word : List I} {e : EnhancedYangBaxterOperator k (WeylModule D ζ l)}
    (he : IsModuleOperator D ζ s (WeylModule D ζ l) word e) {n : ℕ} (β : BraidGroup n)
    (colour : Fin n → J) (hcolour : ∀ p, colour (BraidGroup.toPerm β p) = colour p) :
    IsColouredInvariant D ζ s (fun _ : J => WeylModule D ζ l) β colour (e.framedInvariant β) := by
  classical
  obtain ⟨⟨R, hR, hc⟩, hμ, hb⟩ := he
  obtain ⟨z, hz⟩ := exists_isColouredInvariant_weylModule (fun _ : J => l) hD hs β
    colour hcolour
  convert hz
  rw [hz.eq_trace_constant hR hD (ρ₀ := e.braidRep n)
    (fun i => (e.braidRep_σ i).trans (by rw [hc])),
    EnhancedYangBaxterOperator.framedInvariant, EnhancedYangBaxterOperator.invariant,
    ← mul_assoc, ← Units.val_mul, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul,
    hb, one_pow, inv_one, Units.val_one, one_mul]
  congr 3
  exact funext fun _ => LinearMap.ext fun v => hμ v

/-- With one Weyl module on every strand, a Markov equivalence multiplies the coloured number by
the power of the twist that the change of the exponent sum gives, at every parameter. -/
theorem IsColouredInvariant.eq_zpow_mul_of_markovEquivalent {J' : Type*} [Fintype J']
    (hD : D.IsFiniteType) {l : I → ℕ} {n m : ℕ} {β : BraidGroup n} {γ : BraidGroup m}
    (hM : BraidGroup.MarkovEquivalent β γ)
    {colour : Fin n → J} {colour' : Fin m → J'} {k : Type} [Field k] [CharZero k] {ζ s : kˣ}
    {x y : k} (hx : IsColouredInvariant D ζ s (fun _ => WeylModule D ζ l) β colour x)
    (hy : IsColouredInvariant D ζ s (fun _ => WeylModule D ζ l) γ colour' y) :
    x = ((s ^ (weylTwistExponent D l * ((BraidGroup.exponentSum β).toAdd -
      (BraidGroup.exponentSum γ).toAdd)) : kˣ) : k) * y := by
  classical
  set ζ₀ : (RatFunc ℚ)ˣ := qVar ^ D.weightDenominator with hζ₀def
  have hζ₀ : Function.Injective (evalLaurent ζ₀) :=
    evalLaurent_qVar_pow_injective D.weightDenominator_pos
  have := finiteDimensional_weylModule (ζ := ζ₀) (n := l) hD
  obtain ⟨w, hw⟩ := hD.exists_isLongestWord
  obtain ⟨e, he', ha⟩ :=
    exists_isModuleOperator_weylModule hζ₀ (n := l) (s := qVar) hD hζ₀def.symm hw
  have hβ := isColouredInvariant_framedInvariant hD hζ₀def.symm he' β colour hx.2.2.2.1
  rw [EnhancedYangBaxterOperator.framedInvariant, e.invariant_eq_of_markovEquivalent hM, ha,
    ← zpow_mul,
    show weylTwistExponent D l * (BraidGroup.exponentSum β).toAdd =
      weylTwistExponent D l * ((BraidGroup.exponentSum β).toAdd -
        (BraidGroup.exponentSum γ).toAdd) + weylTwistExponent D l *
          (BraidGroup.exponentSum γ).toAdd by ring,
    zpow_add, Units.val_mul, mul_assoc, zpow_mul (qVar : (RatFunc ℚ)ˣ) (weylTwistExponent D l)
      (BraidGroup.exponentSum γ).toAdd, ← ha] at hβ
  refine eq_zpow_mul_of_generic (g := fun _ => l) (g' := fun _ => l) hD (s₀ := qVar) ?_ hβ
    (isColouredInvariant_framedInvariant hD hζ₀def.symm he' γ colour' hy.2.2.2.1) hx hy
  simpa using evalLaurent_qVar_pow_injective one_pos

omit [∀ j, Fintype (weylLabels D (g j))] in
/-- With one Weyl module on every strand, the coloured number is unchanged by Markov equivalence
that keeps the exponent sum, at every parameter. -/
theorem IsColouredInvariant.eq_of_markovEquivalent {J' : Type*} [Fintype J']
    (hD : D.IsFiniteType) {l : I → ℕ} {n m : ℕ} {β : BraidGroup n} {γ : BraidGroup m}
    (hM : BraidGroup.MarkovEquivalent β γ)
    (he : BraidGroup.exponentSum β = BraidGroup.exponentSum γ)
    {colour : Fin n → J} {colour' : Fin m → J'} {k : Type} [Field k] [CharZero k] {ζ s : kˣ}
    {x y : k} (hx : IsColouredInvariant D ζ s (fun _ => WeylModule D ζ l) β colour x)
    (hy : IsColouredInvariant D ζ s (fun _ => WeylModule D ζ l) γ colour' y) : x = y := by
  simpa [he] using hx.eq_zpow_mul_of_markovEquivalent hD hM hy

end Canon.LusztigSpecialisation

end
