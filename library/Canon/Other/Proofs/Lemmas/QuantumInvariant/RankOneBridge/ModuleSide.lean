import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.GrowthBridge
import Canon.Other.Proofs.Lemmas.QuantumGroup.GenericSpecialisation
import Canon.Other.Proofs.Lemmas.QuantumGroup.NaturalRMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylPivotTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Universal
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylCharacterTypeA
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredModule
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RankOneBridge.LetterMatrix
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Weyl.Product

/-!
# Coloured invariants of `sl₂` as traces of letters

At every `ζ = s²` the R-matrix of a product of Weyl modules of `sl₂` is, in the bases of divided
lowerings from the highest weights, the matrix of a positive letter at `A = s`. So the coloured
number of a closed braid is the trace of the product of the matrices of its letters against the
pivotal weights.

## Main results

* `Canon.RankOneBridge.isColouredInvariant_wordTrace`
-/

noncomputable section

open Finset Module TensorProduct

namespace Canon.RankOneBridge

open CartanDatum (typeA)
open LusztigSpecialisation (WeylModule weylVector weightSpace ofForm)

variable {k : Type*} [Field k] [CharZero k] {J : Type*} [Fintype J] (g : J → ℕ)

/-- The product of the Weyl modules of the colours. -/
abbrev ColourSum (ζ : kˣ) : Type _ := ∀ j : J, WeylModule (typeA 1) ζ fun _ => g j

/-- The basis of divided lowerings from the highest weights of the product of the colours. -/
def colourBasis (ζ : kˣ) : Basis (Label g) k (ColourSum g ζ) :=
  Pi.basis fun j => Basis.mk
    (LusztigSpecialisation.linearIndependent_dividedF_smul_weylVector (D := typeA 1) (ζ := ζ)
      (n := fun _ => g j) (0 : Fin 1))
    (LusztigSpecialisation.span_dividedF_smul_weylVector (D := typeA 1) (ζ := ζ)
      (n := fun _ => g j) (0 : Fin 1)).ge

variable {g} {ζ : kˣ} [DecidableEq J]

theorem colourBasis_apply (x : Label g) : colourBasis g ζ x = Pi.single x.1
    (ofForm (typeA 1) ζ (lusztigForm.dividedF (typeA 1) 0 x.2) •
      weylVector (typeA 1) ζ fun _ => g x.1) := by
  rw [colourBasis, Pi.basis_apply, Basis.mk_apply]

/-- The weight of a basis vector. -/
def labelWeight (x : Label g) : Fin 1 → ℤ := fun _ => (g x.1 : ℤ) - 2 * (x.2 : ℕ)

theorem colourBasis_mem_weightSpace (x : Label g) :
    colourBasis g ζ x ∈ weightSpace (typeA 1) ζ (ColourSum g ζ) (labelWeight x) := by
  rw [colourBasis_apply, LusztigSpecialisation.mem_weightSpace_pi]
  intro j
  rcases eq_or_ne j x.1 with rfl | hj
  · rw [Pi.single_eq_same]
    exact LusztigSpecialisation.dividedF_smul_mem_weightSpace (D := typeA 1) (0 : Fin 1)
      LusztigSpecialisation.weylVector_mem_weightSpace x.2
  · rw [Pi.single_eq_of_ne hj]
    exact zero_mem _

omit [DecidableEq J] in
/-- A vector of one weight is a combination of the basis vectors of that weight. -/
theorem repr_eq_zero_of_mem_weightSpace {μ : Fin 1 → ℤ} {v : ColourSum g ζ}
    (hv : v ∈ weightSpace (typeA 1) ζ (ColourSum g ζ) μ) {x : Label g} (hx : labelWeight x ≠ μ) :
    (colourBasis g ζ).repr v x = 0 := by
  classical
  set b := colourBasis g ζ
  set u := ∑ y ∈ univ.filter (fun y => labelWeight y = μ), b.repr v y • b y
  set u' := ∑ y ∈ univ.filter (fun y => ¬labelWeight y = μ), b.repr v y • b y
  have hsplit : u + u' = v := by rw [sum_filter_add_sum_filter_not, b.sum_repr]
  have hu : u' ∈ weightSpace (typeA 1) ζ (ColourSum g ζ) μ := by
    rw [show u' = v - u from eq_sub_of_add_eq' hsplit]
    refine sub_mem hv (sum_mem fun y hy => Submodule.smul_mem _ _ ?_)
    exact (mem_filter.1 hy).2 ▸ colourBasis_mem_weightSpace y
  have hu' : u' ∈ ⨆ (ν) (_ : ν ≠ μ), weightSpace (typeA 1) ζ (ColourSum g ζ) ν :=
    sum_mem fun y hy => Submodule.mem_iSup_of_mem (labelWeight y)
      (Submodule.mem_iSup_of_mem (mem_filter.1 hy).2
        (Submodule.smul_mem _ _ (colourBasis_mem_weightSpace y)))
  have h0 : u' = 0 := Submodule.disjoint_def.1
    (LusztigSpecialisation.iSupIndep_weightSpace (D := typeA 1) (ζ := ζ)
      (V := ColourSum g ζ) μ) u' hu hu'
  exact linearIndependent_iff'.1 b.linearIndependent _ _ h0 x (mem_filter.2 ⟨mem_univ _, hx⟩)

/-- The vector of the colour `j` after `r` lowerings, zero beyond the lowest weight. -/
def lowered (ζ : kˣ) (j : J) (r : ℕ) : ColourSum g ζ :=
  if h : r < g j + 1 then colourBasis g ζ ⟨j, r, h⟩ else 0

/-- `E^(m)` on a basis vector. -/
theorem dividedE_smul_colourBasis (m : ℕ) (x : Label g) :
    ofForm (typeA 1) ζ (lusztigForm.dividedE (typeA 1) 0 m) • colourBasis g ζ x =
      if m ≤ x.2 then qBinom ζ (g x.1 - x.2 + m) m • lowered ζ x.1 (x.2 - m) else 0 := by
  obtain ⟨j, a⟩ := x
  rw [colourBasis_apply, ← Pi.single_smul,
    LusztigSpecialisation.dividedE_dividedF_smul (n := (g j : ℤ)) (i := (0 : Fin 1))
      LusztigSpecialisation.weylVector_mem_weightSpace
      (fun r hr => LusztigSpecialisation.dividedE_smul_weylVector (0 : Fin 1) hr)]
  have hd : (typeA 1).d (0 : Fin 1) = 1 := rfl
  have ha := a.isLt
  simp only at ha ⊢
  split_ifs with h
  · rw [hd, pow_one,
      show (g j : ℤ) + m - ((a : ℕ) : ℤ) = ((g j - a + m : ℕ) : ℤ) by omega, qChoose_natCast,
      Pi.single_smul, lowered, dif_pos (by omega), colourBasis_apply]
  · exact Pi.single_zero j

/-- `F^(m)` on a basis vector. -/
theorem dividedF_smul_colourBasis (m : ℕ) (x : Label g) :
    ofForm (typeA 1) ζ (lusztigForm.dividedF (typeA 1) 0 m) • colourBasis g ζ x =
      qBinom ζ (x.2 + m) m • lowered ζ x.1 (x.2 + m) := by
  obtain ⟨j, a⟩ := x
  rw [colourBasis_apply, ← Pi.single_smul, ← mul_smul, ← map_mul,
    lusztigForm.dividedF_mul_dividedF, LusztigSpecialisation.ofForm_smul, map_qBinom, map_pow,
    lusztigForm.evalLaurent_map_laurentQ, smul_assoc]
  have hd : (typeA 1).d (0 : Fin 1) = 1 := rfl
  rw [hd, pow_one, add_comm m, Pi.single_smul]
  by_cases h : (a : ℕ) + m < g j + 1
  · rw [lowered, dif_pos h, colourBasis_apply]
  · rw [lowered, dif_neg h, LusztigSpecialisation.dividedF_smul_weylVector (0 : Fin 1)
      (show g j < a + m by omega)]
    simp

variable (g) (s : kˣ)

/-- The map of a letter on the product of the colours at `ζ`. -/
def letterMap (ζ : kˣ) (pos : Bool) : Module.End k (ColourSum g ζ ⊗[k] ColourSum g ζ) :=
  Matrix.toLin ((colourBasis g ζ).tensorProduct (colourBasis g ζ))
    ((colourBasis g ζ).tensorProduct (colourBasis g ζ)) (pairMatrix g s pos)

variable {g} {s}

/-- The R-matrix that a positive letter is the flip of is that of the quantum group. -/
theorem isRMatrixAction_letterMap (hs : s ^ 2 = ζ) :
    LusztigSpecialisation.IsRMatrixAction (typeA 1) ζ s [0] (ColourSum g ζ) (ColourSum g ζ)
      ((TensorProduct.comm k _ _).symm.toLinearMap ∘ₗ letterMap g s ζ true) := by
  have hT : LusztigSpecialisation.IsTypeOne (typeA 1) ζ (ColourSum g ζ) :=
    LusztigSpecialisation.isTypeOne_pi fun _ => LusztigSpecialisation.isTypeOne_weylModule _ _ _
  refine ⟨by rw [NaturalModule.weightDenominator_A1, hs], NaturalModule.isLongestWord_A1, hT, hT,
    fun μ ν v hv w hw => ?_⟩
  set b := colourBasis g ζ
  let e : (Fin [(0 : Fin 1)].length → ℕ) ≃ ℕ :=
    { toFun := fun m => m 0
      invFun := fun r _ => r
      left_inv := fun m => funext fun j =>
        congrArg m (Fin.ext (by have := j.isLt; simp at this ⊢))
      right_inv := fun r => rfl }
  let coeff : ℕ → k := fun r =>
    rankOneRCoeff ζ r * ((s ^ ((μ 0 + 2 * r) * (ν 0 - 2 * r)) : kˣ) : k)
  let G : ℕ → ColourSum g ζ → ColourSum g ζ → ColourSum g ζ ⊗[k] ColourSum g ζ := fun r v w =>
    coeff r • ((ofForm (typeA 1) ζ (lusztigForm.dividedE (typeA 1) 0 r) • v) ⊗ₜ[k]
      (ofForm (typeA 1) ζ (lusztigForm.dividedF (typeA 1) 0 r) • w))
  have hterm : ∀ m, LusztigSpecialisation.rMatrixTerm (typeA 1) ζ s [(0 : Fin 1)] _ _ m μ ν v w =
      G (e m) v w := fun m => by
    rw [LusztigSpecialisation.rMatrixTerm, NaturalModule.formMonomialE_eq,
      NaturalModule.formMonomialF_eq, NaturalModule.monomialWeight_A1,
      NaturalModule.symmetriserGcd_A1, NaturalModule.weightExponent_A1]
    simp only [G, coeff]
    congr 2
    · simp [LusztigSpecialisation.rMatrixCoefficient, rankOneRCoeff, CartanDatum.typeA, e]
    · simp [e]
  -- a bound on the exponents that act
  set B := (∑ j, g j) + 1
  have hB : ∀ (r : ℕ) v w, B ≤ r → G r v w = 0 := fun r v w hr => by
    have hE : ofForm (typeA 1) ζ (lusztigForm.dividedE (typeA 1) 0 r) • v = (0 : ColourSum g ζ) := by
      rw [← b.sum_repr v, smul_sum]
      refine sum_eq_zero fun x _ => ?_
      rw [smul_comm, dividedE_smul_colourBasis, if_neg, smul_zero]
      have h1 := x.2.isLt
      have h2 : g x.1 ≤ ∑ j, g j := single_le_sum (fun j _ => Nat.zero_le _) (mem_univ x.1)
      omega
    simp only [G, hE, TensorProduct.zero_tmul, smul_zero]
  have hsupp : (Function.support fun r => G r v w) ⊆ range B := fun r hr => by
    by_contra h
    exact hr (hB r v w (by simpa using h))
  refine ⟨((range B).finite_toSet.preimage e.injective.injOn).subset fun m hm => hsupp ?_, ?_⟩
  · simpa [Function.mem_support, hterm] using hm
  rw [finsum_congr hterm, finsum_comp_equiv e (f := fun r => G r v w),
    finsum_eq_sum_of_support_subset _ hsupp]
  have hlin : ∀ r, G r v w = ∑ x, ∑ y, (b.repr v x * b.repr w y) • G r (b x) (b y) := fun r => by
    simp only [G]
    conv_lhs => rw [← b.sum_repr v, ← b.sum_repr w]
    simp only [smul_sum, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [smul_comm _ (b.repr v x), smul_comm _ (b.repr w y), ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  simp only [hlin]
  rw [sum_comm]
  conv_lhs => rw [← b.sum_repr v, TensorProduct.sum_tmul, map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  conv_lhs => rw [← b.sum_repr w, TensorProduct.tmul_sum, map_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← smul_sum, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, map_smul]
  by_cases hx : labelWeight x = μ
  swap
  · rw [repr_eq_zero_of_mem_weightSpace hv hx, zero_mul, zero_smul, zero_smul]
  by_cases hy : labelWeight y = ν
  swap
  · rw [repr_eq_zero_of_mem_weightSpace hw hy, mul_zero, zero_smul, zero_smul]
  refine congrArg _ ?_
  subst hx hy
  -- the two sides on a pair of basis vectors
  rw [LinearMap.comp_apply, letterMap, ← Basis.tensorProduct_apply, Matrix.toLin_self, map_sum,
    Fintype.sum_prod_type, sum_comm]
  simp only [map_smul, Basis.tensorProduct_apply', LinearEquiv.coe_coe,
    TensorProduct.comm_symm_tmul]
  obtain ⟨jx, a⟩ := x
  obtain ⟨jy, c⟩ := y
  simp only [Fintype.sum_sigma, pairMatrix, Matrix.of_apply, if_true, colouredEntry]
  rw [sum_eq_single jx
    (fun j _ hj => sum_eq_zero fun _ _ => sum_eq_zero fun i _ => sum_eq_zero fun _ _ => by
      rw [if_neg (fun h => hj h.1), zero_smul]) (by simp),
    sum_congr rfl fun u _ => sum_eq_single jy
      (fun j _ hj => sum_eq_zero fun _ _ => by rw [if_neg (fun h => hj h.2), zero_smul])
      (by simp)]
  simp only [and_self, if_true, G, coeff, b, dividedE_smul_colourBasis, dividedF_smul_colourBasis]
  set F : ℕ → ColourSum g ζ ⊗[k] ColourSum g ζ := fun u =>
    ∑ l : Fin (g jy + 1), crossingEntry s true (g jx) (g jy) u l a c •
      (lowered ζ jx u ⊗ₜ[k] colourBasis g ζ ⟨jy, l⟩)
  have hF : ∀ u : Fin (g jx + 1), (∑ l : Fin (g jy + 1),
      crossingEntry s true (g jx) (g jy) u l a c •
        (colourBasis g ζ ⟨jx, u⟩ ⊗ₜ[k] colourBasis g ζ ⟨jy, l⟩)) = F u := fun u => by
    simp only [F, lowered, dif_pos u.isLt]
  rw [sum_congr rfl fun u _ => hF u, Fin.sum_univ_eq_sum_range]
  have ha := a.isLt
  rw [← sum_subset (s₁ := range ((a : ℕ) + 1)) (range_mono (by omega)) (fun u _ hu => ?_),
    ← sum_subset (s₁ := range ((a : ℕ) + 1)) (s₂ := range B) (range_mono (by
      have h2 : g jx ≤ ∑ j, g j := single_le_sum (fun j _ => Nat.zero_le _) (mem_univ jx)
      omega)) (fun r _ hr => ?_), ← sum_range_reflect F]
  · refine sum_congr rfl fun r hr => ?_
    have hr' : r ≤ a := mem_range_succ_iff.1 hr
    rw [if_pos hr', Nat.add_sub_cancel, TensorProduct.smul_tmul_smul, smul_smul]
    simp only [F]
    by_cases h : (c : ℕ) + r < g jy + 1
    · rw [sum_eq_single ⟨c + r, h⟩, lowered, lowered, dif_pos (by omega), dif_pos h]
      · congr 1
        rw [crossingEntry, if_pos (by simp only; omega), show (a : ℕ) - (a - r) = r by omega,
          show g jx - ((a : ℕ) - r) = g jx - a + r by omega]
        simp only [crossingCoeff, cartanExponent, if_true, labelWeight, hs]
        rw [Nat.cast_sub hr']
        push_cast
        ring_nf
      · intro l _ hl
        rw [crossingEntry, if_neg, zero_smul]
        exact fun e => hl (Fin.ext (show (l : ℕ) = c + r by omega))
      · simp
    · rw [show lowered ζ jy ((c : ℕ) + r) = (0 : ColourSum g ζ) from dif_neg h,
        TensorProduct.tmul_zero, smul_zero]
      refine sum_eq_zero fun l _ => ?_
      rw [crossingEntry, if_neg, zero_smul]
      have := l.isLt
      omega
  · rw [if_neg (by simpa using hr), TensorProduct.zero_tmul, smul_zero]
  · refine sum_eq_zero fun l _ => ?_
    rw [crossingEntry, if_neg, zero_smul]
    simp only [mem_range] at hu
    omega

theorem letterMap_mul_letterMap (ζ : kˣ) : letterMap g s ζ true * letterMap g s ζ false = 1 := by
  rw [letterMap, letterMap, Module.End.mul_eq_comp, ← Matrix.toLin_mul,
    pairMatrix_mul_pairMatrix, Matrix.toLin_one]
  rfl

theorem letterMap_mul_letterMap' (ζ : kˣ) : letterMap g s ζ false * letterMap g s ζ true = 1 := by
  rw [letterMap, letterMap, Module.End.mul_eq_comp, ← Matrix.toLin_mul,
    mul_eq_one_comm.1 (pairMatrix_mul_pairMatrix g s), Matrix.toLin_one]
  rfl

/-- The product of the colours is finite-dimensional. -/
instance finiteDimensional_colourSum : FiniteDimensional k (ColourSum g ζ) :=
  Module.Finite.of_basis (colourBasis g ζ)

/-- The pivot of a colour on a basis vector. -/
theorem colouredPivot_colourBasis (hs : s ^ 2 = ζ) (j : J) (x : Label g) :
    LusztigSpecialisation.colouredPivot (typeA 1) ζ
        (fun j => WeylModule (typeA 1) ζ fun _ => g j) j (colourBasis g ζ x) =
      (if x.1 = j then ((s ^ (2 * ((g x.1 : ℤ) - 2 * (x.2 : ℕ))) : kˣ) : k) else 0) •
        colourBasis g ζ x := by
  have h := LusztigSpecialisation.colouredPivot_apply (D := typeA 1) (ζ := ζ)
    (V := fun j => WeylModule (typeA 1) ζ fun _ => g j) j (colourBasis g ζ x)
  refine h.trans ?_
  have hm := LusztigSpecialisation.mem_weightSpace_pi.1
    (colourBasis_mem_weightSpace (g := g) (ζ := ζ) x) j
  have hd : (typeA 1).d (0 : Fin 1) = 1 := rfl
  have h2 : (typeA 1).twoRho = Finsupp.single 0 1 := by
    rw [CartanDatum.twoRho, CartanDatum.positiveRoots_A1, finsum_mem_singleton]
  have hK := LusztigSpecialisation.K_single_smul_of_mem hm (0 : Fin 1) 1
  rw [hd, pow_one, one_mul] at hK
  rw [LusztigSpecialisation.pivotalElement, h2, hK]
  split_ifs with hx
  · subst hx
    rw [colourBasis_apply, Pi.single_eq_same, Pi.single_smul, ← hs, zpow_mul]
    rfl
  · rw [colourBasis_apply, Pi.single_eq_of_ne (Ne.symm hx)]
    simp

open MelvinMorton in
/-- A letter on a tensor power has the matrix of the letter. -/
theorem toMatrix_pairMap_letterMap {n : ℕ} (a : Fin (n - 1) × Bool) :
    LinearMap.toMatrix (Basis.piTensorProduct fun _ => colourBasis g ζ)
        (Basis.piTensorProduct fun _ => colourBasis g ζ)
        (pairMap (letterMap g s ζ a.2) (EnhancedYangBaxterOperator.left_ne_right a.1)) =
      letterMatrix (colouredEntry g s) a := by
  ext u t
  rw [letterMap, toMatrix_pairMap_toLin, letterMatrix_colouredEntry]

/-- The letters as units of the endomorphisms of a tensor power. -/
def letterUnit (s ζ : kˣ) {n : ℕ} (i : Fin (n - 1)) :
    (Module.End k (⨂[k] _ : Fin n, ColourSum g ζ))ˣ :=
  Units.map (pairHom (EnhancedYangBaxterOperator.left_ne_right i))
    ⟨letterMap g s ζ true, letterMap g s ζ false, letterMap_mul_letterMap ζ,
      letterMap_mul_letterMap' ζ⟩

end Canon.RankOneBridge

namespace Canon.RankOneBridge

open CartanDatum (typeA)
open MelvinMorton (letterMatrix wordMatrix)

variable {k : Type*} [Field k] [CharZero k] {J : Type*} [Fintype J] [DecidableEq J] (g : J → ℕ)

/-- The positive letters satisfy the relations of the braid group. -/
theorem letterMatrix_relations {R : Type*} [CommRing R] (A : Rˣ) {n : ℕ} :
    (∀ i j : Fin (n - 1), (i : ℕ) + 2 ≤ j →
      letterMatrix (colouredEntry g A) (i, true) * letterMatrix (colouredEntry g A) (j, true) =
        letterMatrix (colouredEntry g A) (j, true) * letterMatrix (colouredEntry g A) (i, true)) ∧
    ∀ i j : Fin (n - 1), (i : ℕ) + 1 = j →
      letterMatrix (colouredEntry g A) (i, true) * letterMatrix (colouredEntry g A) (j, true) *
          letterMatrix (colouredEntry g A) (i, true) =
        letterMatrix (colouredEntry g A) (j, true) * letterMatrix (colouredEntry g A) (i, true) *
          letterMatrix (colouredEntry g A) (j, true) := by
  let q : (RatFunc ℚ)ˣ := qVar ^ 2
  let φ : LaurentPolynomial ℤ →+* RatFunc ℚ := LaurentPolynomial.eval₂ (Int.castRingHom _) qVar
  let T : (LaurentPolynomial ℤ)ˣ := (LaurentPolynomial.isUnit_T 1).unit
  let M : Fin (n - 1) → Matrix (Fin n → Label g) (Fin n → Label g) (LaurentPolynomial ℤ) :=
    fun i => letterMatrix (colouredEntry g T) (i, true)
  have hφT : Units.map φ.toMonoidHom T = qVar :=
    Units.ext (by simp [φ, T, IsUnit.unit_spec])
  obtain ⟨ρ, hρ⟩ := LusztigSpecialisation.IsRMatrixAction.exists_braidHom
    (Canon.evalLaurent_qVar_pow_injective two_pos) CartanDatum.TypeA.isFiniteType
    (LusztigSpecialisation.isFGenerated_weylProduct
      (Canon.evalLaurent_qVar_pow_injective two_pos))
    (isRMatrixAction_letterMap (g := g) (s := qVar) (ζ := q) rfl)
    ((TensorProduct.comm (RatFunc ℚ) _ _).symm.bijective.comp
      ((Module.End.isUnit_iff _).1 ⟨⟨_, _, letterMap_mul_letterMap q,
        letterMap_mul_letterMap' q⟩, rfl⟩)) n
  let B := Basis.piTensorProduct fun _ : Fin n => colourBasis g q
  have hM : ∀ i, LinearMap.toMatrix B B (ρ (BraidGroup.σ i)) = (M i).map φ := fun i => by
    rw [hρ, ← LinearMap.comp_assoc,
      show (TensorProduct.comm (RatFunc ℚ) _ _).toLinearMap ∘ₗ
        (TensorProduct.comm (RatFunc ℚ) (ColourSum g q) (ColourSum g q)).symm.toLinearMap =
          LinearMap.id from LinearEquiv.comp_symm _, LinearMap.id_comp,
      toMatrix_pairMap_letterMap (g := g) (s := qVar) (i, true)]
    ext u t
    simp only [M, Matrix.map_apply, letterMatrix, Matrix.of_apply, apply_ite φ, map_zero,
      map_colouredEntry, hφT]
  have hinj : Function.Injective φ := QHolonomicity.intLaurentToRatFunc_injective
  have hrel : ∀ {l l' : List (Fin (n - 1))},
      (l.map fun i => BraidGroup.σ i).prod = (l'.map fun i => BraidGroup.σ i).prod →
      (l.map M).prod = (l'.map M).prod := fun {l l'} h => by
    have key : ∀ l : List (Fin (n - 1)),
        LinearMap.toMatrix B B (ρ (l.map fun i => BraidGroup.σ i).prod) =
          ((l.map M).prod).map φ := fun l => by
      induction l with
      | nil => simp [Matrix.map_one]
      | cons i l ih =>
        rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, map_mul, Units.val_mul,
          Module.End.mul_eq_comp, LinearMap.toMatrix_comp B B B, hM, ih, Matrix.map_mul]
    refine Matrix.map_injective hinj ?_
    show ((l.map M).prod).map φ = ((l'.map M).prod).map φ
    rw [← key, ← key, h]
  let ψ : LaurentPolynomial ℤ →+* R := LaurentPolynomial.eval₂ (Int.castRingHom _) A
  have hψT : Units.map ψ.toMonoidHom T = A := Units.ext (by simp [ψ, T, IsUnit.unit_spec])
  have hA : ∀ i, letterMatrix (colouredEntry g A) (i, true) = (M i).map ψ := fun i => by
    ext u t
    simp only [M, Matrix.map_apply, letterMatrix, Matrix.of_apply, apply_ite ψ, map_zero,
      map_colouredEntry, hψT]
  refine ⟨fun i j h => ?_, fun i j h => ?_⟩ <;> simp only [hA, ← Matrix.map_mul]
  · have := hrel (l := [i, j]) (l' := [j, i]) (by simp [BraidGroup.σ_comm h])
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at this
    rw [this]
  · have := hrel (l := [i, j, i]) (l' := [j, i, j]) (by
      simpa [← mul_assoc] using BraidGroup.σ_braid h)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      ← mul_assoc] at this
    rw [this]

/-- The pivotal weights of the labels of the positions, zero off the colours of the positions. -/
def pivotWeight {R : Type*} [CommRing R] (A : Rˣ) {n : ℕ} (colour : Fin n → J)
    (t : Fin n → Label g) : R :=
  ∏ q, if (t q).1 = colour q then ((A ^ (2 * ((g (t q).1 : ℤ) - 2 * (t q).2)) : Rˣ) : R) else 0

/-- The trace of the letters of a word against the pivotal weights. -/
def wordTrace {R : Type*} [CommRing R] (A : Rˣ) {n : ℕ} (w : BraidWord n) (colour : Fin n → J) :
    R :=
  ∑ t, pivotWeight g A colour t * wordMatrix w (colouredEntry g A) t t

theorem map_wordTrace {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (A : Rˣ) {n : ℕ}
    (w : BraidWord n) (colour : Fin n → J) :
    φ (wordTrace g A w colour) = wordTrace g (Units.map φ.toMonoidHom A) w colour := by
  have hp : ∀ e : ℤ, φ ((A ^ e : Rˣ) : R) =
      (((Units.map φ.toMonoidHom A) ^ e : Sˣ) : S) := fun e => by rw [← map_zpow]; rfl
  have hl : ∀ a : Fin (n - 1) × Bool, φ.mapMatrix (letterMatrix (colouredEntry g A) a) =
      letterMatrix (colouredEntry g (Units.map φ.toMonoidHom A)) a := fun a => by
    ext u t
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, letterMatrix, Matrix.of_apply,
      apply_ite φ, map_zero, map_colouredEntry]
  have hw : φ.mapMatrix (wordMatrix w (colouredEntry g A)) =
      wordMatrix w (colouredEntry g (Units.map φ.toMonoidHom A)) := by
    rw [wordMatrix, wordMatrix, map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun a _ => hl a)
  rw [wordTrace, wordTrace, map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [map_mul, ← hw]
  congr 1
  simp only [pivotWeight, map_prod, apply_ite φ, map_zero, hp]

/-- The coloured number of a closed braid is the trace of its letters. -/
theorem isColouredInvariant_wordTrace {s ζ : kˣ} (hs : s ^ 2 = ζ) {n : ℕ} (w : BraidWord n)
    {colour : Fin n → J}
    (hcol : ∀ p, colour (BraidGroup.toPerm (BraidGroup.ofWord w) p) = colour p) :
    LusztigSpecialisation.IsColouredInvariant (typeA 1) ζ s
      (fun j => LusztigSpecialisation.WeylModule (typeA 1) ζ fun _ => g j)
      (BraidGroup.ofWord w) colour (wordTrace g s w colour) := by
  let B := Basis.piTensorProduct fun _ : Fin n => colourBasis g ζ
  obtain ⟨hcomm, hbraid⟩ := letterMatrix_relations g s (n := n)
  have hu : ∀ i, LinearMap.toMatrix B B (letterUnit (g := g) s ζ i : Module.End k _) =
      letterMatrix (colouredEntry g s) (i, true) := fun i =>
    toMatrix_pairMap_letterMap (g := g) (s := s) (ζ := ζ) (i, true)
  let ρ := BraidGroup.lift (G := (Module.End k (⨂[k] _ : Fin n, ColourSum g ζ))ˣ)
    (letterUnit (g := g) s ζ)
    (fun i j h => Units.ext ((LinearMap.toMatrix B B).injective (by
      simp only [Units.val_mul, Module.End.mul_eq_comp, LinearMap.toMatrix_comp B B B, hu,
        hcomm i j h])))
    (fun i j h => Units.ext ((LinearMap.toMatrix B B).injective (by
      simp only [Units.val_mul, Module.End.mul_eq_comp, LinearMap.toMatrix_comp B B B, hu,
        hbraid i j h])))
  refine .of_trace ⟨CartanDatum.TypeA.isFiniteType, Module.Finite.of_basis (colourBasis g ζ),
    fun _ => LusztigSpecialisation.isTypeOne_weylModule _ _ _, hcol, [0], _, ρ,
    isRMatrixAction_letterMap hs, fun i => ?_, ?_⟩
  · rw [BraidGroup.lift_σ, ← LinearMap.comp_assoc, LinearEquiv.comp_symm, LinearMap.id_comp]
    rfl
  have hword : ∀ v : BraidWord n, LinearMap.toMatrix B B
      (ρ (BraidGroup.ofWord v) : Module.End k _) = wordMatrix v (colouredEntry g s) := fun v => by
    induction v with
    | nil => simp [wordMatrix]
    | cons a v ih =>
      rw [BraidGroup.ofWord_cons, map_mul, Units.val_mul, Module.End.mul_eq_comp,
        LinearMap.toMatrix_comp B B B, wordMatrix, List.map_cons, List.prod_cons]
      congr 1
      obtain ⟨i, b⟩ := a
      cases b
      · simp only [cond_false, map_inv, ρ, BraidGroup.lift_σ]
        exact toMatrix_pairMap_letterMap (g := g) (s := s) (ζ := ζ) (i, false)
      · simp only [cond_true, ρ, BraidGroup.lift_σ]
        exact hu i
  have hpiv : ∀ u t, LinearMap.toMatrix B B
      (PiTensorProduct.map fun p => LusztigSpecialisation.colouredPivot (typeA 1) ζ
        (fun j => LusztigSpecialisation.WeylModule (typeA 1) ζ fun _ => g j) (colour p)) u t =
        if u = t then pivotWeight g s colour t else 0 := fun u t => by
    rw [LinearMap.toMatrix_apply, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod]
    simp only [colouredPivot_colourBasis hs, MultilinearMap.map_smul_univ, map_smul,
      Finsupp.smul_apply, ← Basis.piTensorProduct_apply, smul_eq_mul, pivotWeight]
    rw [show (Basis.piTensorProduct fun _ : Fin n => colourBasis g ζ) t = B t from rfl, B.repr_self,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero]
    exact if_congr eq_comm rfl rfl
  rw [LinearMap.trace_eq_matrix_trace k B, Module.End.mul_eq_comp, LinearMap.toMatrix_comp B B B,
    hword, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, hpiv, mul_ite, mul_zero, sum_ite_eq', mem_univ,
    if_true]
  exact sum_congr rfl fun t _ => mul_comm _ _

end Canon.RankOneBridge

end
