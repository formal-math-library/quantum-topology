import Canon.QuantumGroup.StandardVector
import Canon.QuantumGroup.LatticeTwistedShapovalov
import Canon.Lemmas.FurtherNotions.TensorBar.StandardVectorBar
import Canon.Lemmas.FurtherNotions.TensorBar.TwoFactors
import Canon.Lemmas.QuantumGroup.StandardVector
import Canon.Lemmas.QuantumGroup.StandardVectorWeight
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.TensorLatticeForm
import Canon.Lemmas.QuantumGroup.TorusRep
import Canon.Lemmas.QuantumGroup.TorusTensor
import Canon.Lemmas.Crystal.WeightLatticeSl2

/-!
# Tests for the standard vectors

The standard vector `QuantumGroup.IntegrableModule.standardVector W lam hlam s up` of
`V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` is the vector `QuantumGroup.IntegrableModule.Carrier.standardVector C n s up`
of the tensor product of the spaces of the modules, for `n m i = ⟨h_i, λ_m⟩`
(`lattice_standardVector_eq`).  The tests of the first sections are stated for every family
`lam` of exponents, with the operators `E_i`, `F_i` of the spaces; the last section states the
main ones for a weight lattice `W` and dominant weights `λ_m = lam m`, with the quantum group
with torus `P*` acting on the tensor product through the coproduct.

* The recursion of the source on the rightmost strand: without strands the vector is `1`; if
  the rightmost strand is red, the vector is the standard vector of the triple without this
  strand, tensored with the highest weight vector of the last factor; if the rightmost strand
  is black with label `j`, the vector is `F_j` applied to the standard vector of the triple
  without this strand; so the triple `s.addStrand j` of the homomorphism that adds a black
  strand on the right has the vector `F_j p_s`.
* Values: without black strands the vector is `v ⊗ ⋯ ⊗ v`; for one red strand it is
  `F_{i_n} ⋯ F_{i_1} v`; for two red strands and one black strand with label `j` it is
  `F_j v ⊗ v'` when the black strand stands between the red strands and `F_j (v ⊗ v')` when it
  stands on their right; for two red strands and two black strands with the same label `i` on
  their right it is `F_i² (v ⊗ v')`, expanded in pure tensors, where `K_i⁻¹` acts on
  `F_i v'`; for type `B₂` and one black strand with the label of the long simple root, where
  `q_i = q²`, it is `q⁻² • F v ⊗ v + v ⊗ F v`; a violated triple gives zero.
* The standard vectors lie in the integral form of the tensor product, and the standard vector
  of one red strand of weight `λ` with `⟨h_j, λ⟩ ≥ 1` and one black strand with label `j` on
  its right is not zero.
* Double Stendhal triples, where a black strand oriented upwards applies `E_j`: the recursion of
  the source on the rightmost strand with orientations (a red strand tensors with `v`, a black
  strand oriented upwards applies `E_j`, one oriented downwards applies `F_j`); the vector is
  zero if the leftmost black strand is oriented upwards; two black strands with the same label
  `j` on the right of all red strands, oriented downwards and upwards, give
  `E_j F_j (v ⊗ ⋯ ⊗ v) = [⟨h_j, λ₁ + ⋯ + λ_ℓ⟩] • v ⊗ ⋯ ⊗ v`, which is `(q + q⁻¹) • v ⊗ v` for
  `sl₂` and `V(1) ⊗ V(1)`; the orientation matters; the vectors are integral.
* The commutator relation of the source for the two rightmost black strands, when they stand on
  the right of all red strands: a strand with label `j` oriented downwards followed by a strand
  with label `i` oriented upwards gives `E_i F_j p`, which is `F_j E_i p` for `i ≠ j` and
  `F_j E_j p + [⟨h_j, μ⟩]_{q_j} p` for `i = j`, where `p` is the standard vector without the two
  strands and `μ` is its weight.
* For a weight lattice `W` and dominant weights `λ_m`: without black strands the vector is
  `v ⊗ ⋯ ⊗ v`, of norm `1` for the Shapovalov form
  `QuantumGroup.IntegrableModule.twistedShapovalov` of the tensor product; the recursion on the
  rightmost strand (a red strand tensors with `v`, a black strand with label `j` applies
  `Δ^(ℓ)(F_j)`, or `Δ^(ℓ)(E_j)` if it is oriented upwards); the values `F_j v ⊗ v'` and
  `q_j ^ (-⟨h_j, λ₂⟩) • F_j v ⊗ v' + v ⊗ F_j v'` for two red strands and one black strand between
  them or on their right; the vector of one red strand and one black strand with label `j` is not
  zero when `⟨h_j, λ⟩ ≥ 1`; a leftmost black strand oriented upwards gives zero;
  `E_j F_j (v ⊗ ⋯ ⊗ v) = [⟨h_j, λ₁ + ⋯ + λ_ℓ⟩]_j • v ⊗ ⋯ ⊗ v`; a violated triple gives zero; the
  vectors lie in the integral form; and the instances for `𝔰𝔩₂` with the weight lattice `ℤ`.
* For the bar-conjugate coproduct: the vectors are the images of the others under the tensor
  product of the bar involutions; the recursion on the rightmost strand; the value
  `q_j ^ ⟨h_j, λ₂⟩ • F_j v ⊗ v' + v ⊗ F_j v'` for two red strands and one black strand on their
  right, which is another vector than above; the value of `E_j F_j (v ⊗ ⋯ ⊗ v)`; the vectors lie
  in the integral form; and for `𝔰𝔩₂` the Gram matrix with the entries `1`, `q`, `q`, `1 + q²` for
  the Shapovalov form.
-/

namespace QuantumGroup.StandardVectorTest

open scoped TensorProduct

open QuantumGroup.IntegrableModule.RootForm
open QuantumGroup.IntegrableModule (opF)

variable {I : Type*} (C : CartanDatum I)

/-! ### The recursion of the source -/

/-- Value. Without strands the tensor product is the trivial module `ℚ(q)` and the standard
vector is `1`. -/
theorem standardVector_of_no_strand (lam : Fin 0 → I → ℕ)
    (s : KLR.StendhalTriple lam (0 : Multiset I)) :
    PiTensorProduct.isEmptyEquiv (Fin 0) (IntegrableModule.Carrier.standardVector C lam s) = 1 :=
  isEmptyEquiv_standardVector C lam s

/-- Property. If the rightmost strand of the triple `s` is red, then `p_s = p_{s'} ⊗ v`, where
`s'` is the triple without this red strand (same black strands, `κ` restricted to the other red
strands) and `v` is the highest weight vector of the last factor. -/
theorem standardVector_rightmost_red {l : ℕ} (lam : Fin (l + 1) → I → ℕ) {ν : Multiset I}
    (s : KLR.StendhalTriple lam ν)
    (s' : KLR.StendhalTriple (fun m => lam m.castSucc) ν) (hseq : s'.seq = s.seq)
    (hκ : ∀ m, s'.kappa m = s.kappa m.castSucc)
    (hlast : (s.kappa (Fin.last l)).val = Multiset.card ν) :
    IntegrableModule.Carrier.standardVector C lam s =
      PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
        (IntegrableModule.Carrier.standardVector C (fun m => lam m.castSucc) s') (vector C (lam
            (Fin.last l))) :=
  standardVector_of_last_red C lam s s' hseq hκ hlast

/-- Property. If the rightmost strand of the triple `t` is black with label `j`, then
`p_t = F_j p_s`, where `s` is the triple without this black strand: the labels of `t` are those
of `s` followed by `j`, and every red strand has the same number of black strands on its left
in `s` and in `t`. -/
theorem standardVector_rightmost_black {l : ℕ} (lam : Fin l → I → ℕ) {ν ν' : Multiset I}
    (s : KLR.StendhalTriple lam ν) (t : KLR.StendhalTriple lam ν') (j : I)
    (hcard : Multiset.card ν' = Multiset.card ν + 1)
    (hseq : ∀ a : Fin (Multiset.card ν), t.seq (Fin.cast hcard.symm a.castSucc) = s.seq a)
    (hlast : t.seq (Fin.cast hcard.symm (Fin.last _)) = j)
    (hκ : ∀ m, (t.kappa m).val = (s.kappa m).val) :
    IntegrableModule.Carrier.standardVector C lam t = IntegrableModule.Carrier.piTensorF C lam j
        (IntegrableModule.Carrier.standardVector C lam s) :=
  standardVector_of_last_black C lam s t j hcard hseq hlast hκ

/-- Property. Adding a black strand with label `j` on the right of all strands of the triple
`s`, which gives the triple `s.addStrand j` of the homomorphism `ν_j` between the tensor product
algebras, applies the operator `F_j` of the tensor product: `p_{s.addStrand j} = F_j p_s`. -/
theorem standardVector_add_black_strand {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}
    (s : KLR.StendhalTriple lam ν) (j : I) :
    IntegrableModule.Carrier.standardVector C lam (s.addStrand j) =
        IntegrableModule.Carrier.piTensorF C lam j (IntegrableModule.Carrier.standardVector C lam s)
        :=
  standardVector_addStrand C lam s j

/-! ### Values -/

/-- Value. Without black strands the standard vector is the tensor product of the highest
weight vectors. -/
theorem standardVector_of_no_black_strand {l : ℕ} (lam : Fin l → I → ℕ)
    (s : KLR.StendhalTriple lam (0 : Multiset I)) :
    IntegrableModule.Carrier.standardVector C lam s = PiTensorProduct.tprod (RatFunc ℚ) fun m =>
        vector C (lam m) :=
  standardVector_of_no_black C lam s

/-- Value. For one red strand on the left of all black strands, the standard vector is
`F_{i_n} ⋯ F_{i_1} v`: the operators of the black strands are applied from the leftmost strand
to the rightmost. -/
theorem standardVector_one_red (lam : Fin 1 → I → ℕ) {ν : Multiset I}
    (s : KLR.StendhalTriple lam ν) (h : (s.kappa 0).val = 0) :
    PiTensorProduct.subsingletonEquiv (0 : Fin 1) (IntegrableModule.Carrier.standardVector C lam s)
        =
      Fin.foldl (Multiset.card ν) (fun x a => opF C (lam 0) (s.seq a) x) (vector C (lam 0)) :=
  subsingletonEquiv_standardVector C lam s h

/-- Value. Two red strands and one black strand with label `j` between them: the standard
vector is `F_j v ⊗ v'`; the factor of the red strand on the right of the black strand is not
touched. -/
theorem standardVector_black_between (lam : Fin 2 → I → ℕ) (j : I)
    (s : KLR.StendhalTriple lam ({j} : Multiset I)) (h0 : (s.kappa 0).val = 0)
    (h1 : (s.kappa 1).val = 1) :
    IntegrableModule.Carrier.standardVector C lam s =
      PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 0
        (opF C (lam 0) j (vector C (lam 0)))) :=
  standardVector_singleton_between C lam j s h0 h1

/-- Value. Two red strands and one black strand with label `j` on their right: the standard
vector is `F_j (v ⊗ v') = q_j ^ (-⟨h_j, λ₂⟩) • F_j v ⊗ v' + v ⊗ F_j v'`. -/
theorem standardVector_black_right (lam : Fin 2 → I → ℕ) (j : I)
    (s : KLR.StendhalTriple lam ({j} : Multiset I)) (h0 : (s.kappa 0).val = 0)
    (h1 : (s.kappa 1).val = 0) :
    IntegrableModule.Carrier.standardVector C lam s =
      ((RatFunc.X : RatFunc ℚ) ^ (C.d j * lam 1 j))⁻¹ •
          PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 0
            (opF C (lam 0) j (vector C (lam 0)))) +
        PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 1
          (opF C (lam 1) j (vector C (lam 1)))) := by
  rw [standardVector_singleton_right C lam j s h0 h1, piTensorF_tprod_vector_two]

/-- Value. Two red strands and, on their right, two black strands with the same label `i`: the
standard vector `F_i² (v ⊗ v')` is `q_i ^ (-2 ⟨h_i, λ₂⟩) • F_i² v ⊗ v' +
q_i ^ (-⟨h_i, λ₂⟩) (1 + q_i²) • F_i v ⊗ F_i v' + v ⊗ F_i² v'`. The factor `1 + q_i²` shows
the action of `K_i⁻¹` on the vector `F_i v'` of weight `λ₂ - α_i`, by
`q_i ^ (-⟨h_i, λ₂⟩ + 2)`. -/
theorem standardVector_two_black_right (lam : Fin 2 → I → ℕ)
    (s : KLR.StendhalTriple lam (0 : Multiset I)) (i : I) :
    IntegrableModule.Carrier.standardVector C lam ((s.addStrand i).addStrand i) =
      (((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i))⁻¹ ^ 2) •
          PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 0
            ((opF C (lam 0) i ^ 2) (vector C (lam 0)))) +
        (((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i))⁻¹ *
            (1 + (RatFunc.X : RatFunc ℚ) ^ (2 * C.d i))) •
          PiTensorProduct.tprod (RatFunc ℚ)
            (Function.update (Function.update (fun m => vector C (lam m)) 0
              (opF C (lam 0) i (vector C (lam 0)))) 1 (opF C (lam 1) i (vector C (lam 1)))) +
        PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 1
          ((opF C (lam 1) i ^ 2) (vector C (lam 1)))) :=
  standardVector_addStrand_addStrand_two_self C lam s i

/-- Example. Type `B₂`, with symmetrizers `d = (1, 2)`: two red strands of the weight `λ` with
`⟨h₁, λ⟩ = ⟨h₂, λ⟩ = 1` and one black strand on their right with the label of the long simple
root, where `q_i = q²`: the standard vector is `q⁻² • F v ⊗ v + v ⊗ F v`. -/
theorem typeB2_standardVector_black_right
    (s : KLR.StendhalTriple (fun _ : Fin 2 => fun _ : Fin 2 => 1) (0 : Multiset (Fin 2))) :
    IntegrableModule.Carrier.standardVector CartanDatum.typeB2 (fun _ : Fin 2 => fun _ => 1)
        (s.addStrand 1) =
      ((RatFunc.X : RatFunc ℚ) ^ 2)⁻¹ •
          PiTensorProduct.tprod (RatFunc ℚ)
            (Function.update (fun _ : Fin 2 => vector CartanDatum.typeB2 fun _ => 1) 0
              (opF CartanDatum.typeB2 (fun _ => 1) 1 (vector CartanDatum.typeB2 fun _ => 1))) +
        PiTensorProduct.tprod (RatFunc ℚ)
          (Function.update (fun _ : Fin 2 => vector CartanDatum.typeB2 fun _ => 1) 1
            (opF CartanDatum.typeB2 (fun _ => 1) 1 (vector CartanDatum.typeB2 fun _ => 1))) := by
  have h := piTensorF_tprod_vector_two CartanDatum.typeB2 (fun _ : Fin 2 => fun _ => 1) 1
  have hd : CartanDatum.typeB2.d 1 = 2 := rfl
  rw [hd, mul_one] at h
  rw [standardVector_addStrand, standardVector_of_no_black, h]

/-- Non-example. The standard vector of a violated triple, one with a black strand on the left
of all red strands, is zero. -/
theorem standardVector_of_isViolated {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}
    (s : KLR.StendhalTriple lam ν) (h : s.IsViolated) : IntegrableModule.Carrier.standardVector C
        lam s = 0 :=
  standardVector_eq_zero_of_isViolated C lam s h

/-- Example. One red strand of weight `λ` with `⟨h_j, λ⟩ ≥ 1` and one black strand with label
`j` on its right: the standard vector `F_j v` is not zero. -/
theorem standardVector_ne_zero (lam : Fin 1 → I → ℕ) (j : I) (hj : 1 ≤ lam 0 j)
    (s : KLR.StendhalTriple lam ({j} : Multiset I)) (h0 : (s.kappa 0).val = 0) :
    IntegrableModule.Carrier.standardVector C lam s ≠ 0 :=
  standardVector_singleton_ne_zero C lam j hj s h0

/-- Property. The standard vectors lie in the integral form of the tensor product. -/
theorem standardVector_mem_integralForm {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}
    (s : KLR.StendhalTriple lam ν) : IntegrableModule.Carrier.standardVector C lam s ∈
        IntegrableModule.Carrier.piTensorIntegralForm C lam :=
  standardVector_mem_piTensorIntegralForm C lam s

/-! ### Double Stendhal triples: black strands oriented upwards -/

/-- Property. The recursion of the source for a double Stendhal triple whose rightmost strand is
red: `p_s = p_{s'} ⊗ v`, where `s'` is the triple without this red strand, with the same
orientations `up` of the black strands, and `v` is the highest weight vector of the last
factor. -/
theorem standardVector_rightmost_red_oriented {l : ℕ} (lam : Fin (l + 1) → I → ℕ)
    {ν : Multiset I} (s : KLR.StendhalTriple lam ν)
    (s' : KLR.StendhalTriple (fun m => lam m.castSucc) ν) (up : Fin (Multiset.card ν) → Bool)
    (hseq : s'.seq = s.seq) (hκ : ∀ m, s'.kappa m = s.kappa m.castSucc)
    (hlast : (s.kappa (Fin.last l)).val = Multiset.card ν) :
    IntegrableModule.Carrier.standardVector C lam s up =
      PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
        (IntegrableModule.Carrier.standardVector C (fun m => lam m.castSucc) s' up) (vector C (lam
            (Fin.last l))) :=
  standardVector_of_last_red_oriented C lam s s' up hseq hκ hlast

/-- Property. The recursion of the source for a double Stendhal triple whose rightmost strand is
black with label `j` and oriented upwards: `p_t = E_j p_s`, where `s` is the triple without
this black strand, with the same orientations `up` of the other black strands. -/
theorem standardVector_rightmost_black_up {l : ℕ} (lam : Fin l → I → ℕ) {ν ν' : Multiset I}
    (s : KLR.StendhalTriple lam ν) (t : KLR.StendhalTriple lam ν') (j : I)
    (up : Fin (Multiset.card ν) → Bool) (up' : Fin (Multiset.card ν') → Bool)
    (hcard : Multiset.card ν' = Multiset.card ν + 1)
    (hseq : ∀ a : Fin (Multiset.card ν), t.seq (Fin.cast hcard.symm a.castSucc) = s.seq a)
    (hlast : t.seq (Fin.cast hcard.symm (Fin.last _)) = j)
    (hκ : ∀ m, (t.kappa m).val = (s.kappa m).val)
    (hup : ∀ a : Fin (Multiset.card ν), up' (Fin.cast hcard.symm a.castSucc) = up a)
    (hlastup : up' (Fin.cast hcard.symm (Fin.last _)) = true) :
    IntegrableModule.Carrier.standardVector C lam t up' = IntegrableModule.Carrier.piTensorE C lam j
        (IntegrableModule.Carrier.standardVector C lam s up) := by
  rw [standardVector_of_last_black_oriented C lam s t j up up' hcard hseq hlast hκ hup,
    if_pos hlastup]

/-- Property. The same with the rightmost black strand oriented downwards, whatever the
orientations `up` of the other black strands: `p_t = F_j p_s`. -/
theorem standardVector_rightmost_black_down {l : ℕ} (lam : Fin l → I → ℕ) {ν ν' : Multiset I}
    (s : KLR.StendhalTriple lam ν) (t : KLR.StendhalTriple lam ν') (j : I)
    (up : Fin (Multiset.card ν) → Bool) (up' : Fin (Multiset.card ν') → Bool)
    (hcard : Multiset.card ν' = Multiset.card ν + 1)
    (hseq : ∀ a : Fin (Multiset.card ν), t.seq (Fin.cast hcard.symm a.castSucc) = s.seq a)
    (hlast : t.seq (Fin.cast hcard.symm (Fin.last _)) = j)
    (hκ : ∀ m, (t.kappa m).val = (s.kappa m).val)
    (hup : ∀ a : Fin (Multiset.card ν), up' (Fin.cast hcard.symm a.castSucc) = up a)
    (hlastdown : up' (Fin.cast hcard.symm (Fin.last _)) = false) :
    IntegrableModule.Carrier.standardVector C lam t up' = IntegrableModule.Carrier.piTensorF C lam j
        (IntegrableModule.Carrier.standardVector C lam s up) := by
  rw [standardVector_of_last_black_oriented C lam s t j up up' hcard hseq hlast hκ hup,
    hlastdown, if_neg Bool.false_ne_true]

/-- Value. If the leftmost black strand is oriented upwards, the standard vector is zero:
`E_j` kills the tensor product of the highest weight vectors. -/
theorem standardVector_of_first_up {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}
    (s : KLR.StendhalTriple lam ν) (up : Fin (Multiset.card ν) → Bool)
    (a : Fin (Multiset.card ν)) (ha : a.val = 0) (h : up a = true) :
    IntegrableModule.Carrier.standardVector C lam s up = 0 :=
  standardVector_eq_zero_of_first_up C lam s up a ha h

/-- Value. Two black strands with the same label `j` on the right of all red strands, the left
one oriented downwards and the right one upwards: the standard vector is
`E_j F_j (v ⊗ ⋯ ⊗ v) = [⟨h_j, λ₁ + ⋯ + λ_ℓ⟩]_{q_j} • v ⊗ ⋯ ⊗ v`. -/
theorem standardVector_down_up_right {l : ℕ} (lam : Fin l → I → ℕ)
    (s : KLR.StendhalTriple lam (0 : Multiset I)) (j : I) :
    IntegrableModule.Carrier.standardVector C lam ((s.addStrand j).addStrand j) (fun a => decide
        (a.val = 1)) =
      (((RatFunc.X : RatFunc ℚ) ^ C.d j - ((RatFunc.X : RatFunc ℚ) ^ C.d j)⁻¹)⁻¹ *
        ((RatFunc.X : RatFunc ℚ) ^ (C.d j * ∑ m, lam m j) -
          ((RatFunc.X : RatFunc ℚ) ^ (C.d j * ∑ m, lam m j))⁻¹)) •
        PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m) :=
  standardVector_addStrand_addStrand_down_up C lam s j

/-- Example. The quantum group of `sl₂`, two red strands of weight `1` and on their right two
black strands, the left one oriented downwards and the right one upwards: the standard vector
is `E F (v ⊗ v) = (q + q⁻¹) • v ⊗ v`. -/
theorem sl2_standardVector_down_up_right
    (s : KLR.StendhalTriple (fun _ : Fin 2 => fun _ : Fin 1 => 1) (0 : Multiset (Fin 1))) :
    IntegrableModule.Carrier.standardVector (CartanDatum.typeA 1) (fun _ : Fin 2 => fun _ => 1)
        ((s.addStrand 0).addStrand 0) (fun a => decide (a.val = 1)) =
      ((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) •
        PiTensorProduct.tprod (RatFunc ℚ)
          fun _ : Fin 2 => vector (CartanDatum.typeA 1) fun _ => 1 := by
  have h := standardVector_addStrand_addStrand_down_up (CartanDatum.typeA 1)
    (fun _ : Fin 2 => fun _ => 1) s 0
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rw [hd, one_mul, pow_one] at h
  rw [h]
  congr 1
  have h2 : (RatFunc.X : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ)⁻¹ ≠ 0 := by
    have := X_pow_sub_inv_ne_zero (k := 1) one_ne_zero
    rwa [pow_one] at this
  have h3 : (RatFunc.X : RatFunc ℚ) ^ 2 - ((RatFunc.X : RatFunc ℚ) ^ 2)⁻¹ =
      ((RatFunc.X : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ)⁻¹) *
        ((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) := by
    rw [← inv_pow]
    ring
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [h3, inv_mul_cancel_left₀ h2]

/-- Non-example. The orientation matters. One red strand of weight `λ` with `⟨h_j, λ⟩ ≥ 1` and
one black strand with label `j` on its right: if the black strand is oriented upwards the
vector `E_j v` is zero, and it differs from the vector `F_j v` of the strand oriented
downwards. -/
theorem standardVector_up_ne_down (lam : Fin 1 → I → ℕ) (j : I) (hj : 1 ≤ lam 0 j)
    (s : KLR.StendhalTriple lam ({j} : Multiset I)) (h0 : (s.kappa 0).val = 0) :
    IntegrableModule.Carrier.standardVector C lam s (fun _ => true) = 0 ∧
      IntegrableModule.Carrier.standardVector C lam s ≠ IntegrableModule.Carrier.standardVector C
          lam s (fun _ => true) := by
  have h1 : IntegrableModule.Carrier.standardVector C lam s (fun _ => true) = 0 :=
    standardVector_eq_zero_of_first_up C lam s _
      ⟨0, by rw [Multiset.card_singleton]; exact Nat.one_pos⟩ rfl rfl
  exact ⟨h1, fun h => standardVector_singleton_ne_zero C lam j hj s h0 (h.trans h1)⟩

/-- Property. The standard vectors of double Stendhal triples lie in the integral form of the
tensor product. -/
theorem standardVector_oriented_mem_integralForm {l : ℕ} (lam : Fin l → I → ℕ)
    {ν : Multiset I} (s : KLR.StendhalTriple lam ν) (up : Fin (Multiset.card ν) → Bool) :
    IntegrableModule.Carrier.standardVector C lam s up ∈
        IntegrableModule.Carrier.piTensorIntegralForm C lam :=
  standardVector_oriented_mem_piTensorIntegralForm C lam s up

/-- Property. The commutator relation of the source for different labels. On the right of all
strands, a black strand with label `j` oriented downwards followed by a black strand with label
`i ≠ j` oriented upwards gives the same standard vector as the two strands in the other order:
`E_i F_j p = F_j E_i p`, where `p` is the standard vector of the triple `s` with the orientations
`up` of its black strands. -/
theorem standardVector_up_past_down_of_ne {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}
    (s : KLR.StendhalTriple lam ν) {i j : I} (hij : j ≠ i) (up : ℕ → Bool) :
    IntegrableModule.Carrier.standardVector C lam ((s.addStrand j).addStrand i)
        (fun a => if a.val = Multiset.card ν then false
          else if a.val = Multiset.card ν + 1 then true else up a.val) =
      IntegrableModule.Carrier.standardVector C lam ((s.addStrand i).addStrand j)
        (fun a => if a.val = Multiset.card ν then true
          else if a.val = Multiset.card ν + 1 then false else up a.val) :=
  standardVector_addStrand_addStrand_up_down_of_ne C lam s hij up

/-- Property. The commutator relation of the source for equal labels. On the right of all
strands, a black strand with label `j` oriented downwards followed by one oriented upwards
gives the standard vector of the two strands in the other order plus the quantum integer
`[⟨h_j, μ⟩]_{q_j}` times `p`: `E_j F_j p = F_j E_j p + [⟨h_j, μ⟩]_{q_j} p`. Here `p` is the
standard vector of the triple `s` with the orientations `up`, and `μ` is its weight: the sum of
the `λ_m`, plus `α_{i_a}` for each black strand oriented upwards and minus `α_{i_a}` for each
black strand oriented downwards, so that `q_j ^ ⟨h_j, μ⟩` is `q` to the power
`d_j ⟨h_j, λ₁ + ⋯ + λ_ℓ⟩ ± j · i_a`. -/
theorem standardVector_up_past_down_self {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}
    (s : KLR.StendhalTriple lam ν) (j : I) (up : ℕ → Bool) :
    IntegrableModule.Carrier.standardVector C lam ((s.addStrand j).addStrand j)
        (fun a => if a.val = Multiset.card ν then false
          else if a.val = Multiset.card ν + 1 then true else up a.val) =
      IntegrableModule.Carrier.standardVector C lam ((s.addStrand j).addStrand j)
          (fun a => if a.val = Multiset.card ν then true
            else if a.val = Multiset.card ν + 1 then false else up a.val) +
        (((RatFunc.X : RatFunc ℚ) ^ C.d j - ((RatFunc.X : RatFunc ℚ) ^ C.d j)⁻¹)⁻¹ *
          ((RatFunc.X : RatFunc ℚ) ^ (((C.d j * ∑ m, lam m j : ℕ) : ℤ) +
              ∑ a : Fin (Multiset.card ν),
                (if up a.val then 1 else -1) * C.pairing j (s.seq a)) -
            ((RatFunc.X : RatFunc ℚ) ^ (((C.d j * ∑ m, lam m j : ℕ) : ℤ) +
              ∑ a : Fin (Multiset.card ν),
                (if up a.val then 1 else -1) * C.pairing j (s.seq a)))⁻¹)) •
          IntegrableModule.Carrier.standardVector C lam s (fun a => up a.val) :=
  standardVector_addStrand_addStrand_up_down_self C lam s j up

/-! ### The standard vectors of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` for a weight lattice -/

section Lattice

variable {C} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)

/-- Value. Without black strands the standard vector of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` is the tensor
product of the highest weight vectors. -/
theorem lattice_standardVector_of_no_black_strand {l : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m))
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) (0 : Multiset I)) :
    IntegrableModule.standardVector W lam hlam s =
      ⨂ₜ[RatFunc ℚ] m, IntegrableModule.vector W (lam m) (hlam m) :=
  IntegrableModule.RootForm.standardVector_of_no_black C
    (fun m => IntegrableModule.labels W (lam m)) s

/-- Value of the source. The standard vector without black strands has norm `1` for the
Shapovalov form of the tensor product: `⟨p_∅, p_∅⟩ = 1`. -/
theorem twistedShapovalov_standardVector_of_no_black_strand {l : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m))
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) (0 : Multiset I)) :
    IntegrableModule.twistedShapovalov W lam hlam (IntegrableModule.standardVector W lam hlam s)
      (IntegrableModule.standardVector W lam hlam s) = 1 := by
  rw [lattice_standardVector_of_no_black_strand]
  exact IntegrableModule.piTensorShapovalov_quasiR_tprod_vector W lam hlam

/-- Property. If the rightmost strand of the triple `s` is red, then `p_s = p_{s'} ⊗ v`, where
`s'` is the triple without this red strand and `v` is the highest weight vector of the last
factor `V(λ_ℓ)`. -/
theorem lattice_standardVector_rightmost_red {l : ℕ} (lam : Fin (l + 1) → P)
    (hlam : ∀ m, W.IsDominant (lam m)) {ν : Multiset I}
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ν)
    (s' : KLR.StendhalTriple (fun (m : Fin l) i => (W.coroot i (lam m.castSucc)).toNat) ν)
    (hseq : s'.seq = s.seq) (hκ : ∀ m, s'.kappa m = s.kappa m.castSucc)
    (hlast : (s.kappa (Fin.last l)).val = Multiset.card ν) :
    IntegrableModule.standardVector W lam hlam s =
      PiTensorProduct.snocTensor (fun m => IntegrableModule W (lam m) (hlam m))
        (IntegrableModule.standardVector W (fun m => lam m.castSucc) (fun m => hlam m.castSucc) s')
        (IntegrableModule.vector W (lam (Fin.last l)) (hlam (Fin.last l))) :=
  IntegrableModule.RootForm.standardVector_of_last_red C
    (fun m => IntegrableModule.labels W (lam m)) s s' hseq hκ hlast

/-- Property. If the rightmost strand of the triple `t` is black with label `j`, then
`p_t = F_j p_s`, where `s` is the triple without this black strand and `F_j` is the action of
the generator on the tensor product. -/
theorem lattice_standardVector_rightmost_black {l : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m)) {ν ν' : Multiset I}
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ν)
    (t : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ν') (j : I)
    (hcard : Multiset.card ν' = Multiset.card ν + 1)
    (hseq : ∀ a : Fin (Multiset.card ν), t.seq (Fin.cast hcard.symm a.castSucc) = s.seq a)
    (hlast : t.seq (Fin.cast hcard.symm (Fin.last _)) = j)
    (hκ : ∀ m, (t.kappa m).val = (s.kappa m).val) :
    IntegrableModule.standardVector W lam hlam t =
      IntegrableModule.piTensorF W lam hlam j (IntegrableModule.standardVector W lam hlam s) := by
  rw [IntegrableModule.piTensorF_eq]
  exact IntegrableModule.RootForm.standardVector_of_last_black C
    (fun m => IntegrableModule.labels W (lam m)) s t j hcard hseq hlast hκ

/-- Property. For a double Stendhal triple whose rightmost strand is black with label `j` and
oriented upwards, `p_t = E_j p_s`, where `s` is the triple without this black strand, with the
same orientations of the other black strands. -/
theorem lattice_standardVector_rightmost_black_up {l : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m)) {ν ν' : Multiset I}
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ν)
    (t : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ν') (j : I)
    (up : Fin (Multiset.card ν) → Bool) (up' : Fin (Multiset.card ν') → Bool)
    (hcard : Multiset.card ν' = Multiset.card ν + 1)
    (hseq : ∀ a : Fin (Multiset.card ν), t.seq (Fin.cast hcard.symm a.castSucc) = s.seq a)
    (hlast : t.seq (Fin.cast hcard.symm (Fin.last _)) = j)
    (hκ : ∀ m, (t.kappa m).val = (s.kappa m).val)
    (hup : ∀ a : Fin (Multiset.card ν), up' (Fin.cast hcard.symm a.castSucc) = up a)
    (hlastup : up' (Fin.cast hcard.symm (Fin.last _)) = true) :
    IntegrableModule.standardVector W lam hlam t up' =
      IntegrableModule.piTensorE W lam hlam j
        (IntegrableModule.standardVector W lam hlam s up) := by
  rw [IntegrableModule.piTensorE_eq]
  exact QuantumGroup.StandardVectorTest.standardVector_rightmost_black_up C
    (fun m => IntegrableModule.labels W (lam m)) s t j up up' hcard hseq hlast hκ hup hlastup

/-- Value. Two red strands and one black strand with label `j` between them: the standard
vector is `F_j v ⊗ v'`, with the generator `F_j` of the quantum group with torus `P*` acting on
`V(λ₁)`; the factor of the red strand on the right of the black strand is not touched. -/
theorem lattice_standardVector_black_between (lam : Fin 2 → P)
    (hlam : ∀ m, W.IsDominant (lam m)) (j : I)
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ({j} : Multiset I))
    (h0 : (s.kappa 0).val = 0) (h1 : (s.kappa 1).val = 1) :
    IntegrableModule.standardVector W lam hlam s =
      ⨂ₜ[RatFunc ℚ] m, Function.update (fun m => IntegrableModule.vector W (lam m) (hlam m)) 0
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum j •
          IntegrableModule.vector W (lam 0) (hlam 0)) m := by
  rw [IntegrableModule.uq_F_smul_eq_opF]
  exact IntegrableModule.RootForm.standardVector_singleton_between C
    (fun m => IntegrableModule.labels W (lam m)) j s h0 h1

/-- Value. Two red strands and one black strand with label `j` on their right: the standard
vector is `F_j (v ⊗ v') = q_j ^ (-⟨h_j, λ₂⟩) • F_j v ⊗ v' + v ⊗ F_j v'`. -/
theorem lattice_standardVector_black_right (lam : Fin 2 → P)
    (hlam : ∀ m, W.IsDominant (lam m)) (j : I)
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ({j} : Multiset I))
    (h0 : (s.kappa 0).val = 0) (h1 : (s.kappa 1).val = 0) :
    IntegrableModule.standardVector W lam hlam s =
      ((RatFunc.X : RatFunc ℚ) ^ (C.d j * (W.coroot j (lam 1)).toNat))⁻¹ •
          (⨂ₜ[RatFunc ℚ] m,
            Function.update (fun m => IntegrableModule.vector W (lam m) (hlam m)) 0
              (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
                W.torusDatum j • IntegrableModule.vector W (lam 0) (hlam 0)) m) +
        ⨂ₜ[RatFunc ℚ] m,
          Function.update (fun m => IntegrableModule.vector W (lam m) (hlam m)) 1
            (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              W.torusDatum j • IntegrableModule.vector W (lam 1) (hlam 1)) m := by
  rw [IntegrableModule.uq_F_smul_eq_opF, IntegrableModule.uq_F_smul_eq_opF]
  exact QuantumGroup.StandardVectorTest.standardVector_black_right C
    (fun m => IntegrableModule.labels W (lam m)) j s h0 h1

/-- Example. One red strand of weight `λ` with `⟨h_j, λ⟩ ≥ 1` and one black strand with label
`j` on its right: the standard vector `F_j v` is not zero. -/
theorem lattice_standardVector_ne_zero (lam : Fin 1 → P) (hlam : ∀ m, W.IsDominant (lam m))
    (j : I) (hj : 1 ≤ W.coroot j (lam 0))
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ({j} : Multiset I))
    (h0 : (s.kappa 0).val = 0) :
    IntegrableModule.standardVector W lam hlam s ≠ 0 :=
  standardVector_ne_zero C (fun m => IntegrableModule.labels W (lam m)) j
    (by
      show 1 ≤ (W.coroot j (lam 0)).toNat
      omega) s h0

/-- Value. If the leftmost black strand is oriented upwards, the standard vector is zero:
`E_j` kills the tensor product of the highest weight vectors. -/
theorem lattice_standardVector_of_first_up {l : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m)) {ν : Multiset I}
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ν)
    (up : Fin (Multiset.card ν) → Bool) (a : Fin (Multiset.card ν)) (ha : a.val = 0)
    (h : up a = true) :
    IntegrableModule.standardVector W lam hlam s up = 0 :=
  standardVector_of_first_up C (fun m => IntegrableModule.labels W (lam m)) s up a ha h

/-- Value. Two black strands with the same label `j` on the right of all red strands, the left
one oriented downwards and the right one upwards: the standard vector is
`E_j F_j (v ⊗ ⋯ ⊗ v) = [⟨h_j, λ₁ + ⋯ + λ_ℓ⟩]_{q_j} • v ⊗ ⋯ ⊗ v`. -/
theorem lattice_standardVector_down_up_right {l : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m))
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) (0 : Multiset I)) (j : I) :
    IntegrableModule.standardVector W lam hlam ((s.addStrand j).addStrand j)
        (fun a => decide (a.val = 1)) =
      (((RatFunc.X : RatFunc ℚ) ^ C.d j - ((RatFunc.X : RatFunc ℚ) ^ C.d j)⁻¹)⁻¹ *
        ((RatFunc.X : RatFunc ℚ) ^ (C.d j * ∑ m, (W.coroot j (lam m)).toNat) -
          ((RatFunc.X : RatFunc ℚ) ^ (C.d j * ∑ m, (W.coroot j (lam m)).toNat))⁻¹)) •
        ⨂ₜ[RatFunc ℚ] m, IntegrableModule.vector W (lam m) (hlam m) :=
  standardVector_down_up_right C (fun m => IntegrableModule.labels W (lam m)) s j

/-- Non-example. The standard vector of a violated triple, one with a black strand on the left
of all red strands, is zero. -/
theorem lattice_standardVector_of_isViolated {l : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m)) {ν : Multiset I}
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ν) (h : s.IsViolated) :
    IntegrableModule.standardVector W lam hlam s = 0 :=
  IntegrableModule.RootForm.standardVector_eq_zero_of_isViolated C
    (fun m => IntegrableModule.labels W (lam m)) s h

/-- Property. The standard vectors lie in the integral form of the tensor product. -/
theorem lattice_standardVector_mem_integralForm {l : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m)) {ν : Multiset I}
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ν) :
    IntegrableModule.standardVector W lam hlam s ∈
      IntegrableModule.piTensorIntegralForm W lam hlam :=
  IntegrableModule.RootForm.standardVector_mem_piTensorIntegralForm C
    (fun m => IntegrableModule.labels W (lam m)) s

/-- The standard vector depends on the weights only through the numbers `⟨h_i, λ_m⟩`: it is the
vector `IntegrableModule.Carrier.standardVector` of the spaces of the factors, to which the
tests above on `IntegrableModule.Carrier.standardVector C lam s up` apply. -/
theorem lattice_standardVector_eq {l : ℕ} (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m))
    {ν : Multiset I} (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ν)
    (up : Fin (Multiset.card ν) → Bool) :
    IntegrableModule.standardVector W lam hlam s up =
      IntegrableModule.Carrier.standardVector C (fun m i => (W.coroot i (lam m)).toNat) s up :=
  rfl

/-! ### The bar-conjugate coproduct -/

section Bar

open IntegrableModule FurtherNotions.TensorBar

/-- The standard vectors formed with the bar-conjugate coproduct are the images of those formed with
the coproduct under the tensor product of the bar involutions of the factors. -/
theorem lattice_standardVector_bar_eq {l : ℕ} (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m))
    {ν : Multiset I} (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ν)
    (up : Fin (Multiset.card ν) → Bool) :
    standardVector W lam hlam s up (bar := true) =
      tensorBar W lam hlam (standardVector W lam hlam s up) :=
  (piTensorBar_standardVector C (fun m => labels W (lam m)) s up).symm

/-- Without black strands the vector is `v ⊗ ⋯ ⊗ v` for the bar-conjugate coproduct too. -/
theorem lattice_standardVector_bar_of_no_black_strand {l : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m))
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) (0 : Multiset I)) :
    standardVector W lam hlam s (bar := true) = ⨂ₜ[RatFunc ℚ] m, vector W (lam m) (hlam m) :=
  standardVector_bar_of_no_black W lam hlam s

/-- The recursion of the source for the bar-conjugate coproduct, with a red rightmost strand:
`p_s = p_{s'} ⊗ v`. -/
theorem lattice_standardVector_bar_rightmost_red {l : ℕ} (lam : Fin (l + 1) → P)
    (hlam : ∀ m, W.IsDominant (lam m)) {ν : Multiset I}
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ν)
    (s' : KLR.StendhalTriple (fun (m : Fin l) i => (W.coroot i (lam m.castSucc)).toNat) ν)
    (up : Fin (Multiset.card ν) → Bool) (hseq : s'.seq = s.seq)
    (hκ : ∀ m, s'.kappa m = s.kappa m.castSucc)
    (hlast : (s.kappa (Fin.last l)).val = Multiset.card ν) :
    standardVector W lam hlam s up (bar := true) =
      PiTensorProduct.snocTensor (fun m => IntegrableModule W (lam m) (hlam m))
        (standardVector W (fun m => lam m.castSucc) (fun m => hlam m.castSucc) s' up (bar := true))
        (vector W (lam (Fin.last l)) (hlam (Fin.last l))) :=
  standardVector_bar_of_last_red W lam hlam s s' up hseq hκ hlast

/-- The recursion of the source for the bar-conjugate coproduct, with a black rightmost strand of
label `j` that is oriented downwards: `p_t = F_j p_s`, where `F_j` acts through
`F_j ⊗ K_j + 1 ⊗ F_j`. -/
theorem lattice_standardVector_bar_rightmost_black_down {l : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m)) {ν ν' : Multiset I}
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ν)
    (t : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ν') (j : I)
    (up : Fin (Multiset.card ν) → Bool) (up' : Fin (Multiset.card ν') → Bool)
    (hcard : Multiset.card ν' = Multiset.card ν + 1)
    (hseq : ∀ a : Fin (Multiset.card ν), t.seq (Fin.cast hcard.symm a.castSucc) = s.seq a)
    (hlast : t.seq (Fin.cast hcard.symm (Fin.last _)) = j)
    (hκ : ∀ m, (t.kappa m).val = (s.kappa m).val)
    (hup : ∀ a : Fin (Multiset.card ν), up' (Fin.cast hcard.symm a.castSucc) = up a)
    (hdown : up' (Fin.cast hcard.symm (Fin.last _)) = false) :
    standardVector W lam hlam t up' (bar := true) =
      actF W lam hlam j (standardVector W lam hlam s up (bar := true)) :=
  standardVector_bar_of_last_black W lam hlam s t j up up' hcard hseq hlast hκ hup hdown

/-- The recursion of the source for the bar-conjugate coproduct, with a black rightmost strand of
label `j` that is oriented upwards: `p_t = E_j p_s`, where `E_j` acts through
`E_j ⊗ 1 + K_j⁻¹ ⊗ E_j`. -/
theorem lattice_standardVector_bar_rightmost_black_up {l : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m)) {ν ν' : Multiset I}
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ν)
    (t : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ν') (j : I)
    (up : Fin (Multiset.card ν) → Bool) (up' : Fin (Multiset.card ν') → Bool)
    (hcard : Multiset.card ν' = Multiset.card ν + 1)
    (hseq : ∀ a : Fin (Multiset.card ν), t.seq (Fin.cast hcard.symm a.castSucc) = s.seq a)
    (hlast : t.seq (Fin.cast hcard.symm (Fin.last _)) = j)
    (hκ : ∀ m, (t.kappa m).val = (s.kappa m).val)
    (hup : ∀ a : Fin (Multiset.card ν), up' (Fin.cast hcard.symm a.castSucc) = up a)
    (hlastup : up' (Fin.cast hcard.symm (Fin.last _)) = true) :
    standardVector W lam hlam t up' (bar := true) =
      actE W lam hlam j (standardVector W lam hlam s up (bar := true)) :=
  standardVector_bar_of_last_black_up W lam hlam s t j up up' hcard hseq hlast hκ hup hlastup

/-- One red strand of weight `λ` with `⟨h_j, λ⟩ ≥ 1` and one black strand with label `j` on its
right: the vector is not zero for the bar-conjugate coproduct too. -/
theorem lattice_standardVector_bar_ne_zero (lam : Fin 1 → P) (hlam : ∀ m, W.IsDominant (lam m))
    (j : I) (hj : 1 ≤ W.coroot j (lam 0))
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ({j} : Multiset I))
    (h0 : (s.kappa 0).val = 0) :
    standardVector W lam hlam s (bar := true) ≠ 0 := by
  intro h
  rw [lattice_standardVector_bar_eq] at h
  refine lattice_standardVector_ne_zero W lam hlam j hj s h0 ?_
  have h' := congrArg (tensorBar W lam hlam) h
  rwa [tensorBar_tensorBar, map_zero] at h'

/-- Two red strands and one black strand with label `j` on their right: for the bar-conjugate
coproduct the vector is `q_j ^ ⟨h_j, λ₂⟩ • F_j v ⊗ v' + v ⊗ F_j v'`. -/
theorem lattice_standardVector_bar_black_right (lam : Fin 2 → P)
    (hlam : ∀ m, W.IsDominant (lam m)) (j : I)
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ({j} : Multiset I))
    (h0 : (s.kappa 0).val = 0) (h1 : (s.kappa 1).val = 0) :
    standardVector W lam hlam s (bar := true) =
      (RatFunc.X : RatFunc ℚ) ^ (C.d j * (W.coroot j (lam 1)).toNat) •
          (⨂ₜ[RatFunc ℚ] m, Function.update (fun m => vector W (lam m) (hlam m)) 0
            (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum j •
              vector W (lam 0) (hlam 0)) m) +
        ⨂ₜ[RatFunc ℚ] m, Function.update (fun m => vector W (lam m) (hlam m)) 1
          (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum j •
            vector W (lam 1) (hlam 1)) m :=
  standardVector_bar_singleton_right W lam hlam j s h0 h1

/-- Two red strands and one black strand with label `j` on their right, with `⟨h_j, λ₁⟩ ≥ 1` and
`⟨h_j, λ₂⟩ ≥ 1`: the two coproducts give different vectors. -/
theorem lattice_standardVector_bar_ne (lam : Fin 2 → P) (hlam : ∀ m, W.IsDominant (lam m)) (j : I)
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ({j} : Multiset I))
    (h0 : (s.kappa 0).val = 0) (h1 : (s.kappa 1).val = 0) (hl0 : 1 ≤ W.coroot j (lam 0))
    (hl1 : 1 ≤ W.coroot j (lam 1)) :
    standardVector W lam hlam s (bar := true) ≠ standardVector W lam hlam s :=
  standardVector_bar_ne W lam hlam j s h0 h1 hl0 hl1

/-- Two black strands with the same label `j` on the right of all red strands, the left one oriented
downwards and the right one upwards: for the bar-conjugate coproduct too the vector is
`E_j F_j (v ⊗ ⋯ ⊗ v) = [⟨h_j, λ₁ + ⋯ + λ_ℓ⟩]_{q_j} • v ⊗ ⋯ ⊗ v`. -/
theorem lattice_standardVector_bar_down_up_right {l : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m))
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) (0 : Multiset I)) (j : I) :
    standardVector W lam hlam ((s.addStrand j).addStrand j) (fun a => decide (a.val = 1))
        (bar := true) =
      (((RatFunc.X : RatFunc ℚ) ^ C.d j - ((RatFunc.X : RatFunc ℚ) ^ C.d j)⁻¹)⁻¹ *
        ((RatFunc.X : RatFunc ℚ) ^ (C.d j * ∑ m, (W.coroot j (lam m)).toNat) -
          ((RatFunc.X : RatFunc ℚ) ^ (C.d j * ∑ m, (W.coroot j (lam m)).toNat))⁻¹)) •
        ⨂ₜ[RatFunc ℚ] m, vector W (lam m) (hlam m) := by
  rw [lattice_standardVector_bar_eq, lattice_standardVector_down_up_right, map_smulₛₗ]
  congr 1
  · simp only [map_mul, map_inv₀, map_sub, map_pow, ratFuncBar_X, inv_pow, inv_inv]
    rw [← neg_sub, ← neg_sub (_ ^ (_ * _)), inv_neg, neg_mul_neg]
  · exact piTensorBar_tprod_vector C fun m => labels W (lam m)

/-- The standard vectors of the bar-conjugate coproduct lie in the integral form. -/
theorem lattice_standardVector_bar_mem_integralForm {l : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m)) {ν : Multiset I}
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ν) :
    standardVector W lam hlam s (bar := true) ∈ piTensorIntegralForm W lam hlam :=
  standardVector_bar_mem_piTensorIntegralForm W lam hlam s

end Bar

end Lattice

/-- The weight `1` of the weight lattice `ℤ` of `𝔰𝔩₂` is dominant. -/
theorem sl2_isDominant_one : WeightLattice.sl2.IsDominant (1 : ℤ) := fun _ => zero_le_one

/-- Example. For `𝔰𝔩₂` with its weight lattice `ℤ`, two red strands of weight `1` and one black
strand on their right: the standard vector is `F (v ⊗ v) = q⁻¹ • F v ⊗ v + v ⊗ F v`. -/
theorem lattice_sl2_standardVector_black_right
    (s : KLR.StendhalTriple
      (fun (_ : Fin 2) i => (WeightLattice.sl2.coroot i (1 : ℤ)).toNat) ({0} : Multiset (Fin 1)))
    (h0 : (s.kappa 0).val = 0) (h1 : (s.kappa 1).val = 0) :
    IntegrableModule.standardVector WeightLattice.sl2 (fun _ : Fin 2 => (1 : ℤ))
        (fun _ => sl2_isDominant_one) s =
      (RatFunc.X : RatFunc ℚ)⁻¹ •
          (⨂ₜ[RatFunc ℚ] m, Function.update
            (fun _ : Fin 2 => IntegrableModule.vector WeightLattice.sl2 1
              sl2_isDominant_one) 0
            (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
                WeightLattice.sl2.torusDatum 0 •
              IntegrableModule.vector WeightLattice.sl2 1 sl2_isDominant_one)
            m) +
        ⨂ₜ[RatFunc ℚ] m, Function.update
          (fun _ : Fin 2 => IntegrableModule.vector WeightLattice.sl2 1
            sl2_isDominant_one) 1
          (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              WeightLattice.sl2.torusDatum 0 •
            IntegrableModule.vector WeightLattice.sl2 1 sl2_isDominant_one)
          m := by
  have h := lattice_standardVector_black_right WeightLattice.sl2 (fun _ : Fin 2 => (1 : ℤ))
    (fun _ => sl2_isDominant_one) 0 s h0 h1
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  have hc : (WeightLattice.sl2.coroot 0 (1 : ℤ)).toNat = 1 := rfl
  rw [hd, hc, mul_one, pow_one] at h
  exact h

/-- Example. For `𝔰𝔩₂` with its weight lattice `ℤ`, two red strands of weight `1` and on their
right two black strands, the left one oriented downwards and the right one upwards: the standard
vector is `E F (v ⊗ v) = (q + q⁻¹) • v ⊗ v`. -/
theorem lattice_sl2_standardVector_down_up_right
    (s : KLR.StendhalTriple
      (fun (_ : Fin 2) i => (WeightLattice.sl2.coroot i (1 : ℤ)).toNat) (0 : Multiset (Fin 1))) :
    IntegrableModule.standardVector WeightLattice.sl2 (fun _ : Fin 2 => (1 : ℤ))
        (fun _ => sl2_isDominant_one) ((s.addStrand 0).addStrand 0)
        (fun a => decide (a.val = 1)) =
      ((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) •
        ⨂ₜ[RatFunc ℚ] _ : Fin 2, IntegrableModule.vector WeightLattice.sl2 1
          sl2_isDominant_one :=
  sl2_standardVector_down_up_right s

open IntegrableModule FurtherNotions.TensorBar in
/-- Example. For `𝔰𝔩₂` with its weight lattice `ℤ`, two red strands of weight `1` and one black
strand, between the red strands in `s` and on their right in `t`: for the bar-conjugate coproduct
the Gram matrix of `p_s` and `p_t` has the entries `1`, `q`, `q`, `1 + q²`. -/
theorem lattice_sl2_twistedShapovalov_standardVector_bar
    (s t : KLR.StendhalTriple
      (fun (_ : Fin 2) i => (WeightLattice.sl2.coroot i (1 : ℤ)).toNat) ({0} : Multiset (Fin 1)))
    (hs0 : (s.kappa 0).val = 0) (hs1 : (s.kappa 1).val = 1) (ht0 : (t.kappa 0).val = 0)
    (ht1 : (t.kappa 1).val = 0) :
    let B := twistedShapovalov WeightLattice.sl2 (fun _ : Fin 2 => (1 : ℤ))
      fun _ => sl2_isDominant_one
    let p := fun r => standardVector WeightLattice.sl2 (fun _ : Fin 2 => (1 : ℤ))
      (fun _ => sl2_isDominant_one) (ν := {0}) r (bar := true)
    B (p s) (p s) = 1 ∧ B (p s) (p t) = RatFunc.X ∧ B (p t) (p s) = RatFunc.X ∧
      B (p t) (p t) = 1 + RatFunc.X ^ 2 := by
  obtain ⟨a, ha⟩ : ∃ a : ⨂[RatFunc ℚ] _ : Fin 2,
      IntegrableModule WeightLattice.sl2 1 sl2_isDominant_one, a = _ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ⨂[RatFunc ℚ] _ : Fin 2,
      IntegrableModule WeightLattice.sl2 1 sl2_isDominant_one, b = _ := ⟨_, rfl⟩
  obtain ⟨haa, hab, hba, hbb⟩ : twistedShapovalov WeightLattice.sl2 _ _ a a = 1 ∧
      twistedShapovalov WeightLattice.sl2 _ _ a b = 0 ∧
      twistedShapovalov WeightLattice.sl2 _ _ b a = RatFunc.X - RatFunc.X⁻¹ ∧
      twistedShapovalov WeightLattice.sl2 _ _ b b = 1 := (two_sl2_twist sl2_isDominant_one ha hb).1
  have hs := standardVector_bar_singleton_between WeightLattice.sl2 (fun _ => (1 : ℤ))
    (fun _ => sl2_isDominant_one) 0 s hs0 hs1
  have ht := standardVector_bar_singleton_right WeightLattice.sl2 (fun _ => (1 : ℤ))
    (fun _ => sl2_isDominant_one) 0 t ht0 ht1
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  have hc : (WeightLattice.sl2.coroot 0 (1 : ℤ)).toNat = 1 := rfl
  rw [hd, hc, mul_one, pow_one, ← ha, ← hb] at ht
  rw [← ha] at hs
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  simp only [hs, ht, map_add, LinearMap.map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, haa,
    hab, hba, hbb, smul_eq_mul, RingHom.id_apply, ratFuncBar_X]
  refine ⟨trivial, ?_, ?_, ?_⟩ <;> field_simp <;> ring

end QuantumGroup.StandardVectorTest
