/-
Tests for Lusztig's braid substitution and the root vectors of a word.
-/
import Canon.QuantumGroup.RootVector
import Canon.Lemmas.QuantumGroup.BarField
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Canon.Lemmas.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.PBW.Braid
import Canon.Lemmas.QuantumGroup.PBW.BraidCompat
import Canon.Lemmas.QuantumGroup.RMatrix.LongestBraid
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.RootVectorMap
import Canon.Lemmas.QuantumGroup.RootVectorSample
import Canon.Lemmas.QuantumGroup.Sl3VectorSample
import Canon.Lemmas.QuantumGroup.UhRelations
import Canon.Lemmas.QuantumGroup.SimpleRootVector.Uh
import Canon.Lemmas.QuantumGroup.UhBraid.Inverse
import Canon.Lemmas.QuantumGroup.UhBraid.InverseParameter
import Canon.Lemmas.QuantumGroup.UhBraid.Transfer
import Canon.Lemmas.QuantumGroup.UhIntegral.RootVector
import Canon.Lemmas.QuantumGroup.UhRootVector
import Canon.Lemmas.QuantumGroup.UhRootVectorTheta
import Canon.Lemmas.QuantumGroup.UhRootVectorTriple
import Canon.Lemmas.QuantumGroup.UhSl3Rep
import Canon.QuantumGroup.RootLattice
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.RootSystem.ReducedWord
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Tests for the braid substitution and root vectors

* values of `braidSubst` on the four kinds of symbols, for Cartan integers `0` and `-1`;
* the recursion of the root vectors along a word, and their first values;
* for algebra endomorphisms `T_i` of any algebra with the values of Lusztig's operators on four
  families, as the automorphisms `T_i` of a quantized enveloping algebra have on its generators,
  the root vectors are `T_(w_0) ⋯ T_(w_(r-1))` applied to `e_(w_r)` and to `f_(w_r)`
  (`rootVector_eq_foldr`);
* numerical values at sample rational matrices without relations, for the Cartan data of
  types `A₂`, `B₂`, `G₂`: these see every sign, power of `v`, order of factors and exponent;
* root vectors in the vector representation of `U_q(𝔰𝔩₃)` and in the four-dimensional
  representation of type `B₂`: the root vector of a simple root is the generator, and the root
  vectors of the other roots are the expected matrix units, up to the scalar fixed by the word;
* degrees: in an algebra graded by the root lattice whose generators have the degrees of
  `E_j`, `F_j`, `K_j`, the root vectors at position `r` of any word are homogeneous of degrees
  `γ_r` and `-γ_r`, the root of that position (`rootVectorE_mem_graded`,
  `rootVectorF_mem_graded`); this holds in `U_q(𝔤)` for its grading by the root lattice
  (`rootVectorE_mem_gradedPart`, `rootVectorF_mem_gradedPart`);
* the root vectors of `U_q(𝔤)`: the first values (`E_(w_0)`, the `q`-commutator for
  `a i j = -1`, the three-term sums with divided squares for `a i j = -2`,
  `T_i (E_i) = -F_i K_i`, `T_i (F_i) = -K_i⁻¹ E_i`, `T_i (T_i (E_i))`, and the generators
  `E_j`, `F_j` at the third position of a word `i, j, i` with `a i j = a j i = -1`, whose root
  is the simple root `α_j`), their
  degrees, their images under algebra maps, their values in the vector representation of
  `U_q(𝔰𝔩₃)`, and the equality with the composites of the automorphisms `T_i` of `U_q(𝔤)`
  with the source's values on the generators, which exist in finite type
  (`uq_rootVector_eq_foldr_of_isBraidFamily`, `exists_isBraidFamily_uq_rootVector_eq_foldr`);
  for a reduced word they are nonzero elements of `U⁺` and of `U⁻`, and for the word `i, i`,
  which is not reduced, the root vector `E_γ` at the second position is not in `U⁺`
  (`uq_posRootVector_mem_posPart`, `uq_negRootVector_mem_negPart`,
  `uq_posRootVector_self_notMem_posPart`), and a root vector whose root is a simple root is a
  nonzero multiple of the generator (`uq_rootVector_eq_smul_of_wordRoot_eq_single`), the
  generator itself over `ℚ(v)` (`uq_rootVector_eq_of_wordRoot_eq_single_ratFunc`);
* the root vectors of `U_h(𝔤)`: the first values (the generator for `a i j = 0`, the
  `v`-commutator for `a i j = -1`, the three-term sums for `a i j = -2`, the words `i, i` and
  `i, i, i`), the generators `E_j`, `F_j` at the last position of the word `[i, j, i]` for
  `a i j = a j i = -1`, their images under algebra maps, their independence of the letters
  after the position, their weights under the Cartan generators for every word
  (`uh_posRootVector_weight`, `uh_negRootVector_weight`), their dependence on the word in type
  `A₂`, and the equality with the iterated images under algebra endomorphisms with Lusztig's
  values (`uh_rootVector_eq_foldr_of_isUhBraidFamily`);
* the root vectors of `U_h(𝔤)` for the inverse parameter, those of the universal R-matrix: the
  first values, where `v_i` and `K_i⁻¹` stand in the places of `v_i⁻¹` and `K_i`, a value in the
  vector representation of `U_h(𝔰𝔩₃)`, the generator at the last position of the word
  `[i, j, i]`, their images under algebra maps, their weights under the Cartan generators, and
  the link: the isomorphism of `U_h(𝔤)` at `t` with `U_h(𝔤)` at `-t` that fixes `E_i`, `F_i`,
  `H_i` carries them to the root vectors of the algebra at `-t`;
* relations in `U_h(𝔤)`: the value of the second root vectors for `a i j = -3`, the quantum
  Serre relation as the rule `E_i E_γ = v_i E_γ E_i` for `γ = α_i + α_j`, the commutators of
  these root vectors with the generators of the other sign, and the same for the inverse
  parameter, where `v_i⁻¹` and the inverse power of `K_i` appear; the weights of the root
  vectors written with the simple coroots of the reflections (`uh_H_mul_posRootVector_sub`,
  `uh_H_mul_negRootVector_sub`);
* further values of the root vectors `F_γ` of `U_q(𝔤)`: the word `i, i, i`, independence of the
  letters after the position, and the dependence on the reduced word in the vector
  representation of `U_q(𝔰𝔩₃)`;
* the reading of Lusztig's operators: with the further sign `(-1) ^ a i j` on `E_j` and `F_j`,
  a second normalisation of the `T_i` in the literature, the root vectors `E_β` and `F_β` of
  `U_h(𝔤)` for the inverse parameter change by one and the same sign, which is `-1` at the
  second position for `a i j = -1`, so that the tensors `E_β ^ n ⊗ F_β ^ n` in the terms of the
  universal R-matrix are the same (`uh_rootVectorInv_signed_pow_tmul_pow`);
* the positive and negative parts of `U_h(𝔤)`: over a field of characteristic zero, in finite
  type and for a reduced word, the root vectors `E_γ` are noncommutative polynomials in the
  generators `E_i` with coefficients in `k⟦h⟧`, and the root vectors `F_γ` in the generators
  `F_i`, also for the inverse parameter (`uh_posRootVector_mem_adjoin_E`,
  `uh_negRootVector_mem_adjoin_F`, `uh_posRootVectorInv_mem_adjoin_E`,
  `uh_negRootVectorInv_mem_adjoin_F`); for the word `[0, 0]` of type `A₂`, which is not
  reduced, the four root vectors at the second position are not in these subalgebras
  (`uh_posRootVector_self_notMem_adjoin_E` and its three companions);
* the braid automorphisms of `U_h(𝔤)`: over a field of characteristic zero and in finite type
  the automorphisms `T_i` of `U_h(𝔤)` with Lusztig's values on `E_j`, `F_j`, `K_j` and with
  `T_i (H_j) = H_j - a_ji H_i` exist, they are determined by these values, and the root vectors
  of every word are their iterated images of the generators
  (`exists_isUhBraidFamily_uh_rootVector_eq_foldr`, `isUhBraidFamily_unique`); the same for the
  inverse parameter, with the values of Lusztig's `T''_{i,-1}` in the letters of the algebra
  (`IsUhBraidFamilyInv`, `uh_rootVectorInv_eq_foldr_of_isUhBraidFamilyInv`,
  `exists_isUhBraidFamilyInv_uh_rootVectorInv_eq_foldr`);
* the root vectors of a simple root: for a reduced word in finite type, if the root of a
  position is a simple root `α_m`, the root vectors at that position are the generators `E_m`
  and `F_m`, also for the inverse parameter (`uh_rootVector_eq_of_wordRoot_eq_single`,
  `uh_rootVectorInv_eq_of_wordRoot_eq_single`), with the instance of the last position of the
  longest word `[0, 1, 0, 1]` of type `B₂` (`uh_rootVector_typeB2_0101_3`);
* the link between the root vectors of `U_q(𝔤)` and of `U_h(𝔤)`: over the field of fractions
  `L` of `k⟦h⟧`, at the image of `q = e^{t h}`, the algebra map `U_q(𝔤) → L ⊗ U_h(𝔤)` that
  sends the generators to the generators sends root vectors to root vectors, and `U_h(𝔤)`
  embeds in `L ⊗ U_h(𝔤)` (`exists_algHom_uq_rootVector_eq_tmul_uh_rootVector`);
* the divided powers in the root vectors of `U_h(𝔤)` never take their default: the quantum
  factorials at the powers of `e^{s h}` are units of `k⟦h⟧`, and the second root vector for
  `a i j = -2` is given without divided powers after multiplication by `[2]`
  (`uh_posRootVector_one_of_cartan_eq_neg_two_smul`).
-/

namespace QuantumGroup

namespace RootVectorSanity

section symbols

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k] (v : kˣ) (C : CartanDatum I)

/-- `T_i (E_i) = -F_i K_i` on symbols. -/
theorem braidSubst_symbolE_self (i : I) :
    braidSubst k v C i (FreeAlgebra.ι k (Sum.inl i)) =
      -(FreeAlgebra.ι k (Sum.inr (Sum.inl i)) *
        FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl i)))) := by
  simp [braidSubst]

/-- `T_i (F_i) = -K_i⁻¹ E_i` on symbols. -/
theorem braidSubst_symbolF_self (i : I) :
    braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inl i))) =
      -(FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr i))) * FreeAlgebra.ι k (Sum.inl i)) := by
  simp [braidSubst]

/-- `T_i (K_j) = K_j K_i^(-a i j)` on symbols: a nonpositive Cartan integer gives a power of the
symbol of `K_i`, a positive one a power of the symbol of `K_i⁻¹`. -/
theorem braidSubst_symbolK (i j : I) :
    braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j)))) =
      FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j))) *
        FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl i))) ^ (-C.cartan i j).toNat *
        FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr i))) ^ (C.cartan i j).toNat := by
  simp [braidSubst]

/-- `T_i (K_j⁻¹) = K_j⁻¹ K_i^(a i j)` on symbols. -/
theorem braidSubst_symbolKinv (i j : I) :
    braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j)))) =
      FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j))) *
        FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr i))) ^ (-C.cartan i j).toNat *
        FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl i))) ^ (C.cartan i j).toNat := by
  simp [braidSubst]

/-- `T_i (K_i) = K_i K_i⁻² `, the symbol form of `K_i⁻¹`. -/
theorem braidSubst_symbolK_self (i : I) :
    braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl i)))) =
      FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl i))) *
        FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr i))) ^ 2 := by
  simp [braidSubst, C.cartan_diag]

/-- `T_i (K_j) = K_j K_i` when `a i j = -1`. -/
theorem braidSubst_symbolK_of_cartan_eq_neg_one {i j : I} (h : C.cartan i j = -1) :
    braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j)))) =
      FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j))) *
        FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl i))) := by
  simp [braidSubst, h]

/-- `T_i (E_j) = E_j` when `a i j = 0`. -/
theorem braidSubst_symbolE_of_cartan_eq_zero {i j : I} (hij : j ≠ i) (h : C.cartan i j = 0) :
    braidSubst k v C i (FreeAlgebra.ι k (Sum.inl j)) = FreeAlgebra.ι k (Sum.inl j) := by
  simp [braidSubst, dividedPowerB, hij, h, qFactorial]

/-- `T_i (F_j) = F_j` when `a i j = 0`. -/
theorem braidSubst_symbolF_of_cartan_eq_zero {i j : I} (hij : j ≠ i) (h : C.cartan i j = 0) :
    braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inl j))) =
      FreeAlgebra.ι k (Sum.inr (Sum.inl j)) := by
  simp [braidSubst, dividedPowerB, hij, h, qFactorial]

/-- `T_i (E_j) = E_i E_j - v_i⁻¹ E_j E_i` when `a i j = -1`. -/
theorem braidSubst_symbolE_of_cartan_eq_neg_one {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -1) :
    braidSubst k v C i (FreeAlgebra.ι k (Sum.inl j)) =
      FreeAlgebra.ι k (Sum.inl i) * FreeAlgebra.ι k (Sum.inl j) -
        (((v ^ C.d i)⁻¹ : kˣ) : k) •
          (FreeAlgebra.ι k (Sum.inl j) * FreeAlgebra.ι k (Sum.inl i)) := by
  simp [braidSubst, dividedPowerB, hij, h, qFactorial, Finset.sum_range_succ, qInt, sub_eq_add_neg]

/-- `T_i (F_j) = F_j F_i - v_i F_i F_j` when `a i j = -1`. -/
theorem braidSubst_symbolF_of_cartan_eq_neg_one {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -1) :
    braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inl j))) =
      FreeAlgebra.ι k (Sum.inr (Sum.inl j)) * FreeAlgebra.ι k (Sum.inr (Sum.inl i)) -
        ((v ^ C.d i : kˣ) : k) •
          (FreeAlgebra.ι k (Sum.inr (Sum.inl i)) * FreeAlgebra.ι k (Sum.inr (Sum.inl j))) := by
  simp [braidSubst, dividedPowerB, hij, h, qFactorial, Finset.sum_range_succ, qInt, sub_eq_add_neg]

end symbols

section rootVectors

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]
  (v : kˣ) (C : CartanDatum I) (e f g ginv : I → B)

/-- At position `0` the root vector `E_γ` is the generator of the first letter. -/
theorem rootVectorE_zero (i : I) (w : List I) :
    rootVectorE v C e f g ginv (i :: w) ⟨0, Nat.succ_pos _⟩ = e i := by
  simp [rootVectorE]

/-- At position `0` the root vector `F_γ` is the generator of the first letter. -/
theorem rootVectorF_zero (i : I) (w : List I) :
    rootVectorF v C e f g ginv (i :: w) ⟨0, Nat.succ_pos _⟩ = f i := by
  simp [rootVectorF]

/-- Evaluating after a braid substitution is evaluating at the substituted elements. -/
theorem lift_braidSubst (i : I) (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) :
    FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv))) (braidSubst k v C i x) =
      FreeAlgebra.lift k (Sum.elim
        (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
          (braidSubst k v C i (FreeAlgebra.ι k (Sum.inl j))))
        (Sum.elim
          (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
            (braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inl j)))))
          (Sum.elim
            (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
              (braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j))))))
            (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
              (braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j))))))))) x := by
  rw [← AlgHom.comp_apply]
  congr 1
  apply FreeAlgebra.hom_ext
  funext s
  rcases s with j | j | j | j <;> simp

/-- The root vectors of the word `i :: w` at a position after the first letter are the root
vectors of `w` for the elements obtained from `e`, `f`, `g`, `ginv` by the substitution `T_i`. -/
theorem rootVectorE_cons (i : I) (w : List I) (r : ℕ) (hr : r < w.length) :
    rootVectorE v C e f g ginv (i :: w) ⟨r + 1, Nat.succ_lt_succ hr⟩ =
      rootVectorE v C
        (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
          (braidSubst k v C i (FreeAlgebra.ι k (Sum.inl j))))
        (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
          (braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inl j)))))
        (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
          (braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j))))))
        (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
          (braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j))))))
        w ⟨r, hr⟩ := by
  simp only [rootVectorE, List.take_succ_cons, List.foldr_cons, List.get_eq_getElem,
    List.getElem_cons_succ]
  exact lift_braidSubst v C e f g ginv i _

/-- The same recursion for the root vectors `F_γ`. -/
theorem rootVectorF_cons (i : I) (w : List I) (r : ℕ) (hr : r < w.length) :
    rootVectorF v C e f g ginv (i :: w) ⟨r + 1, Nat.succ_lt_succ hr⟩ =
      rootVectorF v C
        (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
          (braidSubst k v C i (FreeAlgebra.ι k (Sum.inl j))))
        (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
          (braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inl j)))))
        (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
          (braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j))))))
        (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
          (braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j))))))
        w ⟨r, hr⟩ := by
  simp only [rootVectorF, List.take_succ_cons, List.foldr_cons, List.get_eq_getElem,
    List.getElem_cons_succ]
  exact lift_braidSubst v C e f g ginv i _

/-- For a word beginning with `i`, `j` with `a i j = -1` the second root vector is
`T_i (E_j) = E_i E_j - v_i⁻¹ E_j E_i`. -/
theorem rootVectorE_one_of_cartan_eq_neg_one {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (w : List I) :
    rootVectorE v C e f g ginv (i :: j :: w) ⟨1, by simp⟩ =
      e i * e j - (((v ^ C.d i)⁻¹ : kˣ) : k) • (e j * e i) := by
  simp [rootVectorE, braidSubst, dividedPowerB, hij, h, qFactorial, Finset.sum_range_succ,
    qInt, sub_eq_add_neg]

/-- For a word beginning with `i`, `j` with `a i j = -1` the second root vector `F_γ` is
`T_i (F_j) = F_j F_i - v_i F_i F_j`. -/
theorem rootVectorF_one_of_cartan_eq_neg_one {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (w : List I) :
    rootVectorF v C e f g ginv (i :: j :: w) ⟨1, by simp⟩ =
      f j * f i - ((v ^ C.d i : kˣ) : k) • (f i * f j) := by
  simp [rootVectorF, braidSubst, dividedPowerB, hij, h, qFactorial, Finset.sum_range_succ,
    qInt, sub_eq_add_neg]

/-- For a word beginning with `i`, `j`, `i` with `a i j = a j i = -1` the third root vector is
`T_i (T_j (E_i)) = T_i (E_j) T_i (E_i) - v_j⁻¹ T_i (E_i) T_i (E_j)`. -/
theorem rootVectorE_two_of_cartan_eq_neg_one {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (h' : C.cartan j i = -1) (w : List I) :
    rootVectorE v C e f g ginv (i :: j :: i :: w) ⟨2, by simp⟩ =
      (e i * e j - (((v ^ C.d i)⁻¹ : kˣ) : k) • (e j * e i)) * -(f i * g i) -
        (((v ^ C.d j)⁻¹ : kˣ) : k) •
          (-(f i * g i) * (e i * e j - (((v ^ C.d i)⁻¹ : kˣ) : k) • (e j * e i))) := by
  have h1 := rootVectorE_cons v C e f g ginv i (j :: i :: w) 1 (by simp)
  rw [rootVectorE_one_of_cartan_eq_neg_one _ _ _ _ _ _ hij.symm h' w] at h1
  refine h1.trans ?_
  simp [braidSubst, dividedPowerB, hij, h, qFactorial, Finset.sum_range_succ, qInt,
    sub_eq_add_neg]

/-- For a word beginning with `i`, `j`, `i` with `a i j = a j i = -1` the third root vector
`F_γ` is `T_i (T_j (F_i)) = T_i (F_i) T_i (F_j) - v_j T_i (F_j) T_i (F_i)`. -/
theorem rootVectorF_two_of_cartan_eq_neg_one {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (h' : C.cartan j i = -1) (w : List I) :
    rootVectorF v C e f g ginv (i :: j :: i :: w) ⟨2, by simp⟩ =
      -(ginv i * e i) * (f j * f i - ((v ^ C.d i : kˣ) : k) • (f i * f j)) -
        ((v ^ C.d j : kˣ) : k) •
          ((f j * f i - ((v ^ C.d i : kˣ) : k) • (f i * f j)) * -(ginv i * e i)) := by
  have h1 := rootVectorF_cons v C e f g ginv i (j :: i :: w) 1 (by simp)
  rw [rootVectorF_one_of_cartan_eq_neg_one _ _ _ _ _ _ hij.symm h' w] at h1
  refine h1.trans ?_
  simp [braidSubst, dividedPowerB, hij, h, qFactorial, Finset.sum_range_succ, qInt,
    sub_eq_add_neg]

end rootVectors

section operators

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]
  (v : kˣ) (C : CartanDatum I) (e f g ginv : I → B)

/-- **The root vectors through braid operators.**  Let `T i` be algebra endomorphisms of `B` with
the values of Lusztig's operators on the four families, as the automorphisms `T_i` of a quantized
enveloping algebra have on its generators: `T_i (e_i) = -f_i g_i`, `T_i (f_i) = -ginv_i e_i`,
`T_i (e_j) = ∑_s (-1)^s v_i^(-s) e_i^(r-s) e_j e_i^(s)` and
`T_i (f_j) = ∑_s (-1)^s v_i^s f_i^(s) f_j f_i^(r-s)` for `j ≠ i`, with `r = -a i j`, and
`T_i (g_j) = g_j g_i^(-a i j)`, `T_i (ginv_j) = ginv_j g_i^(a i j)`.  Then the root vectors at
position `r` of any word `w` are the values `T_(w_0) (T_(w_1) (⋯ T_(w_(r-1)) (e_(w_r))))` and
`T_(w_0) (T_(w_1) (⋯ T_(w_(r-1)) (f_(w_r))))` of the sources. -/
theorem rootVector_eq_foldr (T : I → B →ₐ[k] B)
    (hE : ∀ i, T i (e i) = -(f i * g i)) (hF : ∀ i, T i (f i) = -(ginv i * e i))
    (hE' : ∀ i j, j ≠ i → T i (e j) = ∑ s ∈ Finset.range ((-C.cartan i j).toNat + 1),
      ((-1 : k) ^ s * (((v ^ C.d i) ^ (-(s : ℤ)) : kˣ) : k)) •
        (dividedPowerB (v ^ C.d i) (e i) ((-C.cartan i j).toNat - s) * e j *
          dividedPowerB (v ^ C.d i) (e i) s))
    (hF' : ∀ i j, j ≠ i → T i (f j) = ∑ s ∈ Finset.range ((-C.cartan i j).toNat + 1),
      ((-1 : k) ^ s * (((v ^ C.d i) ^ (s : ℤ) : kˣ) : k)) •
        (dividedPowerB (v ^ C.d i) (f i) s * f j *
          dividedPowerB (v ^ C.d i) (f i) ((-C.cartan i j).toNat - s)))
    (hK : ∀ i j, T i (g j) = g j * g i ^ (-C.cartan i j).toNat * ginv i ^ (C.cartan i j).toNat)
    (hK' : ∀ i j, T i (ginv j) =
      ginv j * ginv i ^ (-C.cartan i j).toNat * g i ^ (C.cartan i j).toNat)
    (w : List I) (r : Fin w.length) :
    rootVectorE v C e f g ginv w r = (w.take r).foldr (fun i x => T i x) (e (w.get r)) ∧
      rootVectorF v C e f g ginv w r = (w.take r).foldr (fun i x => T i x) (f (w.get r)) := by
  have key : ∀ i, (FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))).comp
      (braidSubst k v C i) =
      (T i).comp (FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))) := by
    intro i
    refine FreeAlgebra.hom_ext (funext fun s => ?_)
    rcases s with j | j | j | j
    · by_cases hj : j = i
      · subst hj
        simp [braidSubst, hE]
      · simp [braidSubst, hj, hE' i j hj, dividedPowerB]
    · by_cases hj : j = i
      · subst hj
        simp [braidSubst, hF]
      · simp [braidSubst, hj, hF' i j hj, dividedPowerB]
    · simp [braidSubst, hK]
    · simp [braidSubst, hK']
  have fold : ∀ (l : List I) (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)),
      FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
        (l.foldr (fun i x => braidSubst k v C i x) x) =
      l.foldr (fun i x => T i x)
        (FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv))) x) := by
    intro l x
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.foldr_cons, List.foldr_cons, ← ih]
      exact DFunLike.congr_fun (key i) _
  constructor
  · rw [rootVectorE, fold]
    simp
  · rw [rootVectorF, fold]
    simp

end operators

section numeric

open RootVectorSample

attribute [local simp] rootVectorE rootVectorF braidSubst dividedPowerB qFactorial qInt
  Finset.sum_range_succ Finset.prod_range_succ CartanDatum.typeA CartanDatum.ofSymm CartanMatrix.A
  CartanDatum.typeB2 CartanMatrix.B CartanDatum.typeG2 CartanMatrix.G₂ two matE matF matK matKinv
  pow_succ Matrix.smul_of Matrix.of_add_of

/-- The value of `T_0 (E_0)` for the Cartan datum `B₂` at `v = 2`, at the sample matrices. -/
theorem braidSubst_typeB2_0_E_0 :
    FreeAlgebra.lift ℚ (Sum.elim matE (Sum.elim matF (Sum.elim matK matKinv)))
      (braidSubst ℚ two CartanDatum.typeB2 0 (FreeAlgebra.ι ℚ (Sum.inl 0))) =
        !![-1, -1; -2, 0] := by
  simp

/-- The value of `T_0 (E_1)` for the Cartan datum `B₂` at `v = 2`, at the sample matrices. -/
theorem braidSubst_typeB2_0_E_1 :
    FreeAlgebra.lift ℚ (Sum.elim matE (Sum.elim matF (Sum.elim matK matKinv)))
      (braidSubst ℚ two CartanDatum.typeB2 0 (FreeAlgebra.ι ℚ (Sum.inl 1))) =
        !![3 / 5, -1; 0, -3 / 5] := by
  simp
  norm_num

/-- The value of `T_0 (F_0)` for the Cartan datum `B₂` at `v = 2`, at the sample matrices. -/
theorem braidSubst_typeB2_0_F_0 :
    FreeAlgebra.lift ℚ (Sum.elim matE (Sum.elim matF (Sum.elim matK matKinv)))
      (braidSubst ℚ two CartanDatum.typeB2 0 (FreeAlgebra.ι ℚ (Sum.inr (Sum.inl 0)))) =
        !![-1, -2; -1, -1] := by
  simp
  norm_num

/-- The value of `T_0 (F_1)` for the Cartan datum `B₂` at `v = 2`, at the sample matrices. -/
theorem braidSubst_typeB2_0_F_1 :
    FreeAlgebra.lift ℚ (Sum.elim matE (Sum.elim matF (Sum.elim matK matKinv)))
      (braidSubst ℚ two CartanDatum.typeB2 0 (FreeAlgebra.ι ℚ (Sum.inr (Sum.inl 1)))) =
        !![-4, 4; -4, 4] := by
  simp
  norm_num

/-- The value of `T_0 (K_0)` for the Cartan datum `B₂` at `v = 2`, at the sample matrices. -/
theorem braidSubst_typeB2_0_K_0 :
    FreeAlgebra.lift ℚ (Sum.elim matE (Sum.elim matF (Sum.elim matK matKinv)))
      (braidSubst ℚ two CartanDatum.typeB2 0 (FreeAlgebra.ι ℚ (Sum.inr (Sum.inr (Sum.inl 0))))) =
        !![4, 2; 3, 2] := by
  simp
  norm_num

/-- The value of `T_0 (K_1)` for the Cartan datum `B₂` at `v = 2`, at the sample matrices. -/
theorem braidSubst_typeB2_0_K_1 :
    FreeAlgebra.lift ℚ (Sum.elim matE (Sum.elim matF (Sum.elim matK matKinv)))
      (braidSubst ℚ two CartanDatum.typeB2 0 (FreeAlgebra.ι ℚ (Sum.inr (Sum.inr (Sum.inl 1))))) =
        !![13, 3; 3, 1] := by
  simp
  norm_num

/-- The value of `T_0 (K_0⁻¹)` for the Cartan datum `B₂` at `v = 2`, at the sample matrices. -/
theorem braidSubst_typeB2_0_Kinv_0 :
    FreeAlgebra.lift ℚ (Sum.elim matE (Sum.elim matF (Sum.elim matK matKinv)))
      (braidSubst ℚ two CartanDatum.typeB2 0 (FreeAlgebra.ι ℚ (Sum.inr (Sum.inr (Sum.inr 0))))) =
        !![7, 1; 4, 0] := by
  simp
  norm_num

/-- The value of `T_0 (K_1⁻¹)` for the Cartan datum `B₂` at `v = 2`, at the sample matrices. -/
theorem braidSubst_typeB2_0_Kinv_1 :
    FreeAlgebra.lift ℚ (Sum.elim matE (Sum.elim matF (Sum.elim matK matKinv)))
      (braidSubst ℚ two CartanDatum.typeB2 0 (FreeAlgebra.ι ℚ (Sum.inr (Sum.inr (Sum.inr 1))))) =
        !![1, 1; 4, 3] := by
  simp
  norm_num

/-- The value of `T_1 (E_0)` for the Cartan datum `B₂` at `v = 2`, at the sample matrices. -/
theorem braidSubst_typeB2_1_E_0 :
    FreeAlgebra.lift ℚ (Sum.elim matE (Sum.elim matF (Sum.elim matK matKinv)))
      (braidSubst ℚ two CartanDatum.typeB2 1 (FreeAlgebra.ι ℚ (Sum.inl 0))) =
        !![1 / 4, 3 / 4; 3 / 2, 11 / 4] := by
  simp
  norm_num

/-- The value of `T_1 (E_1)` for the Cartan datum `B₂` at `v = 2`, at the sample matrices. -/
theorem braidSubst_typeB2_1_E_1 :
    FreeAlgebra.lift ℚ (Sum.elim matE (Sum.elim matF (Sum.elim matK matKinv)))
      (braidSubst ℚ two CartanDatum.typeB2 1 (FreeAlgebra.ι ℚ (Sum.inl 1))) =
        !![-1, -5; 0, -3] := by
  simp
  norm_num

/-- The value of `T_1 (F_0)` for the Cartan datum `B₂` at `v = 2`, at the sample matrices. -/
theorem braidSubst_typeB2_1_F_0 :
    FreeAlgebra.lift ℚ (Sum.elim matE (Sum.elim matF (Sum.elim matK matKinv)))
      (braidSubst ℚ two CartanDatum.typeB2 1 (FreeAlgebra.ι ℚ (Sum.inr (Sum.inl 0)))) =
        !![-8, -1; -11, 2] := by
  simp
  norm_num

/-- The value of `T_1 (F_1)` for the Cartan datum `B₂` at `v = 2`, at the sample matrices. -/
theorem braidSubst_typeB2_1_F_1 :
    FreeAlgebra.lift ℚ (Sum.elim matE (Sum.elim matF (Sum.elim matK matKinv)))
      (braidSubst ℚ two CartanDatum.typeB2 1 (FreeAlgebra.ι ℚ (Sum.inr (Sum.inl 1)))) =
        !![-2, -1; -5, -2] := by
  simp
  norm_num

/-- The value of `T_1 (K_0)` for the Cartan datum `B₂` at `v = 2`, at the sample matrices. -/
theorem braidSubst_typeB2_1_K_0 :
    FreeAlgebra.lift ℚ (Sum.elim matE (Sum.elim matF (Sum.elim matK matKinv)))
      (braidSubst ℚ two CartanDatum.typeB2 1 (FreeAlgebra.ι ℚ (Sum.inr (Sum.inr (Sum.inl 0))))) =
        !![2, 6; 1, 4] := by
  simp
  norm_num

/-- The value of `T_1 (K_1)` for the Cartan datum `B₂` at `v = 2`, at the sample matrices. -/
theorem braidSubst_typeB2_1_K_1 :
    FreeAlgebra.lift ℚ (Sum.elim matE (Sum.elim matF (Sum.elim matK matKinv)))
      (braidSubst ℚ two CartanDatum.typeB2 1 (FreeAlgebra.ι ℚ (Sum.inr (Sum.inr (Sum.inl 1))))) =
        !![7, 17; 2, 5] := by
  simp
  norm_num

/-- The value of `T_1 (K_0⁻¹)` for the Cartan datum `B₂` at `v = 2`, at the sample matrices. -/
theorem braidSubst_typeB2_1_Kinv_0 :
    FreeAlgebra.lift ℚ (Sum.elim matE (Sum.elim matF (Sum.elim matK matKinv)))
      (braidSubst ℚ two CartanDatum.typeB2 1 (FreeAlgebra.ι ℚ (Sum.inr (Sum.inr (Sum.inr 0))))) =
        !![1, 3; 0, 1] := by
  simp
  norm_num

/-- The value of `T_1 (K_1⁻¹)` for the Cartan datum `B₂` at `v = 2`, at the sample matrices. -/
theorem braidSubst_typeB2_1_Kinv_1 :
    FreeAlgebra.lift ℚ (Sum.elim matE (Sum.elim matF (Sum.elim matK matKinv)))
      (braidSubst ℚ two CartanDatum.typeB2 1 (FreeAlgebra.ι ℚ (Sum.inr (Sum.inr (Sum.inr 1))))) =
        !![0, 1; 1, 8] := by
  simp
  norm_num

/-- The root vector `E_γ` at position `1` of the word `[0, 1]` for the Cartan datum `B₂` at
`v = 2`, at the sample matrices. -/
theorem rootVectorE_typeB2_01_1 :
    rootVectorE two (CartanDatum.typeB2) matE matF matK matKinv [0, 1] ⟨1, by decide⟩ =
      !![3 / 5, -1; 0, -3 / 5] := by
  simp
  norm_num

/-- The root vector `F_γ` at position `1` of the word `[0, 1]` for the Cartan datum `B₂` at
`v = 2`, at the sample matrices. -/
theorem rootVectorF_typeB2_01_1 :
    rootVectorF two (CartanDatum.typeB2) matE matF matK matKinv [0, 1] ⟨1, by decide⟩ =
      !![-4, 4; -4, 4] := by
  simp
  norm_num

/-- The root vector `E_γ` at position `1` of the word `[1, 0]` for the Cartan datum `B₂` at
`v = 2`, at the sample matrices. -/
theorem rootVectorE_typeB2_10_1 :
    rootVectorE two (CartanDatum.typeB2) matE matF matK matKinv [1, 0] ⟨1, by decide⟩ =
      !![1 / 4, 3 / 4; 3 / 2, 11 / 4] := by
  simp
  norm_num

/-- The root vector `F_γ` at position `1` of the word `[1, 0]` for the Cartan datum `B₂` at
`v = 2`, at the sample matrices. -/
theorem rootVectorF_typeB2_10_1 :
    rootVectorF two (CartanDatum.typeB2) matE matF matK matKinv [1, 0] ⟨1, by decide⟩ =
      !![-8, -1; -11, 2] := by
  simp
  norm_num

/-- The root vector `E_γ` at position `1` of the word `[0, 1]` for the Cartan datum `G₂` at
`v = 2`, at the sample matrices. -/
theorem rootVectorE_typeG2_01_1 :
    rootVectorE two (CartanDatum.typeG2) matE matF matK matKinv [0, 1] ⟨1, by decide⟩ =
      !![-37 / 210, -1 / 2; -1 / 15, -19 / 210] := by
  simp
  norm_num

/-- The root vector `F_γ` at position `1` of the word `[0, 1]` for the Cartan datum `G₂` at
`v = 2`, at the sample matrices. -/
theorem rootVectorF_typeG2_01_1 :
    rootVectorF two (CartanDatum.typeG2) matE matF matK matKinv [0, 1] ⟨1, by decide⟩ =
      !![352 / 105, -268 / 105; 76 / 21, -296 / 105] := by
  simp
  norm_num

/-- The root vector `E_γ` at position `1` of the word `[1, 0]` for the Cartan datum `G₂` at
`v = 2`, at the sample matrices. -/
theorem rootVectorE_typeG2_10_1 :
    rootVectorE two (CartanDatum.typeG2) matE matF matK matKinv [1, 0] ⟨1, by decide⟩ =
      !![5 / 8, 7 / 8; 7 / 4, 23 / 8] := by
  simp
  norm_num

/-- The root vector `F_γ` at position `1` of the word `[1, 0]` for the Cartan datum `G₂` at
`v = 2`, at the sample matrices. -/
theorem rootVectorF_typeG2_10_1 :
    rootVectorF two (CartanDatum.typeG2) matE matF matK matKinv [1, 0] ⟨1, by decide⟩ =
      !![-16, -5; -23, 2] := by
  simp
  norm_num

/-- The root vector `E_γ` at position `2` of the word `[0, 1, 0]` for the Cartan datum `A₂` at
`v = 2`, at the sample matrices. -/
theorem rootVectorE_typeA2_010_2 :
    rootVectorE two (CartanDatum.typeA 2) matE matF matK matKinv [0, 1, 0] ⟨2, by decide⟩ =
      !![-7 / 4, -5 / 2; 5 / 2, -1 / 2] := by
  simp
  norm_num

/-- The root vector `F_γ` at position `2` of the word `[0, 1, 0]` for the Cartan datum `A₂` at
`v = 2`, at the sample matrices. -/
theorem rootVectorF_typeA2_010_2 :
    rootVectorF two (CartanDatum.typeA 2) matE matF matK matKinv [0, 1, 0] ⟨2, by decide⟩ =
      !![-10, 11; -9, 5] := by
  simp
  norm_num

/-- The root vector `E_γ` at position `2` of the word `[0, 1, 0]` for the Cartan datum `B₂` at
`v = 2`, at the sample matrices. -/
theorem rootVectorE_typeB2_010_2 :
    rootVectorE two (CartanDatum.typeB2) matE matF matK matKinv [0, 1, 0] ⟨2, by decide⟩ =
      !![31 / 20, -1; 3 / 2, -1 / 2] := by
  simp
  norm_num

/-- The root vector `F_γ` at position `2` of the word `[0, 1, 0]` for the Cartan datum `B₂` at
`v = 2`, at the sample matrices. -/
theorem rootVectorF_typeB2_010_2 :
    rootVectorF two (CartanDatum.typeB2) matE matF matK matKinv [0, 1, 0] ⟨2, by decide⟩ =
      !![12, -28; 8, -24] := by
  simp
  norm_num

/-- The root vector `E_γ` at position `2` of the word `[1, 0, 1]` for the Cartan datum `B₂` at
`v = 2`, at the sample matrices. -/
theorem rootVectorE_typeB2_101_2 :
    rootVectorE two (CartanDatum.typeB2) matE matF matK matKinv [1, 0, 1] ⟨2, by decide⟩ =
      !![-3 / 16, -379 / 80; 177 / 20, 3 / 16] := by
  simp
  norm_num

/-- The root vector `F_γ` at position `2` of the word `[1, 0, 1]` for the Cartan datum `B₂` at
`v = 2`, at the sample matrices. -/
theorem rootVectorF_typeB2_101_2 :
    rootVectorF two (CartanDatum.typeB2) matE matF matK matKinv [1, 0, 1] ⟨2, by decide⟩ =
      !![908 / 5, -148; -188, -908 / 5] := by
  simp
  norm_num

/-- The root vector `E_γ` at position `3` of the word `[0, 1, 0, 1]` for the Cartan datum `A₂` at
`v = 2`, at the sample matrices. -/
theorem rootVectorE_typeA2_0101_3 :
    rootVectorE two (CartanDatum.typeA 2) matE matF matK matKinv [0, 1, 0, 1] ⟨3, by decide⟩ =
      !![65 / 8, -29 / 4; -113 / 8, -4] := by
  simp
  norm_num

/-- The root vector `F_γ` at position `3` of the word `[0, 1, 0, 1]` for the Cartan datum `A₂` at
`v = 2`, at the sample matrices. -/
theorem rootVectorF_typeA2_0101_3 :
    rootVectorF two (CartanDatum.typeA 2) matE matF matK matKinv [0, 1, 0, 1] ⟨3, by decide⟩ =
      !![333 / 2, -18; 134, -195 / 2] := by
  simp
  norm_num

end numeric

section representations

open RootVectorSample

attribute [local simp] rootVectorE rootVectorF braidSubst dividedPowerB qFactorial qInt
  Finset.sum_range_succ Finset.prod_range_succ CartanDatum.typeA CartanDatum.ofSymm CartanMatrix.A
  CartanDatum.typeB2 CartanMatrix.B two vecE vecF vecK vecKinv spinE spinF spinK spinKinv
  pow_succ Matrix.smul_of Matrix.of_add_of

/-- In the vector representation of `U_q(𝔰𝔩₃)` at `q = 2`, the root vector of the word
`[0, 1, 0]` at position `1` is the matrix unit that raises the third basis vector to the first:
the root vector of the root `α_0 + α_1`. -/
theorem rootVectorE_vec_010_1 :
    rootVectorE two (CartanDatum.typeA 2) vecE vecF vecK vecKinv [0, 1, 0] ⟨1, by decide⟩ =
      !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
  simp
  ext i
  fin_cases i <;> rfl

/-- In the vector representation of `U_q(𝔰𝔩₃)` at `q = 2`, the root vector of the word
`[0, 1, 0]` at position `2`, whose root is the simple root `α_1`, is the generator `E_1`. -/
theorem rootVectorE_vec_010_2 :
    rootVectorE two (CartanDatum.typeA 2) vecE vecF vecK vecKinv [0, 1, 0] ⟨2, by decide⟩ =
      vecE 1 := by
  simp
  ext i
  fin_cases i <;> rfl

/-- The root vector `F_γ` of the root `α_0 + α_1` in the vector representation. -/
theorem rootVectorF_vec_010_1 :
    rootVectorF two (CartanDatum.typeA 2) vecE vecF vecK vecKinv [0, 1, 0] ⟨1, by decide⟩ =
      !![0, 0, 0; 0, 0, 0; 1, 0, 0] := by
  simp
  ext i
  fin_cases i <;> rfl

/-- In the vector representation of `U_q(𝔰𝔩₃)` at `q = 2`, the root vector `F_γ` of the word
`[0, 1, 0]` at position `2` is the generator `F_1`. -/
theorem rootVectorF_vec_010_2 :
    rootVectorF two (CartanDatum.typeA 2) vecE vecF vecK vecKinv [0, 1, 0] ⟨2, by decide⟩ =
      vecF 1 := by
  simp
  ext i
  fin_cases i <;> rfl

/-- For the other reduced word `[1, 0, 1]` the root vector of `α_0 + α_1` is a different
multiple of the same matrix unit: root vectors depend on the reduced word. -/
theorem rootVectorE_vec_101_1 :
    rootVectorE two (CartanDatum.typeA 2) vecE vecF vecK vecKinv [1, 0, 1] ⟨1, by decide⟩ =
      !![0, 0, -1 / 2; 0, 0, 0; 0, 0, 0] := by
  simp
  norm_num
  ext i
  fin_cases i <;> rfl

/-- In the four-dimensional representation of type `B₂` at `q = 2`, the last root vector of the
reduced word `[1, 0, 1, 0]` of the longest element, whose root is the simple root `α_0`, is the
generator `E_0`. -/
theorem rootVectorE_spin_1010_3 :
    rootVectorE two CartanDatum.typeB2 spinE spinF spinK spinKinv [1, 0, 1, 0] ⟨3, by decide⟩ =
      spinE 0 := by
  simp
  norm_num
  ext i
  fin_cases i <;> rfl

/-- The same for the root vector `F_γ`. -/
theorem rootVectorF_spin_1010_3 :
    rootVectorF two CartanDatum.typeB2 spinE spinF spinK spinKinv [1, 0, 1, 0] ⟨3, by decide⟩ =
      spinF 0 := by
  simp
  norm_num
  ext i
  fin_cases i <;> rfl

/-- The root vectors of the two non-simple roots of type `B₂` along `[1, 0, 1, 0]`. -/
theorem rootVectorE_spin_1010_1 :
    rootVectorE two CartanDatum.typeB2 spinE spinF spinK spinKinv [1, 0, 1, 0] ⟨1, by decide⟩ =
      !![0, 0, -1 / 4, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0] := by
  simp
  norm_num
  ext i
  fin_cases i <;> rfl

theorem rootVectorE_spin_1010_2 :
    rootVectorE two CartanDatum.typeB2 spinE spinF spinK spinKinv [1, 0, 1, 0] ⟨2, by decide⟩ =
      !![0, 0, 0, -1 / 2; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  simp
  norm_num
  ext i
  fin_cases i <;> rfl

end representations

section degrees

variable {I : Type*} {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]
  (v : kˣ) (C : CartanDatum I) (𝒜 : (I →₀ ℤ) → Submodule k B) [SetLike.GradedMonoid 𝒜]
  (t : (I →₀ ℤ) →+ (I →₀ ℤ)) (e f g ginv : I → B)

/-- Divided powers of a homogeneous element are homogeneous. -/
theorem dividedPower_mem_graded {a : I →₀ ℤ} {x : B} (hx : x ∈ 𝒜 a) (n : ℕ) :
    dividedPowerB v x n ∈ 𝒜 (n • a) :=
  Submodule.smul_mem _ _ (SetLike.pow_mem_graded n hx)

/-- Evaluation of symbols commutes with divided powers. -/
theorem lift_dividedPower (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) (n : ℕ) :
    FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv))) (dividedPowerB v x n)
      = dividedPowerB v (FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv))) x) n := by
  simp [dividedPowerB]

/-- For `j ≠ i`, the image of the simple root `α_j` under `s_i`, followed by an additive map
`t`, is `r • t α_i + t α_j` with `r = -a i j`. -/
theorem map_rootLatticeReflection_single {i j : I} (hj : j ≠ i) :
    t (C.rootLatticeReflection i (Finsupp.single j 1))
      = (-C.cartan i j).toNat • t (Finsupp.single i 1) + t (Finsupp.single j 1) := by
  have h := C.cartan_nonpos i j (Ne.symm hj)
  have h2 : C.cartan i j = -(((-C.cartan i j).toNat : ℕ) : ℤ) := by omega
  rw [CartanDatum.rootLatticeReflection_single, one_mul, map_sub]
  conv_lhs => rw [h2]
  rw [Finsupp.single_neg, map_neg, sub_neg_eq_add, add_comm, ← map_nsmul, Finsupp.smul_single,
    nsmul_one]

variable [DecidableEq I]

/-- If the four families are homogeneous for a grading twisted by an additive map `t` of the
root lattice (`e j` of degree `t α_j`, `f j` of degree `-t α_j`, `g j` and `ginv j` of degree
`0`), then the value of `T_i (E_j)` is homogeneous of degree `t (s_i α_j)`. -/
theorem lift_braidSubst_symbolE_mem (he : ∀ j, e j ∈ 𝒜 (t (Finsupp.single j 1)))
    (hf : ∀ j, f j ∈ 𝒜 (-t (Finsupp.single j 1))) (hg : ∀ j, g j ∈ 𝒜 0) (i j : I) :
    FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
        (braidSubst k v C i (FreeAlgebra.ι k (Sum.inl j)))
      ∈ 𝒜 (t (C.rootLatticeReflection i (Finsupp.single j 1))) := by
  by_cases hj : j = i
  · subst hj
    rw [braidSubst_symbolE_self, C.rootLatticeReflection_single_self, Finsupp.single_neg,
      map_neg, map_neg, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    refine neg_mem ?_
    have h := SetLike.mul_mem_graded (hf j) (hg j)
    rwa [add_zero] at h
  · rw [map_rootLatticeReflection_single C t hj]
    simp only [braidSubst, FreeAlgebra.lift_ι_apply, Sum.elim_inl, if_neg hj, map_sum, map_smul,
      map_mul, lift_dividedPower]
    refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
    have hs' : s ≤ (-C.cartan i j).toNat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded
      (dividedPower_mem_graded (v ^ C.d i) 𝒜 (he i) ((-C.cartan i j).toNat - s)) (he j))
      (dividedPower_mem_graded (v ^ C.d i) 𝒜 (he i) s)
    rwa [add_right_comm, ← add_nsmul, Nat.sub_add_cancel hs'] at h

/-- Under the same hypotheses the value of `T_i (F_j)` is homogeneous of degree
`-t (s_i α_j)`. -/
theorem lift_braidSubst_symbolF_mem (he : ∀ j, e j ∈ 𝒜 (t (Finsupp.single j 1)))
    (hf : ∀ j, f j ∈ 𝒜 (-t (Finsupp.single j 1))) (hginv : ∀ j, ginv j ∈ 𝒜 0) (i j : I) :
    FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
        (braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inl j))))
      ∈ 𝒜 (-t (C.rootLatticeReflection i (Finsupp.single j 1))) := by
  by_cases hj : j = i
  · subst hj
    rw [braidSubst_symbolF_self, C.rootLatticeReflection_single_self, Finsupp.single_neg,
      map_neg, map_neg, neg_neg, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    refine neg_mem ?_
    have h := SetLike.mul_mem_graded (hginv j) (he j)
    rwa [zero_add] at h
  · rw [map_rootLatticeReflection_single C t hj]
    simp only [braidSubst, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr, if_neg hj,
      map_sum, map_smul, map_mul, lift_dividedPower]
    refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
    have hs' : s ≤ (-C.cartan i j).toNat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded
      (dividedPower_mem_graded (v ^ C.d i) 𝒜 (hf i) s) (hf j))
      (dividedPower_mem_graded (v ^ C.d i) 𝒜 (hf i) ((-C.cartan i j).toNat - s))
    have hdeg : s • -t (Finsupp.single i 1) + -t (Finsupp.single j 1) +
        ((-C.cartan i j).toNat - s) • -t (Finsupp.single i 1)
        = -((-C.cartan i j).toNat • t (Finsupp.single i 1) + t (Finsupp.single j 1)) := by
      rw [add_right_comm, ← add_nsmul, Nat.add_sub_cancel' hs', smul_neg, neg_add]
    rwa [hdeg] at h

/-- If `g j` and `ginv j` have degree `0`, so has the value of `T_i (K_j)`. -/
theorem lift_braidSubst_symbolK_mem (hg : ∀ j, g j ∈ 𝒜 0) (hginv : ∀ j, ginv j ∈ 𝒜 0)
    (i j : I) :
    FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
        (braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j))))) ∈ 𝒜 0 := by
  rw [braidSubst_symbolK, map_mul, map_mul, map_pow, map_pow, FreeAlgebra.lift_ι_apply,
    FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
  have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded (hg j)
    (SetLike.pow_mem_graded (-C.cartan i j).toNat (hg i)))
    (SetLike.pow_mem_graded (C.cartan i j).toNat (hginv i))
  rwa [smul_zero, smul_zero, add_zero, add_zero] at h

/-- If `g j` and `ginv j` have degree `0`, so has the value of `T_i (K_j⁻¹)`. -/
theorem lift_braidSubst_symbolKinv_mem (hg : ∀ j, g j ∈ 𝒜 0) (hginv : ∀ j, ginv j ∈ 𝒜 0)
    (i j : I) :
    FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
        (braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j))))) ∈ 𝒜 0 := by
  rw [braidSubst_symbolKinv, map_mul, map_mul, map_pow, map_pow, FreeAlgebra.lift_ι_apply,
    FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
  have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded (hginv j)
    (SetLike.pow_mem_graded (-C.cartan i j).toNat (hginv i)))
    (SetLike.pow_mem_graded (C.cartan i j).toNat (hg i))
  rwa [smul_zero, smul_zero, add_zero, add_zero] at h

/-- Iterated braid substitutions along a word `l` send the symbols of `E_j` and `F_j` to
elements whose values at homogeneous families are homogeneous of degrees `t (l α_j)` and
`-t (l α_j)`, where `l` acts on the root lattice by the product of its simple reflections. -/
theorem lift_foldr_braidSubst_mem (l : List I) :
    ∀ (t : (I →₀ ℤ) →+ (I →₀ ℤ)) (e f g ginv : I → B),
      (∀ j, e j ∈ 𝒜 (t (Finsupp.single j 1))) → (∀ j, f j ∈ 𝒜 (-t (Finsupp.single j 1))) →
      (∀ j, g j ∈ 𝒜 0) → (∀ j, ginv j ∈ 𝒜 0) → ∀ j : I,
      FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
          (l.foldr (fun i x => braidSubst k v C i x) (FreeAlgebra.ι k (Sum.inl j)))
        ∈ 𝒜 (t (C.wordProd l (Finsupp.single j 1))) ∧
      FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
          (l.foldr (fun i x => braidSubst k v C i x) (FreeAlgebra.ι k (Sum.inr (Sum.inl j))))
        ∈ 𝒜 (-t (C.wordProd l (Finsupp.single j 1))) := by
  induction l with
  | nil =>
    intro t e f g ginv he hf _ _ j
    simpa using ⟨he j, hf j⟩
  | cons i l ih =>
    intro t e f g ginv he hf hg hginv j
    rw [List.foldr_cons, List.foldr_cons, lift_braidSubst, lift_braidSubst]
    exact ih (t.comp (C.rootLatticeReflection i)) _ _ _ _
      (fun j => lift_braidSubst_symbolE_mem v C 𝒜 t e f g ginv he hf hg i j)
      (fun j => lift_braidSubst_symbolF_mem v C 𝒜 t e f g ginv he hf hginv i j)
      (fun j => lift_braidSubst_symbolK_mem v C 𝒜 e f g ginv hg hginv i j)
      (fun j => lift_braidSubst_symbolKinv_mem v C 𝒜 e f g ginv hg hginv i j) j

/-- In an algebra graded by the root lattice in which `e j` has degree the simple root `α_j`,
`f j` degree `-α_j` and `g j`, `ginv j` degree `0`, the root vector `E_γ` at position `r` of any
word is homogeneous of degree the root `γ_r` of that position. -/
theorem rootVectorE_mem_graded (he : ∀ j, e j ∈ 𝒜 (Finsupp.single j 1))
    (hf : ∀ j, f j ∈ 𝒜 (-Finsupp.single j 1)) (hg : ∀ j, g j ∈ 𝒜 0)
    (hginv : ∀ j, ginv j ∈ 𝒜 0) (w : List I) (r : Fin w.length) :
    rootVectorE v C e f g ginv w r ∈ 𝒜 (C.wordRoot w r) :=
  (lift_foldr_braidSubst_mem v C 𝒜 (w.take r) (AddMonoidHom.id _) e f g ginv he hf hg hginv
    (w.get r)).1

/-- Under the same hypotheses the root vector `F_γ` at position `r` is homogeneous of degree
`-γ_r`. -/
theorem rootVectorF_mem_graded (he : ∀ j, e j ∈ 𝒜 (Finsupp.single j 1))
    (hf : ∀ j, f j ∈ 𝒜 (-Finsupp.single j 1)) (hg : ∀ j, g j ∈ 𝒜 0)
    (hginv : ∀ j, ginv j ∈ 𝒜 0) (w : List I) (r : Fin w.length) :
    rootVectorF v C e f g ginv w r ∈ 𝒜 (-C.wordRoot w r) :=
  (lift_foldr_braidSubst_mem v C 𝒜 (w.take r) (AddMonoidHom.id _) e f g ginv he hf hg hginv
    (w.get r)).2

end degrees

section quantumGroup

variable {I : Type*} [DecidableEq I] (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)
  (μ ν : I → I →₀ ℤ)

/-- In `U_q(𝔤)` with torus part indexed by the root lattice, graded by the root lattice with
`E i` of degree `α_i`, `F i` of degree `-α_i` and the `K λ` of degree `0`, the root vector `E_γ`
at position `r` of any word is homogeneous of degree the root `γ_r` of that position, whichever
elements `K (μ i)`, `K (ν i)` stand for the symbols of `K_i` and `K_i⁻¹`. -/
theorem rootVectorE_mem_gradedPart (w : List I) (r : Fin w.length) :
    rootVectorE q C (Uq.E k q (RootDatum.rootLattice C)) (Uq.F k q (RootDatum.rootLattice C))
      (fun i => Uq.K k q (RootDatum.rootLattice C) (μ i))
      (fun i => Uq.K k q (RootDatum.rootLattice C) (ν i)) w r
      ∈ Uq.gradedPart k q (RootDatum.rootLattice C) (C.wordRoot w r) :=
  rootVectorE_mem_graded q C (Uq.gradedPart k q (RootDatum.rootLattice C)) _ _ _ _
    (Uq.E_mem_gradedPart k q (RootDatum.rootLattice C))
    (Uq.F_mem_gradedPart k q (RootDatum.rootLattice C))
    (fun j => Uq.K_mem_gradedPart k q (RootDatum.rootLattice C) (μ j))
    (fun j => Uq.K_mem_gradedPart k q (RootDatum.rootLattice C) (ν j)) w r

/-- In the same algebra the root vector `F_γ` at position `r` of any word is homogeneous of
degree `-γ_r`: together, `|e_r| = γ_r = -|f_r|`. -/
theorem rootVectorF_mem_gradedPart (w : List I) (r : Fin w.length) :
    rootVectorF q C (Uq.E k q (RootDatum.rootLattice C)) (Uq.F k q (RootDatum.rootLattice C))
      (fun i => Uq.K k q (RootDatum.rootLattice C) (μ i))
      (fun i => Uq.K k q (RootDatum.rootLattice C) (ν i)) w r
      ∈ Uq.gradedPart k q (RootDatum.rootLattice C) (-C.wordRoot w r) :=
  rootVectorF_mem_graded q C (Uq.gradedPart k q (RootDatum.rootLattice C)) _ _ _ _
    (Uq.E_mem_gradedPart k q (RootDatum.rootLattice C))
    (Uq.F_mem_gradedPart k q (RootDatum.rootLattice C))
    (fun j => Uq.K_mem_gradedPart k q (RootDatum.rootLattice C) (μ j))
    (fun j => Uq.K_mem_gradedPart k q (RootDatum.rootLattice C) (ν j)) w r

end quantumGroup

section quantized

open Finsupp

variable {I : Type*} [DecidableEq I] (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)

/-- At position `0` the root vector `E_γ` of `U_q(𝔤)` is the generator of the first letter. -/
theorem uq_posRootVector_zero (i : I) (w : List I) :
    Uq.posRootVector k q C (i :: w) ⟨0, Nat.succ_pos _⟩ =
      Uq.E k q (RootDatum.rootLattice C) i :=
  rootVectorE_zero q C _ _ _ _ i w

/-- At position `0` the root vector `F_γ` of `U_q(𝔤)` is the generator of the first letter. -/
theorem uq_negRootVector_zero (i : I) (w : List I) :
    Uq.negRootVector k q C (i :: w) ⟨0, Nat.succ_pos _⟩ =
      Uq.F k q (RootDatum.rootLattice C) i :=
  rootVectorF_zero q C _ _ _ _ i w

/-- In `U_q(𝔤)`, for a word beginning with `i`, `j` with `a i j = -1`, the second root vector is
the `q`-commutator `T_i (E_j) = E_i E_j - q_i⁻¹ E_j E_i`. -/
theorem uq_posRootVector_one {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1) (w : List I) :
    Uq.posRootVector k q C (i :: j :: w) ⟨1, by simp⟩ =
      Uq.E k q (RootDatum.rootLattice C) i * Uq.E k q (RootDatum.rootLattice C) j -
        (((q ^ C.d i)⁻¹ : kˣ) : k) •
          (Uq.E k q (RootDatum.rootLattice C) j * Uq.E k q (RootDatum.rootLattice C) i) :=
  rootVectorE_one_of_cartan_eq_neg_one q C _ _ _ _ hij h w

/-- In `U_q(𝔤)`, for a word beginning with `i`, `j` with `a i j = -1`, the second root vector
`F_γ` is `T_i (F_j) = F_j F_i - q_i F_i F_j`. -/
theorem uq_negRootVector_one {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1) (w : List I) :
    Uq.negRootVector k q C (i :: j :: w) ⟨1, by simp⟩ =
      Uq.F k q (RootDatum.rootLattice C) j * Uq.F k q (RootDatum.rootLattice C) i -
        ((q ^ C.d i : kˣ) : k) •
          (Uq.F k q (RootDatum.rootLattice C) i * Uq.F k q (RootDatum.rootLattice C) j) :=
  rootVectorF_one_of_cartan_eq_neg_one q C _ _ _ _ hij h w

/-- In `U_q(𝔤)`, for a word beginning with `i`, `j` with `a i j = -2`, the second root vector
is `T_i (E_j) = E_i^(2) E_j - q_i⁻¹ E_i E_j E_i + q_i⁻² E_j E_i^(2)`, with the divided square
`E_i^(2) = E_i² / [2]!` at `q_i = q ^ d i`. -/
theorem uq_posRootVector_one_of_cartan_eq_neg_two {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -2) (w : List I) :
    Uq.posRootVector k q C (i :: j :: w) ⟨1, by simp⟩ =
      dividedPowerB (q ^ C.d i) (Uq.E k q (RootDatum.rootLattice C) i) 2 *
          Uq.E k q (RootDatum.rootLattice C) j -
        (((q ^ C.d i)⁻¹ : kˣ) : k) •
          (Uq.E k q (RootDatum.rootLattice C) i * Uq.E k q (RootDatum.rootLattice C) j *
            Uq.E k q (RootDatum.rootLattice C) i) +
        ((((q ^ C.d i)⁻¹) ^ 2 : kˣ) : k) •
          (Uq.E k q (RootDatum.rootLattice C) j *
            dividedPowerB (q ^ C.d i) (Uq.E k q (RootDatum.rootLattice C) i) 2) := by
  simp [Uq.posRootVector, rootVectorE, braidSubst, hij, h, Finset.sum_range_succ,
    dividedPower_zero, dividedPower_one, map_dividedPower, sub_eq_add_neg, zpow_neg]

/-- In `U_q(𝔤)`, for a word beginning with `i`, `j` with `a i j = -2`, the second root vector
`F_γ` is `T_i (F_j) = F_j F_i^(2) - q_i F_i F_j F_i + q_i² F_i^(2) F_j`. -/
theorem uq_negRootVector_one_of_cartan_eq_neg_two {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -2) (w : List I) :
    Uq.negRootVector k q C (i :: j :: w) ⟨1, by simp⟩ =
      Uq.F k q (RootDatum.rootLattice C) j *
          dividedPowerB (q ^ C.d i) (Uq.F k q (RootDatum.rootLattice C) i) 2 -
        ((q ^ C.d i : kˣ) : k) •
          (Uq.F k q (RootDatum.rootLattice C) i * Uq.F k q (RootDatum.rootLattice C) j *
            Uq.F k q (RootDatum.rootLattice C) i) +
        (((q ^ C.d i) ^ 2 : kˣ) : k) •
          (dividedPowerB (q ^ C.d i) (Uq.F k q (RootDatum.rootLattice C) i) 2 *
            Uq.F k q (RootDatum.rootLattice C) j) := by
  simp [Uq.negRootVector, rootVectorF, braidSubst, hij, h, Finset.sum_range_succ,
    dividedPower_zero, dividedPower_one, map_dividedPower, sub_eq_add_neg]

/-- In `U_q(𝔤)` the second root vector of the word `[i, i]` is `T_i (E_i) = -F_i K_i`. -/
theorem uq_posRootVector_self (i : I) :
    Uq.posRootVector k q C [i, i] ⟨1, by simp⟩ =
      -(Uq.F k q (RootDatum.rootLattice C) i *
        Uq.K k q (RootDatum.rootLattice C) (single i 1)) := by
  simp [Uq.posRootVector, rootVectorE, braidSubst]

/-- In `U_q(𝔤)` the second root vector `F_γ` of the word `[i, i]` is
`T_i (F_i) = -K_i⁻¹ E_i`. -/
theorem uq_negRootVector_self (i : I) :
    Uq.negRootVector k q C [i, i] ⟨1, by simp⟩ =
      -(Uq.K k q (RootDatum.rootLattice C) (single i (-1)) *
        Uq.E k q (RootDatum.rootLattice C) i) := by
  simp [Uq.negRootVector, rootVectorF, braidSubst]

/-- In `U_q(𝔤)` the third root vector of the word `[i, i, i]` is
`T_i (T_i (E_i)) = K_i⁻¹ E_i K_i⁻¹`. -/
theorem uq_posRootVector_self_self (i : I) :
    Uq.posRootVector k q C [i, i, i] ⟨2, by simp⟩ =
      Uq.K k q (RootDatum.rootLattice C) (single i (-1)) *
        Uq.E k q (RootDatum.rootLattice C) i *
        Uq.K k q (RootDatum.rootLattice C) (single i (-1)) := by
  simp [Uq.posRootVector, rootVectorE, braidSubst, C.cartan_diag, pow_two, Uq.K_mul_K, mul_assoc]

/-- The root vector of a simple root is the generator: in `U_q(𝔤)`, for `a i j = a j i = -1`
and `q_i ≠ q_i⁻¹`, the third root vector of a word beginning with `i`, `j`, `i` is
`T_i (T_j (E_i)) = E_j`, as `s_i s_j (α_i) = α_j`. -/
theorem uq_posRootVector_two_of_cartan_eq_neg_one {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -1) (h' : C.cartan j i = -1)
    (hq : ((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k) ≠ 0) (w : List I) :
    Uq.posRootVector k q C (i :: j :: i :: w) ⟨2, by simp⟩ =
      Uq.E k q (RootDatum.rootLattice C) j := by
  have hd : C.d j = C.d i := by
    have h0 := C.symm i j
    rw [h, h'] at h0
    have h2 : (C.d i : ℤ) = C.d j := by linarith
    exact_mod_cast h2.symm
  have hroot : ∀ l : I, (RootDatum.rootLattice C).root l = single l 1 := fun l => rfl
  have hneg : ∀ l : I, -(RootDatum.rootLattice C).root l = single l (-1) := fun l => by
    rw [hroot, ← Finsupp.single_neg]
  have hKE : Uq.K k q (RootDatum.rootLattice C) (single i 1) *
      Uq.E k q (RootDatum.rootLattice C) j = (((q ^ C.d i)⁻¹ : kˣ) : k) •
        (Uq.E k q (RootDatum.rootLattice C) j *
          Uq.K k q (RootDatum.rootLattice C) (single i 1)) := by
    rw [Uq.K_single_mul_E, h, one_mul, zpow_neg_one]
  have hK'E : Uq.K k q (RootDatum.rootLattice C) (single i (-1)) *
      Uq.E k q (RootDatum.rootLattice C) j = ((q ^ C.d i : kˣ) : k) •
        (Uq.E k q (RootDatum.rootLattice C) j *
          Uq.K k q (RootDatum.rootLattice C) (single i (-1))) := by
    rw [Uq.K_single_mul_E, h, neg_mul_neg, one_mul, zpow_one]
  rw [Uq.posRootVector, rootVectorE_two_of_cartan_eq_neg_one _ _ _ _ _ _ hij h h' w, hd]
  refine braid_triple_E ((q ^ C.d i : kˣ) : k) (((q ^ C.d i)⁻¹ : kˣ) : k) ?_
    (Uq.E k q (RootDatum.rootLattice C) i) (Uq.E k q (RootDatum.rootLattice C) j)
    (Uq.F k q (RootDatum.rootLattice C) i) (Uq.K k q (RootDatum.rootLattice C) (single i 1))
    (Uq.K k q (RootDatum.rootLattice C) (single i (-1)))
    ((((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k))⁻¹ •
      (Uq.K k q (RootDatum.rootLattice C) (single i 1) -
        Uq.K k q (RootDatum.rootLattice C) (single i (-1)))) ?_ ?_ hKE ?_
    (Uq.E_mul_F_comm hij) ?_
  · rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  · rw [← hroot, ← hneg]
    exact Uq.K_neg_mul_K _
  · rw [Uq.K_single_mul_E, C.cartan_diag, one_mul, ← Units.val_pow_eq_pow_val, zpow_ofNat]
  · rw [← hroot, ← hneg]
    exact Uq.E_mul_F_sub i
  · rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hKE, hK'E]
    have e : (((q ^ C.d i)⁻¹ : kˣ) : k) • ((((q ^ C.d i : kˣ) : k) -
          (((q ^ C.d i)⁻¹ : kˣ) : k))⁻¹ •
          (Uq.E k q (RootDatum.rootLattice C) j *
              Uq.K k q (RootDatum.rootLattice C) (single i 1) -
            Uq.E k q (RootDatum.rootLattice C) j *
              Uq.K k q (RootDatum.rootLattice C) (single i (-1)))) -
        (((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k))⁻¹ •
          ((((q ^ C.d i)⁻¹ : kˣ) : k) • (Uq.E k q (RootDatum.rootLattice C) j *
              Uq.K k q (RootDatum.rootLattice C) (single i 1)) -
            ((q ^ C.d i : kˣ) : k) • (Uq.E k q (RootDatum.rootLattice C) j *
              Uq.K k q (RootDatum.rootLattice C) (single i (-1)))) =
        ((((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k))⁻¹ *
          (((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k))) •
          (Uq.E k q (RootDatum.rootLattice C) j *
            Uq.K k q (RootDatum.rootLattice C) (single i (-1))) := by
      module
    rw [e, inv_mul_cancel₀ hq, one_smul]

/-- The same for the root vectors `F_γ`: in `U_q(𝔤)`, for `a i j = a j i = -1` and
`q_i ≠ q_i⁻¹`, the third root vector `F_γ` of a word beginning with `i`, `j`, `i` is
`T_i (T_j (F_i)) = F_j`. -/
theorem uq_negRootVector_two_of_cartan_eq_neg_one {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -1) (h' : C.cartan j i = -1)
    (hq : ((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k) ≠ 0) (w : List I) :
    Uq.negRootVector k q C (i :: j :: i :: w) ⟨2, by simp⟩ =
      Uq.F k q (RootDatum.rootLattice C) j := by
  have hd : C.d j = C.d i := by
    have h0 := C.symm i j
    rw [h, h'] at h0
    have h2 : (C.d i : ℤ) = C.d j := by linarith
    exact_mod_cast h2.symm
  have hroot : ∀ l : I, (RootDatum.rootLattice C).root l = single l 1 := fun l => rfl
  have hneg : ∀ l : I, -(RootDatum.rootLattice C).root l = single l (-1) := fun l => by
    rw [hroot, ← Finsupp.single_neg]
  have hKF : Uq.K k q (RootDatum.rootLattice C) (single i 1) *
      Uq.F k q (RootDatum.rootLattice C) j = ((q ^ C.d i : kˣ) : k) •
        (Uq.F k q (RootDatum.rootLattice C) j *
          Uq.K k q (RootDatum.rootLattice C) (single i 1)) := by
    rw [Uq.K_single_mul_F, h, one_mul, neg_neg, zpow_one]
  have hK'F : Uq.K k q (RootDatum.rootLattice C) (single i (-1)) *
      Uq.F k q (RootDatum.rootLattice C) j = (((q ^ C.d i)⁻¹ : kˣ) : k) •
        (Uq.F k q (RootDatum.rootLattice C) j *
          Uq.K k q (RootDatum.rootLattice C) (single i (-1))) := by
    rw [Uq.K_single_mul_F, h, neg_mul_neg, one_mul, zpow_neg_one]
  rw [Uq.negRootVector, rootVectorF_two_of_cartan_eq_neg_one _ _ _ _ _ _ hij h h' w, hd]
  refine braid_triple_F ((q ^ C.d i : kˣ) : k) (((q ^ C.d i)⁻¹ : kˣ) : k) ?_
    (Uq.E k q (RootDatum.rootLattice C) i) (Uq.F k q (RootDatum.rootLattice C) i)
    (Uq.F k q (RootDatum.rootLattice C) j) (Uq.K k q (RootDatum.rootLattice C) (single i 1))
    (Uq.K k q (RootDatum.rootLattice C) (single i (-1)))
    ((((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k))⁻¹ •
      (Uq.K k q (RootDatum.rootLattice C) (single i 1) -
        Uq.K k q (RootDatum.rootLattice C) (single i (-1)))) ?_ ?_ hK'F ?_
    (Uq.E_mul_F_comm hij.symm) ?_
  · rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  · rw [← hroot, ← hneg]
    exact Uq.K_neg_mul_K _
  · rw [Uq.K_single_mul_F, C.cartan_diag, neg_mul, neg_neg, one_mul,
      ← Units.val_pow_eq_pow_val, zpow_ofNat]
  · rw [← hroot, ← hneg]
    exact Uq.E_mul_F_sub i
  · rw [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, hKF, hK'F]
    have e : ((q ^ C.d i : kˣ) : k) • ((((q ^ C.d i : kˣ) : k) -
          (((q ^ C.d i)⁻¹ : kˣ) : k))⁻¹ •
          (((q ^ C.d i : kˣ) : k) • (Uq.F k q (RootDatum.rootLattice C) j *
              Uq.K k q (RootDatum.rootLattice C) (single i 1)) -
            (((q ^ C.d i)⁻¹ : kˣ) : k) • (Uq.F k q (RootDatum.rootLattice C) j *
              Uq.K k q (RootDatum.rootLattice C) (single i (-1))))) -
        (((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k))⁻¹ •
          (Uq.F k q (RootDatum.rootLattice C) j *
              Uq.K k q (RootDatum.rootLattice C) (single i 1) -
            Uq.F k q (RootDatum.rootLattice C) j *
              Uq.K k q (RootDatum.rootLattice C) (single i (-1))) =
        ((((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k))⁻¹ *
          (((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k))) •
          (((q ^ C.d i : kˣ) : k) • (Uq.F k q (RootDatum.rootLattice C) j *
            Uq.K k q (RootDatum.rootLattice C) (single i 1))) +
          ((((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k))⁻¹ *
            (((q ^ C.d i : kˣ) : k) * (((q ^ C.d i)⁻¹ : kˣ) : k) - 1)) •
            (Uq.F k q (RootDatum.rootLattice C) j *
                Uq.K k q (RootDatum.rootLattice C) (single i 1) -
              Uq.F k q (RootDatum.rootLattice C) j *
                Uq.K k q (RootDatum.rootLattice C) (single i (-1))) := by
      module
    rw [e, inv_mul_cancel₀ hq, one_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      sub_self, mul_zero, zero_smul, add_zero]

/-- The root vector `E_γ` of `U_q(𝔤)` at position `r` of any word is homogeneous of degree the
root `γ_r` of that position, for the grading of `U_q(𝔤)` by the root lattice. -/
theorem uq_posRootVector_mem_gradedPart (w : List I) (r : Fin w.length) :
    Uq.posRootVector k q C w r ∈
      Uq.gradedPart k q (RootDatum.rootLattice C) (C.wordRoot w r) :=
  rootVectorE_mem_gradedPart k q C _ _ w r

/-- The root vector `F_γ` of `U_q(𝔤)` at position `r` of any word is homogeneous of degree
`-γ_r`: together, `|e_r| = γ_r = -|f_r|`. -/
theorem uq_negRootVector_mem_gradedPart (w : List I) (r : Fin w.length) :
    Uq.negRootVector k q C w r ∈
      Uq.gradedPart k q (RootDatum.rootLattice C) (-C.wordRoot w r) :=
  rootVectorF_mem_gradedPart k q C _ _ w r

/-- An algebra map out of `U_q(𝔤)` sends the root vector `E_γ` to the value of the iterated
substitutions at the images of the generators. -/
theorem map_uq_posRootVector {B : Type*} [Ring B] [Algebra k B]
    (φ : Uq k q (RootDatum.rootLattice C) →ₐ[k] B) (w : List I) (r : Fin w.length) :
    φ (Uq.posRootVector k q C w r) =
      rootVectorE q C (fun i => φ (Uq.E k q (RootDatum.rootLattice C) i))
        (fun i => φ (Uq.F k q (RootDatum.rootLattice C) i))
        (fun i => φ (Uq.K k q (RootDatum.rootLattice C) (single i 1)))
        (fun i => φ (Uq.K k q (RootDatum.rootLattice C) (single i (-1)))) w r :=
  map_rootVectorE φ q C _ _ _ _ w r

/-- An algebra map out of `U_q(𝔤)` sends the root vector `F_γ` to the value of the iterated
substitutions at the images of the generators. -/
theorem map_uq_negRootVector {B : Type*} [Ring B] [Algebra k B]
    (φ : Uq k q (RootDatum.rootLattice C) →ₐ[k] B) (w : List I) (r : Fin w.length) :
    φ (Uq.negRootVector k q C w r) =
      rootVectorF q C (fun i => φ (Uq.E k q (RootDatum.rootLattice C) i))
        (fun i => φ (Uq.F k q (RootDatum.rootLattice C) i))
        (fun i => φ (Uq.K k q (RootDatum.rootLattice C) (single i 1)))
        (fun i => φ (Uq.K k q (RootDatum.rootLattice C) (single i (-1)))) w r :=
  map_rootVectorF φ q C _ _ _ _ w r

/-- The source's values of the automorphisms `T_i` of `U_q(𝔤)` on its generators:
`T_i (K_μ) = K_(s_i μ)`, `T_i (E_i) = -F_i K_i`, `T_i (F_i) = -K_i⁻¹ E_i` and, for `j ≠ i` and
`r = -a i j`, `T_i (E_j) = ∑_{s=0}^{r} (-1)^s q_i^(-s) E_i^(r-s) E_j E_i^(s)` and
`T_i (F_j) = ∑_{s=0}^{r} (-1)^s q_i^s F_i^(s) F_j F_i^(r-s)`, with divided powers at
`q_i = q ^ d i`.  An algebra map is determined by its values on the generators, so there is
at most one such family. -/
def IsBraidFamily
    (T : I → Uq k q (RootDatum.rootLattice C) ≃ₐ[k] Uq k q (RootDatum.rootLattice C)) : Prop :=
  (∀ i μ, T i (Uq.K k q (RootDatum.rootLattice C) μ) =
      Uq.K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ)) ∧
    (∀ i, T i (Uq.E k q (RootDatum.rootLattice C) i) =
      -(Uq.F k q (RootDatum.rootLattice C) i *
        Uq.K k q (RootDatum.rootLattice C) (single i 1))) ∧
    (∀ i, T i (Uq.F k q (RootDatum.rootLattice C) i) =
      -(Uq.K k q (RootDatum.rootLattice C) (single i (-1)) *
        Uq.E k q (RootDatum.rootLattice C) i)) ∧
    (∀ i j, j ≠ i → T i (Uq.E k q (RootDatum.rootLattice C) j) =
      ∑ s ∈ Finset.range ((-C.cartan i j).toNat + 1),
        ((-1 : k) ^ s * (((q ^ C.d i) ^ (-(s : ℤ)) : kˣ) : k)) •
          (dividedPowerB (q ^ C.d i) (Uq.E k q (RootDatum.rootLattice C) i)
              ((-C.cartan i j).toNat - s) *
            Uq.E k q (RootDatum.rootLattice C) j *
            dividedPowerB (q ^ C.d i) (Uq.E k q (RootDatum.rootLattice C) i) s)) ∧
    ∀ i j, j ≠ i → T i (Uq.F k q (RootDatum.rootLattice C) j) =
      ∑ s ∈ Finset.range ((-C.cartan i j).toNat + 1),
        ((-1 : k) ^ s * (((q ^ C.d i) ^ (s : ℤ) : kˣ) : k)) •
          (dividedPowerB (q ^ C.d i) (Uq.F k q (RootDatum.rootLattice C) i) s *
            Uq.F k q (RootDatum.rootLattice C) j *
            dividedPowerB (q ^ C.d i) (Uq.F k q (RootDatum.rootLattice C) i)
              ((-C.cartan i j).toNat - s))

/-- **The root vectors through automorphisms.**  For `q` not a root of unity and every family
of algebra automorphisms `T_i` of `U_q(𝔤)` with the source's values on the generators, the root
vectors at position `r` of every word `w` are `T_(w_0) (T_(w_1) (⋯ T_(w_(r-1)) (E_(w_r))))` and
`T_(w_0) (T_(w_1) (⋯ T_(w_(r-1)) (F_(w_r))))`, as in the sources. -/
theorem uq_rootVector_eq_foldr_of_isBraidFamily (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (T : I → Uq k q (RootDatum.rootLattice C) ≃ₐ[k] Uq k q (RootDatum.rootLattice C))
    (hT : IsBraidFamily k q C T) (w : List I) (r : Fin w.length) :
    Uq.posRootVector k q C w r =
        (w.take r).foldr (fun i x => T i x) (Uq.E k q (RootDatum.rootLattice C) (w.get r)) ∧
      Uq.negRootVector k q C w r =
        (w.take r).foldr (fun i x => T i x) (Uq.F k q (RootDatum.rootLattice C) (w.get r)) := by
  obtain ⟨hK, hEi, hFi, hEj, hFj⟩ := hT
  have hE : ∀ i j, T i (Uq.E k q (RootDatum.rootLattice C) j) = Uq.braidE k q C i j := by
    intro i j
    by_cases hji : j = i
    · subst hji
      rw [hEi, Uq.braidE, if_pos rfl]
    · rw [hEj i j hji, Uq.braidE_eq_sum hq hji]
  have hF : ∀ i j, T i (Uq.F k q (RootDatum.rootLattice C) j) = Uq.braidF k q C i j := by
    intro i j
    by_cases hji : j = i
    · subst hji
      rw [hFi, Uq.braidF, if_pos rfl]
    · rw [hFj i j hji, Uq.braidF_eq_sum hq hji]
  exact ⟨Uq.rootVectorE_eq_foldr (C := C) hq (fun i => (T i).toAlgHom) hE hF hK w r,
    Uq.rootVectorF_eq_foldr (C := C) hq (fun i => (T i).toAlgHom) hE hF hK w r⟩

/-- For a datum of finite type and `q` not a root of unity the automorphisms `T_i` of
`U_q(𝔤)` with the source's values on the generators exist, and the root vectors at position `r`
of every word `w` are their iterated images
`T_(w_0) (T_(w_1) (⋯ T_(w_(r-1)) (E_(w_r))))` and `T_(w_0) (T_(w_1) (⋯ T_(w_(r-1)) (F_(w_r))))`
of the generators: the definition of the sources. -/
theorem exists_isBraidFamily_uq_rootVector_eq_foldr [Fintype I] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    ∃ T : I → Uq k q (RootDatum.rootLattice C) ≃ₐ[k] Uq k q (RootDatum.rootLattice C),
      IsBraidFamily k q C T ∧
      ∀ (w : List I) (r : Fin w.length),
        Uq.posRootVector k q C w r =
          (w.take r).foldr (fun i x => T i x) (Uq.E k q (RootDatum.rootLattice C) (w.get r)) ∧
        Uq.negRootVector k q C w r =
          (w.take r).foldr (fun i x => T i x) (Uq.F k q (RootDatum.rootLattice C) (w.get r)) := by
  have hT : IsBraidFamily k q C (fun i => Uq.braid k q hC hq i) := by
    refine ⟨fun i μ => Uq.braid_K hC hq i μ, fun i => ?_, fun i => ?_, fun i j hji => ?_,
      fun i j hji => ?_⟩
    · rw [Uq.braid_E, Uq.braidE, if_pos rfl]
    · rw [Uq.braid_F, Uq.braidF, if_pos rfl]
    · rw [Uq.braid_E, Uq.braidE_eq_sum hq hji]
    · rw [Uq.braid_F, Uq.braidF_eq_sum hq hji]
  exact ⟨_, hT, uq_rootVector_eq_foldr_of_isBraidFamily k q C hq _ hT⟩

/-- **The root vectors `E_γ` of a reduced word lie in `U⁺`.**  For a datum of finite type, `q`
not a root of unity and every reduced word `w` (in particular a longest one), the root vector
`E_γ` at each position of `w` is a nonzero element of the positive part `U⁺` of `U_q(𝔤)`, the
subalgebra generated by the `E_i`.  For the word `[i, i]`, which is not reduced, the root vector
at position `1` is `-F_i K_i` (`uq_posRootVector_self`). -/
theorem uq_posRootVector_mem_posPart [Fintype I] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w : List I} (hw : C.IsReducedWord w)
    (r : Fin w.length) :
    Uq.posRootVector k q C w r ∈ Uq.posPart k q (RootDatum.rootLattice C) ∧
      Uq.posRootVector k q C w r ≠ 0 := by
  rw [Uq.posRootVector, Uq.rootVectorE_eq_braidWord hC hq]
  exact Uq.braidWord_take_E_mem_posPart hC hq hw r

/-- **The root vectors `F_γ` of a reduced word lie in `U⁻`.**  For a datum of finite type, `q`
not a root of unity and every reduced word `w` (in particular a longest one), the root vector
`F_γ` at each position of `w` is a nonzero element of the negative part `U⁻` of `U_q(𝔤)`, the
subalgebra generated by the `F_i`. -/
theorem uq_negRootVector_mem_negPart [Fintype I] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w : List I} (hw : C.IsReducedWord w)
    (r : Fin w.length) :
    Uq.negRootVector k q C w r ∈ Uq.negPart k q (RootDatum.rootLattice C) ∧
      Uq.negRootVector k q C w r ≠ 0 := by
  obtain ⟨h1, h2⟩ := Uq.braidWord_take_E_mem_posPart (k := k) (q := q) hC hq hw r
  obtain ⟨c, hc⟩ := Uq.exists_braidWord_chevalleyHom_eq_smul hC hq (w.take r)
    (Uq.E_mem_gradedPart k q (RootDatum.rootLattice C) (w.get r))
  rw [Uq.chevalleyHom_E] at hc
  rw [Uq.negRootVector, Uq.rootVectorF_eq_braidWord hC hq, hc]
  refine ⟨Subalgebra.smul_mem _ ?_ _, smul_ne_zero c.ne_zero fun h => h2 ?_⟩
  · rw [← Uq.posPart_map_chevalleyHom]
    exact ⟨_, h1, rfl⟩
  · exact Uq.chevalleyHom_injective (h.trans (map_zero _).symm)

/-- The hypothesis that the word is reduced is needed: for a datum of finite type and `q` not a
root of unity, the root vector `E_γ` at position `1` of the word `[i, i]`, the element
`-F_i K_i` of degree `-α_i`, is not in the positive part `U⁺` of `U_q(𝔤)`. -/
theorem uq_posRootVector_self_notMem_posPart [Fintype I] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) :
    Uq.posRootVector k q C [i, i] ⟨1, by simp⟩ ∉
      Uq.posPart k q (RootDatum.rootLattice C) := by
  classical
  intro hmem
  have key : ∀ x ∈ Uq.posPart k q (RootDatum.rootLattice C), ∀ γ : I →₀ ℤ, ¬ 0 ≤ γ →
      (Uq.degreeHom k q (RootDatum.rootLattice C) x).coeff γ = 0 := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      intro γ hγ
      rw [Uq.degreeHom_E, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
      rintro rfl
      exact hγ (Finsupp.single_nonneg.mpr zero_le_one)
    | algebraMap r =>
      intro γ hγ
      rw [Uq.degreeHom_of_mem k q _ (SetLike.algebraMap_mem_graded _ r),
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
      rintro rfl
      exact hγ le_rfl
    | add x y _ _ hx hy =>
      intro γ hγ
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx γ hγ, hy γ hγ, add_zero]
    | mul x y _ _ hx hy =>
      intro γ hγ
      rw [map_mul, AddMonoidAlgebra.coeff_mul]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      show (if a + b = γ then _ * _ else 0) = 0
      split_ifs with h
      · by_cases ha : 0 ≤ a
        · by_cases hb : 0 ≤ b
          · exact absurd (h ▸ add_nonneg ha hb) hγ
          · rw [hy b hb, mul_zero]
        · rw [hx a ha, zero_mul]
      · rfl
  have hneg : ¬ (0 : I →₀ ℤ) ≤ -single i 1 := fun h => by
    have h1 := Finsupp.le_def.mp h i
    simp at h1
  have hdeg : Uq.posRootVector k q C [i, i] ⟨1, by simp⟩ ∈
      Uq.gradedPart k q (RootDatum.rootLattice C) (-single i 1) := by
    rw [uq_posRootVector_self]
    have h := SetLike.mul_mem_graded (Uq.F_mem_gradedPart k q (RootDatum.rootLattice C) i)
      (Uq.K_mem_gradedPart k q (RootDatum.rootLattice C) (single i 1))
    rw [add_zero] at h
    exact neg_mem h
  have h0 := key _ hmem _ hneg
  rw [Uq.degreeHom_of_mem k q _ hdeg, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same, uq_posRootVector_self, neg_eq_zero] at h0
  have hF : Uq.F k q (RootDatum.rootLattice C) i = 0 := by
    have h1 := congrArg (· * Uq.K k q (RootDatum.rootLattice C) (single i (-1))) h0
    simp only [mul_assoc, Uq.K_mul_K, zero_mul] at h1
    rwa [← single_add, add_neg_cancel, single_zero, Uq.K_zero, mul_one] at h1
  have hne := (uq_negRootVector_mem_negPart k q C hC hq (C.isReducedWord_singleton i)
    ⟨0, Nat.succ_pos _⟩).2
  rw [uq_negRootVector_zero] at hne
  exact hne hF

/-- **A root vector of a simple root is a multiple of the generator.**  For a datum of finite
type, `q` not a root of unity and a reduced word `w`, if the root `γ_r` of a position `r` is a
simple root `α_m`, then the root vectors `E_γ` and `F_γ` at that position are nonzero multiples
of the generators `E_m` and `F_m`.  For the words `i, j, i` with `a i j = a j i = -1` the
multiples are `1` (`uq_posRootVector_two_of_cartan_eq_neg_one`,
`uq_negRootVector_two_of_cartan_eq_neg_one`). -/
theorem uq_rootVector_eq_smul_of_wordRoot_eq_single [Fintype I] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w : List I} (hw : C.IsReducedWord w)
    (r : Fin w.length) {m : I} (hm : C.wordRoot w r = single m 1) :
    (∃ c : k, c ≠ 0 ∧
        Uq.posRootVector k q C w r = c • Uq.E k q (RootDatum.rootLattice C) m) ∧
      ∃ c : k, c ≠ 0 ∧
        Uq.negRootVector k q C w r = c • Uq.F k q (RootDatum.rootLattice C) m := by
  have hsplit : w.take r ++ [w.get r] ++ w.drop (r + 1) = w := by
    rw [List.get_eq_getElem, List.take_append_getElem, List.take_append_drop]
  have hred : C.IsReducedWord (w.take r ++ [w.get r]) :=
    CartanDatum.IsReducedWord.of_append_left C (w := w.drop (r + 1)) (by rwa [hsplit])
  constructor
  · rw [Uq.posRootVector, Uq.rootVectorE_eq_braidWord hC hq]
    exact Uq.exists_braidWord_E_eq_smul hC hq hred hm
  · rw [Uq.negRootVector, Uq.rootVectorF_eq_braidWord hC hq]
    exact Uq.exists_braidWord_F_eq_smul hC hq hred hm

end quantized

section generic

/-- **A root vector of a simple root is the generator, for a generic parameter.**  Over the field
`ℚ(v)` of rational functions, at the parameter `q = v`, for a datum of finite type and a reduced
word `w`: if the root `γ_r` of a position `r` is a simple root `α_j`, then the root vectors `E_γ`
and `F_γ` at that position are the generators `E_j` and `F_j` themselves, the multiple of
`uq_rootVector_eq_smul_of_wordRoot_eq_single` being `1`. -/
theorem uq_rootVector_eq_of_wordRoot_eq_single_ratFunc {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsFiniteType) {w : List I} (hw : C.IsReducedWord w)
    (r : Fin w.length) {j : I} (hj : C.wordRoot w r = Finsupp.single j 1) :
    Uq.posRootVector (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) C w r =
        Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C) j ∧
      Uq.negRootVector (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) C w r =
        Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C) j := by
  have hbar : Units.map (ratFuncBar : RatFunc ℚ →* RatFunc ℚ) LusztigFree.vParameter =
      Units.mk0 RatFunc.X RatFunc.X_ne_zero := by
    apply Units.ext
    rw [Units.coe_map]
    show ratFuncBar ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ : (RatFunc ℚ)ˣ) =
      (RatFunc.X : RatFunc ℚ)
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, map_inv₀, ratFuncBar_X, inv_inv]
  exact ⟨Uq.posRootVector_eq_E_of_ringHom ratFuncBar hbar hC hw r hj,
    Uq.negRootVector_eq_F_of_ringHom ratFuncBar hbar hC hw r hj⟩

end generic

section vectorRep

open Finsupp RootVectorSample

/-- The values on the generators of the vector representation of `U_q(𝔰𝔩₃)` at `q = 2`: the
`E_i` and `F_i` are the matrix units above and below the diagonal, and `K_0`, `K_1` are diagonal
with entries `2, 1/2, 1` and `1, 2, 1/2`. -/
def IsVectorRep (φ : Uq ℚ (Units.mk0 2 two_ne_zero) (RootDatum.rootLattice (CartanDatum.typeA 2))
    →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ) : Prop :=
  (fun i => φ (Uq.E ℚ (Units.mk0 2 two_ne_zero) (RootDatum.rootLattice (CartanDatum.typeA 2)) i)) =
      ![!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 1; 0, 0, 0]] ∧
    (fun i =>
      φ (Uq.F ℚ (Units.mk0 2 two_ne_zero) (RootDatum.rootLattice (CartanDatum.typeA 2)) i)) =
      ![!![0, 0, 0; 1, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 0; 0, 1, 0]] ∧
    (fun i => φ (Uq.K ℚ (Units.mk0 2 two_ne_zero) (RootDatum.rootLattice (CartanDatum.typeA 2))
      (single i 1))) =
      ![!![2, 0, 0; 0, 1 / 2, 0; 0, 0, 1], !![1, 0, 0; 0, 2, 0; 0, 0, 1 / 2]] ∧
    (fun i => φ (Uq.K ℚ (Units.mk0 2 two_ne_zero) (RootDatum.rootLattice (CartanDatum.typeA 2))
      (single i (-1)))) =
      ![!![1 / 2, 0, 0; 0, 2, 0; 0, 0, 1], !![1, 0, 0; 0, 1 / 2, 0; 0, 0, 2]]

/-- There is a representation of `U_q(𝔰𝔩₃)` at `q = 2` with the values of the vector
representation on the generators, so the tests below are not empty; in it the root vector `E_γ`
of the word `[0, 1, 0]` at position `0` is the matrix of the generator `E_0`. -/
theorem exists_isVectorRep :
    ∃ φ, IsVectorRep φ ∧
      φ (Uq.posRootVector ℚ (Units.mk0 2 two_ne_zero) (CartanDatum.typeA 2) [0, 1, 0]
        ⟨0, by decide⟩) = !![0, 1, 0; 0, 0, 0; 0, 0, 0] := by
  obtain ⟨φ, hφ⟩ := Sl3Vector.exists_algHom_two
  refine ⟨φ, hφ, ?_⟩
  rw [uq_posRootVector_zero]
  exact congrFun hφ.1 0

/-- In every representation of `U_q(𝔰𝔩₃)` with the values of the vector representation on the
generators, the root vector `E_γ` of the word `[0, 1, 0]` at position `1`, whose root is
`α_0 + α_1`, is the matrix unit that raises the third basis vector to the first. -/
theorem uq_posRootVector_vectorRep_010_1 (φ : Uq ℚ (Units.mk0 2 two_ne_zero)
    (RootDatum.rootLattice (CartanDatum.typeA 2)) →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ)
    (hφ : IsVectorRep φ) :
    φ (Uq.posRootVector ℚ (Units.mk0 2 two_ne_zero) (CartanDatum.typeA 2) [0, 1, 0]
      ⟨1, by decide⟩) = !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
  rw [map_uq_posRootVector, hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2]
  exact rootVectorE_vec_010_1

/-- In every such representation the root vector `E_γ` of the word `[0, 1, 0]` at position `2`,
whose root is the simple root `α_1`, is the matrix of the generator `E_1`. -/
theorem uq_posRootVector_vectorRep_010_2 (φ : Uq ℚ (Units.mk0 2 two_ne_zero)
    (RootDatum.rootLattice (CartanDatum.typeA 2)) →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ)
    (hφ : IsVectorRep φ) :
    φ (Uq.posRootVector ℚ (Units.mk0 2 two_ne_zero) (CartanDatum.typeA 2) [0, 1, 0]
      ⟨2, by decide⟩) = !![0, 0, 0; 0, 0, 1; 0, 0, 0] := by
  rw [map_uq_posRootVector, hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2]
  exact rootVectorE_vec_010_2

/-- In every such representation the root vector `F_γ` of the word `[0, 1, 0]` at position `1`,
whose root is `α_0 + α_1`, is the matrix unit that lowers the first basis vector to the
third. -/
theorem uq_negRootVector_vectorRep_010_1 (φ : Uq ℚ (Units.mk0 2 two_ne_zero)
    (RootDatum.rootLattice (CartanDatum.typeA 2)) →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ)
    (hφ : IsVectorRep φ) :
    φ (Uq.negRootVector ℚ (Units.mk0 2 two_ne_zero) (CartanDatum.typeA 2) [0, 1, 0]
      ⟨1, by decide⟩) = !![0, 0, 0; 0, 0, 0; 1, 0, 0] := by
  rw [map_uq_negRootVector, hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2]
  exact rootVectorF_vec_010_1

/-- In every such representation the root vector `F_γ` of the word `[0, 1, 0]` at position `2`
is the matrix of the generator `F_1`. -/
theorem uq_negRootVector_vectorRep_010_2 (φ : Uq ℚ (Units.mk0 2 two_ne_zero)
    (RootDatum.rootLattice (CartanDatum.typeA 2)) →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ)
    (hφ : IsVectorRep φ) :
    φ (Uq.negRootVector ℚ (Units.mk0 2 two_ne_zero) (CartanDatum.typeA 2) [0, 1, 0]
      ⟨2, by decide⟩) = !![0, 0, 0; 0, 0, 0; 0, 1, 0] := by
  rw [map_uq_negRootVector, hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2]
  exact rootVectorF_vec_010_2

/-- For the other reduced word `[1, 0, 1]` the root vector `E_γ` of `α_0 + α_1` is another
multiple of the same matrix unit: the root vectors depend on the reduced word. -/
theorem uq_posRootVector_vectorRep_101_1 (φ : Uq ℚ (Units.mk0 2 two_ne_zero)
    (RootDatum.rootLattice (CartanDatum.typeA 2)) →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ)
    (hφ : IsVectorRep φ) :
    φ (Uq.posRootVector ℚ (Units.mk0 2 two_ne_zero) (CartanDatum.typeA 2) [1, 0, 1]
      ⟨1, by decide⟩) = !![0, 0, -1 / 2; 0, 0, 0; 0, 0, 0] := by
  rw [map_uq_posRootVector, hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2]
  exact rootVectorE_vec_101_1

end vectorRep

section hAdic

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : PowerSeries k)

/-- At position `0` the root vector `E_γ` of `U_h(𝔤)` is the generator of the first letter. -/
theorem uh_posRootVector_zero (i : I) (w : List I) :
    UhB.posRootVector k C t (i :: w) ⟨0, Nat.succ_pos _⟩ = UhB.E k C t i :=
  rootVectorE_zero _ C _ _ _ _ i w

/-- At position `0` the root vector `F_γ` of `U_h(𝔤)` is the generator of the first letter. -/
theorem uh_negRootVector_zero (i : I) (w : List I) :
    UhB.negRootVector k C t (i :: w) ⟨0, Nat.succ_pos _⟩ = UhB.F k C t i :=
  rootVectorF_zero _ C _ _ _ _ i w

/-- In `U_h(𝔤)`, for a word beginning with `i`, `j` with `a i j = -1`, the second root vector is
`T_i (E_j) = E_i E_j - v_i⁻¹ E_j E_i`, where `v_i = e^{d_i t h}`. -/
theorem uh_posRootVector_one {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1) (w : List I) :
    UhB.posRootVector k C t (i :: j :: w) ⟨1, by simp⟩ =
      UhB.E k C t i * UhB.E k C t j -
        (((UhB.q k t ^ C.d i)⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) •
          (UhB.E k C t j * UhB.E k C t i) :=
  rootVectorE_one_of_cartan_eq_neg_one _ C _ _ _ _ hij h w

/-- In `U_h(𝔤)`, for a word beginning with `i`, `j` with `a i j = -1`, the second root vector
`F_γ` is `T_i (F_j) = F_j F_i - v_i F_i F_j`, where `v_i = e^{d_i t h}`. -/
theorem uh_negRootVector_one {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1) (w : List I) :
    UhB.negRootVector k C t (i :: j :: w) ⟨1, by simp⟩ =
      UhB.F k C t j * UhB.F k C t i -
        ((UhB.q k t ^ C.d i : (PowerSeries k)ˣ) : PowerSeries k) •
          (UhB.F k C t i * UhB.F k C t j) :=
  rootVectorF_one_of_cartan_eq_neg_one _ C _ _ _ _ hij h w

/-- In `U_h(𝔤)` the second root vector of the word `[i, i]` is `T_i (E_i) = -F_i K_i`, with
`K_i` the exponential of the algebra. -/
theorem uh_posRootVector_self (i : I) :
    UhB.posRootVector k C t [i, i] ⟨1, by simp⟩ =
      -(UhB.F k C t i * (UhB.K k C t i : UhB k C t)) := by
  simp [UhB.posRootVector, rootVectorE, braidSubst]

/-- In `U_h(𝔤)` the second root vector `F_γ` of the word `[i, i]` is
`T_i (F_i) = -K_i⁻¹ E_i`. -/
theorem uh_negRootVector_self (i : I) :
    UhB.negRootVector k C t [i, i] ⟨1, by simp⟩ =
      -((((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * UhB.E k C t i) := by
  simp [UhB.negRootVector, rootVectorF, braidSubst]

/-- `T_i (T_j (E_i)) = E_j` in `U_h(𝔤)`: for `a i j = a j i = -1` the root vector `E_γ` at the
last position of the word `[i, j, i]`, whose root is the simple root `α_j`, is the generator
`E_j`. -/
theorem uh_posRootVector_two_of_cartan_eq_neg_one {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -1) (h' : C.cartan j i = -1) :
    UhB.posRootVector k C t [i, j, i] ⟨2, by simp⟩ = UhB.E k C t j :=
  UhB.rootVectorE_triple_theta k C t hij h h'

/-- `T_i (T_j (F_i)) = F_j` in `U_h(𝔤)`: for `a i j = a j i = -1` the root vector `F_γ` at the
last position of the word `[i, j, i]` is the generator `F_j`. -/
theorem uh_negRootVector_two_of_cartan_eq_neg_one {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -1) (h' : C.cartan j i = -1) :
    UhB.negRootVector k C t [i, j, i] ⟨2, by simp⟩ = UhB.F k C t j :=
  UhB.rootVectorF_triple_theta k C t hij h h'

/-- An algebra map out of `U_h(𝔤)` sends the root vector `E_γ` to the value of the iterated
substitutions at the images of the generators and of the exponentials `K_i`, `K_i⁻¹`. -/
theorem map_uh_posRootVector {B : Type*} [Ring B] [Algebra (PowerSeries k) B]
    (ψ : UhB k C t →ₐ[PowerSeries k] B) (w : List I) (r : Fin w.length) :
    ψ (UhB.posRootVector k C t w r) =
      rootVectorE (UhB.q k t) C (fun i => ψ (UhB.E k C t i)) (fun i => ψ (UhB.F k C t i))
        (fun i => ψ (UhB.K k C t i : UhB k C t))
        (fun i => ψ (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) w r :=
  map_rootVectorE ψ _ C _ _ _ _ w r

/-- An algebra map out of `U_h(𝔤)` sends the root vector `F_γ` to the value of the iterated
substitutions at the images of the generators and of the exponentials `K_i`, `K_i⁻¹`. -/
theorem map_uh_negRootVector {B : Type*} [Ring B] [Algebra (PowerSeries k) B]
    (ψ : UhB k C t →ₐ[PowerSeries k] B) (w : List I) (r : Fin w.length) :
    ψ (UhB.negRootVector k C t w r) =
      rootVectorF (UhB.q k t) C (fun i => ψ (UhB.E k C t i)) (fun i => ψ (UhB.F k C t i))
        (fun i => ψ (UhB.K k C t i : UhB k C t))
        (fun i => ψ (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) w r :=
  map_rootVectorF ψ _ C _ _ _ _ w r

/-- In `U_h(𝔤)`, for a word beginning with `i`, `j` with `a i j = 0`, the second root vector is
the generator: `T_i (E_j) = E_j` when the two simple roots are orthogonal. -/
theorem uh_posRootVector_one_of_cartan_eq_zero {i j : I} (hij : j ≠ i) (h : C.cartan i j = 0)
    (w : List I) :
    UhB.posRootVector k C t (i :: j :: w) ⟨1, by simp⟩ = UhB.E k C t j := by
  simp [UhB.posRootVector, rootVectorE, braidSubst, hij, h, dividedPower_zero]

/-- In `U_h(𝔤)`, for a word beginning with `i`, `j` with `a i j = 0`, the second root vector
`F_γ` is the generator: `T_i (F_j) = F_j` when the two simple roots are orthogonal. -/
theorem uh_negRootVector_one_of_cartan_eq_zero {i j : I} (hij : j ≠ i) (h : C.cartan i j = 0)
    (w : List I) :
    UhB.negRootVector k C t (i :: j :: w) ⟨1, by simp⟩ = UhB.F k C t j := by
  simp [UhB.negRootVector, rootVectorF, braidSubst, hij, h, dividedPower_zero]

/-- In `U_h(𝔤)`, for a word beginning with `i`, `j` with `a i j = -2`, the second root vector
is `T_i (E_j) = E_i^(2) E_j - v_i⁻¹ E_i E_j E_i + v_i⁻² E_j E_i^(2)`, with the divided square
`E_i^(2) = E_i² / [2]!` at `v_i = e^{d_i t h}`. -/
theorem uh_posRootVector_one_of_cartan_eq_neg_two {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -2) (w : List I) :
    UhB.posRootVector k C t (i :: j :: w) ⟨1, by simp⟩ =
      dividedPowerB (UhB.q k t ^ C.d i) (UhB.E k C t i) 2 * UhB.E k C t j -
        (((UhB.q k t ^ C.d i)⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) •
          (UhB.E k C t i * UhB.E k C t j * UhB.E k C t i) +
        ((((UhB.q k t ^ C.d i)⁻¹) ^ 2 : (PowerSeries k)ˣ) : PowerSeries k) •
          (UhB.E k C t j * dividedPowerB (UhB.q k t ^ C.d i) (UhB.E k C t i) 2) := by
  simp [UhB.posRootVector, rootVectorE, braidSubst, hij, h, Finset.sum_range_succ,
    dividedPower_zero, dividedPower_one, map_dividedPower_of_commRing, sub_eq_add_neg, zpow_neg]

/-- In `U_h(𝔤)`, for a word beginning with `i`, `j` with `a i j = -2`, the second root vector
`F_γ` is `T_i (F_j) = F_j F_i^(2) - v_i F_i F_j F_i + v_i² F_i^(2) F_j`. -/
theorem uh_negRootVector_one_of_cartan_eq_neg_two {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -2) (w : List I) :
    UhB.negRootVector k C t (i :: j :: w) ⟨1, by simp⟩ =
      UhB.F k C t j * dividedPowerB (UhB.q k t ^ C.d i) (UhB.F k C t i) 2 -
        ((UhB.q k t ^ C.d i : (PowerSeries k)ˣ) : PowerSeries k) •
          (UhB.F k C t i * UhB.F k C t j * UhB.F k C t i) +
        (((UhB.q k t ^ C.d i) ^ 2 : (PowerSeries k)ˣ) : PowerSeries k) •
          (dividedPowerB (UhB.q k t ^ C.d i) (UhB.F k C t i) 2 * UhB.F k C t j) := by
  simp [UhB.negRootVector, rootVectorF, braidSubst, hij, h, Finset.sum_range_succ,
    dividedPower_zero, dividedPower_one, map_dividedPower_of_commRing, sub_eq_add_neg]

/-- In `U_h(𝔤)` the third root vector of the word `[i, i, i]` is
`T_i (T_i (E_i)) = K_i⁻¹ E_i K_i⁻¹`. -/
theorem uh_posRootVector_self_self (i : I) :
    UhB.posRootVector k C t [i, i, i] ⟨2, by simp⟩ =
      (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * UhB.E k C t i *
        (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  simp [UhB.posRootVector, rootVectorE, braidSubst, C.cartan_diag, pow_two, mul_assoc]

/-- In `U_h(𝔤)` the third root vector `F_γ` of the word `[i, i, i]` is
`T_i (T_i (F_i)) = K_i F_i K_i`. -/
theorem uh_negRootVector_self_self (i : I) :
    UhB.negRootVector k C t [i, i, i] ⟨2, by simp⟩ =
      (UhB.K k C t i : UhB k C t) * UhB.F k C t i * (UhB.K k C t i : UhB k C t) := by
  simp [UhB.negRootVector, rootVectorF, braidSubst, C.cartan_diag, pow_two, mul_assoc]

/-- Only the letters up to position `r` act: the root vector `E_γ` of `U_h(𝔤)` at a position
of `w` does not change when the word `w` is continued by a word `w'`. -/
theorem uh_posRootVector_append (w w' : List I) (r : Fin w.length) :
    UhB.posRootVector k C t (w ++ w') ⟨r, by simp; omega⟩ = UhB.posRootVector k C t w r := by
  have hr := r.2
  simp [UhB.posRootVector, rootVectorE, List.take_append_of_le_length hr.le,
    List.getElem_append_left hr]

/-- Only the letters up to position `r` act: the root vector `F_γ` of `U_h(𝔤)` at a position
of `w` does not change when the word `w` is continued by a word `w'`. -/
theorem uh_negRootVector_append (w w' : List I) (r : Fin w.length) :
    UhB.negRootVector k C t (w ++ w') ⟨r, by simp; omega⟩ = UhB.negRootVector k C t w r := by
  have hr := r.2
  simp [UhB.negRootVector, rootVectorF, List.take_append_of_le_length hr.le,
    List.getElem_append_left hr]

/-! ### Cartan weights, dependence on the word, braid operators -/

omit [DecidableEq I] in
/-- The elements of `U_h(𝔤)` of weight `μ` in the root lattice for the adjoint action of the
Cartan generators: `H_i x - x H_i = ⟨α_i^∨, μ⟩ x` for all `i`, where
`⟨α_i^∨, μ⟩ = ∑_j μ_j a i j`. -/
def uhWeightSpace (μ : I →₀ ℤ) : Submodule (PowerSeries k) (UhB k C t) where
  carrier := {x | ∀ i, UhB.H k C t i * x - x * UhB.H k C t i =
    (μ.sum fun j n => n * C.cartan i j) • x}
  add_mem' := fun {x y} hx hy i => by
    rw [mul_add, add_mul, add_sub_add_comm, hx i, hy i, smul_add]
  zero_mem' := fun i => by simp
  smul_mem' := fun c x hx i => by
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hx i, smul_comm]

omit [DecidableEq I] in
/-- The weight spaces of `U_h(𝔤)` form a grading by the root lattice: `1` has weight `0` and
weights add under products. -/
instance uhWeightSpace_gradedMonoid : SetLike.GradedMonoid (uhWeightSpace k C t) where
  one_mem := fun i => by simp
  mul_mem := fun {μ ν x y} hx hy i => by
    have h1 : UhB.H k C t i * (x * y) - x * y * UhB.H k C t i =
        (UhB.H k C t i * x - x * UhB.H k C t i) * y +
          x * (UhB.H k C t i * y - y * UhB.H k C t i) := by noncomm_ring
    rw [h1, hx i, hy i, smul_mul_assoc, mul_smul_comm, ← add_smul]
    congr 1
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)]

omit [DecidableEq I] in
/-- The generator `E_j` of `U_h(𝔤)` has weight the simple root `α_j`. -/
theorem uh_E_mem_uhWeightSpace (j : I) :
    UhB.E k C t j ∈ uhWeightSpace k C t (Finsupp.single j 1) := fun i => by
  rw [UhB.H_mul_E_sub, Finsupp.sum_single_index (by simp), one_mul]

omit [DecidableEq I] in
/-- The generator `F_j` of `U_h(𝔤)` has weight `-α_j`. -/
theorem uh_F_mem_uhWeightSpace (j : I) :
    UhB.F k C t j ∈ uhWeightSpace k C t (-Finsupp.single j 1) := fun i => by
  rw [UhB.H_mul_F_sub, ← neg_smul, ← Finsupp.single_neg, Finsupp.sum_single_index (by simp),
    neg_one_mul]

omit [DecidableEq I] in
/-- The elements `K_j` of `U_h(𝔤)` have weight `0`. -/
theorem uh_K_mem_uhWeightSpace (j : I) :
    (UhB.K k C t j : UhB k C t) ∈ uhWeightSpace k C t 0 := fun i => by
  rw [Finsupp.sum_zero_index, zero_smul, sub_eq_zero]
  exact (UhB.K_commute_H k C t j i).symm.eq

omit [DecidableEq I] in
/-- The elements `K_j⁻¹` of `U_h(𝔤)` have weight `0`. -/
theorem uh_K_inv_mem_uhWeightSpace (j : I) :
    (((UhB.K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t) ∈ uhWeightSpace k C t 0 := fun i => by
  rw [Finsupp.sum_zero_index, zero_smul, sub_eq_zero]
  exact (UhB.K_commute_H k C t j i).units_inv_left.symm.eq

/-- The Cartan weight of the root vectors of `U_h(𝔤)`: for every word `w`, position `r` and
index `i`, `H_i E_γ - E_γ H_i = ⟨α_i^∨, γ_r⟩ E_γ`, where `γ_r` is the root of position `r` and
`⟨α_i^∨, γ⟩ = ∑_j γ_j a i j`: the source's `|E_γ| = γ`. -/
theorem uh_posRootVector_weight (w : List I) (r : Fin w.length) (i : I) :
    UhB.H k C t i * UhB.posRootVector k C t w r - UhB.posRootVector k C t w r * UhB.H k C t i =
      ((C.wordRoot w r).sum fun j n => n * C.cartan i j) • UhB.posRootVector k C t w r :=
  rootVectorE_mem_graded (UhB.q k t) C (uhWeightSpace k C t) (UhB.E k C t) (UhB.F k C t)
    (fun i => (UhB.K k C t i : UhB k C t)) (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ))
    (uh_E_mem_uhWeightSpace k C t) (uh_F_mem_uhWeightSpace k C t)
    (uh_K_mem_uhWeightSpace k C t) (uh_K_inv_mem_uhWeightSpace k C t) w r i

/-- The Cartan weight of the root vectors `F_γ` of `U_h(𝔤)`: for every word `w`, position `r`
and index `i`, `H_i F_γ - F_γ H_i = -⟨α_i^∨, γ_r⟩ F_γ`: the source's `|F_γ| = -γ`. -/
theorem uh_negRootVector_weight (w : List I) (r : Fin w.length) (i : I) :
    UhB.H k C t i * UhB.negRootVector k C t w r - UhB.negRootVector k C t w r * UhB.H k C t i =
      (-((C.wordRoot w r).sum fun j n => n * C.cartan i j)) • UhB.negRootVector k C t w r := by
  have h : UhB.H k C t i * UhB.negRootVector k C t w r -
      UhB.negRootVector k C t w r * UhB.H k C t i =
      ((-C.wordRoot w r).sum fun j n => n * C.cartan i j) • UhB.negRootVector k C t w r :=
    rootVectorF_mem_graded (UhB.q k t) C (uhWeightSpace k C t) (UhB.E k C t) (UhB.F k C t)
      (fun i => (UhB.K k C t i : UhB k C t)) (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ))
      (uh_E_mem_uhWeightSpace k C t) (uh_F_mem_uhWeightSpace k C t)
      (uh_K_mem_uhWeightSpace k C t) (uh_K_inv_mem_uhWeightSpace k C t) w r i
  rw [h, Finsupp.sum_neg_index (fun _ => by simp)]
  congr 1
  simp [Finsupp.sum]

/-- The root vectors depend on the word: in `U_h(𝔰𝔩₃)` the root vectors `E_γ` of the root
`α_0 + α_1`, which is the root of position `1` of both longest words `[0, 1, 0]` and
`[1, 0, 1]`, are different elements: `E_0 E_1 - v⁻¹ E_1 E_0` and `E_1 E_0 - v⁻¹ E_0 E_1`. -/
theorem uh_posRootVector_typeA2_ne (t : PowerSeries ℚ) :
    (CartanDatum.typeA 2).wordRoot [0, 1, 0] ⟨1, by decide⟩ =
        (CartanDatum.typeA 2).wordRoot [1, 0, 1] ⟨1, by decide⟩ ∧
      UhB.posRootVector ℚ (CartanDatum.typeA 2) t [0, 1, 0] ⟨1, by decide⟩ ≠
        UhB.posRootVector ℚ (CartanDatum.typeA 2) t [1, 0, 1] ⟨1, by decide⟩ := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [CartanDatum.wordRoot, CartanDatum.wordProd]
    ext i
    fin_cases i <;>
      simp [CartanDatum.rootLatticeReflection, CartanDatum.typeA, CartanMatrix.A] <;> decide
  rw [uh_posRootVector_one ℚ (CartanDatum.typeA 2) t (i := 0) (j := 1) (by decide) (by decide)
      [0],
    uh_posRootVector_one ℚ (CartanDatum.typeA 2) t (i := 1) (j := 0) (by decide) (by decide)
      [1]] at h
  have h1 := congrArg (UhB.vectorRepA2 ℚ t) h
  simp only [map_sub, map_mul, map_smul, UhB.vectorRepA2_E_zero, UhB.vectorRepA2_E_one] at h1
  have h2 := congrFun (congrFun h1 0) 2
  simp [Matrix.mul_apply, Matrix.single] at h2
  have hd : (CartanDatum.typeA 2).d 1 = 1 := rfl
  have h3 : (UhB.q ℚ t : PowerSeries ℚ) * ((UhB.q ℚ t)⁻¹ : (PowerSeries ℚ)ˣ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [hd, pow_one, ← neg_eq_iff_eq_neg] at h2
  rw [← h2, mul_neg, mul_one] at h3
  have h4 := congrArg (PowerSeries.coeff 0) h3
  rw [map_neg, UhB.q_coeff_zero] at h4
  norm_num at h4

/-- The same for the root vectors `F_γ`: in `U_h(𝔰𝔩₃)` the root vectors `F_γ` of the root
`α_0 + α_1` for the two longest words `[0, 1, 0]` and `[1, 0, 1]`, which are
`F_1 F_0 - v F_0 F_1` and `F_0 F_1 - v F_1 F_0`, are different elements. -/
theorem uh_negRootVector_typeA2_ne (t : PowerSeries ℚ) :
    UhB.negRootVector ℚ (CartanDatum.typeA 2) t [0, 1, 0] ⟨1, by decide⟩ ≠
      UhB.negRootVector ℚ (CartanDatum.typeA 2) t [1, 0, 1] ⟨1, by decide⟩ := by
  intro h
  rw [uh_negRootVector_one ℚ (CartanDatum.typeA 2) t (i := 0) (j := 1) (by decide) (by decide)
      [0],
    uh_negRootVector_one ℚ (CartanDatum.typeA 2) t (i := 1) (j := 0) (by decide) (by decide)
      [1]] at h
  have h1 := congrArg (UhB.vectorRepA2 ℚ t) h
  simp only [map_sub, map_mul, map_smul, UhB.vectorRepA2_F_zero, UhB.vectorRepA2_F_one] at h1
  have h2 := congrFun (congrFun h1 2) 0
  simp [Matrix.mul_apply, Matrix.single] at h2
  have hd : (CartanDatum.typeA 2).d 1 = 1 := rfl
  rw [hd, pow_one] at h2
  have h4 := congrArg (PowerSeries.coeff 0) h2
  rw [map_neg, UhB.q_coeff_zero] at h4
  norm_num at h4

/-- Lusztig's values, on the generators `E_j`, `F_j` and on the elements `K_j`, `K_j⁻¹` of
`U_h(𝔤)`, of a family of algebra endomorphisms `T_i` of `U_h(𝔤)`: `T_i (E_i) = -F_i K_i`,
`T_i (F_i) = -K_i⁻¹ E_i`, `T_i (K_j) = K_j K_i^(-a i j)`, `T_i (K_j⁻¹) = K_j⁻¹ K_i^(a i j)`
and, for `j ≠ i` and `r = -a i j`,
`T_i (E_j) = ∑_{s=0}^{r} (-1)^s v_i^(-s) E_i^(r-s) E_j E_i^(s)` and
`T_i (F_j) = ∑_{s=0}^{r} (-1)^s v_i^s F_i^(s) F_j F_i^(r-s)`, with divided powers at
`v_i = v ^ d i` for the parameter `v = e^{t h}`. -/
def IsUhBraidFamily (T : I → UhB k C t →ₐ[PowerSeries k] UhB k C t) : Prop :=
  (∀ i, T i (UhB.E k C t i) = -(UhB.F k C t i * (UhB.K k C t i : UhB k C t))) ∧
    (∀ i, T i (UhB.F k C t i) =
      -((((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * UhB.E k C t i)) ∧
    (∀ i j, j ≠ i → T i (UhB.E k C t j) =
      ∑ s ∈ Finset.range ((-C.cartan i j).toNat + 1),
        ((-1 : PowerSeries k) ^ s *
            (((UhB.q k t ^ C.d i) ^ (-(s : ℤ)) : (PowerSeries k)ˣ) : PowerSeries k)) •
          (dividedPowerB (UhB.q k t ^ C.d i) (UhB.E k C t i) ((-C.cartan i j).toNat - s) *
            UhB.E k C t j * dividedPowerB (UhB.q k t ^ C.d i) (UhB.E k C t i) s)) ∧
    (∀ i j, j ≠ i → T i (UhB.F k C t j) =
      ∑ s ∈ Finset.range ((-C.cartan i j).toNat + 1),
        ((-1 : PowerSeries k) ^ s *
            (((UhB.q k t ^ C.d i) ^ (s : ℤ) : (PowerSeries k)ˣ) : PowerSeries k)) •
          (dividedPowerB (UhB.q k t ^ C.d i) (UhB.F k C t i) s * UhB.F k C t j *
            dividedPowerB (UhB.q k t ^ C.d i) (UhB.F k C t i) ((-C.cartan i j).toNat - s))) ∧
    (∀ i j, T i (UhB.K k C t j : UhB k C t) =
      (UhB.K k C t j : UhB k C t) * (UhB.K k C t i : UhB k C t) ^ (-C.cartan i j).toNat *
        (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) ^ (C.cartan i j).toNat) ∧
    ∀ i j, T i (((UhB.K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
      (((UhB.K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t) *
          (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) ^ (-C.cartan i j).toNat *
        (UhB.K k C t i : UhB k C t) ^ (C.cartan i j).toNat

/-- **The root vectors of `U_h(𝔤)` through braid operators.**  For every family of algebra
endomorphisms `T_i` of `U_h(𝔤)` with Lusztig's values on the generators and on the `K_j`, the
root vectors at position `r` of every word `w` are the iterated images
`T_(w_0) (T_(w_1) (⋯ T_(w_(r-1)) (E_(w_r))))` and `T_(w_0) (T_(w_1) (⋯ T_(w_(r-1)) (F_(w_r))))`
of the generators, as in the source. -/
theorem uh_rootVector_eq_foldr_of_isUhBraidFamily
    (T : I → UhB k C t →ₐ[PowerSeries k] UhB k C t) (hT : IsUhBraidFamily k C t T) (w : List I)
    (r : Fin w.length) :
    UhB.posRootVector k C t w r =
        (w.take r).foldr (fun i x => T i x) (UhB.E k C t (w.get r)) ∧
      UhB.negRootVector k C t w r =
        (w.take r).foldr (fun i x => T i x) (UhB.F k C t (w.get r)) :=
  rootVector_eq_foldr (UhB.q k t) C (UhB.E k C t) (UhB.F k C t)
    (fun i => (UhB.K k C t i : UhB k C t)) (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) T
    hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.1 hT.2.2.2.2.2 w r

end hAdic

section rootVectorsNegTwo

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]
  (v : kˣ) (C : CartanDatum I) (e f g ginv : I → B)

/-- For a word beginning with `i`, `j` with `a i j = -2` the second root vector is
`T_i (E_j) = E_i^(2) E_j - v_i⁻¹ E_i E_j E_i + v_i⁻² E_j E_i^(2)`, with divided squares at
`v_i = v ^ d i`. -/
theorem rootVectorE_one_of_cartan_eq_neg_two {i j : I} (hij : j ≠ i) (h : C.cartan i j = -2)
    (w : List I) :
    rootVectorE v C e f g ginv (i :: j :: w) ⟨1, by simp⟩ =
      dividedPowerB (v ^ C.d i) (e i) 2 * e j - (((v ^ C.d i)⁻¹ : kˣ) : k) • (e i * e j * e i) +
        ((((v ^ C.d i)⁻¹) ^ 2 : kˣ) : k) • (e j * dividedPowerB (v ^ C.d i) (e i) 2) := by
  simp [rootVectorE, braidSubst, hij, h, Finset.sum_range_succ,
    dividedPower_zero, dividedPower_one, lift_dividedPower, sub_eq_add_neg, zpow_neg]

/-- For a word beginning with `i`, `j` with `a i j = -2` the second root vector `F_γ` is
`T_i (F_j) = F_j F_i^(2) - v_i F_i F_j F_i + v_i² F_i^(2) F_j`. -/
theorem rootVectorF_one_of_cartan_eq_neg_two {i j : I} (hij : j ≠ i) (h : C.cartan i j = -2)
    (w : List I) :
    rootVectorF v C e f g ginv (i :: j :: w) ⟨1, by simp⟩ =
      f j * dividedPowerB (v ^ C.d i) (f i) 2 - ((v ^ C.d i : kˣ) : k) • (f i * f j * f i) +
        (((v ^ C.d i) ^ 2 : kˣ) : k) • (dividedPowerB (v ^ C.d i) (f i) 2 * f j) := by
  simp [rootVectorF, braidSubst, hij, h, Finset.sum_range_succ,
    dividedPower_zero, dividedPower_one, lift_dividedPower, sub_eq_add_neg]

end rootVectorsNegTwo

section hAdicInverse

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : PowerSeries k)

/-- At position `0` the root vector `E_γ` of `U_h(𝔤)` for the inverse parameter is the generator
of the first letter. -/
theorem uh_posRootVectorInv_zero (i : I) (w : List I) :
    UhB.posRootVectorInv k C t (i :: w) ⟨0, Nat.succ_pos _⟩ = UhB.E k C t i :=
  rootVectorE_zero _ C _ _ _ _ i w

/-- At position `0` the root vector `F_γ` of `U_h(𝔤)` for the inverse parameter is the generator
of the first letter. -/
theorem uh_negRootVectorInv_zero (i : I) (w : List I) :
    UhB.negRootVectorInv k C t (i :: w) ⟨0, Nat.succ_pos _⟩ = UhB.F k C t i :=
  rootVectorF_zero _ C _ _ _ _ i w

/-- For a word beginning with `i`, `j` with `a i j = 0` the second root vector for the inverse
parameter is the generator `E_j`. -/
theorem uh_posRootVectorInv_one_of_cartan_eq_zero {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = 0) (w : List I) :
    UhB.posRootVectorInv k C t (i :: j :: w) ⟨1, by simp⟩ = UhB.E k C t j := by
  simp [UhB.posRootVectorInv, rootVectorE, braidSubst_symbolE_of_cartan_eq_zero _ _ hij h]

/-- For a word beginning with `i`, `j` with `a i j = 0` the second root vector `F_γ` for the
inverse parameter is the generator `F_j`. -/
theorem uh_negRootVectorInv_one_of_cartan_eq_zero {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = 0) (w : List I) :
    UhB.negRootVectorInv k C t (i :: j :: w) ⟨1, by simp⟩ = UhB.F k C t j := by
  simp [UhB.negRootVectorInv, rootVectorF, braidSubst_symbolF_of_cartan_eq_zero _ _ hij h]

/-- For a word beginning with `i`, `j` with `a i j = -1` the second root vector for the inverse
parameter is `E_i E_j - v_i E_j E_i` with `v_i = e^{d_i t h}`: the coefficient of
`UhB.posRootVector` is `v_i⁻¹`. -/
theorem uh_posRootVectorInv_one {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1) (w : List I) :
    UhB.posRootVectorInv k C t (i :: j :: w) ⟨1, by simp⟩ =
      UhB.E k C t i * UhB.E k C t j -
        ((UhB.q k t ^ C.d i : (PowerSeries k)ˣ) : PowerSeries k) •
          (UhB.E k C t j * UhB.E k C t i) := by
  rw [UhB.posRootVectorInv, rootVectorE_one_of_cartan_eq_neg_one _ C _ _ _ _ hij h w,
    UhB.q_neg_eq, inv_pow, inv_inv]

/-- For a word beginning with `i`, `j` with `a i j = -1` the second root vector `F_γ` for the
inverse parameter is `F_j F_i - v_i⁻¹ F_i F_j` with `v_i = e^{d_i t h}`: the coefficient of
`UhB.negRootVector` is `v_i`. -/
theorem uh_negRootVectorInv_one {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1) (w : List I) :
    UhB.negRootVectorInv k C t (i :: j :: w) ⟨1, by simp⟩ =
      UhB.F k C t j * UhB.F k C t i -
        (((UhB.q k t ^ C.d i)⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) •
          (UhB.F k C t i * UhB.F k C t j) := by
  rw [UhB.negRootVectorInv, rootVectorF_one_of_cartan_eq_neg_one _ C _ _ _ _ hij h w,
    UhB.q_neg_eq, inv_pow]

/-- The second root vector for the inverse parameter of the word `[i, i]` is `-F_i K_i⁻¹`:
`K_i⁻¹` stands in the place of `K_i`. -/
theorem uh_posRootVectorInv_self (i : I) :
    UhB.posRootVectorInv k C t [i, i] ⟨1, by simp⟩ =
      -(UhB.F k C t i * (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) := by
  simp [UhB.posRootVectorInv, rootVectorE, braidSubst]

/-- The second root vector `F_γ` for the inverse parameter of the word `[i, i]` is `-K_i E_i`:
`K_i` stands in the place of `K_i⁻¹`. -/
theorem uh_negRootVectorInv_self (i : I) :
    UhB.negRootVectorInv k C t [i, i] ⟨1, by simp⟩ =
      -((UhB.K k C t i : UhB k C t) * UhB.E k C t i) := by
  simp [UhB.negRootVectorInv, rootVectorF, braidSubst]

/-- For a word beginning with `i`, `j` with `a i j = -2` the second root vector for the inverse
parameter is `E_i^(2) E_j - v_i E_i E_j E_i + v_i² E_j E_i^(2)` with `v_i = e^{d_i t h}` and the
divided square `E_i^(2) = E_i² / [2]!` at `v_i`. -/
theorem uh_posRootVectorInv_one_of_cartan_eq_neg_two {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -2) (w : List I) :
    UhB.posRootVectorInv k C t (i :: j :: w) ⟨1, by simp⟩ =
      dividedPowerB (UhB.q k t ^ C.d i) (UhB.E k C t i) 2 * UhB.E k C t j -
        ((UhB.q k t ^ C.d i : (PowerSeries k)ˣ) : PowerSeries k) •
          (UhB.E k C t i * UhB.E k C t j * UhB.E k C t i) +
        (((UhB.q k t ^ C.d i) ^ 2 : (PowerSeries k)ˣ) : PowerSeries k) •
          (UhB.E k C t j * dividedPowerB (UhB.q k t ^ C.d i) (UhB.E k C t i) 2) := by
  have hdp : dividedPowerB (UhB.q k t ^ C.d i)⁻¹ (UhB.E k C t i) 2 =
      dividedPowerB (UhB.q k t ^ C.d i) (UhB.E k C t i) 2 := by
    rw [dividedPowerB, dividedPowerB, qFactorial_inv]
  rw [UhB.posRootVectorInv, rootVectorE_one_of_cartan_eq_neg_two _ C _ _ _ _ hij h w,
    UhB.q_neg_eq, inv_pow, inv_inv, hdp]

/-- For a word beginning with `i`, `j` with `a i j = -2` the second root vector `F_γ` for the
inverse parameter is `F_j F_i^(2) - v_i⁻¹ F_i F_j F_i + v_i⁻² F_i^(2) F_j` with
`v_i = e^{d_i t h}`. -/
theorem uh_negRootVectorInv_one_of_cartan_eq_neg_two {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -2) (w : List I) :
    UhB.negRootVectorInv k C t (i :: j :: w) ⟨1, by simp⟩ =
      UhB.F k C t j * dividedPowerB (UhB.q k t ^ C.d i) (UhB.F k C t i) 2 -
        (((UhB.q k t ^ C.d i)⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) •
          (UhB.F k C t i * UhB.F k C t j * UhB.F k C t i) +
        ((((UhB.q k t ^ C.d i)⁻¹) ^ 2 : (PowerSeries k)ˣ) : PowerSeries k) •
          (dividedPowerB (UhB.q k t ^ C.d i) (UhB.F k C t i) 2 * UhB.F k C t j) := by
  have hdp : dividedPowerB (UhB.q k t ^ C.d i)⁻¹ (UhB.F k C t i) 2 =
      dividedPowerB (UhB.q k t ^ C.d i) (UhB.F k C t i) 2 := by
    rw [dividedPowerB, dividedPowerB, qFactorial_inv]
  rw [UhB.negRootVectorInv, rootVectorF_one_of_cartan_eq_neg_two _ C _ _ _ _ hij h w,
    UhB.q_neg_eq, inv_pow, hdp]

/-- The third root vector for the inverse parameter of the word `[i, i, i]` is `K_i E_i K_i`. -/
theorem uh_posRootVectorInv_self_self (i : I) :
    UhB.posRootVectorInv k C t [i, i, i] ⟨2, by simp⟩ =
      (UhB.K k C t i : UhB k C t) * UhB.E k C t i * (UhB.K k C t i : UhB k C t) := by
  simp [UhB.posRootVectorInv, rootVectorE, braidSubst, C.cartan_diag, pow_two, mul_assoc]

/-- The third root vector `F_γ` for the inverse parameter of the word `[i, i, i]` is
`K_i⁻¹ F_i K_i⁻¹`. -/
theorem uh_negRootVectorInv_self_self (i : I) :
    UhB.negRootVectorInv k C t [i, i, i] ⟨2, by simp⟩ =
      (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * UhB.F k C t i *
        (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  simp [UhB.negRootVectorInv, rootVectorF, braidSubst, C.cartan_diag, pow_two, mul_assoc]

/-- An algebra map out of `U_h(𝔤)` sends the root vector `E_γ` for the inverse parameter to the
value of the iterated substitutions at `e^{-t h}`, at the images of the generators, with the
image of `K_i⁻¹` in the place of `K_i`. -/
theorem map_uh_posRootVectorInv {B : Type*} [Ring B] [Algebra (PowerSeries k) B]
    (ψ : UhB k C t →ₐ[PowerSeries k] B) (w : List I) (r : Fin w.length) :
    ψ (UhB.posRootVectorInv k C t w r) =
      rootVectorE (UhB.q k (-t)) C (fun i => ψ (UhB.E k C t i)) (fun i => ψ (UhB.F k C t i))
        (fun i => ψ (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
        (fun i => ψ (UhB.K k C t i : UhB k C t)) w r :=
  map_rootVectorE ψ _ C _ _ _ _ w r

/-- An algebra map out of `U_h(𝔤)` sends the root vector `F_γ` for the inverse parameter to the
value of the iterated substitutions at `e^{-t h}`, at the images of the generators, with the
image of `K_i⁻¹` in the place of `K_i`. -/
theorem map_uh_negRootVectorInv {B : Type*} [Ring B] [Algebra (PowerSeries k) B]
    (ψ : UhB k C t →ₐ[PowerSeries k] B) (w : List I) (r : Fin w.length) :
    ψ (UhB.negRootVectorInv k C t w r) =
      rootVectorF (UhB.q k (-t)) C (fun i => ψ (UhB.E k C t i)) (fun i => ψ (UhB.F k C t i))
        (fun i => ψ (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
        (fun i => ψ (UhB.K k C t i : UhB k C t)) w r :=
  map_rootVectorF ψ _ C _ _ _ _ w r

/-- In the vector representation of `U_h(𝔰𝔩₃)` the second root vector for the inverse parameter
of the word `[1, 0]` acts by `-v e_(02)`, `v = e^{t h}`. -/
theorem vectorRepA2_uh_posRootVectorInv_10_1 :
    UhB.vectorRepA2 k t (UhB.posRootVectorInv k (CartanDatum.typeA 2) t [1, 0] ⟨1, by simp⟩) =
      -(((UhB.q k t : (PowerSeries k)ˣ) : PowerSeries k) • Matrix.single 0 2 1) := by
  have hc : (CartanDatum.typeA 2).cartan 1 0 = -1 := by decide
  have hd : (CartanDatum.typeA 2).d 1 = 1 := rfl
  rw [uh_posRootVectorInv_one k _ t (i := 1) (j := 0) (by decide) hc [], map_sub, map_smul,
    map_mul, map_mul, UhB.vectorRepA2_E_zero, UhB.vectorRepA2_E_one, hd, pow_one]
  simp

/-- In the vector representation of `U_h(𝔰𝔩₃)` the second root vector `F_γ` for the inverse
parameter of the word `[1, 0]` acts by `-v⁻¹ e_(20)`, `v = e^{t h}`. -/
theorem vectorRepA2_uh_negRootVectorInv_10_1 :
    UhB.vectorRepA2 k t (UhB.negRootVectorInv k (CartanDatum.typeA 2) t [1, 0] ⟨1, by simp⟩) =
      -((((UhB.q k t)⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) • Matrix.single 2 0 1) := by
  have hc : (CartanDatum.typeA 2).cartan 1 0 = -1 := by decide
  have hd : (CartanDatum.typeA 2).d 1 = 1 := rfl
  rw [uh_negRootVectorInv_one k _ t (i := 1) (j := 0) (by decide) hc [], map_sub, map_smul,
    map_mul, map_mul, UhB.vectorRepA2_F_zero, UhB.vectorRepA2_F_one, hd, pow_one]
  simp

/-- The root vector of a simple root is the generator: for `a i j = a j i = -1` the third root
vector for the inverse parameter of the word `[i, j, i]` is `E_j`, as `s_i s_j (α_i) = α_j`. -/
theorem uh_posRootVectorInv_two_of_cartan_eq_neg_one {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -1) (h' : C.cartan j i = -1) :
    UhB.posRootVectorInv k C t [i, j, i] ⟨2, by simp⟩ = UhB.E k C t j :=
  UhB.rootVectorE_triple k C t hij h h'

/-- For `a i j = a j i = -1` the third root vector `F_γ` for the inverse parameter of the word
`[i, j, i]` is the generator `F_j`. -/
theorem uh_negRootVectorInv_two_of_cartan_eq_neg_one {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -1) (h' : C.cartan j i = -1) :
    UhB.negRootVectorInv k C t [i, j, i] ⟨2, by simp⟩ = UhB.F k C t j :=
  UhB.rootVectorF_triple k C t hij h h'

/-- The isomorphism `E, F, H ↦ E, F, H` onto the algebra at the parameter `-t` carries the root
vector `E_γ` for the inverse parameter to the root vector `E_γ` of that algebra. -/
theorem negHom_uh_posRootVectorInv (w : List I) (r : Fin w.length) :
    UhB.negHom k C t (UhB.posRootVectorInv k C t w r) = UhB.posRootVector k C (-t) w r := by
  rw [UhB.posRootVectorInv, map_rootVectorE]
  simp only [UhB.negHom_E, UhB.negHom_F, UhB.negHom_K, UhB.negHom_K_inv]
  rfl

/-- The isomorphism `E, F, H ↦ E, F, H` onto the algebra at the parameter `-t` carries the root
vector `F_γ` for the inverse parameter to the root vector `F_γ` of that algebra. -/
theorem negHom_uh_negRootVectorInv (w : List I) (r : Fin w.length) :
    UhB.negHom k C t (UhB.negRootVectorInv k C t w r) = UhB.negRootVector k C (-t) w r := by
  rw [UhB.negRootVectorInv, map_rootVectorF]
  simp only [UhB.negHom_E, UhB.negHom_F, UhB.negHom_K, UhB.negHom_K_inv]
  rfl

/-- The same link read in `U_h(𝔤)` at `t`: the root vector `E_γ` for the inverse parameter is the
image of the root vector of the algebra at `-t` under the isomorphism that fixes the
generators. -/
theorem uh_posRootVectorInv_eq_negHomSymm (w : List I) (r : Fin w.length) :
    UhB.posRootVectorInv k C t w r = UhB.negHomSymm k C t (UhB.posRootVector k C (-t) w r) := by
  rw [← negHom_uh_posRootVectorInv, UhB.negHomSymm_negHom]

/-- The same link read in `U_h(𝔤)` at `t`, for `F_γ`. -/
theorem uh_negRootVectorInv_eq_negHomSymm (w : List I) (r : Fin w.length) :
    UhB.negRootVectorInv k C t w r = UhB.negHomSymm k C t (UhB.negRootVector k C (-t) w r) := by
  rw [← negHom_uh_negRootVectorInv, UhB.negHomSymm_negHom]

/-- The Cartan weight of the root vectors `E_β` of `U_h(𝔤)` for the inverse parameter: for
every word `w`, position `r` and index `i`, `H_i E_β - E_β H_i = ⟨α_i^∨, β_r⟩ E_β`, where
`β_r` is the root of position `r` and `⟨α_i^∨, β⟩ = ∑_j β_j a i j`, as for the root vectors at
the parameter itself. -/
theorem uh_posRootVectorInv_weight (w : List I) (r : Fin w.length) (i : I) :
    UhB.H k C t i * UhB.posRootVectorInv k C t w r -
        UhB.posRootVectorInv k C t w r * UhB.H k C t i =
      ((C.wordRoot w r).sum fun j n => n * C.cartan i j) • UhB.posRootVectorInv k C t w r :=
  rootVectorE_mem_graded (UhB.q k (-t)) C (uhWeightSpace k C t) (UhB.E k C t) (UhB.F k C t)
    (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) (fun i => (UhB.K k C t i : UhB k C t))
    (uh_E_mem_uhWeightSpace k C t) (uh_F_mem_uhWeightSpace k C t)
    (uh_K_inv_mem_uhWeightSpace k C t) (uh_K_mem_uhWeightSpace k C t) w r i

/-- The Cartan weight of the root vectors `F_β` of `U_h(𝔤)` for the inverse parameter: for
every word `w`, position `r` and index `i`, `H_i F_β - F_β H_i = -⟨α_i^∨, β_r⟩ F_β`. -/
theorem uh_negRootVectorInv_weight (w : List I) (r : Fin w.length) (i : I) :
    UhB.H k C t i * UhB.negRootVectorInv k C t w r -
        UhB.negRootVectorInv k C t w r * UhB.H k C t i =
      (-((C.wordRoot w r).sum fun j n => n * C.cartan i j)) •
        UhB.negRootVectorInv k C t w r := by
  have h : UhB.H k C t i * UhB.negRootVectorInv k C t w r -
      UhB.negRootVectorInv k C t w r * UhB.H k C t i =
      ((-C.wordRoot w r).sum fun j n => n * C.cartan i j) •
        UhB.negRootVectorInv k C t w r :=
    rootVectorF_mem_graded (UhB.q k (-t)) C (uhWeightSpace k C t) (UhB.E k C t) (UhB.F k C t)
      (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) (fun i => (UhB.K k C t i : UhB k C t))
      (uh_E_mem_uhWeightSpace k C t) (uh_F_mem_uhWeightSpace k C t)
      (uh_K_inv_mem_uhWeightSpace k C t) (uh_K_mem_uhWeightSpace k C t) w r i
  rw [h, Finsupp.sum_neg_index (fun _ => by simp)]
  congr 1
  simp [Finsupp.sum]

end hAdicInverse

section hAdicRelations

/-- The quantum Serre expression of exponent `2`:
`x² y - (v + v⁻¹) x y x + y x²`. -/
theorem qSerre_two {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (v : Rˣ) (x y : A) :
    qSerre R v 2 x y =
      x * x * y - ((v : R) + ((v⁻¹ : Rˣ) : R)) • (x * y * x) + y * x * x := by
  simp [qSerre, Finset.sum_range_succ, qBinomial, pow_two, mul_assoc]
  module

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : PowerSeries k)

/-- In `U_h(𝔤)`, for a word beginning with `i`, `j` with `a i j = -3`, as in type `G₂`, the
second root vector is
`T_i (E_j) = E_i^(3) E_j - v_i⁻¹ E_i^(2) E_j E_i + v_i⁻² E_i E_j E_i^(2) - v_i⁻³ E_j E_i^(3)`. -/
theorem uh_posRootVector_one_of_cartan_eq_neg_three {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -3) (w : List I) :
    UhB.posRootVector k C t (i :: j :: w) ⟨1, by simp⟩ =
      dividedPowerB (UhB.q k t ^ C.d i) (UhB.E k C t i) 3 * UhB.E k C t j -
        (((UhB.q k t ^ C.d i)⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) •
          (dividedPowerB (UhB.q k t ^ C.d i) (UhB.E k C t i) 2 * UhB.E k C t j * UhB.E k C t i) +
        ((((UhB.q k t ^ C.d i)⁻¹) ^ 2 : (PowerSeries k)ˣ) : PowerSeries k) •
          (UhB.E k C t i * UhB.E k C t j * dividedPowerB (UhB.q k t ^ C.d i) (UhB.E k C t i) 2) -
        ((((UhB.q k t ^ C.d i)⁻¹) ^ 3 : (PowerSeries k)ˣ) : PowerSeries k) •
          (UhB.E k C t j * dividedPowerB (UhB.q k t ^ C.d i) (UhB.E k C t i) 3) := by
  have h3 : ((-1 : PowerSeries k)) ^ 3 = -1 := by norm_num
  simp [UhB.posRootVector, rootVectorE, braidSubst, hij, h, Finset.sum_range_succ,
    dividedPower_zero, dividedPower_one, map_dividedPower_of_commRing, sub_eq_add_neg, zpow_neg,
    h3]

/-- In `U_h(𝔤)`, for a word beginning with `i`, `j` with `a i j = -3`, the second root vector
`F_γ` is
`T_i (F_j) = F_j F_i^(3) - v_i F_i F_j F_i^(2) + v_i² F_i^(2) F_j F_i - v_i³ F_i^(3) F_j`. -/
theorem uh_negRootVector_one_of_cartan_eq_neg_three {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -3) (w : List I) :
    UhB.negRootVector k C t (i :: j :: w) ⟨1, by simp⟩ =
      UhB.F k C t j * dividedPowerB (UhB.q k t ^ C.d i) (UhB.F k C t i) 3 -
        ((UhB.q k t ^ C.d i : (PowerSeries k)ˣ) : PowerSeries k) •
          (UhB.F k C t i * UhB.F k C t j * dividedPowerB (UhB.q k t ^ C.d i) (UhB.F k C t i) 2) +
        (((UhB.q k t ^ C.d i) ^ 2 : (PowerSeries k)ˣ) : PowerSeries k) •
          (dividedPowerB (UhB.q k t ^ C.d i) (UhB.F k C t i) 2 * UhB.F k C t j * UhB.F k C t i) -
        (((UhB.q k t ^ C.d i) ^ 3 : (PowerSeries k)ˣ) : PowerSeries k) •
          (dividedPowerB (UhB.q k t ^ C.d i) (UhB.F k C t i) 3 * UhB.F k C t j) := by
  have h3 : ((-1 : PowerSeries k)) ^ 3 = -1 := by norm_num
  simp [UhB.negRootVector, rootVectorF, braidSubst, hij, h, Finset.sum_range_succ,
    dividedPower_zero, dividedPower_one, map_dividedPower_of_commRing, sub_eq_add_neg, h3]

/-- The quantum Serre relation as a commutation rule for a root vector: in `U_h(𝔤)`, for a word
beginning with `i`, `j` with `a i j = -1`, the second root vector `E_γ = T_i (E_j)`, of the root
`γ = α_i + α_j`, satisfies `E_i E_γ = v_i E_γ E_i`. -/
theorem uh_posRootVector_one_mul_comm {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (w : List I) :
    UhB.E k C t i * UhB.posRootVector k C t (i :: j :: w) ⟨1, by simp⟩ =
      ((UhB.q k t ^ C.d i : (PowerSeries k)ˣ) : PowerSeries k) •
        (UhB.posRootVector k C t (i :: j :: w) ⟨1, by simp⟩ * UhB.E k C t i) := by
  have hS := UhB.qSerre_E k C t (Ne.symm hij) (i := i) (j := j)
  have hexp : C.serreExp i j = 2 := by simp [CartanDatum.serreExp, h]
  have hv : ((UhB.q k t ^ C.d i : (PowerSeries k)ˣ) : PowerSeries k) *
      (((UhB.q k t ^ C.d i)⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [hexp, qSerre_two] at hS
  rw [uh_posRootVector_one k C t hij h w, ← sub_eq_zero, ← hS]
  simp only [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc, smul_smul, hv, one_smul,
    mul_assoc, add_smul]
  abel

/-- The quantum Serre relation as a commutation rule for a root vector: in `U_h(𝔤)`, for a word
beginning with `i`, `j` with `a i j = -1`, the second root vector `F_γ = T_i (F_j)` satisfies
`F_i F_γ = v_i F_γ F_i`. -/
theorem uh_negRootVector_one_mul_comm {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (w : List I) :
    UhB.F k C t i * UhB.negRootVector k C t (i :: j :: w) ⟨1, by simp⟩ =
      ((UhB.q k t ^ C.d i : (PowerSeries k)ˣ) : PowerSeries k) •
        (UhB.negRootVector k C t (i :: j :: w) ⟨1, by simp⟩ * UhB.F k C t i) := by
  have hS := congrArg (fun x => -(((UhB.q k t ^ C.d i : (PowerSeries k)ˣ) : PowerSeries k) • x))
    (UhB.qSerre_F k C t (Ne.symm hij) (i := i) (j := j))
  have hexp : C.serreExp i j = 2 := by simp [CartanDatum.serreExp, h]
  have hv : ((UhB.q k t ^ C.d i : (PowerSeries k)ˣ) : PowerSeries k) *
      (((UhB.q k t ^ C.d i)⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  simp only [hexp, qSerre_two, smul_zero, neg_zero] at hS
  rw [uh_negRootVector_one k C t hij h w, ← sub_eq_zero, ← hS]
  simp only [mul_sub, sub_mul, smul_sub, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, hv,
    one_smul, mul_assoc, add_smul]
  abel

/-- The commutator of a root vector with a generator `F_i`: in `U_h(𝔤)`, for a word beginning
with `i`, `j` with `a i j = -1`, the second root vector `E_γ = T_i (E_j)` satisfies
`E_γ F_i - F_i E_γ = -E_j K_i⁻¹`. -/
theorem uh_posRootVector_one_mul_F_sub {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (w : List I) :
    UhB.posRootVector k C t (i :: j :: w) ⟨1, by simp⟩ * UhB.F k C t i -
        UhB.F k C t i * UhB.posRootVector k C t (i :: j :: w) ⟨1, by simp⟩ =
      -(UhB.E k C t j * (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) := by
  have h1 := UhB.inv_smul_E_mul_comm_sub k C t h (i := i) (j := j)
  have h2 := UhB.E_mul_F_of_ne k C t hij (i := j) (j := i)
  rw [uh_posRootVector_one k C t hij h w, ← h1]
  simp only [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc, mul_assoc, h2]
  rw [← mul_assoc (UhB.F k C t i) (UhB.E k C t j), ← h2]
  simp only [mul_assoc]
  abel

/-- The commutator of a generator `E_i` with a root vector: in `U_h(𝔤)`, for a word beginning
with `i`, `j` with `a i j = -1`, the second root vector `F_γ = T_i (F_j)` satisfies
`E_i F_γ - F_γ E_i = -v_i F_j K_i`. -/
theorem uh_negRootVector_one_E_mul_sub {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (w : List I) :
    UhB.E k C t i * UhB.negRootVector k C t (i :: j :: w) ⟨1, by simp⟩ -
        UhB.negRootVector k C t (i :: j :: w) ⟨1, by simp⟩ * UhB.E k C t i =
      -(((UhB.q k t ^ C.d i : (PowerSeries k)ˣ) : PowerSeries k) •
        (UhB.F k C t j * (UhB.K k C t i : UhB k C t))) := by
  have h1 := UhB.smul_comm_mul_F_sub_eq_smul_mul_K k C t h (i := i) (j := j)
  have h2 := UhB.E_mul_F_of_ne k C t (Ne.symm hij) (i := i) (j := j)
  rw [uh_negRootVector_one k C t hij h w, ← h1]
  simp only [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc, mul_assoc, h2]
  rw [← mul_assoc (UhB.E k C t i) (UhB.F k C t j), h2]
  simp only [mul_assoc]
  abel

end hAdicRelations

section hAdicInverseRelations

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : PowerSeries k)

/-- The quantum Serre relation as a commutation rule for a root vector for the inverse
parameter: in `U_h(𝔤)`, for a word beginning with `i`, `j` with `a i j = -1`, the second root
vector `E_γ` for the inverse parameter satisfies `E_i E_γ = v_i⁻¹ E_γ E_i`, where the root
vector `UhB.posRootVector` has the factor `v_i`. -/
theorem uh_posRootVectorInv_one_mul_comm {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (w : List I) :
    UhB.E k C t i * UhB.posRootVectorInv k C t (i :: j :: w) ⟨1, by simp⟩ =
      (((UhB.q k t ^ C.d i)⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) •
        (UhB.posRootVectorInv k C t (i :: j :: w) ⟨1, by simp⟩ * UhB.E k C t i) := by
  have h1 := congrArg (UhB.negHomSymm k C t) (uh_posRootVector_one_mul_comm k C (-t) hij h w)
  rwa [map_mul, map_smul, map_mul, UhB.negHomSymm_E, ← uh_posRootVectorInv_eq_negHomSymm,
    UhB.q_neg_eq, inv_pow] at h1

/-- The quantum Serre relation as a commutation rule for a root vector for the inverse
parameter: in `U_h(𝔤)`, for a word beginning with `i`, `j` with `a i j = -1`, the second root
vector `F_γ` for the inverse parameter satisfies `F_i F_γ = v_i⁻¹ F_γ F_i`. -/
theorem uh_negRootVectorInv_one_mul_comm {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (w : List I) :
    UhB.F k C t i * UhB.negRootVectorInv k C t (i :: j :: w) ⟨1, by simp⟩ =
      (((UhB.q k t ^ C.d i)⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) •
        (UhB.negRootVectorInv k C t (i :: j :: w) ⟨1, by simp⟩ * UhB.F k C t i) := by
  have h1 := congrArg (UhB.negHomSymm k C t) (uh_negRootVector_one_mul_comm k C (-t) hij h w)
  rwa [map_mul, map_smul, map_mul, UhB.negHomSymm_F, ← uh_negRootVectorInv_eq_negHomSymm,
    UhB.q_neg_eq, inv_pow] at h1

/-- The commutator of a root vector for the inverse parameter with a generator `F_i`: in
`U_h(𝔤)`, for a word beginning with `i`, `j` with `a i j = -1`, the second root vector `E_γ` for
the inverse parameter satisfies `E_γ F_i - F_i E_γ = -E_j K_i`, where the root vector
`UhB.posRootVector` has `K_i⁻¹`. -/
theorem uh_posRootVectorInv_one_mul_F_sub {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (w : List I) :
    UhB.posRootVectorInv k C t (i :: j :: w) ⟨1, by simp⟩ * UhB.F k C t i -
        UhB.F k C t i * UhB.posRootVectorInv k C t (i :: j :: w) ⟨1, by simp⟩ =
      -(UhB.E k C t j * (UhB.K k C t i : UhB k C t)) := by
  have h1 := congrArg (UhB.negHomSymm k C t) (uh_posRootVector_one_mul_F_sub k C (-t) hij h w)
  rwa [map_sub, map_mul, map_mul, map_neg, map_mul, UhB.negHomSymm_F, UhB.negHomSymm_E,
    UhB.negHomSymm_K_inv, ← uh_posRootVectorInv_eq_negHomSymm] at h1

/-- The commutator of a generator `E_i` with a root vector for the inverse parameter: in
`U_h(𝔤)`, for a word beginning with `i`, `j` with `a i j = -1`, the second root vector `F_γ` for
the inverse parameter satisfies `E_i F_γ - F_γ E_i = -v_i⁻¹ F_j K_i⁻¹`. -/
theorem uh_negRootVectorInv_one_E_mul_sub {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (w : List I) :
    UhB.E k C t i * UhB.negRootVectorInv k C t (i :: j :: w) ⟨1, by simp⟩ -
        UhB.negRootVectorInv k C t (i :: j :: w) ⟨1, by simp⟩ * UhB.E k C t i =
      -((((UhB.q k t ^ C.d i)⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) •
        (UhB.F k C t j * (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))) := by
  have h1 := congrArg (UhB.negHomSymm k C t) (uh_negRootVector_one_E_mul_sub k C (-t) hij h w)
  rwa [map_sub, map_mul, map_mul, map_neg, map_smul, map_mul, UhB.negHomSymm_F, UhB.negHomSymm_E,
    UhB.negHomSymm_K, ← uh_negRootVectorInv_eq_negHomSymm, UhB.q_neg_eq, inv_pow] at h1

end hAdicInverseRelations

section hAdicCoroot

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : PowerSeries k)

omit [DecidableEq I] in
/-- The pairing of the root lattice with a simple coroot in coordinates:
`⟨γ, α_i^∨⟩ = ∑_j γ_j a i j`. -/
theorem simpleCoroot_eq_sum (i : I) (γ : I →₀ ℤ) :
    C.simpleCoroot i γ = γ.sum fun j n => n * C.cartan i j := by
  rw [CartanDatum.simpleCoroot, Finsupp.liftAddHom_apply]
  exact Finsupp.sum_congr fun j _ => by rw [zmultiplesHom_apply, smul_eq_mul]

/-- The weight of the root vectors `E_γ` of `U_h(𝔤)` through the simple coroots: for every
word and position, `H_i E_γ - E_γ H_i = ⟨γ_r, α_i^∨⟩ E_γ` with the pairing `simpleCoroot` of
the reflections of the root lattice (`uh_posRootVector_weight` in that form). -/
theorem uh_H_mul_posRootVector_sub (i : I) (w : List I) (r : Fin w.length) :
    UhB.H k C t i * UhB.posRootVector k C t w r - UhB.posRootVector k C t w r * UhB.H k C t i =
      C.simpleCoroot i (C.wordRoot w r) • UhB.posRootVector k C t w r := by
  rw [uh_posRootVector_weight, simpleCoroot_eq_sum]

/-- The weight of the root vectors `F_γ` of `U_h(𝔤)` through the simple coroots: for every
word and position, `H_i F_γ - F_γ H_i = -⟨γ_r, α_i^∨⟩ F_γ` (`uh_negRootVector_weight` in that
form). -/
theorem uh_H_mul_negRootVector_sub (i : I) (w : List I) (r : Fin w.length) :
    UhB.H k C t i * UhB.negRootVector k C t w r - UhB.negRootVector k C t w r * UhB.H k C t i =
      -(C.simpleCoroot i (C.wordRoot w r) • UhB.negRootVector k C t w r) := by
  rw [uh_negRootVector_weight, simpleCoroot_eq_sum, neg_smul]

end hAdicCoroot

section quantizedMore

open Finsupp RootVectorSample

variable {I : Type*} [DecidableEq I] (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)

/-- In `U_q(𝔤)` the third root vector `F_γ` of the word `[i, i, i]` is
`T_i (T_i (F_i)) = K_i F_i K_i`. -/
theorem uq_negRootVector_self_self (i : I) :
    Uq.negRootVector k q C [i, i, i] ⟨2, by simp⟩ =
      Uq.K k q (RootDatum.rootLattice C) (single i 1) *
        Uq.F k q (RootDatum.rootLattice C) i *
        Uq.K k q (RootDatum.rootLattice C) (single i 1) := by
  simp [Uq.negRootVector, rootVectorF, braidSubst, C.cartan_diag, pow_two, ← mul_assoc,
    Uq.K_mul_K]

/-- The letters after a position do not act: in `U_q(𝔤)` the root vector `F_γ` at a position of
a word `w` is also the root vector at that position of every longer word `w ++ w'`. -/
theorem uq_negRootVector_append (w w' : List I) (r : Fin w.length) :
    Uq.negRootVector k q C (w ++ w')
        ⟨r, by rw [List.length_append]; exact Nat.lt_add_right _ r.2⟩ =
      Uq.negRootVector k q C w r := by
  simp only [Uq.negRootVector, rootVectorF, List.get_eq_getElem]
  rw [List.take_append_of_le_length r.2.le, List.getElem_append_left r.2]

/-- For the other reduced word `[1, 0, 1]` the root vector `F_γ` of `α_0 + α_1` in the vector
representation of `U_q(𝔰𝔩₃)` at `q = 2` is another multiple of the same matrix unit. -/
theorem rootVectorF_vec_101_1 :
    rootVectorF two (CartanDatum.typeA 2) vecE vecF vecK vecKinv [1, 0, 1] ⟨1, by decide⟩ =
      !![0, 0, 0; 0, 0, 0; -2, 0, 0] := by
  simp [rootVectorF, braidSubst, dividedPowerB, qFactorial, qInt, Finset.sum_range_succ,
    CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A, two, vecE, vecF, vecK, vecKinv,
    pow_succ, Matrix.smul_of, Matrix.of_add_of]
  ext i
  fin_cases i <;> rfl

/-- In every representation of `U_q(𝔰𝔩₃)` with the values of the vector representation on the
generators, the root vector `F_γ` of `α_0 + α_1` for the other reduced word `[1, 0, 1]` is `-2`
times the matrix unit found for `[0, 1, 0]`: the root vectors `F_γ` depend on the reduced
word. -/
theorem uq_negRootVector_vectorRep_101_1 (φ : Uq ℚ (Units.mk0 2 two_ne_zero)
    (RootDatum.rootLattice (CartanDatum.typeA 2)) →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ)
    (hφ : IsVectorRep φ) :
    φ (Uq.negRootVector ℚ (Units.mk0 2 two_ne_zero) (CartanDatum.typeA 2) [1, 0, 1]
      ⟨1, by decide⟩) = !![0, 0, 0; 0, 0, 0; -2, 0, 0] := by
  rw [map_uq_negRootVector, hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2]
  exact rootVectorF_vec_101_1

end quantizedMore

section signs

open TensorProduct

variable {I : Type*} (k : Type*) [CommRing k]

/-- The substitution on the free algebra on the four families of symbols that multiplies the
symbols for `E_j` and `F_j` by a scalar `c j` and fixes the symbols for `K_j` and `K_j⁻¹`. -/
noncomputable def signSubst (c : I → k) :
    FreeAlgebra k (I ⊕ I ⊕ I ⊕ I) →ₐ[k] FreeAlgebra k (I ⊕ I ⊕ I ⊕ I) :=
  FreeAlgebra.lift k (Sum.elim (fun j => c j • FreeAlgebra.ι k (Sum.inl j))
    (Sum.elim (fun j => c j • FreeAlgebra.ι k (Sum.inr (Sum.inl j)))
      (Sum.elim (fun j => FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j))))
        (fun j => FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j)))))))

variable {k}

/-- The sign substitution multiplies the symbol for `E_j` by `c j`. -/
theorem signSubst_symbolE (c : I → k) (j : I) :
    signSubst k c (FreeAlgebra.ι k (Sum.inl j)) = c j • FreeAlgebra.ι k (Sum.inl j) := by
  simp [signSubst]

/-- The sign substitution multiplies the symbol for `F_j` by `c j`. -/
theorem signSubst_symbolF (c : I → k) (j : I) :
    signSubst k c (FreeAlgebra.ι k (Sum.inr (Sum.inl j))) =
      c j • FreeAlgebra.ι k (Sum.inr (Sum.inl j)) := by
  simp [signSubst]

/-- The sign substitution fixes the symbol for `K_j`. -/
theorem signSubst_symbolK (c : I → k) (j : I) :
    signSubst k c (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j)))) =
      FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j))) := by
  simp [signSubst]

/-- The sign substitution fixes the symbol for `K_j⁻¹`. -/
theorem signSubst_symbolKinv (c : I → k) (j : I) :
    signSubst k c (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j)))) =
      FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j))) := by
  simp [signSubst]

/-- The sign substitution on a divided power of the symbol for `E_j`. -/
theorem signSubst_dividedPower_symbolE (c : I → k) (u : kˣ) (j : I) (n : ℕ) :
    signSubst k c (dividedPowerB u (FreeAlgebra.ι k (Sum.inl j)) n) =
      c j ^ n • dividedPowerB u (FreeAlgebra.ι k (Sum.inl j)) n := by
  rw [map_dividedPower_of_commRing, signSubst_symbolE, dividedPowerB, dividedPowerB, smul_pow,
    smul_comm]

/-- The sign substitution on a divided power of the symbol for `F_j`. -/
theorem signSubst_dividedPower_symbolF (c : I → k) (u : kˣ) (j : I) (n : ℕ) :
    signSubst k c (dividedPowerB u (FreeAlgebra.ι k (Sum.inr (Sum.inl j))) n) =
      c j ^ n • dividedPowerB u (FreeAlgebra.ι k (Sum.inr (Sum.inl j))) n := by
  rw [map_dividedPower_of_commRing, signSubst_symbolF, dividedPowerB, dividedPowerB, smul_pow,
    smul_comm]

variable [DecidableEq I]

/-- A sign substitution passes through the substitution `braidSubst` of `T_i`, the scalars
`c j` becoming `c j * c i ^ (-a i j)`: the scalars of the reflected weight. -/
theorem signSubst_comp_braidSubst (v : kˣ) (C : CartanDatum I) (i : I) (c : I → k) :
    (signSubst k c).comp (braidSubst k v C i) =
      (braidSubst k v C i).comp
        (signSubst k fun j => c j * c i ^ (-C.cartan i j).toNat) := by
  refine FreeAlgebra.hom_ext (funext fun x => ?_)
  rcases x with j | j | j | j
  · simp only [Function.comp_apply, AlgHom.coe_comp, signSubst_symbolE, map_smul]
    by_cases hj : j = i
    · subst hj
      simp [braidSubst, C.cartan_diag, signSubst_symbolF, signSubst_symbolK]
    · simp only [braidSubst, FreeAlgebra.lift_ι_apply, Sum.elim_inl, hj, if_false, map_sum,
        map_smul, map_mul, signSubst_dividedPower_symbolE, signSubst_symbolE, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' : s ≤ (-C.cartan i j).toNat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1
      have hpow : c i ^ (-C.cartan i j).toNat =
          c i ^ ((-C.cartan i j).toNat - s) * c i ^ s := by
        rw [← pow_add, Nat.sub_add_cancel hs']
      rw [hpow]
      ring
  · simp only [Function.comp_apply, AlgHom.coe_comp, signSubst_symbolF, map_smul]
    by_cases hj : j = i
    · subst hj
      simp [braidSubst, C.cartan_diag, signSubst_symbolE, signSubst_symbolKinv]
    · simp only [braidSubst, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr, hj, if_false,
        map_sum, map_smul, map_mul, signSubst_dividedPower_symbolF, signSubst_symbolF,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' : s ≤ (-C.cartan i j).toNat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1
      have hpow : c i ^ (-C.cartan i j).toNat =
          c i ^ ((-C.cartan i j).toNat - s) * c i ^ s := by
        rw [← pow_add, Nat.sub_add_cancel hs']
      rw [hpow]
      ring
  · simp [signSubst_symbolK, signSubst_symbolKinv, braidSubst]
  · simp [signSubst_symbolK, signSubst_symbolKinv, braidSubst]

/-- A sign substitution with signs `c j = ±1` multiplies the symbols of the root vectors `E_γ`
and `F_γ` of a position by one and the same sign. -/
theorem exists_signSubst_foldr_braidSubst (v : kˣ) (C : CartanDatum I) (l : List I) (j : I)
    (c : I → k) (hc : ∀ j, c j = 1 ∨ c j = -1) :
    ∃ ε : k, (ε = 1 ∨ ε = -1) ∧
      signSubst k c (l.foldr (fun i x => braidSubst k v C i x) (FreeAlgebra.ι k (Sum.inl j))) =
        ε • l.foldr (fun i x => braidSubst k v C i x) (FreeAlgebra.ι k (Sum.inl j)) ∧
      signSubst k c (l.foldr (fun i x => braidSubst k v C i x)
          (FreeAlgebra.ι k (Sum.inr (Sum.inl j)))) =
        ε • l.foldr (fun i x => braidSubst k v C i x)
          (FreeAlgebra.ι k (Sum.inr (Sum.inl j))) := by
  induction l generalizing c with
  | nil => exact ⟨c j, hc j, signSubst_symbolE c j, signSubst_symbolF c j⟩
  | cons i l ih =>
    have hc' : ∀ j, c j * c i ^ (-C.cartan i j).toNat = 1 ∨
        c j * c i ^ (-C.cartan i j).toNat = -1 := by
      intro j
      rcases hc j with h1 | h1 <;> rcases hc i with h2 | h2 <;>
        rcases neg_one_pow_eq_or k (-C.cartan i j).toNat with h3 | h3 <;> simp [h1, h2, h3]
    obtain ⟨ε, hε, hE, hF⟩ := ih (fun j => c j * c i ^ (-C.cartan i j).toNat) hc'
    refine ⟨ε, hε, ?_, ?_⟩
    · rw [List.foldr_cons, ← AlgHom.comp_apply, signSubst_comp_braidSubst, AlgHom.comp_apply,
        hE, map_smul]
    · rw [List.foldr_cons, ← AlgHom.comp_apply, signSubst_comp_braidSubst, AlgHom.comp_apply,
        hF, map_smul]

/-- Along every word the substitutions `braidSubst`, Lusztig's `T''_{i,1}`, and their
composites with the change of sign `(-1) ^ a i j` of the symbols for `E_j` and `F_j`, a second
normalisation of his operators `T_i` in the literature, give symbols of the root vectors `E_γ`
and `F_γ` that agree up to one and the same sign. -/
theorem exists_foldr_braidSubst_signSubst_eq_smul (v : kˣ) (C : CartanDatum I) (l : List I)
    (j : I) :
    ∃ ε : k, (ε = 1 ∨ ε = -1) ∧
      l.foldr (fun i x => braidSubst k v C i
          (signSubst k (fun j => (-1) ^ (-C.cartan i j).toNat) x))
          (FreeAlgebra.ι k (Sum.inl j)) =
        ε • l.foldr (fun i x => braidSubst k v C i x) (FreeAlgebra.ι k (Sum.inl j)) ∧
      l.foldr (fun i x => braidSubst k v C i
          (signSubst k (fun j => (-1) ^ (-C.cartan i j).toNat) x))
          (FreeAlgebra.ι k (Sum.inr (Sum.inl j))) =
        ε • l.foldr (fun i x => braidSubst k v C i x)
          (FreeAlgebra.ι k (Sum.inr (Sum.inl j))) := by
  induction l with
  | nil => exact ⟨1, Or.inl rfl, by simp, by simp⟩
  | cons i l ih =>
    obtain ⟨ε, hε, hE, hF⟩ := ih
    obtain ⟨δ, hδ, hE', hF'⟩ := exists_signSubst_foldr_braidSubst v C l j
      (fun j => (-1) ^ (-C.cartan i j).toNat) (fun j => neg_one_pow_eq_or k _)
    refine ⟨ε * δ, ?_, ?_, ?_⟩
    · rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp
    · rw [List.foldr_cons, hE, map_smul, hE', map_smul, map_smul, smul_smul, List.foldr_cons]
    · rw [List.foldr_cons, hF, map_smul, hF', map_smul, map_smul, smul_smul, List.foldr_cons]

end signs

section signsInverse

open TensorProduct

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : PowerSeries k)

/-- **The reading of Lusztig's operators is harmless up to a sign.**  The root vectors of
`U_h(𝔤)` for the inverse parameter are defined with the operators `T''_{i,1}`.  With the second
normalisation of the `T_i` in the literature, which has the further sign `(-1) ^ a i j` on `E_j`
and `F_j` (the substitution `braidSubst` after the change of sign of these symbols), the root
vectors `E_β` and `F_β` of every word and position change by one and the same sign. -/
theorem exists_uh_rootVectorInv_signed (w : List I) (r : Fin w.length) :
    ∃ ε : PowerSeries k, (ε = 1 ∨ ε = -1) ∧
      FreeAlgebra.lift (PowerSeries k) (Sum.elim (UhB.E k C t) (Sum.elim (UhB.F k C t)
          (Sum.elim (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ))
            (fun i => (UhB.K k C t i : UhB k C t)))))
          ((w.take r).foldr (fun i x => braidSubst (PowerSeries k) (UhB.q k (-t)) C i
            (signSubst (PowerSeries k) (fun j => (-1) ^ (-C.cartan i j).toNat) x))
            (FreeAlgebra.ι (PowerSeries k) (Sum.inl (w.get r)))) =
        ε • UhB.posRootVectorInv k C t w r ∧
      FreeAlgebra.lift (PowerSeries k) (Sum.elim (UhB.E k C t) (Sum.elim (UhB.F k C t)
          (Sum.elim (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ))
            (fun i => (UhB.K k C t i : UhB k C t)))))
          ((w.take r).foldr (fun i x => braidSubst (PowerSeries k) (UhB.q k (-t)) C i
            (signSubst (PowerSeries k) (fun j => (-1) ^ (-C.cartan i j).toNat) x))
            (FreeAlgebra.ι (PowerSeries k) (Sum.inr (Sum.inl (w.get r))))) =
        ε • UhB.negRootVectorInv k C t w r := by
  obtain ⟨ε, hε, hE, hF⟩ := exists_foldr_braidSubst_signSubst_eq_smul (UhB.q k (-t)) C
    (w.take r) (w.get r)
  exact ⟨ε, hε, by rw [hE, map_smul, UhB.posRootVectorInv, rootVectorE],
    by rw [hF, map_smul, UhB.negRootVectorInv, rootVectorF]⟩

/-- **The reading of Lusztig's operators does not change the R-matrix.**  The tensors
`E_β ^ n ⊗ F_β ^ n` of the root vectors of `U_h(𝔤)` for the inverse parameter, the factors of
the terms of the universal R-matrix, are the same for the operators `T''_{i,1}` of the
definition and for the second normalisation of the `T_i`, with the further sign
`(-1) ^ a i j` on `E_j` and `F_j`. -/
theorem uh_rootVectorInv_signed_pow_tmul_pow (w : List I) (r : Fin w.length) (n : ℕ) :
    (FreeAlgebra.lift (PowerSeries k) (Sum.elim (UhB.E k C t) (Sum.elim (UhB.F k C t)
          (Sum.elim (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ))
            (fun i => (UhB.K k C t i : UhB k C t)))))
          ((w.take r).foldr (fun i x => braidSubst (PowerSeries k) (UhB.q k (-t)) C i
            (signSubst (PowerSeries k) (fun j => (-1) ^ (-C.cartan i j).toNat) x))
            (FreeAlgebra.ι (PowerSeries k) (Sum.inl (w.get r)))) ^ n) ⊗ₜ[PowerSeries k]
        (FreeAlgebra.lift (PowerSeries k) (Sum.elim (UhB.E k C t) (Sum.elim (UhB.F k C t)
          (Sum.elim (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ))
            (fun i => (UhB.K k C t i : UhB k C t)))))
          ((w.take r).foldr (fun i x => braidSubst (PowerSeries k) (UhB.q k (-t)) C i
            (signSubst (PowerSeries k) (fun j => (-1) ^ (-C.cartan i j).toNat) x))
            (FreeAlgebra.ι (PowerSeries k) (Sum.inr (Sum.inl (w.get r))))) ^ n) =
      (UhB.posRootVectorInv k C t w r ^ n) ⊗ₜ[PowerSeries k]
        (UhB.negRootVectorInv k C t w r ^ n) := by
  obtain ⟨ε, hε, hE, hF⟩ := exists_uh_rootVectorInv_signed k C t w r
  have h1 : ε * ε = 1 := by rcases hε with rfl | rfl <;> simp
  rw [hE, hF, smul_pow, smul_pow, TensorProduct.smul_tmul_smul, ← mul_pow, h1, one_pow,
    one_smul]

/-- The two readings of Lusztig's operators do differ on the root vectors themselves: for a
word beginning with `i`, `j` with `a i j = -1` the second normalisation gives the opposite of
the root vector `E_β` of the second position. -/
theorem uh_posRootVectorInv_signed_one {i j : I} (h : C.cartan i j = -1) (w : List I) :
    FreeAlgebra.lift (PowerSeries k) (Sum.elim (UhB.E k C t) (Sum.elim (UhB.F k C t)
        (Sum.elim (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ))
          (fun i => (UhB.K k C t i : UhB k C t)))))
        (braidSubst (PowerSeries k) (UhB.q k (-t)) C i
          (signSubst (PowerSeries k) (fun j => (-1) ^ (-C.cartan i j).toNat)
            (FreeAlgebra.ι (PowerSeries k) (Sum.inl j)))) =
      -UhB.posRootVectorInv k C t (i :: j :: w) ⟨1, by simp⟩ := by
  simp [UhB.posRootVectorInv, rootVectorE, signSubst_symbolE, h]

end signsInverse

section hAdicParts

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [Field k] [Algebra ℚ k]
  (C : CartanDatum I) (t : PowerSeries k)

/-- **The root vectors `E_γ` of a reduced word lie in `U_h⁺`.**  Over a field of characteristic
zero, for a datum of finite type, a parameter `t` with nonzero constant coefficient and every
reduced word `w` (in particular a longest one), the root vector `E_γ` at each position of `w`
lies in the subalgebra of `U_h(𝔤)` generated over `k⟦h⟧` by the generators `E_i`: it is a
noncommutative polynomial in the `E_i` with coefficients in `k⟦h⟧`, the source's `E_γ ∈ U⁺`.
For the word `[0, 0]` of type `A₂`, which is not reduced, this fails
(`uh_posRootVector_self_notMem_adjoin_E`). -/
theorem uh_posRootVector_mem_adjoin_E (hC : C.IsFiniteType)
    (ht : PowerSeries.constantCoeff t ≠ 0) {w : List I} (hw : C.IsReducedWord w)
    (r : Fin w.length) :
    UhB.posRootVector k C t w r ∈
      Algebra.adjoin (PowerSeries k) (Set.range (UhB.E k C t)) :=
  UhB.posRootVector_mem_adjoin_E hC ht hw r

/-- **The root vectors `F_γ` of a reduced word lie in `U_h⁻`.**  Over a field of characteristic
zero, for a datum of finite type, a parameter `t` with nonzero constant coefficient and every
reduced word `w`, the root vector `F_γ` at each position of `w` lies in the subalgebra of
`U_h(𝔤)` generated over `k⟦h⟧` by the generators `F_i`, the source's `F_γ ∈ U⁻`. -/
theorem uh_negRootVector_mem_adjoin_F (hC : C.IsFiniteType)
    (ht : PowerSeries.constantCoeff t ≠ 0) {w : List I} (hw : C.IsReducedWord w)
    (r : Fin w.length) :
    UhB.negRootVector k C t w r ∈
      Algebra.adjoin (PowerSeries k) (Set.range (UhB.F k C t)) :=
  UhB.negRootVector_mem_adjoin_F hC ht hw r

/-- **The root vectors `E_β` for the inverse parameter lie in `U_h⁺`**: under the hypotheses of
`uh_posRootVector_mem_adjoin_E`, the root vector `E_β` for the inverse parameter at each position
of a reduced word is a noncommutative polynomial in the generators `E_i` with coefficients in
`k⟦h⟧`. -/
theorem uh_posRootVectorInv_mem_adjoin_E (hC : C.IsFiniteType)
    (ht : PowerSeries.constantCoeff t ≠ 0) {w : List I} (hw : C.IsReducedWord w)
    (r : Fin w.length) :
    UhB.posRootVectorInv k C t w r ∈
      Algebra.adjoin (PowerSeries k) (Set.range (UhB.E k C t)) :=
  UhB.posRootVectorInv_mem_adjoin_E hC ht hw r

/-- **The root vectors `F_β` for the inverse parameter lie in `U_h⁻`**: under the hypotheses of
`uh_posRootVector_mem_adjoin_E`, the root vector `F_β` for the inverse parameter at each position
of a reduced word is a noncommutative polynomial in the generators `F_i` with coefficients in
`k⟦h⟧`. -/
theorem uh_negRootVectorInv_mem_adjoin_F (hC : C.IsFiniteType)
    (ht : PowerSeries.constantCoeff t ≠ 0) {w : List I} (hw : C.IsReducedWord w)
    (r : Fin w.length) :
    UhB.negRootVectorInv k C t w r ∈
      Algebra.adjoin (PowerSeries k) (Set.range (UhB.F k C t)) :=
  UhB.negRootVectorInv_mem_adjoin_F hC ht hw r

end hAdicParts

section hAdicPartsA2

variable (t : PowerSeries ℚ)

/-- In the vector representation of `U_h(𝔰𝔩₃)` the subalgebra `U_h⁺` generated by the `E_i` acts
by upper triangular matrices. -/
theorem vectorRepA2_blockTriangular_of_mem_adjoin_E
    {x : UhB ℚ (CartanDatum.typeA 2) t}
    (hx : x ∈ Algebra.adjoin (PowerSeries ℚ) (Set.range (UhB.E ℚ (CartanDatum.typeA 2) t))) :
    (UhB.vectorRepA2 ℚ t x).BlockTriangular id := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    fin_cases i
    · rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, UhB.vectorRepA2_E_zero]
      exact Matrix.blockTriangular_single (by decide) _
    · rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, UhB.vectorRepA2_E_one]
      exact Matrix.blockTriangular_single (by decide) _
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact Matrix.blockTriangular_algebraMap r
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy

/-- In the vector representation of `U_h(𝔰𝔩₃)` the subalgebra `U_h⁻` generated by the `F_i` acts
by lower triangular matrices. -/
theorem vectorRepA2_blockTriangular_of_mem_adjoin_F
    {x : UhB ℚ (CartanDatum.typeA 2) t}
    (hx : x ∈ Algebra.adjoin (PowerSeries ℚ) (Set.range (UhB.F ℚ (CartanDatum.typeA 2) t))) :
    (UhB.vectorRepA2 ℚ t x).BlockTriangular OrderDual.toDual := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    fin_cases i
    · rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, UhB.vectorRepA2_F_zero]
      exact Matrix.blockTriangular_single (by decide) _
    · rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, UhB.vectorRepA2_F_one]
      exact Matrix.blockTriangular_single (by decide) _
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact Matrix.blockTriangular_algebraMap r
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy

/-- The hypothesis that the word is reduced is needed: in `U_h(𝔰𝔩₃)` over `ℚ` the root vector
`E_γ` at position `1` of the word `[0, 0]`, the element `-F_0 K_0`, is not in the subalgebra
`U_h⁺` generated by the `E_i`: in the vector representation it is a nonzero matrix below the
diagonal. -/
theorem uh_posRootVector_self_notMem_adjoin_E :
    UhB.posRootVector ℚ (CartanDatum.typeA 2) t [0, 0] ⟨1, by decide⟩ ∉
      Algebra.adjoin (PowerSeries ℚ) (Set.range (UhB.E ℚ (CartanDatum.typeA 2) t)) := by
  intro hmem
  have h := vectorRepA2_blockTriangular_of_mem_adjoin_E t hmem
  rw [uh_posRootVector_self, map_neg, map_mul, UhB.vectorRepA2_F_zero, UhB.vectorRepA2_K] at h
  have h1 := h (i := 1) (j := 0) (by decide)
  simp [UhB.vectorWeight] at h1
  exact (UhB.q ℚ t).ne_zero h1

/-- In `U_h(𝔰𝔩₃)` over `ℚ` the root vector `F_γ` at position `1` of the word `[0, 0]`, which is
not reduced, the element `-K_0⁻¹ E_0`, is not in the subalgebra `U_h⁻` generated by the `F_i`:
its product with `K_0` acts in the vector representation by a matrix above the diagonal. -/
theorem uh_negRootVector_self_notMem_adjoin_F :
    UhB.negRootVector ℚ (CartanDatum.typeA 2) t [0, 0] ⟨1, by decide⟩ ∉
      Algebra.adjoin (PowerSeries ℚ) (Set.range (UhB.F ℚ (CartanDatum.typeA 2) t)) := by
  intro hmem
  have hK : (UhB.vectorRepA2 ℚ t (UhB.K ℚ (CartanDatum.typeA 2) t 0 :
      UhB ℚ (CartanDatum.typeA 2) t)).BlockTriangular OrderDual.toDual := by
    rw [UhB.vectorRepA2_K]
    exact Matrix.blockTriangular_diagonal _
  have h := hK.mul (vectorRepA2_blockTriangular_of_mem_adjoin_F t hmem)
  rw [← map_mul, uh_negRootVector_self, mul_neg, ← mul_assoc,
    Units.mul_inv, one_mul, map_neg, UhB.vectorRepA2_E_zero] at h
  have h1 := h (i := 0) (j := 1) (by decide)
  simp at h1

/-- In `U_h(𝔰𝔩₃)` over `ℚ` the root vector `E_β` for the inverse parameter at position `1` of
the word `[0, 0]`, which is not reduced, the element `-F_0 K_0⁻¹`, is not in the subalgebra
`U_h⁺` generated by the `E_i`. -/
theorem uh_posRootVectorInv_self_notMem_adjoin_E :
    UhB.posRootVectorInv ℚ (CartanDatum.typeA 2) t [0, 0] ⟨1, by decide⟩ ∉
      Algebra.adjoin (PowerSeries ℚ) (Set.range (UhB.E ℚ (CartanDatum.typeA 2) t)) := by
  intro hmem
  have hK : (UhB.vectorRepA2 ℚ t (UhB.K ℚ (CartanDatum.typeA 2) t 0 :
      UhB ℚ (CartanDatum.typeA 2) t)).BlockTriangular id := by
    rw [UhB.vectorRepA2_K]
    exact Matrix.blockTriangular_diagonal _
  have h := (vectorRepA2_blockTriangular_of_mem_adjoin_E t hmem).mul hK
  rw [← map_mul, uh_posRootVectorInv_self, neg_mul, mul_assoc,
    Units.inv_mul, mul_one, map_neg, UhB.vectorRepA2_F_zero] at h
  have h1 := h (i := 1) (j := 0) (by decide)
  simp at h1

/-- In `U_h(𝔰𝔩₃)` over `ℚ` the root vector `F_β` for the inverse parameter at position `1` of
the word `[0, 0]`, which is not reduced, the element `-K_0 E_0`, is not in the subalgebra
`U_h⁻` generated by the `F_i`. -/
theorem uh_negRootVectorInv_self_notMem_adjoin_F :
    UhB.negRootVectorInv ℚ (CartanDatum.typeA 2) t [0, 0] ⟨1, by decide⟩ ∉
      Algebra.adjoin (PowerSeries ℚ) (Set.range (UhB.F ℚ (CartanDatum.typeA 2) t)) := by
  intro hmem
  have h := vectorRepA2_blockTriangular_of_mem_adjoin_F t hmem
  rw [uh_negRootVectorInv_self, map_neg, map_mul, UhB.vectorRepA2_E_zero, UhB.vectorRepA2_K]
    at h
  have h1 := h (i := 0) (j := 1) (by decide)
  simp [UhB.vectorWeight] at h1
  exact (UhB.q ℚ t).ne_zero h1

end hAdicPartsA2

section hAdicBraid

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] (k : Type v) [Field k] [Algebra ℚ k]
  (C : CartanDatum I) (t : PowerSeries k)

/-- **The braid automorphisms of `U_h(𝔤)` exist.**  Over a field of characteristic zero, for a
datum of finite type and a parameter `t` with nonzero constant coefficient, there are
automorphisms `T_i` of the `k⟦h⟧`-algebra `U_h(𝔤)` with Lusztig's values on the generators
`E_j`, `F_j` and on the elements `K_j`, `K_j⁻¹` (`IsUhBraidFamily`) and with
`T_i (H_j) = H_j - a_ji H_i`, the source's `T_α (H_γ) = H_(s_α γ)`; and the root vectors at
position `r` of every word `w` are their iterated images
`T_(w_0) (T_(w_1) (⋯ T_(w_(r-1)) (E_(w_r))))` and `T_(w_0) (T_(w_1) (⋯ T_(w_(r-1)) (F_(w_r))))`
of the generators: the definition of the source. -/
theorem exists_isUhBraidFamily_uh_rootVector_eq_foldr (hC : C.IsFiniteType)
    (ht : PowerSeries.constantCoeff t ≠ 0) :
    ∃ T : I → UhB k C t ≃ₐ[PowerSeries k] UhB k C t,
      IsUhBraidFamily k C t (fun i => (T i : UhB k C t →ₐ[PowerSeries k] UhB k C t)) ∧
      (∀ i j, T i (UhB.H k C t j) = UhB.H k C t j - C.cartan j i • UhB.H k C t i) ∧
      ∀ (w : List I) (r : Fin w.length),
        UhB.posRootVector k C t w r =
          (w.take r).foldr (fun i x => T i x) (UhB.E k C t (w.get r)) ∧
        UhB.negRootVector k C t w r =
          (w.take r).foldr (fun i x => T i x) (UhB.F k C t (w.get r)) := by
  have hT : IsUhBraidFamily k C t
      (fun i => (UhB.braidEquiv k C t hC ht i : UhB k C t →ₐ[PowerSeries k] UhB k C t)) :=
    ⟨UhB.braidHom_E_self hC ht, UhB.braidHom_F_self hC ht,
      fun i j hj => UhB.braidHom_E_of_ne hC ht hj, fun i j hj => UhB.braidHom_F_of_ne hC ht hj,
      UhB.braidHom_K hC ht, UhB.braidHom_K_inv hC ht⟩
  exact ⟨UhB.braidEquiv k C t hC ht, hT, UhB.braidHom_H hC ht,
    uh_rootVector_eq_foldr_of_isUhBraidFamily k C t _ hT⟩

omit [Fintype I] in
/-- **The braid operators of `U_h(𝔤)` are unique.**  An algebra endomorphism of `U_h(𝔤)` is
determined by its values on the generators `E_j`, `F_j`, `H_j`: two families of algebra
endomorphisms with Lusztig's values on the `E_j` and `F_j` and the same values on the `H_j` are
equal. -/
theorem isUhBraidFamily_unique (T T' : I → UhB k C t →ₐ[PowerSeries k] UhB k C t)
    (hT : IsUhBraidFamily k C t T) (hT' : IsUhBraidFamily k C t T')
    (hH : ∀ i j, T i (UhB.H k C t j) = T' i (UhB.H k C t j)) : T = T' := by
  funext i
  refine UhB.hom_ext (fun j => ?_) (fun j => ?_) (hH i)
  · by_cases hj : j = i
    · subst hj
      rw [hT.1, hT'.1]
    · rw [hT.2.2.1 i j hj, hT'.2.2.1 i j hj]
  · by_cases hj : j = i
    · subst hj
      rw [hT.2.1, hT'.2.1]
    · rw [hT.2.2.2.1 i j hj, hT'.2.2.2.1 i j hj]

omit [Fintype I] [DecidableEq I] [Algebra ℚ k] in
/-- The divided powers of an element of an algebra over a commutative ring at the inverse of a
unit and at the unit agree: so do the quantum factorials. -/
theorem dividedPower_units_inv {R U : Type*} [CommRing R] [Semiring U] [Algebra R U] (v : Rˣ)
    (x : U) (n : ℕ) : dividedPowerB v⁻¹ x n = dividedPowerB v x n := by
  rw [dividedPowerB, dividedPowerB, qFactorial_inv]

omit [Fintype I] in
/-- Lusztig's values for the inverse parameter, in the letters `v = e^{t h}`, `K_j` of the
algebra `U_h(𝔤)`, of a family of algebra endomorphisms `T_i` of `U_h(𝔤)`: those of his
`T''_{i,-1}`, namely `T_i (E_i) = -F_i K_i⁻¹`, `T_i (F_i) = -K_i E_i`,
`T_i (K_j) = K_j K_i^(-a i j)`, `T_i (K_j⁻¹) = K_j⁻¹ K_i^(a i j)` and, for `j ≠ i` and
`r = -a i j`, `T_i (E_j) = ∑_{s=0}^{r} (-1)^s v_i^s E_i^(r-s) E_j E_i^(s)` and
`T_i (F_j) = ∑_{s=0}^{r} (-1)^s v_i^(-s) F_i^(s) F_j F_i^(r-s)`, with divided powers at
`v_i = v ^ d i`.  They are the values of `IsUhBraidFamily` with `v⁻¹` and `K_j⁻¹` in the places
of `v` and `K_j`. -/
def IsUhBraidFamilyInv (T : I → UhB k C t →ₐ[PowerSeries k] UhB k C t) : Prop :=
  (∀ i, T i (UhB.E k C t i) =
      -(UhB.F k C t i * (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))) ∧
    (∀ i, T i (UhB.F k C t i) = -((UhB.K k C t i : UhB k C t) * UhB.E k C t i)) ∧
    (∀ i j, j ≠ i → T i (UhB.E k C t j) =
      ∑ s ∈ Finset.range ((-C.cartan i j).toNat + 1),
        ((-1 : PowerSeries k) ^ s *
            (((UhB.q k t ^ C.d i) ^ (s : ℤ) : (PowerSeries k)ˣ) : PowerSeries k)) •
          (dividedPowerB (UhB.q k t ^ C.d i) (UhB.E k C t i) ((-C.cartan i j).toNat - s) *
            UhB.E k C t j * dividedPowerB (UhB.q k t ^ C.d i) (UhB.E k C t i) s)) ∧
    (∀ i j, j ≠ i → T i (UhB.F k C t j) =
      ∑ s ∈ Finset.range ((-C.cartan i j).toNat + 1),
        ((-1 : PowerSeries k) ^ s *
            (((UhB.q k t ^ C.d i) ^ (-(s : ℤ)) : (PowerSeries k)ˣ) : PowerSeries k)) •
          (dividedPowerB (UhB.q k t ^ C.d i) (UhB.F k C t i) s * UhB.F k C t j *
            dividedPowerB (UhB.q k t ^ C.d i) (UhB.F k C t i) ((-C.cartan i j).toNat - s))) ∧
    (∀ i j, T i (UhB.K k C t j : UhB k C t) =
      (UhB.K k C t j : UhB k C t) * (UhB.K k C t i : UhB k C t) ^ (-C.cartan i j).toNat *
        (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) ^ (C.cartan i j).toNat) ∧
    ∀ i j, T i (((UhB.K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
      (((UhB.K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t) *
          (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) ^ (-C.cartan i j).toNat *
        (UhB.K k C t i : UhB k C t) ^ (C.cartan i j).toNat

omit [Fintype I] in
/-- **The root vectors for the inverse parameter through braid operators.**  For every family
of algebra endomorphisms `T_i` of `U_h(𝔤)` with Lusztig's values for the inverse parameter, the
root vectors for the inverse parameter at position `r` of every word `w` are the iterated images
`T_(w_0) (T_(w_1) (⋯ T_(w_(r-1)) (E_(w_r))))` and `T_(w_0) (T_(w_1) (⋯ T_(w_(r-1)) (F_(w_r))))`
of the generators, as in the source. -/
theorem uh_rootVectorInv_eq_foldr_of_isUhBraidFamilyInv
    (T : I → UhB k C t →ₐ[PowerSeries k] UhB k C t) (hT : IsUhBraidFamilyInv k C t T)
    (w : List I) (r : Fin w.length) :
    UhB.posRootVectorInv k C t w r =
        (w.take r).foldr (fun i x => T i x) (UhB.E k C t (w.get r)) ∧
      UhB.negRootVectorInv k C t w r =
        (w.take r).foldr (fun i x => T i x) (UhB.F k C t (w.get r)) := by
  have hq : ∀ i, UhB.q k (-t) ^ C.d i = (UhB.q k t ^ C.d i)⁻¹ := fun i => by
    rw [UhB.q_neg_eq, inv_pow]
  refine rootVector_eq_foldr (UhB.q k (-t)) C (UhB.E k C t) (UhB.F k C t)
    (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) (fun i => (UhB.K k C t i : UhB k C t)) T
    hT.1 hT.2.1 (fun i j hj => ?_) (fun i j hj => ?_) hT.2.2.2.2.2 hT.2.2.2.2.1 w r
  · rw [hT.2.2.1 i j hj]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hq, dividedPower_units_inv, dividedPower_units_inv, inv_zpow, zpow_neg, inv_inv]
  · rw [hT.2.2.2.1 i j hj]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hq, dividedPower_units_inv, dividedPower_units_inv, inv_zpow, zpow_neg]

/-- **The braid automorphisms of `U_h(𝔤)` for the inverse parameter exist.**  Over a field of
characteristic zero, for a datum of finite type and a parameter `t` with nonzero constant
coefficient, there are automorphisms `T_i` of the `k⟦h⟧`-algebra `U_h(𝔤)` with Lusztig's values
for the inverse parameter on the generators `E_j`, `F_j` and on the elements `K_j`, `K_j⁻¹`
(`IsUhBraidFamilyInv`) and with `T_i (H_j) = H_j - a_ji H_i`; and the root vectors for the
inverse parameter at position `r` of every word `w` are their iterated images
`T_(w_0) (T_(w_1) (⋯ T_(w_(r-1)) (E_(w_r))))` and `T_(w_0) (T_(w_1) (⋯ T_(w_(r-1)) (F_(w_r))))`
of the generators: the definition of the source. -/
theorem exists_isUhBraidFamilyInv_uh_rootVectorInv_eq_foldr (hC : C.IsFiniteType)
    (ht : PowerSeries.constantCoeff t ≠ 0) :
    ∃ T : I → UhB k C t ≃ₐ[PowerSeries k] UhB k C t,
      IsUhBraidFamilyInv k C t (fun i => (T i : UhB k C t →ₐ[PowerSeries k] UhB k C t)) ∧
      (∀ i j, T i (UhB.H k C t j) = UhB.H k C t j - C.cartan j i • UhB.H k C t i) ∧
      ∀ (w : List I) (r : Fin w.length),
        UhB.posRootVectorInv k C t w r =
          (w.take r).foldr (fun i x => T i x) (UhB.E k C t (w.get r)) ∧
        UhB.negRootVectorInv k C t w r =
          (w.take r).foldr (fun i x => T i x) (UhB.F k C t (w.get r)) := by
  have hq : ∀ i, UhB.q k (-t) ^ C.d i = (UhB.q k t ^ C.d i)⁻¹ := fun i => by
    rw [UhB.q_neg_eq, inv_pow]
  let e : UhB k C t ≃ₐ[PowerSeries k] UhB k C (-t) :=
    AlgEquiv.ofAlgHom (UhB.negHom k C t) (UhB.negHomSymm k C t)
      (UhB.negHom_comp_negHomSymm k C t) (UhB.negHomSymm_comp_negHom k C t)
  let T : I → UhB k C t ≃ₐ[PowerSeries k] UhB k C t := fun i =>
    e.trans ((UhB.braidEquiv k C (-t) hC (UhB.constantCoeff_neg_ne_zero k ht) i).trans e.symm)
  have hTx : ∀ i x, T i x = UhB.braidHomNeg k C t hC ht i x := fun i x => rfl
  have hT : IsUhBraidFamilyInv k C t
      (fun i => (T i : UhB k C t →ₐ[PowerSeries k] UhB k C t)) := by
    refine ⟨fun i => ?_, fun i => ?_, fun i j hj => ?_, fun i j hj => ?_, fun i j => ?_,
      fun i j => ?_⟩
    · exact (hTx i _).trans (UhB.braidHomNeg_E_self hC ht i)
    · exact (hTx i _).trans (UhB.braidHomNeg_F_self hC ht i)
    · refine (hTx i _).trans ((UhB.braidHomNeg_E_of_ne hC ht hj).trans ?_)
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hq, dividedPower_units_inv, dividedPower_units_inv, inv_zpow, zpow_neg, inv_inv]
    · refine (hTx i _).trans ((UhB.braidHomNeg_F_of_ne hC ht hj).trans ?_)
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hq, dividedPower_units_inv, dividedPower_units_inv, inv_zpow, zpow_neg]
    · exact (hTx i _).trans (UhB.braidHomNeg_K hC ht i j)
    · exact (hTx i _).trans (UhB.braidHomNeg_K_inv hC ht i j)
  exact ⟨T, hT, fun i j => (hTx i _).trans (UhB.braidHomNeg_H hC ht i j),
    uh_rootVectorInv_eq_foldr_of_isUhBraidFamilyInv k C t _ hT⟩

/-- **The root vectors of a simple root are the generators.**  Over a field of characteristic
zero, for a datum of finite type, a parameter `t` with nonzero constant coefficient and a
reduced word `w`, if the root `γ_r` of a position `r` is a simple root `α_m`, then the root
vectors `E_γ` and `F_γ` at that position are the generators `E_m` and `F_m` themselves, as the
source states. -/
theorem uh_rootVector_eq_of_wordRoot_eq_single (hC : C.IsFiniteType)
    (ht : PowerSeries.constantCoeff t ≠ 0) {w : List I} (hw : C.IsReducedWord w)
    (r : Fin w.length) {m : I} (hm : C.wordRoot w r = Finsupp.single m 1) :
    UhB.posRootVector k C t w r = UhB.E k C t m ∧
      UhB.negRootVector k C t w r = UhB.F k C t m :=
  ⟨UhB.posRootVector_eq_E hC ht hw r hm, UhB.negRootVector_eq_F hC ht hw r hm⟩

/-- **The root vectors of a simple root for the inverse parameter are the generators.**  Under
the hypotheses of `uh_rootVector_eq_of_wordRoot_eq_single`, if the root `β_r` of a position `r`
of a reduced word is a simple root `α_m`, then the root vectors `E_β` and `F_β` for the inverse
parameter at that position are the generators `E_m` and `F_m`. -/
theorem uh_rootVectorInv_eq_of_wordRoot_eq_single (hC : C.IsFiniteType)
    (ht : PowerSeries.constantCoeff t ≠ 0) {w : List I} (hw : C.IsReducedWord w)
    (r : Fin w.length) {m : I} (hm : C.wordRoot w r = Finsupp.single m 1) :
    UhB.posRootVectorInv k C t w r = UhB.E k C t m ∧
      UhB.negRootVectorInv k C t w r = UhB.F k C t m :=
  ⟨UhB.posRootVectorInv_eq_E hC ht hw r hm, UhB.negRootVectorInv_eq_F hC ht hw r hm⟩

end hAdicBraid

section hAdicTypeB2

/-- In type `B₂` the root of the last position of the longest word `[0, 1, 0, 1]` is the simple
root `α_1`. -/
theorem wordRoot_typeB2_0101_3 :
    CartanDatum.typeB2.wordRoot [0, 1, 0, 1] ⟨3, by decide⟩ = Finsupp.single 1 1 := by
  simp only [CartanDatum.wordRoot, CartanDatum.wordProd]
  ext i
  fin_cases i <;>
    simp [CartanDatum.rootLatticeReflection, CartanDatum.typeB2] <;> decide

/-- A value that no direct computation in this file reaches: in `U_h` of type `B₂` over `ℚ` the
root vectors at the last position of the longest word `[0, 1, 0, 1]`, whose root is
`s_0 s_1 s_0 (α_1) = α_1`, are `T_0 T_1 T_0 (E_1) = E_1` and `T_0 T_1 T_0 (F_1) = F_1`. -/
theorem uh_rootVector_typeB2_0101_3 (t : PowerSeries ℚ)
    (ht : PowerSeries.constantCoeff t ≠ 0) :
    UhB.posRootVector ℚ CartanDatum.typeB2 t [0, 1, 0, 1] ⟨3, by decide⟩ =
        UhB.E ℚ CartanDatum.typeB2 t 1 ∧
      UhB.negRootVector ℚ CartanDatum.typeB2 t [0, 1, 0, 1] ⟨3, by decide⟩ =
        UhB.F ℚ CartanDatum.typeB2 t 1 :=
  uh_rootVector_eq_of_wordRoot_eq_single ℚ CartanDatum.typeB2 t
    (CartanDatum.IsLongestWord.isFiniteType _ CartanDatum.isLongestWord_typeB2) ht
    CartanDatum.isLongestWord_typeB2.1 _ wordRoot_typeB2_0101_3

/-- The same for the inverse parameter: in `U_h` of type `B₂` over `ℚ` the root vectors for
the inverse parameter at the last position of the longest word `[0, 1, 0, 1]` are the
generators `E_1` and `F_1`. -/
theorem uh_rootVectorInv_typeB2_0101_3 (t : PowerSeries ℚ)
    (ht : PowerSeries.constantCoeff t ≠ 0) :
    UhB.posRootVectorInv ℚ CartanDatum.typeB2 t [0, 1, 0, 1] ⟨3, by decide⟩ =
        UhB.E ℚ CartanDatum.typeB2 t 1 ∧
      UhB.negRootVectorInv ℚ CartanDatum.typeB2 t [0, 1, 0, 1] ⟨3, by decide⟩ =
        UhB.F ℚ CartanDatum.typeB2 t 1 :=
  uh_rootVectorInv_eq_of_wordRoot_eq_single ℚ CartanDatum.typeB2 t
    (CartanDatum.IsLongestWord.isFiniteType _ CartanDatum.isLongestWord_typeB2) ht
    CartanDatum.isLongestWord_typeB2.1 _ wordRoot_typeB2_0101_3

end hAdicTypeB2

section hAdicGeneric

open scoped TensorProduct

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [Field k] [Algebra ℚ k]
  (C : CartanDatum I) (t : PowerSeries k)

/-- **The root vectors of `U_q(𝔤)` and of `U_h(𝔤)` are the same elements.**  Over a field `k` of
characteristic zero, in finite type and for `t` with nonzero constant coefficient, let `L` be
the field of fractions of `k⟦h⟧` and `v` the image of `q = e^{t h}` in `L`.  There is an algebra
map from `U_q(𝔤)` over `L` at `v` to `L ⊗ U_h(𝔤)` that sends `E_j`, `F_j`, `K_j` to `1 ⊗ E_j`,
`1 ⊗ F_j`, `1 ⊗ K_j`, and it sends the root vectors `E_γ`, `F_γ` of every word to `1 ⊗ E_γ`,
`1 ⊗ F_γ` for the root vectors of `U_h(𝔤)`; the map `a ↦ 1 ⊗ a` is injective, so nothing is
lost. -/
theorem exists_algHom_uq_rootVector_eq_tmul_uh_rootVector (hC : C.IsFiniteType)
    (ht : PowerSeries.constantCoeff t ≠ 0) (v : (FractionRing (PowerSeries k))ˣ)
    (hv : (v : FractionRing (PowerSeries k)) = algebraMap (PowerSeries k) _ (UhB.q k t)) :
    Function.Injective
        (fun a : UhB k C t => (1 : FractionRing (PowerSeries k)) ⊗ₜ[PowerSeries k] a) ∧
      ∃ ψ : Uq (FractionRing (PowerSeries k)) v (RootDatum.rootLattice C) →ₐ[FractionRing
          (PowerSeries k)] FractionRing (PowerSeries k) ⊗[PowerSeries k] UhB k C t,
        (∀ j, ψ (Uq.E _ v _ j) = 1 ⊗ₜ UhB.E k C t j) ∧
        (∀ j, ψ (Uq.F _ v _ j) = 1 ⊗ₜ UhB.F k C t j) ∧
        (∀ j, ψ (Uq.K _ v _ (Finsupp.single j 1)) = 1 ⊗ₜ (UhB.K k C t j : UhB k C t)) ∧
        ∀ (w : List I) (r : Fin w.length),
          ψ (Uq.posRootVector _ v C w r) = 1 ⊗ₜ UhB.posRootVector k C t w r ∧
          ψ (Uq.negRootVector _ v C w r) = 1 ⊗ₜ UhB.negRootVector k C t w r := by
  obtain rfl : v = UhB.qFrac k t := Units.ext hv
  exact ⟨UhB.fracMk_injective hC ht, UhB.ofUq k C t ht, UhB.ofUq_E ht, UhB.ofUq_F ht,
    UhB.ofUq_K_single ht, fun w r => ⟨UhB.ofUq_posRootVector ht w r,
      UhB.ofUq_negRootVector ht w r⟩⟩

end hAdicGeneric

section hAdicUnits

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : PowerSeries k)

/-- **No divided power in the root vectors of `U_h(𝔤)` takes its default `0`.**  All quantum
factorials `[n]!` at the powers of `e^{s h}` are units of `k⟦h⟧`, for every `s`, in particular
for the parameter `v = e^{t h}` and for its inverse `e^{-t h}`; and for a word beginning with
`i`, `j` with `a i j = -2` the second root vector, multiplied by `[2]_{v_i} = v_i + v_i⁻¹`, is
`E_i² E_j - (1 + v_i⁻²) E_i E_j E_i + v_i⁻² E_j E_i²`, so that the divided square in it is
`E_i² / (v_i + v_i⁻¹)`. -/
theorem uh_posRootVector_one_of_cartan_eq_neg_two_smul {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -2) (w : List I) :
    (∀ (s : PowerSeries k) (d n : ℕ), IsUnit (qFactorial (UhB.q k s ^ d) n)) ∧
      ((((UhB.q k t ^ C.d i : (PowerSeries k)ˣ) : PowerSeries k) +
          (((UhB.q k t ^ C.d i)⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)) •
        UhB.posRootVector k C t (i :: j :: w) ⟨1, by simp⟩ =
      UhB.E k C t i ^ 2 * UhB.E k C t j -
        (1 + ((((UhB.q k t ^ C.d i)⁻¹) ^ 2 : (PowerSeries k)ˣ) : PowerSeries k)) •
          (UhB.E k C t i * UhB.E k C t j * UhB.E k C t i) +
        ((((UhB.q k t ^ C.d i)⁻¹) ^ 2 : (PowerSeries k)ˣ) : PowerSeries k) •
          (UhB.E k C t j * UhB.E k C t i ^ 2)) := by
  refine ⟨UhB.isUnit_qFactorial_q_pow k, ?_⟩
  have h2 := qFactorial_smul_dividedPower_of_isUnit (UhB.q k t ^ C.d i) (UhB.E k C t i)
    (UhB.isUnit_qFactorial_q_pow k t (C.d i) 2)
  rw [qFactorial_two] at h2
  have e3 : (((UhB.q k t ^ C.d i : (PowerSeries k)ˣ) : PowerSeries k) +
        (((UhB.q k t ^ C.d i)⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)) *
      (((UhB.q k t ^ C.d i)⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) =
      1 + ((((UhB.q k t ^ C.d i)⁻¹) ^ 2 : (PowerSeries k)ˣ) : PowerSeries k) := by
    rw [add_mul, Units.mul_inv, Units.val_pow_eq_pow_val, pow_two]
  have e1 : (((UhB.q k t ^ C.d i : (PowerSeries k)ˣ) : PowerSeries k) +
        (((UhB.q k t ^ C.d i)⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)) •
      (dividedPowerB (UhB.q k t ^ C.d i) (UhB.E k C t i) 2 * UhB.E k C t j) =
      UhB.E k C t i ^ 2 * UhB.E k C t j := by
    rw [← smul_mul_assoc, h2]
  have e2 : (((UhB.q k t ^ C.d i : (PowerSeries k)ˣ) : PowerSeries k) +
        (((UhB.q k t ^ C.d i)⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)) •
      (UhB.E k C t j * dividedPowerB (UhB.q k t ^ C.d i) (UhB.E k C t i) 2) =
      UhB.E k C t j * UhB.E k C t i ^ 2 := by
    rw [← mul_smul_comm, h2]
  rw [uh_posRootVector_one_of_cartan_eq_neg_two k C t hij h w, smul_add, smul_sub, e1,
    smul_smul, e3,
    smul_comm _ ((((UhB.q k t ^ C.d i)⁻¹) ^ 2 : (PowerSeries k)ˣ) : PowerSeries k), e2]

end hAdicUnits

end RootVectorSanity

end QuantumGroup
