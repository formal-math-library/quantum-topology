/-
Tests for the quasi-R-matrix and the universal R-matrix of the h-adic quantum group at
`v = e^{h/2}`.
-/
import Canon.QuantumGroup.UhUniversalRMatrix
import Canon.QuantumGroup.UhRMatrix.Sanity
import Canon.Lemmas.QuantumGroup.RMatrix.VectorValues
import Canon.Lemmas.QuantumGroup.RMatrix.WordIndependence
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.RootSystem.LongestLength
import Canon.Lemmas.RootSystem.RankOneWord
import Canon.Lemmas.RootSystem.WordPositivity
import Mathlib.Data.Complex.Basic

/-!
# Tests for `quasiRMatrix` and `universalRMatrix`

The tests state the definitions of Habiro and Lê through the two notions of
`Canon.QuantumGroup.UhUniversalRMatrix`:

* the parameter: `v = e^{h/2}`, with `v² = e^h` and `v = 1 + h/2 + ⋯`;
* the words: longest reduced words exist exactly in finite type, and the positions of one list
  the positive roots, each once; `Θ` and `R` are the same along every longest reduced word;
* the quasi-R-matrix `Θ`: it is the sum of its terms, a unit, `1` in rank zero, a product of
  `q`-exponentials, and the series `∑_n (-1)^n v^{-n(n-1)/2} (v - v⁻¹)^n • F^{(n)} ⊗̂ E^n` in rank
  one; in the vector representation of rank one it is `1 - (v - v⁻¹) • F ⊗ E`, with the entry
  `-d h + ⋯`;
* the universal R-matrix `R = D Θ⁻¹`: the exponent of `D` in the form of the source, `R Θ = D`,
  the inverse `Θ D⁻¹`, the axioms of a universal R-matrix over every commutative `ℚ`-algebra, the
  example `U_h(𝔰𝔩₃)` over `ℂ`, and in the vector representation of rank one the matrix
  `diag (u, u⁻¹, u⁻¹, u) (1 + (v - v⁻¹) • F ⊗ E)` with the entries `d h / 4 + ⋯` and `d h + ⋯`;
* what the two elements are not: `Θ` is neither `1` nor its own flip, and `R` is neither its
  flip nor the product `R̃ R̊` of the other normalisation.
-/

namespace QuantumGroup

namespace UhB

namespace UniversalRMatrixSanity

open PowerSeries Kronecker

section Parameter

variable (k : Type*) [CommRing k] [Algebra ℚ k]

/-- Twice the parameter is `1`. -/
theorem two_mul_halfParameter : 2 * halfParameter k = 1 := by
  rw [halfParameter, ← map_ofNat (PowerSeries.C : k →+* k⟦X⟧) 2, ← map_ofNat (algebraMap ℚ k) 2,
    ← map_mul, ← map_mul]
  norm_num

/-- The constant coefficient of the parameter is `1/2`. -/
theorem constantCoeff_halfParameter :
    constantCoeff (halfParameter k) = algebraMap ℚ k (1 / 2) := by
  rw [halfParameter, constantCoeff_C]

/-- **`v = e^{h/2}`.**  At the parameter `1/2` the element `v = q` has the square `e^h`, the
element `q` of the parameter `1`. -/
theorem q_halfParameter_sq : q k (halfParameter k) ^ 2 = q k 1 := by
  have h := q_half_sq k (1 : k⟦X⟧) 1
  rw [one_mul, pow_one, Nat.cast_one] at h
  exact h

/-- **`v = 1 + h/2 + ⋯`.**  At the parameter `1/2` the linear coefficient of `v = q` is `1/2`. -/
theorem coeff_one_q_halfParameter :
    coeff 1 ((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) = algebraMap ℚ k (1 / 2) := by
  rw [q_coeff_one, constantCoeff_halfParameter]

/-- The parameter is not `1`, the parameter at which `q = e^h`: over `ℚ`. -/
theorem halfParameter_ne_one : halfParameter ℚ ≠ 1 := by
  intro h
  have h2 := congrArg constantCoeff h
  rw [constantCoeff_halfParameter, map_one] at h2
  norm_num at h2

end Parameter

section Roots

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The positions of a reduced word `w` of the longest element of the Weyl group list the
positive roots, each once: the roots `s_{i_1} ⋯ s_{i_{r-1}} (α_{i_r})` of the positions `r` of
`w` are distinct, and they are all the positive roots. -/
theorem wordRoot_injective_and_range (w : {w : List I // C.IsLongestWord w}) :
    Function.Injective (C.wordRoot w) ∧
      Set.range (fun r : Fin (w : List I).length => (⇑(C.wordRoot w r) : I → ℤ)) =
        C.positiveRoots :=
  ⟨fun _ _ h => CartanDatum.IsReducedWord.wordRoot_injective C w.2.1 h,
    CartanDatum.IsLongestWord.range_coe_wordRoot C w.2⟩

end Roots

section Quasi

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I)

/-- The quasi-R-matrix is the value at the parameter `1/2` of the element `quasiRMatrixOp` of
`Canon.QuantumGroup.UhRMatrix`, formed there at every parameter and along every word. -/
theorem quasiRMatrix_eq_quasiRMatrixOp (w : {w : List I // C.IsLongestWord w}) :
    quasiRMatrix k C w = quasiRMatrixOp k C (halfParameter k) w :=
  rfl

/-- The quasi-R-matrix exists exactly for the Cartan data of finite type, the data of the
semisimple Lie algebras: there is a longest reduced word to form it along exactly then. -/
theorem range_quasiRMatrix_nonempty_iff [Fintype I] :
    (Set.range (quasiRMatrix k C)).Nonempty ↔ C.IsFiniteType := by
  rw [Set.range_nonempty_iff_nonempty, nonempty_subtype]
  exact C.exists_isLongestWord_iff

/-- The quasi-R-matrix is the sum, in the `h`-adic topology, of the terms `F_n ⊗̂ E_n`: the
default value of the sum is not taken. -/
theorem hasSum_quasiRMatrix (w : {w : List I // C.IsLongestWord w}) :
    Hadic.HasSum k (quasiRMatrixOp.term k C (halfParameter k) w) (quasiRMatrix k C w) :=
  RMatrixSanity.hasSum_quasiRMatrixOp k C (halfParameter k) w

/-- The quasi-R-matrix is invertible. -/
theorem isUnit_quasiRMatrix (w : {w : List I // C.IsLongestWord w}) :
    IsUnit (quasiRMatrix k C w) :=
  RMatrixSanity.isUnit_quasiRMatrixOp k C (halfParameter k) w

/-- **Independence of the word.**  The quasi-R-matrix is the same along every longest reduced
word: over every commutative `ℚ`-algebra the choice of `w` does not matter. -/
theorem quasiRMatrix_eq_of_isLongestWord [Fintype I] (w w' : {w : List I // C.IsLongestWord w}) :
    quasiRMatrix k C w = quasiRMatrix k C w' :=
  quasiRMatrixOp_C_eq_of_isLongestWord k C
    ((IsUnit.mk0 (1 / 2 : ℚ) (by norm_num)).map (algebraMap ℚ k)) w.2 w'.2

/-- In rank zero, where the empty word is the longest reduced word, the quasi-R-matrix is
`1`. -/
theorem quasiRMatrix_nil [IsEmpty I] :
    quasiRMatrix k C ⟨[], C.isLongestWord_nil_of_isEmpty⟩ = 1 :=
  RMatrixSanity.quasiRMatrixOp_nil k C (halfParameter k)

/-- **The product formula.**  The quasi-R-matrix along `w` is the product, from the last
position of `w` to the first, of the `q`-exponentials
`exp_{v_r²} (-(v_r - v_r⁻¹) • F_r ⊗̂ E_r)`, where `v_r = v ^ d_i` for the letter `i` at the
position `r` and `E_r`, `F_r` are the root vectors of `w` at that position. -/
theorem quasiRMatrix_eq_prod_qExp (w : {w : List I // C.IsLongestWord w}) :
    quasiRMatrix k C w =
      (List.ofFn fun r : Fin (w : List I).length =>
        Hadic.qExp k
          ((((q k (halfParameter k) ^ C.d ((w : List I).get r)) ^ (-2 : ℤ))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)
          (-((((q k (halfParameter k) ^ C.d ((w : List I).get r) : k⟦X⟧ˣ) : k⟦X⟧) -
              (((q k (halfParameter k) ^ C.d ((w : List I).get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            Hadic.tmul k (negRootVector k C (halfParameter k) w r)
              (posRootVector k C (halfParameter k) w r)))).reverse.prod :=
  RMatrixSanity.quasiRMatrixOp_eq_prod_qExp k C (halfParameter k) w

/-- **The quasi-R-matrix of `U_h(𝔰𝔩₂)`.**  In rank one, where the one-letter word is the
longest reduced word,
`Θ = ∑_n (-1)^n v_i^{-n (n - 1)/2} (v_i - v_i⁻¹)^n • F_i^{(n)} ⊗̂ E_i^n`, `v_i = v ^ d_i`. -/
theorem hasSum_quasiRMatrix_singleton [Subsingleton I] (i : I) :
    Hadic.HasSum k
      (fun n : ℕ =>
        ((-1) ^ n *
            (((q k (halfParameter k) ^ C.d i) ^ (-(n.choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧) *
            (((q k (halfParameter k) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) -
              (((q k (halfParameter k) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n) •
          Hadic.tmul k
            (dividedPowerB (q k (halfParameter k) ^ C.d i) (F k C (halfParameter k) i) n)
            (E k C (halfParameter k) i ^ n))
      (quasiRMatrix k C ⟨[i], C.isLongestWord_singleton i⟩) :=
  RMatrixSanity.hasSum_quasiRMatrixOp_singleton k C (halfParameter k) i

/-- **The inverse of `Θ`.**  The element `Θ⁻¹` is the flip of the image of the root part `R̃` of
the other normalisation, taken in the algebra at the parameter `-1/2` and carried over by the
homomorphism that sends the generators `E_i`, `F_i`, `H_i` to those of the same name. -/
theorem inverse_quasiRMatrix_eq_comm_map_quasi (w : {w : List I // C.IsLongestWord w}) :
    Ring.inverse (quasiRMatrix k C w) =
      Hadic.completedTensorComm k (UhB k C (halfParameter k)) (UhB k C (halfParameter k))
        (Hadic.completedTensorMap k (negHomSymm k C (halfParameter k))
          (negHomSymm k C (halfParameter k)) (rMatrix.quasi k C (-halfParameter k) w)) :=
  RMatrixSanity.inverse_quasiRMatrixOp_eq_comm_map_quasi k C (halfParameter k) w

/-- **The quasi-R-matrix in the vector representation.**  In rank one, where `E² = 0`, the
quasi-R-matrix is `1 - (v_i - v_i⁻¹) • F ⊗ E`: for every representation `ρ` with the standard
matrices of `E` and `F` and every algebra map `Φ` with `Φ (a ⊗̂ b) = ρ a ⊗ₖ ρ b`. -/
theorem map_quasiRMatrix_vector [Subsingleton I] (i : I)
    (ρ : UhB k C (halfParameter k) →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k)) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (hE : ρ (E k C (halfParameter k) i) = !![0, 1; 0, 0])
    (hF : ρ (F k C (halfParameter k) i) = !![0, 0; 1, 0])
    (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) :
    Φ (quasiRMatrix k C ⟨[i], C.isLongestWord_singleton i⟩) =
      1 - (((q k (halfParameter k) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) -
          (((q k (halfParameter k) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
        ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) :=
  RMatrixSanity.map_quasiRMatrixOp_vector k C (halfParameter k) i ρ Φ hE hF hΦ

end Quasi

section QuasiNumeric

/-- Over `ℚ`, in rank one with symmetrizer `d`: the entry of the quasi-R-matrix that carries
`F ⊗ E` in the vector representation is `-(v^d - v^{-d}) = -d h + ⋯`, since `v = e^{h/2}`. -/
theorem coeff_one_map_quasiRMatrix_vector (C : CartanDatum Unit)
    (ρ : UhB ℚ C (halfParameter ℚ) →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)
    (Φ : Hadic.completedTensor ℚ (UhB ℚ C (halfParameter ℚ)) (UhB ℚ C (halfParameter ℚ))
      →ₐ[ℚ⟦X⟧] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ⟦X⟧)
    (hE : ρ (E ℚ C (halfParameter ℚ) ()) = !![0, 1; 0, 0])
    (hF : ρ (F ℚ C (halfParameter ℚ) ()) = !![0, 0; 1, 0])
    (hΦ : ∀ a b, Φ (Hadic.tmul ℚ a b) = ρ a ⊗ₖ ρ b) :
    coeff 1 (Φ (quasiRMatrix ℚ C ⟨[()], C.isLongestWord_singleton ()⟩) (1, 0) (0, 1)) =
      -(C.d () : ℚ) := by
  have h := coeff_one_map_quasiRMatrixOp_singleton ρ Φ () hE hF hΦ
  rw [constantCoeff_halfParameter, Algebra.algebraMap_self, RingHom.id_apply] at h
  rw [quasiRMatrix_eq_quasiRMatrixOp, h]
  ring

/-- Over `ℚ`, in rank one: the quasi-R-matrix has no entry at the place of `E ⊗ F` in the vector
representation; its terms are of the form `F^{(n)} ⊗̂ E^n`. -/
theorem map_quasiRMatrix_vector_apply_swap (C : CartanDatum Unit)
    (ρ : UhB ℚ C (halfParameter ℚ) →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)
    (Φ : Hadic.completedTensor ℚ (UhB ℚ C (halfParameter ℚ)) (UhB ℚ C (halfParameter ℚ))
      →ₐ[ℚ⟦X⟧] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ⟦X⟧)
    (hE : ρ (E ℚ C (halfParameter ℚ) ()) = !![0, 1; 0, 0])
    (hF : ρ (F ℚ C (halfParameter ℚ) ()) = !![0, 0; 1, 0])
    (hΦ : ∀ a b, Φ (Hadic.tmul ℚ a b) = ρ a ⊗ₖ ρ b) :
    Φ (quasiRMatrix ℚ C ⟨[()], C.isLongestWord_singleton ()⟩) (0, 1) (1, 0) = 0 :=
  map_quasiRMatrixOp_singleton_apply_swap ρ Φ () hE hF hΦ

/-- The hypotheses of the two tests above are satisfied, and the values are attained: over `ℚ`,
in rank one, a vector representation `ρ` exists, with its tensor square `Φ`, and there the
quasi-R-matrix has the entry `-d h + ⋯` at the place of `F ⊗ E` and none at that of `E ⊗ F`. -/
theorem exists_vectorRep_map_quasiRMatrix (C : CartanDatum Unit) :
    ∃ (ρ : UhB ℚ C (halfParameter ℚ) →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)
      (Φ : Hadic.completedTensor ℚ (UhB ℚ C (halfParameter ℚ)) (UhB ℚ C (halfParameter ℚ))
        →ₐ[ℚ⟦X⟧] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ⟦X⟧),
      ρ (E ℚ C (halfParameter ℚ) ()) = !![0, 1; 0, 0] ∧
        ρ (F ℚ C (halfParameter ℚ) ()) = !![0, 0; 1, 0] ∧
        (∀ a b, Φ (Hadic.tmul ℚ a b) = ρ a ⊗ₖ ρ b) ∧
        coeff 1 (Φ (quasiRMatrix ℚ C ⟨[()], C.isLongestWord_singleton ()⟩) (1, 0) (0, 1)) =
          -(C.d () : ℚ) ∧
        Φ (quasiRMatrix ℚ C ⟨[()], C.isLongestWord_singleton ()⟩) (0, 1) (1, 0) = 0 :=
  ⟨rankOneRep ℚ C (halfParameter ℚ), Hadic.tensorRep ℚ _ _, rankOneRep_E ℚ C _ (),
    rankOneRep_F ℚ C _ (), Hadic.tensorRep_tmul ℚ _ _,
    coeff_one_map_quasiRMatrix_vector C _ _ (rankOneRep_E ℚ C _ ()) (rankOneRep_F ℚ C _ ())
      (Hadic.tensorRep_tmul ℚ _ _),
    map_quasiRMatrix_vector_apply_swap C _ _ (rankOneRep_E ℚ C _ ()) (rankOneRep_F ℚ C _ ())
      (Hadic.tensorRep_tmul ℚ _ _)⟩

/-- Over `ℚ`, in rank one, the quasi-R-matrix is not `1`. -/
theorem quasiRMatrix_ne_one (C : CartanDatum Unit) :
    quasiRMatrix ℚ C ⟨[()], C.isLongestWord_singleton ()⟩ ≠ 1 := by
  intro h
  have h1 := coeff_one_map_quasiRMatrix_vector C (rankOneRep ℚ C (halfParameter ℚ))
    (Hadic.tensorRep ℚ _ _) (rankOneRep_E ℚ C _ ()) (rankOneRep_F ℚ C _ ())
    (Hadic.tensorRep_tmul ℚ _ _)
  rw [h, map_one] at h1
  simp at h1
  exact (C.d_pos ()).ne' h1

/-- Over `ℚ`, in rank one, the quasi-R-matrix is not fixed by the flip of the two tensor
factors. -/
theorem completedTensorComm_quasiRMatrix_ne (C : CartanDatum Unit) :
    Hadic.completedTensorComm ℚ (UhB ℚ C (halfParameter ℚ)) (UhB ℚ C (halfParameter ℚ))
        (quasiRMatrix ℚ C ⟨[()], C.isLongestWord_singleton ()⟩) ≠
      quasiRMatrix ℚ C ⟨[()], C.isLongestWord_singleton ()⟩ := by
  intro h
  have h1 := coeff_one_map_quasiRMatrix_vector C (rankOneRep ℚ C (halfParameter ℚ))
    (Hadic.tensorRep ℚ _ _) (rankOneRep_E ℚ C _ ()) (rankOneRep_F ℚ C _ ())
    (Hadic.tensorRep_tmul ℚ _ _)
  have h2 := Hadic.tensorRep_completedTensorComm ℚ (rankOneRep ℚ C (halfParameter ℚ))
    (rankOneRep ℚ C (halfParameter ℚ))
    (quasiRMatrix ℚ C ⟨[()], C.isLongestWord_singleton ()⟩) (1, 0) (0, 1)
  rw [h, Prod.swap_prod_mk, Prod.swap_prod_mk,
    map_quasiRMatrix_vector_apply_swap C _ _ (rankOneRep_E ℚ C _ ()) (rankOneRep_F ℚ C _ ())
      (Hadic.tensorRep_tmul ℚ _ _)] at h2
  rw [h2, map_zero] at h1
  have hd : (0 : ℚ) < C.d () := Nat.cast_pos.2 (C.d_pos ())
  linarith

end QuasiNumeric

section Universal

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I)

/-- The universal R-matrix is the value at the parameter `1/2` of the element `rMatrixOp` of
`Canon.QuantumGroup.UhRMatrix`, formed there at every parameter and along every word. -/
theorem universalRMatrix_eq_rMatrixOp (hC : C.IsFiniteType)
    (w : {w : List I // C.IsLongestWord w}) :
    universalRMatrix k C hC w = rMatrixOp k C (halfParameter k) hC w :=
  rfl

/-- **Independence of the word.**  The universal R-matrix is the same along every longest
reduced word: over every commutative `ℚ`-algebra the choice of `w` does not matter. -/
theorem universalRMatrix_eq_of_isLongestWord (hC : C.IsFiniteType)
    (w w' : {w : List I // C.IsLongestWord w}) :
    universalRMatrix k C hC w = universalRMatrix k C hC w' :=
  rMatrixOp_C_eq_of_isLongestWord k C hC
    ((IsUnit.mk0 (1 / 2 : ℚ) (by norm_num)).map (algebraMap ℚ k)) w.2 w'.2

/-- **The exponent of `D` in the form of Habiro and Lê.**
`R = exp ((h/2) • ∑_α H_α ⊗̂ H̆_α / d_α) · Θ⁻¹`, the sum over the simple roots `α = α_i`, with
`H_α = d_i • H_i` and `H̆_α / d_α = ∑_j c_ij d_j • H_j`, and with the inverse of the unit `Θ`. -/
theorem universalRMatrix_eq_exp_mul (hC : C.IsFiniteType)
    (w : {w : List I // C.IsLongestWord w}) :
    universalRMatrix k C hC w =
      Hadic.exp k (((2⁻¹ : ℚ) • (X : k⟦X⟧)) •
          ∑ i, Hadic.tmul k (C.d i • H k C (halfParameter k) i)
            (∑ j, (PowerSeries.C (algebraMap ℚ k (rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
              H k C (halfParameter k) j)) *
        (((isUnit_quasiRMatrix k C w).unit⁻¹ :
            (Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k)))ˣ) :
          Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k))) :=
  RMatrixSanity.rMatrixOp_of_two_mul_eq_one k C (halfParameter k) hC (two_mul_halfParameter k) w

/-- The elements `H̆_α / d_α = ∑_j c_ij d_j • H_j` of the exponent are dual to the `H_α` for the
inner product `(H_{α_i}, H_{α_l}) = (α_i, α_l) = d_i a_il`: `∑_j c_ij (d_j a_jl) = δ_il`. -/
theorem sum_invPairing_mul_pairing (hC : C.IsFiniteType) (i l : I) :
    ∑ j, rMatrix.invPairing C i j * (C.pairing j l : ℚ) = if i = l then 1 else 0 :=
  RMatrixSanity.sum_invPairing_mul_pairing C hC i l

/-- `R Θ = D`: the universal R-matrix times the quasi-R-matrix is the diagonal part. -/
theorem universalRMatrix_mul_quasiRMatrix (hC : C.IsFiniteType)
    (w : {w : List I // C.IsLongestWord w}) :
    universalRMatrix k C hC w * quasiRMatrix k C w =
      ((diagonalPart k C (halfParameter k) hC :
          (Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k)))ˣ) :
        Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k))) :=
  RMatrixSanity.rMatrixOp_mul_quasiRMatrixOp k C (halfParameter k) hC w

/-- **`R⁻¹ = Θ D⁻¹`.**  The universal R-matrix is invertible, and `Θ D⁻¹` is its inverse on both
sides. -/
theorem universalRMatrix_mul_inv (hC : C.IsFiniteType)
    (w : {w : List I // C.IsLongestWord w}) :
    universalRMatrix k C hC w * (quasiRMatrix k C w *
        (((diagonalPart k C (halfParameter k) hC)⁻¹ :
            (Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k)))ˣ) :
          Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k)))) = 1 ∧
      quasiRMatrix k C w *
        (((diagonalPart k C (halfParameter k) hC)⁻¹ :
            (Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k)))ˣ) :
          Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k))) *
        universalRMatrix k C hC w = 1 := by
  have hu := isUnit_quasiRMatrix k C w
  refine ⟨?_, ?_⟩
  · rw [← mul_assoc, universalRMatrix_mul_quasiRMatrix, Units.mul_inv]
  · rw [universalRMatrix, mul_assoc, ← mul_assoc _ _ (Ring.inverse _),
      Units.inv_mul, one_mul, Ring.mul_inverse_cancel _ hu]

/-- The universal R-matrix is invertible. -/
theorem isUnit_universalRMatrix (hC : C.IsFiniteType)
    (w : {w : List I // C.IsLongestWord w}) :
    IsUnit (universalRMatrix k C hC w) :=
  ⟨⟨_, _, (universalRMatrix_mul_inv k C hC w).1, (universalRMatrix_mul_inv k C hC w).2⟩, rfl⟩

/-- **`R` is a universal R-matrix.**  For a Cartan datum of finite type, over every commutative
`ℚ`-algebra, `R` is a universal R-matrix for the coproduct of the algebra: it is invertible,
`R Δ(x) = Δᵒᵖ(x) R` for all `x`, `(Δ ⊗̂ id) R = R₁₃ R₂₃` and `(id ⊗̂ Δ) R = R₁₃ R₁₂`. -/
theorem isUniversalRMatrix_universalRMatrix (hC : C.IsFiniteType)
    (w : {w : List I // C.IsLongestWord w}) :
    Hadic.IsUniversalRMatrix k (comul k C (halfParameter k)) (universalRMatrix k C hC w) :=
  isUniversalRMatrix_rMatrixOp_C k C hC
    ((IsUnit.mk0 (1 / 2 : ℚ) (by norm_num)).map (algebraMap ℚ k)) w.2

/-- `R Δ(x) = Δᵒᵖ(x) R`: the universal R-matrix conjugates the coproduct into its opposite. -/
theorem universalRMatrix_mul_comul (hC : C.IsFiniteType)
    (w : {w : List I // C.IsLongestWord w}) (x : UhB k C (halfParameter k)) :
    universalRMatrix k C hC w * comul k C (halfParameter k) x =
      Hadic.completedTensorComm k (UhB k C (halfParameter k)) (UhB k C (halfParameter k))
        (comul k C (halfParameter k) x) * universalRMatrix k C hC w :=
  (isUniversalRMatrix_universalRMatrix k C hC w).mul_comul x

/-- **The two R-matrices in rank one.**  The universal R-matrix `R = D Θ⁻¹` and the flip of the
product `R̃ R̊` of the other normalisation, at the same parameter and along the same one-letter
word, are inverse to each other. -/
theorem universalRMatrix_singleton_mul_comm_rMatrix [Subsingleton I] (hC : C.IsFiniteType)
    (i : I) :
    universalRMatrix k C hC ⟨[i], C.isLongestWord_singleton i⟩ *
        Hadic.completedTensorComm k (UhB k C (halfParameter k)) (UhB k C (halfParameter k))
          (rMatrix k C (halfParameter k) hC [i]) = 1 :=
  (RMatrixSanity.rMatrixOp_singleton_mul_comm_rMatrix k C (halfParameter k) hC i).1

end Universal

section Example

/-- **The universal R-matrix of `U_h(𝔰𝔩₃)` over `ℂ`**, the setting of the source: along the
reduced word `s₀ s₁ s₀` of the longest element of the Weyl group of type `A₂`, the element
`R = D Θ⁻¹` is a universal R-matrix. -/
theorem isUniversalRMatrix_universalRMatrix_typeA_two (hC : (CartanDatum.typeA 2).IsFiniteType) :
    Hadic.IsUniversalRMatrix ℂ (comul ℂ (CartanDatum.typeA 2) (halfParameter ℂ))
      (universalRMatrix ℂ (CartanDatum.typeA 2) hC
        ⟨[0, 1, 0], CartanDatum.isLongestWord_typeA_two⟩) :=
  isUniversalRMatrix_universalRMatrix ℂ _ hC _

/-- The Cartan datum of type `A₂` is of finite type: the example above is not empty. -/
theorem isFiniteType_typeA_two : (CartanDatum.typeA 2).IsFiniteType :=
  CartanDatum.IsLongestWord.isFiniteType _ CartanDatum.isLongestWord_typeA_two

end Example

section RankOne

variable {I : Type*} [Fintype I] [DecidableEq I] [Subsingleton I] (k : Type*) [CommRing k]
  [Algebra ℚ k] (C : CartanDatum I)

/-- **The universal R-matrix of `U_h(𝔰𝔩₂)` in the vector representation.**  For a Cartan datum
of rank one with symmetrizer `d`, every representation `ρ` on `k⟦X⟧²` with the standard
matrices of `E`, `F`, `H` and every algebra map `Φ` on the completed tensor square with
`Φ (a ⊗̂ b) = ρ a ⊗ₖ ρ b` send the universal R-matrix to
`diag (u, u⁻¹, u⁻¹, u) (1 + (v^d - v^{-d}) • F ⊗ E)`, where `v = e^{h/2}` and `u = e^{h d / 4}`. -/
theorem map_universalRMatrix_vector (hC : C.IsFiniteType) (i : I)
    (ρ : UhB k C (halfParameter k) →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k)) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (hE : ρ (E k C (halfParameter k) i) = !![0, 1; 0, 0])
    (hF : ρ (F k C (halfParameter k) i) = !![0, 0; 1, 0])
    (hH : ρ (H k C (halfParameter k) i) = !![1, 0; 0, -1])
    (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) :
    Φ (universalRMatrix k C hC ⟨[i], C.isLongestWord_singleton i⟩) =
      (Matrix.diagonal fun ab : Fin 2 × Fin 2 =>
          ((q k (halfParameter k * PowerSeries.C (algebraMap ℚ k (C.d i / 2)) *
            (![1, -1] ab.1 * ![1, -1] ab.2)) : k⟦X⟧ˣ) : k⟦X⟧)) *
        (1 + (((q k (halfParameter k) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) -
            (((q k (halfParameter k) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧))) :=
  RMatrixSanity.map_rMatrixOp_vector k C (halfParameter k) hC i ρ Φ ⟨hE, hF, hH, hΦ⟩

end RankOne

section UniversalNumeric

/-- Over `ℚ`, in rank one with symmetrizer `d`: the first diagonal entry of the universal
R-matrix in the vector representation is that of the Cartan part
`D = exp ((h/2) (d/2) • H ⊗̂ H)`, namely `e^{h d / 4} = 1 + (d / 4) h + ⋯`. -/
theorem coeff_one_map_universalRMatrix_vector_diag (C : CartanDatum Unit) (hC : C.IsFiniteType)
    (ρ : UhB ℚ C (halfParameter ℚ) →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)
    (Φ : Hadic.completedTensor ℚ (UhB ℚ C (halfParameter ℚ)) (UhB ℚ C (halfParameter ℚ))
      →ₐ[ℚ⟦X⟧] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ⟦X⟧)
    (hE : ρ (E ℚ C (halfParameter ℚ) ()) = !![0, 1; 0, 0])
    (hF : ρ (F ℚ C (halfParameter ℚ) ()) = !![0, 0; 1, 0])
    (hH : ρ (H ℚ C (halfParameter ℚ) ()) = !![1, 0; 0, -1])
    (hΦ : ∀ a b, Φ (Hadic.tmul ℚ a b) = ρ a ⊗ₖ ρ b) :
    coeff 1 (Φ (universalRMatrix ℚ C hC ⟨[()], C.isLongestWord_singleton ()⟩) (0, 0) (0, 0)) =
      (C.d () : ℚ) / 4 := by
  rw [map_universalRMatrix_vector ℚ C hC () ρ Φ hE hF hH hΦ, Matrix.diagonal_mul]
  have h1 : (1 + (((q ℚ (halfParameter ℚ) ^ C.d () : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) -
      (((q ℚ (halfParameter ℚ) ^ C.d ())⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) •
      ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) ⊗ₖ
        (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧))) (0, 0) (0, 0) = 1 := by
    simp [Matrix.add_apply, Matrix.smul_apply]
  rw [h1, mul_one, q_coeff_one]
  simp [constantCoeff_halfParameter]
  ring

/-- Over `ℚ`, in rank one with symmetrizer `d`: the entry of the universal R-matrix that carries
`F ⊗ E` in the vector representation is `u⁻¹ (v^d - v^{-d}) = d h + ⋯`. -/
theorem coeff_one_map_universalRMatrix_vector_offDiag (C : CartanDatum Unit)
    (hC : C.IsFiniteType)
    (ρ : UhB ℚ C (halfParameter ℚ) →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)
    (Φ : Hadic.completedTensor ℚ (UhB ℚ C (halfParameter ℚ)) (UhB ℚ C (halfParameter ℚ))
      →ₐ[ℚ⟦X⟧] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ⟦X⟧)
    (hE : ρ (E ℚ C (halfParameter ℚ) ()) = !![0, 1; 0, 0])
    (hF : ρ (F ℚ C (halfParameter ℚ) ()) = !![0, 0; 1, 0])
    (hH : ρ (H ℚ C (halfParameter ℚ) ()) = !![1, 0; 0, -1])
    (hΦ : ∀ a b, Φ (Hadic.tmul ℚ a b) = ρ a ⊗ₖ ρ b) :
    coeff 1 (Φ (universalRMatrix ℚ C hC ⟨[()], C.isLongestWord_singleton ()⟩) (1, 0) (0, 1)) =
      (C.d () : ℚ) := by
  have h := coeff_one_map_rMatrixOp_singleton ρ Φ hC () hE hF hH hΦ
  rw [constantCoeff_halfParameter, Algebra.algebraMap_self, RingHom.id_apply] at h
  rw [universalRMatrix_eq_rMatrixOp, h]
  ring

/-- Over `ℚ`, in rank one: the universal R-matrix has no entry at the place of `E ⊗ F` in the
vector representation; the terms of `Θ⁻¹` are of the form `F^n ⊗̂ E^n`. -/
theorem map_universalRMatrix_vector_apply_swap (C : CartanDatum Unit) (hC : C.IsFiniteType)
    (ρ : UhB ℚ C (halfParameter ℚ) →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)
    (Φ : Hadic.completedTensor ℚ (UhB ℚ C (halfParameter ℚ)) (UhB ℚ C (halfParameter ℚ))
      →ₐ[ℚ⟦X⟧] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ⟦X⟧)
    (hE : ρ (E ℚ C (halfParameter ℚ) ()) = !![0, 1; 0, 0])
    (hF : ρ (F ℚ C (halfParameter ℚ) ()) = !![0, 0; 1, 0])
    (hH : ρ (H ℚ C (halfParameter ℚ) ()) = !![1, 0; 0, -1])
    (hΦ : ∀ a b, Φ (Hadic.tmul ℚ a b) = ρ a ⊗ₖ ρ b) :
    Φ (universalRMatrix ℚ C hC ⟨[()], C.isLongestWord_singleton ()⟩) (0, 1) (1, 0) = 0 :=
  map_rMatrixOp_singleton_apply_swap ρ Φ hC () hE hF hH hΦ

/-- The hypotheses of the three tests above are satisfied, and the values are attained: over
`ℚ`, in rank one, a vector representation `ρ` exists, with its tensor square `Φ`, and there the
universal R-matrix has the first diagonal entry `1 + (d / 4) h + ⋯`, the entry `d h + ⋯` at the
place of `F ⊗ E` and none at that of `E ⊗ F`. -/
theorem exists_vectorRep_map_universalRMatrix (C : CartanDatum Unit) (hC : C.IsFiniteType) :
    ∃ (ρ : UhB ℚ C (halfParameter ℚ) →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)
      (Φ : Hadic.completedTensor ℚ (UhB ℚ C (halfParameter ℚ)) (UhB ℚ C (halfParameter ℚ))
        →ₐ[ℚ⟦X⟧] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ⟦X⟧),
      ρ (E ℚ C (halfParameter ℚ) ()) = !![0, 1; 0, 0] ∧
        ρ (F ℚ C (halfParameter ℚ) ()) = !![0, 0; 1, 0] ∧
        ρ (H ℚ C (halfParameter ℚ) ()) = !![1, 0; 0, -1] ∧
        (∀ a b, Φ (Hadic.tmul ℚ a b) = ρ a ⊗ₖ ρ b) ∧
        coeff 1 (Φ (universalRMatrix ℚ C hC ⟨[()], C.isLongestWord_singleton ()⟩)
          (0, 0) (0, 0)) = (C.d () : ℚ) / 4 ∧
        coeff 1 (Φ (universalRMatrix ℚ C hC ⟨[()], C.isLongestWord_singleton ()⟩)
          (1, 0) (0, 1)) = (C.d () : ℚ) ∧
        Φ (universalRMatrix ℚ C hC ⟨[()], C.isLongestWord_singleton ()⟩) (0, 1) (1, 0) = 0 :=
  ⟨rankOneRep ℚ C (halfParameter ℚ), Hadic.tensorRep ℚ _ _, rankOneRep_E ℚ C _ (),
    rankOneRep_F ℚ C _ (), rankOneRep_H ℚ C _ (), Hadic.tensorRep_tmul ℚ _ _,
    coeff_one_map_universalRMatrix_vector_diag C hC _ _ (rankOneRep_E ℚ C _ ())
      (rankOneRep_F ℚ C _ ()) (rankOneRep_H ℚ C _ ()) (Hadic.tensorRep_tmul ℚ _ _),
    coeff_one_map_universalRMatrix_vector_offDiag C hC _ _ (rankOneRep_E ℚ C _ ())
      (rankOneRep_F ℚ C _ ()) (rankOneRep_H ℚ C _ ()) (Hadic.tensorRep_tmul ℚ _ _),
    map_universalRMatrix_vector_apply_swap C hC _ _ (rankOneRep_E ℚ C _ ())
      (rankOneRep_F ℚ C _ ()) (rankOneRep_H ℚ C _ ()) (Hadic.tensorRep_tmul ℚ _ _)⟩

/-- Over `ℚ`, in rank one, the universal R-matrix is not fixed by the flip of the two tensor
factors. -/
theorem completedTensorComm_universalRMatrix_ne (C : CartanDatum Unit) (hC : C.IsFiniteType) :
    Hadic.completedTensorComm ℚ (UhB ℚ C (halfParameter ℚ)) (UhB ℚ C (halfParameter ℚ))
        (universalRMatrix ℚ C hC ⟨[()], C.isLongestWord_singleton ()⟩) ≠
      universalRMatrix ℚ C hC ⟨[()], C.isLongestWord_singleton ()⟩ := by
  intro h
  have h1 := coeff_one_map_universalRMatrix_vector_offDiag C hC (rankOneRep ℚ C (halfParameter ℚ))
    (Hadic.tensorRep ℚ _ _) (rankOneRep_E ℚ C _ ()) (rankOneRep_F ℚ C _ ())
    (rankOneRep_H ℚ C _ ()) (Hadic.tensorRep_tmul ℚ _ _)
  have h2 := Hadic.tensorRep_completedTensorComm ℚ (rankOneRep ℚ C (halfParameter ℚ))
    (rankOneRep ℚ C (halfParameter ℚ))
    (universalRMatrix ℚ C hC ⟨[()], C.isLongestWord_singleton ()⟩) (1, 0) (0, 1)
  rw [h, Prod.swap_prod_mk, Prod.swap_prod_mk,
    map_universalRMatrix_vector_apply_swap C hC _ _ (rankOneRep_E ℚ C _ ())
      (rankOneRep_F ℚ C _ ()) (rankOneRep_H ℚ C _ ()) (Hadic.tensorRep_tmul ℚ _ _)] at h2
  rw [h2, map_zero] at h1
  exact (C.d_pos ()).ne' (Nat.cast_eq_zero.1 h1.symm)

/-- Over `ℚ`, in rank one, the universal R-matrix `D Θ⁻¹` is not the product `R̃ R̊` of the other
normalisation at the same parameter and along the same word: in the vector representation the
first has the entry `d h + ⋯` at the place of `F ⊗ E`, where the second has none. -/
theorem universalRMatrix_ne_rMatrix (C : CartanDatum Unit) (hC : C.IsFiniteType) :
    universalRMatrix ℚ C hC ⟨[()], C.isLongestWord_singleton ()⟩ ≠
      rMatrix ℚ C (halfParameter ℚ) hC [()] := by
  intro h
  have h1 := coeff_one_map_universalRMatrix_vector_offDiag C hC (rankOneRep ℚ C (halfParameter ℚ))
    (Hadic.tensorRep ℚ _ _) (rankOneRep_E ℚ C _ ()) (rankOneRep_F ℚ C _ ())
    (rankOneRep_H ℚ C _ ()) (Hadic.tensorRep_tmul ℚ _ _)
  have h2 : rMatrix ℚ C (halfParameter ℚ) hC [()] =
      rMatrix.quasi ℚ C (halfParameter ℚ) [()] *
        rMatrix.cartan ℚ C (halfParameter ℚ) (-halfParameter ℚ) := rfl
  rw [h, h2, map_mul, map_cartan_rankOne _ _ () (rankOneRep_H ℚ C _ ())
      (Hadic.tensorRep_tmul ℚ _ _), Matrix.mul_diagonal,
    map_quasi_singleton_apply _ _ () (rankOneRep_E ℚ C _ ()) (rankOneRep_F ℚ C _ ())
      (Hadic.tensorRep_tmul ℚ _ _), zero_mul, map_zero] at h1
  exact (C.d_pos ()).ne' (Nat.cast_eq_zero.1 h1.symm)

end UniversalNumeric

end UniversalRMatrixSanity

end UhB

end QuantumGroup
