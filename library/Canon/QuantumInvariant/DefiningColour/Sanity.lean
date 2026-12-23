/-
Tests for the defining representation of `sl(n)` as a colour.
-/
import Canon.QuantumInvariant.DefiningColour
import Canon.Lemmas.QuantumGroup.Sl3VectorModule
import Canon.Lemmas.QuantumInvariant.ColouredLinkValues
import Canon.Lemmas.QuantumInvariant.LinkValueExists
import Canon.Lemmas.QuantumInvariant.Sl3UnknotValue
import Canon.Lemmas.QuantumInvariant.VectorModule
import Canon.RepresentationTheory.QuantumGroup.Forms.DefiningRep

/-!
# Tests for the defining representation of `sl(n)` as a colour

The four components of `QuantumInvariant.slDefiningColour k n q` are tested in turn.

* The representation: a matrix of trace zero acts on a column vector by matrix multiplication;
  the representation is irreducible, and the line spanned by `e_0` is not stable.
* The Chevalley generators: their values on the basis vectors, the relations between them for
  the Cartan matrix of type `A_n`, and the highest weight vector `e_0`, of weight the first
  fundamental weight, unique up to a scalar.
* The quantum deformation: the matrices of `E_i`, `F_i` and `K_i`, which determine it; it is
  irreducible, with highest weight vector `e_0` of weight the first fundamental weight; for
  `sl(3)` it is the vector module `Sl3Vector.rep`, and its generators act as in
  `QuantumGroup.slDefiningRep`.
* The link invariant: it is the quantum invariant of Reshetikhin and Turaev with every component
  coloured by the module of highest weight the first fundamental weight, computed by the state
  sum of the quantum deformation itself; a framed link has exactly one value when the parameter
  is not a root of unity, and none when it is one; for `sl(2)` the values on the unknot and on
  the left-handed trefoil are those of the Jones polynomial, for `sl(3)` the unknot has the value
  `[3]`; for knots it gives the quantum invariant `QuantumInvariant.IsKnotValue`.
-/

namespace QuantumInvariant

namespace slDefiningColour

namespace Sanity

open QuantumGroup LieAlgebra.SpecialLinear

open scoped Manifold

attribute [local instance] LieRing.ofAssociativeRing

section Classical

variable (k : Type*) [Field k] (n : ℕ) (q : kˣ)

/-- The defining representation is the space of column vectors, on which a matrix of trace zero
acts by matrix multiplication. -/
theorem rep_apply (x : sl (Fin (n + 1)) k) (v : Fin (n + 1) → k) :
    (slDefiningColour k n q).1 x v = x.val.mulVec v :=
  rfl

/-- The defining representation is a representation of the Lie algebra: the bracket of two
matrices acts by the commutator of their actions. -/
theorem rep_lie (x y : sl (Fin (n + 1)) k) (v : Fin (n + 1) → k) :
    (slDefiningColour k n q).1 ⁅x, y⁆ v =
      (slDefiningColour k n q).1 x ((slDefiningColour k n q).1 y v) -
        (slDefiningColour k n q).1 y ((slDefiningColour k n q).1 x v) := by
  rw [LieHom.map_lie]
  rfl

/-- `E_i e_(i + 1) = e_i`, and `E_i` kills the other basis vectors. -/
theorem chevalley_E_apply (i : Fin n) (j : Fin (n + 1)) :
    (slDefiningColour k n q).1 ((slDefiningColour k n q).2.1 i).1 (Pi.single j 1) =
      if j = i.succ then Pi.single i.castSucc 1 else 0 := by
  show (single i.castSucc i.succ _ (1 : k)).val.mulVec (Pi.single j 1) = _
  rw [val_single, Matrix.single_one_mulVec_single]

/-- `F_i e_i = e_(i + 1)`, and `F_i` kills the other basis vectors. -/
theorem chevalley_F_apply (i : Fin n) (j : Fin (n + 1)) :
    (slDefiningColour k n q).1 ((slDefiningColour k n q).2.1 i).2.1 (Pi.single j 1) =
      if j = i.castSucc then Pi.single i.succ 1 else 0 := by
  show (single i.succ i.castSucc _ (1 : k)).val.mulVec (Pi.single j 1) = _
  rw [val_single, Matrix.single_one_mulVec_single]

/-- `H_i e_i = e_i`, `H_i e_(i + 1) = -e_(i + 1)`, and `H_i` kills the other basis vectors. -/
theorem chevalley_H_apply (i : Fin n) (j : Fin (n + 1)) :
    (slDefiningColour k n q).1 ((slDefiningColour k n q).2.1 i).2.2 (Pi.single j 1) =
      if j = i.castSucc then Pi.single j 1 else if j = i.succ then -Pi.single j 1 else 0 := by
  show (singleSubSingle i.castSucc i.succ (1 : k)).val.mulVec (Pi.single j 1) = _
  rw [val_singleSubSingle, Matrix.sub_mulVec, Matrix.single_one_mulVec_single,
    Matrix.single_one_mulVec_single]
  have h3 : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  by_cases h1 : j = i.castSucc
  · subst h1
    simp only [h3, if_true, if_false, sub_zero]
  · by_cases h2 : j = i.succ
    · subst h2
      simp only [h1, if_true, if_false, zero_sub]
    · simp only [h1, h2, if_false, sub_zero]

/-- The Chevalley generators satisfy `[E_i, F_i] = H_i` and `[E_i, F_j] = 0` for `i ≠ j`. -/
theorem chevalley_lie_E_F (i j : Fin n) :
    ⁅((slDefiningColour k n q).2.1 i).1, ((slDefiningColour k n q).2.1 j).2.1⁆ =
      if i = j then ((slDefiningColour k n q).2.1 i).2.2 else 0 := by
  apply Subtype.ext
  rw [sl_bracket]
  show (single i.castSucc i.succ _ (1 : k)).val * (single j.succ j.castSucc _ (1 : k)).val -
    (single j.succ j.castSucc _ (1 : k)).val * (single i.castSucc i.succ _ (1 : k)).val = _
  simp only [val_single, Matrix.single_mul_single_ite, Fin.succ_inj, Fin.castSucc_inj, mul_one]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, if_pos rfl, if_pos rfl]
    exact (val_singleSubSingle (i := i.castSucc) (j := i.succ) (1 : k)).symm
  · rw [if_neg hij, if_neg (Ne.symm hij), if_neg hij, sub_zero]
    rfl

/-- The Chevalley generators satisfy `[H_i, E_j] = a_(i j) E_j` and `[H_i, F_j] = -a_(i j) F_j`,
with `a` the Cartan matrix of type `A_n`. -/
theorem chevalley_lie_H (i j : Fin n) :
    ⁅((slDefiningColour k n q).2.1 i).2.2, ((slDefiningColour k n q).2.1 j).1⁆ =
        (CartanMatrix.A n i j : k) • ((slDefiningColour k n q).2.1 j).1 ∧
      ⁅((slDefiningColour k n q).2.1 i).2.2, ((slDefiningColour k n q).2.1 j).2.1⁆ =
        -(CartanMatrix.A n i j : k) • ((slDefiningColour k n q).2.1 j).2.1 := by
  have hA : CartanMatrix.A n i j =
      ((if j.castSucc = i.castSucc then 1 else 0) - (if j.castSucc = i.succ then 1 else 0)) -
        ((if j.succ = i.castSucc then 1 else 0) - (if j.succ = i.succ then 1 else 0)) := by
    simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega
  have hH : (singleSubSingle i.castSucc i.succ (1 : k)).val = Matrix.diagonal fun a =>
      (if a = i.castSucc then (1 : k) else 0) - (if a = i.succ then 1 else 0) := by
    rw [val_singleSubSingle]
    ext a b
    simp only [Matrix.sub_apply, Matrix.single_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      simp only [and_self, if_true, eq_comm]
    · have h4 : ¬ (i.castSucc = a ∧ i.castSucc = b) := fun h => hab (h.1.symm.trans h.2)
      have h5 : ¬ (i.succ = a ∧ i.succ = b) := fun h => hab (h.1.symm.trans h.2)
      simp only [hab, h4, h5, if_false, sub_zero]
  constructor
  · apply Subtype.ext
    rw [sl_bracket]
    show (singleSubSingle i.castSucc i.succ (1 : k)).val *
        (single j.castSucc j.succ _ (1 : k)).val -
      (single j.castSucc j.succ _ (1 : k)).val * (singleSubSingle i.castSucc i.succ (1 : k)).val =
      (CartanMatrix.A n i j : k) • (single j.castSucc j.succ _ (1 : k)).val
    rw [hH, val_single, Matrix.diagonal_mul_single_eq, Matrix.single_mul_diagonal_eq,
      sub_eq_add_neg, Matrix.single_neg, ← Matrix.single_add, Matrix.smul_single, hA]
    congr 1
    push_cast
    ring
  · apply Subtype.ext
    rw [sl_bracket]
    show (singleSubSingle i.castSucc i.succ (1 : k)).val *
        (single j.succ j.castSucc _ (1 : k)).val -
      (single j.succ j.castSucc _ (1 : k)).val * (singleSubSingle i.castSucc i.succ (1 : k)).val =
      -(CartanMatrix.A n i j : k) • (single j.succ j.castSucc _ (1 : k)).val
    rw [hH, val_single, Matrix.diagonal_mul_single_eq, Matrix.single_mul_diagonal_eq,
      sub_eq_add_neg, Matrix.single_neg, ← Matrix.single_add, Matrix.smul_single, hA]
    congr 1
    push_cast
    ring

/-- The first basis vector `e_0` is a highest weight vector, of weight the first fundamental
weight: every `E_i` kills it, `H_0 e_0 = e_0` and `H_i e_0 = 0` for `i ≠ 0`. -/
theorem chevalley_highestWeight (i : Fin n) :
    (slDefiningColour k n q).1 ((slDefiningColour k n q).2.1 i).1 (Pi.single 0 1) = 0 ∧
      (slDefiningColour k n q).1 ((slDefiningColour k n q).2.1 i).2.2 (Pi.single 0 1) =
        if i.val = 0 then Pi.single 0 1 else 0 := by
  have h1 : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  have h2 : ((0 : Fin (n + 1)) = i.castSucc) ↔ i.val = 0 := by
    rw [Fin.ext_iff]
    simp [eq_comm]
  rw [chevalley_E_apply, chevalley_H_apply, if_neg h1, if_neg h1]
  simp only [h2, true_and]

/-- A vector killed by every `E_i` is a multiple of `e_0`: the highest weight vector is unique up
to a scalar. -/
theorem eq_smul_single_of_chevalley_E_apply_eq_zero (v : Fin (n + 1) → k)
    (hv : ∀ i, (slDefiningColour k n q).1 ((slDefiningColour k n q).2.1 i).1 v = 0) :
    v = v 0 • Pi.single 0 1 := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp
  · have h := congrFun (hv i) i.castSucc
    have e : (slDefiningColour k n q).1 ((slDefiningColour k n q).2.1 i).1 v i.castSucc =
        v i.succ := by
      show (single i.castSucc i.succ _ (1 : k)).val.mulVec v i.castSucc = _
      rw [val_single, Matrix.single_mulVec, Function.update_self, one_mul]
    rw [e] at h
    rw [h]
    simp

/-- The second basis vector is not a highest weight vector: `E_0 e_1 = e_0` is not zero. -/
theorem chevalley_E_apply_single_one_ne_zero :
    (slDefiningColour k (n + 1) q).1 ((slDefiningColour k (n + 1) q).2.1 0).1
      (Pi.single 1 1) ≠ 0 := by
  simp only [chevalley_E_apply, Fin.succ_zero_eq_one, if_true]
  intro h
  have h1 := congrFun h (Fin.castSucc 0)
  simp at h1

/-- The defining representation is irreducible: a subspace stable under `sl(n + 1)` is zero or
everything. -/
theorem rep_irreducible (W : Submodule k (Fin (n + 1) → k))
    (hW : ∀ x, ∀ v ∈ W, (slDefiningColour k n q).1 x v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W).1 hbot
  obtain ⟨c, hc⟩ : ∃ c, v c ≠ 0 := by
    by_contra h
    exact hv0 (funext fun c => by_contra fun hc => h ⟨c, hc⟩)
  have h1 : ∀ a, a ≠ c → (Pi.single a 1 : Fin (n + 1) → k) ∈ W := by
    intro a hac
    have h := hW (single a c hac 1) v hvW
    have e : (slDefiningColour k n q).1 (single a c hac 1) v = v c • Pi.single a 1 := by
      show (single a c hac (1 : k)).val.mulVec v = _
      rw [val_single, Matrix.single_mulVec, one_mul]
      funext b
      simp [Function.update_apply, Pi.single_apply]
    rw [e] at h
    have h' := W.smul_mem (v c)⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h'
  have h2 : (Pi.single c 1 : Fin (n + 1) → k) ∈ W := by
    by_cases hex : ∃ a, a ≠ c
    · obtain ⟨a, hac⟩ := hex
      have h := hW (single c a (Ne.symm hac) 1) _ (h1 a hac)
      have e : (slDefiningColour k n q).1 (single c a (Ne.symm hac) 1) (Pi.single a 1) =
          Pi.single c 1 := by
        show (single c a _ (1 : k)).val.mulVec (Pi.single a 1) = _
        rw [val_single, Matrix.single_one_mulVec_single, if_pos rfl]
      rwa [e] at h
    · have hv : (v c)⁻¹ • v = Pi.single c 1 := by
        funext b
        have hb : b = c := by_contra fun hb => hex ⟨b, hb⟩
        subst hb
        simp [inv_mul_cancel₀ hc]
      rw [← hv]
      exact W.smul_mem _ hvW
  refine eq_top_iff.2 fun t _ => ?_
  rw [← Finset.univ_sum_single t]
  refine W.sum_mem fun a _ => ?_
  have ha : (Pi.single a 1 : Fin (n + 1) → k) ∈ W := by
    by_cases h : a = c
    · exact h ▸ h2
    · exact h1 a h
  have h3 := W.smul_mem (t a) ha
  rwa [← Pi.single_smul, smul_eq_mul, mul_one] at h3

/-- The line spanned by `e_0` is not stable under `sl(n + 1)` for `n ≥ 1`: `F_0 e_0 = e_1`. -/
theorem span_single_zero_not_stable :
    ¬ ∀ x, ∀ v ∈ Submodule.span k {(Pi.single 0 1 : Fin (n + 2) → k)},
      (slDefiningColour k (n + 1) q).1 x v ∈
        Submodule.span k {(Pi.single 0 1 : Fin (n + 2) → k)} := by
  intro h
  have h1 := h ((slDefiningColour k (n + 1) q).2.1 0).2.1 _ (Submodule.subset_span rfl)
  simp only [chevalley_F_apply, Fin.castSucc_zero, if_true] at h1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
  have h2 := congrFun hc (Fin.succ 0)
  simp at h2

end Classical

section Quantum

variable (k : Type*) [Field k] (n : ℕ) (q : kˣ)

/-- In the quantum deformation `E_i` acts by the matrix of the Chevalley generator `E_i` of
`sl(n + 1)`, when `q ^ 2 ≠ 1`. -/
theorem quantumRep_E (hq : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0) (i : Fin n) :
    (slDefiningColour k n q).2.2.1 (Uq.E k q _ i) = ((slDefiningColour k n q).2.1 i).1.val := by
  show quantumRep k n q _ = _
  unfold quantumRep
  rw [dif_pos hq, Uq.liftRootLattice_E]
  rfl

/-- In the quantum deformation `F_i` acts by the matrix of the Chevalley generator `F_i` of
`sl(n + 1)`, when `q ^ 2 ≠ 1`. -/
theorem quantumRep_F (hq : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0) (i : Fin n) :
    (slDefiningColour k n q).2.2.1 (Uq.F k q _ i) =
      ((slDefiningColour k n q).2.1 i).2.1.val := by
  show quantumRep k n q _ = _
  unfold quantumRep
  rw [dif_pos hq, Uq.liftRootLattice_F]
  rfl

/-- In the quantum deformation `K_i e_j = q ^ (δ_(i, j) - δ_(i + 1, j)) e_j`, when
`q ^ 2 ≠ 1`. -/
theorem quantumRep_K_apply (hq : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0) (i : Fin n)
    (j : Fin (n + 1)) :
    ((slDefiningColour k n q).2.2.1 (Uq.K k q _ (Finsupp.single i 1))).mulVec (Pi.single j 1) =
      ((q ^ ((if j = i.castSucc then 1 else 0) - (if j = i.succ then 1 else 0) : ℤ) : kˣ) : k) •
        (Pi.single j 1 : Fin (n + 1) → k) := by
  show (quantumRep k n q _).mulVec _ = _
  unfold quantumRep
  rw [dif_pos hq, Uq.liftRootLattice_K_single]
  show (Matrix.diagonal _).mulVec _ = _
  rw [Matrix.diagonal_mulVec_single, mul_one, ← Pi.single_smul, smul_eq_mul, mul_one]
  have h3 : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  by_cases h1 : j = i.castSucc
  · subst h1
    simp only [h3, if_true, if_false, sub_zero]
  · by_cases h2 : j = i.succ
    · subst h2
      simp only [h1, if_true, if_false, zero_sub]
    · simp only [h1, h2, if_false, sub_zero]

/-- In the quantum deformation `E_i F_i - F_i E_i` acts by the matrix of the Chevalley generator
`H_i`: on this module `(K_i - K_i⁻¹) / (q - q⁻¹)` is `H_i`. -/
theorem quantumRep_E_mul_F_sub (hq : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0) (i : Fin n) :
    (slDefiningColour k n q).2.2.1 (Uq.E k q _ i * Uq.F k q _ i - Uq.F k q _ i * Uq.E k q _ i) =
      ((slDefiningColour k n q).2.1 i).2.2.val := by
  rw [map_sub, map_mul, map_mul, quantumRep_E k n q hq, quantumRep_F k n q hq, ← sl_bracket,
    chevalley_lie_E_F, if_pos rfl]

/-- For `q ^ 2 = 1`, where the quantum group has no relation `[E_i, F_i] = (K_i - K_i⁻¹) /
(q - q⁻¹)`, the value is the module with `E_i` and `F_i` acting by zero and `K_i` by the
identity. -/
theorem quantumRep_of_sub_inv_eq_zero (hq : (q : k) - ((q⁻¹ : kˣ) : k) = 0) (i : Fin n) :
    (slDefiningColour k n q).2.2.1 (Uq.E k q _ i) = 0 ∧
      (slDefiningColour k n q).2.2.1 (Uq.F k q _ i) = 0 ∧
        (slDefiningColour k n q).2.2.1 (Uq.K k q _ (Finsupp.single i 1)) = 1 := by
  have h : ¬ ((q : k) - ((q⁻¹ : kˣ) : k) ≠ 0) := fun h => h hq
  refine ⟨?_, ?_, ?_⟩
  · show quantumRep k n q _ = _
    unfold quantumRep
    rw [dif_neg h, Uq.liftRootLattice_E]
  · show quantumRep k n q _ = _
    unfold quantumRep
    rw [dif_neg h, Uq.liftRootLattice_F]
  · show quantumRep k n q _ = _
    unfold quantumRep
    rw [dif_neg h, Uq.liftRootLattice_K_single]
    rfl

/-- The quantum deformation is the only module of the quantum group on `k ^ (n + 1)` with these
matrices for the generators: a module on which `E_i`, `F_i` act by the matrix units
`e_(i, i + 1)`, `e_(i + 1, i)` and `K_i` by the diagonal matrix with entries
`q ^ (δ_(i, j) - δ_(i + 1, j))` is the quantum deformation. -/
theorem eq_quantumRep (hq : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0)
    (ρ : Uq k q (RootDatum.rootLattice (CartanDatum.typeA n)) →ₐ[k]
      Matrix (Fin (n + 1)) (Fin (n + 1)) k)
    (hE : ∀ i, ρ (Uq.E k q _ i) = Matrix.single i.castSucc i.succ 1)
    (hF : ∀ i, ρ (Uq.F k q _ i) = Matrix.single i.succ i.castSucc 1)
    (hK : ∀ i, ρ (Uq.K k q _ (Finsupp.single i 1)) = Matrix.diagonal fun j =>
      ((q ^ ((if j = i.castSucc then 1 else 0) - (if j = i.succ then 1 else 0) : ℤ) : kˣ) : k)) :
    ρ = (slDefiningColour k n q).2.2.1 := by
  refine Uq.hom_ext_rootLattice (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · rw [hE, quantumRep_E k n q hq]
    exact (val_single _ _ _ _).symm
  · rw [hF, quantumRep_F k n q hq]
    exact (val_single _ _ _ _).symm
  · rw [hK]
    refine (Matrix.toLin'.injective (LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_)).symm
    simp only [LinearMap.comp_apply, LinearMap.single_apply, Matrix.toLin'_apply]
    rw [quantumRep_K_apply k n q hq, Matrix.diagonal_mulVec_single, mul_one, ← Pi.single_smul,
      smul_eq_mul, mul_one]

/-- For `sl(3)` the quantum deformation is the vector module `Sl3Vector.rep` of quantum
`sl(3)`, given by explicit matrices of size three. -/
theorem quantumRep_two (hq : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0) :
    (slDefiningColour k 2 q).2.2.1 = Sl3Vector.rep q hq := by
  refine (eq_quantumRep k 2 q hq _ (fun i => ?_) (fun i => ?_) (fun i => ?_)).symm
  · rw [Sl3Vector.rep_E]
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [Sl3Vector.E]
  · rw [Sl3Vector.rep_F]
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [Sl3Vector.F]
  · rw [Sl3Vector.rep_K]
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [Sl3Vector.K]

/-- The quantum deformation is irreducible when `q ^ 2 ≠ 1`: a subspace stable under the quantum
group is zero or everything. -/
theorem quantumRep_irreducible (hq : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0)
    (W : Submodule k (Fin (n + 1) → k))
    (hW : ∀ u, ∀ v ∈ W, ((slDefiningColour k n q).2.2.1 u).mulVec v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W).1 hbot
  refine eq_top_iff.2 fun t _ => ?_
  obtain ⟨u, hu⟩ := exists_mulVec_eq_of_chain_generators (slDefiningColour k n q).2.2.1
    (fun i => (quantumRep_E k n q hq i).trans (val_single _ _ _ _))
    (fun i => (quantumRep_F k n q hq i).trans (val_single _ _ _ _)) hv0 t
  rw [← hu]
  exact hW u v hvW

/-- The generators `E_i`, `F_i` and `K_i` act on the quantum deformation as they do in
`QuantumGroup.slDefiningRep`, the module of the quantum group of `sl(n + 1)` given by generators
and relations. -/
theorem quantumRep_eq_slDefiningRep (hq : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0) (i : Fin n)
    (v : Fin (n + 1) → k) :
    ((slDefiningColour k n q).2.2.1 (Uq.E k q _ i)).mulVec v =
        slDefiningRep n q (UqAt.gen _ _ _ (.E i)) v ∧
      ((slDefiningColour k n q).2.2.1 (Uq.F k q _ i)).mulVec v =
        slDefiningRep n q (UqAt.gen _ _ _ (.F i)) v ∧
      ((slDefiningColour k n q).2.2.1 (Uq.K k q _ (Finsupp.single i 1))).mulVec v =
        slDefiningRep n q (UqAt.gen _ _ _ (.K i)) v := by
  have hgen : ∀ g : Gen (Fin n),
      slDefiningRep n q (UqAt.gen _ _ _ g) v = (slDefiningMatrix q g).mulVec v := fun g => by
    simp [slDefiningRep, UqAt.gen, RingQuot.liftAlgHom_mkAlgHom_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [hgen, quantumRep_E k n q hq]
    rfl
  · rw [hgen, quantumRep_F k n q hq]
    rfl
  · rw [hgen]
    show (quantumRep k n q _).mulVec v = _
    unfold quantumRep
    rw [dif_pos hq, Uq.liftRootLattice_K_single]
    show (Matrix.diagonal _).mulVec v = (Matrix.diagonal _).mulVec v
    congr 2
    funext j
    unfold slDefiningWeight
    congr 2
    have h3 : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
    by_cases h1 : j = i.castSucc
    · subst h1
      simp only [h3, if_true, if_false, sub_zero]
    · by_cases h2 : j = i.succ
      · subst h2
        simp only [h1, if_true, if_false, zero_sub]
      · simp only [h1, h2, if_false, sub_zero]

variable (s : kˣ)

/-- In the quantum deformation the first basis vector `e_0` is a highest weight vector, of weight
the first fundamental weight: it is a weight vector of this weight, killed by every `E_i`. -/
theorem quantumRep_highestWeight (hs : ¬ IsOfFinOrder s) :
    IsWeightVector (CartanDatum.typeA n) s
        (slDefiningColour k n (s ^ (CartanDatum.typeA n).index)).2.2.1
        (fun i => if i.val = 0 then 1 else 0) (Pi.single 0 1) ∧
      IsSingular (CartanDatum.typeA n) s
        (slDefiningColour k n (s ^ (CartanDatum.typeA n).index)).2.2.1 (Pi.single 0 1) := by
  have hq := pow_index_sub_inv_ne_zero (CartanDatum.typeA n) s
    (CartanDatum.isFiniteType_typeA n) hs
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [quantumRep_K_apply k n _ hq]
    have h1 : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    have h2 : ((0 : Fin (n + 1)) = i.castSucc) ↔ i.val = 0 := by
      rw [Fin.ext_iff]
      simp [eq_comm]
    have hd : ((CartanDatum.typeA n).d i : ℤ) = 1 := rfl
    simp only [h1, h2, if_false, sub_zero, hd, one_mul]
  · rw [quantumRep_E k n _ hq]
    exact (chevalley_highestWeight k n (s ^ (CartanDatum.typeA n).index) i).1

/-- The quantum deformation is the irreducible module of highest weight the first fundamental
weight, when the parameter is not a root of unity: every vector that is not zero generates it,
and it has a singular vector of this weight. -/
theorem isHighestWeightSum_quantumRep (hs : ¬ IsOfFinOrder s) :
    IsLinkValue.IsHighestWeightSum (CartanDatum.typeA n) s
      (slDefiningColour k n (s ^ (CartanDatum.typeA n).index)).2.2.1
      (fun _ i => if i.val = 0 then 1 else 0) := by
  have hq := pow_index_sub_inv_ne_zero (CartanDatum.typeA n) s
    (CartanDatum.isFiniteType_typeA n) hs
  refine isHighestWeightSum_of_chain_generators s _
    (fun i => (quantumRep_E k n _ hq i).trans (val_single _ _ _ _))
    (fun i => (quantumRep_F k n _ hq i).trans (val_single _ _ _ _)) (fun i => ?_)
  show quantumRep k n _ _ = _
  unfold quantumRep
  rw [dif_pos hq, Uq.liftRootLattice_K_single]
  rfl

/-- The first fundamental weight is the only highest weight of the quantum deformation, when the
parameter is not a root of unity. -/
theorem eq_of_isHighestWeightSum_quantumRep (hs : ¬ IsOfFinOrder s) {wt : Fin n → ℤ}
    (h : IsLinkValue.IsHighestWeightSum (CartanDatum.typeA n) s
      (slDefiningColour k n (s ^ (CartanDatum.typeA n).index)).2.2.1 fun _ => wt) :
    wt = fun i => if i.val = 0 then 1 else 0 := by
  have hq := pow_index_sub_inv_ne_zero (CartanDatum.typeA n) s
    (CartanDatum.isFiniteType_typeA n) hs
  refine eq_of_isHighestWeightSum_of_chain_generators s _ hs
    (fun i => (quantumRep_E k n _ hq i).trans (val_single _ _ _ _)) (fun i => ?_) h
  show quantumRep k n _ _ = _
  unfold quantumRep
  rw [dif_pos hq, Uq.liftRootLattice_K_single]
  rfl

end Quantum

section Link

variable (k : Type*) [Field k] (n : ℕ) (q s : kˣ) {m : ℕ}
  (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)

/-- The invariant is the quantum invariant of Reshetikhin and Turaev with every component
coloured by the irreducible module of highest weight the first fundamental weight, for a root
`s` of `q` of exponent the determinant of the Cartan matrix. -/
theorem isValue_iff (x : k) :
    (slDefiningColour k n q).2.2.2 s L x ↔
      s ^ (CartanDatum.typeA n).index = q ∧
        IsLinkValue (CartanDatum.typeA n) s L (fun _ i => if i.val = 0 then 1 else 0) x := by
  constructor
  · rintro ⟨hq, wt, hwt, hx⟩
    have h := eq_of_isHighestWeightSum_quantumRep k n s hx.1 hwt
    subst h
    exact ⟨hq, hx⟩
  · rintro ⟨hq, hx⟩
    exact ⟨hq, _, isHighestWeightSum_quantumRep k n s hx.1, hx⟩

/-- The invariant is computed from the quantum deformation itself: on the closure of a braid
word `w`, with the blackboard framing, its value is the state sum of Reshetikhin and Turaev on
`w` for the quantum deformation of the defining representation and its braiding, every
component being coloured by this module. -/
theorem isValue_braidValue (hs : ¬ IsOfFinOrder s) {N : ℕ} (w : List (Fin (N - 1) × Bool))
    (e : Fin m → ReshetikhinTuraev.Component w) (hL : Braid.IsFramedClosure w L e)
    {w₀ : List (Fin n)} (hw₀ : (CartanDatum.typeA n).IsLongestWord w₀) :
    (slDefiningColour k n (s ^ (CartanDatum.typeA n).index)).2.2.2 s L
      (IsLinkValue.braidValue (CartanDatum.typeA n) s
        (slDefiningColour k n (s ^ (CartanDatum.typeA n).index)).2.2.1
        (fun _ i => if i.val = 0 then 1 else 0)
        (braiding (CartanDatum.typeA n) s
          (slDefiningColour k n (s ^ (CartanDatum.typeA n).index)).2.2.1
          (slDefiningColour k n (s ^ (CartanDatum.typeA n).index)).2.2.1 w₀) w
        fun κ μ => if ∃ c, e c = κ ∧ (fun i : Fin n => if i.val = 0 then (1 : ℤ) else 0) = μ
          then 1 else 0) :=
  (isValue_iff k n _ s L _).2 ⟨rfl, hs, N, w, e, hL, n + 1, _, _,
    isHighestWeightSum_quantumRep k n s hs, fun _ => ⟨0, rfl⟩, w₀, hw₀, rfl⟩

/-- The invariant is a function of the framed link: when `s` is not a root of unity, a framed
link has exactly one value, for every rank. -/
theorem existsUnique_isValue (hs : ¬ IsOfFinOrder s) :
    ∃! x : k, (slDefiningColour k n (s ^ (CartanDatum.typeA n).index)).2.2.2 s L x := by
  obtain ⟨x, hx, hu⟩ := existsUnique_isLinkValue (CartanDatum.typeA n) s
    (CartanDatum.isFiniteType_typeA n) hs L (fun _ i => if i.val = 0 then 1 else 0)
    (fun _ i => by
      show (0 : ℤ) ≤ if i.val = 0 then 1 else 0
      split_ifs <;> decide)
  exact ⟨x, (isValue_iff k n _ s L x).2 ⟨rfl, hx⟩,
    fun y hy => hu y ((isValue_iff k n _ s L y).1 hy).2⟩

/-- There is a value only for a root `s` of `q`: `s ^ D = q`, with `D` the determinant of the
Cartan matrix. -/
theorem pow_index_eq_of_isValue {x : k} (h : (slDefiningColour k n q).2.2.2 s L x) :
    s ^ (CartanDatum.typeA n).index = q :=
  ((isValue_iff k n q s L x).1 h).1

/-- There is no value when `s` is a root of unity. -/
theorem not_isValue_of_isOfFinOrder (hs : IsOfFinOrder s) (x : k) :
    ¬ (slDefiningColour k n q).2.2.2 s L x :=
  fun h => ((isValue_iff k n q s L x).1 h).2.1 hs

/-- The invariant is an invariant of framed links: two framed links with isotopic underlying
links and the same framings have the same values. -/
theorem isValue_of_isotopic
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (hLL' : L.toLink.IsotopicB L'.toLink) (hfr : L.framing = L'.framing) {x : k}
    (h : (slDefiningColour k n q).2.2.2 s L x) : (slDefiningColour k n q).2.2.2 s L' x := by
  obtain ⟨hq, hx⟩ := (isValue_iff k n q s L x).1 h
  obtain ⟨y, hy, -⟩ := existsUnique_isLinkValue (CartanDatum.typeA n) s
    (CartanDatum.isFiniteType_typeA n) hx.1 L' (fun _ i => if i.val = 0 then 1 else 0)
    (fun _ i => by
      show (0 : ℤ) ≤ if i.val = 0 then 1 else 0
      split_ifs <;> decide)
  have hxy := hx.eq_mul_of_isotopic hy hLL'
  simp only [hfr, sub_self, zpow_zero, Finset.prod_const_one, Units.val_one, one_mul] at hxy
  rw [hxy] at hy
  exact (isValue_iff k n q s L' x).2 ⟨hq, hy⟩

/-- A change of the framing of one component by `a` multiplies the invariant by the `a`-th power
of the twist scalar `v ^ (ϖ₁, ϖ₁ + 2ρ)` of the module. -/
theorem isValue_update_framing {x : k} (h : (slDefiningColour k n q).2.2.2 s L x) (c : Fin m)
    (a : ℤ) :
    (slDefiningColour k n q).2.2.2 s
      ⟨L.toLink, Function.update L.framing c (L.framing c + a)⟩
      ((((s ^ IsKnotValue.scaledCasimir (CartanDatum.typeA n)
        (fun i => if i.val = 0 then 1 else 0)) ^ a : kˣ) : k) * x) := by
  obtain ⟨hq, hx⟩ := (isValue_iff k n q s L x).1 h
  exact (isValue_iff k n q s _ _).2 ⟨hq, hx.update_framing c a⟩

/-- For `sl(2)` the determinant of the Cartan matrix is `2`, and the unknot with the framing `f`
has the value `s ^ (3 f) (q + q⁻¹)` with `q = s ^ 2`: the value `q + q⁻¹` of the Jones polynomial
on the unknot with the framing zero, and the twist scalar `s ^ 3 = q ^ (3 / 2)` for each unit
of the framing. -/
theorem isValue_unknot_iff (hs : ¬ IsOfFinOrder s) (f : ℤ) (x : k) :
    (slDefiningColour k 1 (s ^ (2 : ℤ))).2.2.2 s
        (⟨Knot.unknot.toSphere, fun _ => f⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) x ↔
      x = ((s ^ (3 * f) : kˣ) : k) * (((s ^ (2 : ℤ) : kˣ) : k) + ((s ^ (-2 : ℤ) : kˣ) : k)) := by
  have hwt : (fun (_ : Fin 1) (i : Fin 1) => if i.val = 0 then (1 : ℤ) else 0) =
      fun _ _ => 1 := by
    funext _ i
    rw [if_pos (Fin.val_eq_zero i)]
  have h := isLinkValue_unknot_typeA_one_standard_framing s hs f
  rw [isValue_iff, hwt, index_typeA_one]
  exact ⟨fun hx => hx.2.unique h, fun hx => ⟨rfl, hx ▸ h⟩⟩

/-- For `sl(2)` the left-handed trefoil with the framing `-3` has the value
`s ^ (-7) + s ^ (-3) + s - s ^ 9`, with `q = s ^ 2`: the Jones polynomial of the left-handed
trefoil in the normalisation of the framed invariant. -/
theorem isValue_leftTrefoil_iff (hs : ¬ IsOfFinOrder s) (x : k) :
    (slDefiningColour k 1 (s ^ (2 : ℤ))).2.2.2 s
        (⟨Knot.leftTrefoil.toSphere, fun _ => -3⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) x ↔
      x = ((s ^ (-7 : ℤ) : kˣ) : k) + ((s ^ (-3 : ℤ) : kˣ) : k) + (s : k) -
        ((s ^ (9 : ℤ) : kˣ) : k) := by
  have hwt : (fun (_ : Fin 1) (i : Fin 1) => if i.val = 0 then (1 : ℤ) else 0) =
      fun _ _ => 1 := by
    funext _ i
    rw [if_pos (Fin.val_eq_zero i)]
  have h := isLinkValue_leftTrefoil_typeA_one_standard s hs
  rw [isValue_iff, hwt, index_typeA_one]
  exact ⟨fun hx => hx.2.unique h, fun hx => ⟨rfl, hx ▸ h⟩⟩

/-- For `sl(3)` the determinant of the Cartan matrix is `3`, and the unknot with the framing zero
has the value `q⁻² + 1 + q²` with `q = s ^ 3`: the quantum integer `[3]`, the quantum dimension
of the defining representation of `sl(3)`. -/
theorem isValue_unknot_three_iff (hs : ¬ IsOfFinOrder s) (x : k) :
    (slDefiningColour k 2 (s ^ (3 : ℤ))).2.2.2 s
        (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) x ↔
      x = ((s ^ (-6 : ℤ) : kˣ) : k) + 1 + ((s ^ (6 : ℤ) : kˣ) : k) := by
  have h := isLinkValue_unknot_typeA_two_vector s hs
  rw [isValue_iff, index_typeA_two]
  exact ⟨fun hx => hx.2.unique h, fun hx => ⟨rfl, hx ▸ h⟩⟩

/-- For a knot, the invariant with its dependence on the framing divided out is the quantum
invariant `θ` of knots, `QuantumInvariant.IsKnotValue`, for the module of highest weight the
first fundamental weight. -/
theorem isKnotValue_iff (κ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (x : k) :
    IsKnotValue (CartanDatum.typeA n) s (fun i => if i.val = 0 then 1 else 0) κ x ↔
      ∃ (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (y : k), L.toLink.IsotopicB κ.toSphere ∧
          (slDefiningColour k n (s ^ (CartanDatum.typeA n).index)).2.2.2 s L y ∧
            x = IsKnotValue.deframe (CartanDatum.typeA n) s
              (fun i => if i.val = 0 then 1 else 0) (L.framing 0) y := by
  constructor
  · rintro ⟨L, y, hL, hy, hx⟩
    exact ⟨L, y, hL, (isValue_iff k n _ s L y).2 ⟨rfl, hy⟩, hx⟩
  · rintro ⟨L, y, hL, hy, hx⟩
    exact ⟨L, y, hL, ((isValue_iff k n _ s L y).1 hy).2, hx⟩

end Link

end Sanity

end slDefiningColour

end QuantumInvariant
