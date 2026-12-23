import Canon.Quantum.CircuitDepth
import Canon.Quantum.DensityMatrix
import Canon.Quantum.Entropy.Sanity
import Canon.Quantum.LocalCircuit.Sanity
import Canon.Lemmas.Quantum.CircuitDephase
import Canon.Lemmas.Quantum.PauliString
import Canon.Lemmas.Quantum.Support.Calculus

/-!
# Tests for circuits of two-qubit gates and the depth of states

Depth zero is the identity and prepares the all-zero state alone; one gate on two qubits has depth
one; circuits compose. A rotation about the `Z` string of three qubits is not a layer. Preparable
matrices are density matrices with the entries of a partial trace, so the zero matrix has infinite
depth, and a mixed state of one qubit has depth one by means of an ancilla. Every density matrix has
finite depth, and the distribution of a measurement in the basis of bit strings costs one layer
more than the state that is measured.
-/

namespace Quantum.CircuitDepthTest

open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Depth zero is the identity. -/
theorem isTwoQubitCircuit_zero_iff (U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
    IsTwoQubitCircuit 0 U ↔ U = 1 :=
  ⟨fun ⟨V, _, h⟩ => by simpa using h, fun h => ⟨Fin.elim0, fun j => j.elim0, by simp [h]⟩⟩

/-- A single gate on at most two qubits has depth one. -/
theorem isTwoQubitCircuit_one_of_supportedOn (g : unitary (QubitSpace ι →L[ℂ] QubitSpace ι))
    (A : Finset ι) (hA : A.card ≤ 2) (hg : SupportedOn A (g : QubitSpace ι →L[ℂ] QubitSpace ι)) :
    IsTwoQubitCircuit 1 g :=
  ⟨fun _ => g, fun _ => ⟨1, ![g], ![A], fun i j h => absurd (Subsingleton.elim i j) h,
    fun i => by simpa using hA, fun i => by simpa using hg, by simp⟩, by simp⟩

/-- Two gates on disjoint pairs share a layer, wherever the qubits lie. -/
theorem isTwoQubitCircuit_two_gates (g g' : unitary (QubitSpace ι →L[ℂ] QubitSpace ι))
    (A A' : Finset ι) (hd : Disjoint A A') (hA : A.card ≤ 2) (hA' : A'.card ≤ 2)
    (hg : SupportedOn A (g : QubitSpace ι →L[ℂ] QubitSpace ι))
    (hg' : SupportedOn A' (g' : QubitSpace ι →L[ℂ] QubitSpace ι)) :
    IsTwoQubitCircuit 1 (g * g') := by
  refine ⟨fun _ => g * g', fun _ => ⟨2, ![g, g'], ![A, A'], fun i j h => ?_, fun i => ?_,
    fun i => ?_, by simp⟩, by simp⟩
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | exact hd | exact hd.symm
  · fin_cases i <;> simpa
  · fin_cases i <;> simpa

/-- Circuits compose by adding their depths, the right factor acting first. -/
theorem isTwoQubitCircuit_mul {s t : ℕ} {U U' : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (h : IsTwoQubitCircuit t U) (h' : IsTwoQubitCircuit s U') :
    IsTwoQubitCircuit (s + t) (U * U') := by
  obtain ⟨V, hV, rfl⟩ := h
  obtain ⟨V', hV', rfl⟩ := h'
  refine ⟨Fin.append V' V, fun j => ?_, ?_⟩
  · exact Fin.addCases (fun i => by simpa using hV' i) (fun i => by simpa using hV i) j
  · rw [List.ofFn_fin_append, List.reverse_append, List.prod_append]

/-- A circuit whose gates have a range so short that they meet at most two qubits is one of
two-qubit gates. -/
theorem isTwoQubitCircuit_of_isLocalCircuit (dist : ι → ι → ℕ) (w d : ℕ)
    (hw : ∀ A : Finset ι, (∀ a ∈ A, ∀ b ∈ A, dist a b ≤ w) → A.card ≤ 2)
    {U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} (h : IsLocalCircuit dist w d U) :
    IsTwoQubitCircuit d U := by
  obtain ⟨V, hV, rfl⟩ := h
  refine ⟨V, fun j => ?_, rfl⟩
  obtain ⟨m, g, A, h1, h2, h3, h4⟩ := hV j
  exact ⟨m, g, A, h1, fun i => hw _ (h3 i), h2, h4⟩

/-- The order in which the layers are listed does not change the circuits. -/
theorem isTwoQubitCircuit_iff_prod (d : ℕ) (U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
    IsTwoQubitCircuit d U ↔ ∃ L : Fin d → unitary (QubitSpace ι →L[ℂ] QubitSpace ι),
      (∀ j, IsTwoQubitLayer (L j)) ∧ U = (List.ofFn L).prod := by
  have hrev : ∀ L : Fin d → unitary (QubitSpace ι →L[ℂ] QubitSpace ι),
      List.ofFn (fun j => L j.rev) = (List.ofFn L).reverse := fun L => by
    refine List.ext_getElem (by simp) fun i h _ => ?_
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    congr 1
    ext
    simp
    omega
  constructor
  · rintro ⟨L, hL, rfl⟩
    exact ⟨fun j => L j.rev, fun j => hL _, by rw [hrev]⟩
  · rintro ⟨L, hL, rfl⟩
    exact ⟨fun j => L j.rev, fun j => hL _, by rw [hrev, List.reverse_reverse]⟩

/-- The unitary `3/5 + 4i/5 P` of a Pauli string `P` squaring to one. -/
noncomputable def rotation (P : QubitSpace ι →L[ℂ] QubitSpace ι) :
    QubitSpace ι →L[ℂ] QubitSpace ι :=
  (3 / 5 : ℂ) • 1 + (4 / 5 * Complex.I) • P

/-- The adjoint of such a rotation turns the other way. -/
theorem star_rotation {P : QubitSpace ι →L[ℂ] QubitSpace ι} (hs : star P = P) :
    star (rotation P) = (3 / 5 : ℂ) • 1 + (-(4 / 5 * Complex.I)) • P := by
  have h1 : star (1 : QubitSpace ι →L[ℂ] QubitSpace ι) = 1 := star_one _
  simp only [ContinuousLinearMap.star_eq_adjoint] at hs h1 ⊢
  simp only [rotation, map_add, map_smulₛₗ, hs, h1, map_div₀, map_mul, map_ofNat, Complex.conj_I,
    mul_neg]

/-- Such a rotation preserves the inner product. -/
theorem rotation_mem_unitary {P : QubitSpace ι →L[ℂ] QubitSpace ι} (hs : star P = P)
    (hP : P * P = 1) : rotation P ∈ unitary (QubitSpace ι →L[ℂ] QubitSpace ι) := by
  have hI : (4 / 5 * Complex.I) * (4 / 5 * Complex.I) = (-16 / 25 : ℂ) := by
    linear_combination (16 / 25 : ℂ) * Complex.I_mul_I
  have key : ∀ (a b : ℂ) ψ, P (a • ψ + b • P ψ) = a • P ψ + b • ψ := fun a b ψ => by
    rw [map_add, map_smul, map_smul, show P (P ψ) = ψ from DFunLike.congr_fun hP ψ]
  rw [Unitary.mem_iff, star_rotation hs]
  constructor <;> refine ContinuousLinearMap.ext fun ψ => ?_
  · change (3 / 5 : ℂ) • ((3 / 5 : ℂ) • ψ + (4 / 5 * Complex.I) • P ψ) +
      (-(4 / 5 * Complex.I)) • P ((3 / 5 : ℂ) • ψ + (4 / 5 * Complex.I) • P ψ) = ψ
    rw [key]
    linear_combination (norm := module) (-hI) • (ψ : QubitSpace ι)
  · change (3 / 5 : ℂ) • ((3 / 5 : ℂ) • ψ + (-(4 / 5 * Complex.I)) • P ψ) +
      (4 / 5 * Complex.I) • P ((3 / 5 : ℂ) • ψ + (-(4 / 5 * Complex.I)) • P ψ) = ψ
    rw [key]
    linear_combination (norm := module) (-hI) • (ψ : QubitSpace ι)

/-- The rotation about the `Z` string of all of three qubits is not a single layer. -/
theorem not_isTwoQubitCircuit_one (U : unitary (QubitSpace (Fin 3) →L[ℂ] QubitSpace (Fin 3)))
    (hU : (U : QubitSpace (Fin 3) →L[ℂ] QubitSpace (Fin 3)) =
      rotation (pauliZString (fun _ => 1))) : ¬ IsTwoQubitCircuit 1 U := by
  rintro ⟨L, hL, hUL⟩
  have hUL' : U = L 0 := by simpa using hUL
  obtain ⟨m, g, A, hd, hcard, hsupp, hg⟩ := hL 0
  obtain ⟨B, hB, hO⟩ := LocalCircuitTest.exists_supportedOn_conj (0 : Fin 3) m g A hd hsupp
    (pauliX 0) (LocalOperatorTest.supportedOn_pauliX 0)
  rw [← hg, ← hUL', hU, star_rotation (star_pauliZString _)] at hO
  have h0 : (0 : Fin 3) ∈ B ∧ B.card ≤ 2 := by
    rcases hB with rfl | ⟨j, hj, rfl⟩
    · simp
    · exact ⟨hj, hcard j⟩
  obtain ⟨f, hf⟩ : ∃ f, f ∉ B := by
    by_contra hc
    push Not at hc
    have : B = Finset.univ := Finset.eq_univ_of_forall hc
    simp [this] at h0
  have hcom := ((supportedOn_iff_commute B _).1 hO f hf).1
  have happ := DFunLike.congr_fun hcom.eq (EuclideanSpace.single (0 : Fin 3 → ZMod 2) (1 : ℂ))
  have hf0 : f ≠ 0 := fun h => hf (h ▸ h0.1)
  simp only [rotation, pauliX_eq_pauliXString, mul_apply_eq_comp, add_apply, smul_apply, map_add, map_smul,
    one_apply_eq_self, pauliXString_apply_single, pauliZString_apply_single] at happ
  have hv := congrArg (fun v : QubitSpace (Fin 3) =>
    v.ofLp (Pi.single 0 1 + Pi.single f 1)) happ
  fin_cases f
  · exact hf0 rfl
  · simp (decide := true) [PiLp.single_apply] at hv
    norm_num [Complex.ext_iff] at hv
  · simp (decide := true) [PiLp.single_apply] at hv
    norm_num [Complex.ext_iff] at hv

/-- The rotation about `σˣ σˣ` of the first two of three qubits after that about `σᶻ σᶻ` of the
last two is not a single layer: gates of a layer do not meet. -/
theorem not_isTwoQubitCircuit_overlap (U V : unitary (QubitSpace (Fin 3) →L[ℂ] QubitSpace (Fin 3)))
    (hU : (U : QubitSpace (Fin 3) →L[ℂ] QubitSpace (Fin 3)) = rotation (pauliXString ![1, 1, 0]))
    (hV : (V : QubitSpace (Fin 3) →L[ℂ] QubitSpace (Fin 3)) = rotation (pauliZString ![0, 1, 1])) :
    ¬ IsTwoQubitCircuit 1 (U * V) := by
  rintro ⟨L, hL, hUL⟩
  have hUL' : U * V = L 0 := by simpa using hUL
  obtain ⟨m, g, A, hd, hcard, hsupp, hg⟩ := hL 0
  obtain ⟨B, hB, hO⟩ := LocalCircuitTest.exists_supportedOn_conj (1 : Fin 3) m g A hd hsupp
    (pauliX 1) (LocalOperatorTest.supportedOn_pauliX 1)
  rw [← hg, ← hUL', Submonoid.coe_mul, star_mul, hU, hV, star_rotation (star_pauliZString _),
    star_rotation (star_pauliXString _)] at hO
  have h1 : (1 : Fin 3) ∈ B ∧ B.card ≤ 2 := by
    rcases hB with rfl | ⟨j, hj, rfl⟩
    · simp
    · exact ⟨hj, hcard j⟩
  obtain ⟨f, hf⟩ : ∃ f, f ∉ B := by
    by_contra hc
    push Not at hc
    have : B = Finset.univ := Finset.eq_univ_of_forall hc
    simp [this] at h1
  obtain ⟨hx, hz⟩ := (supportedOn_iff_commute B _).1 hO f hf
  fin_cases f
  · have happ := DFunLike.congr_fun hz.eq (EuclideanSpace.single (0 : Fin 3 → ZMod 2) (1 : ℂ))
    simp only [rotation, pauliX_eq_pauliXString, pauliZ_eq_pauliZString, mul_apply_eq_comp,
      add_apply, smul_apply, map_add, map_smul, one_apply_eq_self, pauliXString_apply_single,
      pauliZString_apply_single] at happ
    have hv := congrArg (fun v : QubitSpace (Fin 3) => v.ofLp ![1, 0, 0]) happ
    simp (decide := true) [PiLp.single_apply] at hv
    norm_num [Complex.ext_iff] at hv
  · exact hf h1.1
  · have happ := DFunLike.congr_fun hx.eq (EuclideanSpace.single (0 : Fin 3 → ZMod 2) (1 : ℂ))
    simp only [rotation, pauliX_eq_pauliXString, mul_apply_eq_comp,
      add_apply, smul_apply, map_add, map_smul, one_apply_eq_self, pauliXString_apply_single,
      pauliZString_apply_single] at happ
    have hv := congrArg (fun v : QubitSpace (Fin 3) => v.ofLp ![1, 0, 1]) happ
    simp (decide := true) [PiLp.single_apply] at hv
    norm_num [Complex.ext_iff] at hv

/-- The entries of a state left by a circuit are `∑ z, ψ (x, z) * conj (ψ (y, z))`. -/
theorem reduced_apply {a : ℕ} (ψ : QubitSpace (ι ⊕ Fin a)) (x y : ι → ZMod 2) :
    reducedState (L := fun _ => ZMod 2) (Finset.univ.map Function.Embedding.inl) ψ
        (fun q => Sum.elim x 0 q.1) (fun q => Sum.elim y 0 q.1) =
      ∑ z : Fin a → ZMod 2, ψ (Sum.elim x z) * star (ψ (Sum.elim y z)) := by
  rw [EntropyTest.reducedState_apply]
  let e : Fin a ≃ {q : ι ⊕ Fin a // q ∉ Finset.univ.map Function.Embedding.inl} :=
    Equiv.ofBijective (fun j => ⟨Sum.inr j, by simp⟩) ⟨fun i j h => by simpa using h, by
      rintro ⟨i | j, h⟩
      · simp at h
      · exact ⟨j, rfl⟩⟩
  rw [← (e.arrowCongr (Equiv.refl (ZMod 2))).sum_comp]
  refine Finset.sum_congr rfl fun z _ => ?_
  have key : ∀ u : ι → ZMod 2,
      (Equiv.piEquivPiSubtypeProd (· ∈ Finset.univ.map Function.Embedding.inl)
        (fun _ : ι ⊕ Fin a => ZMod 2)).symm
        (fun q => Sum.elim u 0 q.1, (e.arrowCongr (Equiv.refl (ZMod 2))) z) = Sum.elim u z := by
    intro u
    funext q
    rcases q with i | j
    · simp [Equiv.piEquivPiSubtypeProd]
    · simp [Equiv.piEquivPiSubtypeProd, Equiv.arrowCongr,
        show e.symm ⟨Sum.inr j, by simp⟩ = j from e.symm_apply_apply j]
  rw [key, key]

/-- A preparable matrix has these entries for some circuit on the qubits and ancillas. -/
theorem isPreparableInDepth_iff (d : ℕ) (ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    IsPreparableInDepth d ρ ↔ ∃ (a : ℕ)
      (U : unitary (QubitSpace (ι ⊕ Fin a) →L[ℂ] QubitSpace (ι ⊕ Fin a))),
      IsTwoQubitCircuit d U ∧ ∀ x y, ρ x y = ∑ z : Fin a → ZMod 2,
        (U : QubitSpace (ι ⊕ Fin a) →L[ℂ] QubitSpace (ι ⊕ Fin a)) (EuclideanSpace.single 0 1)
            (Sum.elim x z) *
          star ((U : QubitSpace (ι ⊕ Fin a) →L[ℂ] QubitSpace (ι ⊕ Fin a))
            (EuclideanSpace.single 0 1) (Sum.elim y z)) := by
  refine exists_congr fun a => exists_congr fun U => and_congr_right fun _ => ?_
  simp [← Matrix.ext_iff, reduced_apply]

/-- A preparable matrix is a density matrix. -/
theorem isDensityMatrix_of_isPreparableInDepth {d : ℕ} {ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (h : IsPreparableInDepth d ρ) : IsDensityMatrix ρ := by
  obtain ⟨a, U, -, h⟩ := (isPreparableInDepth_iff d ρ).1 h
  set ψ := (U : QubitSpace (ι ⊕ Fin a) →L[ℂ] QubitSpace (ι ⊕ Fin a)) (EuclideanSpace.single 0 1)
  have hρ : ρ = ∑ z : Fin a → ZMod 2,
      Matrix.vecMulVec (fun x => ψ (Sum.elim x z)) (star fun x => ψ (Sum.elim x z)) := by
    ext x y
    simp [h, Matrix.sum_apply, Matrix.vecMulVec_apply]
  refine ⟨hρ ▸ Matrix.posSemidef_sum _ fun z _ => Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  have hn : ‖ψ‖ = 1 := by
    have := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).2 (Unitary.coe_star_mul_self U)
      (EuclideanSpace.single 0 1)
    simpa [ψ] using this
  have : ρ.trace = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, h, EuclideanSpace.norm_sq_eq,
      ← Complex.normSq_eq_norm_sq, Complex.ofReal_sum, ← Complex.mul_conj, Complex.star_def]
    rw [← Fintype.sum_prod_type']
    exact (Equiv.sumArrowEquivProdArrow ι (Fin a) (ZMod 2)).symm.sum_comp
      fun x => ψ x * (starRingEnd ℂ) (ψ x)
  simp [this, hn]

/-- The zero matrix is prepared by no circuit. -/
theorem circuitDepth_zero_matrix :
    circuitDepth (0 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = ⊤ :=
  iInf₂_eq_top.2 fun d h => absurd (isDensityMatrix_of_isPreparableInDepth h).trace_eq_one
    (by simp)

/-- Depth zero prepares the all-zero state and nothing else. -/
theorem isPreparableInDepth_zero_iff (ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    IsPreparableInDepth 0 ρ ↔ ρ = Matrix.single 0 0 1 := by
  rw [isPreparableInDepth_iff]
  have key : ∀ (a : ℕ) (x y : ι → ZMod 2), (∑ z : Fin a → ZMod 2,
      (EuclideanSpace.single 0 1 : QubitSpace (ι ⊕ Fin a)) (Sum.elim x z) *
        star ((EuclideanSpace.single 0 1 : QubitSpace (ι ⊕ Fin a)) (Sum.elim y z))) =
      (Matrix.single 0 0 1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) x y := by
    intro a x y
    rw [Finset.sum_eq_single 0]
    · by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
        simp_all [funext_iff, Matrix.single_apply, eq_comm]
    · intro z _ hz
      have : Sum.elim x z ≠ 0 := fun h => hz (funext fun j => congrFun h (Sum.inr j))
      simp [this]
    · simp
  constructor
  · rintro ⟨a, U, hU, h⟩
    obtain rfl := (isTwoQubitCircuit_zero_iff U).1 hU
    ext x y
    rw [h, ← key a x y]
    simp
  · rintro rfl
    refine ⟨0, 1, (isTwoQubitCircuit_zero_iff _).2 rfl, fun x y => ?_⟩
    rw [← key 0 x y]
    simp

/-- The state `9/25 |0⟩⟨0| + 16/25 |1⟩⟨1|` of one qubit has depth one: one gate and an ancilla. -/
theorem circuitDepth_mixed :
    circuitDepth (Matrix.diagonal fun x : Fin 1 → ZMod 2 =>
      if x 0 = 0 then (9 / 25 : ℂ) else 16 / 25) = 1 := by
  refine le_antisymm ?_ (le_iInf₂ fun d hd => ?_)
  · have hprep : IsPreparableInDepth 1 (Matrix.diagonal fun x : Fin 1 → ZMod 2 =>
        if x 0 = 0 then (9 / 25 : ℂ) else 16 / 25) := by
      refine (isPreparableInDepth_iff _ _).2 ⟨1,
        ⟨rotation (pauliXString fun _ => 1),
          rotation_mem_unitary (star_pauliXString _) (pauliXString_mul_self _)⟩,
        isTwoQubitCircuit_one_of_supportedOn _ (Finset.univ : Finset (Fin 1 ⊕ Fin 1)) (by simp)
          (supportedOn_univ _), fun x y => ?_⟩
      obtain ⟨p, rfl⟩ : ∃ p : ZMod 2, x = fun _ => p := ⟨x 0, funext fun i => by simp [Subsingleton.elim i 0]⟩
      obtain ⟨q, rfl⟩ : ∃ q : ZMod 2, y = fun _ => q := ⟨y 0, funext fun i => by simp [Subsingleton.elim i 0]⟩
      rw [← (Equiv.funUnique (Fin 1) (ZMod 2)).symm.sum_comp]
      have hfun : ∀ c : ZMod 2, (Equiv.funUnique (Fin 1) (ZMod 2)).symm c = fun _ => c := fun c =>
        funext fun i => by simp
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl, Finset.sum_pair (by decide)]
      simp only [hfun, Matrix.diagonal_apply, funext_iff]
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) p with rfl | rfl <;>
        rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) q with rfl | rfl <;>
        simp (decide := true) [rotation, pauliXString_apply_single, PiLp.single_apply] <;> norm_num [Complex.ext_iff]
    refine le_trans (iInf₂_le (f := fun (d : ℕ) (_ : IsPreparableInDepth d _) => (d : ℕ∞)) 1
      hprep) ?_
    simp
  · rcases Nat.eq_zero_or_pos d with rfl | hpos
    · have := congrFun (congrFun ((isPreparableInDepth_zero_iff _).1 hd) 0) 0
      norm_num at this
    · exact_mod_cast hpos

/-- A gate on a single qubit is a layer. -/
theorem isTwoQubitCircuit_flip :
    IsTwoQubitCircuit 1 (⟨pauliXString (fun _ : Fin 1 => (1 : ZMod 2)),
      Unitary.mem_iff.2 ⟨by rw [star_pauliXString, pauliXString_mul_self],
        by rw [star_pauliXString, pauliXString_mul_self]⟩⟩ :
      unitary (QubitSpace (Fin 1) →L[ℂ] QubitSpace (Fin 1))) :=
  isTwoQubitCircuit_one_of_supportedOn _ Finset.univ (by simp) (supportedOn_univ _)

/-- Some unitary on three qubits is no layer. -/
theorem exists_not_isTwoQubitCircuit_one :
    ∃ U : unitary (QubitSpace (Fin 3) →L[ℂ] QubitSpace (Fin 3)), ¬ IsTwoQubitCircuit 1 U :=
  ⟨⟨rotation (pauliZString fun _ => 1),
    rotation_mem_unitary (star_pauliZString _) (pauliZString_mul_self _)⟩,
    not_isTwoQubitCircuit_one _ rfl⟩

/-- Depth zero prepares one qubit in `|0⟩`. -/
theorem isPreparableInDepth_zero_qubit :
    IsPreparableInDepth 0 (Matrix.single 0 0 1 : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ) :=
  (isPreparableInDepth_zero_iff _).2 rfl

/-- The all-zero state of one qubit has depth zero. -/
theorem circuitDepth_zero_qubit :
    circuitDepth (Matrix.single 0 0 1 : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ) = 0 :=
  le_antisymm (le_trans (iInf₂_le (f := fun (d : ℕ) (_ : IsPreparableInDepth d _) => (d : ℕ∞)) 0
    isPreparableInDepth_zero_qubit) (by simp)) bot_le

/-- One gate and one ancilla prepare a mixed state. -/
theorem isPreparableInDepth_mixed :
    ∃ d : ℕ, IsPreparableInDepth d (Matrix.diagonal fun x : Fin 1 → ZMod 2 =>
      if x 0 = 0 then (9 / 25 : ℂ) else 16 / 25) := by
  by_contra h
  push Not at h
  have := circuitDepth_mixed
  rw [circuitDepth, iInf₂_eq_top.2 fun d hd => absurd hd (h d)] at this
  exact absurd this (by simp)

/-- A state has depth at most `d` when a circuit of depth `d` prepares it. -/
theorem circuitDepth_le {d : ℕ} {ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (h : IsPreparableInDepth d ρ) : circuitDepth ρ ≤ d :=
  iInf₂_le (f := fun (d : ℕ) (_ : IsPreparableInDepth d ρ) => (d : ℕ∞)) d h

/-- Every density matrix is prepared at some depth: purify it on as many ancillas as it has terms
of rank one and reach the purification by gates. -/
theorem exists_isPreparableInDepth {ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (h : IsDensityMatrix ρ) : ∃ d, IsPreparableInDepth d ρ := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 h.posSemidef
  let u : (ι → ZMod 2) → (Fin m → ZMod 2) → ℂ := fun x z =>
    ∑ i, if z = Pi.single i 1 then v i x else 0
  have hinj : ∀ i j : Fin m, (Pi.single i 1 : Fin m → ZMod 2) = Pi.single j 1 ↔ i = j := fun i j =>
    ⟨fun h => by simpa [Pi.single_apply] using congrFun h i, fun h => h ▸ rfl⟩
  have hu : ∀ x y, ∑ z, u x z * star (u y z) = ρ x y := fun x y => by
    have hy : ∀ i, u y (Pi.single i 1) = v i y := fun i => by simp [u, hinj]
    simp only [u, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm, hv, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), Matrix.vecMulVec_apply, Pi.star_apply]
    exact congrArg (fun t => v i x * star t) (hy i)
  set ψ : QubitSpace (ι ⊕ Fin m) :=
    WithLp.toLp 2 fun q => u (fun i => q (.inl i)) (fun j => q (.inr j)) with hψ
  have hn : ‖ψ‖ = 1 := by
    have h2 : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = ρ.trace := by
      simp only [EuclideanSpace.norm_sq_eq, ← Complex.normSq_eq_norm_sq, Complex.ofReal_sum,
        ← Complex.mul_conj, Matrix.trace, Matrix.diag_apply, ← hu]
      rw [← Fintype.sum_prod_type']
      exact (Equiv.sumArrowEquivProdArrow ι (Fin m) (ZMod 2)).sum_comp
        fun p => u p.1 p.2 * star (u p.1 p.2)
    rw [h.trace_eq_one] at h2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h2)
  obtain ⟨U, hU, hUψ⟩ := Reach.exists_mem_apply_single ψ hn
  obtain ⟨d, hd⟩ := Reach.exists_circuit hU
  refine ⟨d, (isPreparableInDepth_iff _ _).2 ⟨m, U, hd, fun x y => ?_⟩⟩
  rw [hUψ, ← hu]
  rfl

/-- The depth is finite on the states and only there. -/
theorem circuitDepth_ne_top_iff (ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    circuitDepth ρ ≠ ⊤ ↔ IsDensityMatrix ρ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hρ
    exact h (iInf₂_eq_top.2 fun d hd => absurd (isDensityMatrix_of_isPreparableInDepth hd) hρ)
  · obtain ⟨d, hd⟩ := exists_isPreparableInDepth h
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top d) (circuitDepth_le hd)

/-- One more layer prepares the distribution of a measurement of every qubit in the basis of bit
strings. -/
theorem isPreparableInDepth_diag {d : ℕ} {ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (h : IsPreparableInDepth d ρ) : IsPreparableInDepth (d + 1) (Matrix.diagonal ρ.diag) := by
  obtain ⟨a, U, hU, hρ⟩ := (isPreparableInDepth_iff d ρ).1 h
  set e := (Fintype.equivFin ι).symm
  obtain ⟨U', hU', hval⟩ := Reach.exists_copy hU e
  refine (isPreparableInDepth_iff _ _).2 ⟨a + Fintype.card ι, U', hU', fun x y => ?_⟩
  rw [← (Fin.appendEquiv a (Fintype.card ι)).sum_comp, Fintype.sum_prod_type]
  simp only [show ∀ z w, Fin.appendEquiv a (Fintype.card ι) (z, w) = Fin.append z w from
    fun _ _ => rfl, hval]
  by_cases hxy : x = y
  · subst hxy
    simp [Matrix.diag_apply, hρ]
  · have : y ∘ e ≠ x ∘ e := fun h => hxy (funext fun i => by
      simpa using (congrFun h (e.symm i)).symm)
    rw [Matrix.diagonal_apply_ne _ hxy]
    symm
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun w _ => ?_
    split_ifs with h1 h2
    · exact absurd (h2.symm.trans h1) this
    all_goals simp

/-- The measured distribution has depth at most one more than the state. -/
theorem circuitDepth_diag_le (ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    circuitDepth (Matrix.diagonal ρ.diag) ≤ circuitDepth ρ + 1 := by
  by_cases h : circuitDepth ρ = ⊤
  · simp [h]
  obtain ⟨d, hd⟩ : ∃ d, IsPreparableInDepth d ρ :=
    exists_isPreparableInDepth ((circuitDepth_ne_top_iff ρ).1 h)
  classical
  have hmin := Nat.find_spec (p := fun d => IsPreparableInDepth d ρ) ⟨d, hd⟩
  refine (circuitDepth_le (isPreparableInDepth_diag hmin)).trans ?_
  rw [Nat.cast_add, Nat.cast_one]
  refine add_le_add (le_iInf₂ fun e he => ?_) le_rfl
  exact_mod_cast Nat.find_min' _ he

end Quantum.CircuitDepthTest
