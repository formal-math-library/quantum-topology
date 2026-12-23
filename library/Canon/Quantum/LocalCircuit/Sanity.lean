import Canon.Quantum.CliffordHierarchy.Sanity
import Canon.Quantum.LocalCircuit
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Dist

/-!
# Tests for circuits of bounded depth and range

A gate of range at most `w` is a circuit of depth `1`, gates on disjoint sets share a layer,
circuits compose by adding depths, and a single layer can spread an operator on one qubit only
over a set of diameter at most `w`: the controlled-NOT of two distant qubits is no circuit of
smaller range, and two overlapping controlled-NOTs on a line need depth `2`.
-/

namespace Quantum

namespace LocalCircuitTest

open LocalOperatorTest (supportedOn_one supportedOn_mono supportedOn_mul supportedOn_star
  supportedOn_univ supportedOn_pauliX mul_comm_of_supportedOn_of_disjoint supportedOn_empty_iff
  supportedOn_iff_commute cnot cnot_apply_single supportedOn_cnot)
open CliffordTest (clm_ext_single pauli pauli_single cnot_mem_unitary)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {dist : ι → ι → ℕ} {w t : ℕ}

/-- A single gate of range at most `w` is a layer. -/
theorem isCircuitLayer_gate (g : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) (A : Finset ι)
    (hg : SupportedOn A (g : QubitSpace ι →L[ℂ] QubitSpace ι))
    (hA : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ w) : IsCircuitLayer dist w g :=
  ⟨1, ![g], ![A], fun i j h => absurd (Subsingleton.elim i j) h,
    fun i => by simpa using hg, fun i => by simpa using hA, by simp⟩

/-- The identity is a layer of every range. -/
theorem isCircuitLayer_one : IsCircuitLayer dist w (1 : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :=
  isCircuitLayer_gate 1 ∅ (supportedOn_one _) (by simp)

/-- A layer is a circuit of depth `1`. -/
theorem isLocalCircuit_one_iff (U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
    IsLocalCircuit dist w 1 U ↔ IsCircuitLayer dist w U := by
  refine ⟨fun ⟨V, hV, h⟩ => ?_, fun h => ⟨fun _ => U, fun _ => h, by simp⟩⟩
  simp at h
  exact h ▸ hV 0

/-- A circuit of depth `0` is the identity, whatever its range. -/
theorem isLocalCircuit_zero_iff (U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
    IsLocalCircuit dist w 0 U ↔ U = 1 :=
  ⟨fun ⟨V, _, h⟩ => by simpa using h, fun h => ⟨Fin.elim0, fun j => j.elim0, by simp [h]⟩⟩

/-- The depth of a circuit may be increased. -/
theorem isLocalCircuit_succ {U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (h : IsLocalCircuit dist w t U) : IsLocalCircuit dist w (t + 1) U := by
  obtain ⟨V, hV, rfl⟩ := h
  refine ⟨Fin.cons 1 V, fun j => ?_, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) j
    · simpa using isCircuitLayer_one
    · simpa using hV i
  · simp [List.ofFn_succ]

/-- The range of a circuit may be increased. -/
theorem isLocalCircuit_range_mono {w' : ℕ} (hw : w ≤ w')
    {U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} (h : IsLocalCircuit dist w t U) :
    IsLocalCircuit dist w' t U := by
  obtain ⟨V, hV, rfl⟩ := h
  refine ⟨V, fun j => ?_, rfl⟩
  obtain ⟨m, g, A, h1, h2, h3, h4⟩ := hV j
  exact ⟨m, g, A, h1, h2, fun i a ha b hb => (h3 i a ha b hb).trans hw, h4⟩

/-- Circuits compose by adding their depths, the right factor acting first. -/
theorem isLocalCircuit_mul {s : ℕ} {U U' : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (h : IsLocalCircuit dist w t U) (h' : IsLocalCircuit dist w s U') :
    IsLocalCircuit dist w (s + t) (U * U') := by
  obtain ⟨V, hV, rfl⟩ := h
  obtain ⟨V', hV', rfl⟩ := h'
  refine ⟨Fin.append V' V, fun j => ?_, ?_⟩
  · exact Fin.addCases (fun i => by simpa using hV' i) (fun i => by simpa using hV i) j
  · rw [List.ofFn_fin_append, List.reverse_append, List.prod_append]

/-- When the range covers the whole register every unitary is a circuit of depth `1`. -/
theorem isLocalCircuit_of_forall_le (hw : ∀ a b, dist a b ≤ w)
    (U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) : IsLocalCircuit dist w 1 U :=
  (isLocalCircuit_one_iff U).mpr
    (isCircuitLayer_gate U Finset.univ (supportedOn_univ _) fun a _ b _ => hw a b)

/-- Two gates on disjoint sets share a layer. -/
theorem isLocalCircuit_two_gates (g g' : unitary (QubitSpace ι →L[ℂ] QubitSpace ι))
    (A A' : Finset ι) (hd : Disjoint A A')
    (hg : SupportedOn A (g : QubitSpace ι →L[ℂ] QubitSpace ι))
    (hg' : SupportedOn A' (g' : QubitSpace ι →L[ℂ] QubitSpace ι))
    (hA : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ w) (hA' : ∀ a ∈ A', ∀ b ∈ A', dist a b ≤ w) :
    IsLocalCircuit dist w 1 (g * g') := by
  refine (isLocalCircuit_one_iff _).mpr ⟨2, ![g, g'], ![A, A'], fun i j h => ?_, fun i => ?_,
    fun i => ?_, by simp⟩
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | exact hd | exact hd.symm
  · fin_cases i <;> simpa
  · fin_cases i <;> simpa

/-- A layer maps an operator on one qubit to an operator on that qubit alone or on the set of the
gate that acts on it. -/
theorem exists_supportedOn_conj (i : ι) :
    ∀ (m : ℕ) (g : Fin m → unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) (A : Fin m → Finset ι),
      Pairwise (fun i j => Disjoint (A i) (A j)) →
      (∀ j, SupportedOn (A j) (g j : QubitSpace ι →L[ℂ] QubitSpace ι)) →
      ∀ O, SupportedOn {i} O → ∃ B : Finset ι, (B = {i} ∨ ∃ j, i ∈ A j ∧ B = A j) ∧
        SupportedOn B (((List.ofFn g).prod : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) *
          O * star (((List.ofFn g).prod : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
            QubitSpace ι →L[ℂ] QubitSpace ι)) := by
  intro m
  induction m with
  | zero => exact fun g A _ _ O hO => ⟨{i}, .inl rfl, by simpa using hO⟩
  | succ m ih =>
    intro g A hd hg O hO
    obtain ⟨B, hB, hR⟩ := ih (fun j => g j.succ) (fun j => A j.succ)
      (fun a b h => hd fun h' => h (Fin.succ_injective _ h')) (fun j => hg j.succ) O hO
    simp only [List.ofFn_succ, List.prod_cons, Submonoid.coe_mul, star_mul, mul_assoc] at hR ⊢
    by_cases hi : i ∈ A 0
    · refine ⟨A 0, .inr ⟨0, hi, rfl⟩, ?_⟩
      have hB0 : B ⊆ A 0 := by
        rcases hB with rfl | ⟨j, hj, rfl⟩
        · simpa using hi
        · exact absurd hi (Finset.disjoint_left.mp (hd (Fin.succ_ne_zero j)) hj)
      have h := supportedOn_mul (supportedOn_mul (hg 0) (supportedOn_mono hB0 hR))
        (supportedOn_star (hg 0))
      simpa [mul_assoc] using h
    · refine ⟨B, hB.imp id fun ⟨j, hj, h⟩ => ⟨j.succ, hj, h⟩, ?_⟩
      have hdis : Disjoint (A 0) B := by
        rcases hB with rfl | ⟨j, _, rfl⟩
        · simpa using hi
        · exact hd (Fin.succ_ne_zero j).symm
      have hc := mul_comm_of_supportedOn_of_disjoint hdis (hg 0) hR
      have hu : (g 0 : QubitSpace ι →L[ℂ] QubitSpace ι) *
          star (g 0 : QubitSpace ι →L[ℂ] QubitSpace ι) = 1 := Unitary.coe_mul_star_self (g 0)
      simp only [← mul_assoc] at hR hc ⊢
      rw [hc, mul_assoc, hu, mul_one]
      exact hR

/-- A layer of range `w` spreads an operator on one qubit over a set of diameter at most `w`. -/
theorem exists_diam_le_conj {U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (hdist : ∀ a, dist a a = 0) (hU : IsCircuitLayer dist w U) (i : ι) {O}
    (hO : SupportedOn {i} O) : ∃ B : Finset ι, (∀ a ∈ B, ∀ b ∈ B, dist a b ≤ w) ∧ i ∈ B ∧
      SupportedOn B ((U : QubitSpace ι →L[ℂ] QubitSpace ι) * O *
        star (U : QubitSpace ι →L[ℂ] QubitSpace ι)) := by
  obtain ⟨m, g, A, hd, hg, hw, rfl⟩ := hU
  obtain ⟨B, hB, h⟩ := exists_supportedOn_conj i m g A hd hg O hO
  rcases hB with rfl | ⟨j, hj, rfl⟩
  · exact ⟨{i}, by simp [hdist], by simp, h⟩
  · exact ⟨A j, hw j, hj, h⟩

/-- An operator supported on a set commutes with the phase flips outside it. -/
theorem apply_flip_eq {B : Finset ι} {b : ι} (hb : b ∉ B) (c : ι → ZMod 2)
    (h : SupportedOn B (pauliXString c)) : c b = 0 := by
  have hc := ((supportedOn_iff_commute B _).mp h b hb).2
  rw [pauliZ_eq_pauliZString] at hc
  by_contra hne
  have hbit : c b = 1 := (bit_eq_zero_or_one _).resolve_left hne
  have hz := (commute_pauliXString_pauliZString_iff c (Pi.single b 1)).mp hc
  simp [hbit] at hz

/-- The controlled-NOT of two qubits at distance greater than `w` is not a circuit of depth `1` and
range `w`. -/
theorem not_isLocalCircuit_cnot (hdist : ∀ a, dist a a = 0) {e f : ι} (hef : e ≠ f)
    (hw : w < dist e f) :
    ¬ IsLocalCircuit dist w 1
      (⟨cnot e f, cnot_mem_unitary hef⟩ : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) := by
  intro h
  obtain ⟨B, hB, he, hs⟩ := exists_diam_le_conj hdist ((isLocalCircuit_one_iff _).mp h) e
    (supportedOn_pauliX e)
  have hconj : cnot e f * pauliX e * star (cnot e f) =
      pauliXString (Pi.single e 1 + Pi.single f 1) := by
    have hm : cnot e f * pauliX e = pauliXString (Pi.single e 1 + Pi.single f 1) * cnot e f :=
      clm_ext_single fun y => by
        rcases bit_eq_zero_or_one (y e) with hy | hy <;>
          simp [hy, mul_apply_eq_comp, cnot_apply_single hef, pauliX_eq_pauliXString,
            pauliXString_apply_single, ← Pi.single_add, add_left_comm, add_comm,
            (by decide : (1 : ZMod 2) + 1 = 0)]
    rw [hm, mul_assoc, Unitary.mul_star_self_of_mem (cnot_mem_unitary hef), mul_one]
  rw [show ((⟨cnot e f, cnot_mem_unitary hef⟩ : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
    QubitSpace ι →L[ℂ] QubitSpace ι) = cnot e f from rfl, hconj] at hs
  have hf : f ∉ B := fun hf => absurd (hB e he f hf) (not_le.mpr hw)
  have := apply_flip_eq hf _ hs
  simp [hef.symm] at this

/-- On a line of three qubits two overlapping controlled-NOTs of neighbours form a circuit of
depth `2` and range `1` that is not one of depth `1`: the sets of a layer are disjoint. -/
theorem not_isLocalCircuit_depth_one :
    ∃ U : unitary (QubitSpace (Fin 3) →L[ℂ] QubitSpace (Fin 3)),
      IsLocalCircuit (fun a b : Fin 3 => Nat.dist a b) 1 2 U ∧
        ¬ IsLocalCircuit (fun a b : Fin 3 => Nat.dist a b) 1 1 U := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  let G (e f : Fin 3) (h : e ≠ f) : unitary (QubitSpace (Fin 3) →L[ℂ] QubitSpace (Fin 3)) :=
    ⟨cnot e f, cnot_mem_unitary h⟩
  have hgate (e f : Fin 3) (h : e ≠ f) (hd : Nat.dist e f ≤ 1) :
      IsLocalCircuit (fun a b : Fin 3 => Nat.dist a b) 1 1 (G e f h) :=
    (isLocalCircuit_one_iff _).mpr (isCircuitLayer_gate _ {e, f} (supportedOn_cnot e f)
      (by simp [Nat.dist_comm (f : ℕ) e, Nat.dist_self, hd]))
  refine ⟨G 1 2 h12 * G 0 1 h01, isLocalCircuit_mul (hgate 1 2 h12 (by decide))
    (hgate 0 1 h01 (by decide)), fun h => ?_⟩
  obtain ⟨B, hB, h0, hs⟩ := exists_diam_le_conj (ι := Fin 3)
    (dist := fun a b : Fin 3 => Nat.dist a b) (fun a => Nat.dist_self _)
    ((isLocalCircuit_one_iff _).mp h) 0 (supportedOn_pauliX 0)
  have hm : ((G 1 2 h12 * G 0 1 h01 : unitary _) :
        QubitSpace (Fin 3) →L[ℂ] QubitSpace (Fin 3)) * pauliX 0 =
      pauliXString 1 *
        ((G 1 2 h12 * G 0 1 h01 : unitary _) : QubitSpace (Fin 3) →L[ℂ] QubitSpace (Fin 3)) :=
    clm_ext_single fun y => by
      simp only [G, Submonoid.coe_mul, mul_apply_eq_comp, cnot_apply_single h01,
        cnot_apply_single h12, pauliX_eq_pauliXString, pauliXString_apply_single]
      congr 1
      funext j
      fin_cases j <;> simp <;> ring
  rw [hm, mul_assoc, Unitary.mul_star_self_of_mem (SetLike.coe_mem _), mul_one] at hs
  have h2 : (2 : Fin 3) ∉ B := fun h2 => absurd (hB 0 h0 2 h2) (by decide)
  simpa using apply_flip_eq h2 _ hs

/-- The inverse of a layer is a layer on the same sets. -/
theorem isCircuitLayer_inv {U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (h : IsCircuitLayer dist w U) : IsCircuitLayer dist w U⁻¹ := by
  obtain ⟨m, g, A, hd, hg, hw, rfl⟩ := h
  refine ⟨m, fun i => (g i.rev)⁻¹, fun i => A i.rev, fun i j hij => hd fun h => hij
    (Fin.rev_injective h), fun i => ?_, fun i => hw _, ?_⟩
  · simp only [← Unitary.star_eq_inv, Unitary.coe_star]
    exact supportedOn_star (hg _)
  · rw [List.prod_inv_reverse, List.map_ofFn]
    congr 1
    apply List.ext_getElem (by simp)
    intro n h1 h2
    simp at h1 h2 ⊢
    congr 2
    simp [Fin.ext_iff]
    omega

/-- The inverse of a circuit has the same depth and range. -/
theorem isLocalCircuit_inv {U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (h : IsLocalCircuit dist w t U) : IsLocalCircuit dist w t U⁻¹ := by
  induction t generalizing U with
  | zero => rw [isLocalCircuit_zero_iff] at h ⊢; rw [h, inv_one]
  | succ t ih =>
    obtain ⟨V, hV, rfl⟩ := h
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append, mul_inv_rev, List.prod_singleton]
    have h0 := (isLocalCircuit_one_iff (dist := dist) (w := w) (V 0)⁻¹).mpr
      (isCircuitLayer_inv (hV 0))
    exact isLocalCircuit_mul h0 (ih ⟨fun j => V j.succ, fun j => hV _, rfl⟩)

/-- The light cone: a circuit of depth `t` and range `w` spreads an operator by at most `t * w`. -/
theorem supportedOn_lightCone (hself : ∀ a, dist a a = 0)
    (htri : ∀ a b c, dist a c ≤ dist a b + dist b c) :
    ∀ (t : ℕ) (U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)), IsLocalCircuit dist w t U →
      ∀ (B : Finset ι) O, SupportedOn B O →
        SupportedOn (Finset.univ.filter fun b => ∃ a ∈ B, dist a b ≤ t * w)
          ((U : QubitSpace ι →L[ℂ] QubitSpace ι) * O *
            star (U : QubitSpace ι →L[ℂ] QubitSpace ι)) := by
  intro t
  induction t with
  | zero =>
    intro U hU B O hO
    rw [(isLocalCircuit_zero_iff U).mp hU]
    simpa using supportedOn_mono (fun b hb => by
      simpa using ⟨b, hb, hself b⟩) hO
  | succ t ih =>
    rintro U ⟨V, hV, rfl⟩ B O hO
    set W : unitary (QubitSpace ι →L[ℂ] QubitSpace ι) := V 0 with hW
    set B₁ := Finset.univ.filter fun b => ∃ a ∈ B, dist a b ≤ w with hB₁
    have h1 : SupportedOn B₁ ((W : QubitSpace ι →L[ℂ] QubitSpace ι) * O *
        star (W : QubitSpace ι →L[ℂ] QubitSpace ι)) := by
      refine (supportedOn_iff_commute B₁ _).mpr fun f hf => ?_
      have key : ∀ P, SupportedOn {f} P →
          ((W : QubitSpace ι →L[ℂ] QubitSpace ι) * O * star (W : QubitSpace ι →L[ℂ] QubitSpace ι))
            * P = P * ((W : QubitSpace ι →L[ℂ] QubitSpace ι) * O *
              star (W : QubitSpace ι →L[ℂ] QubitSpace ι)) := by
        intro P hP
        obtain ⟨C, hC, hfC, hCs⟩ := exists_diam_le_conj hself (isCircuitLayer_inv (hV 0)) f hP
        have hdis : Disjoint B C := Finset.disjoint_left.mpr fun a ha haC => hf (by
          simpa [hB₁] using ⟨a, ha, (hC a haC f hfC)⟩)
        have hc := mul_comm_of_supportedOn_of_disjoint hdis hO hCs
        rw [← hW, ← Unitary.star_eq_inv, Unitary.coe_star, star_star] at hc
        have h2 := congrArg (fun X => (W : QubitSpace ι →L[ℂ] QubitSpace ι) * X *
          star (W : QubitSpace ι →L[ℂ] QubitSpace ι)) hc
        have hu : (W : QubitSpace ι →L[ℂ] QubitSpace ι) *
            star (W : QubitSpace ι →L[ℂ] QubitSpace ι) = 1 := Unitary.coe_mul_star_self W
        have hu' : ∀ X, (W : QubitSpace ι →L[ℂ] QubitSpace ι) *
            (star (W : QubitSpace ι →L[ℂ] QubitSpace ι) * X) = X := fun X => by
          rw [← mul_assoc, hu, one_mul]
        simpa only [mul_assoc, hu', hu, mul_one] using h2
      exact ⟨key _ (supportedOn_pauliX f), key _ (LocalOperatorTest.supportedOn_pauliZ f)⟩
    have h2 := ih _ ⟨fun j => V j.succ, fun j => hV _, rfl⟩ B₁ _ h1
    have hsub : (Finset.univ.filter fun b => ∃ a ∈ B₁, dist a b ≤ t * w) ⊆
        Finset.univ.filter fun b => ∃ a ∈ B, dist a b ≤ (t + 1) * w := fun b hb => by
      simp only [hB₁, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      obtain ⟨a, ⟨c, hc, hca⟩, hab⟩ := hb
      exact ⟨c, hc, (htri c a b).trans (by rw [add_mul, one_mul, add_comm]; omega)⟩
    convert supportedOn_mono hsub h2 using 1
    simp only [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
      Submonoid.coe_mul, star_mul, mul_assoc, hW]

/-- A Pauli operator is transversal: a circuit of depth `1` whose gates act on single qubits. -/
theorem isLocalCircuit_pauli (hself : ∀ a, dist a a = 0) (a b : ι → ZMod 2) :
    IsLocalCircuit dist 0 1 (pauli a b) := by
  refine (isLocalCircuit_one_iff _).mpr ⟨Fintype.card ι,
    fun i => pauli (Pi.single ((Fintype.equivFin ι).symm i) (a ((Fintype.equivFin ι).symm i)))
      (Pi.single ((Fintype.equivFin ι).symm i) (b ((Fintype.equivFin ι).symm i))),
    fun i => {(Fintype.equivFin ι).symm i}, fun i j h => ?_, fun i => ?_, fun i => by simp [hself],
    ?_⟩
  · simpa using fun he => h ((Fintype.equivFin ι).symm.injective he)
  · refine (supportedOn_iff_commute _ _).mpr fun f hf => ?_
    have hne : (Fintype.equivFin ι).symm i ≠ f := fun h => hf (by simp [h])
    change pauliString _ _ * pauliX f = pauliX f * pauliString _ _ ∧
      pauliString _ _ * pauliZ f = pauliZ f * pauliString _ _
    simp [pauliString_mul_pauliX, pauliString_mul_pauliZ, Pi.single_eq_of_ne hne.symm]
  · have hl : ∀ l : List ι, l.Nodup →
        ((l.map fun e => pauli (Pi.single e (a e)) (Pi.single e (b e))).prod :
          unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) =
        pauli (fun e => if e ∈ l then a e else 0) (fun e => if e ∈ l then b e else 0) := by
      intro l
      induction l with
      | nil =>
        intro _
        ext1
        simp [pauli, ← Pi.zero_def, pauliXString_zero, pauliZString_zero]
      | cons e l ih =>
        intro hn
        obtain ⟨he, hn⟩ := List.nodup_cons.mp hn
        rw [List.map_cons, List.prod_cons, ih hn]
        ext1
        change pauliString _ _ * pauliString _ _ = pauliString _ _
        rw [pauliString_mul, single_dotProduct, if_neg he, mul_zero, bitSign_zero, one_smul]
        congr 1 <;> funext x <;> by_cases hx : x = e <;> simp [hx, he]
    have h := hl ((List.finRange (Fintype.card ι)).map (Fintype.equivFin ι).symm)
      ((List.nodup_finRange _).map (Fintype.equivFin ι).symm.injective)
    rw [List.map_map, ← List.ofFn_eq_map] at h
    simp only [Function.comp_def] at h
    rw [h]
    congr 1 <;> funext e <;> rw [if_pos] <;>
      exact List.mem_map.mpr ⟨Fintype.equivFin ι e, List.mem_finRange _, by simp⟩

end LocalCircuitTest

end Quantum
