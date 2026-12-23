import Canon.Other.Proofs.Lemmas.Knot.ClassCount
import Canon.Other.Proofs.Lemmas.Knot.DiagramExamples
import Canon.Other.Proofs.Lemmas.KnotPolynomial.StateSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbySmallDiagrams

/-!
# The bracket of the two-fold cable of a negative curl

The two-fold cable of a negative curl, with its edges in a table; its states are counted along
alternating paths that stop at the first smaller slot.
-/

noncomputable section

namespace Canon

open Finset

section LeadsPath

variable {α : Type*} (f g : α → α) (key : α → ℕ)

/-- Whether `x` is least among the first `m` points of the alternating path from `y` and their
images under `f`. -/
def leadsPath : ℕ → α → α → Bool
  | 0, _, _ => true
  | m + 1, x, y => key x ≤ key y && key x ≤ key (f y) && leadsPath m x (g (f y))

theorem leadsPath_iff (m : ℕ) (x y : α) :
    leadsPath f g key m x y = true ↔
      ∀ i < m, key x ≤ key ((g ∘ f)^[i] y) ∧ key x ≤ key (f ((g ∘ f)^[i] y)) := by
  induction m generalizing y with
  | zero => simp [leadsPath]
  | succ m ih =>
    simp only [leadsPath, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨h, h'⟩ i hi
      cases i with
      | zero => exact h
      | succ i =>
        rw [Function.iterate_succ_apply]
        exact h' i (by omega)
    · intro h
      refine ⟨h 0 (by omega), fun i hi => ?_⟩
      have := h (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this

theorem numClassesUnder_eq_card_leadsPath [Fintype α] [DecidableEq α] {f g : α → α}
    (hf : f.Involutive) (hg : g.Involutive) (key : α → ℕ) (hkey : key.Injective) :
    numClassesUnder f g =
      (univ.filter fun x => leadsPath f g key (Fintype.card α) x x = true).card := by
  rw [numClassesUnder_eq_card_least hf hg key hkey]
  refine congrArg card (filter_congr fun x _ => ?_)
  rw [leadsPath_iff]
  exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.2⟩

end LeadsPath

namespace UnorientedDiagram

/-- A diagram without free circles is determined by its edges. -/
theorem kauffmanBracket_eq_of_edge (D : UnorientedDiagram) {n : ℕ}
    (t : Fin n × Fin 4 → Fin n × Fin 4) (ht : t.Involutive) (ht' : ∀ x, t x ≠ x)
    (hn : D.numCrossings = n) (hf : D.numFreeCircles = 0)
    (he : ∀ x, (Fin.cast hn (D.edge x).1, (D.edge x).2) = t (Fin.cast hn x.1, x.2)) :
    D.kauffmanBracket =
      UnorientedDiagram.kauffmanBracket ⟨n, 0, ht.toPerm, ht, ht'⟩ := by
  obtain ⟨m, k, e, h₁, h₂⟩ := D
  obtain rfl : m = n := hn
  obtain rfl : k = 0 := hf
  obtain rfl : e = ht.toPerm := Equiv.ext he
  rfl

end UnorientedDiagram

namespace LinkDiagram

/-- The edges of the two-fold cable of a negative curl. -/
def curlCableTwo (x : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  ![![(0, 3), (2, 3), (1, 0), (0, 0)], ![(0, 2), (3, 3), (2, 1), (2, 0)],
    ![(1, 3), (1, 2), (3, 0), (0, 1)], ![(2, 2), (3, 2), (3, 1), (1, 1)]] x.1 x.2

theorem curlCableTwo_involutive : curlCableTwo.Involutive := by
    unfold Function.Involutive; decide +kernel

theorem cable_two_curl_mirror_edge :
    ∀ x : Fin (curl.mirror.cable fun _ => 2).numCrossings × Fin 4,
      (Fin.cast (show _ = 4 by decide +kernel) ((curl.mirror.cable fun _ => 2).edge x).1,
          ((curl.mirror.cable fun _ => 2).edge x).2) =
        curlCableTwo (Fin.cast (show _ = 4 by decide +kernel) x.1, x.2) := by
  decide +kernel

theorem cable_curl_mirror_numFreeCircles (k : ℕ) :
    (curl.mirror.cable fun _ => k).numFreeCircles = 0 := by
  have := curl_mirror_subsingleton
  simp only [cable, ofSuccessor]
  refine Finset.sum_eq_zero fun i hi => ?_
  have h := (Finset.mem_filter.mp hi).2 (⟨0, by decide⟩, true) (Subsingleton.elim _ _)
  simp [crossedCopies, strandCopies] at h
  omega

end LinkDiagram

/-- A slot as a number. -/
def slotIndex {n : ℕ} (x : Fin n × Fin 4) : ℕ := 4 * x.1.val + x.2.val

theorem slotIndex_injective {n : ℕ} : (slotIndex : Fin n × Fin 4 → ℕ).Injective := fun x y h => by
  simp only [slotIndex] at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- The sizes and circle numbers of the states of a table of edges. -/
def stateTable {n : ℕ} (t : Fin n × Fin 4 → Fin n × Fin 4) : Multiset (ℕ × ℕ) :=
  (univ : Finset (Finset (Fin n))).val.map fun B =>
    (B.card, (univ.filter fun x => leadsPath t
      (fun y => (y.1, if y.1 ∈ B then ![3, 2, 1, 0] y.2 else ![1, 0, 3, 2] y.2))
      slotIndex (4 * n) x x = true).card)

theorem bracketEval_kauffmanBracket_table {n : ℕ} (t : Fin n × Fin 4 → Fin n × Fin 4)
    (ht : t.Involutive) (ht' : ∀ x, t x ≠ x) {s : Multiset (ℕ × ℕ)} (hs : stateTable t = s)
    (a : ℂˣ) :
    bracketEval a (UnorientedDiagram.kauffmanBracket ⟨n, 0, ht.toPerm, ht, ht'⟩) =
      (s.map fun p => (a : ℂ) ^ ((n : ℤ) - 2 * p.1) *
        (-(a : ℂ) ^ (2 : ℤ) - (a : ℂ) ^ (-2 : ℤ)) ^ p.2).sum := by
  let D : UnorientedDiagram := ⟨n, 0, ht.toPerm, ht, ht'⟩
  have h : (univ : Finset (Finset (Fin D.numCrossings))).val.map
      (fun B => (B.card, D.stateCircles B)) = s := by
    rw [← hs]
    refine Multiset.map_congr rfl fun B _ => ?_
    refine congrArg (Prod.mk _) ?_
    show numClassesUnder _ _ + 0 = _
    rw [numClassesUnder_eq_card_leadsPath D.edge_edge (D.smoothPartner_involutive B) slotIndex
      slotIndex_injective, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
    rfl
  show bracketEval a D.kauffmanBracket = _
  rw [UnorientedDiagram.kauffmanBracket, map_sum, ← UnorientedDiagram.sum_states_eq
    (fun b c => (a : ℂ) ^ ((n : ℤ) - 2 * b) *
      (-(a : ℂ) ^ (2 : ℤ) - (a : ℂ) ^ (-2 : ℤ)) ^ c) h]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [map_mul, map_pow, bracketEval_T, bracketEval_circleValue]

namespace LinkDiagram

theorem stateTable_curlCableTwo : stateTable curlCableTwo =
    ([(0, 2), (1, 1), (1, 1), (1, 3), (1, 3), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 4),
      (3, 3), (3, 3), (3, 3), (3, 3), (4, 4)] : List (ℕ × ℕ)) := by
  decide +kernel

/-- The bracket of the two-fold cable of a negative curl. -/
theorem bracketEval_cable_two_curl_mirror (a : ℂˣ) :
    bracketEval a (curl.mirror.cable fun _ => 2).kauffmanBracket =
      1 + (a : ℂ) ^ (-4 : ℤ) + (a : ℂ) ^ (-8 : ℤ) + (a : ℂ) ^ (-12 : ℤ) := by
  rw [UnorientedDiagram.kauffmanBracket_eq_of_edge _ curlCableTwo curlCableTwo_involutive
      (by decide +kernel) _ (cable_curl_mirror_numFreeCircles 2) cable_two_curl_mirror_edge,
    bracketEval_kauffmanBracket_table _ _ _ stateTable_curlCableTwo]
  have := a.ne_zero
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map, List.sum_cons, List.sum_nil]
  push_cast
  simp only [zpow_neg, zpow_ofNat]
  norm_num
  field_simp
  ring

theorem coloredBracket_two_of_subsingleton (D : LinkDiagram) [Subsingleton D.Component]
    (x : D.Component) :
    D.coloredBracket (fun _ => 2) = (D.cable fun _ => 2).kauffmanBracket - 1 := by
  let _ : Unique D.Component := uniqueOfSubsingleton x
  have hP : ((Polynomial.X : Polynomial ℤ) ^ 2 - 1).support ⊆ {0, 2} := fun n hn => by
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one] at hn ⊢
    omega
  simp only [coloredBracket, decoratedBracket, Polynomial.Chebyshev.S_two]
  rw [Finset.sum_subset (Fintype.piFinset_subset _ (fun _ => {0, 2}) fun _ => hP)
    fun j _ hj => by
      obtain ⟨i, hi⟩ := not_forall.mp (mt Fintype.mem_piFinset.mpr hj)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Polynomial.notMem_support_iff.mp hi)]
      simp]
  rw [show Fintype.piFinset (fun _ : D.Component => ({0, 2} : Finset ℕ)) =
      {fun _ => 0, fun _ => 2} by
    ext j
    simp [Fintype.mem_piFinset, funext_iff, Unique.forall_iff]]
  rw [Finset.sum_pair (fun h => by simpa using congrFun h x)]
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, kauffmanBracket_cable_zero]
  ring

end LinkDiagram

end Canon
