import Canon.Other.Proofs.Lemmas.Braid.Word.NatLetters
import Canon.Other.Proofs.Lemmas.HopfAlgebra.Ribbon
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidBeads.Cycles

/-!
# The bead value of a closed braid word

The positions at the top of a word name the strands. A strand that ends in a position at the
bottom goes on as the strand that starts in that position, and where it is closed up it gets the
inverse of the balanced element, which stays to the left of the beads of the word.

## Main definitions

* `Canon.BraidBeads.closedWordValue`: the value of a closed word.

## Main results

* `Canon.BraidBeads.closedWordValue_append_comm`: it is invariant under rotations of the word.
-/

noncomputable section

open scoped TensorProduct
open Function

namespace Canon.BraidBeads

open BraidGroup CableFormula

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}
  (hv : IsRibbonElement R v) {ι : Type*} [DecidableEq ι]

/-- The inverse of the balanced element on every strand. -/
def closingBeads (ι : Type*) : ⨂[k] _ : ι, H :=
  PiTensorProduct.tprod k fun _ => HopfAlgebra.antipode k (balancedElement hv)

include hv in
/-- The legs of a crossing commute with a pair of inverse balanced elements. -/
theorem commute_crossingElement (o : Bool) :
    Commute (HopfAlgebra.antipode k (balancedElement hv) ⊗ₜ[k]
      HopfAlgebra.antipode k (balancedElement hv)) (BeadCalculus.crossingElement hv o) := by
  have hG := (isPivotalElement_balancedElement hv).isGroupLikeElem
  set G := balancedElement hv
  let u : (H ⊗[k] H)ˣ := ⟨G ⊗ₜ[k] G, HopfAlgebra.antipode k G ⊗ₜ[k] HopfAlgebra.antipode k G,
    by rw [Algebra.TensorProduct.tmul_mul_tmul, hG.mul_antipode_cancel,
      Algebra.TensorProduct.one_def],
    by rw [Algebra.TensorProduct.tmul_mul_tmul, hG.antipode_mul_cancel,
      Algebra.TensorProduct.one_def]⟩
  have hc := hv.isUniversalRMatrix.flip_comul_mul G
  rw [hG.comul_eq_tmul_self] at hc
  have h₁ : Commute (u : H ⊗[k] H) R := by simpa [tensorFlip, u, Commute, SemiconjBy] using hc
  cases o
  · exact (h₁.units_inv_left).units_inv_right (u := hv.isUniversalRMatrix.isUnit.unit)
  · exact h₁.units_inv_left

/-- One bead as a tensor of beads. -/
theorem single_eq_tprod (p : ι) (a : H) :
    single k p a = PiTensorProduct.tprod k (Pi.mulSingle p a) := rfl

/-- A tensor of equal beads commutes with two legs with which their pair commutes. -/
theorem commute_tprod_legs {g : H} {z : H ⊗[k] H} (hz : Commute (g ⊗ₜ[k] g) z) {p q : ι}
    (h : p ≠ q) :
    Commute (PiTensorProduct.tprod k fun _ : ι => g) (legs k p q z) := by
  have hl : ∀ a b : H, legs k p q (a ⊗ₜ[k] b) =
      PiTensorProduct.tprod k (update (update (1 : ι → H) q b) p a) := fun a b => by
    rw [legs_tmul, single_eq_tprod, single_eq_tprod, PiTensorProduct.tprod_mul_tprod]
    congr 1
    funext r
    by_cases hp : r = p <;> by_cases hq : r = q <;>
      simp_all [Pi.mulSingle]
  let c : ι → H := fun _ => g
  have key : ∀ a b : H, (PiTensorProduct.tprod k c) * legs k p q (a ⊗ₜ[k] b) =
      PiTensorProduct.tprod k (update (update c q (g * b)) p (g * a)) ∧
      legs k p q (a ⊗ₜ[k] b) * (PiTensorProduct.tprod k c) =
      PiTensorProduct.tprod k (update (update c q (b * g)) p (a * g)) := fun a b => by
    rw [hl, PiTensorProduct.tprod_mul_tprod, PiTensorProduct.tprod_mul_tprod]
    constructor <;> congr 1 <;> funext r <;> by_cases hp : r = p <;> by_cases hq : r = q <;>
      simp_all [c]
  let B : H →ₗ[k] H →ₗ[k] ⨂[k] _ : ι, H := LinearMap.mk₂ k
    (fun a b => PiTensorProduct.tprod k (update (update c q b) p a))
    (fun a a' b => MultilinearMap.map_update_add _ _ _ _ _)
    (fun r a b => MultilinearMap.map_update_smul _ _ _ _ _)
    (fun a b b' => by
      simp only [Function.update_comm h.symm]; exact MultilinearMap.map_update_add _ _ _ _ _)
    (fun r a b => by
      simp only [Function.update_comm h.symm]; exact MultilinearMap.map_update_smul _ _ _ _ _)
  have lhs : ∀ w, (PiTensorProduct.tprod k c) * legs k p q w =
      TensorProduct.lift B ((g ⊗ₜ[k] g) * w) := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rw [(key a b).1, Algebra.TensorProduct.tmul_mul_tmul]; rfl
    | add x y hx hy => simp [mul_add, hx, hy]
  have rhs : ∀ w, legs k p q w * (PiTensorProduct.tprod k c) =
      TensorProduct.lift B (w * (g ⊗ₜ[k] g)) := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rw [(key a b).2, Algebra.TensorProduct.tmul_mul_tmul]; rfl
    | add x y hx hy => simp [add_mul, hx, hy]
  exact (lhs z).trans ((congrArg _ hz.eq).trans (rhs z).symm)

/-- The inverse balanced elements commute with the beads of a word on distinct strands. -/
theorem commute_closingBeads : ∀ (w : List (ℕ × Bool)) (ν : ℕ → ι) {M : ℕ},
    (∀ a ∈ w, a.1 + 2 ≤ M) → Set.InjOn ν (Set.Iio M) →
    Commute (closingBeads hv ι) (strandBeads hv w ν)
  | [], _, _, _, _ => Commute.one_right _
  | a :: w, ν, M, hb, hν => by
    have ha := hb a List.mem_cons_self
    have hne : ν a.1 ≠ ν (a.1 + 1) := fun e => absurd
      (hν (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) e) (by omega)
    refine (commute_closingBeads w _ (fun b hb' => hb b (List.mem_cons_of_mem _ hb'))
      (hν.comp (Equiv.injective _).injOn fun q hq => ?_)).mul_right ?_
    · simp only [Set.mem_Iio, Equiv.swap_apply_def] at hq ⊢
      split_ifs <;> omega
    · unfold letterBeads
      split
      · exact commute_tprod_legs (commute_crossingElement hv _) hne
      · exact commute_tprod_legs (commute_crossingElement hv _) hne.symm

/-- The inverse balanced elements are unchanged by renaming. -/
theorem rename_closingBeads {κ : Type*} [DecidableEq κ] (e : ι ≃ κ) :
    rename e (closingBeads hv ι) = closingBeads hv κ := rename_tprod e _

section Word

variable {n : ℕ} [NeZero n]

/-- The strands named by their positions at the top. -/
def topName (q : ℕ) : Fin n := Fin.ofNat n q

theorem topName_val (q : Fin n) : topName (q : ℕ) = q := by simp [topName]

theorem injOn_topName : Set.InjOn (topName (n := n)) (Set.Iio n) := fun a ha b hb e => by
  have := congrArg Fin.val e
  simpa [topName, Nat.mod_eq_of_lt (Set.mem_Iio.1 ha), Nat.mod_eq_of_lt (Set.mem_Iio.1 hb)]
    using this

omit [NeZero n] in
/-- The names at the bottom of a word. -/
theorem endNames_natLetters {α : Type*} : ∀ (w : BraidWord n) (ν : ℕ → α) (q : Fin n),
    endNames (natLetters w) ν q = ν (toPerm (ofWord w) q)
  | [], ν, q => by rw [ofWord_nil, map_one]; rfl
  | a :: w, ν, q => by
    show endNames (natLetters w) (ν ∘ Equiv.swap (a.1 : ℕ) (a.1 + 1)) q = _
    rw [endNames_natLetters w, toPerm_ofWord_cons, Equiv.Perm.mul_apply, Function.comp_apply]
    congr 1
    set y := toPerm (ofWord w) q
    simp only [Equiv.swap_apply_def, Fin.ext_iff, left, right]
    split_ifs <;> simp_all

/-- The beads of a word on the strands named by their positions at the top. -/
def wordBeads (w : BraidWord n) : ⨂[k] _ : Fin n, H := strandBeads hv (natLetters w) topName

/-- The value of a closed braid word: the evaluation of its beads along the strands, which go on
from the bottom to the top. -/
def closedWordValue (μ : H →ₗ[k] k) (w : BraidWord n) : k :=
  cycleTrace μ (toPerm (ofWord w))⁻¹ (closingBeads hv (Fin n) * wordBeads hv w)

omit [NeZero n] in
theorem natLetters_append (u w : BraidWord n) :
    natLetters (u ++ w : BraidWord n) = natLetters u ++ natLetters w :=
  List.map_append

theorem strandBeads_congr : ∀ (w : List (ℕ × Bool)) {ν ν' : ℕ → ι} {M : ℕ},
    (∀ a ∈ w, a.1 + 2 ≤ M) → (∀ q < M, ν q = ν' q) → strandBeads hv w ν = strandBeads hv w ν'
  | [], _, _, _, _, _ => rfl
  | a :: w, ν, ν', M, hb, h => by
    have ha := hb a List.mem_cons_self
    rw [strandBeads, strandBeads, h a.1 (by omega), h (a.1 + 1) (by omega),
      strandBeads_congr w (fun b hb' => hb b (List.mem_cons_of_mem _ hb')) fun q hq =>
        show (ν ∘ _) q = (ν' ∘ _) q from h _ (by
          simp only [Equiv.swap_apply_def]; split_ifs <;> omega)]

/-- Beads named from below a word are the renamed beads named from its own top. -/
theorem strandBeads_endNames (u w : BraidWord n) :
    strandBeads hv (natLetters w) (endNames (natLetters u) (topName (n := n))) =
      rename (toPerm (ofWord u)) (wordBeads hv w) := by
  rw [wordBeads, rename_strandBeads]
  refine strandBeads_congr hv _ (fun _ => CableFormula.add_two_le_of_mem_natLetters (w := w))
      fun q hq => ?_
  have := endNames_natLetters u (topName (n := n)) ⟨q, hq⟩
  simp only [topName_val] at this
  rw [this]
  exact congrArg (toPerm (ofWord u)) (Fin.ext (by simp [topName, Nat.mod_eq_of_lt hq]))

theorem wordBeads_append (u w : BraidWord n) :
    wordBeads hv (u ++ w : BraidWord n) =
      rename (toPerm (ofWord u)) (wordBeads hv w) * wordBeads hv u := by
  rw [← strandBeads_endNames, wordBeads, natLetters_append, strandBeads_append]
  rfl

/-- The value of a closed word is invariant under rotation of the word. -/
theorem closedWordValue_append_comm {μ : H →ₗ[k] k} (hμ : ∀ x y, μ (x * y) = μ (y * x))
    (u w : BraidWord n) :
    closedWordValue hv μ (u ++ w : BraidWord n) = closedWordValue hv μ (w ++ u : BraidWord n) := by
  simp only [closedWordValue, wordBeads_append, ofWord_append, map_mul]
  set πu := toPerm (ofWord u)
  set πw := toPerm (ofWord w)
  rw [← cycleTrace_rename hμ (πw * πu)⁻¹ πu]
  have e₁ : πu.permCongr (πw * πu)⁻¹ = (πu * πw)⁻¹ := by
    ext x
    simp [Equiv.Perm.inv_def, Equiv.Perm.mul_def]
  rw [e₁, ← mul_assoc, cycleTrace_mul_comm hμ]
  have e₂ : rename ((πu * πw)⁻¹).symm (wordBeads hv u) =
      rename πu (rename πw (wordBeads hv u)) := by
    simp only [wordBeads, rename_strandBeads]
    rfl
  rw [e₂, map_mul (rename πu), map_mul (rename πu), rename_closingBeads]
  have hc : Commute (closingBeads hv (Fin n)) (rename πu (rename πw (wordBeads hv u))) := by
    simp only [wordBeads, rename_strandBeads]
    exact commute_closingBeads hv _ _ (fun _ => CableFormula.add_two_le_of_mem_natLetters (w := u))
      (((Equiv.injective _).comp (Equiv.injective _)).comp_injOn injOn_topName)
  rw [← mul_assoc, ← mul_assoc, hc.eq]

end Word

end Canon.BraidBeads

end
