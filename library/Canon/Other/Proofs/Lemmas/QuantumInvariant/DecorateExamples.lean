import Canon.Other.Proofs.Algebra.CompletedTensorPower
import Canon.Other.Proofs.Lemmas.Knot.BottomTangleExamples
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Decorate

/-!
# The decorations of the simplest bottom tangles

The words on the empty tangle, an arch, arches with a curl or with two extrema on one side and
two clasped arches, for labels in any algebra; the maps of tensor powers on elementary tensors
with at most two legs.
-/

noncomputable section

namespace Canon.BeadCalculus.Examples

open scoped TensorProduct
open SlicedTangle

section Decorate

variable {R H : Type*} [CommRing R] [Ring H] [Algebra R H]
  (leg : Bool → H →ₗ[R] TensorAlgebra R H) (cr : Bool → H ⊗[R] H)
  (cup cap : TangleEnd Unit → TensorAlgebra R H)

/-- An arch. -/
def arch : BottomTangleDiagram 1 :=
  ⟨⟨[⟨[], .cap ((), false), []⟩], rfl, rfl⟩, by decide, by decide⟩

/-- An arch with a curl, positive if `pos` holds. -/
def curledArch (pos : Bool) : BottomTangleDiagram 1 :=
  ⟨⟨[⟨[((), false), ((), true)], .cup ((), true), []⟩,
      ⟨[((), false)], .crossing ((), true) ((), true) pos, [((), false)]⟩,
      ⟨[((), false), ((), true)], .cap ((), true), []⟩, ⟨[], .cap ((), false), []⟩],
    rfl, rfl, rfl, rfl, rfl⟩, by cases pos <;> decide, by cases pos <;> decide⟩

/-- Two arches that clasp one another. -/
def clasp : BottomTangleDiagram 2 := ⟨Canon.BottomTangleExamples.clasp, by decide, by decide⟩

/-- The empty tangle. -/
def emptyTangle : BottomTangleDiagram 0 := ⟨⟨[], rfl⟩, by decide, by decide⟩

/-- The empty tangle carries the empty tensor of words. -/
theorem decorate_emptyTangle :
    BeadCalculus.decorate leg cr cup cap emptyTangle.diagram =
      PiTensorProduct.tprod R fun _ ↦ 1 :=
  BeadCalculus.recount_tprod R _ _

/-- An arch carries the bead of its maximum. -/
theorem decorate_arch :
    BeadCalculus.decorate leg cr cup cap arch.diagram =
      PiTensorProduct.tprod R fun _ ↦ cap ((), false) := by
  refine (BeadCalculus.addWord_elementary leg cr cup cap (fun o ↦
      (TensorProduct.exists_finset (cr o)).choose) (fun _ ↦ Prod.fst) (fun _ ↦ Prod.snd)
      (fun o ↦ (TensorProduct.exists_finset (cr o)).choose_spec) _ _ _ _).trans ?_
  simp only [BeadCalculus.labelSum, arch]
  refine congrArg _ (funext fun j ↦ ?_)
  simp [BeadCalculus.capWords, StrandTrace.initial, StrandTrace.numPieces, StrandTrace.middle,
    StrandTrace.absorb]
  change Function.update _ _ _ (Fin.cast _ (Fin.cast _ j)) = _
  obtain rfl : j = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
  simp [Function.update_apply]
  exact fun h ↦ absurd (Fin.ext rfl) h

/-- The words of a curled arch. -/
theorem decorate_curledArch {ι : Type*} (S : Finset ι) (x y : Bool → ι → H) (pos : Bool)
    (h : ∀ o, cr o = ∑ e ∈ S, x o e ⊗ₜ y o e) :
    BeadCalculus.decorate leg cr cup cap (curledArch pos).diagram =
      ∑ e ∈ S, PiTensorProduct.tprod R fun _ ↦
        cap ((), false) * ((if pos then leg true (x pos e) else leg true (y pos e)) *
          (cup ((), true) * cap ((), true) *
            (if pos then leg true (y pos e) else leg true (x pos e)))) := by
  refine (BeadCalculus.addWord_elementary leg cr cup cap (fun _ ↦ S) x y h _ _ _ _).trans ?_
  simp only [BeadCalculus.labelSum, curledArch]
  refine Finset.sum_congr rfl fun e _ ↦ congrArg _ (funext fun j ↦ ?_)
  obtain rfl : j = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
  cases pos <;>
    simp (config := { decide := true }) [BeadCalculus.capWords, BeadCalculus.legWords,
      StrandTrace.addCap, StrandTrace.addCrossing, StrandTrace.addCup, StrandTrace.initial,
      StrandTrace.numPieces, StrandTrace.top, StrandTrace.middle, StrandTrace.beside,
      StrandTrace.absorb, Fin.snoc, Function.update, mul_assoc]

/-- The words of the two clasped arches. -/
theorem decorate_clasp {ι : Type*} (S : Finset ι) (x y : Bool → ι → H)
    (h : ∀ o, cr o = ∑ e ∈ S, x o e ⊗ₜ y o e) :
    BeadCalculus.decorate leg cr cup cap clasp.diagram =
      ∑ a ∈ S, ∑ b ∈ S, PiTensorProduct.tprod R
        fun (i : Fin clasp.diagram.strandTrace.numPieces) ↦
          if (i : ℕ) = 0 then cap ((), false) * (leg true (x true b) * leg true (y true a))
          else leg false (x true a) * (leg false (y true b) * cap ((), false)) := by
  refine (BeadCalculus.addWord_elementary leg cr cup cap (fun _ ↦ S) x y h _ _ _ _).trans ?_
  simp only [BeadCalculus.labelSum, clasp, Canon.BottomTangleExamples.clasp]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    congrArg _ (funext fun j ↦ ?_)
  have hj : j = ⟨0, Nat.succ_pos 1⟩ ∨ j = ⟨1, Nat.one_lt_two⟩ := by
    rcases j with ⟨j, hj⟩
    have : j < 2 := hj
    rcases j with _ | _ | j
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega
  rcases hj with rfl | rfl <;>
    simp (config := { decide := true }) [BeadCalculus.capWords, BeadCalculus.legWords,
      StrandTrace.addCap, StrandTrace.addCrossing, StrandTrace.initial,
      StrandTrace.numPieces, StrandTrace.top, StrandTrace.middle, StrandTrace.beside,
      StrandTrace.absorb, Function.update, mul_assoc]

/-- Two arches, the second one with a curl. -/
def curledSecondArch (pos : Bool) : BottomTangleDiagram 2 :=
  ⟨⟨[⟨[((), false), ((), true), ((), false), ((), true)], .cup ((), true), []⟩,
      ⟨[((), false), ((), true), ((), false)], .crossing ((), true) ((), true) pos, [((), false)]⟩,
      ⟨[((), false), ((), true), ((), false), ((), true)], .cap ((), true), []⟩,
      ⟨[], .cap ((), false), [((), false), ((), true)]⟩, ⟨[], .cap ((), false), []⟩],
    rfl, rfl, rfl, rfl, rfl, rfl⟩, by cases pos <;> decide, by cases pos <;> decide⟩

/-- The words of two arches, the second one with a curl. -/
theorem decorate_curledSecondArch
    {ι : Type*} (S : Finset ι) (x y : Bool → ι → H) (pos : Bool)
    (h : ∀ o, cr o = ∑ e ∈ S, x o e ⊗ₜ y o e) :
    BeadCalculus.decorate leg cr cup cap (curledSecondArch pos).diagram =
      ∑ e ∈ S, PiTensorProduct.tprod R
        fun (j : Fin (curledSecondArch pos).diagram.strandTrace.numPieces) ↦
        if (j : ℕ) = 0 then cap ((), false) else
        cap ((), false) * ((if pos then leg true (x pos e) else leg true (y pos e)) *
          (cup ((), true) * cap ((), true) *
            (if pos then leg true (y pos e) else leg true (x pos e)))) := by
  refine (BeadCalculus.addWord_elementary leg cr cup cap (fun _ ↦ S) x y h _ _ _ _).trans ?_
  simp only [BeadCalculus.labelSum, curledSecondArch]
  refine Finset.sum_congr rfl fun e _ ↦ congrArg _ (funext fun j ↦ ?_)
  cases pos <;>
  · have hj : j = ⟨0, Nat.succ_pos 1⟩ ∨ j = ⟨1, Nat.one_lt_two⟩ := by
      rcases j with ⟨j, hj⟩
      have : j < 2 := hj
      rcases j with _ | _ | j
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    rcases hj with rfl | rfl <;>
    simp (config := { decide := true }) [BeadCalculus.capWords, BeadCalculus.legWords,
      StrandTrace.addCap, StrandTrace.addCrossing, StrandTrace.addCup, StrandTrace.initial,
      StrandTrace.numPieces, StrandTrace.top, StrandTrace.middle, StrandTrace.beside,
      StrandTrace.absorb, Fin.snoc, Function.update, mul_assoc]

/-- An arch with a minimum and a maximum, both run from left to right, on one of its sides. -/
def snakedArch : BottomTangleDiagram 1 :=
  ⟨⟨[⟨[((), false), ((), true)], .cup ((), false), []⟩,
      ⟨[((), false)], .cap ((), true), [((), true)]⟩, ⟨[], .cap ((), false), []⟩],
    rfl, rfl, rfl, rfl⟩, by decide, by decide⟩

/-- The word of the arch with a minimum and a maximum on one side. -/
theorem decorate_snakedArch :
    BeadCalculus.decorate leg cr cup cap snakedArch.diagram =
      PiTensorProduct.tprod R fun _ ↦ cap ((), false) * (cup ((), false) * cap ((), true)) := by
  refine (BeadCalculus.addWord_elementary leg cr cup cap (fun o ↦
      (TensorProduct.exists_finset (cr o)).choose) (fun _ ↦ Prod.fst) (fun _ ↦ Prod.snd)
      (fun o ↦ (TensorProduct.exists_finset (cr o)).choose_spec) _ _ _ _).trans ?_
  simp only [BeadCalculus.labelSum, snakedArch]
  refine congrArg _ (funext fun j ↦ ?_)
  obtain rfl : j = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
  simp (config := { decide := true }) [BeadCalculus.capWords, StrandTrace.addCap,
    StrandTrace.addCup, StrandTrace.initial, StrandTrace.numPieces, StrandTrace.top,
    StrandTrace.middle, StrandTrace.beside, StrandTrace.absorb, Fin.snoc, Function.update]

end Decorate

section Power

variable {k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- The map on a power with one leg. -/
theorem powerMap_tprod_one (φ : A →ₐ[k] PowerSeries B) (f : Fin 1 → A) :
    powerMap φ 1 (PiTensorProduct.tprod k f) = legSeries 0 (φ (f 0)) := by
  have h : PiTensorProduct.tprod k f =
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 1 ↦ A) 0 (f 0) := by
    simp only [PiTensorProduct.singleAlgHom_apply]
    exact congrArg _ (funext fun i ↦ by simp [Subsingleton.elim i 0])
  rw [h, powerMap, tensorPowerLift_single]
  rfl

/-- The map on the power without legs. -/
theorem powerMap_tprod_zero (φ : A →ₐ[k] PowerSeries B) (f : Fin 0 → A) :
    powerMap φ 0 (PiTensorProduct.tprod k f) = 1 := by
  rw [← map_one (powerMap φ 0), PiTensorProduct.one_def]
  exact congrArg _ (congrArg _ (funext fun i ↦ i.elim0))

/-- The map on a power with two legs. -/
theorem powerMap_tprod_two (φ : A →ₐ[k] PowerSeries B) (f : Fin 2 → A) :
    powerMap φ 2 (PiTensorProduct.tprod k f) = legSeries 0 (φ (f 0)) * legSeries 1 (φ (f 1)) := by
  have h : PiTensorProduct.tprod k f =
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ A) 0 (f 0) *
        PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ A) 1 (f 1) := by
    simp only [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod]
    exact congrArg _ (funext fun i ↦ by fin_cases i <;> simp)
  rw [h, map_mul, powerMap, tensorPowerLift_single, tensorPowerLift_single]
  rfl

end Power

end Canon.BeadCalculus.Examples

end
