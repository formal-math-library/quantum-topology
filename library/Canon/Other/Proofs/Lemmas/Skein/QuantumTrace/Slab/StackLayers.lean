import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabJuxtapositionMotion
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.Front
import Canon.Other.Proofs.Lemmas.Skein.StripModel.Heights
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# A stack in the slab and its factors side by side

The slab band of a stack of two tangles over the model triangle, the components of the lower one
counted first, is compared with the squeezed slab bands of the two, the lower on the left: at each
point they differ by a multiple of the gap between the index of the factor and the shift, in the
first coordinate.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.QuantumTrace

open Skein StripModel
open Skein.Bigon (Spot dom)

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {lα aα lβ aβ : ℕ}

/-- The curves of `c` squeezed above those of `d`, the components of `c` first. -/
def stackBand (c : Fin lα ⊕ Fin aα → ℝ → Spot × Spot) (d : Fin lβ ⊕ Fin aβ → ℝ → Spot × Spot) :
    Fin (lα + lβ) ⊕ Fin (aα + aβ) → ℝ → Spot × Spot :=
  Sum.elim
    (Fin.append (fun i t => heightCoord (1 / 2) (1 / 2) (c (.inl i) t))
      fun i t => heightCoord (1 / 2) 0 (d (.inl i) t))
    (Fin.append (fun i t => heightCoord (1 / 2) (1 / 2) (c (.inr i) t))
      fun i t => heightCoord (1 / 2) 0 (d (.inr i) t))

/-- The coordinates of a stack. -/
lemma bandOf_stack (α β : StatedTangle (surface false).punctured) :
    bandOf (α.stack β).toTangle = stackBand (bandOf α.toTangle) (bandOf β.toTangle) := by
  have e : ∀ (a b : ℝ) (f : FramedPoint (surface false).punctured),
      frameCoord false (Skein.heightMap a b f) = heightCoord a b (frameCoord false f) := by
    intro a b f
    have hf : (frameCoord false f).1 ∈ stripSet false := coordAt_mem _
    conv_lhs => rw [← frameOf_frameCoord f, ← frameOf_heightCoord hf]
    exact frameCoord_frameOf (show (heightCoord a b (frameCoord false f)).1 ∈ stripSet false from
      ⟨hf.1, hf.2.1, hf.2.2⟩)
  funext k t
  rcases k with i | i <;> induction i using Fin.addCases <;>
    simp [bandOf, stackBand, e]

variable (c : Fin lα ⊕ Fin aα → ℝ → Spot × Spot) (d : Fin lβ ⊕ Fin aβ → ℝ → Spot × Spot)

/-- The slab curves of the stack, the components of the lower factor first. -/
def stackCurves : Fin (aβ + aα) ⊕ Fin (lβ + lα) → ℝ → E :=
  relabelCurve finAddFlip finAddFlip (fun _ => false) (fun _ => false) (slabCurve (stackBand c d))

/-- The slab fields of the stack, the components of the lower factor first. -/
def stackFields : Fin (aβ + aα) ⊕ Fin (lβ + lα) → ℝ → E :=
  relabelCurve finAddFlip finAddFlip (fun _ => false) (fun _ => false) (slabField (stackBand c d))

/-- The squeezed slab bands of the two factors, the lower one on the left. -/
def stackBase : (Fin (aβ + aα) ⊕ Fin (lβ + lα) → ℝ → E) ×
    (Fin (aβ + aα) ⊕ Fin (lβ + lα) → ℝ → E) :=
  besideShift (fun _ => 1 / 2) (slabSqueeze (1 / 2) (slabCurve d),
    slabSqueeze (1 / 2) (slabField d))
    (slabSqueeze (1 / 2) (slabCurve c), slabSqueeze (1 / 2) (slabField c))

/-- The coordinates of the components of the factors, the lower one first. -/
def factorBand : (Fin aβ ⊕ Fin lβ) ⊕ (Fin aα ⊕ Fin lα) → ℝ → Spot × Spot :=
  Sum.elim (fun k => d k.swap) fun k => c k.swap

/-- Half the index of the factor of a component. -/
def factorShift : (Fin aβ ⊕ Fin lβ) ⊕ (Fin aα ⊕ Fin lα) → ℝ :=
  Sum.elim (fun _ => 0) fun _ => 1 / 2

variable {c d}

lemma factorShift_cases (κ : (Fin aβ ⊕ Fin lβ) ⊕ (Fin aα ⊕ Fin lα)) :
    factorShift κ = 0 ∨ factorShift κ = 1 / 2 := by
  cases κ <;> simp [factorShift]

lemma factorBand_mem (hc : IsBand false c) (hd : IsBand false d)
    (κ : (Fin aβ ⊕ Fin lβ) ⊕ (Fin aα ⊕ Fin lα)) {t : ℝ}
    (ht : t ∈ Sum.elim slabTimes slabTimes κ) :
    (factorBand c d κ t).1 ∈ stripSet false ∧
      (factorBand c d κ t).1.2.2 ∈ Ioo (0 : ℝ) 1 := by
  rcases κ with k | k <;> simp only [Sum.elim_inl, Sum.elim_inr, slabTimes_eq] at ht
  exacts [⟨hd.mem _ t ht, hd.height _ t ht⟩, ⟨hc.mem _ t ht, hc.height _ t ht⟩]

lemma stackCurves_component (κ : (Fin aβ ⊕ Fin lβ) ⊕ (Fin aα ⊕ Fin lα)) (t : ℝ) :
    stackCurves c d (besideComponent aβ lβ aα lα κ) t =
        slabPoint (heightCoord (1 / 2) (factorShift κ) (factorBand c d κ t)).1 ∧
      stackFields c d (besideComponent aβ lβ aα lα κ) t =
        slabVector (heightCoord (1 / 2) (factorShift κ) (factorBand c d κ t)).1
          (heightCoord (1 / 2) (factorShift κ) (factorBand c d κ t)).2 := by
  rcases κ with (i | i) | (i | i) <;>
    simp [stackCurves, stackFields, relabelCurve, relabelTime, besideComponent, slabCurve,
      slabField, stackBand, factorBand, factorShift]

lemma stackBase_component (κ : (Fin aβ ⊕ Fin lβ) ⊕ (Fin aα ⊕ Fin lα)) (t : ℝ) :
    (stackBase c d).1 (besideComponent aβ lβ aα lα κ) t =
        !₂[((factorBand c d κ t).1.2.2 +
              slabShift ((factorBand c d κ t).1.1, (factorBand c d κ t).1.2.1)) / 4 + factorShift κ,
            (factorBand c d κ t).1.2.1 / 2, (factorBand c d κ t).1.1] ∧
      (stackBase c d).2 (besideComponent aβ lβ aα lα κ) t =
        !₂[((factorBand c d κ t).2.2.2 +
              fderiv ℝ slabShift ((factorBand c d κ t).1.1, (factorBand c d κ t).1.2.1)
                ((factorBand c d κ t).2.1, (factorBand c d κ t).2.2.1)) / 4,
            (factorBand c d κ t).2.2.1 / 2, (factorBand c d κ t).2.1] := by
  rcases κ with k | k <;> constructor <;> ext j <;> fin_cases j <;>
    simp [stackBase, besideShift, slabSqueeze, slabShear, levelShift, levelShiftField, slabCurve,
      slabField, factorBand, factorShift, slabPoint, slabVector] <;> ring

/-- The first coordinates of an end in the stack and in the juxtaposition. -/
lemma stack_end (hc : IsBand false c) (hd : IsBand false d)
    (hs : IsBand false (stackBand c d)) (p : Fin (aβ + aα) × Fin 2) :
    ∃ h f : ℝ, h ∈ Ioo (0 : ℝ) 1 ∧
      (stackBase c d).1 (.inl p.1) ((p.2 : ℕ) : ℝ) 0 =
        (h + f) / 4 + factorShift ((besideComponent aβ lβ aα lα).symm (.inl p.1)) ∧
      slabKey (stackBand c d) (relabelEnd finAddFlip (fun _ => false) p) =
        (h / 2 + factorShift ((besideComponent aβ lβ aα lα).symm (.inl p.1)) + f) / 2 ∧
      ((slabTop (stackBand c d) (relabelEnd finAddFlip (fun _ => false) p) = false ∧ f = 0) ∨
        (slabTop (stackBand c d) (relabelEnd finAddFlip (fun _ => false) p) = true ∧
          (f = if slabFlag (stackBand c d) (relabelEnd finAddFlip (fun _ => false) p) then 0
            else 1) ∧
          (stackBase c d).1 (.inl p.1) ((p.2 : ℕ) : ℝ) 1 ≠ 0 ∧
          (slabFlag (stackBand c d) (relabelEnd finAddFlip (fun _ => false) p) = true ↔
            (stackBase c d).1 (.inl p.1) ((p.2 : ℕ) : ℝ) 1 < 0))) := by
  obtain ⟨i, b⟩ := p
  obtain ⟨κ, hκ⟩ := (besideComponent aβ lβ aα lα).surjective (.inl i)
  have ht : ((b : ℕ) : ℝ) ∈ Sum.elim slabTimes slabTimes κ := by
    rw [← slabTimes_besideComponent, hκ]
    exact natCast_fin_two_mem b
  have hend : (relabelEnd (finAddFlip (m := aβ) (n := aα)) (fun _ => false) (i, b)) =
      (finAddFlip i, b) := by
    simp [relabelEnd]
  have hs' : (stackBand c d) (.inr (finAddFlip i)) ((b : ℕ) : ℝ) =
      heightCoord (1 / 2) (factorShift κ) (factorBand c d κ ((b : ℕ) : ℝ)) := by
    rcases κ with (j | j) | (j | j) <;> simp [besideComponent] at hκ <;> subst hκ <;>
      simp [stackBand, factorBand, factorShift]
  obtain ⟨hmem, hh⟩ := factorBand_mem hc hd κ ht
  obtain ⟨eb, -⟩ := stackBase_component (c := c) (d := d) κ ((b : ℕ) : ℝ)
  rw [hκ] at eb
  set q := factorBand c d κ ((b : ℕ) : ℝ)
  have ho : (besideComponent aβ lβ aα lα).symm (.inl i) = κ := by simp [← hκ]
  refine ⟨q.1.2.2, slabShift (q.1.1, q.1.2.1), hh, by simp [eb, ho], ?_, ?_⟩
  · rw [hend]
    simp [slabKey, slabCurve, slabPoint, hs', heightCoord, ho]
    ring
  · rw [hend]
    rcases slabKey_cases hs (finAddFlip i, b) with ⟨h0, hx, -⟩ | ⟨h0, hx, hy, -⟩
    · rw [hs'] at hx
      exact .inl ⟨h0, by simp [show q.1.1 = 0 from hx]⟩
    · rw [hs'] at hx hy
      refine .inr ⟨h0, ?_, ?_, ?_⟩
      · simp [slabFlag, hs', heightCoord, show q.1.1 = 1 from hx,
          slabShift_one (show q.1.2.1 ≠ 0 from hy)]
      · simpa [eb, heightCoord] using hy
      · simp [slabFlag, hs', heightCoord, eb, div_neg_iff]

/-- The juxtaposition of the squeezed factors is a slab band. -/
lemma isSlabBand_stackBase (hc : IsBand false c) (hd : IsBand false d) {nα mα nβ mβ : ℕ}
    {eα : Fin aα × Fin 2 ≃ Fin nα ⊕ Fin mα} (heα : IsEndNumbering (slabTop c) (slabKey c) eα)
    {eβ : Fin aβ × Fin 2 ≃ Fin nβ ⊕ Fin mβ} (heβ : IsEndNumbering (slabTop d) (slabKey d) eβ) :
    IsSlabBand (besideEnds eβ eα) (stackBase c d).1 (stackBase c d).2 := by
  refine ((isSlabBand_slab hd heβ).slabSqueeze one_half_pos).beside
    (((isSlabBand_slab hc heα).slabSqueeze one_half_pos).levelShift contDiff_const)
    fun k k' s hs t ht _ => ?_
  rw [slabTimes_eq] at hs ht
  have hy := (slabShift_mem (q := ((d k.swap s).1.1, (d k.swap s).1.2.1))).2
  have hy' := (slabShift_mem (q := ((c k'.swap t).1.1, (c k'.swap t).1.2.1))).1
  simp [slabSqueeze, slabShear, levelShift, slabCurve, slabPoint]
  linarith [(hd.height _ s hs).2, (hc.height _ t ht).1]

end Canon.QuantumTrace
