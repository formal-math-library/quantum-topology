import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.Exchange
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.ExchangeCut
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.ModelRelations
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.Stack

/-!
# The model value reverses stacking

Straight bands of two factors side by side have the product of their values, and the exchange of
their top ends is absorbed by the rows. So the value of a stack is the product of the values of
the factors, the lower first.

## Main results

* `Canon.QuantumTrace.modelValue_mul`: the value of a stack.
-/

noncomputable section

open Set Filter Function
open scoped Manifold Topology

namespace Canon.QuantumTrace

open Skein StripModel

variable {R : Type*} [CommRing R] {ω : Rˣ} {A : Type*} [Ring A] [Algebra R A]

/-- The value of a stack is the product of the values, the lower factor first. -/
theorem modelValue_mul (W : RowWeights ω A)
    (α β : StatedTangle (surface false).punctured) :
    modelValue W (α.stack β) = modelValue W β * modelValue W α := by
  obtain ⟨nα, mα, eα, heα⟩ := exists_isTangleNumbering α.toTangle
  obtain ⟨nβ, mβ, eβ, heβ⟩ := exists_isTangleNumbering β.toTangle
  obtain ⟨γα, Vα, hα, hα'⟩ := heα.isSlabBand.exists_straight
  obtain ⟨γβ, Vβ, hβ, hβ'⟩ := heβ.isSlabBand.exists_straight
  set c := bandOf α.toTangle with hc
  set d := bandOf β.toTangle with hd
  have hs : IsBand false (stackBand c d) := bandOf_stack α β ▸ isBand_bandOf (α.stack β).toTangle
  obtain ⟨e, L, he, hbot, hsame, hflag, hL, -, hl, hst, hev⟩ := exists_slabHomotopic_stack
    (isBand_bandOf α.toTangle) (isBand_bandOf β.toTangle) hs heα heβ hα hα' hβ hβ'
  set b := besideEnds eβ eα with hb
  set Γ := besideShift L (γβ, Vβ) (γα, Vα)
  set flag : Fin (β.numArcs + α.numArcs) × Fin 2 → Bool :=
    fun p => slabFlag (stackBand c d) (flipEnd p)
  set G := Fin.append (rowEnds eβ (slabFlag d) (endSigns β))
    (rowEnds eα (slabFlag c) (endSigns α))
  have he' : IsTangleNumbering (α.stack β).toTangle e := by
    rw [IsTangleNumbering, bandOf_stack]
    exact he
  -- the top ends are permuted
  have hr : ∀ j, ∃ k, e (flipEnd (b.symm (.inr j))) = .inr k := fun j => by
    refine Sum.isRight_iff.1 ?_
    rw [he.isRight_eq, ← isRight_besideEnds (isBand_bandOf α.toTangle) (isBand_bandOf β.toTangle)
      heα heβ, ← hb, b.apply_symm_apply]
    rfl
  choose f hf using hr
  have hfi : Injective f := fun j k h => by
    have := e.injective ((hf j).trans ((congrArg _ h).trans (hf k).symm))
    simpa using b.symm.injective ((relabelEnd finAddFlip fun _ => false).injective this)
  set π : Equiv.Perm (Fin (mβ + mα)) := Equiv.ofBijective f hfi.bijective_of_finite
  have hπ : ∀ j, π j = f j := fun j => rfl
  have hends : (relabelEnd finAddFlip fun _ => false).trans e =
      b.trans ((Equiv.refl _).sumCongr π) := Equiv.ext fun p => by
    show e (flipEnd p) = Sum.map id π (b p)
    obtain ⟨x, rfl⟩ := b.symm.surjective p
    rw [b.apply_symm_apply]
    rcases x with j | j
    exacts [hbot j, hf j]
  have hex : IsExchange π fun j => flag (b.symm (.inr j)) := fun i j hij hπij => by
    have hne : ¬ tangleBoundaryPoint (e (flipEnd (b.symm (.inr i)))) 0 <
        tangleBoundaryPoint (e (flipEnd (b.symm (.inr j)))) 0 := by
      rw [hf, hf]
      simpa [tangleBoundaryPoint, hπ] using (hπij.le)
    cases hi : flag (b.symm (.inr i)) <;> cases hj : flag (b.symm (.inr j)) <;>
      first
        | exact ⟨hi, hj⟩
        | exact absurd (hsame i j hij (hi.trans hj.symm)) hne
        | exact absurd (hflag i j hi hj) hne
  -- the flags and signs of the ends are those of the factors
  have hrow : ∀ j, (flag (b.symm (.inr j)), endSigns (α.stack β) (flipEnd (b.symm (.inr j)))) =
      G j := by
    intro j
    induction j using Fin.addCases with
    | left j =>
      obtain ⟨⟨i, x⟩, hp⟩ : ∃ p, eβ.symm (.inr j) = p := ⟨_, rfl⟩
      have : b.symm (.inr (Fin.castAdd mα j)) = (Fin.castAdd α.numArcs i, x) := by
        rw [Equiv.symm_apply_eq, hb, besideEnds_left, ← hp, eβ.apply_symm_apply]
        rfl
      simp [G, flag, this, rowEnds, hp, slabFlag, stackBand, flipEnd, relabelEnd, endSigns, c, d,
        heightCoord]
    | right j =>
      obtain ⟨⟨i, x⟩, hp⟩ : ∃ p, eα.symm (.inr j) = p := ⟨_, rfl⟩
      have : b.symm (.inr (Fin.natAdd mβ j)) = (Fin.natAdd β.numArcs i, x) := by
        rw [Equiv.symm_apply_eq, hb, besideEnds_right, ← hp, eα.apply_symm_apply]
        rfl
      simp [G, flag, this, rowEnds, hp, slabFlag, stackBand, flipEnd, relabelEnd, endSigns, c, d,
        heightCoord]
  have hbottom : bottomSigns e (endSigns (α.stack β)) =
      Fin.append (bottomSigns eβ (endSigns β)) (bottomSigns eα (endSigns α)) := by
    funext j
    have hj : e.symm (.inl j) = flipEnd (b.symm (.inl j)) :=
      e.symm_apply_eq.2 (hbot j).symm
    rw [bottomSigns, hj]
    induction j using Fin.addCases with
    | left j =>
      obtain ⟨⟨i, x⟩, hp⟩ : ∃ p, eβ.symm (.inl j) = p := ⟨_, rfl⟩
      have : b.symm (.inl (Fin.castAdd nα j)) = (Fin.castAdd α.numArcs i, x) := by
        rw [Equiv.symm_apply_eq, hb, besideEnds_left, ← hp, eβ.apply_symm_apply]
        rfl
      simp [this, bottomSigns, hp, flipEnd, relabelEnd, endSigns]
    | right j =>
      obtain ⟨⟨i, x⟩, hp⟩ : ∃ p, eα.symm (.inl j) = p := ⟨_, rfl⟩
      have : b.symm (.inl (Fin.natAdd nβ j)) = (Fin.natAdd β.numArcs i, x) := by
        rw [Equiv.symm_apply_eq, hb, besideEnds_right, ← hp, eα.apply_symm_apply]
        rfl
      simp [this, bottomSigns, hp, flipEnd, relabelEnd, endSigns]
  -- a band at a small top zone pushed far
  obtain ⟨η, hη, hη'⟩ := (hev.and (eventually_slabValue_topBraid ω π flag hst hex)).exists
  obtain ⟨K, ⟨⟨-, hhom⟩, hval⟩, hK⟩ := ((hη.and hη').and (eventually_gt_atTop (0 : ℝ))).exists
  have hT : (fun p => tangleBoundaryPoint (e (flipEnd p)) 0) =
      fun p => tangleBoundaryPoint (b.trans ((Equiv.refl _).sumCongr π) p) 0 :=
    funext fun p => by rw [← hends]; rfl
  refine modelValue_stack heα heβ he' hbottom (N := slabValue ω b Γ)
    (X := slabValue ω (permEnds π)
      (strandCurve (braidStrandX π) (braidStrandY K fun j => flag (b.symm (.inr j))),
        fun _ _ => sightVector)) (fun s s' t t' => ?_) (fun t => ?_) ?_
  · rw [slabValue_eq_of_homotopic ω hβ', slabValue_eq_of_homotopic ω hα']
    exact slabValue_besideShift ω hL hβ hα hl s s' t t'
  · have hG : (fun j => flag (b.symm (.inr j))) = fun j => (G j).1 :=
      funext fun j => congrArg Prod.fst (hrow j)
    have hrows : rowEnds e (slabFlag (bandOf (α.stack β).toTangle)) (endSigns (α.stack β)) =
        G ∘ π.symm := funext fun k => by
      have : e.symm (.inr k) = flipEnd (b.symm (.inr (π.symm k))) := by
        rw [e.symm_apply_eq, hf, ← hπ, π.apply_symm_apply]
      rw [rowEnds, this, Function.comp_apply, ← hrow, bandOf_stack]
    rw [hrows, hG]
    exact faceValue_slabValue_exchange W G (hG ▸ hex) hK t
  · have hrel : slabValue ω e (tangleSlab (α.stack β).toTangle) =
        slabValue ω ((relabelEnd finAddFlip fun _ => false).trans e)
          (stackCurves c d, stackFields c d) := by
      rw [stackCurves, stackFields, slabValue_relabel ω (isSlabBand_slab hs he), tangleSlab,
        bandOf_stack]
    rw [hrel, slabValue_eq_of_homotopic ω hhom, hends]
    simp only [hT]
    exact hval

end Canon.QuantumTrace

end
