import Canon.Other.Proofs.Lemmas.QuantumGroup.ConnectionIndex
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RankOneBridge.Value
import Canon.Other.Proofs.QuantumInvariant.ColourValue

/-!
# Values of coloured links of `sl₂` through the Kauffman bracket

At the level `v ^ (1/2) = ζ` the value of a closed braid with colours on its components is the
multilinear combination of the values at `A = ζ` of the framed coloured Jones functions of the
closed-up diagram, a module `V_λ` going to the colour `λ + 1`.

## Main results

* `Canon.RankOneBridge.isColourValue_iff_sum_eval_framedColoredJones`
* `Canon.RankOneBridge.exists_componentLabels`
-/

noncomputable section

open Finset

namespace Canon.RankOneBridge

open BraidGroup BraidWord CartanDatum MelvinMorton

variable {J : Type*} {n : ℕ} {component : Fin n → J}

/-- A numbering of the cycles of a braid numbers the components of its closed-up diagram. -/
theorem exists_componentLabels [Nonempty J] {w : BraidWord n} (hw : ∀ p, IsTouched w p)
    (hiff : ∀ p q, component p = component q ↔ (toPerm (ofWord w)).SameCycle p q) :
    ∃ jOf : w.closureDiagram.Component → J, ∀ p, jOf (axisComponent hw p) = component p := by
  classical
  refine ⟨fun i => if h : ∃ p, axisComponent hw p = i then component h.choose else
    Classical.arbitrary J, fun p => ?_⟩
  have h : ∃ q, axisComponent hw q = axisComponent hw p := ⟨p, rfl⟩
  beta_reduce
  rw [dif_pos h, (hiff _ _).2 ((axisComponent_eq_iff hw).1 h.choose_spec)]

variable [Fintype J]

/-- The value of a coloured closed braid of `sl₂` at the level `ζ` is the combination of the
framed coloured Jones functions of its diagram at `A = ζ`. -/
theorem isColourValue_iff_sum_eval_framedColoredJones (ζ : ℂˣ) {w : BraidWord n} (hn : 0 < n)
    {hw : ∀ p, IsTouched w p} (hasc : IsAscending w) (hsurj : Function.Surjective component)
    (hiff : ∀ p q, component p = component q ↔ (toPerm (ofWord w)).SameCycle p q)
    {jOf : w.closureDiagram.Component → J} (hj : ∀ p, jOf (axisComponent hw p) = component p)
    (C : J → Colour (Fin 1) ℂ) (x : ℂ) :
    open scoped Classical in
    (typeA 1).IsColourValue ζ (ofWord w) component C x ↔
      x = ∑ f ∈ Fintype.piFinset fun j => (C j).support, (∏ j, C j (f j)) *
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) ζ
          (w.closureDiagram.framedColoredJones fun i => f (jOf i) 0 + 1) := by
  classical
  have hN : (typeA 1).connectionIndex = 2 := by
    rw [TypeA.isFiniteType.connectionIndex_eq_natAbs_det]
    simp [typeA, CartanMatrix.A]
  have hroot : (typeA 1).rMatrixRoot ζ = ζ := by
    rw [rMatrixRoot, hN, NaturalModule.weightDenominator_A1, Nat.div_self two_pos, pow_one]
  have hs : ζ ^ 2 = (typeA 1).quantumParameter ζ := by rw [quantumParameter, hN]
  have hcol : ∀ p, component (toPerm (ofWord w) p) = component p := fun p =>
    (hiff _ p).2 (Equiv.Perm.SameCycle.refl _ _).apply_left
  have key : ∀ (f : J → Fin 1 → ℕ) (y : ℂ),
      LusztigSpecialisation.IsColouredInvariant (typeA 1) ((typeA 1).quantumParameter ζ)
          ((typeA 1).rMatrixRoot ζ)
          (fun j => LusztigSpecialisation.WeylModule (typeA 1) ((typeA 1).quantumParameter ζ) (f j))
          (ofWord w) component y ↔
        y = LaurentPolynomial.eval₂ (Int.castRingHom ℂ) ζ
          (w.closureDiagram.framedColoredJones fun i => f (jOf i) 0 + 1) := by
    intro f y
    obtain ⟨g, rfl⟩ : ∃ g : J → ℕ, f = fun j _ => g j :=
      ⟨fun j => f j 0, funext fun j => funext fun i => by rw [Subsingleton.elim i 0]⟩
    rw [hroot]
    exact isColouredInvariant_iff_eval_framedColoredJones hs hn (hw := hw) hasc hcol
      (fun p => by rw [hj]) y
  constructor
  · rintro ⟨-, value, hvalue, rfl⟩
    exact sum_congr rfl fun f hf => by rw [(key f _).1 (hvalue f hf)]
  · rintro rfl
    exact ⟨⟨hsurj, hiff⟩, _, fun f _ => (key f _).2 rfl, rfl⟩

end Canon.RankOneBridge

end
