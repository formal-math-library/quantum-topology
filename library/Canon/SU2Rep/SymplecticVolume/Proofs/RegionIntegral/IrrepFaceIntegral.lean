/-
The character of a face of SU(2) averaged over its handles and conjugators.
-/
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.Characters
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.FaceCharacter

/-!
# The character of one face of SU(2)

The real form of `integral_trace_conjProd` for a character of SU(2), the conjugated elements
being the loops along the edges or their inverses.

## Main statements

* `ConjectureProofs.SymplecticVolume.integral_irrepChar_face`: the integral.
-/

open Matrix MeasureTheory WittenVolume SU2Rep

noncomputable section

namespace ConjectureProofs.SymplecticVolume

attribute [local instance] isTopologicalGroup_su2 compactSpace_su2 secondCountableTopology_su2

variable {α κ : Type*} [Fintype α] [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)]

variable (μ : Measure (specialUnitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant]

omit [Fintype α] [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] in
/-- The sides with conjugators of their own as pairs of a conjugator and a function. -/
theorem conjProd_map_sides (c : κ → α) (w : κ → Bool → α) (L : List (κ × Bool × Bool))
    (x : α → (specialUnitaryGroup (Fin 2) ℂ)) :
    conjProd (L.map fun s => (w s.1 s.2.1, fun y : α → (specialUnitaryGroup (Fin 2) ℂ) =>
        bif s.2.2 then y (c s.1) else (y (c s.1))⁻¹)) x =
      (L.map fun s => x (w s.1 s.2.1) * (bif s.2.2 then x (c s.1) else (x (c s.1))⁻¹) *
        (x (w s.1 s.2.1))⁻¹).prod := by
  simp [conjProd, List.map_map, Function.comp_def]

/-- **The character of a face of SU(2)** averaged over its handles and its conjugators. -/
theorem integral_irrepChar_face (j : ℕ) (c : κ → α) (w : κ → Bool → α) {H : List (α × α)}
    {L : List (κ × Bool × Bool)}
    (hnd : ((H.flatMap fun p => [p.1, p.2]) ++ L.map fun s => w s.1 s.2.1).Nodup)
    (hc : ∀ s ∈ L, c s.1 ∉ (H.flatMap fun p => [p.1, p.2]) ++ L.map fun s => w s.1 s.2.1)
    {G : (α → (specialUnitaryGroup (Fin 2) ℂ)) → ℝ} (hG : Continuous G)
    (hGi : ∀ x y, (∀ a, a ∉ (H.flatMap fun p => [p.1, p.2]) ++ L.map (fun s => w s.1 s.2.1) →
      x a = y a) → G x = G y) :
    ∫ x, irrepChar j (handlesVal x H * (L.map fun s => x (w s.1 s.2.1) *
        (bif s.2.2 then x (c s.1) else (x (c s.1))⁻¹) * (x (w s.1 s.2.1))⁻¹).prod) * G x
        ∂Measure.pi (fun _ => μ) =
      ((j : ℝ) + 1) ^ (1 - 2 * (H.length : ℤ) - L.length) *
        ∫ x, (L.map fun s => irrepChar j (x (c s.1))).prod * G x ∂Measure.pi (fun _ => μ) := by
  set L' : List (α × ((α → (specialUnitaryGroup (Fin 2) ℂ)) → (specialUnitaryGroup (Fin 2) ℂ))) :=
    L.map fun s => (w s.1 s.2.1, fun y : α → (specialUnitaryGroup (Fin 2) ℂ) =>
    bif s.2.2 then y (c s.1) else (y (c s.1))⁻¹) with hL'
  have hlet : averagedLetters H L' =
      (H.flatMap fun p => [p.1, p.2]) ++ L.map fun s => w s.1 s.2.1 := by
    simp [averagedLetters, hL', List.map_map, Function.comp_def]
  have h := integral_trace_conjProd μ (matrixIrrep_binaryForms j) (L := L')
    (Φ := fun x => (G x : ℂ)) (hlet ▸ hnd) (fun p hp => ?_) (Complex.continuous_ofReal.comp hG)
    (fun p hp => ?_) (fun x y hxy => congrArg _ (hGi x y fun a ha =>
      hxy a fun ha' => ha (hlet ▸ ha')))
  rotate_left
  · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hp
    rcases s with ⟨e, b, d⟩
    cases d <;> simp only [cond_true, cond_false] <;> fun_prop
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
    intro x y hxy
    simp only [hxy (c s.1) fun ha => hc s hs (hlet ▸ ha)]
  have hprod : ∀ x : α → (specialUnitaryGroup (Fin 2) ℂ),
      (L'.map fun p => (binaryForms j (p.2 x)).trace).prod =
      (((L.map fun s => irrepChar j (x (c s.1))).prod : ℝ) : ℂ) := fun x => by
    rw [hL', List.map_map, show (((L.map fun s => irrepChar j (x (c s.1))).prod : ℝ) : ℂ) =
      ((L.map fun s => irrepChar j (x (c s.1))).map Complex.ofRealHom).prod from
        map_list_prod Complex.ofRealHom _, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun s _ => ?_)
    rcases s with ⟨e, b, d⟩
    cases d <;> simp [trace_binaryForms_eq, irrepChar_inv]
  simp only [hprod] at h
  simp only [trace_binaryForms_eq, hL', conjProd_map_sides, List.length_map,
    ← Complex.ofReal_mul, integral_complex_ofReal] at h
  apply Complex.ofReal_injective
  rw [h]
  push_cast
  rfl

end ConjectureProofs.SymplecticVolume

end
