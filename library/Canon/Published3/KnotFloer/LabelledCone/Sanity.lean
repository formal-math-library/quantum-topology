import Canon.KnotFloer.MappingCone
import Canon.Published3.KnotFloer.LabelledCone
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Mapping cones with labelled copies: tests

The mapping cone of a surgery formula is the case of integer labels. The copies of `B` are a
subcomplex, with the sum of the `Aₛ` as quotient. For the unknot the cone of the second map of the
surgery triangle has the homology of the three-sphere, as it should for the coefficient one.
-/

namespace Published3.LabelledConeSanity

open Finsupp KnotFloer

section Values

variable {ι κ β : Type*} {α : ι → Type*} (τ σ : ι → κ)
  {dA : ∀ s, Module.End (ZMod 2) (α s →₀ ZMod 2)} {dB : Module.End (ZMod 2) (β →₀ ZMod 2)}
  {v h : ∀ s, (α s →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2)} (hA : ∀ s, dA s ∘ₗ dA s = 0)
  (hB : dB ∘ₗ dB = 0) (hv : ∀ s, v s ∘ₗ dA s = dB ∘ₗ v s) (hh : ∀ s, h s ∘ₗ dA s = dB ∘ₗ h s)

/-- The differential on the summand `Aₛ`. -/
theorem labelledCone_left (s : ι) (u : α s →₀ ZMod 2) :
    (labelledCone τ σ hA hB hv hh).1 (mapDomain (fun a => .inl ⟨s, a⟩) u) =
      mapDomain (fun a => .inl ⟨s, a⟩) (dA s u) + mapDomain (fun b => .inr (τ s, b)) (v s u) +
        mapDomain (fun b => .inr (σ s, b)) (h s u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [mapDomain_add, map_add, hu, hw]; abel
  | single a c =>
    rw [← smul_single_one, mapDomain_smul, map_smul, mapDomain_single, labelledCone,
      linearCombination_single, one_smul, Sum.elim_inl]
    simp only [map_smul, mapDomain_smul, smul_add]

/-- The differential on a copy of `B`. -/
theorem labelledCone_right (t : κ) (u : β →₀ ZMod 2) :
    (labelledCone τ σ hA hB hv hh).1 (mapDomain (fun b => .inr (t, b)) u) =
      mapDomain (fun b => .inr (t, b)) (dB u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [mapDomain_add, map_add, hu, hw]
  | single a c =>
    rw [← smul_single_one, mapDomain_smul, map_smul, mapDomain_single, labelledCone,
      linearCombination_single, one_smul, Sum.elim_inr]
    simp only [map_smul, mapDomain_smul]

end Values

/-- The cone of a surgery formula has integer labels. -/
theorem coneDifferential_eq {G : Type*} (C : KnotComplex G) (e : FlipEquivalence C) (s : ℤ → ℤ)
    (step : ℤ) :
    (labelledCone id (· + step) (fun n => (aComplex C (s n)).differential_sq)
      (bComplex C).differential_sq (fun n => (verticalMap C (s n)).2.1)
      fun n => (horizontalMap C (s n) e).2.1).1 = coneDifferential C e s step :=
  rfl

/-- The map `vₛ` ends in the copy with the label `τ s`. -/
theorem labelledCone_vertical : (labelledCone (ι := Unit) (α := fun _ => Unit) (β := Unit) (dA := 0)
    (dB := 0) (v := fun _ => .id) (h := 0) (fun _ => true) (fun _ => false) (fun _ => by simp)
    (by simp) (fun _ => by simp) fun _ => by simp).1 (single (.inl ⟨(), ()⟩) 1) =
      single (.inr (true, ())) 1 := by
  simp [labelledCone]

/-- The unknot, with the surgery coefficients one and three: `A₋₁`, `A₀`, `A₁` and the two copies of
`B` have one generator each, `vₛ` vanishes for `s < 0` and `hₛ` for `s > 0`. -/
noncomputable def unknotCone :
    {d : Module.End (ZMod 2) ((Σ _ : Fin 3, Unit) ⊕ ZMod 2 × Unit →₀ ZMod 2) // d ∘ₗ d = 0} :=
  labelledCone (dA := 0) (dB := 0) (v := ![0, .id, .id]) (h := ![.id, .id, 0])
    ![-1, 0, 1] ![0, 1, 2] (fun _ => by simp) (by simp) (fun _ => by simp) fun _ => by simp

/-- The differential has rank two, so that the homology has dimension `5 - 2 - 2 = 1`, as for the
three-sphere. -/
theorem rank_unknot : Module.finrank (ZMod 2) (LinearMap.range unknotCone.1) = 2 := by
  have h1 : LinearIndependent (ZMod 2) fun t : ZMod 2 =>
      (single (.inr (t, ())) 1 : (Σ _ : Fin 3, Unit) ⊕ ZMod 2 × Unit →₀ ZMod 2) :=
    Finsupp.basisSingleOne.linearIndependent.comp _ fun a b hab => by simpa using hab
  suffices h2 : LinearMap.range unknotCone.1 =
        Submodule.span (ZMod 2) (Set.range fun t : ZMod 2 => single (.inr (t, ())) 1) by
    rw [h2, finrank_span_eq_card h1, ZMod.card]
  rw [unknotCone, labelledCone, range_linearCombination]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · have h2 (t : ZMod 2) := Submodule.subset_span (R := ZMod 2) (Set.mem_range_self (f := fun t =>
      (single (.inr (t, ())) 1 : (Σ _ : Fin 3, Unit) ⊕ ZMod 2 × Unit →₀ ZMod 2)) t)
    rintro _ ⟨⟨s, _⟩ | t, rfl⟩
    · fin_cases s
      · simpa using h2 0
      · simpa using add_mem (h2 0) (h2 1)
      · simpa using h2 1
    · simp
  · rintro _ ⟨t, rfl⟩
    fin_cases t
    · exact Submodule.subset_span ⟨.inl ⟨0, ()⟩, by simp; rfl⟩
    · exact Submodule.subset_span ⟨.inl ⟨2, ()⟩, by simp; rfl⟩

end Published3.LabelledConeSanity
