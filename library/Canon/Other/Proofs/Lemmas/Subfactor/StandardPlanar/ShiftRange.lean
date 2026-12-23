import Canon.Other.Proofs.Lemmas.Subfactor.StandardPlanar.Shift

/-!
# The range of the shift by two

For an extremal subfactor the shift by two is injective and keeps dimensions, hence it maps
`P_i′ ∩ P_j` onto `P_{i+2}′ ∩ P_{j+2}`.

## Main results

* `Canon.Subfactor.JonesTower.exists_shift_eq`
-/

noncomputable section

universe u

namespace Canon.Subfactor.JonesTower

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M} (T : N.JonesTower)

/-- The relative commutants `P_i′ ∩ P_j` are finite dimensional and depend on `j - i` only, up to
their dimension. -/
theorem finrank_higherRelativeCommutant_sub {i j : ℕ} (h : i ≤ j) :
    FiniteDimensional ℂ (T.higherRelativeCommutant h) ∧
      Module.finrank ℂ (T.higherRelativeCommutant h) =
        Module.finrank ℂ (T.evenRow (j - i)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  obtain ⟨B, hB⟩ := N.exists_isPimsnerPopaBasis T.hasFiniteIndex
  exact T.finrank_higherRelativeCommutant hB i k

/-- The shift by two maps `P_i′ ∩ P_j` onto `P_{i+2}′ ∩ P_{j+2}`. -/
theorem exists_shift_eq (hE : N.IsExtremal) {i j : ℕ} (h : i ≤ j) {y : T.obj (j + 2)}
    (hy : y ∈ T.higherRelativeCommutant (show i + 2 ≤ j + 2 by omega)) :
    ∃ x : T.evenRow j, (x : T.obj j) ∈ T.higherRelativeCommutant h ∧
      (T.shift j x : T.obj (j + 2)) = y := by
  have h2 : i + 2 ≤ j + 2 := by omega
  let inc : T.higherRelativeCommutant h →ₗ[ℂ] T.evenRow j :=
    { toFun := fun x => ⟨x, T.mem_higherRelativeCommutant_of_le (Nat.zero_le i) h x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f : T.higherRelativeCommutant h →ₗ[ℂ] T.higherRelativeCommutant h2 :=
    { toFun := fun x => ⟨T.shift j (inc x), shift_mem h x.2⟩
      map_add' := fun x x' => Subtype.ext (by simp [map_add])
      map_smul' := fun c x => Subtype.ext (by simp [map_smul]) }
  have := (T.finrank_higherRelativeCommutant_sub h).1
  have := (T.finrank_higherRelativeCommutant_sub h2).1
  have hd : Module.finrank ℂ (T.higherRelativeCommutant h) =
      Module.finrank ℂ (T.higherRelativeCommutant h2) := by
    rw [(T.finrank_higherRelativeCommutant_sub h).2, (T.finrank_higherRelativeCommutant_sub h2).2,
      show j + 2 - (i + 2) = j - i by omega]
  have hinj : Function.Injective f := fun a b hab =>
    have h1 : inc a = inc b := shift_injective hE (Subtype.ext (congrArg Subtype.val hab :))
    Subtype.ext (congrArg Subtype.val h1 :)
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hinj ⟨y, hy⟩
  exact ⟨inc x, x.2, congrArg Subtype.val hx⟩

end Canon.Subfactor.JonesTower

end
