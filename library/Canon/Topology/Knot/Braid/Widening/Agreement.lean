import Canon.Topology.Knot.Braid

namespace GeometricBraid

/-- The writhe of a concatenated braid word is the sum of the writhes of the two words.
See more: Murakami, An introduction to the volume conjecture, Definition 2.6. -/
theorem wordWrithe_concat_eq_add {m : ℕ} (u v : List (Fin m × Bool)) :
    wordWrithe (u ++ v) = wordWrithe u + wordWrithe v := by
  simp only [wordWrithe, List.map_append, List.sum_append]

/-- The writhe of a braid word is unchanged by free cancellation: deleting a letter followed by
its inverse, `σ_{i+1}^{±1} σ_{i+1}^{∓1}`, anywhere in the word.
See more: Murakami, An introduction to the volume conjecture, Definition 2.6. -/
theorem wordWrithe_unchanged_by_free_cancellation {m : ℕ} (u v : List (Fin m × Bool)) (i : Fin m)
    (b : Bool) : wordWrithe (u ++ (i, b) :: (i, !b) :: v) = wordWrithe (u ++ v) := by
  rw [wordWrithe_concat_eq_add, wordWrithe_concat_eq_add]
  cases b <;> simp [wordWrithe]

/-- The writhe of a braid word is unchanged by far commutation: exchanging two adjacent letters
`σ_{i+1}^{±1}`, `σ_{j+1}^{±1}` with `|i − j| > 1` anywhere in the word.
See more: Murakami, An introduction to the volume conjecture, Definition 2.6. -/
theorem wordWrithe_unchanged_by_far_commutation {m : ℕ} (u v : List (Fin m × Bool))
    (i j : Fin m) (_hij : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) (a b : Bool) :
    wordWrithe (u ++ (i, a) :: (j, b) :: v) = wordWrithe (u ++ (j, b) :: (i, a) :: v) := by
  rw [wordWrithe_concat_eq_add, wordWrithe_concat_eq_add]
  simp only [wordWrithe, List.map_cons, List.sum_cons]
  ring

/-- The writhe of a braid word is unchanged by the braid relation: replacing
`σ_{k+1}^ε σ_{k+2}^ε σ_{k+1}^ε` by `σ_{k+2}^ε σ_{k+1}^ε σ_{k+2}^ε` anywhere in the word, for either
sign `ε` (the positive sign is the relation `σₖσₖ₊₁σₖ = σₖ₊₁σₖσₖ₊₁`).
See more: Murakami, An introduction to the volume conjecture, Definition 2.6. -/
theorem wordWrithe_unchanged_by_braid_relation {m : ℕ} (u v : List (Fin m × Bool))
    (k k' : Fin m) (_hk : (k : ℕ) + 1 = k') (b : Bool) :
    wordWrithe (u ++ (k, b) :: (k', b) :: (k, b) :: v) =
      wordWrithe (u ++ (k', b) :: (k, b) :: (k', b) :: v) := by
  rw [wordWrithe_concat_eq_add, wordWrithe_concat_eq_add]
  simp only [wordWrithe, List.map_cons, List.sum_cons]

/-- The homomorphism from the free group on the Artin generators to `Multiplicative ℤ` that sends
every generator to `ofAdd 1` sends the element `FreeGroup.mk w` of a braid word `w` to
`ofAdd (wordWrithe w)`: the writhe of a word is the exponent sum of the free-group element.
See more: Murakami, An introduction to the volume conjecture, Definition 2.6. -/
theorem freeGroupLift_mk_eq_ofAdd_wordWrithe {m : ℕ} (w : List (Fin m × Bool)) :
    FreeGroup.lift (fun _ : Fin m => Multiplicative.ofAdd (1 : ℤ)) (FreeGroup.mk w) =
      Multiplicative.ofAdd (wordWrithe w) := by
  rw [FreeGroup.lift_mk]
  induction w with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨i, _ | _⟩ := l
    · simp only [wordWrithe] at ih ⊢
      simp [ih, ofAdd_add]
    · simp only [wordWrithe] at ih ⊢
      simp [ih, ofAdd_add]

/-- The exponent-sum homomorphism of the free group on the Artin generators kills the Artin
relators: `σᵢσⱼ(σⱼσᵢ)⁻¹` for `|i − j| > 1` and `σₖσₖ₊₁σₖ(σₖ₊₁σₖσₖ₊₁)⁻¹`.
See more: Murakami, An introduction to the volume conjecture, Definition 2.6. -/
theorem freeGroupLift_kills_artin_relators {m : ℕ} :
    (∀ i j : Fin m, (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i →
      FreeGroup.lift (fun _ : Fin m => Multiplicative.ofAdd (1 : ℤ))
        (FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹) = 1) ∧
    ∀ k k' : Fin m, (k : ℕ) + 1 = k' →
      FreeGroup.lift (fun _ : Fin m => Multiplicative.ofAdd (1 : ℤ))
        (FreeGroup.of k * FreeGroup.of k' * FreeGroup.of k *
          (FreeGroup.of k' * FreeGroup.of k * FreeGroup.of k')⁻¹) = 1 := by
  refine ⟨fun i j _ => ?_, fun k k' _ => ?_⟩ <;> simp

/-- Two braid words that give the same element of the free group have the same writhe: the
writhe is invariant under free reduction.
See more: Murakami, An introduction to the volume conjecture, Definition 2.6. -/
theorem wordWrithe_eq_of_freeGroup_mk_eq {m : ℕ} (u v : List (Fin m × Bool))
    (h : FreeGroup.mk u = FreeGroup.mk v) : wordWrithe u = wordWrithe v := by
  have e := congrArg (FreeGroup.lift (fun _ : Fin m => Multiplicative.ofAdd (1 : ℤ))) h
  rw [freeGroupLift_mk_eq_ofAdd_wordWrithe, freeGroupLift_mk_eq_ofAdd_wordWrithe] at e
  exact Multiplicative.ofAdd.injective e

/-- The writhe descends to the braid group: on the quotient of the free group on `Fin m` by the
normal closure of the Artin relators (the braid group on `m + 1` strands) there is exactly one
homomorphism to `Multiplicative ℤ` that sends the class of every braid word `w` to
`ofAdd (wordWrithe w)`. This is the source's `w(β)` as a function of the braid `β`.
See more: Murakami, An introduction to the volume conjecture, Definition 2.6. -/
theorem existsUnique_braidGroup_hom_wordWrithe (m : ℕ) :
    ∃! f : FreeGroup (Fin m) ⧸ Subgroup.normalClosure
        {r : FreeGroup (Fin m) |
          (∃ i j : Fin m, ((i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) ∧
            r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹) ∨
          ∃ k k' : Fin m, (k : ℕ) + 1 = k' ∧
            r = FreeGroup.of k * FreeGroup.of k' * FreeGroup.of k *
              (FreeGroup.of k' * FreeGroup.of k * FreeGroup.of k')⁻¹} →* Multiplicative ℤ,
      ∀ w : List (Fin m × Bool), f (FreeGroup.mk w) = Multiplicative.ofAdd (wordWrithe w) := by
  refine ⟨QuotientGroup.lift _ (FreeGroup.lift fun _ : Fin m => Multiplicative.ofAdd (1 : ℤ))
    (Subgroup.normalClosure_le_normal ?_), fun w => ?_, fun g hg => ?_⟩
  · rintro r (⟨i, j, hij, rfl⟩ | ⟨k, k', hk, rfl⟩)
    · exact (freeGroupLift_kills_artin_relators (m := m)).1 i j hij
    · exact (freeGroupLift_kills_artin_relators (m := m)).2 k k' hk
  · exact (QuotientGroup.lift_mk _ _ _).trans (freeGroupLift_mk_eq_ofAdd_wordWrithe w)
  · refine MonoidHom.ext fun x => ?_
    obtain ⟨⟨L⟩, rfl⟩ := QuotientGroup.mk_surjective x
    rw [FreeGroup.quot_mk_eq_mk, hg, QuotientGroup.lift_mk, freeGroupLift_mk_eq_ofAdd_wordWrithe]

/-- Two braid words that are equal in the braid group presented by the Artin relations have the
same writhe: the writhe is a function of the braid, as the source's `w(β)` presupposes.
See more: Murakami, An introduction to the volume conjecture, Definition 2.6. -/
theorem wordWrithe_eq_of_eq_in_braidGroup {m : ℕ} (u v : List (Fin m × Bool))
    (h : (FreeGroup.mk u : FreeGroup (Fin m) ⧸ Subgroup.normalClosure
        {r : FreeGroup (Fin m) |
          (∃ i j : Fin m, ((i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) ∧
            r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹) ∨
          ∃ k k' : Fin m, (k : ℕ) + 1 = k' ∧
            r = FreeGroup.of k * FreeGroup.of k' * FreeGroup.of k *
              (FreeGroup.of k' * FreeGroup.of k * FreeGroup.of k')⁻¹}) = FreeGroup.mk v) :
    wordWrithe u = wordWrithe v := by
  obtain ⟨f, hf, -⟩ := existsUnique_braidGroup_hom_wordWrithe m
  have e := congrArg f h
  rw [hf, hf] at e
  exact Multiplicative.ofAdd.injective e

end GeometricBraid
