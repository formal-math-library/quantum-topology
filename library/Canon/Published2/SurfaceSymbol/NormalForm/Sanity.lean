/-
Tests for the normal forms of symbols of nonorientable closed surfaces.
-/
import Canon.Published2.SurfaceSymbol.NormalForm
import Canon.Published3.GroupTheory.NonorientableSurfaceGroup
import Canon.Published3.Surface.PolygonScheme

/-!
# Tests for the normal forms of surface symbols
-/

namespace Published2.SurfaceSymbol.Sanity

open FreeGroup

/-- The projective plane has the symbol `aa`. -/
theorem crosscapWord_one : crosscapWord 1 = [(0, true), (0, true)] := rfl

/-- The sum of two projective planes has the symbol `aabb`. -/
theorem crosscapWord_two :
    crosscapWord 2 = [(0, true), (0, true), (1, true), (1, true)] := rfl

/-- Every letter stands on two sides with the sign plus and on none with the sign minus. -/
theorem count_crosscapWord {n : ℕ} (i : Fin n) (b : Bool) :
    (crosscapWord n).count (i, b) = if b then 2 else 0 := by
  have h : ∀ l : List (Fin n), (l.flatMap fun j => [(j, true), (j, true)]).count (i, b) =
      if b then 2 * l.count i else 0 := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.flatMap_cons, List.count_append, ih]
      cases b <;> by_cases hj : j = i <;> simp [hj, mul_add, add_comm]
  rw [crosscapWord, h, List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange i)]

/-- In the free group the symbol of `n` projective planes is the relator `a₁²a₂²…aₙ²`. -/
theorem mk_crosscapWord (n : ℕ) :
    FreeGroup.mk (crosscapWord n) = ((List.finRange n).map fun i => of i ^ 2).prod := by
  have h : ∀ l : List (Fin n), FreeGroup.mk (l.flatMap fun j => [(j, true), (j, true)]) =
      (l.map fun i => of i ^ 2).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.flatMap_cons, ← FreeGroup.mul_mk, ih, List.map_cons, List.prod_cons, sq]
      rfl
  exact h _

/-- A homomorphism to a commutative group kills the relator of `n` projective planes exactly if it
kills the square of the product of the generators: the first homology of the surface is `ℤ ^ n`
modulo `2(e₁ + … + eₙ)`. -/
theorem lift_mk_crosscapWord {A : Type*} [CommGroup A] {n : ℕ} (ρ : Fin n → A) :
    lift ρ (FreeGroup.mk (crosscapWord n)) = (∏ i, ρ i) ^ 2 := by
  rw [mk_crosscapWord, map_list_prod, List.map_map, ← Finset.prod_pow, ← List.ofFn_eq_map,
    List.prod_ofFn]
  simp

/-- The Klein bottle has the symbol `xyx⁻¹y`. -/
theorem kleinWord_zero : kleinWord 0 =
    [(Sum.inr 0, true), (Sum.inr 1, true), (Sum.inr 0, false), (Sum.inr 1, true)] := rfl

/-- In the free group the symbol of `m` tori and a Klein bottle is the product of `m` commutators
and of the relator `xyx⁻¹y`. -/
theorem mk_kleinWord (m : ℕ) : FreeGroup.mk (kleinWord m) =
    ((List.finRange m).map fun i => of (Sum.inl (i, 0)) * of (Sum.inl (i, 1)) *
      (of (Sum.inl (i, 0)))⁻¹ * (of (Sum.inl (i, 1)))⁻¹).prod *
      (of (Sum.inr 0) * of (Sum.inr 1) * (of (Sum.inr 0))⁻¹ * of (Sum.inr 1)) := by
  have h : ∀ l : List (Fin m), FreeGroup.mk ((l.flatMap fun i =>
      [((i, (0 : Fin 2)), true), ((i, 1), true), ((i, 0), false), ((i, 1), false)]).map
        (Prod.map (Sum.inl : Fin m × Fin 2 → (Fin m × Fin 2) ⊕ Fin 2) id)) =
      (l.map fun i => of (Sum.inl (i, 0)) * of (Sum.inl (i, 1)) *
        (of (Sum.inl (i, 0)))⁻¹ * (of (Sum.inl (i, 1)))⁻¹).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.flatMap_cons, List.map_append, ← FreeGroup.mul_mk, ih]
      exact List.prod_cons.symm
  rw [kleinWord, ← FreeGroup.mul_mk, FlatConnection.surfaceWord, h]
  rfl

/-- The Klein bottle is the sum of two projective planes: putting `x` for `a` and `x⁻¹y` for `b`
turns the relator `aabb` into `xyx⁻¹y`. -/
theorem lift_mk_crosscapWord_two :
    lift ![of (Sum.inr 0), (of (Sum.inr 0))⁻¹ * of (Sum.inr 1)] (FreeGroup.mk (crosscapWord 2)) =
      FreeGroup.mk (kleinWord 0) := by
  rw [mk_crosscapWord, mk_kleinWord]
  simp [List.finRange_succ, sq, mul_assoc]

/-- The symbol of `n` projective planes is the word of the polygon that is glued to the closed
nonorientable surface with `n` crosscaps. -/
theorem word_nonorientable (n : ℕ) :
    (Published3.PolygonScheme.nonorientable n).word = crosscapWord n := rfl

/-- The symbol of the Klein bottle, read from its last letter, is the relator of the presentation
`⟨x, y | y x y x⁻¹⟩` of its fundamental group. -/
theorem map_kleinBottleRelator : FreeGroup.map Sum.inr Published3.kleinBottleRelator =
    of (Sum.inr 1) * FreeGroup.mk (kleinWord 0) * (of (Sum.inr 1))⁻¹ := by
  simp [mk_kleinWord, Published3.kleinBottleRelator, mul_assoc]

/-- The relator of `n + 1` projective planes is no product of commutators, as the relator of an
orientable surface is. -/
theorem mk_crosscapWord_notMem_commutator (n : ℕ) :
    FreeGroup.mk (crosscapWord (n + 1)) ∉ commutator (FreeGroup (Fin (n + 1))) := by
  intro h
  have h' := Abelianization.commutator_subset_ker
    (lift fun _ : Fin (n + 1) => Multiplicative.ofAdd (1 : ℤ)) h
  rw [MonoidHom.mem_ker, lift_mk_crosscapWord, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul, ← ofAdd_nsmul, ofAdd_eq_one] at h'
  simp at h'
  omega

end Published2.SurfaceSymbol.Sanity
