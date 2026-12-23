import Canon.Published2.MontesinosInvariants

/-!
# Tests for the invariants of Montesinos links

Having the same invariants is an equivalence relation. The moves that do not change the link keep
them, and a transposition of two tangles out of four does not.
-/

namespace Published2.MontesinosInvariants.Sanity

/-- Link. The slopes modulo one are given by their representatives in `[0, 1)`. -/
theorem haveSameInvariants_iff {e e' : ℤ} {r r' : List ℚ} : HaveSameInvariants e r e' r' ↔
    r.length = r'.length ∧ e + r.sum = e' + r'.sum ∧
      (r.map Int.fract ~r r'.map Int.fract ∨ (r.map Int.fract).reverse ~r r'.map Int.fract) := by
  let f (x : AddCircle (1 : ℚ)) : ℚ := AddCircle.equivIco 1 0 x
  have hf : Function.Injective f := Subtype.val_injective.comp (AddCircle.equivIco 1 0).injective
  have hc (x : ℚ) : f x = Int.fract x :=
    (AddCircle.coe_equivIco_mk_apply (1 : ℚ) x).trans (by simp)
  have key (l l' : List (AddCircle (1 : ℚ))) : l.map f ~r l'.map f ↔ l ~r l' := by
    refine ⟨fun ⟨n, h⟩ => ⟨n, List.map_injective_iff.2 hf ?_⟩, fun h => h.map f⟩
    rw [List.map_rotate, h]
  have hr (l : List ℚ) : (l.map (↑) : List (AddCircle (1 : ℚ))).map f = l.map Int.fract := by
    simp [hc]
  have h1 : (r.map (↑) : List (AddCircle (1 : ℚ))) ~r r'.map (↑) ↔
      r.map Int.fract ~r r'.map Int.fract := by rw [← key, hr, hr]
  have h2 : (r.map (↑) : List (AddCircle (1 : ℚ))).reverse ~r r'.map (↑) ↔
      (r.map Int.fract).reverse ~r r'.map Int.fract := by rw [← key, List.map_reverse, hr, hr]
  constructor
  · rintro ⟨h, h'⟩
    rw [h1, h2] at h'
    refine ⟨?_, h, h'⟩
    obtain h' | h' := h' <;> simpa using h'.perm.length_eq
  · rintro ⟨-, h, h'⟩
    exact ⟨h, by rwa [h1, h2]⟩

/-- Property. Every Montesinos link has the same invariants as itself. -/
theorem refl (e : ℤ) (r : List ℚ) : HaveSameInvariants e r e r :=
  ⟨rfl, .inl (.refl _)⟩

/-- Property. The relation is symmetric. -/
theorem symm {e e' : ℤ} {r r' : List ℚ} (h : HaveSameInvariants e r e' r') :
    HaveSameInvariants e' r' e r :=
  ⟨h.sum_eq.symm, h.isRotated.imp .symm fun h => by simpa using h.symm.reverse⟩

/-- Property. The relation is transitive. -/
theorem trans {e e' e'' : ℤ} {r r' r'' : List ℚ} (h : HaveSameInvariants e r e' r')
    (h' : HaveSameInvariants e' r' e'' r'') : HaveSameInvariants e r e'' r'' := by
  refine ⟨h.sum_eq.trans h'.sum_eq, ?_⟩
  obtain h1 | h1 := h.isRotated <;> obtain h2 | h2 := h'.isRotated
  · exact .inl (h1.trans h2)
  · exact .inr (h1.reverse.trans h2)
  · exact .inr (h1.trans h2)
  · exact .inl ((List.reverse_reverse _ ▸ h1.reverse).trans h2)

/-- Property. The tangles may be rotated. -/
theorem rotate (e : ℤ) (r : List ℚ) (n : ℕ) : HaveSameInvariants e r e (r.rotate n) :=
  ⟨by rw [(List.rotate_perm r n).sum_eq], .inl ⟨n, by rw [List.map_rotate]⟩⟩

/-- Property. The order of the tangles may be reversed. -/
theorem reverse (e : ℤ) (r : List ℚ) : HaveSameInvariants e r e r.reverse :=
  ⟨by rw [List.sum_reverse], .inr (by rw [List.map_reverse])⟩

/-- Property. Half twists may be moved from the band into a tangle. -/
theorem add_int (e n : ℤ) (r s : List ℚ) (q : ℚ) :
    HaveSameInvariants (e + n) (r ++ q :: s) e (r ++ (q + n) :: s) := by
  have h : ((q + n : ℚ) : AddCircle (1 : ℚ)) = q := by
    have hn : ((n : ℚ) : AddCircle (1 : ℚ)) = 0 := (AddCircle.coe_eq_zero_iff 1).2 ⟨n, by simp⟩
    rw [AddCircle.coe_add, hn, add_zero]
  refine ⟨by simp; ring, .inl ?_⟩
  simp only [List.map_append, List.map_cons, h]
  exact .refl _

/-- Example. A pretzel link with four tangles of `2`, `3`, `5` and `7` half twists and the one with
the first two tangles exchanged have different invariants. -/
theorem not_haveSameInvariants_swap :
    ¬ HaveSameInvariants 0 [1 / 2, 1 / 3, 1 / 5, 1 / 7] 0 [1 / 3, 1 / 2, 1 / 5, 1 / 7] := by
  rw [haveSameInvariants_iff]
  have h (q : ℚ) (h0 : 0 ≤ q) (h1 : q < 1) : Int.fract q = q := Int.fract_eq_self.2 ⟨h0, h1⟩
  simp only [List.map_cons, List.map_nil]
  rw [h _ (by norm_num) (by norm_num), h _ (by norm_num) (by norm_num),
    h _ (by norm_num) (by norm_num), h _ (by norm_num) (by norm_num)]
  rintro ⟨-, -, h | h⟩ <;> exact absurd (h.map fun q => ⌊q⁻¹⌋) (by norm_num; decide)

/-- Example. One more half twist in the band changes the invariants. -/
theorem not_haveSameInvariants_succ (e : ℤ) (r : List ℚ) : ¬ HaveSameInvariants e r (e + 1) r :=
  fun h => by simpa using h.sum_eq

end Published2.MontesinosInvariants.Sanity
