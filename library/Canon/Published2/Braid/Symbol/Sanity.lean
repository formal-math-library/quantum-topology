/-
Tests for the symbol of a Vassiliev invariant of braids.
-/
import Canon.Lemmas.Braid.VassilievExamples
import Canon.Lemmas.Links2.Braid.Symbol
import Canon.Published2.Braid.Symbol

/-!
# Tests for the symbol of a Vassiliev invariant of braids

* The functions with a symbol of order `k` are the Vassiliev invariants of order at most `k`, and
  the values of the symbol at the diagrams with `k` chords are unique.  They are zero exactly if the
  order is less than `k`.
* The symbol of order `0` is the value of an invariant of order `0`.
* The symbol of the sum of the exponents takes the value `2` at every chord.
-/

namespace Published2.Braid.SymbolSanity

open _root_.Braid _root_.Braid.SingularBraidMonoid ChordDiagram

section General

variable {R : Type*} [CommRing R] {n : ℕ} {A : Type*} [AddCommGroup A] [Module R A]
  {s : Equiv.Perm (Fin n)} {k : ℕ} {v v' : BraidGroup n → A} {W W' : HorizontalAlgebra R n →ₗ[R] A}

/-- Every Vassiliev invariant of order at most `k` has a symbol of order `k`. -/
theorem exists_isSymbol (hv : IsVassilievOn s k v) :
    ∃ W : HorizontalAlgebra R n →ₗ[R] A, IsSymbol s k v W :=
  exists_apply_chordDiagram_eq_skeinExtension R hv

/-- Only Vassiliev invariants of order at most `k` have a symbol of order `k`. -/
theorem isVassilievOn (h : IsSymbol s k v W) : IsVassilievOn s k v := by
  have hσ : ∀ i : Fin (n - 1), BraidGroup.toPerm n (BraidGroup.σ i)⁻¹ =
      BraidGroup.toPerm n (BraidGroup.σ i) := fun i => by
    rw [map_inv, inv_eq_iff_mul_eq_one, ← map_mul, ← pow_two, BraidGroup.toPerm_σ_sq]
  have key : ∀ (m : ℕ) (x : SingularBraidMonoid n), toPerm n x = s → x.doublePoints = k + m + 1 →
      skeinExtension v x = 0 := by
    intro m
    induction m with
    | zero =>
      intro x hx hk
      obtain ⟨y, i, z, -, rfl⟩ := exists_eq_mul_τ_mul x (by omega)
      simp only [doublePoints_mul, doublePoints_τ] at hk
      rw [map_mul, map_mul, toPerm_τ] at hx
      rw [skeinExtension_mul_τ_mul, ← h _ (by rw [map_mul, map_mul, toPerm_ofBraid, hx])
        (by simp; omega), ← h _ (by rw [map_mul, map_mul, toPerm_ofBraid, hσ, hx])
        (by simp; omega), sub_eq_zero]
      simp only [chordDiagram_mul, chordDiagram_ofBraid, map_mul, map_one, toPerm_ofBraid, hσ]
    | succ m ih =>
      intro x hx hk
      obtain ⟨y, i, z, -, rfl⟩ := exists_eq_mul_τ_mul x (by omega)
      simp only [doublePoints_mul, doublePoints_τ] at hk
      rw [map_mul, map_mul, toPerm_τ] at hx
      rw [skeinExtension_mul_τ_mul, ih _ (by rw [map_mul, map_mul, toPerm_ofBraid, hx])
        (by simp; omega), ih _ (by rw [map_mul, map_mul, toPerm_ofBraid, hσ, hx])
        (by simp; omega), sub_zero]
  exact fun x hx hk => key (x.doublePoints - k - 1) x hx (by omega)

/-- The values of the symbol at the diagrams with `k` chords are unique. -/
theorem apply_eq_apply (h : IsSymbol s k v W) (h' : IsSymbol s k v W') {D : HorizontalAlgebra R n}
    (hD : D ∈ HorizontalAlgebra.gradedPart R n k) : W D = W' D := by
  have hle : HorizontalAlgebra.gradedPart R n k ≤ LinearMap.ker (W - W') := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨x, hx₁, hx₂, hx₃⟩ := exists_toPerm_eq_chordDiagram_eq_ofWord R s w
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, ← hx₃,
      h x hx₁ (hx₂.trans hw), h' x hx₁ (hx₂.trans hw), sub_self]
  exact sub_eq_zero.1 (hle hD)

/-- The symbols add up. -/
theorem add (h : IsSymbol s k v W) (h' : IsSymbol s k v' W') :
    IsSymbol s k (fun b => v b + v' b) (W + W') := fun x hx hk => by
  rw [skeinExtension_add, LinearMap.add_apply, h x hx hk, h' x hx hk]

/-- The symbol of order `k + 1` is zero exactly if the invariant has order at most `k`. -/
theorem isVassilievOn_iff (h : IsSymbol s (k + 1) v W) : IsVassilievOn s k v ↔
    ∀ D ∈ HorizontalAlgebra.gradedPart R n (k + 1), W D = 0 := by
  refine ⟨fun hv D hD => ?_, fun hW x hx hk => ?_⟩
  · refine apply_eq_apply h (W' := 0) (fun x hx hk => ?_) hD
    rw [hv x hx (by omega), LinearMap.zero_apply]
  · obtain hk | hk := eq_or_ne x.doublePoints (k + 1)
    · rw [← h x hx hk]
      exact hW _ (hk ▸ chordDiagram_mem_gradedPart R x)
    · exact isVassilievOn h x hx (by omega)

/-- The symbol of order `0` is the value of the invariant at the braids with permutation `s`. -/
theorem isSymbol_zero_iff : IsSymbol s 0 v W ↔
    ∀ b : BraidGroup n, BraidGroup.toPerm n b = s → v b = W 1 := by
  refine ⟨fun h b hb => ?_, fun h x hx hk => ?_⟩
  · rw [← skeinExtension_ofBraid v b, ← h _ (by rw [toPerm_ofBraid, hb]) (by simp),
      chordDiagram_ofBraid]
  · obtain ⟨b, rfl⟩ := (doublePoints_eq_zero_iff x).1 hk
    rw [chordDiagram_ofBraid, skeinExtension_ofBraid, h b (by rw [← hx, toPerm_ofBraid])]

end General

/-- The function that tells the braids with permutation `s` from the others has the symbol `1` on
the braids with permutation `s`. -/
theorem isSymbol_ite_iff (n : ℕ) (s : Equiv.Perm (Fin n)) (W : HorizontalAlgebra ℚ n →ₗ[ℚ] ℚ) :
    IsSymbol s 0 (fun b => if BraidGroup.toPerm n b = s then 1 else 0) W ↔ W 1 = 1 := by
  obtain ⟨b, hb⟩ := BraidGroup.toPerm_surjective n s
  refine isSymbol_zero_iff.trans ⟨fun h => ?_, fun h b hb => ?_⟩
  · rw [← h b hb, if_pos hb]
  · rw [h, if_pos hb]

/-- The symbol of the sum of the exponents takes the value `2` at every chord. -/
theorem isSymbol_exponentSum (n : ℕ) (s : Equiv.Perm (Fin n)) :
    ∃ W : HorizontalAlgebra ℚ n →ₗ[ℚ] ℚ,
      IsSymbol s 1 (fun b => ((BraidGroup.exponentSum n b).toAdd : ℚ)) W ∧
        ∀ c : Chord n, W (HorizontalAlgebra.ι ℚ c) = 2 := by
  have he : ∀ b c : BraidGroup n, ((BraidGroup.exponentSum n (b * c)).toAdd : ℚ) =
      (BraidGroup.exponentSum n b).toAdd + (BraidGroup.exponentSum n c).toAdd := fun b c => by
    rw [BraidGroup.toAdd_exponentSum_mul, Int.cast_add]
  obtain ⟨W, hW⟩ := exists_isSymbol (R := ℚ) (isVassilievOn_of_map_mul
    (e := fun b => ((BraidGroup.exponentSum n b).toAdd : ℚ)) he s)
  refine ⟨W, hW, fun c => ?_⟩
  obtain ⟨x, hx₁, hx₂, hx₃⟩ := exists_toPerm_eq_chordDiagram_eq_ofWord ℚ s [c]
  rw [HorizontalAlgebra.ofWord_cons, HorizontalAlgebra.ofWord_nil, mul_one] at hx₃
  rw [← hx₃, hW x hx₁ hx₂]
  obtain ⟨y, i, z, hy, rfl⟩ := exists_eq_mul_τ_mul x (by simp [hx₂])
  have hz : z.doublePoints = 0 := by
    simp only [doublePoints_mul, doublePoints_τ, hy, List.length_singleton] at hx₂
    omega
  obtain ⟨a, rfl⟩ := (doublePoints_eq_zero_iff y).1 hy
  obtain ⟨b, rfl⟩ := (doublePoints_eq_zero_iff z).1 hz
  rw [skeinExtension_mul_τ_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, skeinExtension_ofBraid,
    skeinExtension_ofBraid, he, he, he, he, BraidGroup.toAdd_exponentSum_σ,
    BraidGroup.toAdd_exponentSum_σ_inv]
  push_cast
  ring

end Published2.Braid.SymbolSanity
