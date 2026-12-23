import Canon.Published3.Hopf.EulerianIdempotent
import Canon.Lemmas.Links3.Hopf.EulerianIdempotent
import Canon.Lemmas.Links3.ChordDiagram.GradedBialgebra
import Canon.Lemmas.StrandChord.OneStrand

/-!
# Tests of the first Eulerian idempotent

* For a connected, commutative and cocommutative graded bialgebra it is the projection onto the
  primitive elements that vanishes on products of elements with counit `0`.
* For a connected cocommutative graded bialgebra, commutative or not, it is idempotent and its range
  is the set of the primitive elements.
* Values at `1`, at a product of two primitive elements, and at the chord diagrams on one strand
  with one chord and with two crossed chords.
-/

namespace Published3

open TensorProduct Coalgebra StrandChord StrandChord.ChordAlgebra StrandChord.Diagram

section General

variable {R A : Type*} [CommRing R] [Algebra ℚ R]

/-- Property. In a connected, commutative and cocommutative graded bialgebra the first Eulerian
idempotent is the projection onto the primitive elements parallel to the decomposable ones: its
values are primitive, it fixes the primitive elements, and it vanishes on every product of two
elements with counit `0`. -/
theorem eulerianIdempotent_projection [CommRing A] [Bialgebra R A] [IsCocomm R A]
    (𝒜 : ℕ → Submodule R A) [GradedBialgebra 𝒜] (h0 : 𝒜 0 = Submodule.span R {1}) :
    (∀ a, comul (R := R) (eulerianIdempotent 𝒜 a) =
        eulerianIdempotent 𝒜 a ⊗ₜ[R] 1 + 1 ⊗ₜ[R] eulerianIdempotent 𝒜 a) ∧
      (∀ p, comul (R := R) p = p ⊗ₜ[R] 1 + 1 ⊗ₜ[R] p → eulerianIdempotent 𝒜 p = p) ∧
      ∀ a b, counit (R := R) a = 0 → counit (R := R) b = 0 → eulerianIdempotent 𝒜 (a * b) = 0 :=
  ⟨Eulerian.comul_eulerianIdempotent 𝒜 h0, fun _ => Eulerian.eulerianIdempotent_of_primitive 𝒜 h0,
    fun a b ha hb => by
      rw [Eulerian.eulerianIdempotent_mul 𝒜 h0, ha, hb, zero_smul, zero_smul, add_zero]⟩

variable [Ring A] [Bialgebra R A] (𝒜 : ℕ → Submodule R A) [GradedBialgebra 𝒜]

/-- Property. In a connected cocommutative graded bialgebra the first Eulerian idempotent is
idempotent, and its range consists of the primitive elements. -/
theorem eulerianIdempotent_idempotent [IsCocomm R A] (h0 : 𝒜 0 = Submodule.span R {1}) :
    eulerianIdempotent 𝒜 ∘ₗ eulerianIdempotent 𝒜 = eulerianIdempotent 𝒜 ∧
      ∀ p, p ∈ LinearMap.range (eulerianIdempotent 𝒜) ↔
        comul (R := R) p = p ⊗ₜ[R] 1 + 1 ⊗ₜ[R] p := by
  refine ⟨LinearMap.ext fun a => Eulerian.eulerianIdempotent_of_primitive 𝒜 h0
    (Eulerian.comul_eulerianIdempotent 𝒜 h0 a), fun p => ⟨?_, fun h =>
      ⟨p, Eulerian.eulerianIdempotent_of_primitive 𝒜 h0 h⟩⟩⟩
  rintro ⟨a, rfl⟩
  exact Eulerian.comul_eulerianIdempotent 𝒜 h0 a

/-- Value. At a product of two primitive elements of a connected graded bialgebra the value is half
of their commutator. -/
theorem eulerianIdempotent_commutator (h0 : 𝒜 0 = Submodule.span R {1}) {x y : A}
    (hx : comul (R := R) x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x)
    (hy : comul (R := R) y = y ⊗ₜ[R] 1 + 1 ⊗ₜ[R] y) :
    eulerianIdempotent 𝒜 (x * y) = algebraMap ℚ R 2⁻¹ • (x * y - y * x) :=
  Eulerian.eulerianIdempotent_mul_of_primitive 𝒜 h0 hx hy

/-- Value. The value at `1` is `0`. -/
theorem eulerianIdempotent_one (h0 : 𝒜 0 = Submodule.span R {1}) : eulerianIdempotent 𝒜 1 = 0 := by
  rw [Eulerian.eulerianIdempotent_of_mem 𝒜 h0 SetLike.GradedOne.one_mem, Finset.range_zero,
    Finset.sum_empty]

end General

section ChordDiagrams

/-- Value. On one strand the diagram without chords goes to `0`, and the class `θ` of the diagram
with a single chord is fixed. -/
theorem exists_eulerianIdempotent_chord :
    ∃ _ : GradedBialgebra (degreePart ℚ (Fin 1)),
      eulerianIdempotent (degreePart ℚ (Fin 1)) 1 = 0 ∧
        eulerianIdempotent (degreePart ℚ (Fin 1)) (of ℚ (Fin 1) (chord 0 0)) =
          of ℚ (Fin 1) (chord 0 0) := by
  obtain ⟨h⟩ := nonempty_gradedBialgebra ℚ (Fin 1)
  exact ⟨h, eulerianIdempotent_one _ (degreePart_zero ℚ (Fin 1)),
    Eulerian.eulerianIdempotent_of_primitive _ (degreePart_zero ℚ (Fin 1)) (comul_of_chord ℚ _ _)⟩

/-- Example. On one strand the value at the diagram `X` with two crossed chords is `X - θ²`, where
`θ²` is the diagram with two separate chords. -/
theorem exists_eulerianIdempotent_crossing :
    ∃ _ : GradedBialgebra (degreePart ℚ (Fin 1)),
      eulerianIdempotent (degreePart ℚ (Fin 1))
          (of ℚ (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))})) =
        of ℚ (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))}) -
          of ℚ (Fin 1) (chord 0 0 * chord 0 0) := by
  obtain ⟨h⟩ := nonempty_gradedBialgebra ℚ (Fin 1)
  refine ⟨h, ?_⟩
  have hθ : comul (R := ℚ) (of ℚ (Fin 1) (chord 0 0)) = of ℚ (Fin 1) (chord 0 0) ⊗ₜ[ℚ] 1 +
      1 ⊗ₜ[ℚ] of ℚ (Fin 1) (chord 0 0) := comul_of_chord ℚ _ _
  have hX : comul (R := ℚ) (of ℚ (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))})) =
      of ℚ (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))}) ⊗ₜ[ℚ] 1 +
          2 • (of ℚ (Fin 1) (chord 0 0) ⊗ₜ[ℚ] of ℚ (Fin 1) (chord 0 0)) +
        1 ⊗ₜ[ℚ] of ℚ (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))}) := by
    change ChordAlgebra.comul ℚ (Fin 1) _ = _
    rw [comul_of,
      show (ofRaw ({s((0, 0), (0, 2)), s((0, 1), (0, 3))} : Finset (Sym2 (Fin 1 × ℕ)))).chords =
        {s((0, 0), (0, 2)), s((0, 1), (0, 3))} by decide,
      show ({s((0, 0), (0, 2)), s((0, 1), (0, 3))} : Finset (Sym2 (Fin 1 × ℕ))).powerset =
        {∅, {s((0, 0), (0, 2))}, {s((0, 1), (0, 3))},
          {s((0, 0), (0, 2)), s((0, 1), (0, 3))}} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, Finset.sdiff_empty, Finset.sdiff_self,
      show ({s((0, 0), (0, 2)), s((0, 1), (0, 3))} : Finset (Sym2 (Fin 1 × ℕ))) \
        {s((0, 0), (0, 2))} = {s((0, 1), (0, 3))} by decide,
      show ({s((0, 0), (0, 2)), s((0, 1), (0, 3))} : Finset (Sym2 (Fin 1 × ℕ))) \
        {s((0, 1), (0, 3))} = {s((0, 0), (0, 2))} by decide,
      show ofRaw ({s((0, 0), (0, 2))} : Finset (Sym2 (Fin 1 × ℕ))) = chord 0 0 by decide,
      show ofRaw ({s((0, 1), (0, 3))} : Finset (Sym2 (Fin 1 × ℕ))) = chord 0 0 by decide,
      show ofRaw (∅ : Finset (Sym2 (Fin 1 × ℕ))) = 1 from rfl, map_one, two_nsmul]
    abel
  have hP : comul (R := ℚ) (of ℚ (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))}) -
      of ℚ (Fin 1) (chord 0 0) * of ℚ (Fin 1) (chord 0 0)) =
      (of ℚ (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))}) -
        of ℚ (Fin 1) (chord 0 0) * of ℚ (Fin 1) (chord 0 0)) ⊗ₜ[ℚ] 1 +
      1 ⊗ₜ[ℚ] (of ℚ (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))}) -
        of ℚ (Fin 1) (chord 0 0) * of ℚ (Fin 1) (chord 0 0)) := by
    rw [map_sub, hX, Bialgebra.comul_mul, hθ, sub_tmul, tmul_sub]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, two_nsmul]
    abel
  have h0 := degreePart_zero ℚ (Fin 1)
  rw [map_mul]
  conv_lhs => rw [← sub_add_cancel (of ℚ (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))}))
    (of ℚ (Fin 1) (chord 0 0) * of ℚ (Fin 1) (chord 0 0))]
  rw [map_add, Eulerian.eulerianIdempotent_of_primitive _ h0 hP,
    Eulerian.eulerianIdempotent_mul_of_primitive _ h0 hθ hθ, sub_self, smul_zero, add_zero]

end ChordDiagrams

end Published3
