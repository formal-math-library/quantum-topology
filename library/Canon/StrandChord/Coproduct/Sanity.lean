/-
Tests for the coproduct of the algebra of chord diagrams.
-/
import Canon.StrandChord.Coproduct
import Canon.StrandChord.LinesAlgebra
import Canon.Lemmas.StrandChord.Antipode

/-!
# Tests for the coproduct of the algebra of chord diagrams

* The formula on the class of a diagram, on any strands and on `p` lines; a diagram with `n`
  chords has `2 ^ n` splittings, and the numbers of chords of the two parts add up to `n`.
* Values: the unit goes to `1 ⊗ 1`; a diagram with one chord is primitive; a stack of two
  chords gives four terms; the diagram with two crossing chords on one line gives
  `X ⊗ 1 + 2 θ ⊗ θ + 1 ⊗ X`, where `θ` is the diagram with one chord.
* Properties: the coproduct is multiplicative, coassociative and cocommutative, the coefficient
  of the diagram without chords is its counit and there is an antipode, so that it is the
  coproduct of a Hopf algebra structure; the commutator of two primitive elements is primitive.
* What fails: a stack of two chords is not primitive, a chord is not group-like, and the
  coproduct is not the map `x ↦ x ⊗ 1`.
-/

namespace StrandChord.CoproductSanity

open StrandChord ChordAlgebra Diagram TensorProduct

section General

variable (R : Type*) [CommRing R] (ι : Type*) [DecidableEq ι]

/-- Property. The value on the class of a diagram `D`: one term for every set `C` of chords of
`D`, the class of the diagram of the chords in `C` tensor the class of the diagram of the
other chords. -/
theorem comul_of_eq_sum (D : Diagram ι) :
    comul R ι (of R ι D) =
      ∑ C ∈ D.chords.powerset, of R ι (ofRaw C) ⊗ₜ[R] of R ι (ofRaw (D.chords \ C)) :=
  comul_of R ι D

/-- Property. On `p` lines this is a linear map from the algebra `A(p)` to its tensor square,
with the same value on the class of a diagram on the `p` lines. -/
theorem comul_lines_of (p : ℕ) (D : Diagram (Fin p)) :
    (comul R (Fin p) : LinesAlgebra R p →ₗ[R] LinesAlgebra R p ⊗[R] LinesAlgebra R p)
        (of R (Fin p) D) =
      ∑ C ∈ D.chords.powerset,
        (of R (Fin p) (ofRaw C) : LinesAlgebra R p) ⊗ₜ[R] of R (Fin p) (ofRaw (D.chords \ C)) :=
  comul_of R (Fin p) D

/-- Property. A diagram with `n` chords has `2 ^ n` splittings. -/
theorem card_powerset_chords (D : Diagram ι) : D.chords.powerset.card = 2 ^ D.degree :=
  Finset.card_powerset D.chords

/-- Property. The two diagrams of a splitting have together as many chords as the diagram. -/
theorem degree_ofRaw_add_degree_ofRaw {D : Diagram ι} {C : Finset (Sym2 (ι × ℕ))}
    (hC : C ⊆ D.chords) : (ofRaw C).degree + (ofRaw (D.chords \ C)).degree = D.degree := by
  rw [degree_ofRaw (D.isValid_chords.subset hC),
    degree_ofRaw (D.isValid_chords.subset Finset.sdiff_subset), add_comm]
  exact Finset.card_sdiff_add_card_eq_card hC

/-- Property. The part with all the chords is the diagram itself, and the part with no chord is
the diagram without chords. -/
theorem ofRaw_chords_and_empty (D : Diagram ι) :
    ofRaw D.chords = D ∧ ofRaw (∅ : Finset (Sym2 (ι × ℕ))) = 1 :=
  ⟨ofRaw_chords D, rfl⟩

/-- Value. The unit goes to `1 ⊗ 1`. -/
theorem comul_unit : comul R ι 1 = 1 ⊗ₜ[R] 1 :=
  comul_one R ι

/-- Value. The class of the diagram with one chord, joining the strands `i` and `j`, is
primitive. -/
theorem comul_chord_primitive (i j : ι) :
    comul R ι (of R ι (chord i j)) =
      of R ι (chord i j) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] of R ι (chord i j) :=
  comul_of_chord R i j

/-- Property. The coproduct is multiplicative. -/
theorem comul_multiplicative (x y : ChordAlgebra R ι) :
    comul R ι (x * y) = comul R ι x * comul R ι y :=
  comul_mul R x y

/-- Value. A stack of two chords `u` on `v` gives the four terms
`u v ⊗ 1 + u ⊗ v + v ⊗ u + 1 ⊗ u v`. -/
theorem comul_chord_mul_chord (i j k l : ι) :
    comul R ι (of R ι (chord i j * chord k l)) =
      of R ι (chord i j * chord k l) ⊗ₜ[R] 1 + of R ι (chord i j) ⊗ₜ[R] of R ι (chord k l) +
        of R ι (chord k l) ⊗ₜ[R] of R ι (chord i j) + 1 ⊗ₜ[R] of R ι (chord i j * chord k l) := by
  rw [map_mul, comul_mul, comul_of_chord, comul_of_chord, add_mul, mul_add, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  simp only [mul_one, one_mul]
  abel

/-- Property. The coproduct is coassociative. -/
theorem comul_coassociative (x : ChordAlgebra R ι) :
    TensorProduct.assoc R (ChordAlgebra R ι) (ChordAlgebra R ι) (ChordAlgebra R ι)
        ((comul R ι).rTensor (ChordAlgebra R ι) (comul R ι x)) =
      (comul R ι).lTensor (ChordAlgebra R ι) (comul R ι x) :=
  LinearMap.congr_fun (comul_coassoc R ι) x

/-- Property. The coefficient of the diagram without chords is a counit on both sides. -/
theorem counit_comul (x : ChordAlgebra R ι) :
    (counit R ι).toLinearMap.rTensor (ChordAlgebra R ι) (comul R ι x) = (1 : R) ⊗ₜ[R] x ∧
      (counit R ι).toLinearMap.lTensor (ChordAlgebra R ι) (comul R ι x) = x ⊗ₜ[R] (1 : R) :=
  ⟨LinearMap.congr_fun (rTensor_counit_comp_comul R ι) x,
    LinearMap.congr_fun (lTensor_counit_comp_comul R ι) x⟩

/-- Property. The counit is `1` on the class of the diagram without chords and `0` on the class
of a diagram with a chord. -/
theorem counit_of_eq (D : Diagram ι) :
    counit R ι (of R ι D) = if D = 1 then 1 else 0 := by
  rw [counit_of]
  refine if_congr ⟨eq_one_of_degree_eq_zero, fun h => ?_⟩ rfl rfl
  rw [h, degree_one]

/-- Property. The coproduct is cocommutative. -/
theorem comul_cocommutative (x : ChordAlgebra R ι) :
    TensorProduct.comm R (ChordAlgebra R ι) (ChordAlgebra R ι) (comul R ι x) = comul R ι x :=
  LinearMap.congr_fun (comm_comp_comul R ι) x

/-- Property. There is an antipode `S`: both `μ ∘ (S ⊗ id) ∘ δ` and `μ ∘ (id ⊗ S) ∘ δ` are the
counit followed by the unit. -/
theorem antipode_comul (x : ChordAlgebra R ι) :
    LinearMap.mul' R (ChordAlgebra R ι)
          ((antipode R ι).rTensor (ChordAlgebra R ι) (comul R ι x)) =
        algebraMap R (ChordAlgebra R ι) (counit R ι x) ∧
      LinearMap.mul' R (ChordAlgebra R ι)
          ((antipode R ι).lTensor (ChordAlgebra R ι) (comul R ι x)) =
        algebraMap R (ChordAlgebra R ι) (counit R ι x) :=
  ⟨LinearMap.congr_fun (mul_antipode_rTensor_comul R ι) x,
    LinearMap.congr_fun (mul_antipode_lTensor_comul R ι) x⟩

/-- Property. It is the coproduct of a Hopf algebra structure on the algebra of chord diagrams,
whose counit is the coefficient of the diagram without chords. -/
theorem hopfAlgebra_comul_eq :
    (Coalgebra.comul : ChordAlgebra R ι →ₗ[R] ChordAlgebra R ι ⊗[R] ChordAlgebra R ι) =
        comul R ι ∧
      (Bialgebra.counitAlgHom R (ChordAlgebra R ι) : ChordAlgebra R ι →ₐ[R] R) = counit R ι ∧
        (HopfAlgebra.antipode R : ChordAlgebra R ι →ₗ[R] ChordAlgebra R ι) = antipode R ι :=
  ⟨rfl, rfl, rfl⟩

/-- Value. The antipode sends the class of the diagram with one chord to its negative, as it
does every primitive element. -/
theorem antipode_chord (i j : ι) : antipode R ι (of R ι (chord i j)) = -of R ι (chord i j) :=
  antipode_of_of_degree_eq_one R (degree_chord i j)

/-- Property. The commutator of two primitive elements is primitive. -/
theorem comul_commutator {x y : ChordAlgebra R ι}
    (hx : comul R ι x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x) (hy : comul R ι y = y ⊗ₜ[R] 1 + 1 ⊗ₜ[R] y) :
    comul R ι (x * y - y * x) = (x * y - y * x) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] (x * y - y * x) := by
  rw [map_sub, comul_mul, comul_mul, hx, hy, add_mul, mul_add, mul_add, add_mul, mul_add,
    mul_add, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, sub_tmul,
    tmul_sub]
  simp only [mul_one, one_mul]
  abel

end General

/-- Value. On two lines, the diagram without chords goes to `1 ⊗ 1`. -/
theorem comul_empty : comul ℚ (Fin 2) (of ℚ (Fin 2) 1) = 1 ⊗ₜ[ℚ] 1 := by
  rw [map_one]
  exact comul_one ℚ (Fin 2)

/-- Value. On two lines, `δ u₁₂ = u₁₂ ⊗ 1 + 1 ⊗ u₁₂`. -/
theorem comul_chord :
    comul ℚ (Fin 2) (of ℚ (Fin 2) (chord 0 1)) =
      of ℚ (Fin 2) (chord 0 1) ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] of ℚ (Fin 2) (chord 0 1) :=
  comul_of_chord ℚ 0 1

/-- Example. On three lines,
`δ (u₁₂ u₂₃) = u₁₂ u₂₃ ⊗ 1 + u₁₂ ⊗ u₂₃ + u₂₃ ⊗ u₁₂ + 1 ⊗ u₁₂ u₂₃`. -/
theorem comul_chord_mul_chord_lines :
    comul ℚ (Fin 3) (of ℚ (Fin 3) (chord 0 1 * chord 1 2)) =
      of ℚ (Fin 3) (chord 0 1 * chord 1 2) ⊗ₜ[ℚ] 1 +
          of ℚ (Fin 3) (chord 0 1) ⊗ₜ[ℚ] of ℚ (Fin 3) (chord 1 2) +
        of ℚ (Fin 3) (chord 1 2) ⊗ₜ[ℚ] of ℚ (Fin 3) (chord 0 1) +
      1 ⊗ₜ[ℚ] of ℚ (Fin 3) (chord 0 1 * chord 1 2) :=
  comul_chord_mul_chord ℚ (Fin 3) 0 1 1 2

/-- Example. On one line, the diagram `X` with two crossing chords is not a stack of two
diagrams; each of its chords alone is the diagram `θ` with one chord, and
`δ X = X ⊗ 1 + 2 θ ⊗ θ + 1 ⊗ X`. -/
theorem comul_crossing :
    comul ℚ (Fin 1) (of ℚ (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))})) =
      of ℚ (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))}) ⊗ₜ[ℚ] 1 +
          2 • (of ℚ (Fin 1) (chord 0 0) ⊗ₜ[ℚ] of ℚ (Fin 1) (chord 0 0)) +
        1 ⊗ₜ[ℚ] of ℚ (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))}) := by
  have hv : Raw.IsValid
      ({s((0, 0), (0, 2)), s((0, 1), (0, 3))} : Finset (Sym2 (Fin 1 × ℕ))) := by decide
  rw [comul_of_ofRaw ℚ hv,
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

/-- Non-example. A stack of two chords is not primitive. -/
theorem comul_chord_mul_chord_ne :
    comul ℚ (Fin 3) (of ℚ (Fin 3) (chord 0 1 * chord 1 2)) ≠
      of ℚ (Fin 3) (chord 0 1 * chord 1 2) ⊗ₜ[ℚ] 1 +
        1 ⊗ₜ[ℚ] of ℚ (Fin 3) (chord 0 1 * chord 1 2) := by
  intro h
  have h1 := congrArg (augmentationSq ℚ (Fin 3)) h
  rw [augmentationSq_comul_of, map_add, ← map_one (of ℚ (Fin 3)), augmentationSq_tmul_of,
    augmentationSq_tmul_of, degree_mul, degree_chord, degree_chord] at h1
  norm_num at h1

/-- Non-example. A chord is not group-like: `δ u₁₂` is not `u₁₂ ⊗ u₁₂`. -/
theorem comul_chord_ne_tmul_self :
    comul ℚ (Fin 2) (of ℚ (Fin 2) (chord 0 1)) ≠
      of ℚ (Fin 2) (chord 0 1) ⊗ₜ[ℚ] of ℚ (Fin 2) (chord 0 1) := by
  intro h
  have h1 := congrArg (augmentationSq ℚ (Fin 2)) h
  rw [augmentationSq_comul_of, augmentationSq_tmul_of, degree_chord] at h1
  norm_num at h1

/-- Non-example. The coproduct is not the map `x ↦ x ⊗ 1`: `δ u₁₂` is not `u₁₂ ⊗ 1`. -/
theorem comul_chord_ne_tmul_one :
    comul ℚ (Fin 2) (of ℚ (Fin 2) (chord 0 1)) ≠ of ℚ (Fin 2) (chord 0 1) ⊗ₜ[ℚ] 1 := by
  intro h
  have h1 := congrArg (augmentationSq ℚ (Fin 2)) h
  rw [augmentationSq_comul_of, ← map_one (of ℚ (Fin 2)), augmentationSq_tmul_of,
    degree_chord] at h1
  norm_num at h1

end StrandChord.CoproductSanity
