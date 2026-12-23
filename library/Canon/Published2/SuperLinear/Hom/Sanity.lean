/-
Tests for the homogeneous linear maps between super vector spaces.
-/
import Canon.Algebra.Superalgebra.BrauerWall
import Canon.LieSuper.SuperMatrix
import Canon.Published2.SuperLinear.Coordinates.Sanity
import Canon.Published2.SuperLinear.Hom
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Tests for the homogeneous linear maps

The matrix of a homogeneous map, composition, the identity, the grading of the endomorphism algebra,
and maps of `ℚ^(1|1)` that are odd, or not homogeneous.
-/

namespace Published2.SuperLinear.HomSanity

universe u

variable {R : Type*} [CommRing R]

/-- Link. A matrix gives a map of degree `q` exactly when it is a matrix of degree `q` for the
degrees of the basis vectors. -/
theorem toLin'_mem_homPart_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ZMod 2)
    (q : ZMod 2) (M : Matrix ι ι R) :
    Matrix.toLin' M ∈ homPart (coordinatePart R ε) (coordinatePart R ε) q ↔
      M ∈ Matrix.parityPart ε q := by
  have key : ∀ i j q : ZMod 2, i + j ≠ q ↔ i ≠ j + q := by decide
  constructor
  · intro h a b hab
    have hb : (Pi.single b 1 : ι → R) ∈ coordinatePart R ε (ε b) := fun c hc =>
      Pi.single_eq_of_ne (fun hcb => hc (by rw [hcb])) _
    have h1 := h (ε b) _ hb a ((key _ _ _).1 hab)
    rwa [Matrix.toLin'_apply, Matrix.mulVec_single_one] at h1
  · intro h i x hx a ha
    rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : ε b = i
    · rw [h a b ((key _ _ _).2 (by rwa [hb])), zero_mul]
    · rw [hx b hb, mul_zero]

/-- Property. The degrees add under composition. -/
theorem comp_mem_homPart {U V W : Type*} [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {𝒰 : ZMod 2 → Submodule R U} {𝒱 : ZMod 2 → Submodule R V}
    {𝒲 : ZMod 2 → Submodule R W} {p q : ZMod 2} {f : V →ₗ[R] W} {g : U →ₗ[R] V}
    (hf : f ∈ homPart 𝒱 𝒲 p) (hg : g ∈ homPart 𝒰 𝒱 q) : f ∘ₗ g ∈ homPart 𝒰 𝒲 (q + p) :=
  fun i x hx => by
    rw [← add_assoc]
    exact hf _ _ (hg i x hx)

/-- Property. The identity has degree `0`. -/
theorem id_mem_homPart {V : Type*} [AddCommGroup V] [Module R V] (𝒱 : ZMod 2 → Submodule R V) :
    LinearMap.id ∈ homPart 𝒱 𝒱 0 :=
  fun i x hx => by rwa [add_zero]

/-- Link. The endomorphisms of degree `q` are those of the graded endomorphism algebra. -/
theorem homPart_eq_endGrading {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    (𝒱 : ZMod 2 → Submodule k V) (q : ZMod 2) :
    homPart 𝒱 𝒱 q = BrauerWall.endGrading 𝒱 q :=
  Submodule.ext fun f => forall_congr' fun i => by rw [add_comm]

/-- Example. On `ℚ^(1|1)` the exchange of the two coordinates is odd and not even. -/
theorem swap_mem_part_one :
    Matrix.toLin' !![0, 1; 1, 0] ∈
        (homSpace (coordinateSpace ℚ ![0, 1]) (coordinateSpace ℚ ![0, 1])).part 1 ∧
      Matrix.toLin' !![0, 1; 1, 0] ∉
        (homSpace (coordinateSpace ℚ ![0, 1]) (coordinateSpace ℚ ![0, 1])).part 0 := by
  refine ⟨(toLin'_mem_homPart_iff _ _ _).2 fun a b hab => ?_, fun h => ?_⟩
  · fin_cases a <;> fin_cases b <;> simp_all
  · simpa using (toLin'_mem_homPart_iff _ _ _).1 h 0 1 (by decide)

/-- Non-example. On `ℚ^(1|1)` the map with matrix `[1, 1; 0, 1]` is neither even nor odd. -/
theorem not_isHomogeneous_shear :
    ¬ (homSpace (coordinateSpace ℚ ![0, 1]) (coordinateSpace ℚ ![0, 1])).IsHomogeneous
      (Matrix.toLin' !![1, 1; 0, 1]) := by
  rintro (h | h)
  · simpa using (toLin'_mem_homPart_iff _ _ _).1 h 0 1 (by decide)
  · simpa using (toLin'_mem_homPart_iff _ _ _).1 h 0 0 (by decide)

end Published2.SuperLinear.HomSanity
