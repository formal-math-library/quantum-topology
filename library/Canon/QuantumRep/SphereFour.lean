/-
The quantum representation of the mapping class group of the four-punctured sphere, all four
punctures carrying the colour 1.
-/
import Canon.Surface.SphereFour
import Canon.Lemmas.Surface.SphereFour
import Canon.QuantumRep.Colour
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The quantum representation of the four-punctured sphere at the colour 1

Let `A` be a unit of a field.  The skein module of the ball with four marked points on its
boundary, each of the colour 1, is spanned by the two pairings of the points without crossings:
`u`, which joins the points 1, 2 and the points 3, 4, and `v`, which joins 1, 4 and 2, 3.
Gluing two pairings along the sphere gives one or two closed curves, each worth
`δ = -(A ^ 2 + A ^ (-2))`; this is the bracket form, and the state space of the four-punctured
sphere is the quotient of the span of `u`, `v` by its radical.  A half-twist of two neighbouring
points acts through the Kauffman bracket, as `A • 1 + A⁻¹ • e`, where `e` caps the two points
off and joins them again.  Up to scalars these operators satisfy the relations of the mapping
class group, and give its projective representation on the state space.

## Main definitions

* `QuantumRep.SphereFour.StateSpace A`: the state space.
* `QuantumRep.SphereFour.rep A`: the projective representation of `Surface.SphereFour.Mod`.
-/

namespace QuantumRep

namespace SphereFour

variable {K : Type*} [Field K]

/-- The operator `e_{i+1}` on the span of the pairings `u`, `v`, in this basis: it caps off the
points `i + 1`, `i + 2` and joins them again.  The operators `e₁` and `e₃` send `u` to `δ • u`
and `v` to `u`; the operator `e₂` sends `u` to `v` and `v` to `δ • v`, where
`δ = peripheralValue A 0` is the value of a closed curve. -/
def cupCap (A : K) (i : Fin 3) : Matrix (Fin 2) (Fin 2) K :=
  if i = 1 then !![0, 0; 1, peripheralValue A 0] else !![peripheralValue A 0, 1; 0, 0]

/-- The matrix `A • 1 + A⁻¹ • e_{i+1}` by which the half-twist `σ_{i+1}` acts on the span of the
pairings `u`, `v`: the Kauffman bracket of the crossing that the half-twist adds. -/
def halfTwistMatrix (A : K) (i : Fin 3) : Matrix (Fin 2) (Fin 2) K :=
  A • (1 : Matrix (Fin 2) (Fin 2) K) + A⁻¹ • cupCap A i

/-- The matrix of the bracket form in the basis `u`, `v`: gluing a pairing to itself gives two
closed curves, gluing `u` to `v` gives one. -/
def gram (A : K) : Matrix (Fin 2) (Fin 2) K :=
  !![peripheralValue A 0 ^ 2, peripheralValue A 0; peripheralValue A 0, peripheralValue A 0 ^ 2]

/-- The radical of the bracket form: the vectors that pair to zero with every vector. -/
def radical (A : K) : Submodule K (Fin 2 → K) :=
  LinearMap.ker (Matrix.toLin' (gram A))

/-- The state space of the sphere with four punctures of the colour 1, at the parameter `A` of
the Kauffman bracket, a unit of the field `K`: the vector space over `K` spanned by the two
pairings `u`, `v` of the four points, modulo the radical of the bracket form.  At a primitive
`2p`-th root of unity `A` it is the vector space that the theory of Blanchet, Habegger, Masbaum
and Vogel at level `p` assigns to this sphere.

See more: Blanchet-Habegger-Masbaum-Vogel, Topological quantum field theories derived from the Kauffman bracket (1995), Section 1
Convention: all four punctures carry the colour 1; the space is given in the basis of the two pairings without crossings, as a quotient of the skein module of the ball. -/
def StateSpace (A : Kˣ) : ModuleCat K :=
  ModuleCat.of K ((Fin 2 → K) ⧸ radical (A : K))

/-- The class in the state space of a vector of the span of the pairings `u`, `v`. -/
def StateSpace.mk (A : Kˣ) : (Fin 2 → K) →ₗ[K] StateSpace A :=
  (radical (A : K)).mkQ

theorem StateSpace.mk_surjective (A : Kˣ) : Function.Surjective (StateSpace.mk A) :=
  Submodule.mkQ_surjective (radical (A : K))

/-- The operators `e_i` are symmetric for the bracket form. -/
theorem gram_mul_cupCap (A : K) (i : Fin 3) :
    gram A * cupCap A i = (cupCap A i).transpose * gram A := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [gram, cupCap, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The operators `e_i` at `A⁻¹` and at `A` agree, the value of a closed curve being the same. -/
theorem cupCap_inv (A : K) (i : Fin 3) : cupCap A⁻¹ i = cupCap A i := by
  simp [cupCap, peripheralValue, add_comm]

/-- The matrix of a half-twist at `A⁻¹` is inverse to its matrix at `A`. -/
theorem halfTwistMatrix_mul_inv {A : K} (hA : A ≠ 0) (i : Fin 3) :
    halfTwistMatrix A i * halfTwistMatrix A⁻¹ i = 1 := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [halfTwistMatrix, cupCap, peripheralValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply] <;> field_simp <;> ring

/-- The braid relation between the matrices of the first two half-twists. -/
theorem halfTwistMatrix_braid {A : K} (hA : A ≠ 0) :
    halfTwistMatrix A 0 * halfTwistMatrix A 1 * halfTwistMatrix A 0 =
      halfTwistMatrix A 1 * halfTwistMatrix A 0 * halfTwistMatrix A 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [halfTwistMatrix, cupCap, peripheralValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply] <;> field_simp <;> ring

/-- The product of the matrices of the half-twists `σ₁ σ₂ σ₁` has trace zero. -/
theorem trace_halfTwistMatrix_mul_mul {A : K} (hA : A ≠ 0) :
    (halfTwistMatrix A 0 * halfTwistMatrix A 1 * halfTwistMatrix A 0).trace = 0 := by
  simp [halfTwistMatrix, cupCap, peripheralValue, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.one_apply]
  field_simp
  ring

/-- The first and the third half-twist have the same matrix. -/
theorem halfTwistMatrix_two (A : K) : halfTwistMatrix A 2 = halfTwistMatrix A 0 := by
  simp [halfTwistMatrix, cupCap]

/-- A two-by-two matrix of trace zero squares to a scalar matrix. -/
theorem mul_self_of_trace_eq_zero (M : Matrix (Fin 2) (Fin 2) K) (h : M.trace = 0) :
    M * M = (-M.det) • (1 : Matrix (Fin 2) (Fin 2) K) := by
  rw [Matrix.trace_fin_two] at h
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  · linear_combination M 0 0 * h
  · linear_combination M 0 1 * h
  · linear_combination M 1 0 * h
  · linear_combination M 1 1 * h

/-- A matrix `a • 1 + b • e_i` maps the radical of the bracket form into itself. -/
theorem smul_one_add_smul_cupCap_mulVec_mem_radical (A a b : K) (i : Fin 3) {x : Fin 2 → K}
    (hx : x ∈ radical A) :
    (a • (1 : Matrix (Fin 2) (Fin 2) K) + b • cupCap A i).mulVec x ∈ radical A := by
  simp only [radical, LinearMap.mem_ker, Matrix.toLin'_apply] at hx ⊢
  rw [Matrix.mulVec_mulVec, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
    gram_mul_cupCap, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, hx]
  simp

/-- The matrix of a half-twist maps the radical of the bracket form into itself. -/
theorem halfTwistMatrix_mulVec_mem_radical (A : K) (i : Fin 3) {x : Fin 2 → K}
    (hx : x ∈ radical A) : (halfTwistMatrix A i).mulVec x ∈ radical A := by
  unfold halfTwistMatrix
  exact smul_one_add_smul_cupCap_mulVec_mem_radical A _ _ i hx

/-- The matrix of an inverse half-twist maps the radical of the bracket form into itself. -/
theorem halfTwistMatrix_inv_mulVec_mem_radical (A : K) (i : Fin 3) {x : Fin 2 → K}
    (hx : x ∈ radical A) : (halfTwistMatrix A⁻¹ i).mulVec x ∈ radical A := by
  unfold halfTwistMatrix
  rw [cupCap_inv]
  exact smul_one_add_smul_cupCap_mulVec_mem_radical A _ _ i hx

/-- The linear automorphism of the span of the pairings `u`, `v` given by the matrix of the
half-twist `σ_{i+1}`; its inverse is given by the matrix at `A⁻¹`. -/
def halfTwistEquiv (A : Kˣ) (i : Fin 3) : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) :=
  LinearEquiv.ofLinearMap (Matrix.toLin' (halfTwistMatrix (A : K) i))
    (Matrix.toLin' (halfTwistMatrix (A : K)⁻¹ i))
    (by rw [← Matrix.toLin'_mul, halfTwistMatrix_mul_inv A.ne_zero i, Matrix.toLin'_one])
    (by
      have h := halfTwistMatrix_mul_inv (inv_ne_zero A.ne_zero) i
      rw [inv_inv] at h
      rw [← Matrix.toLin'_mul, h, Matrix.toLin'_one])

theorem halfTwistEquiv_apply (A : Kˣ) (i : Fin 3) (x : Fin 2 → K) :
    halfTwistEquiv A i x = (halfTwistMatrix (A : K) i).mulVec x :=
  rfl

theorem halfTwistEquiv_symm_apply (A : Kˣ) (i : Fin 3) (x : Fin 2 → K) :
    (halfTwistEquiv A i).symm x = (halfTwistMatrix (A : K)⁻¹ i).mulVec x :=
  rfl

/-- The half-twists map the radical of the bracket form onto itself. -/
theorem radical_map_halfTwistEquiv (A : Kˣ) (i : Fin 3) :
    (radical (A : K)).map (halfTwistEquiv A i : (Fin 2 → K) →ₗ[K] (Fin 2 → K)) =
      radical (A : K) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact halfTwistMatrix_mulVec_mem_radical (A : K) i hx
  · intro y hy
    exact ⟨(halfTwistEquiv A i).symm y, halfTwistMatrix_inv_mulVec_mem_radical (A : K) i hy,
      (halfTwistEquiv A i).apply_symm_apply y⟩

/-- The automorphism of the state space induced by the half-twist `σ_{i+1}`. -/
def halfTwistAut (A : Kˣ) (i : Fin 3) : StateSpace A ≃ₗ[K] StateSpace A :=
  Submodule.Quotient.equiv (radical (A : K)) (radical (A : K)) (halfTwistEquiv A i)
    (radical_map_halfTwistEquiv A i)

theorem halfTwistAut_mk (A : Kˣ) (i : Fin 3) (x : Fin 2 → K) :
    halfTwistAut A i (StateSpace.mk A x) =
      StateSpace.mk A ((halfTwistMatrix (A : K) i).mulVec x) :=
  rfl

/-- A linear automorphism that is a scalar multiple of the identity is central. -/
theorem mem_center_of_forall_eq_smul {V : Type*} [AddCommGroup V] [Module K V] (T : V ≃ₗ[K] V)
    (c : K) (h : ∀ v, T v = c • v) : T ∈ Subgroup.center (V ≃ₗ[K] V) := by
  rw [Subgroup.mem_center_iff]
  intro S
  ext v
  simp [h]

/-- The classes up to scalars of the automorphisms induced by the three half-twists satisfy
the relators of the mapping class group. -/
theorem lift_halfTwistAut_eq_one (A : Kˣ) :
    ∀ r ∈ Surface.SphereFour.relators,
      FreeGroup.lift (fun i => (QuotientGroup.mk (halfTwistAut A i) :
        (StateSpace A ≃ₗ[K] StateSpace A) ⧸
          Subgroup.center (StateSpace A ≃ₗ[K] StateSpace A))) r = 1 := by
  have hmk : ∀ (T : StateSpace A ≃ₗ[K] StateSpace A) (M : Matrix (Fin 2) (Fin 2) K),
      (∀ x, T (StateSpace.mk A x) = StateSpace.mk A (M.mulVec x)) →
      ∀ (S : StateSpace A ≃ₗ[K] StateSpace A) (N : Matrix (Fin 2) (Fin 2) K),
      (∀ x, S (StateSpace.mk A x) = StateSpace.mk A (N.mulVec x)) →
      ∀ x, (T * S) (StateSpace.mk A x) = StateSpace.mk A ((M * N).mulVec x) := by
    intro T M hT S N hS x
    rw [LinearEquiv.mul_apply, hS, hT, Matrix.mulVec_mulVec]
  have h010 := hmk _ _ (hmk _ _ (halfTwistAut_mk A 0) _ _ (halfTwistAut_mk A 1)) _ _
    (halfTwistAut_mk A 0)
  have h101 := hmk _ _ (hmk _ _ (halfTwistAut_mk A 1) _ _ (halfTwistAut_mk A 0)) _ _
    (halfTwistAut_mk A 1)
  refine Surface.SphereFour.lift_eq_one_of_mem_relators _ ?_ ?_ ?_
  · have h20 : halfTwistAut A 2 = halfTwistAut A 0 := by
      ext v
      obtain ⟨x, rfl⟩ := StateSpace.mk_surjective A v
      rw [halfTwistAut_mk, halfTwistAut_mk, halfTwistMatrix_two]
    exact congrArg _ h20
  · rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      ← QuotientGroup.mk_mul]
    congr 1
    ext v
    obtain ⟨x, rfl⟩ := StateSpace.mk_surjective A v
    rw [h010, h101, halfTwistMatrix_braid A.ne_zero]
  · rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow,
      QuotientGroup.eq_one_iff, sq]
    refine mem_center_of_forall_eq_smul _
      (-(halfTwistMatrix (A : K) 0 * halfTwistMatrix (A : K) 1 * halfTwistMatrix (A : K) 0).det)
      fun v => ?_
    obtain ⟨x, rfl⟩ := StateSpace.mk_surjective A v
    rw [hmk _ _ h010 _ _ h010, mul_self_of_trace_eq_zero _ (trace_halfTwistMatrix_mul_mul A.ne_zero),
      Matrix.smul_mulVec, Matrix.one_mulVec, map_smul]

/-- The quantum representation of the mapping class group of the sphere with four punctures of
the colour 1, at the parameter `A` of the Kauffman bracket: the homomorphism to the group of
linear automorphisms of the state space modulo scalars that sends the half-twist `σ_{i+1}` to
the class of the operator `A • 1 + A⁻¹ • e_{i+1}`.  At a primitive `2p`-th root of unity `A` it is
the projective representation of the theory of Blanchet, Habegger, Masbaum and Vogel at level
`p`; every mapping class preserves the colouring, since all four colours are equal.

See more: Andersen-Masbaum-Ueno, Topological quantum field theory and the Nielsen-Thurston classification of M(0,4) (2006), Section 3
Convention: all four punctures carry the colour 1, for odd `p` equivalent to the even colour `p - 3`; a half-twist acts by `A • 1 + A⁻¹ • e`, so that its eigenvalue on the pairing that it caps is `-A⁻³`; the target is the automorphism group of the state space modulo its centre, the scalars. -/
def rep (A : Kˣ) : Surface.SphereFour.Mod →*
    (StateSpace A ≃ₗ[K] StateSpace A) ⧸
      Subgroup.center (StateSpace A ≃ₗ[K] StateSpace A) :=
  PresentedGroup.toGroup (f := fun i => QuotientGroup.mk (halfTwistAut A i))
    (lift_halfTwistAut_eq_one A)

end SphereFour

end QuantumRep
