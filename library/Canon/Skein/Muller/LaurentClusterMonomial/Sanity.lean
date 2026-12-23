/-
Tests for the Laurent cluster monomials of a triangulation of a marked surface.
-/
import Canon.Lemmas.Cluster.LaurentFrame
import Canon.Skein.Muller.ArcMonomial.Sanity
import Canon.Skein.Muller.Cluster.Sanity
import Canon.Skein.Muller.EdgeClass.Sanity
import Canon.Skein.Muller.LaurentClusterMonomial

/-!
# Tests for Laurent cluster monomials

The first part treats the relation `IsLaurentClusterMonomial.IsLaurentMonomial` between a family
`x` of elements of an algebra, an exponent `α` and an element `y` of a division ring: the
Laurent monomial does not depend on the decomposition of the exponent; the multiplication rule
and the commutation rule hold for all integer exponents; the values at `0`, at the exponents in
`ℕ^E`, at the basis vectors, their opposites and their differences; the Laurent monomials lie in
the localisation at the family, and the family itself must quasi-commute by the matrix.  Real
examples: in the quantum torus of a skew-symmetric matrix the Laurent monomials in the generators
are the monomials `M^α`, and the toric frame of a quantum seed consists of the Laurent monomials
in its cluster variables.

The second part treats the Laurent cluster monomials of a triangulation of a marked surface:
they are well defined and multiply by the rules of the source; they are the values of the toric
frame of the seed of the triangulation, and the monomials of the quantum torus in which the
skein algebra embeds; on the disc with three marked points they are the Laurent monomials in the
classes of the three chords, with the sign of the normalisation checked against a skein relation
of the disc; the transposed orientation matrix admits no Laurent monomial in these classes, and
over the Laurent polynomials `ℤ[T;T⁻¹]` with `v = T` the values are proved with nothing assumed.
The half-plane filled by one triangle, a surface with the reversed orientation and the empty
surface have none.

The last part links the relation with the monomials `[Δ^α]` in a family of arcs
(`Skein.MullerSkein.IsArcMonomial`): for the near arc and the far arc of the half-plane with
three marked points, the Laurent monomial of exponent `β' - β` is the normalised quotient of the
monomials `[Δ^β]` and `[Δ^β']`.
-/

namespace Skein.MullerLaurentSanity

open scoped Manifold ContDiff
open scoped Matrix
open Cluster Cluster.LaurentFrame Skein.MullerSkein
open Skein.MullerSkein.IsLaurentClusterMonomial (IsLaurentMonomial)

/-! ### Laurent monomials in a family of elements of an algebra -/

section Algebra

variable {R A K E : Type*} [CommRing R] [Ring A] [Algebra R A] [DivisionRing K] [Algebra R K]
  [Fintype E] [DecidableEq E] {v : Rˣ} {Λ : Matrix E E ℤ} {φ : A →ₐ[R] K} {x : E → A}
  {α α' : E → ℤ} {y y' y'' : K}

/-- The inverse of a multiple by a unit of the ground ring. -/
theorem inv_units_smul (u : Rˣ) (z : K) : (u • z)⁻¹ = u⁻¹ • z⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [smul_zero, inv_zero, smul_zero]
  · refine inv_eq_of_mul_eq_one_right ?_
    rw [smul_mul_smul_comm, mul_inv_cancel, mul_inv_cancel₀ hz, one_smul]

/-- The relation in terms of frames: the family of monomials is a frame with the values `x` on
the basis vectors, and `y` is a Laurent quotient of its image. -/
theorem isLaurentMonomial_iff_isFrame :
    IsLaurentMonomial v Λ φ x α y ↔ ∃ m : (E → ℕ) → A, IsFrame v Λ m ∧
      (∀ e, m (Pi.single e 1) = x e) ∧ ∃ β β' : E → ℕ, (∀ e, α e = (β' e : ℤ) - β e) ∧
        y = laurent v Λ (fun a => φ (m a)) β β' :=
  ⟨fun ⟨m, h0, h1, hm, β, β', hα, hy⟩ => ⟨m, ⟨h0, hm⟩, h1, β, β', hα, hy⟩,
    fun ⟨m, hm, h1, β, β', hα, hy⟩ => ⟨m, hm.zero, h1, hm.mul, β, β', hα, hy⟩⟩

/-- The images of the monomials of a frame are not zero when those of the family are not. -/
theorem frame_ne_zero {m : (E → ℕ) → A} (hm : IsFrame v Λ m)
    (h1 : ∀ e, m (Pi.single e 1) = x e) (hx : ∀ e, φ (x e) ≠ 0) (a : E → ℕ) : φ (m a) ≠ 0 :=
  (hm.map φ).ne_zero (fun e => by rw [h1]; exact hx e) a

/-- **The Laurent monomial does not depend on the decomposition** `α = β' - β`, nor on the
family of monomials: for a skew-symmetric matrix and a family whose images are not zero, an
exponent has at most one Laurent monomial. -/
theorem isLaurentMonomial_unique (hΛ : ∀ i j, Λ i j = -Λ j i) (hx : ∀ e, φ (x e) ≠ 0)
    (h : IsLaurentMonomial v Λ φ x α y) (h' : IsLaurentMonomial v Λ φ x α y') : y = y' := by
  obtain ⟨m, hm, h1, β, β', hα, rfl⟩ := isLaurentMonomial_iff_isFrame.1 h
  obtain ⟨m', hm', h1', γ, γ', hα', rfl⟩ := isLaurentMonomial_iff_isFrame.1 h'
  have e : m = m' := hm.ext hm' fun e => by rw [h1, h1']
  subst e
  exact (hm.map φ).laurent_eq_of_sub_eq hΛ (frame_ne_zero hm h1 hx) fun e => by
    rw [← hα, ← hα']

/-- **The multiplication rule, first half**: `[x^α] [x^α'] = v ^ Λ(α, α') [x^(α + α')]` for all
integer exponents.  The product of two Laurent monomials, divided by `v ^ Λ(α, α')`, is a
Laurent monomial of the sum of the exponents. -/
theorem isLaurentMonomial_mul (hΛ : ∀ i j, Λ i j = -Λ j i) (hx : ∀ e, φ (x e) ≠ 0)
    (h : IsLaurentMonomial v Λ φ x α y) (h' : IsLaurentMonomial v Λ φ x α' y') :
    IsLaurentMonomial v Λ φ x (α + α') ((v ^ (-(α ⬝ᵥ Λ *ᵥ α'))) • (y * y')) := by
  obtain ⟨m, hm, h1, β, β', hα, rfl⟩ := isLaurentMonomial_iff_isFrame.1 h
  obtain ⟨m', hm', h1', γ, γ', hα', rfl⟩ := isLaurentMonomial_iff_isFrame.1 h'
  have e : m = m' := hm.ext hm' fun e => by rw [h1, h1']
  subst e
  have e1 : α = up β' - up β := funext hα
  have e2 : α' = up γ' - up γ := funext hα'
  refine isLaurentMonomial_iff_isFrame.2 ⟨m, hm, h1, β + γ, β' + γ', fun e => ?_, ?_⟩
  · rw [Pi.add_apply, hα, hα']
    simp only [Pi.add_apply]
    push_cast
    ring
  · rw [(hm.map φ).laurent_mul_laurent hΛ (frame_ne_zero hm h1 hx), smul_smul, ← zpow_add,
      ← e1, ← e2, TorusModel.form_apply, neg_add_cancel, zpow_zero, one_smul]

/-- **The multiplication rule for all integer exponents**:
`[x^α] [x^α'] = v ^ Λ(α, α') • [x^(α + α')]`, where `v ^ Λ` is `q ^ (Λ / 2)`. -/
theorem isLaurentMonomial_mul_eq (hΛ : ∀ i j, Λ i j = -Λ j i) (hx : ∀ e, φ (x e) ≠ 0)
    (h : IsLaurentMonomial v Λ φ x α y) (h' : IsLaurentMonomial v Λ φ x α' y')
    (h'' : IsLaurentMonomial v Λ φ x (α + α') y'') :
    y * y' = (v ^ (α ⬝ᵥ Λ *ᵥ α')) • y'' := by
  rw [isLaurentMonomial_unique hΛ hx h'' (isLaurentMonomial_mul hΛ hx h h'), smul_smul,
    ← zpow_add, add_neg_cancel, zpow_zero, one_smul]

/-- **Laurent monomials commute up to a power of `q = v ^ 2`**:
`[x^α] [x^α'] = q ^ Λ(α, α') • [x^α'] [x^α]` for all integer exponents. -/
theorem isLaurentMonomial_mul_comm (hΛ : ∀ i j, Λ i j = -Λ j i) (hx : ∀ e, φ (x e) ≠ 0)
    (h : IsLaurentMonomial v Λ φ x α y) (h' : IsLaurentMonomial v Λ φ x α' y') :
    y * y' = ((v ^ 2) ^ (α ⬝ᵥ Λ *ᵥ α')) • (y' * y) := by
  have h1 := isLaurentMonomial_mul hΛ hx h h'
  have h2 := isLaurentMonomial_mul hΛ hx h' h
  rw [add_comm α' α] at h2
  have h3 := isLaurentMonomial_unique hΛ hx h1 h2
  have h4 : α' ⬝ᵥ Λ *ᵥ α = -(α ⬝ᵥ Λ *ᵥ α') := form_skew hΛ α' α
  rw [h4, neg_neg] at h3
  have h5 : y * y' = (v ^ (α ⬝ᵥ Λ *ᵥ α')) • (v ^ (α ⬝ᵥ Λ *ᵥ α')) • (y' * y) := by
    rw [← h3, smul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul]
  rw [h5, smul_smul, ← zpow_add, ← zpow_natCast v 2, ← zpow_mul]
  congr 2
  push_cast
  ring

/-- A Laurent monomial in a family whose images are not zero is not zero. -/
theorem isLaurentMonomial_ne_zero (hx : ∀ e, φ (x e) ≠ 0) (h : IsLaurentMonomial v Λ φ x α y) :
    y ≠ 0 := by
  obtain ⟨m, hm, h1, β, β', hα, rfl⟩ := isLaurentMonomial_iff_isFrame.1 h
  exact laurent_ne_zero (frame_ne_zero hm h1 hx β) (frame_ne_zero hm h1 hx β')

/-- **The Laurent monomial of the opposite exponent is the inverse**: `[x^(-α)] = [x^α]⁻¹`. -/
theorem isLaurentMonomial_neg (hΛ : ∀ i j, Λ i j = -Λ j i) (h : IsLaurentMonomial v Λ φ x α y) :
    IsLaurentMonomial v Λ φ x (-α) y⁻¹ := by
  obtain ⟨m, hm, h1, β, β', hα, rfl⟩ := isLaurentMonomial_iff_isFrame.1 h
  refine isLaurentMonomial_iff_isFrame.2 ⟨m, hm, h1, β', β, fun e => ?_, ?_⟩
  · rw [Pi.neg_apply, hα, neg_sub]
  · rw [laurent, laurent, inv_units_smul, mul_inv_rev, inv_inv, ← zpow_neg,
      form_skew hΛ (up β') (up β)]

section Frame

variable {m : (E → ℕ) → A}

/-- **For an exponent in `ℕ^E` the Laurent monomial is the monomial**: `[x^β]`, of the
decomposition `β = β - 0`. -/
theorem isLaurentMonomial_natCast (h0 : m 0 = 1) (h1 : ∀ e, m (Pi.single e 1) = x e)
    (hm : ∀ a b : E → ℕ, m a * m b =
      (v ^ ((fun e => (a e : ℤ)) ⬝ᵥ Λ *ᵥ fun e => (b e : ℤ))) • m (a + b)) (β : E → ℕ) :
    IsLaurentMonomial v Λ φ x (fun e => (β e : ℤ)) (φ (m β)) :=
  isLaurentMonomial_iff_isFrame.2 ⟨m, ⟨h0, hm⟩, h1, 0, β, fun e => by simp,
    (IsFrame.laurent_zero_left ((⟨h0, hm⟩ : IsFrame v Λ m).map φ) β).symm⟩

/-- **For the opposite of an exponent in `ℕ^E` the Laurent monomial is the inverse of the
monomial**: `[x^(-β)] = [x^β]⁻¹`, of the decomposition `-β = 0 - β`. -/
theorem isLaurentMonomial_neg_natCast (h0 : m 0 = 1) (h1 : ∀ e, m (Pi.single e 1) = x e)
    (hm : ∀ a b : E → ℕ, m a * m b =
      (v ^ ((fun e => (a e : ℤ)) ⬝ᵥ Λ *ᵥ fun e => (b e : ℤ))) • m (a + b)) (β : E → ℕ) :
    IsLaurentMonomial v Λ φ x (fun e => -(β e : ℤ)) (φ (m β))⁻¹ :=
  isLaurentMonomial_iff_isFrame.2 ⟨m, ⟨h0, hm⟩, h1, β, 0, fun e => by simp,
    (IsFrame.laurent_zero_right ((⟨h0, hm⟩ : IsFrame v Λ m).map φ) β).symm⟩

/-- The Laurent monomial of the exponent `0` is `1`. -/
theorem isLaurentMonomial_zero (h0 : m 0 = 1) (h1 : ∀ e, m (Pi.single e 1) = x e)
    (hm : ∀ a b : E → ℕ, m a * m b =
      (v ^ ((fun e => (a e : ℤ)) ⬝ᵥ Λ *ᵥ fun e => (b e : ℤ))) • m (a + b)) :
    IsLaurentMonomial v Λ φ x 0 1 := by
  have h := isLaurentMonomial_natCast (φ := φ) h0 h1 hm 0
  rw [h0, map_one] at h
  exact h

/-- **The Laurent monomial of a basis vector is the element of the family**:
`[x^(e_i)] = x i`. -/
theorem isLaurentMonomial_single (h0 : m 0 = 1) (h1 : ∀ e, m (Pi.single e 1) = x e)
    (hm : ∀ a b : E → ℕ, m a * m b =
      (v ^ ((fun e => (a e : ℤ)) ⬝ᵥ Λ *ᵥ fun e => (b e : ℤ))) • m (a + b)) (i : E) :
    IsLaurentMonomial v Λ φ x (Pi.single i 1) (φ (x i)) := by
  have h := isLaurentMonomial_natCast (φ := φ) h0 h1 hm (Pi.single i 1)
  rw [h1] at h
  have e : (fun e => ((Pi.single i 1 : E → ℕ) e : ℤ)) = Pi.single i 1 := by
    funext e
    rcases eq_or_ne e i with rfl | he
    · simp
    · simp [Pi.single_eq_of_ne he]
  rw [e] at h
  exact h

/-- **The Laurent monomial of the opposite of a basis vector is the inverse of the element of
the family**: `[x^(-e_i)] = (x i)⁻¹`. -/
theorem isLaurentMonomial_neg_single (h0 : m 0 = 1) (h1 : ∀ e, m (Pi.single e 1) = x e)
    (hm : ∀ a b : E → ℕ, m a * m b =
      (v ^ ((fun e => (a e : ℤ)) ⬝ᵥ Λ *ᵥ fun e => (b e : ℤ))) • m (a + b)) (i : E) :
    IsLaurentMonomial v Λ φ x (-Pi.single i 1) (φ (x i))⁻¹ := by
  have h := isLaurentMonomial_neg_natCast (φ := φ) h0 h1 hm (Pi.single i 1)
  rw [h1] at h
  have e : (fun e => -((Pi.single i 1 : E → ℕ) e : ℤ)) = -Pi.single i 1 := by
    funext e
    rcases eq_or_ne e i with rfl | he
    · simp
    · simp [Pi.single_eq_of_ne he]
  rw [e] at h
  exact h

/-- **The formula at a difference of two basis vectors**:
`[x^(e_j - e_i)] = v ^ Λ i j • (x i)⁻¹ * x j`, the scalar being `q ^ (Λ i j / 2)`. -/
theorem isLaurentMonomial_single_sub_single (h0 : m 0 = 1)
    (h1 : ∀ e, m (Pi.single e 1) = x e)
    (hm : ∀ a b : E → ℕ, m a * m b =
      (v ^ ((fun e => (a e : ℤ)) ⬝ᵥ Λ *ᵥ fun e => (b e : ℤ))) • m (a + b)) (i j : E) :
    IsLaurentMonomial v Λ φ x (Pi.single j 1 - Pi.single i 1)
      ((v ^ Λ i j) • ((φ (x i))⁻¹ * φ (x j))) := by
  refine isLaurentMonomial_iff_isFrame.2 ⟨m, ⟨h0, hm⟩, h1, Pi.single i 1, Pi.single j 1,
    fun e => ?_, ?_⟩
  · rw [Pi.sub_apply]
    rcases eq_or_ne e i with rfl | hi <;> rcases eq_or_ne e j with rfl | hj <;>
      simp [Pi.single_eq_of_ne, *]
  · rw [laurent, h1, h1, up_single, up_single, Nat.cast_one, TorusModel.form_single]

end Frame

/-- **A Laurent monomial lies in the localisation at the family**: the subalgebra of the
division ring generated by the image of the algebra and the inverses of the images of the
elements of the family. -/
theorem isLaurentMonomial_mem_adjoinInv (h : IsLaurentMonomial v Λ φ x α y) :
    y ∈ IsLocalizedAlgebra.adjoinInv φ (Set.range x) := by
  obtain ⟨m, hm, h1, β, β', hα, rfl⟩ := isLaurentMonomial_iff_isFrame.1 h
  have key : ∀ a, (φ (m a))⁻¹ ∈ IsLocalizedAlgebra.adjoinInv φ (Set.range x) := by
    intro a
    refine induction_on (P := fun a => (φ (m a))⁻¹ ∈
      IsLocalizedAlgebra.adjoinInv φ (Set.range x)) ?_ ?_ a
    · rw [hm.zero, map_one, inv_one]
      exact one_mem _
    · intro a e ih
      rw [hm.add, Units.smul_def, map_smul, ← Units.smul_def, inv_units_smul, map_mul,
        mul_inv_rev, h1, Units.smul_def]
      exact Subalgebra.smul_mem _ (mul_mem
        (MullerClusterSanity.AdjoinInv.inv_mem_adjoinInv φ (Set.range x)
          (Set.mem_range_self e)) ih) _
  rw [laurent, Units.smul_def]
  exact Subalgebra.smul_mem _ (mul_mem (key β)
    (MullerClusterSanity.AdjoinInv.apply_mem_adjoinInv φ _ _)) _

/-- A Laurent monomial computed from a frame in the division ring.  Let `φ` be injective and let
`μ` be a frame in `K` whose values on the basis vectors are the images of the family `x`, not
zero.  Then, for a skew-symmetric matrix and any decomposition `α = β' - β`, the exponent `α`
has exactly one Laurent monomial, the Laurent quotient of `μ` at `β`, `β'`. -/
theorem isLaurentMonomial_iff_of_isFrame (hΛ : ∀ i j, Λ i j = -Λ j i)
    (hφ : Function.Injective φ) {μ : (E → ℕ) → K} (hμ : IsFrame v Λ μ)
    (hx : ∀ e, μ (Pi.single e 1) = φ (x e)) (hne : ∀ e, φ (x e) ≠ 0) {β β' : E → ℕ}
    (hα : ∀ e, α e = (β' e : ℤ) - β e) :
    IsLaurentMonomial v Λ φ x α y ↔ y = laurent v Λ μ β β' := by
  obtain ⟨m, hm, h1, hφm⟩ := exists_isFrame_of_injective φ hφ hμ hx
  have h₀ : IsLaurentMonomial v Λ φ x α (laurent v Λ μ β β') :=
    isLaurentMonomial_iff_isFrame.2 ⟨m, hm, h1, β, β', hα, by
      rw [show (fun a => φ (m a)) = μ from funext hφm]⟩
  exact ⟨fun h => isLaurentMonomial_unique hΛ hne h h₀, fun h => h ▸ h₀⟩

omit [Fintype E] [DecidableEq E] in
/-- Every integer vector is a difference of two vectors of natural numbers. -/
theorem eq_toNat_sub_toNat (α : E → ℤ) (e : E) :
    α e = ((fun e => (α e).toNat) e : ℤ) - ((fun e => (-α e).toNat) e : ℤ) :=
  (Int.toNat_sub_toNat_neg (α e)).symm

/-- **A Laurent monomial forces the family to quasi-commute by the matrix.**  If some exponent
has a Laurent monomial in the family `x` for the matrix `Λ`, then
`x i * x j = v ^ (Λ i j - Λ j i) • (x j * x i)` for all `i` and `j`: for a skew-symmetric matrix
the exponent is `2 * Λ i j`, the power `q ^ (Λ i j)` of `q = v ^ 2`. -/
theorem mul_comm_of_isLaurentMonomial (h : IsLaurentMonomial v Λ φ x α y) (i j : E) :
    x i * x j = (v ^ (Λ i j - Λ j i)) • (x j * x i) := by
  obtain ⟨m, hm, h1, -⟩ := isLaurentMonomial_iff_isFrame.1 h
  have e1 := hm.mul (Pi.single i 1) (Pi.single j 1)
  have e2 := hm.mul (Pi.single j 1) (Pi.single i 1)
  rw [h1, h1, up_single, up_single, Nat.cast_one, TorusModel.form_single] at e1 e2
  rw [e1, e2, add_comm (Pi.single j 1 : E → ℕ), smul_smul, ← zpow_add]
  congr 2
  ring

end Algebra

/-! ### The quantum torus of a skew-symmetric matrix -/

section Model

variable {E : Type*} [Fintype E] [DecidableEq E] {k : Type*} [CommRing k] [IsDomain k]
  (v : kˣ) {Λ : Matrix E E ℤ}

/-- **A real example: the quantum torus.**  Let `Λ` be a skew-symmetric integer matrix and `x`
the family of the generators `e_i` of the quantum torus of `Λ` over a domain, inside its skew
field of fractions.  Every exponent `α` has exactly one Laurent monomial, the monomial `M^α` of
the quantum torus. -/
theorem isLaurentMonomial_quantumTorus_iff (hΛ : ∀ i j, Λ i j = -Λ j i) (α : E → ℤ)
    (y : QuantumTorus.FractionField k v (TorusModel.form Λ)) :
    IsLaurentMonomial v Λ (QuantumTorus.toFractionField v (TorusModel.form Λ))
        (fun e => QuantumTorus.e v (TorusModel.form Λ) (Pi.single e 1)) α y ↔
      y = TorusModel.monomial v Λ α := by
  rw [isLaurentMonomial_iff_of_isFrame hΛ QuantumTorus.toFractionField_injective
    (isFrame_monomial v Λ) (fun e => by rw [up_single, Nat.cast_one]; rfl)
    (fun e => monomial_ne_zero v Λ (Pi.single e 1)) (eq_toNat_sub_toNat α),
    laurent_monomial v hΛ]
  have e : up (fun e => (α e).toNat) - up (fun e => (-α e).toNat) = α :=
    funext fun e => (eq_toNat_sub_toNat α e).symm
  rw [e]

/-- In the quantum torus the Laurent monomial of the exponent `e_j - e_i` is
`v ^ Λ i j • (e_i)⁻¹ * e_j`, and it is the monomial `M^(e_j - e_i)`. -/
theorem monomial_single_sub_single (hΛ : ∀ i j, Λ i j = -Λ j i) (i j : E) :
    TorusModel.monomial v Λ (Pi.single j 1 - Pi.single i 1) =
      (v ^ Λ i j) • ((TorusModel.monomial v Λ (Pi.single i 1))⁻¹ *
        TorusModel.monomial v Λ (Pi.single j 1)) := by
  have h := (isFrame_e v Λ)
  exact ((isLaurentMonomial_quantumTorus_iff v hΛ _ _).1
    (isLaurentMonomial_single_sub_single h.zero
      (fun e => by rw [up_single, Nat.cast_one]) h.mul i j)).symm

end Model

/-! ### The toric frame of a quantum seed -/

section Seed

variable {E : Type*} [Fintype E] [DecidableEq E] {k : Type*} [CommRing k] {v : kˣ} {K : Type*}
  [DivisionRing K] [Algebra k K] {ex : Finset E}

/-- The monomials of a quantum seed at the vectors of natural numbers form a frame. -/
theorem isFrame_seed (Sd : Cluster.QuantumSeed v K ex) :
    IsFrame v Sd.Λ fun a : E → ℕ => Sd.M (up a) :=
  ⟨by rw [up_zero, Cluster.QuantumSeed.M_zero], fun a b => by
    rw [Sd.M_mul, up_add]
    rfl⟩

/-- The Laurent quotients of the monomials of a quantum seed are its monomials. -/
theorem laurent_seed (Sd : Cluster.QuantumSeed v K ex) (β β' : E → ℕ) :
    laurent v Sd.Λ (fun a : E → ℕ => Sd.M (up a)) β β' = Sd.M (up β' - up β) := by
  symm
  rw [eq_laurent_iff (Sd.M_ne_zero _), Sd.M_mul, add_sub_cancel]
  congr 2
  have h1 : TorusModel.form Sd.Λ (up β) (up β' - up β) =
      TorusModel.form Sd.Λ (up β) (up β') - TorusModel.form Sd.Λ (up β) (up β) := map_sub _ _ _
  rw [form_self Sd.Λ_skew, sub_zero] at h1
  exact h1

/-- **The toric frame of a quantum seed consists of Laurent monomials.**  The Laurent monomial
of exponent `α` in the cluster variables `M(e_i)` of a quantum seed, for its compatibility
matrix, is the value `M(α)` of its toric frame, and no other element. -/
theorem isLaurentMonomial_seed_iff (Sd : Cluster.QuantumSeed v K ex) (α : E → ℤ) (y : K) :
    IsLaurentMonomial v Sd.Λ (AlgHom.id k K) (fun e => Sd.M (Pi.single e 1)) α y ↔
      y = Sd.M α := by
  rw [isLaurentMonomial_iff_of_isFrame Sd.Λ_skew Function.injective_id (isFrame_seed Sd)
    (fun e => by rw [up_single, Nat.cast_one]; rfl) (fun e => Sd.M_ne_zero _)
    (eq_toNat_sub_toNat α), laurent_seed]
  have e : up (fun e => (α e).toNat) - up (fun e => (-α e).toNat) = α :=
    funext fun e => (eq_toNat_sub_toNat α e).symm
  rw [e]

end Seed

/-! ### Laurent cluster monomials of a triangulation -/

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
  {R : Type*} [CommRing R] {K : Type*} [DivisionRing K] [Algebra R K]
  {o : Manifold.Orientation (𝓡∂ 2) S} {v : Rˣ} {U : TopologicalSpace.Opens S}
  {T : Surface.IdealTriangulation U F E}
  {φ : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2) →ₐ[R] K} {α α' : E → ℤ} {y y' y'' : K}

/-- The clause that every edge has a class follows from the first one: `y` is the Laurent
cluster monomial of exponent `α` exactly when the triangulation is a triangulation of the marked
surface, the map makes `K` a skew field of fractions, and `y` is the Laurent monomial of
exponent `α` in every family of classes of the edges, for the orientation matrix. -/
theorem isLaurentClusterMonomial_iff :
    IsLaurentClusterMonomial o v T φ α y ↔
      IsTriangulation o T ∧ IsSkewFieldOfFractions φ.toRingHom ∧
        ∀ x : E → MullerSkein o ((U : Set S)ᶜ) R (v ^ 2), (∀ e, IsEdgeClass o v T e (x e)) →
          IsLaurentMonomial v T.orientationMatrix φ x α y :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2.1,
    MullerClusterSanity.exists_isEdgeClass_of_isTriangulation v h.1, h.2.2⟩⟩

/-- A Laurent cluster monomial is a Laurent monomial in some family of classes of the edges. -/
theorem exists_isLaurentMonomial_of_isLaurentClusterMonomial
    (h : IsLaurentClusterMonomial o v T φ α y) :
    ∃ x : E → MullerSkein o ((U : Set S)ᶜ) R (v ^ 2), (∀ e, IsEdgeClass o v T e (x e)) ∧
      IsLaurentMonomial v T.orientationMatrix φ x α y := by
  obtain ⟨-, -, hex, hall⟩ := h
  choose x hx using hex
  exact ⟨x, hx, hall x hx⟩

/-- **The Laurent cluster monomial is well defined**: when the classes of the edges are not zero
(Muller's Lemma 4.1), an exponent has at most one Laurent cluster monomial, whatever the
decomposition `α = β' - β` and the classes of the edges. -/
theorem isLaurentClusterMonomial_unique (h0 : ∀ e x, IsEdgeClass o v T e x → x ≠ 0)
    (h : IsLaurentClusterMonomial o v T φ α y) (h' : IsLaurentClusterMonomial o v T φ α y') :
    y = y' := by
  obtain ⟨x, hx, hy⟩ := exists_isLaurentMonomial_of_isLaurentClusterMonomial h
  exact isLaurentMonomial_unique (Surface.ExchangeMatrixSanity.orientationMatrix_skew T)
    (fun e hh => h0 e _ (hx e) (h.2.1.1 (hh.trans (map_zero φ).symm))) hy (h'.2.2.2 x hx)

/-- **The multiplication rule for all exponents in `ℤ^Δ`**:
`[Δ^α] [Δ^α'] = q ^ (Λ(α, α') / 2) [Δ^(α + α')]`, with `v = q ^ (1/2)`. -/
theorem isLaurentClusterMonomial_mul_eq (h0 : ∀ e x, IsEdgeClass o v T e x → x ≠ 0)
    (h : IsLaurentClusterMonomial o v T φ α y) (h' : IsLaurentClusterMonomial o v T φ α' y')
    (h'' : IsLaurentClusterMonomial o v T φ (α + α') y'') :
    y * y' = (v ^ (α ⬝ᵥ T.orientationMatrix *ᵥ α')) • y'' := by
  obtain ⟨x, hx, hy⟩ := exists_isLaurentMonomial_of_isLaurentClusterMonomial h
  exact isLaurentMonomial_mul_eq (Surface.ExchangeMatrixSanity.orientationMatrix_skew T)
    (fun e hh => h0 e _ (hx e) (h.2.1.1 (hh.trans (map_zero φ).symm))) hy (h'.2.2.2 x hx)
    (h''.2.2.2 x hx)

/-- **Laurent cluster monomials commute up to a power of `q`**:
`[Δ^α] [Δ^α'] = q ^ Λ(α, α') [Δ^α'] [Δ^α]`, with `q = v ^ 2`. -/
theorem isLaurentClusterMonomial_mul_comm (h0 : ∀ e x, IsEdgeClass o v T e x → x ≠ 0)
    (h : IsLaurentClusterMonomial o v T φ α y) (h' : IsLaurentClusterMonomial o v T φ α' y') :
    y * y' = ((v ^ 2) ^ (α ⬝ᵥ T.orientationMatrix *ᵥ α')) • (y' * y) := by
  obtain ⟨x, hx, hy⟩ := exists_isLaurentMonomial_of_isLaurentClusterMonomial h
  exact isLaurentMonomial_mul_comm (Surface.ExchangeMatrixSanity.orientationMatrix_skew T)
    (fun e hh => h0 e _ (hx e) (h.2.1.1 (hh.trans (map_zero φ).symm))) hy (h'.2.2.2 x hx)

/-- The product of two Laurent cluster monomials, divided by `v ^ Λ(α, α')`, is the Laurent
cluster monomial of the sum of the exponents. -/
theorem isLaurentClusterMonomial_mul (h0 : ∀ e x, IsEdgeClass o v T e x → x ≠ 0)
    (h : IsLaurentClusterMonomial o v T φ α y) (h' : IsLaurentClusterMonomial o v T φ α' y') :
    IsLaurentClusterMonomial o v T φ (α + α')
      ((v ^ (-(α ⬝ᵥ T.orientationMatrix *ᵥ α'))) • (y * y')) :=
  ⟨h.1, h.2.1, h.2.2.1, fun x hx =>
    isLaurentMonomial_mul (Surface.ExchangeMatrixSanity.orientationMatrix_skew T)
      (fun e hh => h0 e _ (hx e) (h.2.1.1 (hh.trans (map_zero φ).symm))) (h.2.2.2 x hx)
      (h'.2.2.2 x hx)⟩

/-- **The Laurent cluster monomial of the opposite exponent is the inverse**:
`[Δ^(-α)] = [Δ^α]⁻¹`. -/
theorem isLaurentClusterMonomial_neg (h : IsLaurentClusterMonomial o v T φ α y) :
    IsLaurentClusterMonomial o v T φ (-α) y⁻¹ :=
  ⟨h.1, h.2.1, h.2.2.1, fun x hx =>
    isLaurentMonomial_neg (Surface.ExchangeMatrixSanity.orientationMatrix_skew T)
      (h.2.2.2 x hx)⟩

/-- **The Laurent cluster monomial of a basis vector is the class of the edge**:
`[Δ^(e_i)] = [x_i]`, when the classes of the edges are not zero. -/
theorem eq_of_isLaurentClusterMonomial_single (h0 : ∀ e x, IsEdgeClass o v T e x → x ≠ 0)
    {i : E} (h : IsLaurentClusterMonomial o v T φ (Pi.single i 1) y)
    {z : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2)} (hz : IsEdgeClass o v T i z) : y = φ z := by
  obtain ⟨x, hx, -⟩ := exists_isLaurentMonomial_of_isLaurentClusterMonomial h
  have hx' : ∀ e, IsEdgeClass o v T e (Function.update x i z e) := fun e => by
    rcases eq_or_ne e i with rfl | he
    · rw [Function.update_self]
      exact hz
    · rw [Function.update_of_ne he]
      exact hx e
  have hy := h.2.2.2 _ hx'
  obtain ⟨m, h00, h1, hm, -⟩ := id hy
  have h2 := isLaurentMonomial_single (φ := φ) h00 h1 hm i
  rw [Function.update_self] at h2
  exact isLaurentMonomial_unique (Surface.ExchangeMatrixSanity.orientationMatrix_skew T)
    (fun e hh => h0 e _ (hx' e) (h.2.1.1 (hh.trans (map_zero φ).symm))) hy h2

/-- **A Laurent cluster monomial lies in the localisation at the monomials**: the subalgebra of
the skew field generated by the image of the skein algebra and the inverses of the classes of
the edges of the triangulation. -/
theorem isLaurentClusterMonomial_mem_adjoinInv (h : IsLaurentClusterMonomial o v T φ α y) :
    y ∈ IsLocalizedAlgebra.adjoinInv φ {x | ∃ e, IsEdgeClass o v T e x} := by
  obtain ⟨x, hx, hy⟩ := exists_isLaurentMonomial_of_isLaurentClusterMonomial h
  exact MullerClusterSanity.AdjoinInv.adjoinInv_mono φ
    (show Set.range x ⊆ {x | ∃ e, IsEdgeClass o v T e x} from
      Set.range_subset_iff.2 fun e => ⟨e, hx e⟩) (isLaurentMonomial_mem_adjoinInv hy)

/-- **The toric frame of the seed of a triangulation consists of the Laurent cluster
monomials** (Muller, Section 7: `M^Δ(α) = [Δ^α]`).  If the triangulation has the seed `Sd` in the
skew field of fractions, the Laurent cluster monomial of exponent `α` is the value `Sd.M α` of
the toric frame, and no other element. -/
theorem isLaurentClusterMonomial_iff_of_isTriangulationSeed {ex : Finset E}
    {Sd : Cluster.QuantumSeed v K ex} (h : IsTriangulationSeed o v T φ Sd) :
    IsLaurentClusterMonomial o v T φ α y ↔ y = Sd.M α := by
  have key : ∀ x : E → MullerSkein o ((U : Set S)ᶜ) R (v ^ 2),
      (∀ e, IsEdgeClass o v T e (x e)) →
      (IsLaurentMonomial v T.orientationMatrix φ x α y ↔ y = Sd.M α) := by
    intro x hx
    have hs := h.2.2.2 x hx
    have hΛ : Sd.Λ = T.orientationMatrix := hs.2.2.1
    rw [← hΛ, isLaurentMonomial_iff_of_isFrame Sd.Λ_skew h.2.1.1 (isFrame_seed Sd)
      (fun e => by rw [up_single, Nat.cast_one]; exact hs.2.2.2 e)
      (fun e hh => Sd.M_ne_zero (Pi.single e 1) ((hs.2.2.2 e).trans hh))
      (eq_toNat_sub_toNat α),
      laurent_seed]
    have e : up (fun e => (α e).toNat) - up (fun e => (-α e).toNat) = α :=
      funext fun e => (eq_toNat_sub_toNat α e).symm
    rw [e]
  constructor
  · intro hy
    obtain ⟨x, hx, hy'⟩ := exists_isLaurentMonomial_of_isLaurentClusterMonomial hy
    exact (key x hx).1 hy'
  · intro hy
    exact ⟨h.1, h.2.1, h.2.2.1, fun x hx => (key x hx).2 hy⟩

/-- **The Laurent cluster monomials in a quantum torus** (Muller, Theorem 6.14: the
localisation is the quantum torus of the orientation matrix, and `[Δ^α]` goes to `M^α`).  Let
`ψ` make the skew field of fractions of the quantum torus of the orientation matrix a skew field
of fractions of the skein algebra, every class of an edge going to the generator of that edge.
Then the Laurent cluster monomial of exponent `α` is the monomial `M^α` of the quantum torus,
and no other element. -/
theorem isLaurentClusterMonomial_torus_iff [IsDomain R] (hT : IsTriangulation o T)
    {Λ : Matrix E E ℤ} (hΛ : Λ = T.orientationMatrix)
    (ψ : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2) →ₐ[R]
      Skein.QuantumTorus.FractionField R v (Cluster.TorusModel.form Λ))
    (hψ : IsSkewFieldOfFractions ψ.toRingHom)
    (hgen : ∀ e x, IsEdgeClass o v T e x →
      ψ x = Cluster.TorusModel.monomial v Λ (Pi.single e 1))
    (α : E → ℤ) (y : Skein.QuantumTorus.FractionField R v (Cluster.TorusModel.form Λ)) :
    IsLaurentClusterMonomial o v T ψ α y ↔ y = Cluster.TorusModel.monomial v Λ α := by
  subst hΛ
  have hsk := Surface.ExchangeMatrixSanity.orientationMatrix_skew T
  have key : ∀ x : E → MullerSkein o ((U : Set S)ᶜ) R (v ^ 2),
      (∀ e, IsEdgeClass o v T e (x e)) →
      (IsLaurentMonomial v T.orientationMatrix ψ x α y ↔
        y = Cluster.TorusModel.monomial v T.orientationMatrix α) := by
    intro x hx
    rw [isLaurentMonomial_iff_of_isFrame hsk hψ.1 (isFrame_monomial v T.orientationMatrix)
      (fun e => by rw [up_single, Nat.cast_one]; exact (hgen e _ (hx e)).symm)
      (fun e => by rw [hgen e _ (hx e)]; exact monomial_ne_zero v _ _) (eq_toNat_sub_toNat α),
      laurent_monomial v hsk]
    have e : up (fun e => (α e).toNat) - up (fun e => (-α e).toNat) = α :=
      funext fun e => (eq_toNat_sub_toNat α e).symm
    rw [e]
  constructor
  · intro hy
    obtain ⟨x, hx, hy'⟩ := exists_isLaurentMonomial_of_isLaurentClusterMonomial hy
    exact (key x hx).1 hy'
  · intro hy
    exact ⟨hT, hψ, MullerClusterSanity.exists_isEdgeClass_of_isTriangulation v hT,
      fun x hx => (key x hx).2 hy⟩

/-- The Laurent cluster monomials are tied to the orientation of the surface: a triangulation
of a marked surface has no Laurent cluster monomial as a triangulation of the surface with the
reversed orientation, for which its orientation matrix has the wrong sign. -/
theorem not_isLaurentClusterMonomial_neg (hT : IsTriangulation o T) {K' : Type*}
    [DivisionRing K'] [Algebra R K']
    (φ' : MullerSkein (-o) ((U : Set S)ᶜ) R (v ^ 2) →ₐ[R] K') (α : E → ℤ) (y : K') :
    ¬ IsLaurentClusterMonomial (-o) v T φ' α y :=
  fun h => MullerClusterSanity.not_isTriangulation_neg hT h.1

end Surface

/-! ### The disc with three marked points -/

section Disc

open Manifold Surface.MarkedDisc Skein.MarkedDisc

variable {R : Type*} [CommRing R] {K : Type*} [DivisionRing K] [Algebra R K] (v : Rˣ)
  (φ : MullerSkein (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2) →ₐ[R] K)

/-- **The Laurent cluster monomials of the triangulated disc**, with no hypothesis on the
classes of the edges.  The disc with three marked points, cut into one triangle, is a
triangulated marked surface, and each of its three edges has only one class, the class of its
chord.  So `y` is the Laurent cluster monomial of exponent `α` exactly when the map makes `K` a
skew field of fractions of the skein algebra and `y` is the Laurent monomial of exponent `α` in
the classes of the three chords, for the orientation matrix of the triangle. -/
theorem isLaurentClusterMonomial_disc_iff (α : Fin 3 → ℤ) (y : K) :
    IsLaurentClusterMonomial (ClosedBall.orientation 2) v triangulation φ α y ↔
      IsSkewFieldOfFractions φ.toRingHom ∧
        IsLaurentMonomial v triangulation.orientationMatrix φ
          (fun k => mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2)
            (arcTangleOpens k)) α y := by
  refine ⟨fun h => ⟨h.2.1, h.2.2.2 _ fun k => MullerSkeinSanity.isEdgeClass_arc v k⟩,
    fun h => ⟨MullerClusterSanity.isTriangulation_disc, h.1,
      fun k => ⟨_, MullerSkeinSanity.isEdgeClass_arc v k⟩, fun x hx => ?_⟩⟩
  have hx' : x = fun k => mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R
      (v ^ 2) (arcTangleOpens k) :=
    funext fun k => (MullerSkeinSanity.isEdgeClass_disc_iff v k (x k)).1 (hx k)
  rw [hx']
  exact h.2

/-- **The Laurent cluster monomial of a chord of the disc is its class**: when the classes of
the three chords are not zero, the Laurent cluster monomial of the basis vector of the edge `k`
is the image of the class of the chord `k`. -/
theorem eq_of_isLaurentClusterMonomial_disc_single
    (h0 : ∀ k, mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2)
      (arcTangleOpens k) ≠ 0) (k : Fin 3) {y : K}
    (h : IsLaurentClusterMonomial (ClosedBall.orientation 2) v triangulation φ
      (Pi.single k 1) y) :
    y = φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2)
      (arcTangleOpens k)) :=
  eq_of_isLaurentClusterMonomial_single
    (fun e x hx => (MullerSkeinSanity.isEdgeClass_disc_iff v e x).1 hx ▸ h0 e) h
    (MullerSkeinSanity.isEdgeClass_arc v k)

/-- **The formula on the disc, with its sign.**  The chords `0` and `1` meet at the marked point
`1`, and the entry of the orientation matrix at `1, 0` is `1`.  So, when the classes of the
three chords are not zero, the Laurent cluster monomial of exponent `e_0 - e_1` is
`v • [x_1]⁻¹ [x_0]`, with `v = q ^ (1/2)`; by the skein relation `[x_0] [x_1] = q⁻¹ [x_1] [x_0]`
of the disc it is also `v⁻¹ • [x_0] [x_1]⁻¹`: the normalisation is symmetric. -/
theorem eq_of_isLaurentClusterMonomial_disc_single_sub_single
    (h0 : ∀ k, mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2)
      (arcTangleOpens k) ≠ 0) {y : K}
    (h : IsLaurentClusterMonomial (ClosedBall.orientation 2) v triangulation φ
      (Pi.single 0 1 - Pi.single 1 1) y) :
    y = v • ((φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2)
          (arcTangleOpens 1)))⁻¹ *
        φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2)
          (arcTangleOpens 0))) ∧
      y = v⁻¹ • (φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2)
          (arcTangleOpens 0)) *
        (φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2)
          (arcTangleOpens 1)))⁻¹) := by
  obtain ⟨hφ, hy⟩ := (isLaurentClusterMonomial_disc_iff v φ _ _).1 h
  have hne : ∀ k, φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2)
      (arcTangleOpens k)) ≠ 0 := fun k hh => h0 k (hφ.1 (hh.trans (map_zero φ).symm))
  obtain ⟨m, h00, h1, hm, -⟩ := id hy
  have h2 := isLaurentMonomial_single_sub_single (φ := φ) h00 h1 hm 1 0
  have hΛ : triangulation.orientationMatrix 1 0 = 1 :=
    congrFun (congrFun Surface.ExchangeMatrixSanity.tri_orientationMatrix 1) 0
  rw [hΛ, zpow_one] at h2
  have e1 := isLaurentMonomial_unique
    (Surface.ExchangeMatrixSanity.orientationMatrix_skew triangulation) hne hy h2
  refine ⟨e1, e1.trans ?_⟩
  have hrel := congrArg φ (MullerClusterSanity.arc_zero_mul_arc_one_disc (R := R) v)
  rw [map_mul, Units.smul_def, map_smul, map_mul, ← Units.smul_def] at hrel
  generalize φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2)
    (arcTangleOpens 0)) = a at hrel hne ⊢
  have hb := hne 1
  generalize φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2)
    (arcTangleOpens 1)) = b at hrel hb ⊢
  have e2 : b⁻¹ * a = (v ^ (-2 : ℤ)) • (a * b⁻¹) := by
    rw [eq_comm, ← mul_inv_cancel_right₀ hb (b⁻¹ * a), mul_assoc b⁻¹, hrel, mul_smul_comm,
      smul_mul_assoc, inv_mul_cancel_left₀ hb]
  rw [e2, smul_smul]
  congr 1
  rw [zpow_neg, zpow_ofNat, pow_two, mul_inv_rev, mul_inv_cancel_left]

end Disc

/-! ### The sign of the matrix on the disc -/

section DiscSign

open Manifold Surface.MarkedDisc Skein.MarkedDisc

variable {R : Type*} [CommRing R] {K : Type*} [DivisionRing K] [Algebra R K] (v : Rˣ)
  (φ : MullerSkein (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2) →ₐ[R] K)

/-- **The sign of the orientation matrix against the product of the skein algebra.**  On the
disc with three marked points the classes of the chords `0` and `1` satisfy
`[x_0] [x_1] = q⁻¹ [x_1] [x_0]`, with no hypothesis, and a Laurent monomial for the transposed
orientation matrix would force `[x_0] [x_1] = q [x_1] [x_0]`.  So, when the images of these two
classes are not zero and `v ^ 4` does not act on `K` as `1`, no exponent has a Laurent monomial
in the classes of the chords for the transposed matrix. -/
theorem not_isLaurentMonomial_disc_transpose
    (h0 : ∀ k, φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2)
      (arcTangleOpens k)) ≠ 0)
    (hv : (v ^ 4 : Rˣ) • (1 : K) ≠ 1) (α : Fin 3 → ℤ) (y : K) :
    ¬ IsLaurentMonomial v triangulation.orientationMatrixᵀ φ
      (fun k => mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2)
        (arcTangleOpens k)) α y := by
  intro h
  have e := mul_comm_of_isLaurentMonomial h 0 1
  have h01 : triangulation.orientationMatrix 0 1 = -1 :=
    congrFun (congrFun Surface.ExchangeMatrixSanity.tri_orientationMatrix 0) 1
  have h10 : triangulation.orientationMatrix 1 0 = 1 :=
    congrFun (congrFun Surface.ExchangeMatrixSanity.tri_orientationMatrix 1) 0
  rw [Matrix.transpose_apply, Matrix.transpose_apply, h01, h10,
    MullerClusterSanity.arc_zero_mul_arc_one_disc (R := R) v] at e
  have e' := congrArg φ e
  rw [Units.smul_def, Units.smul_def, map_smul, map_smul, map_mul, ← Units.smul_def,
    ← Units.smul_def] at e'
  have hne := mul_ne_zero (h0 1) (h0 0)
  generalize φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2)
    (arcTangleOpens 1)) * φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R
    (v ^ 2) (arcTangleOpens 0)) = c at e' hne
  apply hv
  have e2 : (v ^ 4 : Rˣ) • c = c := by
    have := congrArg (fun z => (v ^ (2 : ℤ) : Rˣ) • z) e'
    simp only [smul_smul, ← zpow_add] at this
    norm_num at this
    rw [← zpow_natCast v 4]
    exact this.symm
  have e3 : ((v ^ 4 : Rˣ) • (1 : K)) * c = 1 * c := by
    rw [smul_mul_assoc, one_mul]
    exact e2
  exact mul_right_cancel₀ hne e3

end DiscSign

/-! ### The disc over the Laurent polynomials -/

section DiscLaurent

open Manifold Surface.MarkedDisc Skein.MarkedDisc MullerSkeinSanity
open scoped LaurentPolynomial

variable {K : Type*} [DivisionRing K] [Algebra ℤ[T;T⁻¹] K] (u : ℤ[T;T⁻¹]ˣ)
  (φ : MullerSkein (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (u ^ 2)
    →ₐ[ℤ[T;T⁻¹]] K)

omit φ in
/-- Over Muller's ring of coefficients `ℤ[T;T⁻¹]`, with `v = T`, the classes of the three chords
of the disc are not zero. -/
theorem arc_ne_zero_laurent (hu : (u : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) (k : Fin 3) :
    mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (u ^ 2)
      (arcTangleOpens k) ≠ 0 := by
  obtain rfl : u = ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), T_mul_inv, T_inv_mul⟩ :=
    Units.ext hu
  exact ne_zero_of_isEdgeClass_disc_laurent k (isEdgeClass_arc_laurent k)

/-- Over Muller's ring of coefficients `ℤ[T;T⁻¹]`, with `v = T`, an injective map to a division
ring sends the classes of the three chords of the disc to elements that are not zero. -/
theorem map_arc_ne_zero_laurent (hu : (u : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hφ : Function.Injective φ) (k : Fin 3) :
    φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (u ^ 2)
      (arcTangleOpens k)) ≠ 0 :=
  fun h => arc_ne_zero_laurent u hu k (hφ (h.trans (map_zero φ).symm))

/-- Over Muller's ring of coefficients `ℤ[T;T⁻¹]`, with `v = T`, the element `T ^ 4` does not
act as `1` on a division ring that contains the skein algebra of the disc: change the
coefficients to the integers modulo `13` with `T ↦ 2`, where the class of a chord has a
functional with value `1` and `2 ^ 4 = 3`. -/
theorem zpow_four_smul_one_ne_laurent (hu : (u : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hφ : Function.Injective φ) : (u ^ 4 : ℤ[T;T⁻¹]ˣ) • (1 : K) ≠ 1 := by
  obtain rfl : u = ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), T_mul_inv, T_inv_mul⟩ :=
    Units.ext hu
  intro h
  have h1 : φ (((⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), T_mul_inv, T_inv_mul⟩ :
      ℤ[T;T⁻¹]ˣ) ^ 4 : ℤ[T;T⁻¹]ˣ) •
      mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹]
        ((⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), T_mul_inv, T_inv_mul⟩ :
          ℤ[T;T⁻¹]ˣ) ^ 2) (arcTangleOpens 0)) =
      φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹]
        ((⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), T_mul_inv, T_inv_mul⟩ :
          ℤ[T;T⁻¹]ˣ) ^ 2) (arcTangleOpens 0)) := by
    rw [Units.smul_def, map_smul, ← Units.smul_def, ← one_mul (φ _), ← smul_mul_assoc, h]
  have h2 := hφ h1
  have h3 := congrArg (fun z => simpleEndsFunctional (ClosedBall.orientation 2)
      ((opens : Set (ClosedBall 2))ᶜ)
      (q := (⟨2, 7, by decide, by decide⟩ : (ZMod 13)ˣ) ^ 2) (by decide)
      (baseChange (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ)
        (LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 13))
          (⟨2, 7, by decide, by decide⟩ : (ZMod 13)ˣ)) laurent_eval_q z)) h2
  simp only [Units.smul_def, map_smulₛₗ,
    simpleEndsFunctional_baseChange_of_isEdgeClass_disc_laurent 0 (isEdgeClass_arc_laurent 0)]
    at h3
  rw [Units.val_pow_eq_pow_val, map_pow, LaurentPolynomial.eval₂_T] at h3
  revert h3
  decide

/-- **The sign of the orientation matrix, with nothing assumed.**  Over Muller's ring of
coefficients `ℤ[T;T⁻¹]`, with `v = T` and `q = T ^ 2`, let `K` be a skew field of fractions of
the skein algebra of the disc with three marked points.  For the transposed orientation matrix
no exponent has a Laurent monomial in the classes of the three chords: the sign of the matrix in
the multiplication rule of the cluster monomials is the sign for which the classes of the chords
of this disc can satisfy it. -/
theorem not_isLaurentMonomial_disc_transpose_laurent
    (hu : (u : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) (hφ : IsSkewFieldOfFractions φ.toRingHom)
    (α : Fin 3 → ℤ) (y : K) :
    ¬ IsLaurentMonomial u triangulation.orientationMatrixᵀ φ
      (fun k => mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (u ^ 2)
        (arcTangleOpens k)) α y :=
  not_isLaurentMonomial_disc_transpose u φ (map_arc_ne_zero_laurent u φ hu hφ.1)
    (zpow_four_smul_one_ne_laurent u φ hu hφ.1) α y

/-- **The Laurent cluster monomial of a chord of the disc, with nothing assumed**: over Muller's
ring of coefficients `ℤ[T;T⁻¹]`, with `v = T`, the Laurent cluster monomial of the basis vector
of the edge `k` of the triangulated disc is the image of the class of the chord `k`. -/
theorem eq_of_isLaurentClusterMonomial_disc_single_laurent
    (hu : (u : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) (k : Fin 3) {y : K}
    (h : IsLaurentClusterMonomial (ClosedBall.orientation 2) u triangulation φ
      (Pi.single k 1) y) :
    y = φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (u ^ 2)
      (arcTangleOpens k)) :=
  eq_of_isLaurentClusterMonomial_disc_single u φ
    (arc_ne_zero_laurent u hu) k h

/-- **The formula on the disc with its sign, with nothing assumed**: over Muller's ring of
coefficients `ℤ[T;T⁻¹]`, with `v = T` and `q = T ^ 2`, the Laurent cluster monomial of exponent
`e_0 - e_1` of the triangulated disc is `T • [x_1]⁻¹ [x_0] = T⁻¹ • [x_0] [x_1]⁻¹`. -/
theorem eq_of_isLaurentClusterMonomial_disc_single_sub_single_laurent
    (hu : (u : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) {y : K}
    (h : IsLaurentClusterMonomial (ClosedBall.orientation 2) u triangulation φ
      (Pi.single 0 1 - Pi.single 1 1) y) :
    y = u • ((φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (u ^ 2)
          (arcTangleOpens 1)))⁻¹ *
        φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (u ^ 2)
          (arcTangleOpens 0))) ∧
      y = u⁻¹ • (φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹]
          (u ^ 2) (arcTangleOpens 0)) *
        (φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (u ^ 2)
          (arcTangleOpens 1)))⁻¹) :=
  eq_of_isLaurentClusterMonomial_disc_single_sub_single u φ
    (arc_ne_zero_laurent u hu) h

end DiscLaurent

/-! ### Surfaces without Laurent cluster monomials -/

section HalfPlane

open Skein.MarkedHalfPlane

variable {R : Type*} [CommRing R] {K : Type*} [DivisionRing K] [Algebra R K] (v : Rˣ)
  (o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2))
  (φ : MullerSkein o ((opens : Set (EuclideanHalfSpace 2))ᶜ) R (v ^ 2) →ₐ[R] K)

/-- A non-example: the triangle that fills the marked half-plane has no Laurent cluster
monomial.  Two of its edges run to infinity and are no arcs between marked points, so it is no
triangulation of a marked surface. -/
theorem not_isLaurentClusterMonomial_halfPlane (α : Fin 3 → ℤ) (y : K) :
    ¬ IsLaurentClusterMonomial o v triangulation φ α y :=
  fun h => MullerClusterSanity.not_isTriangulation_halfPlane o h.1

end HalfPlane

section Empty

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [IsEmpty S] {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
  {k : Type*} [Field k] (o : Manifold.Orientation (𝓡∂ 2) S) (v : kˣ)
  {U : TopologicalSpace.Opens S} (T : Surface.IdealTriangulation U F E)

/-- A non-example: the empty surface.  Over a field its skein algebra is the field itself, which
is its own skew field of fractions, and the empty family of monomials has the Laurent quotient
`1`; but there is nothing to triangulate, and no element is a Laurent cluster monomial.  So the
condition that the marked surface is triangulated does not follow from the others. -/
theorem exists_isSkewFieldOfFractions_not_isLaurentClusterMonomial_of_isEmpty :
    ∃ φ : MullerSkein o ((U : Set S)ᶜ) k (v ^ 2) →ₐ[k] k,
      IsSkewFieldOfFractions φ.toRingHom ∧
        ∀ (α : E → ℤ) (y : k), ¬ IsLaurentClusterMonomial o v T φ α y := by
  obtain ⟨φ, hφ⟩ := exists_isSkewFieldOfFractions_of_isEmpty o ((U : Set S)ᶜ) k (v ^ 2)
  exact ⟨φ, hφ, fun α y h => MullerClusterSanity.not_isTriangulation_of_isEmpty o T h.1⟩

end Empty

/-! ### The monomials in two arcs of the half-plane -/

section ArcMonomial

open HalfPlaneBand HalfPlaneCrossing MullerBraceletSanity QuantumBraceletSanity ArcMonomialSanity

attribute [local instance] Manifold.HalfPlane.t2Space Manifold.HalfPlane.secondCountableTopology

variable {R : Type*} [CommRing R] (v : Rˣ) {K : Type*} [DivisionRing K] [Algebra R K]
  (φ : MullerSkein halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2) →ₐ[R] K)

/-- The classes of the near arc and the far arc of the half-plane with three marked points, two
arcs that end at one marked point. -/
noncomputable def nearFarClasses (R : Type*) [CommRing R] (v : Rˣ) :
    Fin 2 → MullerSkein halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2) :=
  ![mk halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2) (nearArc pt_mem_threeMarks),
    mk halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2) (farArc pt_mem_threeMarks)]

/-- In the half-plane with three marked points, the monomials in the near arc and the far arc
(`Skein.MullerSkein.IsArcMonomial`) are a frame for the matrix `J`, with the classes of the two
arcs at the basis vectors. -/
theorem isFrame_of_isArcMonomial_near_far
    {μ : (Fin 2 → ℕ) → MullerSkein halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)}
    (hμ : ∀ c : Fin 2 → ℕ, IsArcMonomial threeMarkedHalfPlane R v
      ![nearCurve, farCurve] c (μ c)) :
    IsFrame v J μ ∧ ∀ e, μ (Pi.single e 1) = nearFarClasses R v e := by
  have eta : ∀ c : Fin 2 → ℕ, c = ![c 0, c 1] := fun c => by
    funext i
    fin_cases i <;> rfl
  have key : ∀ (c : Fin 2 → ℕ)
      (m : MullerSkein halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)),
      IsArcMonomial threeMarkedHalfPlane R v ![nearCurve, farCurve] c m →
      IsArcMonomial threeMarkedHalfPlane R v ![nearCurve, farCurve]
        ![c 0, c 1] m := fun c m h => by
    rw [← eta c]
    exact h
  have hμ' : ∀ c : Fin 2 → ℕ, μ c = ((v ^ (c 0 * c 1) : Rˣ) : R) • (
      mk halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2) (farArc pt_mem_threeMarks) ^ c 1 *
      mk halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)
        (nearArc pt_mem_threeMarks) ^ c 0) := fun c =>
    (isArcMonomial_near_far_iff R v (c 0) (c 1) (μ c)).1 (key c (μ c) (hμ c))
  refine ⟨⟨?_, fun c d => ?_⟩, fun e => ?_⟩
  · rw [hμ']
    simp
  · have h1 := key c (μ c) (hμ c)
    have h2 := key d (μ d) (hμ d)
    have h3 : IsArcMonomial threeMarkedHalfPlane R v
        ![nearCurve, farCurve] ![c 0 + d 0, c 1 + d 1] (μ (c + d)) :=
      key (c + d) (μ (c + d)) (hμ (c + d))
    have e := isArcMonomial_near_far_mul R v h1 h2 h3
    rw [form_J, Units.smul_def]
    exact e
  · rw [hμ']
    fin_cases e <;> simp [nearFarClasses]

/-- **The cluster monomials of the relation are the monomials in the arcs.**  In the half-plane
with three marked points, take the near arc and the far arc, which end at one marked point, with
their matrix `J`.  If `m` and `m'` are the monomials in the two arcs of exponents `β` and `β'`,
the classes `[Δ^β]` and `[Δ^β']` of the multicurves (`Skein.MullerSkein.IsArcMonomial`), then
`v ^ (β 0 * β' 1 - β 1 * β' 0) • (φ m)⁻¹ * φ m'` is the Laurent monomial of exponent `β' - β` in
the classes of the two arcs. -/
theorem isLaurentMonomial_near_far_of_isArcMonomial {β β' : Fin 2 → ℕ}
    {m m' : MullerSkein halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)}
    (hm : IsArcMonomial threeMarkedHalfPlane R v
      ![nearCurve, farCurve] β m)
    (hm' : IsArcMonomial threeMarkedHalfPlane R v
      ![nearCurve, farCurve] β' m') :
    IsLaurentMonomial v J φ (nearFarClasses R v) (fun e => (β' e : ℤ) - β e)
      ((v ^ ((β 0 : ℤ) * β' 1 - β 1 * β' 0)) • ((φ m)⁻¹ * φ m')) := by
  have eta : ∀ c : Fin 2 → ℕ, c = ![c 0, c 1] := fun c => by
    funext i
    fin_cases i <;> rfl
  let μ : (Fin 2 → ℕ) → MullerSkein halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2) :=
    fun c => ((v ^ (c 0 * c 1) : Rˣ) : R) • (
      mk halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2) (farArc pt_mem_threeMarks) ^ c 1 *
      mk halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)
        (nearArc pt_mem_threeMarks) ^ c 0)
  have hμ : ∀ c : Fin 2 → ℕ, IsArcMonomial threeMarkedHalfPlane R v
      ![nearCurve, farCurve] c (μ c) := fun c => by
    rw [eta c]
    exact (isArcMonomial_near_far_iff R v (c 0) (c 1) _).2 rfl
  obtain ⟨hframe, h1⟩ := isFrame_of_isArcMonomial_near_far v hμ
  refine isLaurentMonomial_iff_isFrame.2 ⟨μ, hframe, h1, β, β', fun e => rfl, ?_⟩
  rw [laurent, form_J, isArcMonomial_unique _ R v hm (hμ β),
    isArcMonomial_unique _ R v hm' (hμ β')]
  rfl

/-- **The Laurent monomials in two arcs are quotients of monomials in the arcs**: in the
half-plane with three marked points, when the images of the classes of the near arc and the far
arc are not zero, the Laurent monomial of exponent `β' - β` in the two classes is
`v ^ (β 0 * β' 1 - β 1 * β' 0) • (φ [Δ^β])⁻¹ * φ [Δ^β']`, for the monomials `[Δ^β]` and `[Δ^β']`
in the two arcs (`Skein.MullerSkein.IsArcMonomial`). -/
theorem eq_of_isLaurentMonomial_near_far (h0 : ∀ e, φ (nearFarClasses R v e) ≠ 0)
    {β β' : Fin 2 → ℕ}
    {m m' : MullerSkein halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)}
    (hm : IsArcMonomial threeMarkedHalfPlane R v
      ![nearCurve, farCurve] β m)
    (hm' : IsArcMonomial threeMarkedHalfPlane R v
      ![nearCurve, farCurve] β' m') {y : K}
    (h : IsLaurentMonomial v J φ (nearFarClasses R v) (fun e => (β' e : ℤ) - β e) y) :
    y = (v ^ ((β 0 : ℤ) * β' 1 - β 1 * β' 0)) • ((φ m)⁻¹ * φ m') :=
  isLaurentMonomial_unique J_skew h0 h (isLaurentMonomial_near_far_of_isArcMonomial v φ hm hm')

end ArcMonomial

end Skein.MullerLaurentSanity
