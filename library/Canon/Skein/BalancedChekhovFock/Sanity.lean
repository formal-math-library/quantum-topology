/-
Tests for the balanced Chekhov–Fock algebra as a quantum torus.
-/
import Canon.Skein.BalancedChekhovFock
import Canon.Lemmas.Skein.ChekhovFock
import Canon.Surface.IdealTriangulation.Witnesses.Triangle
import Canon.Surface.IdealTriangulation.Witnesses.Square
import Canon.Skein.QuantumTrace.ChekhovFock

/-!
# Tests for `Skein.BalancedChekhovFock`

* The Weil–Petersson form is the source's sum over pairs of edges of
  `k e * l e' * (a e e' - a e' e)`, it is antisymmetric, and it vanishes on equal weights.
* The monomials `Z ^ k` of the balanced weights form a basis, `Z ^ 0 = 1`,
  `Z ^ k * Z ^ l = ω ^ (k, l) • Z ^ (k + l)`, two monomials commute up to `ω ^ (2 * (k, l))`,
  and the algebra is commutative when `ω ^ 2 = 1`.
* The ideal triangle, a triangulated surface: the corner weights `k_i` (value `0` on the side
  `i`, `1` on the two others) have `(k_i, k_(i+1)) = -1`, so that
  `Z ^ k_(i+1) * Z ^ k_i = ω ^ 2 • (Z ^ k_i * Z ^ k_(i+1))`; the squares `X_e = Z ^ (2 e)` of the
  generators satisfy `X_1 * X_0 = ω ^ 8 • (X_0 * X_1)`; over the rationals with `ω = 2` the
  algebra is not commutative.
* The square cut along a diagonal, with an interior edge: the value of the form on two balanced
  weights through the diagonal.
* The algebra is the subalgebra of the Chekhov–Fock algebra spanned by the balanced monomials
  (`Skein.ChekhovFock.balanced`): the generator of an edge is not in it, its square is.
* The link with `CombinatorialTriangulation.BalancedChekhovFock`, which writes the form of a
  face with the opposite sign: that algebra with parameter `ω⁻¹` is this one with parameter `ω`.
-/

namespace Skein

namespace BalancedChekhovFockSanity

open Surface

section General

variable {F E : Type*} [Fintype F] {R : Type*} [CommRing R]

/-- The monomial `Z ^ k` of the balanced Chekhov–Fock algebra attached to the balanced weight
`k`: the basis vector of the quantum torus at `k`. -/
noncomputable def monomial (ω : Rˣ) (side : F → Fin 3 → E) (k : balancedExponents side) :
    BalancedChekhovFock R ω side :=
  QuantumTorus.e ω (weilPeterssonForm side) k

/-- Value. The Weil–Petersson form as the source writes it: the sum over all pairs of edges
`e`, `e'` of `k e * l e' * (a e e' - a e' e)`, where `a e e'` is the number of corners `(f, j)`
with `side f (j + 1) = e` and `side f j = e'`, the corners in which turning counterclockwise
about the vertex leads from `e` to `e'`. -/
theorem weilPeterssonForm_eq_sum_card [Fintype E] [DecidableEq E] (side : F → Fin 3 → E)
    (k l : balancedExponents side) :
    weilPeterssonForm side k l = ∑ e, ∑ e', (k : E → ℤ) e * (l : E → ℤ) e' *
      ((Fintype.card {p : F × Fin 3 // side p.1 (p.2 + 1) = e ∧ side p.1 p.2 = e'} : ℤ) -
        Fintype.card {p : F × Fin 3 // side p.1 (p.2 + 1) = e' ∧ side p.1 p.2 = e}) := by
  have hk : (k : E → ℤ) = ∑ e, Pi.single e ((k : E → ℤ) e) := (Finset.univ_sum_single _).symm
  have hl : (l : E → ℤ) = ∑ e, Pi.single e ((l : E → ℤ) e) := (Finset.univ_sum_single _).symm
  calc weilPeterssonForm side k l
      = edgeForm side (∑ e, Pi.single e ((k : E → ℤ) e)) (∑ e, Pi.single e ((l : E → ℤ) e)) := by
        rw [← hk, ← hl]; rfl
    _ = ∑ e, ∑ e', edgeForm side (Pi.single e ((k : E → ℤ) e))
          (Pi.single e' ((l : E → ℤ) e')) := by
        rw [map_sum (edgeForm side), AddMonoidHom.finsetSum_apply]
        exact Finset.sum_congr rfl fun e _ => map_sum _ _ _
    _ = _ := by
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
        rw [ChekhovFock.edgeForm_single_single, ChekhovFock.edgeForm_single_one_eq_card]

/-- Property. The Weil–Petersson form is antisymmetric. -/
theorem weilPeterssonForm_antisymm (side : F → Fin 3 → E) (k l : balancedExponents side) :
    weilPeterssonForm side k l = -weilPeterssonForm side l k :=
  edgeForm_antisymm side k l

/-- Property. The Weil–Petersson form vanishes on equal weights. -/
theorem weilPeterssonForm_self (side : F → Fin 3 → E) (k : balancedExponents side) :
    weilPeterssonForm side k k = 0 :=
  edgeForm_self side k

/-- Value. The product of two monomials: `Z ^ k * Z ^ l = ω ^ (k, l) • Z ^ (k + l)`. -/
theorem monomial_mul_monomial (ω : Rˣ) (side : F → Fin 3 → E) (k l : balancedExponents side) :
    monomial (R := R) ω side k * monomial ω side l =
      ((ω ^ weilPeterssonForm side k l : Rˣ) : R) • monomial ω side (k + l) :=
  QuantumTorus.e_mul_e k l

/-- Value. The monomial of the zero weight is the unit. -/
theorem monomial_zero (ω : Rˣ) (side : F → Fin 3 → E) : monomial (R := R) ω side 0 = 1 :=
  QuantumTorus.e_zero

/-- Property. Two monomials commute up to the scalar `ω ^ (2 * (k, l))`. -/
theorem monomial_mul_comm (ω : Rˣ) (side : F → Fin 3 → E) (k l : balancedExponents side) :
    monomial (R := R) ω side k * monomial ω side l =
      ((ω ^ (2 * weilPeterssonForm side k l) : Rˣ) : R) •
        (monomial ω side l * monomial ω side k) := by
  have h := QuantumTorus.e_mul_e_comm (R := R) (q := ω) (ω := weilPeterssonForm side) k l
  rw [weilPeterssonForm_antisymm side l k, sub_neg_eq_add, ← two_mul] at h
  exact h

/-- Property. The monomials of the balanced weights form a basis of the algebra: they are
linearly independent and span it. -/
theorem basis_monomial (ω : Rˣ) (side : F → Fin 3 → E) :
    LinearIndependent R (monomial (R := R) ω side) ∧
      Submodule.span R (Set.range (monomial (R := R) ω side)) = ⊤ :=
  ⟨QuantumTorus.linearIndependent_e, QuantumTorus.span_e⟩

/-- Property. When `ω ^ 2 = 1` the balanced Chekhov–Fock algebra is commutative: it is the group
algebra of the lattice of balanced weights. -/
theorem mul_comm_of_sq_eq_one (ω : Rˣ) (hω : ω ^ 2 = 1) (side : F → Fin 3 → E)
    (x y : BalancedChekhovFock R ω side) : x * y = y * x := by
  have hx : x ∈ Submodule.span R (Set.range (monomial (R := R) ω side)) := by
    rw [(basis_monomial ω side).2]; trivial
  have hy : y ∈ Submodule.span R (Set.range (monomial (R := R) ω side)) := by
    rw [(basis_monomial ω side).2]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨k, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨l, rfl⟩
      rw [monomial_mul_comm, zpow_mul, zpow_ofNat, hω, one_zpow, Units.val_one, one_smul]
    · rw [mul_zero, zero_mul]
    · intro u v _ _ hu hv; rw [mul_add, add_mul, hu, hv]
    · intro r u _ hu; rw [mul_smul_comm, smul_mul_assoc, hu]
  · rw [mul_zero, zero_mul]
  · intro u v _ _ hu hv; rw [mul_add, add_mul, hu, hv]
  · intro r u _ hu; rw [mul_smul_comm, smul_mul_assoc, hu]

/-- Link. The balanced Chekhov–Fock algebra is the balanced subalgebra of the Chekhov–Fock
algebra, `Skein.ChekhovFock.balanced`: there is an isomorphism of algebras which sends the
monomial `Z ^ k` to the Weyl ordered monomial of the Chekhov–Fock algebra with exponent `k`. -/
theorem exists_algEquiv_balanced (ω : Rˣ) (side : F → Fin 3 → E) :
    ∃ φ : BalancedChekhovFock R ω side ≃ₐ[R] ChekhovFock.balanced ω side,
      ∀ k : balancedExponents side,
        (φ (monomial ω side k) : ChekhovFock R ω side) = ChekhovFock.monomial ω side k :=
  ⟨ChekhovFock.balancedEquiv ω side, fun k => ChekhovFock.coe_balancedEquiv_e ω side k⟩

end General

section Triangle

variable {R : Type*} [CommRing R]

/-- The corner weight `k_i` of the ideal triangle: `0` on the side `i` and `1` on the two other
sides.  It is balanced. -/
def cornerWeight (i : Fin 3) : balancedExponents IdealTriangulation.triangle.side :=
  ⟨fun e => if e = i then 0 else 1, fun _ => by fin_cases i <;> exact ⟨1, rfl⟩⟩

/-- The weight `2 e` of the ideal triangle, with value `2` on the side `e` and `0` elsewhere:
the exponent of the square `X_e` of the generator of the edge `e`.  It is balanced. -/
def edgeSquare (e : Fin 3) : balancedExponents IdealTriangulation.triangle.side :=
  ⟨Pi.single e 2, fun _ => by fin_cases e <;> exact ⟨1, rfl⟩⟩

/-- Value. On the ideal triangle `(k_i, k_(i+1)) = -1` for the three corner weights. -/
theorem weilPeterssonForm_cornerWeight (i : Fin 3) :
    weilPeterssonForm IdealTriangulation.triangle.side (cornerWeight i) (cornerWeight (i + 1)) =
      -1 := by
  fin_cases i <;> rfl

/-- Value. On the ideal triangle `(k_0, k_1) = -1`, and `(k_1, k_0) = 1`: the sign matters. -/
theorem weilPeterssonForm_cornerWeight_zero_one :
    weilPeterssonForm IdealTriangulation.triangle.side (cornerWeight 0) (cornerWeight 1) = -1 ∧
      weilPeterssonForm IdealTriangulation.triangle.side (cornerWeight 1) (cornerWeight 0) = 1 :=
  ⟨rfl, rfl⟩

/-- Value. On the ideal triangle `(2 e_1, 2 e_0) = 4`. -/
theorem weilPeterssonForm_edgeSquare :
    weilPeterssonForm IdealTriangulation.triangle.side (edgeSquare 1) (edgeSquare 0) = 4 := by
  rfl

/-- Value. In the balanced Chekhov–Fock algebra of the ideal triangle
`Z ^ k_1 * Z ^ k_0 = ω • Z ^ (k_1 + k_0)`. -/
theorem monomial_cornerWeight_mul (ω : Rˣ) :
    monomial (R := R) ω IdealTriangulation.triangle.side (cornerWeight 1) *
        monomial ω IdealTriangulation.triangle.side (cornerWeight 0) =
      (ω : R) • monomial ω IdealTriangulation.triangle.side (cornerWeight 1 + cornerWeight 0) := by
  rw [monomial_mul_monomial, weilPeterssonForm_cornerWeight_zero_one.2, zpow_one]

/-- Value. The monomials of two consecutive corner weights of the ideal triangle commute up to
`ω ^ 2`: `Z ^ k_(i+1) * Z ^ k_i = ω ^ 2 • (Z ^ k_i * Z ^ k_(i+1))`. -/
theorem monomial_cornerWeight_comm (ω : Rˣ) (i : Fin 3) :
    monomial (R := R) ω IdealTriangulation.triangle.side (cornerWeight (i + 1)) *
        monomial ω IdealTriangulation.triangle.side (cornerWeight i) =
      ((ω ^ 2 : Rˣ) : R) • (monomial ω IdealTriangulation.triangle.side (cornerWeight i) *
        monomial ω IdealTriangulation.triangle.side (cornerWeight (i + 1))) := by
  rw [monomial_mul_comm, weilPeterssonForm_antisymm, weilPeterssonForm_cornerWeight]
  rfl

/-- Value. The squares `X_e = Z ^ (2 e)` of the generators of the edges of the ideal triangle
satisfy `X_1 * X_0 = ω ^ 8 • (X_0 * X_1)`: the relation of the Chekhov–Fock algebra with
`q = ω ^ 4`. -/
theorem monomial_edgeSquare_comm (ω : Rˣ) :
    monomial (R := R) ω IdealTriangulation.triangle.side (edgeSquare 1) *
        monomial ω IdealTriangulation.triangle.side (edgeSquare 0) =
      ((ω ^ 8 : Rˣ) : R) • (monomial ω IdealTriangulation.triangle.side (edgeSquare 0) *
        monomial ω IdealTriangulation.triangle.side (edgeSquare 1)) := by
  rw [monomial_mul_comm, weilPeterssonForm_edgeSquare]
  rfl

/-- Non-example. Over the rationals with `ω = 2` the balanced Chekhov–Fock algebra of the ideal
triangle is not commutative. -/
theorem monomial_cornerWeight_not_comm :
    monomial (Units.mk0 (2 : ℚ) two_ne_zero) IdealTriangulation.triangle.side (cornerWeight 1) *
        monomial (Units.mk0 (2 : ℚ) two_ne_zero) IdealTriangulation.triangle.side
          (cornerWeight 0) ≠
      monomial (Units.mk0 (2 : ℚ) two_ne_zero) IdealTriangulation.triangle.side (cornerWeight 0) *
        monomial (Units.mk0 (2 : ℚ) two_ne_zero) IdealTriangulation.triangle.side
          (cornerWeight 1) := by
  rw [monomial_mul_monomial, monomial_mul_monomial, weilPeterssonForm_cornerWeight_zero_one.1,
    weilPeterssonForm_cornerWeight_zero_one.2, add_comm (cornerWeight 0)]
  intro h
  have h2 := QuantumTorus.smul_e_injective (cornerWeight 1 + cornerWeight 0) h
  norm_num at h2

end Triangle

section Square

/-- A balanced weight of the square cut along its diagonal: `1` on the diagonal, the bottom and
the top, `0` on the right and the left sides. -/
def diagonalBottomTop : balancedExponents IdealTriangulation.square.side :=
  ⟨![1, 1, 0, 1, 0], fun f => by fin_cases f <;> exact ⟨1, rfl⟩⟩

/-- A balanced weight of the square cut along its diagonal: `1` on the diagonal, the right and
the left sides, `0` on the bottom and the top. -/
def diagonalRightLeft : balancedExponents IdealTriangulation.square.side :=
  ⟨![1, 0, 1, 0, 1], fun f => by fin_cases f <;> exact ⟨1, rfl⟩⟩

/-- Value. On the square cut along its diagonal, the two balanced weights through the diagonal
have Weil–Petersson pairing `2`: each of the two faces contributes `1`. -/
theorem weilPeterssonForm_square :
    weilPeterssonForm IdealTriangulation.square.side diagonalBottomTop diagonalRightLeft = 2 := by
  rfl

end Square

section Subalgebra

variable {R : Type*} [CommRing R]

/-- Non-example and example. In the Chekhov–Fock algebra of the ideal triangle, the balanced
Chekhov–Fock algebra is embedded by sending `Z ^ k` to the monomial of exponent `k`.  Over a
nontrivial ring the generator `Z_0` of the edge `0` is not in the image, but its square is. -/
theorem gen_notMem_range_and_sq_mem [Nontrivial R] (ω : Rˣ)
    (φ : BalancedChekhovFock R ω IdealTriangulation.triangle.side →ₐ[R]
      ChekhovFock R ω IdealTriangulation.triangle.side)
    (hφ : ∀ k, φ (monomial ω IdealTriangulation.triangle.side k) =
      ChekhovFock.monomial ω IdealTriangulation.triangle.side k) :
    (∀ x, φ x ≠ (ChekhovFock.gen ω IdealTriangulation.triangle.side 0 :
        ChekhovFock R ω IdealTriangulation.triangle.side)) ∧
      ∃ x, φ x = ((ChekhovFock.gen ω IdealTriangulation.triangle.side 0 ^ 2 :
        (ChekhovFock R ω IdealTriangulation.triangle.side)ˣ) :
          ChekhovFock R ω IdealTriangulation.triangle.side) := by
  obtain ⟨e, he⟩ := exists_algEquiv_balanced (R := R) ω IdealTriangulation.triangle.side
  have hφ' : φ = (ChekhovFock.balanced ω IdealTriangulation.triangle.side).val.comp e.toAlgHom :=
    QuantumTorus.algHom_ext fun k => (hφ k).trans (he k).symm
  constructor
  · intro x hx
    have hmem : (ChekhovFock.gen ω IdealTriangulation.triangle.side 0 :
        ChekhovFock R ω IdealTriangulation.triangle.side) ∈
        ChekhovFock.balanced ω IdealTriangulation.triangle.side := by
      rw [← hx, hφ']
      exact (e x).2
    rw [ChekhovFock.coe_gen, ChekhovFock.monomial_mem_balanced_iff] at hmem
    obtain ⟨m, hm⟩ := hmem ()
    have h1 : (Pi.single (0 : Fin 3) (1 : ℤ) : Fin 3 → ℤ)
        (IdealTriangulation.triangle.side () 0) +
        (Pi.single (0 : Fin 3) (1 : ℤ) : Fin 3 → ℤ) (IdealTriangulation.triangle.side () 1) +
        (Pi.single (0 : Fin 3) (1 : ℤ) : Fin 3 → ℤ) (IdealTriangulation.triangle.side () 2) = 1 :=
      rfl
    omega
  · have hmem : (2 • Pi.single (0 : Fin 3) (1 : ℤ) : Fin 3 → ℤ) ∈
        balancedExponents IdealTriangulation.triangle.side := fun _ => ⟨1, rfl⟩
    refine ⟨monomial ω IdealTriangulation.triangle.side ⟨_, hmem⟩, ?_⟩
    rw [hφ, ← zpow_natCast, Nat.cast_ofNat, ChekhovFock.coe_gen_zpow]
    congr 1
    ext j
    fin_cases j <;> rfl

end Subalgebra

section Listed

variable {R : Type*} [CommRing R]

/-- The form of `CombinatorialTriangulation.weilPetersson` is the opposite of the edge form. -/
theorem combinatorial_weilPetersson_apply (Δ : CombinatorialTriangulation) (a b : Δ.Edge → ℤ) :
    Δ.weilPetersson a b = -edgeForm Δ.side a b := by
  rw [edgeForm_apply, ← Finset.sum_neg_distrib]
  simp only [CombinatorialTriangulation.weilPetersson, LinearMap.sum_apply, LinearMap.sub_apply,
    LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.proj_apply, ← Finset.sum_neg_distrib,
    neg_sub]

/-- The product of two monomials of the quantum torus of the listed declaration. -/
theorem listed_monomial_mul {Λ : Type*} [AddCommGroup Λ] (ω : Rˣ) (B : LinearMap.BilinForm ℤ Λ)
    (a b : Λ) :
    LinearMap.BilinForm.QuantumTorus.monomial R ω B a *
        LinearMap.BilinForm.QuantumTorus.monomial R ω B b =
      ((ω ^ B a b : Rˣ) : R) • LinearMap.BilinForm.QuantumTorus.monomial R ω B (a + b) := by
  simp only [LinearMap.BilinForm.QuantumTorus.monomial]
  rw [Algebra.smul_def, ← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
  exact RingQuot.mkAlgHom_rel R (Or.inl ⟨a, b, rfl, rfl⟩)

/-- The monomial of `0` in the quantum torus of the listed declaration is the unit. -/
theorem listed_monomial_zero {Λ : Type*} [AddCommGroup Λ] (ω : Rˣ)
    (B : LinearMap.BilinForm ℤ Λ) : LinearMap.BilinForm.QuantumTorus.monomial R ω B 0 = 1 :=
  Eq.trans (RingQuot.mkAlgHom_rel R (Or.inr ⟨rfl, rfl⟩)) (map_one _)

/-- Link. The listed declaration `CombinatorialTriangulation.BalancedChekhovFock` of a gluing
pattern `Δ` writes the form of a face with the opposite sign, as if the sides of the faces were
listed clockwise.  So that algebra with parameter `ω⁻¹` is the balanced Chekhov–Fock algebra of
the labelling `Δ.side` with parameter `ω`: there is an isomorphism of algebras which sends the
monomial of every balanced weight to the monomial of the same weight. -/
theorem exists_algEquiv_combinatorial (Δ : CombinatorialTriangulation) (ω : Rˣ) :
    ∃ φ : BalancedChekhovFock R ω Δ.side ≃ₐ[R] Δ.BalancedChekhovFock R ω⁻¹,
      ∀ k : balancedExponents Δ.side,
        φ (monomial ω Δ.side k) = Δ.balancedMonomial R ω⁻¹ ⟨k, k.2⟩ := by
  have hmul : ∀ a b : Δ.balancedMaps,
      Δ.balancedMonomial R ω⁻¹ a * Δ.balancedMonomial R ω⁻¹ b =
        ((ω ^ edgeForm Δ.side a b : Rˣ) : R) • Δ.balancedMonomial R ω⁻¹ (a + b) := by
    intro a b
    have h := listed_monomial_mul (R := R) ω⁻¹
      (Δ.weilPetersson.compl₁₂ Δ.balancedMaps.subtype Δ.balancedMaps.subtype) a b
    rw [LinearMap.compl₁₂_apply, Submodule.subtype_apply, Submodule.subtype_apply,
      combinatorial_weilPetersson_apply, inv_zpow', neg_neg] at h
    exact h
  have hone : Δ.balancedMonomial R ω⁻¹ 0 = 1 := listed_monomial_zero ω⁻¹ _
  let f : BalancedChekhovFock R ω Δ.side →ₐ[R] Δ.BalancedChekhovFock R ω⁻¹ :=
    QuantumTorus.lift (fun k => Δ.balancedMonomial R ω⁻¹ ⟨k, k.2⟩)
      (fun k l => hmul ⟨k, k.2⟩ ⟨l, l.2⟩) hone
  let g : Δ.BalancedChekhovFock R ω⁻¹ →ₐ[R] BalancedChekhovFock R ω Δ.side :=
    RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun a : Δ.balancedMaps =>
      monomial ω Δ.side ⟨a, a.2⟩, by
        rintro x y (⟨a, b, rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rw [map_mul, map_mul, AlgHom.commutes, FreeAlgebra.lift_ι_apply,
            FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, ← Algebra.smul_def,
            LinearMap.compl₁₂_apply, Submodule.subtype_apply, Submodule.subtype_apply,
            combinatorial_weilPetersson_apply, inv_zpow', neg_neg]
          exact monomial_mul_monomial ω Δ.side ⟨a, a.2⟩ ⟨b, b.2⟩
        · rw [map_one, FreeAlgebra.lift_ι_apply]
          exact monomial_zero ω Δ.side⟩
  have hf : ∀ k : balancedExponents Δ.side,
      f (monomial ω Δ.side k) = Δ.balancedMonomial R ω⁻¹ ⟨k, k.2⟩ :=
    fun k => QuantumTorus.lift_e _ _ _ k
  have hg : ∀ a : Δ.balancedMaps, g (Δ.balancedMonomial R ω⁻¹ a) = monomial ω Δ.side ⟨a, a.2⟩ :=
    fun a => (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ a)
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, hf⟩
  · apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext a
    exact (congrArg f (hg a)).trans (hf ⟨a, a.2⟩)
  · exact QuantumTorus.algHom_ext fun k => (congrArg g (hf k)).trans (hg ⟨k, k.2⟩)

end Listed

end BalancedChekhovFockSanity

end Skein
