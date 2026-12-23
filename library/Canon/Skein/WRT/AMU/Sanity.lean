import Canon.Skein.WRT.AMU
import Canon.Skein.QuantumTorus.Based

noncomputable section

open Set unitInterval
open scoped Manifold ContDiff

/-- A scalar automorphism `c · id` is trivial in `PAut(V)`.
Catalogue: qt-con-quantum-representation-of-a-surface-group. -/
theorem projectiveGeneralLinearGroup_scalar_eq_one (K V : Type*) [Field K] [AddCommGroup V]
    [Module K V] (c : Kˣ) :
    ((Units.map (algebraMap K (Module.End K V)).toMonoidHom c : (Module.End K V)ˣ) :
      LinearMap.ProjGenLinGroup K V) = 1 :=
  (QuotientGroup.eq_one_iff _).2 (MonoidHom.mem_range.2 ⟨c, rfl⟩)

section SurgeredSurface

variable {E H F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} [TopologicalSpace F] [ChartedSpace H F] {L : SurfaceLink 𝓝 F}

/-- The core `γ_j = N_j(S¹ × {½})` is removed by the surgery.
Catalogue: qt-con-the-surgered-surface-with-marked-points. -/
theorem core_not_mem_surgeryExterior (N : L.Collar) (j : L.ι) (θ : Circle) :
    N.toFun j (θ, ⟨1 / 2, by norm_num, by norm_num⟩) ∉ SurfaceLink.surgeryExterior N := by
  simp only [SurfaceLink.surgeryExterior, Set.mem_compl_iff, not_not, Set.mem_iUnion,
    Set.mem_image]
  refine ⟨j, (θ, _), ⟨?_, ?_⟩, rfl⟩ <;>
  · intro h
    have := congrArg Subtype.val h
    norm_num at this

/-- The new boundary circle `N_j(S¹ × {0})` is kept (only the open annulus is removed).
Catalogue: qt-con-the-surgered-surface-with-marked-points. -/
theorem boundary_mem_surgeryExterior (N : L.Collar) (j : L.ι) (θ : Circle) :
    N.toFun j (θ, 0) ∈ SurfaceLink.surgeryExterior N := by
  simp only [SurfaceLink.surgeryExterior, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image,
    not_exists, not_and]
  intro j' z hz hN
  exact hz.1 (congrArg (fun q : L.ι × (Circle × I) => q.2.2) (@N.injective (j', z) (j, (θ, 0)) hN))

/-- The marked points `p_j`, `q_j` on the two sides of the handle are distinct.
Catalogue: qt-con-the-surgered-surface-with-marked-points. -/
theorem surgeryMarkedPoint_false_ne_true (N : L.Collar) (j : L.ι) :
    SurfaceLink.surgeryMarkedPoint N j false ≠ SurfaceLink.surgeryMarkedPoint N j true := by
  classical
  intro h
  let g : SurfaceLink.surgeryExterior N ⊕ (Σ _ : L.ι × Bool, Metric.closedBall (0 : ℂ) 1) →
      Option (L.ι × Bool) :=
    Sum.elim (fun _ => none) fun s => if (s.2 : ℂ) = 0 then some s.1 else none
  have hg : ∀ a b, SurfaceLink.SurgeryRel N a b → g a = g b := by
    rintro (a | ⟨⟨j', b'⟩, z⟩) (c | ⟨⟨j'', b''⟩, z'⟩) hr
    · exact (hr : False).elim
    · obtain ⟨θ, hz, -⟩ := hr
      have hz0 : (z' : ℂ) ≠ 0 := hz ▸ Circle.coe_ne_zero θ
      dsimp only [g, Sum.elim_inl, Sum.elim_inr]
      rw [if_neg hz0]
    · exact (hr : False).elim
    · exact (hr : False).elim
  have h2 : g (.inr ⟨(j, false), ⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩) =
      g (.inr ⟨(j, true), ⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩) :=
    congrArg (Quot.lift g hg) h
  dsimp only [g, Sum.elim_inr] at h2
  rw [if_pos rfl, if_pos rfl] at h2
  simp only [Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, and_false] at h2

end SurgeredSurface

section QuantumTorus

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- `Z_a Z_b = A^{B(a,b)} Z_{a+b}` in `T`.
Catalogue: qt-not-normalized-torus-skein-bracket-l-m-t. -/
theorem torus_monomial_mul (a b : ℤ × ℤ) :
    LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm a *
        LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm b =
      algebraMap R _ ↑(A ^ torusSkewForm a b) *
        LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm (a + b) := by
  unfold LinearMap.BilinForm.QuantumTorus.monomial
  rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
  exact RingQuot.mkAlgHom_rel R (Or.inl ⟨_, _, rfl, rfl⟩)

/-- `Z_0 = 1` in `T`.
Catalogue: qt-not-normalized-torus-skein-bracket-l-m-t. -/
theorem torus_monomial_zero :
    LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm 0 = 1 :=
  Eq.trans (RingQuot.mkAlgHom_rel R (Or.inr ⟨rfl, rfl⟩)) (map_one _)

/-- The element `M^m L^l + M^{-m} L^{-l}` of `T`, with `M^m = Z_{(m,0)}` and `L^l = Z_{(0,l)}`.
It is written out in this file: the lemmas `normalizedTorusBracket_*` and `torus_symmetrised_eq`
below, where `⟨l, m⟩_T` denotes this element, are about it and do not refer to any imported
definition of the bracket.
Catalogue: qt-not-normalized-torus-skein-bracket-l-m-t. -/
def torusOrderedBracket (l m : ℤ) :=
  LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm (m, 0) *
      LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm (0, l) +
    LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm (-m, 0) *
      LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm (0, -l)

/-- `⟨l, m⟩_T = A^{-ml} (Z_{(m,l)} + Z_{(-m,-l)})`: `M^m` stands to the left of `L^l`.
Catalogue: qt-not-normalized-torus-skein-bracket-l-m-t. -/
theorem normalizedTorusBracket_eq (l m : ℤ) :
    torusOrderedBracket R A l m = algebraMap R _ ↑(A ^ (-(m * l))) *
      (LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm (m, l) +
        LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm (-m, -l)) := by
  have h1 : torusSkewForm (m, 0) (0, l) = -(m * l) := by simp [torusSkewForm]
  have h2 : torusSkewForm (-m, 0) (0, -l) = -(m * l) := by simp [torusSkewForm]
  simp only [torusOrderedBracket, torus_monomial_mul, h1, h2, Prod.mk_add_mk, add_zero,
    zero_add, mul_add]

/-- `⟨0, 0⟩_T = 2`, the empty skein counted twice.
Catalogue: qt-not-normalized-torus-skein-bracket-l-m-t. -/
theorem normalizedTorusBracket_zero_zero : torusOrderedBracket R A 0 0 = 2 := by
  simp only [torusOrderedBracket, neg_zero, Prod.mk_zero_zero, torus_monomial_zero, mul_one]
  exact one_add_one_eq_two

end QuantumTorus

section TorusRelations

open LinearMap.BilinForm.QuantumTorus

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The form `B` of the torus is alternating: `B(a, a) = 0`.
Catalogue: qt-not-normalized-torus-skein-bracket-l-m-t. -/
theorem torusSkewForm_self (a : ℤ × ℤ) : torusSkewForm a a = 0 := by
  simp only [torusSkewForm, LinearMap.mk₂_apply]
  ring

/-- The source's single relation of `T`: with `M = Z_{(1,0)}` and `L = Z_{(0,1)}`,
`L M = A² M L`.
Catalogue: qt-not-normalized-torus-skein-bracket-l-m-t. -/
theorem torus_L_mul_M :
    monomial R A torusSkewForm (0, 1) * monomial R A torusSkewForm (1, 0) =
      algebraMap R _ ↑(A ^ (2 : ℤ)) *
        (monomial R A torusSkewForm (1, 0) * monomial R A torusSkewForm (0, 1)) := by
  have h1 : torusSkewForm ((0 : ℤ), (1 : ℤ)) (1, 0) = 1 := by simp [torusSkewForm]
  have h2 : torusSkewForm ((1 : ℤ), (0 : ℤ)) (0, 1) = -1 := by simp [torusSkewForm]
  rw [torus_monomial_mul, torus_monomial_mul, h1, h2, ← mul_assoc, ← map_mul, ← Units.val_mul,
    ← zpow_add]
  norm_num

/-- The generators are invertible, as the source's `M^{±1}`, `L^{±1}`: `Z_a Z_{-a} = 1`.
Catalogue: qt-not-normalized-torus-skein-bracket-l-m-t. -/
theorem torus_monomial_mul_neg (a : ℤ × ℤ) :
    monomial R A torusSkewForm a * monomial R A torusSkewForm (-a) = 1 := by
  rw [torus_monomial_mul, map_neg, torusSkewForm_self, neg_zero, zpow_zero, Units.val_one,
    map_one, one_mul, add_neg_cancel, torus_monomial_zero]

/-- Powers of a monomial: `Z_a ^ n = Z_{n a}`, so that `Z_{(m,0)} = M^m` and `Z_{(0,l)} = L^l`.
Catalogue: qt-not-normalized-torus-skein-bracket-l-m-t. -/
theorem torus_monomial_pow (a : ℤ × ℤ) (n : ℕ) :
    monomial R A torusSkewForm a ^ n = monomial R A torusSkewForm (n • a) := by
  induction n with
  | zero => rw [pow_zero, zero_smul, torus_monomial_zero]
  | succ n ih =>
    rw [pow_succ, ih, torus_monomial_mul, map_nsmul, LinearMap.smul_apply, torusSkewForm_self,
      smul_zero, zpow_zero, Units.val_one, map_one, one_mul, succ_nsmul]

/-- The bracket in the source's letters, for natural `l`, `m`:
`⟨l, m⟩_T = M^m L^l + M^{-m} L^{-l}`, with `M = Z_{(1,0)}`, `L = Z_{(0,1)}` and their inverses
`Z_{(-1,0)}`, `Z_{(0,-1)}`.
Catalogue: qt-not-normalized-torus-skein-bracket-l-m-t. -/
theorem normalizedTorusBracket_natCast (l m : ℕ) :
    torusOrderedBracket R A l m =
      monomial R A torusSkewForm (1, 0) ^ m * monomial R A torusSkewForm (0, 1) ^ l +
        monomial R A torusSkewForm (-1, 0) ^ m * monomial R A torusSkewForm (0, -1) ^ l := by
  simp only [torusOrderedBracket, torus_monomial_pow, Prod.smul_mk, nsmul_eq_mul, mul_one,
    mul_zero, mul_neg]

/-- The symmetry `⟨-l, -m⟩_T = ⟨l, m⟩_T`.
Catalogue: qt-not-normalized-torus-skein-bracket-l-m-t. -/
theorem normalizedTorusBracket_neg_neg (l m : ℤ) :
    torusOrderedBracket R A (-l) (-m) = torusOrderedBracket R A l m := by
  simp only [torusOrderedBracket, neg_neg]
  exact add_comm _ _

/-- The product-to-sum formula on symmetrised monomials:
`(Z_a + Z_{-a}) (Z_b + Z_{-b}) = A^{B(a,b)} (Z_{a+b} + Z_{-(a+b)}) +
A^{-B(a,b)} (Z_{a-b} + Z_{-(a-b)})`.
Catalogue: qt-not-normalized-torus-skein-bracket-l-m-t. -/
theorem torus_symmetrised_mul (a b : ℤ × ℤ) :
    (monomial R A torusSkewForm a + monomial R A torusSkewForm (-a)) *
        (monomial R A torusSkewForm b + monomial R A torusSkewForm (-b)) =
      algebraMap R _ ↑(A ^ torusSkewForm a b) *
          (monomial R A torusSkewForm (a + b) + monomial R A torusSkewForm (-(a + b))) +
        algebraMap R _ ↑(A ^ (-torusSkewForm a b)) *
          (monomial R A torusSkewForm (a - b) + monomial R A torusSkewForm (-(a - b))) := by
  have h1 : torusSkewForm a (-b) = -torusSkewForm a b := map_neg _ _
  have h2 : torusSkewForm (-a) b = -torusSkewForm a b := by
    rw [map_neg, LinearMap.neg_apply]
  have h3 : torusSkewForm (-a) (-b) = torusSkewForm a b := by
    rw [map_neg, h2, neg_neg]
  have e1 : a + -b = a - b := (sub_eq_add_neg a b).symm
  have e2 : -a + b = -(a - b) := by abel
  have e3 : -a + -b = -(a + b) := (neg_add a b).symm
  simp only [mul_add, add_mul, torus_monomial_mul, h1, h2, h3, e1, e2, e3]
  abel

/-- The symmetrised monomial of `(m, l)` is `A^{ml} ⟨l, m⟩_T`.
Catalogue: qt-not-normalized-torus-skein-bracket-l-m-t. -/
theorem torus_symmetrised_eq (l m : ℤ) :
    monomial R A torusSkewForm (m, l) + monomial R A torusSkewForm (-m, -l) =
      algebraMap R _ ↑(A ^ (m * l)) * torusOrderedBracket R A l m := by
  rw [normalizedTorusBracket_eq, ← mul_assoc, ← map_mul, ← Units.val_mul, ← zpow_add,
    add_neg_cancel, zpow_zero, Units.val_one, map_one, one_mul]

/-- The product-to-sum formula for the bracket:
`⟨l, m⟩_T ⟨l', m'⟩_T = A^{2lm'} ⟨l + l', m + m'⟩_T + A^{-2lm'} ⟨l - l', m - m'⟩_T`.
Catalogue: qt-not-normalized-torus-skein-bracket-l-m-t. -/
theorem normalizedTorusBracket_mul (l m l' m' : ℤ) :
    torusOrderedBracket R A l m * torusOrderedBracket R A l' m' =
      algebraMap R _ ↑(A ^ (2 * (l * m'))) * torusOrderedBracket R A (l + l') (m + m') +
        algebraMap R _ ↑(A ^ (-(2 * (l * m')))) *
          torusOrderedBracket R A (l - l') (m - m') := by
  have hB : torusSkewForm (m, l) (m', l') = l * m' - m * l' := by
    simp [torusSkewForm]
  have key := torus_symmetrised_mul R A (m, l) (m', l')
  rw [hB] at key
  simp only [Prod.neg_mk, Prod.mk_add_mk, Prod.mk_sub_mk] at key
  rw [torus_symmetrised_eq R A (l + l') (m + m'), torus_symmetrised_eq R A (l - l') (m - m')]
    at key
  rw [normalizedTorusBracket_eq R A l m, normalizedTorusBracket_eq R A l' m',
    mul_assoc, ← mul_assoc _ (algebraMap R _ _), ← Algebra.commutes, mul_assoc, key]
  simp only [mul_add, ← mul_assoc, ← map_mul, ← Units.val_mul, ← zpow_add]
  congr 1 <;> congr 4 <;> ring

end TorusRelations

section TorusNonExamples

open LinearMap.BilinForm.QuantumTorus

/-- The unit `i` of `ℂ`. -/
def torusUnitI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

/-- The order of the factors matters: over `ℂ` at `A = -i`, the bracket
`⟨1, 1⟩_T = M L + M⁻¹ L⁻¹` is not `L M + L⁻¹ M⁻¹`. In the basis of monomials the first has
the coefficient `A⁻¹ = i` on `Z_{(1,1)}` and the second `A = -i`.
Catalogue: qt-not-normalized-torus-skein-bracket-l-m-t. -/
theorem normalizedTorusBracket_one_one_ne_swap :
    torusOrderedBracket ℂ torusUnitI⁻¹ 1 1 ≠
      monomial ℂ torusUnitI⁻¹ torusSkewForm (0, 1) * monomial ℂ torusUnitI⁻¹ torusSkewForm (1, 0) +
        monomial ℂ torusUnitI⁻¹ torusSkewForm (0, -1) *
          monomial ℂ torusUnitI⁻¹ torusSkewForm (-1, 0) := by
  intro h
  have h1 : torusSkewForm ((0 : ℤ), (1 : ℤ)) (1, 0) = 1 := by simp [torusSkewForm]
  have h2 : torusSkewForm ((0 : ℤ), (-1 : ℤ)) (-1, 0) = 1 := by simp [torusSkewForm]
  have hb : monomial ℂ torusUnitI⁻¹ torusSkewForm = basis torusUnitI⁻¹ torusSkewForm := by
    rw [basis, Module.Basis.coe_mk]
  rw [normalizedTorusBracket_eq, torus_monomial_mul, torus_monomial_mul, h1, h2, hb] at h
  have h3 := congrArg ((basis torusUnitI⁻¹ torusSkewForm).coord (1, 1)) h
  simp only [mul_add, ← Algebra.smul_def, map_add, map_smul, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul] at h3
  simp [torusUnitI] at h3
  have h4 := congrArg Complex.im h3
  norm_num at h4

/-- The prefactor matters: over `ℂ` at `A = -i`, the bracket `⟨1, 1⟩_T` is not the symmetrised
monomial `Z_{(1,1)} + Z_{(-1,-1)}`, from which it differs by the factor `A⁻¹ = i`.
Catalogue: qt-not-normalized-torus-skein-bracket-l-m-t. -/
theorem normalizedTorusBracket_one_one_ne_symmetrised :
    torusOrderedBracket ℂ torusUnitI⁻¹ 1 1 ≠
      monomial ℂ torusUnitI⁻¹ torusSkewForm (1, 1) +
        monomial ℂ torusUnitI⁻¹ torusSkewForm (-1, -1) := by
  intro h
  have hb : monomial ℂ torusUnitI⁻¹ torusSkewForm = basis torusUnitI⁻¹ torusSkewForm := by
    rw [basis, Module.Basis.coe_mk]
  rw [normalizedTorusBracket_eq, hb] at h
  have h1 := congrArg ((basis torusUnitI⁻¹ torusSkewForm).coord (1, 1)) h
  simp only [mul_add, ← Algebra.smul_def, map_add, map_smul, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul] at h1
  simp [torusUnitI] at h1
  have h2 := congrArg Complex.re h1
  norm_num at h2

end TorusNonExamples

section TorusSource

open LinearMap.BilinForm.QuantumTorus

/-- The variable `A` of the source's ring `ℤ[A^{±1}]`, the Laurent polynomials over `ℤ`, as a
unit.
Catalogue: qt-not-normalized-torus-skein-bracket-l-m-t. -/
def laurentA : (LaurentPolynomial ℤ)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; exact LaurentPolynomial.T_zero
  inv_val := by rw [← LaurentPolynomial.T_add]; exact LaurentPolynomial.T_zero

/-- The source's case: over `ℤ[A^{±1}]` with `A` the variable, the generators `M = Z_{(1,0)}`
and `L = Z_{(0,1)}` of the quantum torus satisfy `L M = A² M L`, where `A²` is the Laurent
monomial of degree `2`.
Catalogue: qt-not-normalized-torus-skein-bracket-l-m-t. -/
theorem torus_L_mul_M_laurent :
    monomial (LaurentPolynomial ℤ) laurentA torusSkewForm (0, 1) *
          monomial (LaurentPolynomial ℤ) laurentA torusSkewForm (1, 0) =
        algebraMap (LaurentPolynomial ℤ) _ (LaurentPolynomial.T 2) *
          (monomial (LaurentPolynomial ℤ) laurentA torusSkewForm (1, 0) *
            monomial (LaurentPolynomial ℤ) laurentA torusSkewForm (0, 1)) := by
  have hA : ((laurentA ^ (2 : ℤ) : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      LaurentPolynomial.T 2 := by
    rw [zpow_ofNat, Units.val_pow_eq_pow_val]
    change LaurentPolynomial.T 1 ^ 2 = _
    rw [LaurentPolynomial.T_pow]
    rfl
  exact hA ▸ torus_L_mul_M (LaurentPolynomial ℤ) laurentA

/-- The source's case: over `ℤ[A^{±1}]` with `A` the variable, the generators `M = Z_{(1,0)}`
and `L = Z_{(0,1)}` of the quantum torus satisfy `L M = A² M L`, where `A²` is the Laurent
monomial of degree `2`, and for natural `l`, `m` the bracket is
`⟨l, m⟩_T = M^m L^l + M^{-m} L^{-l}`.
Catalogue: qt-not-normalized-torus-skein-bracket-l-m-t. -/
theorem normalizedTorusBracket_laurent (l m : ℕ) :
    monomial (LaurentPolynomial ℤ) laurentA torusSkewForm (0, 1) *
          monomial (LaurentPolynomial ℤ) laurentA torusSkewForm (1, 0) =
        algebraMap (LaurentPolynomial ℤ) _ (LaurentPolynomial.T 2) *
          (monomial (LaurentPolynomial ℤ) laurentA torusSkewForm (1, 0) *
            monomial (LaurentPolynomial ℤ) laurentA torusSkewForm (0, 1)) ∧
      torusOrderedBracket (LaurentPolynomial ℤ) laurentA l m =
        monomial (LaurentPolynomial ℤ) laurentA torusSkewForm (1, 0) ^ m *
            monomial (LaurentPolynomial ℤ) laurentA torusSkewForm (0, 1) ^ l +
          monomial (LaurentPolynomial ℤ) laurentA torusSkewForm (-1, 0) ^ m *
            monomial (LaurentPolynomial ℤ) laurentA torusSkewForm (0, -1) ^ l :=
  ⟨torus_L_mul_M_laurent, normalizedTorusBracket_natCast (LaurentPolynomial ℤ) laurentA l m⟩

end TorusSource

/-- `(1, ½, ½) ∈ P`: the triangle and sum inequalities are not strict.
Catalogue: qt-con-admissible-coloring-polytope-of-a-trivalent-graph. -/
theorem admissibleColoringPolytope_mem :
    (![1, 1 / 2, 1 / 2] : Fin 3 → ℝ) ∈
      admissibleColoringPolytope fun (_ : Unit) (i : Fin 3) => i := by
  have hle : ∀ e : Fin 3, (![1, 1 / 2, 1 / 2] : Fin 3 → ℝ) e ≤ 1 := by
    intro e; fin_cases e <;> norm_num [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hge : ∀ e : Fin 3, 1 / 2 ≤ (![1, 1 / 2, 1 / 2] : Fin 3 → ℝ) e := by
    intro e; fin_cases e <;> norm_num [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨fun e => ⟨by linarith [hge e], hle e⟩, fun _ => ⟨fun i => ?_, ?_⟩⟩
  · dsimp only
    linarith [hle i, hge (i + 1), hge (i + 2)]
  · norm_num [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

/-- `(1, 1, 1) ∉ P`: the sum is at most `2`.
Catalogue: qt-con-admissible-coloring-polytope-of-a-trivalent-graph. -/
theorem admissibleColoringPolytope_not_mem_sum :
    (![1, 1, 1] : Fin 3 → ℝ) ∉ admissibleColoringPolytope fun (_ : Unit) (i : Fin 3) => i := by
  intro h
  have := (h.2 ()).2
  norm_num [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at this

/-- `(1, ¼, ¼) ∉ P`: the triangle inequality.
Catalogue: qt-con-admissible-coloring-polytope-of-a-trivalent-graph. -/
theorem admissibleColoringPolytope_not_mem_triangle :
    (![1, 1 / 4, 1 / 4] : Fin 3 → ℝ) ∉
      admissibleColoringPolytope fun (_ : Unit) (i : Fin 3) => i := by
  intro h
  have := (h.2 ()).1 0
  norm_num [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at this

/-- `(1, 1, 1) ∈ Λ` (BHMV colours `0, 0, 0`) and `(1, 1, 2) ∉ Λ`.
Catalogue: qt-con-admissible-coloring-polytope-of-a-trivalent-graph. -/
theorem admissibleParityLattice_mem_not_mem :
    (![1, 1, 1] : Fin 3 → ℤ) ∈ admissibleParityLattice (fun (_ : Unit) (i : Fin 3) => i) ∧
      (![1, 1, 2] : Fin 3 → ℤ) ∉ admissibleParityLattice fun (_ : Unit) (i : Fin 3) => i := by
  refine ⟨fun _ => ⟨1, by norm_num [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]⟩,
    fun h => ?_⟩
  have := h ()
  norm_num [Int.odd_iff, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at this

section AdmissibleColoring

/-- The three triangle inequalities at a vertex say that twice each value is at most the sum of the
three, a condition that does not see the order of the triple. -/
theorem vertexTriangle_iff_two_mul_le_sum (a : Fin 3 → ℝ) :
    (∀ i : Fin 3, a i ≤ a (i + 1) + a (i + 2)) ↔ ∀ i : Fin 3, 2 * a i ≤ ∑ j, a j := by
  rw [Fin.sum_univ_three]
  constructor
  · intro h i
    have h0 : a 0 ≤ a 1 + a 2 := h 0
    have h1 : a 1 ≤ a 2 + a 0 := h 1
    have h2 : a 2 ≤ a 0 + a 1 := h 2
    fin_cases i
    · show 2 * a 0 ≤ _; linarith
    · show 2 * a 1 ≤ _; linarith
    · show 2 * a 2 ≤ _; linarith
  · intro h i
    have h0 : 2 * a 0 ≤ a 0 + a 1 + a 2 := h 0
    have h1 : 2 * a 1 ≤ a 0 + a 1 + a 2 := h 1
    have h2 : 2 * a 2 ≤ a 0 + a 1 + a 2 := h 2
    fin_cases i
    · show a 0 ≤ a 1 + a 2; linarith
    · show a 1 ≤ a 2 + a 0; linarith
    · show a 2 ≤ a 0 + a 1; linarith

/-- "In any order": listing the three edges at each vertex in another order does not change `P`.
Catalogue: qt-con-admissible-coloring-polytope-of-a-trivalent-graph. -/
theorem admissibleColoringPolytope_comp_perm {V E : Type*} (t : V → Fin 3 → E)
    (g : V → Equiv.Perm (Fin 3)) :
    admissibleColoringPolytope (fun v i => t v (g v i)) = admissibleColoringPolytope t := by
  ext τ
  refine and_congr Iff.rfl (forall_congr' fun v => ?_)
  have hs : ∑ j, τ (t v (g v j)) = ∑ j, τ (t v j) :=
    Equiv.sum_comp (g v) fun j => τ (t v j)
  have e1 := vertexTriangle_iff_two_mul_le_sum fun i => τ (t v (g v i))
  have e2 := vertexTriangle_iff_two_mul_le_sum fun i => τ (t v i)
  have e3 : (∀ i, 2 * τ (t v (g v i)) ≤ ∑ j, τ (t v j)) ↔
      ∀ i, 2 * τ (t v i) ≤ ∑ j, τ (t v j) :=
    ⟨fun h i => by simpa using h ((g v).symm i), fun h i => h (g v i)⟩
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hs
  refine and_congr ?_ (by rw [hs])
  rw [e1, e2, Fin.sum_univ_three, Fin.sum_univ_three, hs,
    ← Fin.sum_univ_three (fun j => τ (t v j))]
  exact e3

/-- "In any order", for `Λ`.
Catalogue: qt-con-admissible-coloring-polytope-of-a-trivalent-graph. -/
theorem admissibleParityLattice_comp_perm {V E : Type*} (t : V → Fin 3 → E)
    (g : V → Equiv.Perm (Fin 3)) :
    admissibleParityLattice (fun v i => t v (g v i)) = admissibleParityLattice t := by
  ext c
  refine forall_congr' fun v => ?_
  have hs : ∑ j, c (t v (g v j)) = ∑ j, c (t v j) := Equiv.sum_comp (g v) fun j => c (t v j)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hs
  rw [hs]

/-- A constant colouring `x` of a graph with a trivalent vertex lies in `P` exactly for
`0 ≤ x ≤ 2 / 3`.
Catalogue: qt-con-admissible-coloring-polytope-of-a-trivalent-graph. -/
theorem const_mem_admissibleColoringPolytope_iff {V E : Type*} [Nonempty V] (t : V → Fin 3 → E)
    (x : ℝ) : (fun _ => x) ∈ admissibleColoringPolytope t ↔ 0 ≤ x ∧ x ≤ 2 / 3 := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨v⟩ := ‹Nonempty V›
    have h3 := (h2 v).2
    have h4 := (h1 (t v 0)).1
    dsimp only at h3 h4
    exact ⟨h4, by linarith⟩
  · rintro ⟨h0, h1⟩
    exact ⟨fun _ => ⟨h0, by linarith⟩, fun _ => ⟨fun _ => by dsimp only; linarith, by
      dsimp only; linarith⟩⟩

/-- `P` is convex.
Catalogue: qt-con-admissible-coloring-polytope-of-a-trivalent-graph. -/
theorem convex_admissibleColoringPolytope {V E : Type*} (t : V → Fin 3 → E) :
    Convex ℝ (admissibleColoringPolytope t) := by
  rintro τ ⟨hτ, hτ'⟩ ρ ⟨hρ, hρ'⟩ a b ha hb hab
  refine ⟨fun e => ⟨?_, ?_⟩, fun v => ⟨fun i => ?_, ?_⟩⟩
  · have := (hτ e).1; have := (hρ e).1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
  · have h1 := (hτ e).2; have h2 := (hρ e).2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  · have h1 := (hτ' v).1 i; have h2 := (hρ' v).1 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  · have h1 := (hτ' v).2; have h2 := (hρ' v).2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith

/-- The lollipop graph (one trivalent vertex, a loop `0` through it and a stem `1`, so that the
vertex triple is `(0, 0, 1)`): its polytope is the triangle with vertices `(0, 0)`, `(1, 0)`,
`(½, 1)`.
Catalogue: qt-con-admissible-coloring-polytope-of-a-trivalent-graph. -/
theorem mem_admissibleColoringPolytope_lollipop (a b : ℝ) :
    (![a, b] : Fin 2 → ℝ) ∈
        admissibleColoringPolytope (fun _ : Unit => (![0, 0, 1] : Fin 3 → Fin 2)) ↔
      0 ≤ b ∧ b ≤ 2 * a ∧ 2 * a + b ≤ 2 := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := (h2 ()).1 2
    have h4 := (h2 ()).2
    have h5 := (h1 1).1
    have e1 : (2 : Fin 3) + 1 = 0 := rfl
    have e2 : (2 : Fin 3) + 2 = 1 := rfl
    simp only [e1, e2] at h3
    simp at h3 h4 h5
    exact ⟨h5, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun e => ?_, fun _ => ⟨fun i => ?_, ?_⟩⟩
    · fin_cases e
      · exact ⟨by show 0 ≤ a; linarith, by show a ≤ 1; linarith⟩
      · exact ⟨by show 0 ≤ b; linarith, by show b ≤ 1; linarith⟩
    · fin_cases i
      · show a ≤ a + b; linarith
      · show a ≤ b + a; linarith
      · show b ≤ a + a; linarith
    · show a + a + b ≤ 2; linarith

/-- With no trivalent vertex (every component an arc joining two univalent ends), `P` is the unit
cube: the only condition left is `0 ≤ τ ≤ 1` on every edge.
Catalogue: qt-con-admissible-coloring-polytope-of-a-trivalent-graph. -/
theorem mem_admissibleColoringPolytope_of_isEmpty {V E : Type*} [IsEmpty V] (t : V → Fin 3 → E)
    (τ : E → ℝ) : τ ∈ admissibleColoringPolytope t ↔ ∀ e, τ e ∈ Icc (0 : ℝ) 1 :=
  ⟨fun h => h.1, fun h => ⟨h, fun v => isEmptyElim v⟩⟩

/-- A tripod together with a disjoint arc (the edge `3`, at no trivalent vertex): the colouring
`(½, ½, ½, 2)` satisfies the triangle and sum conditions at the vertex and is not in `P`, since
its value on the arc exceeds `1`.
Catalogue: qt-con-admissible-coloring-polytope-of-a-trivalent-graph. -/
theorem admissibleColoringPolytope_not_mem_box :
    (![1 / 2, 1 / 2, 1 / 2, 2] : Fin 4 → ℝ) ∉
      admissibleColoringPolytope fun (_ : Unit) (i : Fin 3) => i.castSucc := by
  intro h
  have h3 := (h.1 3).2
  norm_num [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h3

/-- For the lollipop graph, `Λ` consists of the colourings that are odd on the stem.
Catalogue: qt-con-admissible-coloring-polytope-of-a-trivalent-graph. -/
theorem mem_admissibleParityLattice_lollipop (c : Fin 2 → ℤ) :
    c ∈ admissibleParityLattice (fun _ : Unit => (![0, 0, 1] : Fin 3 → Fin 2)) ↔
      Odd (c 1) := by
  have key : Odd (c 0 + c 0 + c 1) ↔ Odd (c 1) := by
    rw [Int.odd_add', ← two_mul]
    simp
  exact ⟨fun h => key.1 (h ()), fun h _ => key.2 h⟩

/-- `Λ` is a translate of the group of colourings with even vertex sums.
Catalogue: qt-con-admissible-coloring-polytope-of-a-trivalent-graph. -/
theorem add_mem_admissibleParityLattice_iff {V E : Type*} (t : V → Fin 3 → E) {c : E → ℤ}
    (hc : c ∈ admissibleParityLattice t) (d : E → ℤ) :
    c + d ∈ admissibleParityLattice t ↔ ∀ v, Even (d (t v 0) + d (t v 1) + d (t v 2)) := by
  refine forall_congr' fun v => ?_
  have h := hc v
  have e : (c + d) (t v 0) + (c + d) (t v 1) + (c + d) (t v 2) =
      (c (t v 0) + c (t v 1) + c (t v 2)) + (d (t v 0) + d (t v 1) + d (t v 2)) := by
    simp only [Pi.add_apply]; ring
  rw [e, Int.odd_add]
  simp [h]

end AdmissibleColoring
