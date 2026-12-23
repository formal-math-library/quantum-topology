/-
Tests for `Canon.Published2.RileyGroup.Cusp`: the cusp of the figure-eight knot.
-/
import Canon.Hyperbolic.CuspCompactification
import Canon.Lemmas.Hyperbolic.CuspBound
import Canon.Lemmas.Hyperbolic.LiftedHolonomy
import Canon.Published2.Cusp.Parabolic.Sanity
import Canon.Published2.Cusp.PreciselyInvariant
import Canon.Published2.FigureEightGroup
import Canon.Published2.RileyGroup.Cusp
import Canon.Published2.RileyGroup.Isometries.Sanity

/-!
# Tests for the cusp of the figure-eight knot

* The translation of the longitude is `±2 √3 i`, and the curve `p m + q l` has the length
  `√(p² + 12 q²)` on the horosphere at the height one.
* The meridian belongs to the matrix `A`, and the longitude to the word `b a⁻¹ b⁻¹ a² b⁻¹ a⁻¹ b`,
  the longitude of `FigureEightGroup`.
* The peripheral isometries are the elements of Riley's group that fix the point `∞`.
* The horoball above the height one is precisely invariant under them, and no larger one is.
-/

namespace Published2.RileyGroup.CuspSanity

open Hyperbolic Matrix
open scoped MatrixGroups OnePoint

/-! ### The translation of the longitude -/

/-- Its square is `-12`. -/
theorem longitude_sq {σ : ℂ} (hσ : IsPrimitiveRoot σ 3) : longitude σ ^ 2 = -12 := by
  rw [longitude]
  linear_combination 16 * (Sanity.isPrimitiveRoot_iff σ).1 hσ

/-- Its value for the cube root of unity in the upper half-plane. -/
theorem longitude_value : longitude ((-1 + √3 * Complex.I) / 2) = 2 * √3 * Complex.I := by
  rw [longitude]
  ring

/-- It is purely imaginary, so the longitude is perpendicular to the meridian. -/
theorem longitude_re {σ : ℂ} (hσ : IsPrimitiveRoot σ 3) : (longitude σ).re = 0 := by
  have h := longitude_sq hσ
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [sq] at hre him
  have h2 : (longitude σ).re * (longitude σ).im = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h0 | h0
  · exact h0
  · rw [h0] at hre
    nlinarith [mul_self_nonneg (longitude σ).re]

/-- The length of the translation by `p + q (2 + 4 σ)`. -/
theorem norm_add_mul_longitude {σ : ℂ} (hσ : IsPrimitiveRoot σ 3) (p q : ℤ) :
    ‖(p + q * longitude σ : ℂ)‖ = √(p ^ 2 + 12 * q ^ 2) := by
  have h := congrArg Complex.re (longitude_sq hσ)
  simp [sq, longitude_re hσ] at h
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  congr 1
  simp [longitude_re hσ]
  linear_combination (q : ℝ) ^ 2 * h

/-! ### The peripheral isometries -/

/-- The entries of the matrix of a translation. -/
theorem coe_translationMatrix (w : ℂ) :
    (translationMatrix w : Matrix (Fin 2) (Fin 2) ℂ) = !![1, w; 0, 1] := rfl

/-- They are translations of the upper half-space. -/
theorem peripheral_eq (σ : ℂ) (p q : ℤ) :
    peripheral σ (.ofAdd (p, q)) = moebius (translationMatrix (p + q * longitude σ)) := by
  change moebius (1 * translationMatrix _ * 1⁻¹) = _
  rw [one_mul, inv_one, mul_one]
  rfl

/-- They move the points horizontally. -/
theorem peripheral_apply (σ : ℂ) (p q : ℤ) (x : UpperHalfSpace) :
    peripheral σ (.ofAdd (p, q)) x =
      UpperHalfSpace.mk (x.z + ((p : ℂ) + q * longitude σ)) x.t x.t_pos := by
  rw [peripheral_eq, moebius_translationMatrix]
  rfl

/-- On the horosphere at the height one the curve `p m + q l` has the length `√(p² + 12 q²)`. -/
theorem horosphericalDist_peripheral {σ : ℂ} (hσ : IsPrimitiveRoot σ 3) (p q : ℤ) (z : ℂ) :
    Parabolic.horosphericalDist (UpperHalfSpace.mk z 1 one_pos)
      (peripheral σ (.ofAdd (p, q)) (UpperHalfSpace.mk z 1 one_pos)) = √(p ^ 2 + 12 * q ^ 2) := by
  rw [peripheral_apply, ← norm_add_mul_longitude hσ]
  refine (ParabolicTests.horosphericalDist_mk _ _ one_pos).trans ?_
  rw [div_one]
  exact dist_self_add_right _ _

/-- The meridian belongs to the matrix `A`. -/
theorem peripheral_meridian (σ : ℂ) : peripheral σ (.ofAdd (1, 0)) = moebius meridian := by
  rw [peripheral_eq]
  simp [translationMatrix, meridian]

/-- The longitude belongs to the word `b a⁻¹ b⁻¹ a² b⁻¹ a⁻¹ b`. -/
theorem peripheral_longitude {σ : ℂ} (hσ : IsPrimitiveRoot σ 3) :
    let A := moebius meridian
    let B := moebius (secondMeridian σ)
    peripheral σ (.ofAdd (0, 1)) = B * A⁻¹ * B⁻¹ * A ^ 2 * B⁻¹ * A⁻¹ * B := by
  intro A B
  have h := (Sanity.isPrimitiveRoot_iff σ).1 hσ
  have hW : secondMeridian σ * meridian⁻¹ * (secondMeridian σ)⁻¹ * meridian ^ 2 *
      (secondMeridian σ)⁻¹ * meridian⁻¹ * secondMeridian σ = -translationMatrix (longitude σ) := by
    ext i j
    simp only [sq, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.SpecialLinearGroup.coe_neg, Sanity.coe_meridian, Sanity.coe_secondMeridian,
      coe_translationMatrix, adjugate_fin_two_of, mul_fin_two, longitude]
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination (2 - 2 * σ) * h
    · linear_combination 2 * h
    · linear_combination 2 * σ ^ 2 * h
    · linear_combination (2 - 2 * σ) * h
  rw [peripheral_eq, ← moebius_neg]
  simp only [A, B, ← map_inv, ← map_pow, ← map_mul, hW]
  simp

/-- The group of the knot acts with its generators `a` and `b` as `A` and `B`, and its longitude is
then the translation by `2 + 4 σ`. -/
theorem exists_hom_longitude {σ : ℂ} (hσ : IsPrimitiveRoot σ 3) :
    ∃ φ : FigureEightGroup →* (UpperHalfSpace ≃ᵢ UpperHalfSpace),
      φ FigureEightGroup.a = moebius meridian ∧ φ FigureEightGroup.b = moebius (secondMeridian σ) ∧
        φ FigureEightGroup.longitude = peripheral σ (.ofAdd (0, 1)) := by
  have hr : ∀ r ∈ ({FigureEightGroup.relator} : Set (FreeGroup (Fin 2))),
      FreeGroup.lift ![moebius meridian, moebius (secondMeridian σ)] r = 1 := by
    rintro r rfl
    rw [FigureEightGroup.relator, map_mul, map_inv, mul_inv_eq_one]
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, cons_val_zero, cons_val_one]
    simp only [← map_mul, ← map_inv]
    refine congrArg moebius ?_
    simpa [mul_assoc] using (congrArg (meridian * · * secondMeridian σ)
      (mul_inv_eq_iff_eq_mul.1 ((Sanity.relation_iff σ).2 hσ))).symm
  obtain ⟨φ, ha, hb⟩ : ∃ φ : FigureEightGroup →* (UpperHalfSpace ≃ᵢ UpperHalfSpace),
      φ FigureEightGroup.a = moebius meridian ∧ φ FigureEightGroup.b = moebius (secondMeridian σ) :=
    ⟨PresentedGroup.toGroup hr, PresentedGroup.toGroup.of hr, PresentedGroup.toGroup.of hr⟩
  refine ⟨φ, ha, hb, ?_⟩
  rw [peripheral_longitude hσ, FigureEightGroup.longitude]
  simp only [map_mul, map_inv, map_pow, ha, hb]

/-! ### The stabiliser of the cusp -/

/-- The homomorphism from the group of the knot to the isometries of hyperbolic 3-space. -/
noncomputable def knotHom {σ : ℂ} (h : σ ^ 2 + σ + 1 = 0) :
    FigureEightPresentation.Grp →* (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
  moebius.comp ((Matrix.SpecialLinearGroup.map (Sanity.toComplex h)).comp
    FigureEightPresentation.Faithful.hom)

/-- Its range is the Kleinian group of the knot. -/
theorem range_knotHom {σ : ℂ} (h : σ ^ 2 + σ + 1 = 0) : (knotHom h).range = kleinianGroup σ := by
  have hA : knotHom h (.of 0) = moebius meridian := by
    rw [← Sanity.map_matA h]
    exact congrArg (fun g => moebius (Matrix.SpecialLinearGroup.map (Sanity.toComplex h) g))
      (FigureEightPresentation.lift_a _ _ _)
  have hB : knotHom h (.of 1) = moebius (secondMeridian σ) := by
    rw [← Sanity.map_matB h]
    exact congrArg (fun g => moebius (Matrix.SpecialLinearGroup.map (Sanity.toComplex h) g))
      (FigureEightPresentation.lift_b _ _ _)
  rw [MonoidHom.range_eq_map, ← PresentedGroup.closure_range_of, MonoidHom.map_closure,
    ← Set.range_comp, kleinianGroup]
  congr 1
  ext g
  simp only [Set.mem_range, Fin.exists_fin_two, Function.comp_apply, hA, hB, Set.mem_insert_iff,
    Set.mem_singleton_iff, eq_comm]

/-- An element of the group of the knot whose matrix is upper triangular is peripheral. -/
theorem mem_peripheral_of_apply_eq_zero {k : FigureEightPresentation.Grp}
    (hk : FigureEightPresentation.Faithful.hom k 1 0 = 0) :
    k ∈ FigureEightPresentation.Faithful.peripheral := by
  open FigureEightPresentation.Faithful in
  have hd : nrm (hom k 0 0) = 1 := by
    have h1 := congrArg nrm (det_eq (hom k))
    rw [hk, mul_zero, sub_zero, nrm_mul] at h1
    exact Int.eq_one_of_mul_eq_one_right (nrm_nonneg _) h1
  have hc : column k = hom k 0 0 • column 1 := by
    simp [column, hk]
  have hg : (k : Coset) = ((1 : FigureEightPresentation.Grp) : Coset) := by
    rw [← cosetOver_column k, ← cosetOver_column 1, hc]
    refine ((cosetOver_spec 0).1 _ ⟨(0, 1), ?_⟩ ?_).2 _ hd
    · simp [Adj, det2, column, nrm, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    · simp [column, nrm]
  simpa using QuotientGroup.eq.1 hg.symm

/-- The peripheral isometries lie in the Kleinian group. -/
theorem peripheral_mem {σ : ℂ} (hσ : IsPrimitiveRoot σ 3) (x : Multiplicative (ℤ × ℤ)) :
    peripheral σ x ∈ kleinianGroup σ := by
  have hA : moebius meridian ∈ kleinianGroup σ := Subgroup.subset_closure (Or.inl rfl)
  have hB : moebius (secondMeridian σ) ∈ kleinianGroup σ := Subgroup.subset_closure (Or.inr rfl)
  have hl : peripheral σ (.ofAdd (0, 1)) ∈ kleinianGroup σ := by
    rw [peripheral_longitude hσ]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem hB (inv_mem hA)) (inv_mem hB))
      (pow_mem hA 2)) (inv_mem hB)) (inv_mem hA)) hB
  have hx : x = Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) ^ x.toAdd.1 *
      Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)) ^ x.toAdd.2 := by
    rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
    simp
  rw [hx, map_mul, map_zpow, map_zpow, peripheral_meridian]
  exact mul_mem (zpow_mem hA _) (zpow_mem hl _)

/-- The peripheral elements of the group of the knot give the peripheral isometries. -/
theorem knotHom_shift {σ : ℂ} (h : σ ^ 2 + σ + 1 = 0) (n m : ℤ) :
    knotHom h (FigureEightPresentation.Faithful.shift n m) = peripheral σ (.ofAdd (n, -m)) := by
  obtain ⟨h10, h11, h01, h00⟩ := FigureEightPresentation.Faithful.isShift_shift n m
  rw [peripheral_eq, knotHom, MonoidHom.comp_apply, MonoidHom.comp_apply]
  have ht : Sanity.toComplex h (FigureEightPresentation.Faithful.translation n m) =
      n + ((-m : ℤ) : ℂ) * longitude σ := by
    rw [Sanity.toComplex_apply, FigureEightPresentation.Faithful.translation, longitude]
    push_cast
    ring
  rcases h00 with h00 | h00
  · congr 1
    ext i j
    rw [coe_translationMatrix]
    fin_cases i <;> fin_cases j <;> simp [h10, h11, h01, h00, ht]
  · rw [← moebius_neg]
    congr 1
    ext i j
    rw [coe_translationMatrix]
    fin_cases i <;> fin_cases j <;> simp [h10, h11, h01, h00, ht]

/-- **The peripheral isometries are the elements of the Kleinian group of the knot that fix the
point `∞`.** -/
theorem mem_range_peripheral_iff {σ : ℂ} (hσ : IsPrimitiveRoot σ 3) (g : SL(2, ℂ)) :
    moebius g ∈ (peripheral σ).range ↔
      moebius g ∈ kleinianGroup σ ∧ moebiusAtInfinity g ∞ = ∞ := by
  have h := (Sanity.isPrimitiveRoot_iff σ).1 hσ
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨hx ▸ peripheral_mem hσ x, OnePoint.smul_infty_eq_self_iff.2 ?_⟩
    change peripheral σ (.ofAdd (x.toAdd.1, x.toAdd.2)) = moebius g at hx
    rw [peripheral_eq] at hx
    rcases eq_or_eq_neg_of_moebius_eq hx.symm with rfl | rfl <;> simp [coe_translationMatrix]
  · rintro ⟨hg, hinf⟩
    rw [← range_knotHom h] at hg
    obtain ⟨k, hk⟩ := hg
    have hinf' : g 1 0 = 0 := OnePoint.smul_infty_eq_self_iff.1 hinf
    have h10 : FigureEightPresentation.Faithful.hom k 1 0 = 0 := by
      apply Sanity.toComplex_injective h
      rw [map_zero]
      rcases eq_or_eq_neg_of_moebius_eq hk with h' | h'
      · simpa [hinf'] using congrArg (fun g : SL(2, ℂ) => g 1 0) h'
      · simpa [hinf'] using congrArg (fun g : SL(2, ℂ) => g 1 0) h'
    obtain ⟨n, m, rfl⟩ := mem_peripheral_of_apply_eq_zero h10
    rw [← hk, knotHom_shift]
    exact ⟨_, rfl⟩

/-- Different curves on the peripheral torus give different isometries. -/
theorem peripheral_injective {σ : ℂ} (hσ : IsPrimitiveRoot σ 3) :
    Function.Injective (peripheral σ) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have h := horosphericalDist_peripheral hσ x.toAdd.1 x.toAdd.2 0
  change Parabolic.horosphericalDist _ (peripheral σ x _) = _ at h
  rw [hx] at h
  simp only [Parabolic.horosphericalDist, IsometryEquiv.coe_one, id_eq, dist_self, zero_div,
    Real.sinh_zero, mul_zero] at h
  have h0 : ((x.toAdd.1 ^ 2 + 12 * x.toAdd.2 ^ 2 : ℤ) : ℝ) ≤ 0 := by
    push_cast
    exact Real.sqrt_eq_zero'.1 h.symm
  have h1 : x.toAdd.1 ^ 2 + 12 * x.toAdd.2 ^ 2 ≤ 0 := by exact_mod_cast h0
  have hp : x.toAdd.1 = 0 := by nlinarith [sq_nonneg x.toAdd.1, sq_nonneg x.toAdd.2]
  have hq : x.toAdd.2 = 0 := by nlinarith [sq_nonneg x.toAdd.1, sq_nonneg x.toAdd.2]
  exact Prod.ext hp hq

/-! ### The maximal cusp -/

/-- If an element of the group does not fix `∞`, then the lower left entry of its matrix has at
least the absolute value one. -/
theorem one_le_norm_apply {σ : ℂ} (hσ : IsPrimitiveRoot σ 3) {g : SL(2, ℂ)}
    (hg : moebius g ∈ kleinianGroup σ) (h : g 1 0 ≠ 0) : 1 ≤ ‖g 1 0‖ := by
  obtain ⟨m, n, hmn⟩ := Sanity.entries_mem hσ ((IsometriesSanity.moebius_mem_iff σ g).1 hg) 1 0
  have h4 : ((4 * m - 2 * n : ℤ) : ℂ) + n * longitude σ = 4 * g 1 0 := by
    rw [hmn, longitude]
    push_cast
    ring
  have hn := norm_add_mul_longitude hσ (4 * m - 2 * n) n
  rw [h4, norm_mul, Complex.norm_ofNat] at hn
  have hsq : ‖g 1 0‖ ^ 2 = ((m ^ 2 - m * n + n ^ 2 : ℤ) : ℝ) := by
    have h2 : (4 * ‖g 1 0‖) ^ 2 = ((4 * m - 2 * n : ℤ) : ℝ) ^ 2 + 12 * n ^ 2 := by
      rw [hn, Real.sq_sqrt (by positivity)]
    push_cast at h2 ⊢
    linarith
  have hpos : 0 < ‖g 1 0‖ ^ 2 := by positivity
  rw [hsq] at hpos
  have h1 : (1 : ℤ) ≤ m ^ 2 - m * n + n ^ 2 := by exact_mod_cast hpos
  have h2 : (1 : ℝ) ≤ ‖g 1 0‖ ^ 2 := by
    rw [hsq]
    exact_mod_cast h1
  exact (one_le_sq_iff₀ (norm_nonneg _)).1 h2

open scoped Pointwise

/-- The horoball above the height one is precisely invariant under the peripheral isometries, so its
quotient is an embedded neighbourhood of the cusp. -/
theorem isPreciselyInvariant_horoball {σ : ℂ} (hσ : IsPrimitiveRoot σ 3) :
    IsPreciselyInvariant (G := kleinianGroup σ)
      (fun _ : Unit => (peripheral σ).range.subgroupOf (kleinianGroup σ))
      fun _ => {x : UpperHalfSpace | 1 < x.t} where
  smul_eq _ := by
    rintro ⟨_, _⟩ ⟨x, rfl⟩
    have key : ∀ x y, (peripheral σ x y).t = y.t := fun x y => by
      change (peripheral σ (.ofAdd (x.toAdd.1, x.toAdd.2)) y).t = y.t
      rw [peripheral_apply, UpperHalfSpace.mk_t]
    ext y
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    change 1 < ((peripheral σ x)⁻¹ y).t ↔ 1 < y.t
    rw [← map_inv, key]
  disjoint_smul _ := by
    rintro ⟨γ, hγ⟩ hp
    obtain ⟨g, -, rfl⟩ := IsometriesSanity.exists_moebius_eq hγ
    have hc : g 1 0 ≠ 0 := fun h =>
      hp ((mem_range_peripheral_iff hσ g).2 ⟨hγ, OnePoint.smul_infty_eq_self_iff.2 h⟩)
    have hn := one_le_norm_apply hσ hγ hc
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ (hgy : 1 < (g • y).t)
    rw [smul_t_eq] at hgy
    have hy' : 1 < y.t := hy
    have h1 : 1 ≤ Complex.normSq (g 1 0) := by
      rw [Complex.normSq_eq_norm_sq]
      exact one_le_pow₀ hn
    have h2 := Complex.normSq_nonneg (g 1 0 * y.z + g 1 1)
    rw [lt_div_iff₀ (by nlinarith)] at hgy
    nlinarith
  disjoint_smul_of_ne _ _ h := absurd rfl h

/-- No larger horoball about `∞` is precisely invariant under any subgroup: the matrix `B` makes it
meet itself. -/
theorem not_isPreciselyInvariant_horoball {σ : ℂ} (hσ : IsPrimitiveRoot σ 3) {c : ℝ} (hc0 : 0 < c)
    (hc : c < 1) (J : Unit → Subgroup (kleinianGroup σ)) :
    ¬IsPreciselyInvariant J fun _ => {x : UpperHalfSpace | c < x.t} := by
  intro h
  have h0 : σ ≠ 0 := hσ.ne_zero (by norm_num)
  have h1 : Complex.normSq σ = 1 := by
    rw [Complex.normSq_eq_norm_sq, hσ.norm'_eq_one (by norm_num), one_pow]
  let B : kleinianGroup σ := ⟨moebius (secondMeridian σ), Subgroup.subset_closure (Or.inr rfl)⟩
  have hB : ∀ x : UpperHalfSpace, (B • x).t = x.t / (Complex.normSq (1 - σ * x.z) + x.t ^ 2) := by
    intro x
    refine (smul_t_eq (secondMeridian σ) x).trans ?_
    rw [Sanity.coe_secondMeridian]
    simp [h1, neg_add_eq_sub]
  let x : UpperHalfSpace := UpperHalfSpace.mk σ⁻¹ 1 one_pos
  let y : UpperHalfSpace := UpperHalfSpace.mk 0 c⁻¹ (inv_pos.2 hc0)
  have hx : x ∈ {x : UpperHalfSpace | c < x.t} := hc
  have hy : y ∈ {x : UpperHalfSpace | c < x.t} := hc.trans ((one_lt_inv₀ hc0).2 hc)
  have hJ : B ∈ J () := by
    by_contra hJ
    refine Set.disjoint_left.1 (h.disjoint_smul () B hJ) (Set.smul_mem_smul_set hx) ?_
    change c < (B • x).t
    rw [hB]
    simpa [x, h0] using hc
  have hBy : c < (B • y).t := (h.smul_eq () B hJ).subset (Set.smul_mem_smul_set hy)
  have e : (B • y).t = c / (c ^ 2 + 1) := by
    rw [hB]
    simp [y]
    field_simp
  rw [e, lt_div_iff₀ (by positivity)] at hBy
  nlinarith [pow_pos hc0 3]

end Published2.RileyGroup.CuspSanity
