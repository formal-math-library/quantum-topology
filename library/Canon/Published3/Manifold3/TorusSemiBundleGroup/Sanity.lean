/-
Tests of the fundamental groups of torus semi-bundles.
-/
import Canon.Published3.Manifold3.TorusBundleGroup.Sanity
import Canon.Published3.Manifold3.TorusSemiBundleGroup
import Canon.Published3.Seifert.BorderedGroup.Sanity
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# Torus semi-bundles, tested

The boundary torus of the interval bundle over the Klein bottle is incompressible.  The order of the
first homology group of a semi-bundle is `16 |c|`, where `c` is the lower left entry of the gluing
matrix, and the group is infinite if `c = 0`.  A gluing is of Sol type exactly if its matrix has no
zero entry, and exactly if the torus bundle that covers the semi-bundle twice has an Anosov
monodromy.
-/

namespace Published3.TorusSemiBundleGroupSanity

open Matrix Multiplicative KleinBottleGroup Monoid
open BorderedGroupSanity (klein_rel exists_klein_hom)

/-- **The boundary torus is incompressible.** -/
theorem injective_boundaryHom : Function.Injective boundaryHom := by
  obtain ⟨f, hf0, hf1⟩ := exists_klein_hom (x := DihedralGroup.sr 0) (y := (DihedralGroup.r 1 :
    DihedralGroup 0)) (by simp)
  obtain ⟨k, hk0, hk1⟩ := exists_klein_hom (x := ofAdd (1 : ℤ)) (y := 1) (by simp)
  have h1 (v) : f (boundaryHom v) = .r (v.toAdd 0 : ZMod 0) := by
    change f (generator 1 ^ v.toAdd 0 * (generator 0 ^ 2) ^ v.toAdd 1) = _
    rw [map_mul, map_zpow, map_zpow, map_pow, hf0, hf1, pow_two, DihedralGroup.sr_mul_self,
      one_zpow, mul_one, DihedralGroup.r_one_zpow]
    rfl
  have h2 (v) : k (boundaryHom v) = ofAdd (2 * v.toAdd 1) := by
    change k (generator 1 ^ v.toAdd 0 * (generator 0 ^ 2) ^ v.toAdd 1) = _
    rw [map_mul, map_zpow, map_zpow, map_pow, hk0, hk1, one_zpow, one_mul, ← ofAdd_nsmul,
      ← ofAdd_zsmul]
    simp [mul_comm]
  intro v w h
  refine toAdd.injective (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · exact DihedralGroup.r.inj ((h1 v).symm.trans ((congrArg f h).trans (h1 w)))
  · have h3 := congrArg toAdd ((h2 v).symm.trans ((congrArg k h).trans (h2 w)))
    exact mul_left_cancel₀ two_ne_zero h3

variable (f : GL (Fin 2) ℤ)

/-- **The gluing**: a loop `v` on the boundary of the second half is the loop `f v` on the boundary
of the first half. -/
theorem of_boundaryHom (v : Fin 2 → ℤ) :
    (PushoutI.of (G := fun _ => KleinBottleGroup) 1 (boundaryHom (ofAdd v)) :
      TorusSemiBundleGroup f) =
    PushoutI.of (G := fun _ => KleinBottleGroup) 0 (boundaryHom (ofAdd (f.1 *ᵥ v))) :=
  (PushoutI.of_apply_eq_base (G := fun _ => KleinBottleGroup) _ 1 (ofAdd v)).trans
    (PushoutI.of_apply_eq_base (G := fun _ => KleinBottleGroup) _ 0 (ofAdd v)).symm

/-- The homomorphism from the group of the `i`-th half of the semi-bundle. -/
abbrev half (i : Fin 2) : KleinBottleGroup →* TorusSemiBundleGroup f :=
  PushoutI.of (G := fun _ => KleinBottleGroup) i

/-- A homomorphism on the boundary torus. -/
theorem map_boundaryHom {G : Type*} [Group G] (k : KleinBottleGroup →* G)
    (v : Multiplicative (Fin 2 → ℤ)) :
    k (boundaryHom v) = k (generator 1) ^ v.toAdd 0 * (k (generator 0) ^ 2) ^ v.toAdd 1 := by
  change k (generator 1 ^ v.toAdd 0 * (generator 0 ^ 2) ^ v.toAdd 1) = _
  rw [map_mul, map_zpow, map_zpow, map_pow]

/-- **The relations of the gluing**: the slopes `φ₀` and `φ₁` on the boundary of the second half
become the combinations of those on the boundary of the first half that the columns of the matrix
give. -/
theorem relations :
    half f 1 (generator 1) =
      half f 0 (generator 1) ^ f 0 0 * (half f 0 (generator 0) ^ 2) ^ f 1 0 ∧
    half f 1 (generator 0) ^ 2 =
      half f 0 (generator 1) ^ f 0 1 * (half f 0 (generator 0) ^ 2) ^ f 1 1 := by
  have h (v : Fin 2 → ℤ) : half f 1 (boundaryHom (ofAdd v)) =
      half f 0 (boundaryHom (ofAdd (f.1 *ᵥ v))) := of_boundaryHom f v
  simp only [map_boundaryHom] at h
  constructor
  · simpa [mulVec, dotProduct] using h ![1, 0]
  · simpa [mulVec, dotProduct] using h ![0, 1]

/-- Elements of a group that satisfy the relations of the two halves and of the gluing are the
values of a homomorphism. -/
theorem exists_hom {G : Type*} [Group G] {x y : Fin 2 → G} (h : ∀ i, y i * x i * y i = x i)
    (h0 : y 1 = y 0 ^ f 0 0 * (x 0 ^ 2) ^ f 1 0) (h1 : x 1 ^ 2 = y 0 ^ f 0 1 * (x 0 ^ 2) ^ f 1 1) :
    ∃ F : TorusSemiBundleGroup f →* G,
      ∀ i, F (half f i (generator 0)) = x i ∧ F (half f i (generator 1)) = y i := by
  choose k hk hk' using fun i => exists_klein_hom (h i)
  have hc : Commute (y 0) (x 0 ^ 2) := by
    rw [← hk, ← hk', ← map_pow]
    exact commute_generator.map (k 0)
  refine ⟨PushoutI.lift k ((k 1).comp boundaryHom) fun i => ?_, fun i => ⟨?_, ?_⟩⟩
  · match i with
    | 0 =>
      refine MonoidHom.ext fun v => ?_
      change k 0 (boundaryHom (ofAdd (f.1 *ᵥ v.toAdd))) = k 1 (boundaryHom v)
      rw [map_boundaryHom, map_boundaryHom, hk, hk', hk, hk', h0, h1, (hc.zpow_zpow _ _).mul_zpow,
        (hc.zpow_zpow _ _).mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
        (hc.zpow_zpow _ _).symm.mul_mul_mul_comm, ← zpow_add, ← zpow_add]
      simp [mulVec, dotProduct]
    | 1 => rfl
  · exact (PushoutI.lift_of (G := fun _ => KleinBottleGroup) _ _ _ (generator 0)).trans (hk i)
  · exact (PushoutI.lift_of (G := fun _ => KleinBottleGroup) _ _ _ (generator 1)).trans (hk' i)

/-- **Rational homology spheres**: the first Betti number of the semi-bundle is zero unless the
gluing identifies `φ₀` with itself. -/
theorem exists_hom_ne_one_iff :
    (∃ F : TorusSemiBundleGroup f →* Multiplicative ℤ, F ≠ 1) ↔ f 1 0 = 0 := by
  constructor
  · rintro ⟨F, hF⟩
    by_contra hf
    let x (i) : ℤ := (F (half f i (generator 0))).toAdd
    let y (i) : ℤ := (F (half f i (generator 1))).toAdd
    have hy (i) : y i = 0 := by
      have h : y i + x i + y i = x i := by
        simpa [x, y] using congrArg (fun z => (F (half f i z)).toAdd) klein_rel
      omega
    have h1 : y 1 = f 0 0 * y 0 + f 1 0 * (2 * x 0) := by
      simpa [x, y] using congrArg (fun z => (F z).toAdd) (relations f).1
    have h2 : 2 * x 1 = f 0 1 * y 0 + f 1 1 * (2 * x 0) := by
      simpa [x, y] using congrArg (fun z => (F z).toAdd) (relations f).2
    rw [hy, hy, mul_zero, zero_add, zero_eq_mul, or_iff_right hf] at h1
    rw [hy, h1, mul_zero, mul_zero, add_zero] at h2
    have hx (i) : x i = 0 := by
      match i with
      | 0 => omega
      | 1 => omega
    refine hF (PushoutI.hom_ext_nonempty fun i => PresentedGroup.ext fun j => toAdd.injective ?_)
    match j with
    | 0 => exact hx i
    | 1 => exact hy i
  · intro h
    obtain ⟨F, hF⟩ := exists_hom f (G := Multiplicative ℤ) (x := ![ofAdd 1, ofAdd (f 1 1)])
      (y := fun _ => 1) (by simp) (by simp [h]) (by
        refine toAdd.injective ?_
        simp [mul_comm])
    refine ⟨F, fun h => ?_⟩
    have h1 := (hF 0).1
    rw [h] at h1
    exact absurd (congrArg toAdd h1) (by simp)

/-- The relations of the first homology group of a semi-bundle, in the classes of the generators `x`
and `y` of the first half and of the second half. -/
def homologyRelations : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, -2 * f 1 0, -2 * f 1 1;
     2, 0, -f 0 0, -f 0 1;
     0, 0, 0, 2;
     0, 2, 1, 0]

theorem det_homologyRelations : (homologyRelations f).det = 16 * f 1 0 := by
  simp [homologyRelations, det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The number of elements of the group with these relations. -/
theorem card_homologyRelations (hf : f 1 0 ≠ 0) :
    Nat.card ((Fin 4 → ℤ) ⧸ LinearMap.range (homologyRelations f).mulVecLin) =
      16 * (f 1 0).natAbs := by
  have hd : (homologyRelations f).det ≠ 0 := by simp [det_homologyRelations, hf]
  have hi : Function.Injective (homologyRelations f).mulVecLin :=
    (injective_iff_map_eq_zero _).2 fun v => eq_zero_of_mulVec_eq_zero hd
  have h := Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective _ hi)
  have h1 : (LinearMap.range (homologyRelations f).mulVecLin).subtype ∘ₗ AddMonoidHom.toIntLinearMap
      (LinearEquiv.ofInjective _ hi : (Fin 4 → ℤ) →+ _) = toLin' (homologyRelations f) := rfl
  rw [h1, LinearMap.det_toLin', det_homologyRelations] at h
  rw [← h, Int.natAbs_mul]
  rfl

/-- **The first homology group** of the semi-bundle `W(f)` has the order `16 |c|`, where `c` is the
lower left entry of the matrix of `f`. -/
theorem card_abelianization (hf : f 1 0 ≠ 0) :
    Nat.card (Abelianization (TorusSemiBundleGroup f)) = 16 * (f 1 0).natAbs := by
  rw [← card_homologyRelations f hf]
  set N := LinearMap.range (homologyRelations f).mulVecLin
  let A := Additive (Abelianization (TorusSemiBundleGroup f))
  -- the classes of the generators
  let q (i : Fin 4) : (Fin 4 → ℤ) ⧸ N := N.mkQ (Pi.single i 1)
  let k (i : Fin 4) : A := .ofMul (.of (![half f 0 (generator 0), half f 0 (generator 1),
    half f 1 (generator 0), half f 1 (generator 1)] i))
  have hmk (v) : N.mkQ v = ∑ i, v i • q i := by
    simp only [q, ← map_smul, ← map_sum]
    exact congrArg _ (pi_eq_sum_univ' v)
  have hq (j) : ∑ i, homologyRelations f i j • q i = 0 := by
    have h := hmk ((homologyRelations f).mulVecLin (Pi.single j 1))
    rw [Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ _)] at h
    simpa using h.symm
  have hq0 : q 1 + q 1 = 0 := by
    simpa [homologyRelations, Fin.sum_univ_four, two_zsmul] using hq 0
  have hq1 : q 3 + q 3 = 0 := by
    simpa [homologyRelations, Fin.sum_univ_four, two_zsmul] using hq 1
  have hq2 : q 3 = f 0 0 • q 1 + f 1 0 • (2 • q 0) := by
    have h : (-2 * f 1 0) • q 0 + (-f 0 0) • q 1 + q 3 = 0 := by
      simpa [homologyRelations, Fin.sum_univ_four] using hq 2
    rw [eq_neg_of_add_eq_zero_right h]
    module
  have hq3 : 2 • q 2 = f 0 1 • q 1 + f 1 1 • (2 • q 0) := by
    have h : (-2 * f 1 1) • q 0 + (-f 0 1) • q 1 + (2 : ℤ) • q 2 = 0 := by
      simpa [homologyRelations, Fin.sum_univ_four] using hq 3
    rw [two_nsmul, ← two_zsmul, eq_neg_of_add_eq_zero_right h]
    module
  have hy : ∀ i, ![ofAdd (q 1), ofAdd (q 3)] i * ![ofAdd (q 0), ofAdd (q 2)] i *
      ![ofAdd (q 1), ofAdd (q 3)] i = ![ofAdd (q 0), ofAdd (q 2)] i := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · change q 1 + q 0 + q 1 = q 0
      rw [add_right_comm, hq0, zero_add]
    · change q 3 + q 2 + q 3 = q 2
      rw [add_right_comm, hq1, zero_add]
  obtain ⟨F, hF⟩ := exists_hom f hy hq2 hq3
  let F' : A →+ (Fin 4 → ℤ) ⧸ N := (Abelianization.lift F).toAdditiveLeft
  have hk : ∀ j, ∑ i, homologyRelations f i j • k i = 0 := by
    have h0 : k 1 + k 0 + k 1 = k 0 := by
      simpa [k] using congrArg (fun z => Additive.ofMul (Abelianization.of (half f 0 z))) klein_rel
    have h1 : k 3 + k 2 + k 3 = k 2 := by
      simpa [k] using congrArg (fun z => Additive.ofMul (Abelianization.of (half f 1 z))) klein_rel
    have h2 : k 3 = f 0 0 • k 1 + f 1 0 • (2 • k 0) := by
      simpa [k] using congrArg (fun z => Additive.ofMul (Abelianization.of z)) (relations f).1
    have h3 : 2 • k 2 = f 0 1 • k 1 + f 1 1 • (2 • k 0) := by
      simpa [k] using congrArg (fun z => Additive.ofMul (Abelianization.of z)) (relations f).2
    rw [add_right_comm, add_eq_right] at h0 h1
    rw [two_nsmul, ← two_zsmul] at h3
    intro j
    match j with
    | 0 => simpa [homologyRelations, Fin.sum_univ_four, two_zsmul] using h0
    | 1 => simpa [homologyRelations, Fin.sum_univ_four, two_zsmul] using h1
    | 2 =>
      simp [homologyRelations, Fin.sum_univ_four, h2]
      module
    | 3 =>
      simp [homologyRelations, Fin.sum_univ_four, h3]
      module
  let K : (Fin 4 → ℤ) ⧸ N →ₗ[ℤ] A := N.liftQ (Fintype.linearCombination ℤ k) <| by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
    simp only [mulVecLin_apply, mulVec, dotProduct, Finset.sum_smul, mul_comm _ (v _), mul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, hk, smul_zero, Finset.sum_const_zero]
  have hFk (i) : F' (k i) = q i := by
    match i with
    | 0 => exact (hF 0).1
    | 1 => exact (hF 0).2
    | 2 => exact (hF 1).1
    | 3 => exact (hF 1).2
  have hKq (i) : K (q i) = k i := by
    simp [K, q]
  refine Nat.card_congr (AddMonoidHom.toAddEquiv F' K.toAddMonoidHom ?_ ?_).toEquiv
  · refine AddMonoidHom.toMultiplicativeRight.injective (Abelianization.hom_ext _ _
      (PushoutI.hom_ext_nonempty fun i => PresentedGroup.ext fun j => ?_))
    match i, j with
    | 0, 0 => exact (congrArg K (hFk 0)).trans (hKq 0)
    | 0, 1 => exact (congrArg K (hFk 1)).trans (hKq 1)
    | 1, 0 => exact (congrArg K (hFk 2)).trans (hKq 2)
    | 1, 1 => exact (congrArg K (hFk 3)).trans (hKq 3)
  · refine AddMonoidHom.ext fun x => ?_
    obtain ⟨v, rfl⟩ := N.mkQ_surjective x
    change F' (K (N.mkQ v)) = N.mkQ v
    simp only [hmk, map_sum, map_zsmul, hKq, hFk]
variable {f}

/-- The determinant of a gluing. -/
theorem det_eq : f 0 0 * f 1 1 - f 0 1 * f 1 0 = 1 ∨ f 0 0 * f 1 1 - f 0 1 * f 1 0 = -1 := by
  rw [← det_fin_two]
  exact Int.isUnit_iff.1 ((isUnit_iff_isUnit_det _).1 f.isUnit)

/-- A gluing is of Sol type exactly if its matrix has no zero entry. -/
theorem isSolGluing_iff : IsSolGluing f ↔ ∀ i j, f i j ≠ 0 := by
  have hd := det_eq (f := f)
  have hu {a b : ℤ} (h : a * b = 1 ∨ a * b = -1) : (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) := by
    have h := Int.isUnit_iff.2 h
    exact ⟨Int.isUnit_iff.1 (isUnit_of_mul_isUnit_left h),
      Int.isUnit_iff.1 (isUnit_of_mul_isUnit_right h)⟩
  have h0 : ∀ j, f 0 j = 0 → f 1 j = 1 ∨ f 1 j = -1 := Fin.forall_fin_two.2
    ⟨fun h => (hu (a := f 0 1) (by rw [h] at hd; omega)).2,
      fun h => (hu (a := f 0 0) (by rw [h] at hd; omega)).2⟩
  have h1 : ∀ j, f 1 j = 0 → f 0 j = 1 ∨ f 0 j = -1 := Fin.forall_fin_two.2
    ⟨fun h => (hu (b := f 1 1) (by rw [h] at hd; omega)).1,
      fun h => (hu (b := f 1 0) (by rw [h] at hd; omega)).1⟩
  have hc (j k) : (f.1 *ᵥ Pi.single j 1) k = f k j := by simp
  constructor
  · intro h i j hij
    match i with
    | 0 =>
      rcases h0 j hij with h2 | h2
      · exact (h j 1).1 (funext (Fin.forall_fin_two.2 ⟨by simp [hc, hij], by simp [hc, h2]⟩))
      · exact (h j 1).2 (funext (Fin.forall_fin_two.2 ⟨by simp [hc, hij], by simp [hc, h2]⟩))
    | 1 =>
      rcases h1 j hij with h2 | h2
      · exact (h j 0).1 (funext (Fin.forall_fin_two.2 ⟨by simp [hc, h2], by simp [hc, hij]⟩))
      · exact (h j 0).2 (funext (Fin.forall_fin_two.2 ⟨by simp [hc, h2], by simp [hc, hij]⟩))
  · refine fun h i j => ⟨fun h2 => ?_, fun h2 => ?_⟩ <;>
      match j with
      | 0 => exact h 1 i (by rw [← hc, h2]; simp)
      | 1 => exact h 0 i (by rw [← hc, h2]; simp)

/-- The matrix with the rows `(2, 1)` and `(1, 1)` is a gluing of Sol type, the identity, which
gives the double of the interval bundle, is not. -/
theorem isSolGluing_examples :
    IsSolGluing ⟨!![2, 1; 1, 1], !![1, -1; -1, 2], by decide, by decide⟩ ∧ ¬ IsSolGluing 1 := by
  simp [isSolGluing_iff, Fin.forall_fin_two]

/-- The monodromy of the double cover, in the entries of the gluing matrix. -/
theorem isAnosovMatrix_iff {a b c d : ℤ} (hd : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    IsAnosovMatrix (!![-1, 0; 0, 1] * !![a, b; c, d] * !![-1, 0; 0, 1] *
      ((a * d - b * c) • !![d, -b; -c, a])) ↔ (a ≠ 0 ∧ b ≠ 0) ∧ c ≠ 0 ∧ d ≠ 0 := by
  have h0 : (a * d - b * c) ^ 2 = 1 := by rcases hd with h | h <;> simp [h]
  have h : !![-1, 0; 0, 1] * !![a, b; c, d] * !![-1, 0; 0, 1] *
      ((a * d - b * c) • !![d, -b; -c, a]) =
      (a * d - b * c) • !![a * d + b * c, -2 * (a * b); -2 * (c * d), a * d + b * c] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [h, TorusBundleGroupSanity.isAnosovMatrix_iff_two_lt]
  · have h1 : (a ≠ 0 ∧ b ≠ 0) ∧ c ≠ 0 ∧ d ≠ 0 ↔ a * d ≠ 0 ∧ b * c ≠ 0 := by
      rw [mul_ne_zero_iff, mul_ne_zero_iff]
      tauto
    rw [h1, trace_smul, trace_fin_two_of, smul_eq_mul, lt_abs]
    rcases hd with h | h <;> rw [h] <;> omega
  · rw [det_smul, det_fin_two_of, Fintype.card_fin]
    linear_combination ((a * d - b * c) ^ 2 + 1) * h0

/-- **The double cover**: conjugation by the generator `x` acts on the boundary torus by the matrix
`J = diag(-1, 1)`.  The torus bundle with the monodromy `J f J f⁻¹`, which covers the semi-bundle
twice, has Sol geometry exactly if the gluing is of Sol type. -/
theorem isSolGluing_iff_isAnosovMatrix : IsSolGluing f ↔
    IsAnosovMatrix (!![-1, 0; 0, 1] * f.1 * !![-1, 0; 0, 1] * (f⁻¹ : GL (Fin 2) ℤ).1) := by
  have hi : (f⁻¹ : GL (Fin 2) ℤ).1 = f.1.det • f.1.adjugate := by
    rw [coe_units_inv]
    refine inv_eq_left_inv ?_
    rw [smul_mul, adjugate_mul, smul_smul, det_fin_two]
    rcases det_eq (f := f) with h | h <;> simp [h]
  have h := isAnosovMatrix_iff (det_eq (f := f))
  rw [← eta_fin_two f.1] at h
  rw [isSolGluing_iff, hi, adjugate_fin_two, det_fin_two, h]
  simp only [Fin.forall_fin_two]

end Published3.TorusSemiBundleGroupSanity
