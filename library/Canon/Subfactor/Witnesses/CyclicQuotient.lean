import Canon.Subfactor.Witnesses.SubgroupIndex
import Canon.Lemmas.Subfactor.CyclicGrading
import Canon.Lemmas.VonNeumann.SimpleFactor
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# A crossed product by a cyclic group from a character of order `n`

Let `χ` be a character of a group `G`, with values in the unit circle, and `Λ` its kernel. The
operator on `ℓ²(G)` that multiplies the coordinate at `k` by `χ k` (`GroupVonNeumann.phaseOp`)
is invertible, and conjugation by it is an automorphism of the group von Neumann algebra `L(G)`
(`GroupVonNeumann.phaseAut`), which multiplies the left translation by `g` by `χ g`. Its fixed
points are the von Neumann algebra `L(Λ)` of the kernel (`GroupVonNeumann.mem_groupVN_ker_iff`).

If the values of `χ` are `n`-th roots of unity and `χ γ` is a primitive one, then `L(G)` is the
crossed product of `L(Λ)` by the cyclic group of order `n`, in the following algebraic form: the
powers `u ^ c` of the left translation `u` by `γ` are units that normalise `L(Λ)`, the algebra
`L(G)` is the direct sum of the subspaces `L(Λ) u ^ c`, `c < n`, and the Jones index of `L(Λ)` in
`L(G)` is `n`. When every nontrivial element of `G` has infinitely many conjugates under `Λ`,
only the scalars of `L(G)` commute with `L(Λ)`.

The example is the affine group of the rational line, with the character that sends the map
`x ↦ a x + b` to `exp (2 π i v / n)`, where `v` is the `2`-adic valuation of `a`; its kernel is
the subgroup `GroupVonNeumann.valAffine n`.

The file only provides examples and lemmas; it defines no notion of the library.

## Main results

* `GroupVonNeumann.mem_groupVN_ker_iff`: the von Neumann algebra of the kernel of a character is
  the fixed point algebra of the conjugation by the operator of the character.
* `GroupVonNeumann.exists_eq_sum_mul_leftRegularUnit_pow`,
  `GroupVonNeumann.eq_zero_of_sum_mul_leftRegularUnit_pow_eq_zero` and
  `GroupVonNeumann.leftRegularUnit_pow_mul_mul_inv_mem`: the crossed product structure.
* `GroupVonNeumann.jonesIndex_groupVN_ker`: the index.
* `GroupVonNeumann.ker_affineCharacter` and
  `GroupVonNeumann.isPrimitiveRoot_affineCharacter_homothety_two`: the example.
-/

open scoped ENNReal ComplexConjugate InnerProductSpace

namespace GroupVonNeumann

section Phase

/-- Multiplying the coordinates by numbers of modulus one keeps a sequence square-summable. -/
theorem memℓp_two_circle_mul {ι : Type*} (χ : ι → Circle) (f : GroupL2 ι) :
    Memℓp (fun k => (χ k : ℂ) * f k) 2 := by
  refine (lp.memℓp f).mono' (fun k => ?_)
  rw [norm_mul, Circle.norm_coe, one_mul]

variable {G : Type*} [Group G]

/-- Multiplication of the coordinates by a character, as a linear map. -/
noncomputable def phaseLin (χ : G →* Circle) : GroupL2 G →ₗ[ℂ] GroupL2 G where
  toFun f := ⟨fun k => (χ k : ℂ) * f k, memℓp_two_circle_mul χ f⟩
  map_add' f g := by
    ext k
    show (χ k : ℂ) * (f + g) k = (χ k : ℂ) * f k + (χ k : ℂ) * g k
    rw [lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' c f := by
    ext k
    show (χ k : ℂ) * (c • f) k = c • ((χ k : ℂ) * f k)
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- Multiplication of the coordinates by a character does not increase the norm. -/
theorem norm_phaseLin_le (χ : G →* Circle) (f : GroupL2 G) : ‖phaseLin χ f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul]
  refine lp.norm_mono (by norm_num) (fun k => ?_)
  show ‖(χ k : ℂ) * f k‖ ≤ ‖f k‖
  rw [norm_mul, Circle.norm_coe, one_mul]

/-- The operator on `ℓ²(G)` that multiplies the coordinate at `k` by the value `χ k` of a
character `χ` of `G`. -/
noncomputable def phaseOp (χ : G →* Circle) : GroupL2 G →L[ℂ] GroupL2 G :=
  (phaseLin χ).mkContinuous 1 (norm_phaseLin_le χ)

/-- Coordinates of the image under the operator of a character. -/
theorem phaseOp_apply (χ : G →* Circle) (f : GroupL2 G) (k : G) :
    phaseOp χ f k = (χ k : ℂ) * f k := rfl

/-- The operator of the trivial character is the identity. -/
theorem phaseOp_one : phaseOp (1 : G →* Circle) = 1 := by
  ext f k
  show phaseOp 1 f k = f k
  rw [phaseOp_apply, MonoidHom.one_apply, Circle.coe_one, one_mul]

/-- The operator of a product of characters. -/
theorem phaseOp_mul (χ χ' : G →* Circle) : phaseOp χ * phaseOp χ' = phaseOp (χ * χ') := by
  ext f k
  show phaseOp χ (phaseOp χ' f) k = phaseOp (χ * χ') f k
  rw [phaseOp_apply, phaseOp_apply, phaseOp_apply, MonoidHom.mul_apply, Circle.coe_mul, mul_assoc]

/-- The operator of the inverse character is a right inverse. -/
theorem phaseOp_mul_phaseOp_inv (χ : G →* Circle) : phaseOp χ * phaseOp χ⁻¹ = 1 := by
  rw [phaseOp_mul, mul_inv_cancel, phaseOp_one]

/-- The operator of the inverse character is a left inverse. -/
theorem phaseOp_inv_mul_phaseOp (χ : G →* Circle) : phaseOp χ⁻¹ * phaseOp χ = 1 := by
  rw [phaseOp_mul, inv_mul_cancel, phaseOp_one]

/-- The operator of a character `χ` commutes with the left translation by `g` up to the
scalar `χ g`. -/
theorem phaseOp_mul_leftRegular (χ : G →* Circle) (g : G) :
    phaseOp χ * leftRegular G g = (χ g : ℂ) • (leftRegular G g * phaseOp χ) := by
  ext f k
  show phaseOp χ (leftRegular G g f) k = ((χ g : ℂ) • leftRegular G g (phaseOp χ f)) k
  rw [lp.coeFn_smul, Pi.smul_apply, phaseOp_apply, leftRegular_apply, leftRegular_apply,
    phaseOp_apply, smul_eq_mul, ← mul_assoc, ← Circle.coe_mul, ← map_mul, mul_inv_cancel_left]

/-- The operator of a character commutes with the left translations by the elements of its
kernel. -/
theorem phaseOp_mul_leftRegular_of_mem_ker (χ : G →* Circle) {g : G} (hg : g ∈ χ.ker) :
    phaseOp χ * leftRegular G g = leftRegular G g * phaseOp χ := by
  rw [phaseOp_mul_leftRegular, MonoidHom.mem_ker.1 hg, Circle.coe_one, one_smul]

/-- A left translation commutes with the operator of a character up to a scalar, with inverse
scalars for a character and its inverse. -/
theorem exists_leftRegular_mul_phaseOp (χ : G →* Circle) (g : G) :
    ∃ c c' : ℂ, c * c' = 1 ∧ leftRegular G g * phaseOp χ = c • (phaseOp χ * leftRegular G g) ∧
      leftRegular G g * phaseOp χ⁻¹ = c' • (phaseOp χ⁻¹ * leftRegular G g) := by
  have h1 : ((χ g : ℂ))⁻¹ * (χ g : ℂ) = 1 := inv_mul_cancel₀ (Circle.coe_ne_zero _)
  refine ⟨((χ g : ℂ))⁻¹, (χ g : ℂ), h1, ?_, ?_⟩
  · rw [phaseOp_mul_leftRegular, smul_smul, h1, one_smul]
  · rw [phaseOp_mul_leftRegular, smul_smul, MonoidHom.inv_apply, Circle.coe_inv,
      mul_inv_cancel₀ (Circle.coe_ne_zero _), one_smul]

/-- Conjugation by the operator of a character maps `L(G)` to itself. -/
theorem phaseOp_mul_mul_phaseOp_inv_mem (χ : G →* Circle) {x : GroupL2 G →L[ℂ] GroupL2 G}
    (hx : x ∈ groupVN (⊤ : Subgroup G)) :
    phaseOp χ * x * phaseOp χ⁻¹ ∈ groupVN (⊤ : Subgroup G) := by
  rw [mem_groupVN_iff] at hx ⊢
  intro y hy
  have hW := phaseOp_mul_phaseOp_inv χ
  have hW' := phaseOp_inv_mul_phaseOp χ
  have hy' : ∀ h ∈ (⊤ : Subgroup G), leftRegular G h * (phaseOp χ⁻¹ * y * phaseOp χ) =
      phaseOp χ⁻¹ * y * phaseOp χ * leftRegular G h := by
    intro h hh
    obtain ⟨c, c', hc, e, e'⟩ := exists_leftRegular_mul_phaseOp χ h
    calc leftRegular G h * (phaseOp χ⁻¹ * y * phaseOp χ)
        = (leftRegular G h * phaseOp χ⁻¹) * y * phaseOp χ := by simp only [mul_assoc]
      _ = c' • (phaseOp χ⁻¹ * (leftRegular G h * y) * phaseOp χ) := by
        rw [e']
        simp only [smul_mul_assoc, mul_assoc]
      _ = c' • (phaseOp χ⁻¹ * y * (leftRegular G h * phaseOp χ)) := by
        rw [hy h hh]
        simp only [mul_assoc]
      _ = phaseOp χ⁻¹ * y * phaseOp χ * leftRegular G h := by
        rw [e, mul_smul_comm, smul_smul, mul_comm c' c, hc, one_smul]
        simp only [mul_assoc]
  have h1 := hx _ hy'
  have h3 := congrArg (fun t => phaseOp χ * t * phaseOp χ⁻¹) h1
  have hs : ∀ t : GroupL2 G →L[ℂ] GroupL2 G, phaseOp χ * (phaseOp χ⁻¹ * t) = t := fun t => by
    rw [← mul_assoc, hW, one_mul]
  simp only [mul_assoc, hs, hW, mul_one] at h3
  simpa only [mul_assoc] using h3

/-- The operator of a character fixes the basis vector at `1`. -/
theorem phaseOp_delta_one (χ : G →* Circle) : phaseOp χ (delta (1 : G)) = delta 1 := by
  ext k
  rw [phaseOp_apply]
  by_cases hk : k = 1
  · subst hk
    rw [map_one, Circle.coe_one, one_mul]
  · rw [delta_apply_ne hk, mul_zero]

/-- The von Neumann algebra of the kernel of a character `χ` is the fixed point algebra of the
conjugation by the operator of `χ`: an operator is in it exactly when it is in `L(G)` and
commutes with the operator of `χ`. -/
theorem mem_groupVN_ker_iff {χ : G →* Circle} {x : GroupL2 G →L[ℂ] GroupL2 G} :
    x ∈ groupVN χ.ker ↔ x ∈ groupVN (⊤ : Subgroup G) ∧ phaseOp χ * x = x * phaseOp χ := by
  constructor
  · intro hx
    refine ⟨groupVN_mono le_top hx, ?_⟩
    rw [mem_groupVN_iff] at hx
    exact hx (phaseOp χ) (fun h hh => (phaseOp_mul_leftRegular_of_mem_ker χ hh).symm)
  · rintro ⟨hxG, hW⟩
    refine (mem_groupVN_iff_of_mem_top hxG).mpr fun g hg => ?_
    have h1 : phaseOp χ (x (delta 1)) = x (delta 1) := by
      have h : phaseOp χ (x (delta 1)) = x (phaseOp χ (delta 1)) :=
        congrArg (fun T : GroupL2 G →L[ℂ] GroupL2 G => T (delta 1)) hW
      rwa [phaseOp_delta_one] at h
    have h2 := congrArg (fun f : GroupL2 G => f g) h1
    simp only [phaseOp_apply] at h2
    have h3 : ((χ g : ℂ) - 1) * x (delta 1) g = 0 := by
      rw [sub_mul, one_mul, h2, sub_self]
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd (MonoidHom.mem_ker.2 (Circle.coe_eq_one.1 (sub_eq_zero.1 h4))) hg
    · exact h4

end Phase

section PhaseAut

variable {G : Type*} [Group G]

/-- Conjugation by the operator of a character `χ`, as an algebra endomorphism of `L(G)`. It
multiplies the left translation by `g` by `χ g`. -/
noncomputable def phaseAut (χ : G →* Circle) :
    ↥(groupVN (⊤ : Subgroup G)).toSubalgebra →ₐ[ℂ] ↥(groupVN (⊤ : Subgroup G)).toSubalgebra :=
  AlgHom.ofLinearMap
    { toFun := fun x => ⟨phaseOp χ * x * phaseOp χ⁻¹, phaseOp_mul_mul_phaseOp_inv_mem χ x.2⟩
      map_add' := fun x y => Subtype.ext (by
        show phaseOp χ * ((x : GroupL2 G →L[ℂ] GroupL2 G) + y) * phaseOp χ⁻¹ =
          phaseOp χ * x * phaseOp χ⁻¹ + phaseOp χ * y * phaseOp χ⁻¹
        rw [mul_add, add_mul])
      map_smul' := fun c x => Subtype.ext (by
        show phaseOp χ * (c • (x : GroupL2 G →L[ℂ] GroupL2 G)) * phaseOp χ⁻¹ =
          c • (phaseOp χ * x * phaseOp χ⁻¹)
        rw [mul_smul_comm, smul_mul_assoc]) }
    (Subtype.ext (by
      show phaseOp χ * 1 * phaseOp χ⁻¹ = 1
      rw [mul_one, phaseOp_mul_phaseOp_inv]))
    (fun x y => Subtype.ext (by
      show phaseOp χ * ((x : GroupL2 G →L[ℂ] GroupL2 G) * y) * phaseOp χ⁻¹ =
        phaseOp χ * x * phaseOp χ⁻¹ * (phaseOp χ * y * phaseOp χ⁻¹)
      have hs : ∀ t : GroupL2 G →L[ℂ] GroupL2 G, phaseOp χ⁻¹ * (phaseOp χ * t) = t := fun t => by
        rw [← mul_assoc, phaseOp_inv_mul_phaseOp, one_mul]
      simp only [mul_assoc, hs]))

/-- The operator underlying the image under the conjugation by the operator of a character. -/
theorem coe_phaseAut (χ : G →* Circle) (x : ↥(groupVN (⊤ : Subgroup G)).toSubalgebra) :
    (phaseAut χ x : GroupL2 G →L[ℂ] GroupL2 G) = phaseOp χ * x * phaseOp χ⁻¹ := rfl

/-- Conjugation by the operator of the trivial character is the identity. -/
theorem phaseAut_one (x : ↥(groupVN (⊤ : Subgroup G)).toSubalgebra) :
    phaseAut (1 : G →* Circle) x = x := by
  apply Subtype.ext
  rw [coe_phaseAut, inv_one, phaseOp_one, one_mul, mul_one]

/-- Conjugations by the operators of characters compose as the characters multiply. -/
theorem phaseAut_phaseAut (χ χ' : G →* Circle) (x : ↥(groupVN (⊤ : Subgroup G)).toSubalgebra) :
    phaseAut χ (phaseAut χ' x) = phaseAut (χ * χ') x := by
  apply Subtype.ext
  rw [coe_phaseAut, coe_phaseAut, coe_phaseAut, mul_inv_rev, ← phaseOp_mul, ← phaseOp_mul]
  simp only [mul_assoc]

/-- Iterates of the conjugation by the operator of a character. -/
theorem iterate_phaseAut (χ : G →* Circle) (j : ℕ)
    (x : ↥(groupVN (⊤ : Subgroup G)).toSubalgebra) :
    (phaseAut χ)^[j] x = phaseAut (χ ^ j) x := by
  induction j with
  | zero => rw [Function.iterate_zero, id_eq, pow_zero, phaseAut_one]
  | succ j ih => rw [Function.iterate_succ_apply', ih, phaseAut_phaseAut, pow_succ']

/-- An element of `L(G)` is in the von Neumann algebra of the kernel of a character exactly when
the conjugation by the operator of the character fixes it. -/
theorem mem_comap_groupVN_ker_iff {χ : G →* Circle}
    {x : ↥(groupVN (⊤ : Subgroup G)).toSubalgebra} :
    x ∈ Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val
      (groupVN χ.ker).toSubalgebra ↔ phaseAut χ x = x := by
  rw [Subalgebra.mem_comap]
  show (x : GroupL2 G →L[ℂ] GroupL2 G) ∈ groupVN χ.ker ↔ _
  rw [mem_groupVN_ker_iff, Subtype.ext_iff, coe_phaseAut]
  constructor
  · rintro ⟨-, h⟩
    rw [h, mul_assoc, phaseOp_mul_phaseOp_inv, mul_one]
  · intro h
    refine ⟨x.2, ?_⟩
    have h1 := congrArg (fun t => t * phaseOp χ) h
    simp only [mul_assoc, phaseOp_inv_mul_phaseOp, mul_one] at h1
    exact h1

end PhaseAut

section CrossedProduct

variable {G : Type*} [Group G]

/-- The left translation by `g`, as a unit of the algebra `L(G)`. -/
noncomputable def leftRegularUnit (g : G) : (↥(groupVN (⊤ : Subgroup G)).toSubalgebra)ˣ where
  val := ⟨leftRegular G g, leftRegular_mem_groupVN (Subgroup.mem_top g)⟩
  inv := ⟨leftRegular G g⁻¹, leftRegular_mem_groupVN (Subgroup.mem_top g⁻¹)⟩
  val_inv := Subtype.ext (by
    show leftRegular G g * leftRegular G g⁻¹ = 1
    rw [← leftRegular_mul, mul_inv_cancel, leftRegular_one])
  inv_val := Subtype.ext (by
    show leftRegular G g⁻¹ * leftRegular G g = 1
    rw [← leftRegular_mul, inv_mul_cancel, leftRegular_one])

/-- Conjugation by the operator of a character `χ` multiplies the left translation by `g` by
`χ g`. -/
theorem phaseAut_leftRegularUnit (χ : G →* Circle) (g : G) :
    phaseAut χ ↑(leftRegularUnit g) =
      (χ g : ℂ) • (↑(leftRegularUnit g) : ↥(groupVN (⊤ : Subgroup G)).toSubalgebra) := by
  apply Subtype.ext
  show phaseOp χ * leftRegular G g * phaseOp χ⁻¹ = (χ g : ℂ) • leftRegular G g
  rw [phaseOp_mul_leftRegular, smul_mul_assoc, mul_assoc, phaseOp_mul_phaseOp_inv, mul_one]

/-- Conjugation by the operator of a character `χ` multiplies the `c`-th power of the left
translation by `g` by `χ g ^ c`. -/
theorem phaseAut_leftRegularUnit_pow (χ : G →* Circle) (g : G) (c : ℕ) :
    phaseAut χ ↑(leftRegularUnit g ^ c) =
      (χ g : ℂ) ^ c • (↑(leftRegularUnit g ^ c) : ↥(groupVN (⊤ : Subgroup G)).toSubalgebra) := by
  rw [Units.val_pow_eq_pow_val, map_pow, phaseAut_leftRegularUnit, smul_pow]

/-- If the values of the character `χ` are `n`-th roots of unity, the `n`-th iterate of the
conjugation by its operator is the identity. -/
theorem iterate_phaseAut_of_pow_eq_one (χ : G →* Circle) {n : ℕ} (hχ : ∀ g, χ g ^ n = 1)
    (x : ↥(groupVN (⊤ : Subgroup G)).toSubalgebra) : (phaseAut χ)^[n] x = x := by
  have h : χ ^ n = 1 := MonoidHom.ext (fun g => by
    rw [MonoidHom.pow_apply, hχ, MonoidHom.one_apply])
  rw [iterate_phaseAut, h, phaseAut_one]

/-- The powers of a left translation normalise the von Neumann algebra of the kernel of a
character. -/
theorem leftRegularUnit_pow_mul_mul_inv_mem (χ : G →* Circle) (γ : G) (c : ℕ)
    {x : ↥(groupVN (⊤ : Subgroup G)).toSubalgebra}
    (hx : x ∈ Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val
      (groupVN χ.ker).toSubalgebra) :
    ↑(leftRegularUnit γ ^ c) * x * ↑(leftRegularUnit γ ^ c)⁻¹ ∈
        Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val
          (groupVN χ.ker).toSubalgebra ∧
      ↑(leftRegularUnit γ ^ c)⁻¹ * x * ↑(leftRegularUnit γ ^ c) ∈
        Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val
          (groupVN χ.ker).toSubalgebra := by
  rw [mem_comap_groupVN_ker_iff] at hx
  rw [mem_comap_groupVN_ker_iff, mem_comap_groupVN_ker_iff]
  exact Subfactor.map_mul_mul_inv_of_map_eq_smul (phaseAut χ)
    (pow_ne_zero c (Circle.coe_ne_zero (χ γ))) _ (phaseAut_leftRegularUnit_pow χ γ c) hx

/-- The crossed product decomposition of `L(G)` over the von Neumann algebra `N` of the kernel of
a character `χ` whose values are `n`-th roots of unity, one of them, `χ γ`, primitive: every
element of `L(G)` is a combination of the powers `u ^ c`, `c < n`, of the left translation `u` by
`γ`, with coefficients in `N`. -/
theorem exists_eq_sum_mul_leftRegularUnit_pow (χ : G →* Circle) {n : ℕ} (hn : n ≠ 0)
    (hχ : ∀ g, χ g ^ n = 1) {γ : G} (hγ : IsPrimitiveRoot (χ γ : ℂ) n)
    (m : ↥(groupVN (⊤ : Subgroup G)).toSubalgebra) :
    ∃ a : Fin n → ↥(groupVN (⊤ : Subgroup G)).toSubalgebra,
      (∀ c, a c ∈ Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val
        (groupVN χ.ker).toSubalgebra) ∧
      m = ∑ c, a c * ↑(leftRegularUnit γ ^ (c : ℕ)) := by
  obtain ⟨a, ha, h⟩ := Subfactor.exists_eq_sum_mul_pow_of_map_eq_smul (phaseAut χ) hn
    (iterate_phaseAut_of_pow_eq_one χ hχ) hγ (leftRegularUnit γ) (phaseAut_leftRegularUnit χ γ) m
  exact ⟨a, fun c => mem_comap_groupVN_ker_iff.2 (ha c), h⟩

/-- The crossed product decomposition of `L(G)` over the von Neumann algebra `N` of the kernel of
a character `χ` is direct: a combination of the powers `u ^ c`, `c < n`, of the left translation
`u` by `γ` with coefficients in `N` vanishes only when all the coefficients vanish, when `χ γ` is
a primitive `n`-th root of unity. -/
theorem eq_zero_of_sum_mul_leftRegularUnit_pow_eq_zero (χ : G →* Circle) {n : ℕ} {γ : G}
    (hγ : IsPrimitiveRoot (χ γ : ℂ) n) (a : Fin n → ↥(groupVN (⊤ : Subgroup G)).toSubalgebra)
    (ha : ∀ c, a c ∈ Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val
      (groupVN χ.ker).toSubalgebra)
    (h : ∑ c, a c * ↑(leftRegularUnit γ ^ (c : ℕ)) = 0) (c : Fin n) : a c = 0 :=
  Subfactor.eq_zero_of_sum_mul_pow_eq_zero (phaseAut χ) hγ (leftRegularUnit γ)
    (phaseAut_leftRegularUnit χ γ) a (fun c => mem_comap_groupVN_ker_iff.1 (ha c)) h c

/-- Only the scalars of `L(G)` commute with the von Neumann algebra of a subgroup `Λ`, when every
nontrivial element of `G` has infinitely many conjugates under `Λ`. -/
theorem exists_eq_smul_one_of_comm_comap_groupVN (Λ : Subgroup G)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite)
    (m : ↥(groupVN (⊤ : Subgroup G)).toSubalgebra)
    (hm : ∀ x ∈ Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val
      (groupVN Λ).toSubalgebra, m * x = x * m) :
    ∃ c : ℂ, m = c • (1 : ↥(groupVN (⊤ : Subgroup G)).toSubalgebra) := by
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_comm Λ hICC (mul_rightRegular_of_mem_groupVN m.2)
    (fun h hh => by
      have h3 := hm ⟨leftRegular G h, leftRegular_mem_groupVN (Subgroup.mem_top h)⟩
        (leftRegular_mem_groupVN hh)
      exact (congrArg Subtype.val h3).symm)
  exact ⟨c, Subtype.ext hc⟩

/-- The powers `γ ^ i`, `i < n`, represent the right cosets of the kernel of a character `χ`
whose values are `n`-th roots of unity, when `χ γ` is a primitive one. -/
theorem existsUnique_mul_inv_mem_ker (χ : G →* Circle) {n : ℕ} (hn : n ≠ 0)
    (hχ : ∀ g, χ g ^ n = 1) {γ : G} (hγ : IsPrimitiveRoot (χ γ : ℂ) n) (k : G) :
    ∃! i : Fin n, k * (γ ^ (i : ℕ))⁻¹ ∈ χ.ker := by
  have key : ∀ i : Fin n, k * (γ ^ (i : ℕ))⁻¹ ∈ χ.ker ↔ (χ γ : ℂ) ^ (i : ℕ) = (χ k : ℂ) := by
    intro i
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, mul_inv_eq_one, eq_comm,
      ← Circle.coe_pow, Circle.coe_inj]
  have h1 : (χ k : ℂ) ^ n = 1 := by rw [← Circle.coe_pow, hχ, Circle.coe_one]
  have : NeZero n := ⟨hn⟩
  obtain ⟨i, hi, h2⟩ := hγ.eq_pow_of_pow_eq_one h1
  refine ⟨⟨i, hi⟩, (key _).2 h2, fun j hj => ?_⟩
  exact Fin.ext (hγ.pow_inj j.2 hi (((key j).1 hj).trans h2.symm))

/-- The Jones index of the von Neumann algebra of the kernel of a character `χ` in `L(G)` is
`n`, when the values of `χ` are `n`-th roots of unity, one of them primitive. -/
theorem jonesIndex_groupVN_ker (χ : G →* Circle) {n : ℕ} (hn : n ≠ 0) (hχ : ∀ g, χ g ^ n = 1)
    {γ : G} (hγ : IsPrimitiveRoot (χ γ : ℂ) n) :
    VonNeumannAlgebra.jonesIndex (groupVN χ.ker) (groupVN (⊤ : Subgroup G)) = n :=
  jonesIndex_groupVN_of_cosets χ.ker (fun i : Fin n => γ ^ (i : ℕ))
    (existsUnique_mul_inv_mem_ker χ hn hχ hγ)

end CrossedProduct

section AffineCharacter

/-- The character of the affine group of the rational line that sends the map `x ↦ a x + b` to
`ζ ^ v`, where `ζ = exp (2 π i / n)` and `v` is the `2`-adic valuation of `a`. -/
noncomputable def affineCharacter (n : ℕ) : (ℚ ≃ᵃ[ℚ] ℚ) →* Circle where
  toFun σ := Circle.exp (2 * Real.pi / n) ^ padicValRat 2 (σ.linear 1)
  map_one' := by
    have h : (1 : ℚ ≃ᵃ[ℚ] ℚ).linear 1 = 1 := rfl
    rw [h, padicValRat.one, zpow_zero]
  map_mul' σ τ := by
    rw [affine_linear_mul, padicValRat.mul (affine_linear_ne_zero σ) (affine_linear_ne_zero τ),
      zpow_add]

/-- The value of the character `affineCharacter n`. -/
theorem affineCharacter_apply (n : ℕ) (σ : ℚ ≃ᵃ[ℚ] ℚ) :
    affineCharacter n σ = Circle.exp (2 * Real.pi / n) ^ padicValRat 2 (σ.linear 1) := rfl

/-- The values of `affineCharacter n` are `n`-th roots of unity. -/
theorem affineCharacter_pow (n : ℕ) (hn : n ≠ 0) (σ : ℚ ≃ᵃ[ℚ] ℚ) :
    affineCharacter n σ ^ n = 1 := by
  have h1 : Circle.exp (2 * Real.pi / n) ^ n = 1 := by
    rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn), Circle.exp_two_pi]
  rw [affineCharacter_apply, ← zpow_natCast, zpow_comm, zpow_natCast, h1, one_zpow]

/-- The character `affineCharacter n` sends the map `x ↦ 2 x` to `exp (2 π i / n)`. -/
theorem affineCharacter_homothety_two (n : ℕ) :
    (affineCharacter n (AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (Units.mk0 2 two_ne_zero)) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I / n) := by
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by
    have h := padicValRat.self (p := 2) one_lt_two
    rwa [Nat.cast_ofNat] at h
  rw [affineCharacter_apply, homothety_zero_linear, Units.val_mk0, h2, zpow_one, Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- The character `affineCharacter n` sends the map `x ↦ 2 x` to a primitive `n`-th root of
unity. -/
theorem isPrimitiveRoot_affineCharacter_homothety_two (n : ℕ) (hn : n ≠ 0) :
    IsPrimitiveRoot
      (affineCharacter n (AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (Units.mk0 2 two_ne_zero)) : ℂ)
      n := by
  rw [affineCharacter_homothety_two]
  exact Complex.isPrimitiveRoot_exp n hn

/-- The kernel of `affineCharacter n` consists of the maps `x ↦ a x + b` such that `n` divides
the `2`-adic valuation of `a`. -/
theorem ker_affineCharacter (n : ℕ) (hn : n ≠ 0) : (affineCharacter n).ker = valAffine n := by
  ext σ
  have h1 : IsPrimitiveRoot (Circle.exp (2 * Real.pi / n) : ℂ) n := by
    have h := isPrimitiveRoot_affineCharacter_homothety_two n hn
    have h2 : padicValRat 2 (2 : ℚ) = 1 := by
      have h := padicValRat.self (p := 2) one_lt_two
      rwa [Nat.cast_ofNat] at h
    rwa [affineCharacter_apply, homothety_zero_linear, Units.val_mk0, h2, zpow_one] at h
  rw [MonoidHom.mem_ker, mem_valAffine_iff, affineCharacter_apply, ← Circle.coe_eq_one,
    Circle.coe_zpow]
  exact h1.zpow_eq_one_iff_dvd _

end AffineCharacter

end GroupVonNeumann
