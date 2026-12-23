import Canon.RingTheory.ZPlusRing.Examples
import Canon.RingTheory.ZPlusRing.FrobeniusPerron.Sanity
import Canon.TambaraYamagami.FusionRing
import Canon.TensorCat.NearGroup
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic.Sanity
import Canon.CategoryTheory.Monoidal.TensorCategory.Basic.Sanity
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Semisimple

noncomputable section

open scoped Matrix

namespace ZPlusRingExamplesSanity

/-- `φ_0 = 1`. -/
theorem metallicRatio_zero : Real.metallicRatio 0 = 1 := by
  rw [Real.metallicRatio, show ((0 : ℤ) : ℝ) ^ 2 + 4 = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- `φ_1` is the golden ratio `(1 + √5) / 2`. -/
theorem metallicRatio_one : Real.metallicRatio 1 = Real.goldenRatio := by
  rw [Real.metallicRatio, Real.goldenRatio]; norm_num

/-- Characterisation: `φ_m > 0`. -/
theorem metallicRatio_pos (m : ℤ) : 0 < Real.metallicRatio m := by
  have h : |(m : ℝ)| < √((m : ℝ) ^ 2 + 4) :=
    (Real.lt_sqrt (abs_nonneg _)).mpr (by rw [sq_abs]; linarith)
  rw [Real.metallicRatio]; linarith [neg_abs_le (m : ℝ)]

/-- Characterisation: `φ_m² = m φ_m + 1`. -/
theorem metallicRatio_sq (m : ℤ) :
    Real.metallicRatio m ^ 2 = m * Real.metallicRatio m + 1 := by
  have hs := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2 + 4)
  rw [Real.metallicRatio]; linear_combination hs / 4

section NearGroup

variable (G : Type*) [Group G] [Fintype G] (n : ℕ)

@[simp] theorem groupExt_basis : (FusionRing.groupExt G n).basis = GroupRingExt.basis G n := rfl

theorem basis_eq (o : Option G) : GroupRingExt.basis G n o =
    o.elim (.mk 0 1) fun g => .mk (.single g 1) 0 :=
  (GroupRingExt.basis G n).repr.injective <| by
    classical
    ext o'; cases o <;> cases o' <;> simp [Finsupp.single_apply]

/-- `X² = ∑_{g ∈ G} g + nX` in `K(G, n)`. -/
theorem groupExt_X_mul_X : (FusionRing.groupExt G n).basis none *
    (FusionRing.groupExt G n).basis none = ∑ g, (FusionRing.groupExt G n).basis (some g) +
      (n : ℤ) • (FusionRing.groupExt G n).basis none := by
  classical
  simp only [groupExt_basis]
  refine (GroupRingExt.basis G n).repr.injective ?_
  rw [map_add, map_sum, map_zsmul]
  ext o; cases o <;> simp [basis_eq, Finsupp.single_apply]

/-- `gX = Xg = X` in `K(G, n)`. -/
theorem groupExt_mul_X (g : G) :
    (FusionRing.groupExt G n).basis (some g) * (FusionRing.groupExt G n).basis none =
      (FusionRing.groupExt G n).basis none ∧
    (FusionRing.groupExt G n).basis none * (FusionRing.groupExt G n).basis (some g) =
      (FusionRing.groupExt G n).basis none := by
  simp only [groupExt_basis, basis_eq]; constructor <;> ext1 <;> simp

theorem mulVec_X (v : Option G → ℝ) :
    (Matrix.of fun k l => (((FusionRing.groupExt G n).basis.repr
      ((FusionRing.groupExt G n).basis none • (FusionRing.groupExt G n).basis l) k : ℤ) : ℝ)) *ᵥ
        v = fun o => o.elim (∑ g, v (some g) + n * v none) fun _ => v none := by
  classical
  funext o
  cases o <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_option,
    basis_eq, Finsupp.single_apply, add_comm]

/-- Characterisation: `FPdim(X) = (n + √(n² + 4|G|)) / 2` in `K(G, n)`. -/
theorem groupExt_frobeniusPerronDim_X :
    ZPlusRingB.FPdim (FusionRing.groupExt G n).basis
      ((FusionRing.groupExt G n).basis none) =
      (n + √((n : ℝ) ^ 2 + 4 * Fintype.card G)) / 2 :=
  (ZPlusRingFrobeniusPerronSanity.frobeniusPerronDimBasis_eq_FPdim _ none).symm.trans
    (congrFun (ZPlusRingFrobeniusPerronSanity.frobeniusPerronDimBasis_groupExt G n) none)

/-- Characterisation: in the ring `K(G, n)`, `X² = 1` (so `X` is an invertible basis element)
exactly when `G` is trivial and `n = 0`, i.e. only in `K(1, 0) = ℤ[ℤ/2]`. -/
theorem groupExt_X_sq_eq_one_iff :
    (FusionRing.groupExt G n).basis none ^ 2 = 1 ↔ Fintype.card G = 1 ∧ n = 0 := by
  classical
  rw [sq, groupExt_basis]
  constructor
  · intro h
    have hr := congrArg (GroupRingExt.basis G n).repr h
    have hx := Finsupp.ext_iff.mp hr none
    have hg (g : G) := Finsupp.ext_iff.mp hr (some g)
    simp only [basis_eq, Option.elim_none, GroupRingExt.basis_repr, GroupRingExt.grp_mk,
      GroupRingExt.x_mk, GroupRingExt.mul_x, map_zero,
      mul_one, mul_zero, add_zero, zero_add, GroupRingExt.mul_grp, one_smul,
      MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.coe_finsetSum,
      GroupRingExt.one_x, GroupRingExt.one_grp, Int.natCast_eq_zero, Option.elim_some,
      Finset.sum_apply, Finsupp.univ_sum_single_apply'] at hx hg
    refine ⟨Fintype.card_eq_one_iff.mpr ⟨1, fun g => ?_⟩, hx⟩
    have h1 := hg g
    rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply] at h1
    by_contra hne
    rw [if_neg (Ne.symm hne)] at h1
    exact one_ne_zero h1
  · rintro ⟨hG, rfl⟩
    obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp hG
    refine (GroupRingExt.basis G 0).repr.injective (Finsupp.ext fun o => ?_)
    cases o with
    | none =>
      simp only [basis_eq, Option.elim_none, GroupRingExt.basis_repr, GroupRingExt.grp_mk,
      GroupRingExt.x_mk, GroupRingExt.mul_x,
        map_zero, mul_one, mul_zero, add_zero, CharP.cast_eq_zero, GroupRingExt.mul_grp, one_smul,
        zero_add,
        MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.coe_finsetSum,
        GroupRingExt.one_x, GroupRingExt.one_grp]
    | some g =>
      simp only [basis_eq, Option.elim_none, GroupRingExt.basis_repr, GroupRingExt.grp_mk,
      GroupRingExt.x_mk, GroupRingExt.mul_x,
        map_zero, mul_one, mul_zero, add_zero, CharP.cast_eq_zero, GroupRingExt.mul_grp, one_smul,
        zero_add,
        MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.coe_finsetSum,
        Option.elim_some, Finset.sum_apply, Finsupp.univ_sum_single_apply', GroupRingExt.one_x,
        GroupRingExt.one_grp]
      obtain rfl : g = 1 := (hx g).trans (hx 1).symm
      rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_eq_same]

end NearGroup

/-- In `K(1, 0) = ℤ[ℤ/2]` (the edge `n = 0`, `G` trivial) the basis element `X` squares
to `1`: it is invertible, so this ring is the Grothendieck ring of no near-group category. -/
theorem groupExt_unit_zero_X_sq : (FusionRing.groupExt Unit 0).basis none ^ 2 = 1 :=
  (groupExt_X_sq_eq_one_iff Unit 0).2 ⟨rfl, rfl⟩

/-- Non-instance: in `K(1, 1)`, `X² = 1 + X`, which is not `1`. -/
theorem groupExt_unit_one_X_sq_ne_one : (FusionRing.groupExt Unit 1).basis none ^ 2 ≠ 1 :=
  fun h => one_ne_zero ((groupExt_X_sq_eq_one_iff Unit 1).1 h).2

/-- Non-instance: in `K(ℤ/2, 0) = TY_{ℤ/2}`, `X² = 1 + g`, which is not `1`. -/
theorem groupExt_zmod2_zero_X_sq_ne_one :
    (FusionRing.groupExt (Multiplicative (ZMod 2)) 0).basis none ^ 2 ≠ 1 :=
  fun h => absurd ((groupExt_X_sq_eq_one_iff (Multiplicative (ZMod 2)) 0).1 h).1 (by decide)

/-- `X² = ∑_{g ∈ G} g` in `TY_G`. -/
theorem tambaraYamagami_X_mul_X (G : Type*) [Group G] [Fintype G] :
    (FusionRing.tambaraYamagami G).basis none * (FusionRing.tambaraYamagami G).basis none =
      ∑ g, (FusionRing.tambaraYamagami G).basis (some g) := by
  rw [FusionRing.tambaraYamagami, groupExt_X_mul_X]; simp

/-- `FPdim(X) = |G|^{1/2}` in `TY_G`. -/
theorem tambaraYamagami_frobeniusPerronDim_X (G : Type*) [Group G] [Fintype G] :
    ZPlusRingB.FPdim (FusionRing.tambaraYamagami G).basis
      ((FusionRing.tambaraYamagami G).basis none : GroupRingExt G 0) = √(Fintype.card G) := by
  rw [FusionRing.tambaraYamagami, groupExt_frobeniusPerronDim_X,
    show ((0 : ℕ) : ℝ) ^ 2 + 4 * (Fintype.card G : ℝ) = 2 ^ 2 * Fintype.card G by push_cast; ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  push_cast; ring

/-- `X² = 1 + nX` in `YL_n`. -/
theorem yangLee_X_mul_X (n : ℕ) :
    (FusionRing.yangLee n).basis none * (FusionRing.yangLee n).basis none =
      1 + (n : ℤ) • (FusionRing.yangLee n).basis none := by
  rw [FusionRing.yangLee, groupExt_X_mul_X]
  congr 1
  simp only [Fintype.sum_unique, groupExt_basis, basis_eq, Option.elim]
  rfl

/-- Characterisation: `FPdim(X) = φ_n` in `YL_n`. -/
theorem yangLee_frobeniusPerronDim_X (n : ℕ) :
    ZPlusRingB.FPdim (FusionRing.yangLee n).basis ((FusionRing.yangLee n).basis none) =
      Real.metallicRatio n := by
  rw [FusionRing.yangLee, groupExt_frobeniusPerronDim_X, Real.metallicRatio]
  simp

theorem frobeniusPerronDim_one_basis (n : ℕ) :
    ZPlusRingB.FPdim (FusionRing.yangLee n).basis
      ((FusionRing.yangLee n).basis (some ())) = 1 :=
  (ZPlusRingFrobeniusPerronSanity.frobeniusPerronDimBasis_eq_FPdim _ (some ())).symm.trans
    (congrFun (ZPlusRingFrobeniusPerronSanity.frobeniusPerronDimBasis_groupExt Unit n) (some ()))

/-- For `YL_n` acting on itself, `1 + φ_n X` is a regular element: the FP dimensions of the
basis elements `1, X` of the regular module are `1, φ_n`. -/
theorem yangLee_isModuleRegularElement (n : ℕ) :
    (FusionRing.yangLee n).IsModuleRegularElement (FusionRing.yangLee n).basis
      (fun o => o.elim (Real.metallicRatio n) 1) := by
  refine ⟨fun o => ?_, fun i => ?_⟩
  · cases o
    · exact metallicRatio_pos n
    · exact one_pos
  · cases i with
    | none =>
      rw [FusionRing.yangLee, mulVec_X, ← FusionRing.yangLee, yangLee_frobeniusPerronDim_X]
      funext o; cases o
      · simp only [Option.elim, Pi.one_apply, Finset.univ_unique, Finset.sum_singleton,
          Pi.smul_apply, smul_eq_mul]
        linear_combination -(metallicRatio_sq n)
      · simp
    | some u =>
      obtain rfl : u = () := rfl
      rw [frobeniusPerronDim_one_basis, one_smul]
      have h1 : (FusionRing.yangLee n).basis (some ()) = 1 := by
        rw [FusionRing.yangLee, groupExt_basis, basis_eq]; rfl
      funext k
      simp [Matrix.mulVec, dotProduct, h1, Finsupp.single_apply]

/-- Non-instance: the negative `-(1 + φ_n X)` is a common eigenvector but not a regular element. -/
theorem yangLee_not_isModuleRegularElement_neg (n : ℕ) :
    ¬ (FusionRing.yangLee n).IsModuleRegularElement (FusionRing.yangLee n).basis
      (fun o => -o.elim (Real.metallicRatio n) 1) := fun h =>
  absurd (h.1 (some ())) (by norm_num)

/-- Non-instance: in `YL_1` the positive vector `1 + X` is not a regular element. -/
theorem yangLee_one_not_isModuleRegularElement_const :
    ¬ (FusionRing.yangLee 1).IsModuleRegularElement (FusionRing.yangLee 1).basis (fun _ => 1) :=
  fun h => by
  have hX := congrFun (h.2 none) (some ())
  rw [FusionRing.yangLee, mulVec_X, ← FusionRing.yangLee,
    yangLee_frobeniusPerronDim_X] at hX
  have h1 := metallicRatio_one
  simp only [Option.elim, Pi.smul_apply, smul_eq_mul, mul_one, Nat.cast_one] at hX
  rw [h1] at hX
  have := Real.one_lt_goldenRatio
  linarith

/-- Characterisation: for trivial `G` the ring is the quadratic algebra `ℤ[ω]` with
`ω² = 1 + nω`, with `X` at `ω`; for `n = 1` these are the Fibonacci fusion rules. -/
theorem exists_ringEquiv_quadraticAlgebra (n : ℕ) :
    ∃ e : GroupRingExt Unit n ≃+* QuadraticAlgebra ℤ 1 (n : ℤ),
      e ((FusionRing.yangLee n).basis none) = ⟨0, 1⟩ := by
  have hlift : ∀ p : MonoidAlgebra ℤ Unit,
      MonoidAlgebra.single () (MonoidAlgebra.lift ℤ ℤ Unit 1 p) = p := fun p => by
    induction p using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, MonoidAlgebra.single_add, ha, hb]
    | single g r => simp
  refine ⟨{ toFun := fun p => ⟨MonoidAlgebra.lift ℤ ℤ Unit 1 p.grp, p.x⟩
            invFun := fun q => GroupRingExt.mk (MonoidAlgebra.single () q.re) q.im
            left_inv := fun p => GroupRingExt.ext (hlift p.grp) rfl
            right_inv := fun q => by ext <;> simp
            map_mul' := fun p q => by ext <;> simp [mul_comm, mul_left_comm]
            map_add' := fun p q => by ext <;> simp }, ?_⟩
  rw [FusionRing.yangLee, groupExt_basis, basis_eq]
  ext <;> simp

/-- The element `X = 0 + 1·X` of the near-group ring `K(ℤ/2, 1)`, the Grothendieck ring of
`Rep(S₃)` (`X` the standard representation, `X² = 1 + g + X`, `g` the sign). -/
def groupRingExtX : GroupRingExt (Multiplicative (ZMod 2)) 1 := .mk 0 1

/-- `X² = 1 + g + X` in `K(ℤ/2, 1)`, the fusion rule of the standard representation
of `S₃`. -/
theorem groupRingExtX_sq :
    (FusionRing.groupExt (Multiplicative (ZMod 2)) 1).basis none *
      (FusionRing.groupExt (Multiplicative (ZMod 2)) 1).basis none =
    ∑ g, (FusionRing.groupExt (Multiplicative (ZMod 2)) 1).basis (some g) +
      (FusionRing.groupExt (Multiplicative (ZMod 2)) 1).basis none := by
  rw [groupExt_X_mul_X, Nat.cast_one, one_smul]

theorem groupRingExtX_eq :
    groupRingExtX = (FusionRing.groupExt (Multiplicative (ZMod 2)) 1).basis none := by
  rw [groupExt_basis, basis_eq]; rfl

/-- In `K(ℤ/2, 1)` the components of `X` are `(0, 1)` and those of the invertible
simple `g` are `(g, 0)`; this rules out a swapped or sign-flipped `X`-coordinate.
Catalogue: qt-def-near-group-category. -/
theorem components_test :
    (((FusionRing.groupExt (Multiplicative (ZMod 2)) 1).basis none).grp = 0 ∧
      ((FusionRing.groupExt (Multiplicative (ZMod 2)) 1).basis none).x = 1) ∧
    (((FusionRing.groupExt (Multiplicative (ZMod 2)) 1).basis
        (some (Multiplicative.ofAdd 1))).grp = MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 ∧
      ((FusionRing.groupExt (Multiplicative (ZMod 2)) 1).basis
        (some (Multiplicative.ofAdd 1))).x = 0) := by
  simp only [groupExt_basis, basis_eq, Option.elim]
  exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- Value: the square of `X` in `K(G, n)` has the components `∑_{g ∈ G} g` and `n`: the first is
the sum of the invertible classes, the second the multiplicity of `X` in `X ⊗ X`.
Catalogue: qt-def-near-group-category. -/
theorem components_X_mul_X (G : Type*) [Group G] [Fintype G] (n : ℕ) :
    ((FusionRing.groupExt G n).basis none * (FusionRing.groupExt G n).basis none).grp =
        ∑ g, MonoidAlgebra.single g 1 ∧
      ((FusionRing.groupExt G n).basis none * (FusionRing.groupExt G n).basis none).x = n := by
  rw [groupExt_basis, basis_eq]
  constructor <;> simp

section TambaraYamagami

variable (G : Type*) [Group G] [Fintype G]

/-- Two group elements multiply in `TY_G` as they do in `G`. -/
theorem tambaraYamagami_mul (g h : G) :
    (FusionRing.tambaraYamagami G).basis (some g) * (FusionRing.tambaraYamagami G).basis (some h) =
      (FusionRing.tambaraYamagami G).basis (some (g * h)) := by
  simp only [FusionRing.tambaraYamagami, groupExt_basis, basis_eq, Option.elim]
  ext1 <;> simp

/-- The identity of `G` is the unit of `TY_G`. -/
theorem tambaraYamagami_one : (FusionRing.tambaraYamagami G).basis (some 1) = 1 := by
  simp only [FusionRing.tambaraYamagami, groupExt_basis, basis_eq, Option.elim]
  rfl

/-- The Ising rule `X² = 1 + g` in `TY_{ℤ/2}`. -/
theorem tambaraYamagami_zmod2_X_mul_X :
    (FusionRing.tambaraYamagami (Multiplicative (ZMod 2))).basis none *
        (FusionRing.tambaraYamagami (Multiplicative (ZMod 2))).basis none =
      (1 : GroupRingExt (Multiplicative (ZMod 2)) 0) +
        (FusionRing.tambaraYamagami (Multiplicative (ZMod 2))).basis
          (some (Multiplicative.ofAdd 1)) := by
  have h : (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, Multiplicative.ofAdd 1} := by
    decide
  rw [tambaraYamagami_X_mul_X, h, Finset.sum_pair (by decide), tambaraYamagami_one]

/-- `gX = Xg = X` in `TY_G`. -/
theorem tambaraYamagami_mul_X (g : G) :
    (FusionRing.tambaraYamagami G).basis (some g) * (FusionRing.tambaraYamagami G).basis none =
      (FusionRing.tambaraYamagami G).basis none ∧
    (FusionRing.tambaraYamagami G).basis none * (FusionRing.tambaraYamagami G).basis (some g) =
      (FusionRing.tambaraYamagami G).basis none :=
  groupExt_mul_X G 0 g

/-- The involution of `TY_G` is `g* = g⁻¹` on group elements. -/
theorem tambaraYamagami_dual_some (g : G) :
    (FusionRing.tambaraYamagami G).dual (some g) = some g⁻¹ :=
  rfl

/-- The involution of `TY_G` fixes `X`. -/
theorem tambaraYamagami_dual_none : (FusionRing.tambaraYamagami G).dual none = none :=
  rfl

/-- The anti-involution `a ↦ a*` of `TY_G` fixes `X` and inverts the group elements. -/
theorem tambaraYamagami_dualMap_basis (g : G) :
    (FusionRing.tambaraYamagami G).dualMap (FusionRing.tambaraYamagami G).dual
        ((FusionRing.tambaraYamagami G).basis none) = (FusionRing.tambaraYamagami G).basis none ∧
      (FusionRing.tambaraYamagami G).dualMap (FusionRing.tambaraYamagami G).dual
        ((FusionRing.tambaraYamagami G).basis (some g)) =
          (FusionRing.tambaraYamagami G).basis (some g⁻¹) := by
  constructor <;> rw [ZPlusRing.dualMap, Module.Basis.constr_basis] <;> rfl

/-- The integral group ring of `G` is a subring of `TY_G`: `a ↦ a + 0 X` is an injective
ring homomorphism that sends each group element to the basis element of the same name. -/
theorem tambaraYamagami_exists_groupRing_hom :
    ∃ f : MonoidAlgebra ℤ G →+* GroupRingExt G 0, Function.Injective f ∧
      ∀ g : G, f (MonoidAlgebra.of ℤ G g) = (FusionRing.tambaraYamagami G).basis (some g) := by
  let f : MonoidAlgebra ℤ G →+* GroupRingExt G 0 :=
    { toFun := fun a => .mk a 0
      map_one' := rfl
      map_mul' := fun a b => by ext1 <;> simp
      map_zero' := rfl
      map_add' := fun a b => by ext1 <;> simp }
  refine ⟨f, fun a b h => congrArg GroupRingExt.grp h, fun g => ?_⟩
  simp only [FusionRing.tambaraYamagami, groupExt_basis, basis_eq, Option.elim]
  rfl

/-- Characterisation: `FPdim(g) = 1` in `TY_G`. -/
theorem tambaraYamagami_frobeniusPerronDim_some (g : G) :
    ZPlusRingB.FPdim (FusionRing.tambaraYamagami G).basis
      ((FusionRing.tambaraYamagami G).basis (some g)) = 1 :=
  (ZPlusRingFrobeniusPerronSanity.frobeniusPerronDimBasis_eq_FPdim _ (some g)).symm.trans
    (congrFun (ZPlusRingFrobeniusPerronSanity.frobeniusPerronDimBasis_groupExt G 0) (some g))

/-- `TY_G` is the near-group fusion ring `K(G, 0)`. -/
theorem tambaraYamagami_eq_groupExt : FusionRing.tambaraYamagami G = FusionRing.groupExt G 0 :=
  rfl

end TambaraYamagami

section TambaraYamagamiBasedRing

variable (G : Type*) [Group G] [Fintype G]

/-- The ring isomorphism from the near-group ring `K(G, 0)`, the ring of
`FusionRing.tambaraYamagami G`, to the ring of the based ring `TambaraYamagami.FusionRing G`:
the element `a + sX` goes to the pair `(a, s)`. -/
def tambaraYamagamiRingEquiv : GroupRingExt G 0 ≃+* (TambaraYamagami.FusionRing G).carrier where
  toFun p := ((p.grp, p.x) : TambaraYamagami.FusionRing.Carrier G)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' p q := by
    refine Prod.ext ?_ ?_
    · change (p * q).grp = p.grp * q.grp + (p.x * q.x) • TambaraYamagami.FusionRing.norm G
      rw [GroupRingExt.mul_grp, TambaraYamagami.FusionRing.norm_eq_sum]
      rfl
    · change (p * q).x = TambaraYamagami.FusionRing.aug G p.grp * q.x +
        p.x * TambaraYamagami.FusionRing.aug G q.grp
      rw [GroupRingExt.mul_x]
      simp [TambaraYamagami.FusionRing.aug]

/-- Link: the two Tambara–Yamagami rings of the library agree. The isomorphism
`a + sX ↦ (a, s)` carries the basis of `FusionRing.tambaraYamagami G` to the basis of the based
ring `TambaraYamagami.FusionRing G`, index by index: each group element to the same group
element, and `X` to `X`. -/
theorem tambaraYamagamiRingEquiv_basis (o : Option G) :
    tambaraYamagamiRingEquiv G ((FusionRing.tambaraYamagami G).basis o) =
      (TambaraYamagami.FusionRing G).basis o := by
  refine (TambaraYamagami.FusionRing G).basis.repr.injective (Finsupp.ext fun o' => ?_)
  rw [Module.Basis.repr_self]
  change TambaraYamagami.FusionRing.Carrier.equivFun G
    (tambaraYamagamiRingEquiv G (GroupRingExt.basis G 0 o)) o' = _
  rw [← Module.Basis.repr_self (GroupRingExt.basis G 0) o, GroupRingExt.basis_repr]
  cases o' <;> rfl

/-- Link: the involutions of the two Tambara–Yamagami rings of the library are the same map
of the index set `Option G`. -/
theorem tambaraYamagami_dual_eq_star :
    (FusionRing.tambaraYamagami G).dual = (TambaraYamagami.FusionRing G).star :=
  rfl

end TambaraYamagamiBasedRing

namespace RepS3

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.Limits
open scoped TensorProduct

section Bridge

variable {G : Type} [Group G]

/-- The underlying `ℚ`-linear map of a morphism of `FDRep ℚ G`. -/
def lin {X Y : FDRep ℚ G} (φ : X ⟶ Y) : X →ₗ[ℚ] Y := φ.hom.hom.hom

theorem lin_comm {X Y : FDRep ℚ G} (φ : X ⟶ Y) (g : G) (x : X) :
    lin φ (X.ρ g x) = Y.ρ g (lin φ x) :=
  LinearMap.congr_fun (congrArg (fun m => m.hom.hom) (φ.comm g)) x

theorem lin_injective {X Y : FDRep ℚ G} {φ ψ : X ⟶ Y} (h : lin φ = lin ψ) : φ = ψ := by
  ext x; exact LinearMap.congr_fun h x

@[simp] theorem lin_comp {X Y Z : FDRep ℚ G} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    lin (φ ≫ ψ) = lin ψ ∘ₗ lin φ := rfl

@[simp] theorem lin_id (X : FDRep ℚ G) : lin (𝟙 X) = LinearMap.id := rfl

@[simp] theorem lin_zero (X Y : FDRep ℚ G) : lin (0 : X ⟶ Y) = 0 := rfl

@[simp] theorem lin_smul {X Y : FDRep ℚ G} (c : ℚ) (φ : X ⟶ Y) : lin (c • φ) = c • lin φ := rfl

@[simp] theorem lin_add {X Y : FDRep ℚ G} (φ ψ : X ⟶ Y) : lin (φ + ψ) = lin φ + lin ψ := rfl

@[simp] theorem lin_sum {X Y : FDRep ℚ G} {J : Type} (s : Finset J) (φ : J → (X ⟶ Y)) :
    lin (∑ j ∈ s, φ j) = ∑ j ∈ s, lin (φ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lin_add, ih]

/-- An equivariant linear map as a morphism of `FDRep ℚ G`. -/
def mkHom {X Y : FDRep ℚ G} (f : X →ₗ[ℚ] Y) (h : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) :
    X ⟶ Y where
  hom := FGModuleCat.ofHom f
  comm g := by ext x; exact h g x

@[simp] theorem lin_mkHom {X Y : FDRep ℚ G} (f : X →ₗ[ℚ] Y) (h) : lin (mkHom f h) = f := rfl

/-- An equivariant linear equivalence as an isomorphism of `FDRep ℚ G`. -/
def mkIso {X Y : FDRep ℚ G} (e : X ≃ₗ[ℚ] Y) (h : ∀ g x, e (X.ρ g x) = Y.ρ g (e x)) : X ≅ Y where
  hom := mkHom e h
  inv := mkHom e.symm fun g y => by
    apply e.injective; rw [h]; simp
  hom_inv_id := lin_injective (LinearMap.ext fun x => e.symm_apply_apply x)
  inv_hom_id := lin_injective (LinearMap.ext fun x => e.apply_symm_apply x)

@[simp] theorem lin_mkIso_hom {X Y : FDRep ℚ G} (e : X ≃ₗ[ℚ] Y) (h) :
    lin (mkIso e h).hom = e := rfl

/-- A subrepresentation as an object of `FDRep ℚ G`. -/
abbrev sub {X : FDRep ℚ G} (σ : Subrepresentation X.ρ) : FDRep ℚ G :=
  FDRep.of σ.toRepresentation

/-- The inclusion of a subrepresentation. -/
def incl {X : FDRep ℚ G} (σ : Subrepresentation X.ρ) : sub σ ⟶ X :=
  mkHom σ.toSubmodule.subtype fun _ _ => rfl

@[simp] theorem lin_incl {X : FDRep ℚ G} (σ : Subrepresentation X.ρ) :
    lin (incl σ) = σ.toSubmodule.subtype := rfl

instance {X : FDRep ℚ G} (σ : Subrepresentation X.ρ) : Mono (incl σ) :=
  ⟨fun _ _ h => lin_injective (LinearMap.ext fun z => Subtype.ext
    (LinearMap.congr_fun (congrArg lin h) z))⟩

/-- The kernel of an equivariant map, as a subrepresentation. -/
def kerSub {X Y : FDRep ℚ G} (φ : X ⟶ Y) : Subrepresentation X.ρ where
  toSubmodule := LinearMap.ker (lin φ)
  apply_mem_toSubmodule g v hv := by
    rw [LinearMap.mem_ker] at hv ⊢; rw [lin_comm, hv, map_zero]

/-- The image of an equivariant map, as a subrepresentation. -/
def rangeSub {X Y : FDRep ℚ G} (φ : X ⟶ Y) : Subrepresentation Y.ρ where
  toSubmodule := LinearMap.range (lin φ)
  apply_mem_toSubmodule g v hv := by
    obtain ⟨x, rfl⟩ := hv; exact ⟨X.ρ g x, lin_comm φ g x⟩

theorem eq_top_of_simple {X : FDRep ℚ G} [Simple X] (σ : Subrepresentation X.ρ) (h : σ ≠ ⊥) :
    σ = ⊤ := by
  have hne : incl σ ≠ 0 := fun h0 => h <| by
    ext v; refine ⟨fun hv => ?_, fun hv => ?_⟩
    · have := LinearMap.congr_fun (congrArg lin h0) ⟨v, hv⟩
      exact (show v = 0 from this)
    · rw [hv]; exact zero_mem _
  have := (Simple.mono_isIso_iff_nonzero (incl σ)).2 hne
  ext v; refine ⟨fun _ => trivial, fun _ => ?_⟩
  have hv : ((lin (inv (incl σ)) v : σ.toSubmodule) : X) = v :=
    LinearMap.congr_fun (congrArg lin (IsIso.inv_hom_id (incl σ))) v
  rw [← hv]; exact (lin (inv (incl σ)) v).2

theorem exists_ne_zero_of_simple (X : FDRep ℚ G) [Simple X] : ∃ x : X, x ≠ 0 := by
  by_contra! h
  exact id_nonzero X (lin_injective (LinearMap.ext fun x => by simp [h x]))

theorem simple_of_irreducible (X : FDRep ℚ G) (hX : ∃ x : X, x ≠ 0)
    (hirr : ∀ σ : Subrepresentation X.ρ, σ = ⊥ ∨ σ = ⊤) : Simple X where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h0
      obtain ⟨x, hx⟩ := hX
      have := LinearMap.congr_fun (congrArg lin (IsIso.inv_hom_id f)) x
      subst h0
      simp at this
      exact hx this.symm
    · intro hf
      have hinj : Function.Injective (lin f) := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        intro y hy
        have h1 : incl (kerSub f) ≫ f = 0 ≫ f := lin_injective (LinearMap.ext fun z => by
          simp only [lin_comp, lin_zero, lin_incl, LinearMap.comp_apply, LinearMap.zero_apply,
            map_zero]
          exact z.2)
        have := LinearMap.congr_fun (congrArg lin ((cancel_mono f).1 h1)) ⟨y, hy⟩
        exact (Submodule.mem_bot ℚ).2 this
      have hsurj : Function.Surjective (lin f) := by
        rcases hirr (rangeSub f) with h | h
        · exact absurd (lin_injective (LinearMap.ext fun y => by
            have : lin f y ∈ rangeSub f := ⟨y, rfl⟩
            rw [h] at this; exact this)) hf
        · intro x
          have : x ∈ rangeSub f := by rw [h]; trivial
          exact this
      let e := LinearEquiv.ofBijective (lin f) ⟨hinj, hsurj⟩
      have : (mkIso e (lin_comm f)).hom = f := lin_injective rfl
      rw [← this]; infer_instance

end Bridge

section Decomp

variable {G : Type} [Group G]

/-- `X` is the total object of a finite family of simple summands
(`ι j ≫ π j = 𝟙`, `ι i ≫ π j = 0` for `i ≠ j`, `∑ π j ≫ ι j = 𝟙`). -/
def HasSimpleDecomp (X : FDRep ℚ G) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (S : J → FDRep ℚ G) (ι : ∀ j, S j ⟶ X)
    (π : ∀ j, X ⟶ S j), (∀ j, Simple (S j)) ∧ (∀ j, ι j ≫ π j = 𝟙 _) ∧
    (∀ i j, i ≠ j → ι i ≫ π j = 0) ∧ ∑ j, π j ≫ ι j = 𝟙 X

theorem hasSimpleDecomp_of_split {X A B : FDRep ℚ G} (iA : A ⟶ X) (pA : X ⟶ A) (iB : B ⟶ X)
    (pB : X ⟶ B) (hA : iA ≫ pA = 𝟙 A) (hB : iB ≫ pB = 𝟙 B) (hAB : iA ≫ pB = 0)
    (hBA : iB ≫ pA = 0) (ht : pA ≫ iA + pB ≫ iB = 𝟙 X) (dA : HasSimpleDecomp A)
    (dB : HasSimpleDecomp B) : HasSimpleDecomp X := by
  obtain ⟨J, _, _, S, ι, π, hS, h1, h2, h3⟩ := dA
  obtain ⟨K, _, _, T, ι', π', hT, h1', h2', h3'⟩ := dB
  refine ⟨J ⊕ K, inferInstance, inferInstance, Sum.elim S T,
    fun j => Sum.rec (motive := fun j => Sum.elim S T j ⟶ X) (fun j => ι j ≫ iA)
      (fun k => ι' k ≫ iB) j,
    fun j => Sum.rec (motive := fun j => X ⟶ Sum.elim S T j) (fun j => pA ≫ π j)
      (fun k => pB ≫ π' k) j, ?_, ?_, ?_, ?_⟩
  · rintro (j | k)
    · exact hS j
    · exact hT k
  · rintro (j | k)
    · change (ι j ≫ iA) ≫ (pA ≫ π j) = _
      rw [Category.assoc, ← Category.assoc iA, hA, Category.id_comp, h1]; rfl
    · change (ι' k ≫ iB) ≫ (pB ≫ π' k) = _
      rw [Category.assoc, ← Category.assoc iB, hB, Category.id_comp, h1']; rfl
  · rintro (i | i) (j | j) hij
    · change (ι i ≫ iA) ≫ (pA ≫ π j) = _
      rw [Category.assoc, ← Category.assoc iA, hA, Category.id_comp,
        h2 i j fun h => hij (h ▸ rfl)]; rfl
    · change (ι i ≫ iA) ≫ (pB ≫ π' j) = _
      rw [Category.assoc, ← Category.assoc iA, hAB, zero_comp, comp_zero]; rfl
    · change (ι' i ≫ iB) ≫ (pA ≫ π j) = _
      rw [Category.assoc, ← Category.assoc iB, hBA, zero_comp, comp_zero]; rfl
    · change (ι' i ≫ iB) ≫ (pB ≫ π' j) = _
      rw [Category.assoc, ← Category.assoc iB, hB, Category.id_comp,
        h2' i j fun h => hij (h ▸ rfl)]; rfl
  · rw [Fintype.sum_sum_type]
    change ∑ j, (pA ≫ π j) ≫ (ι j ≫ iA) + ∑ k, (pB ≫ π' k) ≫ (ι' k ≫ iB) = _
    have eA : ∑ j, (pA ≫ π j) ≫ (ι j ≫ iA) = pA ≫ (∑ j, π j ≫ ι j) ≫ iA := by
      rw [Preadditive.sum_comp, Preadditive.comp_sum]; simp only [Category.assoc]
    have eB : ∑ k, (pB ≫ π' k) ≫ (ι' k ≫ iB) = pB ≫ (∑ k, π' k ≫ ι' k) ≫ iB := by
      rw [Preadditive.sum_comp, Preadditive.comp_sum]; simp only [Category.assoc]
    rw [eA, eB, h3, h3', Category.id_comp, Category.id_comp, ht]

theorem isCompl_toSubmodule {X : FDRep ℚ G} {σ τ : Subrepresentation X.ρ} (h : IsCompl σ τ) :
    IsCompl σ.toSubmodule τ.toSubmodule := by
  refine IsCompl.of_eq ?_ ?_
  · rw [← Subrepresentation.toSubmodule_inf, h.inf_eq_bot]; rfl
  · rw [← Subrepresentation.toSubmodule_sup, h.sup_eq_top]; rfl

/-- The projection onto `σ` along a complementary subrepresentation `τ`. -/
def proj {X : FDRep ℚ G} (σ τ : Subrepresentation X.ρ) (h : IsCompl σ τ) : X ⟶ sub σ :=
  mkHom (Submodule.projectionOnto σ.toSubmodule τ.toSubmodule (isCompl_toSubmodule h))
    fun g x => by
      have hc := isCompl_toSubmodule h
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := x))
      have e1 := Submodule.projectionOnto_apply_left hc ⟨a, ha⟩
      have e2 := Submodule.projectionOnto_apply_right hc ⟨b, hb⟩
      have e3 := Submodule.projectionOnto_apply_left hc ⟨X.ρ g a, σ.2 g ha⟩
      have e4 := Submodule.projectionOnto_apply_right hc ⟨X.ρ g b, τ.2 g hb⟩
      simp only at e1 e2 e3 e4
      rw [map_add, map_add, map_add, e1, e2, e3, e4, add_zero, add_zero]
      rfl

variable [Finite G] [NeZero (Nat.card G : ℚ)]

theorem hasSimpleDecomp (X : FDRep ℚ G) : HasSimpleDecomp X := by
  suffices ∀ n, ∀ X : FDRep ℚ G, Module.finrank ℚ X = n → HasSimpleDecomp X from this _ X rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X hn
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    have : Subsingleton X := Module.finrank_zero_iff.1 hn
    refine ⟨Empty, inferInstance, inferInstance, Empty.elim, fun j => j.elim, fun j => j.elim,
      fun j => j.elim, fun j => j.elim, fun i => i.elim, ?_⟩
    exact lin_injective (LinearMap.ext fun x => Subsingleton.elim _ _)
  by_cases hirr : ∀ σ : Subrepresentation X.ρ, σ = ⊥ ∨ σ = ⊤
  · have hX : ∃ x : X, x ≠ 0 := Module.finrank_pos_iff_exists_ne_zero.1 (hn ▸ hpos)
    have := simple_of_irreducible X hX hirr
    refine ⟨Unit, inferInstance, inferInstance, fun _ => X, fun _ => 𝟙 X, fun _ => 𝟙 X,
      fun _ => inferInstance, fun _ => Category.comp_id _, fun i j h => absurd rfl h, ?_⟩
    simp
  push Not at hirr
  obtain ⟨σ, hσb, hσt⟩ := hirr
  obtain ⟨τ, hστ⟩ := exists_isCompl σ
  have hτt : τ ≠ ⊤ := fun h => hσb (by rw [← hστ.inf_eq_bot, h, inf_top_eq])
  have hτc : IsCompl τ σ := hστ.symm
  have hlt (ρ' : Subrepresentation X.ρ) (h : ρ' ≠ ⊤) : Module.finrank ℚ (sub ρ') < n := by
    rw [← hn]
    exact Submodule.finrank_lt fun h' => h (Subrepresentation.toSubmodule_injective h')
  refine hasSimpleDecomp_of_split (incl σ) (proj σ τ hστ) (incl τ) (proj τ σ hτc) ?_ ?_ ?_ ?_ ?_
    (ih _ (hlt σ hσt) _ rfl) (ih _ (hlt τ hτt) _ rfl)
  · exact lin_injective (LinearMap.ext fun a =>
      Submodule.projectionOnto_apply_left (isCompl_toSubmodule hστ) a)
  · exact lin_injective (LinearMap.ext fun a =>
      Submodule.projectionOnto_apply_left (isCompl_toSubmodule hτc) a)
  · exact lin_injective (LinearMap.ext fun a =>
      Submodule.projectionOnto_apply_right (isCompl_toSubmodule hτc) a)
  · exact lin_injective (LinearMap.ext fun a =>
      Submodule.projectionOnto_apply_right (isCompl_toSubmodule hστ) a)
  · refine lin_injective (LinearMap.ext fun x => ?_)
    have hc := isCompl_toSubmodule hστ
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := x))
    have e1 := Submodule.projectionOnto_apply_left hc ⟨a, ha⟩
    have e2 := Submodule.projectionOnto_apply_right hc ⟨b, hb⟩
    have e3 := Submodule.projectionOnto_apply_left (isCompl_toSubmodule hτc) ⟨b, hb⟩
    have e4 := Submodule.projectionOnto_apply_right (isCompl_toSubmodule hτc) ⟨a, ha⟩
    simp only at e1 e2 e3 e4
    simp only [lin_add, lin_comp, lin_incl, proj, lin_mkHom, lin_id, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.id_apply, map_add, e1, e2, e3, e4, Submodule.subtype_apply,
      add_zero, zero_add, map_zero]
    rfl

attribute [local instance] Abelian.hasFiniteBiproducts

theorem exists_iso_biproduct_simple (X : FDRep ℚ G) :
    ∃ (n : ℕ) (S : Fin n → FDRep ℚ G), (∀ i, Simple (S i)) ∧ Nonempty (X ≅ ⨁ S) := by
  classical
  obtain ⟨J, _, _, S, ι, π, hS, h1, h2, h3⟩ := hasSimpleDecomp X
  let e := Fintype.equivFin J
  let b : Bicone (S ∘ e.symm) :=
    { pt := X
      π := fun i => π (e.symm i)
      ι := fun i => ι (e.symm i)
      ι_π := fun i j => by
        by_cases h : i = j
        · subst h; simp [h1]
        · rw [dif_neg h]; exact h2 _ _ (e.symm.injective.ne h) }
  have hb : b.IsBilimit := isBilimitOfTotal b <| by
    rw [← h3]; exact e.symm.sum_comp (fun j => π j ≫ ι j)
  exact ⟨_, _, fun i => hS _, ⟨biproduct.uniqueUpToIso _ hb⟩⟩

end Decomp

section S3

/-- The symmetric group `S₃`. -/
abbrev S3 : Type := Equiv.Perm (Fin 3)

/-- The `3`-cycle `c = (0 1 2)`. -/
abbrev cy : S3 := finRotate 3

/-- The transposition `t = (1 2)`, fixing `0`. -/
abbrev tr : S3 := Equiv.swap 1 2

theorem s3_cases (g : S3) :
    g = 1 ∨ g = cy ∨ g = cy * cy ∨ g = tr ∨ g = cy * tr ∨ g = cy * cy * tr := by
  revert g; decide

theorem cy_cube : cy * cy * cy = 1 := by decide
theorem tr_sq : tr * tr = 1 := by decide
theorem tr_cy : tr * cy = cy * cy * tr := by decide
theorem tr_cy_cy : tr * cy * cy = cy * tr := by decide
theorem conj_cy (g : S3) : cy * g = g * cy ∨ cy * g = g * cy * cy := by revert g; decide

instance : NeZero (Nat.card S3 : ℚ) :=
  ⟨by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; norm_num⟩

theorem rep_mul {V : Type*} [AddCommGroup V] [Module ℚ V] (ρ : Representation ℚ S3 V) (a b : S3)
    (v : V) : ρ (a * b) v = ρ a (ρ b v) := by rw [map_mul]; rfl

/-- Equivariance for `S₃` is checked on the generators `c`, `t`. -/
theorem equivariant_of_gen {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W]
    [Module ℚ W] (ρ₁ : Representation ℚ S3 V) (ρ₂ : Representation ℚ S3 W) (f : V →ₗ[ℚ] W)
    (hc : ∀ x, f (ρ₁ cy x) = ρ₂ cy (f x)) (ht : ∀ x, f (ρ₁ tr x) = ρ₂ tr (f x)) (g : S3)
    (x : V) : f (ρ₁ g x) = ρ₂ g (f x) := by
  rcases s3_cases g with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [map_one, Module.End.one_apply, rep_mul, hc, ht]

/-- The one-dimensional representation of a character `χ : S₃ → ℚˣ`. -/
def lineRep (χ : S3 →* ℚˣ) : Representation ℚ S3 ℚ where
  toFun g := ((χ g : ℚˣ) : ℚ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_comm]

/-- The line `ℚ` with `S₃` acting through `χ`. -/
abbrev L (χ : S3 →* ℚˣ) : FDRep ℚ S3 := FDRep.of (lineRep χ)

theorem L_ρ (χ : S3 →* ℚˣ) (g : S3) (a : ℚ) : (L χ).ρ g a = (χ g : ℚ) * a := rfl

/-- The sign character with values in `ℚˣ`. -/
def sgnQ : S3 →* ℚˣ := (Units.map (Int.castRingHom ℚ : ℤ →* ℚ)).comp Equiv.Perm.sign

theorem sgnQ_cy : (sgnQ cy : ℚ) = 1 := by decide
theorem sgnQ_tr : (sgnQ tr : ℚ) = -1 := by decide

theorem unit_ρ (g : S3) (x : 𝟙_ (FDRep ℚ S3)) : (𝟙_ (FDRep ℚ S3)).ρ g x = x := rfl

theorem eigen_of_gen (X : FDRep ℚ S3) (χ : S3 →* ℚˣ) (w : X)
    (hc : X.ρ cy w = (χ cy : ℚ) • w) (ht : X.ρ tr w = (χ tr : ℚ) • w) (g : S3) :
    X.ρ g w = (χ g : ℚ) • w := by
  have h := equivariant_of_gen (lineRep χ) X.ρ (LinearMap.toSpanSingleton ℚ X w)
    (fun a => by
      change ((χ cy : ℚ) * a) • w = X.ρ cy (a • w)
      rw [map_smul, hc, smul_smul, mul_comm])
    (fun a => by
      change ((χ tr : ℚ) * a) • w = X.ρ tr (a • w)
      rw [map_smul, ht, smul_smul, mul_comm]) g 1
  change ((χ g : ℚ) * 1) • w = X.ρ g ((1 : ℚ) • w) at h
  rw [mul_one, one_smul] at h
  exact h.symm

theorem span_of_simple (X : FDRep ℚ S3) [Simple X] (χ : S3 →* ℚˣ) (w : X) (hw : w ≠ 0)
    (hχ : ∀ g, X.ρ g w = (χ g : ℚ) • w) (x : X) : ∃ a : ℚ, a • w = x := by
  let σ : Subrepresentation X.ρ := ⟨ℚ ∙ w, fun g v hv => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [map_smul, hχ, smul_smul]; exact Submodule.mem_span_singleton.2 ⟨_, rfl⟩⟩
  have hne : σ ≠ ⊥ := fun h => hw (by
    have : w ∈ σ.toSubmodule := Submodule.mem_span_singleton_self w
    rw [h] at this; exact (Submodule.mem_bot ℚ).1 this)
  have : x ∈ σ.toSubmodule := by rw [eq_top_of_simple σ hne]; trivial
  exact Submodule.mem_span_singleton.1 this

theorem line_iso (X : FDRep ℚ S3) (χ : S3 →* ℚˣ) (w : X) (hw : w ≠ 0)
    (hspan : ∀ x : X, ∃ a : ℚ, a • w = x) (hχ : ∀ g, X.ρ g w = (χ g : ℚ) • w) :
    Nonempty (X ≅ L χ) := by
  let f : ℚ →ₗ[ℚ] X := LinearMap.toSpanSingleton ℚ X w
  have hinj : Function.Injective f := fun a b h => smul_left_injective ℚ hw h
  refine ⟨(mkIso (X := L χ) (LinearEquiv.ofBijective f ⟨hinj, hspan⟩) fun g a => ?_).symm⟩
  change ((χ g : ℚ) * a) • w = X.ρ g (a • w)
  rw [map_smul, hχ, smul_smul, mul_comm]

theorem one_apply_val (g : S3) : ((1 : S3 →* ℚˣ) g : ℚ) = 1 := rfl

theorem unit_iso_L : Nonempty (𝟙_ (FDRep ℚ S3) ≅ L 1) :=
  line_iso _ 1 (1 : ℚ) (one_ne_zero (α := ℚ))
    (fun (x : ℚ) => ⟨x, mul_one x⟩)
    (fun g => by rw [unit_ρ, one_apply_val, one_smul])

theorem tmul_eq (p q : ℚ) : (p * q) • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = p ⊗ₜ q := by
  rw [mul_smul, ← TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul,
    smul_eq_mul, mul_one, mul_one]

theorem sgn_sq (g : S3) : (sgnQ g : ℚ) * sgnQ g = 1 := by
  have h : ((sgnQ g : ℚˣ) : ℚ) = ((Equiv.Perm.sign g : ℤˣ) : ℤ) := rfl
  rw [h, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

theorem sgn_tensor_iso : Nonempty (L sgnQ ⊗ L sgnQ ≅ L 1) := by
  refine line_iso _ 1 ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) : ℚ ⊗[ℚ] ℚ) (fun h => ?_) (fun x => ?_)
    (fun g => ?_)
  · have := congrArg (TensorProduct.lid ℚ ℚ) h
    simp at this
  · revert x
    refine fun (x : ℚ ⊗[ℚ] ℚ) => ⟨TensorProduct.lid ℚ ℚ x, ?_⟩
    change (TensorProduct.lid ℚ ℚ x) • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, zero_smul]
    | tmul p q => rw [TensorProduct.lid_tmul, smul_eq_mul, tmul_eq]
    | add x y hx hy => rw [map_add, add_smul, hx, hy]
  · change ((sgnQ g : ℚ) * 1) ⊗ₜ[ℚ] ((sgnQ g : ℚ) * 1) = ((1 : S3 →* ℚˣ) g : ℚ) • _
    rw [one_apply_val, one_smul, mul_one, ← tmul_eq, sgn_sq, one_smul]

theorem invertible_of_iso {X Y : FDRep ℚ S3} (e : X ≅ Y) (h : invertibleObjects _ Y) :
    invertibleObjects _ X := by
  obtain ⟨Z, ⟨e1⟩, ⟨e2⟩⟩ := h
  exact ⟨Z, ⟨whiskerRightIso e Z ≪≫ e1⟩, ⟨whiskerLeftIso Z e ≪≫ e2⟩⟩

theorem invertible_L1 : invertibleObjects _ (L 1) :=
  invertible_of_iso unit_iso_L.some.symm (ObjectProperty.prop_unit _)

theorem invertible_Lsgn : invertibleObjects _ (L sgnQ) :=
  ⟨L sgnQ, ⟨sgn_tensor_iso.some ≪≫ unit_iso_L.some.symm⟩,
    ⟨sgn_tensor_iso.some ≪≫ unit_iso_L.some.symm⟩⟩

theorem finrank_eq_one_of_invertible {X : FDRep ℚ S3} (h : invertibleObjects _ X) :
    Module.finrank ℚ X = 1 := by
  obtain ⟨Y, ⟨e⟩, -⟩ := h
  have h1 := (FDRep.isoToLinearEquiv e).finrank_eq
  change Module.finrank ℚ (X ⊗[ℚ] Y) = Module.finrank ℚ ℚ at h1
  rw [Module.finrank_tensorProduct, Module.finrank_self] at h1
  exact Nat.eq_one_of_mul_eq_one_right h1

/-- The permutation representation of `S₃` on `ℚ³`, `(g f)(i) = f(g⁻¹ i)`. -/
def permRep : Representation ℚ S3 (Fin 3 → ℚ) where
  toFun g := LinearMap.funLeft ℚ ℚ ⇑g⁻¹
  map_one' := rfl
  map_mul' _ _ := rfl

theorem permRep_apply (g : S3) (f : Fin 3 → ℚ) (i : Fin 3) : permRep g f i = f (g⁻¹ i) := rfl

/-- The sum-zero functions, a subrepresentation of `ℚ³`. -/
def stdSub : Subrepresentation (FDRep.of permRep).ρ where
  toSubmodule :=
    { carrier := {f | ∑ i, f i = 0}
      add_mem' {f g} hf hg := by simp_all [Finset.sum_add_distrib]
      zero_mem' := Finset.sum_eq_zero fun _ _ => rfl
      smul_mem' c f hf := by simp_all [← Finset.mul_sum] }
  apply_mem_toSubmodule g f hf := by
    change ∑ i, f (g⁻¹ i) = 0
    rw [Equiv.sum_comp (g⁻¹ : S3) f]; exact hf

/-- The standard two-dimensional representation of `S₃`. -/
abbrev Std : FDRep ℚ S3 := sub stdSub

theorem mem_std (f : Fin 3 → ℚ) : f ∈ stdSub.toSubmodule ↔ f 0 + f 1 + f 2 = 0 := by
  change ∑ i, f i = 0 ↔ _
  rw [Fin.sum_univ_three]

theorem std_ρ_val (g : S3) (z : Std) (i : Fin 3) : (Std.ρ g z).1 i = z.1 (g⁻¹ i) := rfl

@[simp] theorem std_rep_val (g : S3) (z : stdSub.toSubmodule) (i : Fin 3) :
    (stdSub.toRepresentation g z).1 i = z.1 (g⁻¹ i) := rfl

theorem cyi0 : (cy⁻¹ : S3) 0 = 2 := by decide
theorem cyi1 : (cy⁻¹ : S3) 1 = 0 := by decide
theorem cyi2 : (cy⁻¹ : S3) 2 = 1 := by decide
theorem tri0 : (tr⁻¹ : S3) 0 = 0 := by decide
theorem sw0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
theorem tri1 : (tr⁻¹ : S3) 1 = 2 := by decide
theorem tri2 : (tr⁻¹ : S3) 2 = 1 := by decide

/-- `e₁ = (0, 1, -1)`. -/
def e1 : Std := ⟨![0, 1, -1], by rw [mem_std]; simp⟩

theorem sub_tr (z : Std) : z - Std.ρ tr z = (z.1 1 - z.1 2) • e1 := by
  refine Subtype.ext (funext fun i => ?_)
  change z.1 i - z.1 (tr⁻¹ i) = (z.1 1 - z.1 2) * e1.1 i
  fin_cases i <;> simp [sw0, e1]

theorem std_irred (σ : Subrepresentation Std.ρ) : σ = ⊥ ∨ σ = ⊤ := by
  by_cases h : σ = ⊥
  · exact Or.inl h
  right
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ σ.toSubmodule, x ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun h' => h ?_
    exact Subrepresentation.toSubmodule_injective h'
  have hsum := (mem_std x.1).1 x.2
  have key (z : Std) (hz : z ∈ σ.toSubmodule) (hne : z.1 1 ≠ z.1 2) : e1 ∈ σ.toSubmodule := by
    have h1 : z - Std.ρ tr z ∈ σ.toSubmodule := sub_mem hz (σ.2 tr hz)
    rw [sub_tr] at h1
    have := σ.toSubmodule.smul_mem (z.1 1 - z.1 2)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul] at this
  have he1 : e1 ∈ σ.toSubmodule := by
    by_cases h12 : x.1 1 = x.1 2
    · refine key (Std.ρ cy x) (σ.2 cy hx) ?_
      rw [std_ρ_val, std_ρ_val, cyi1, cyi2]
      intro h01
      apply hx0; ext i; fin_cases i <;> simp <;> linarith
    · exact key x hx h12
  have he2 : Std.ρ cy e1 ∈ σ.toSubmodule := σ.2 cy he1
  ext z
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  have hz := (mem_std z.1).1 z.2
  have : z = z.1 1 • e1 - z.1 0 • Std.ρ cy e1 := by
    refine Subtype.ext (funext fun i => ?_)
    change z.1 i = z.1 1 * e1.1 i - z.1 0 * e1.1 (cy⁻¹ i)
    fin_cases i <;> simp [cyi0, cyi1, cyi2, e1] <;> linarith
  rw [this]
  exact sub_mem (σ.toSubmodule.smul_mem _ he1) (σ.toSubmodule.smul_mem _ he2)

theorem e1_ne_zero : e1 ≠ 0 := fun h => by
  have := congrArg (fun z : Std => z.1 1) h
  simp [e1] at this

instance : Simple Std := simple_of_irreducible Std ⟨e1, e1_ne_zero⟩ std_irred

/-- The sum-zero function `(2/3, -1/3, -1/3)`. -/
def f0 : Std := ⟨![2 / 3, -1 / 3, -1 / 3], by
  rw [mem_std]; change (2 / 3 : ℚ) + -1 / 3 + -1 / 3 = 0; norm_num⟩

theorem classify (X : FDRep ℚ S3) [Simple X] :
    Nonempty (X ≅ L 1) ∨ Nonempty (X ≅ L sgnQ) ∨ Nonempty (X ≅ Std) := by
  obtain ⟨x, hx⟩ := exists_ne_zero_of_simple X
  let K : Subrepresentation X.ρ := ⟨LinearMap.ker (X.ρ cy - LinearMap.id), fun g v hv => by
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hv ⊢
    rcases conj_cy g with h | h
    · rw [← rep_mul, h, rep_mul, hv]
    · rw [← rep_mul, h, rep_mul, rep_mul, hv, hv]⟩
  have hmemK (v : X) : v ∈ K.toSubmodule ↔ X.ρ cy v = v := by
    change ((X.ρ cy - LinearMap.id : X →ₗ[ℚ] X) v = 0) ↔ _
    rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  have htt (v : X) : X.ρ tr (X.ρ tr v) = v := by rw [← rep_mul, tr_sq, map_one]; rfl
  by_cases hK : K = ⊥
  · have hK' (v : X) (hv : X.ρ cy v = v) : v = 0 := by
      have : v ∈ K.toSubmodule := (hmemK v).2 hv
      rw [hK] at this; exact (Submodule.mem_bot ℚ).1 this
    obtain ⟨u, hu0, hut⟩ : ∃ u : X, u ≠ 0 ∧ X.ρ tr u = u := by
      by_cases h1 : x + X.ρ tr x = 0
      · refine ⟨X.ρ cy x + X.ρ tr (X.ρ cy x), fun h2 => hx ?_, ?_⟩
        · have ht : X.ρ tr x = -x := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h1
          have e : X.ρ tr (X.ρ cy x) = -X.ρ cy (X.ρ cy x) := by
            rw [← rep_mul, tr_cy, rep_mul, rep_mul, ht, map_neg, map_neg]
          rw [e, ← sub_eq_add_neg, sub_eq_zero] at h2
          have h3 : X.ρ cy x = 0 := hK' _ h2.symm
          have : x = X.ρ (cy * cy) (X.ρ cy x) := by
            rw [← rep_mul, cy_cube, map_one]; rfl
          rw [this, h3, map_zero]
        · rw [map_add, htt, add_comm]
      · exact ⟨_, h1, by rw [map_add, htt, add_comm]⟩
    let Φ : (Fin 3 → ℚ) →ₗ[ℚ] X := (LinearMap.proj 0).smulRight u +
      (LinearMap.proj 1).smulRight (X.ρ cy u) + (LinearMap.proj 2).smulRight (X.ρ (cy * cy) u)
    have hΦ (f : Fin 3 → ℚ) : Φ f = f 0 • u + f 1 • X.ρ cy u + f 2 • X.ρ (cy * cy) u := rfl
    have h1 : X.ρ tr (X.ρ cy u) = X.ρ (cy * cy) u := by rw [← rep_mul, tr_cy, rep_mul, hut]
    have h2 : X.ρ tr (X.ρ (cy * cy) u) = X.ρ cy u := by
      rw [← rep_mul, ← mul_assoc, tr_cy_cy, rep_mul, hut]
    have h3 : X.ρ cy (X.ρ cy u) = X.ρ (cy * cy) u := (rep_mul _ _ _ _).symm
    have h4 : X.ρ cy (X.ρ (cy * cy) u) = u := by
      rw [← rep_mul, ← mul_assoc, cy_cube, map_one]; rfl
    have heq := equivariant_of_gen permRep X.ρ Φ
      (fun f => by
        rw [hΦ, hΦ, permRep_apply, permRep_apply, permRep_apply, cyi0, cyi1, cyi2]
        simp only [map_add, map_smul, h3, h4]; abel)
      (fun f => by
        rw [hΦ, hΦ, permRep_apply, permRep_apply, permRep_apply, tri0, tri1, tri2]
        simp only [map_add, map_smul, hut, h1, h2]; abel)
    let Ψ : Std ⟶ X := mkHom (Φ ∘ₗ stdSub.toSubmodule.subtype) fun g z => heq g z.1
    have hs : u + X.ρ cy u + X.ρ (cy * cy) u = 0 := hK' _ (by
      simp only [map_add, h3, h4]; abel)
    have hΨ : lin Ψ f0 = u := by
      change Φ f0.1 = u
      rw [hΦ]
      simp only [f0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      linear_combination (norm := module) (-1 / 3 : ℚ) • hs
    have hinj : Function.Injective (lin Ψ) := by
      rcases std_irred (kerSub Ψ) with h | h
      · rw [← LinearMap.ker_eq_bot]
        exact congrArg Subrepresentation.toSubmodule h
      · have : f0 ∈ (kerSub Ψ).toSubmodule := by rw [h]; trivial
        exact absurd (hΨ ▸ LinearMap.mem_ker.1 this) hu0
    have hsurj : Function.Surjective (lin Ψ) := by
      have hne : rangeSub Ψ ≠ ⊥ := fun h => hu0 <| by
        have : u ∈ (rangeSub Ψ).toSubmodule := ⟨f0, hΨ⟩
        rw [h] at this; exact (Submodule.mem_bot ℚ).1 this
      intro y
      have : y ∈ (rangeSub Ψ).toSubmodule := by rw [eq_top_of_simple _ hne]; trivial
      exact this
    exact Or.inr (Or.inr
      ⟨(mkIso (LinearEquiv.ofBijective (lin Ψ) ⟨hinj, hsurj⟩) (lin_comm Ψ)).symm⟩)
  · have hKt := eq_top_of_simple K hK
    have hc (v : X) : X.ρ cy v = v := (hmemK v).1 (by rw [hKt]; trivial)
    by_cases h1 : x + X.ρ tr x = 0
    · have ht : X.ρ tr x = -x := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h1
      have hχ := eigen_of_gen X sgnQ x (by rw [hc, sgnQ_cy, one_smul])
        (by rw [ht, sgnQ_tr, neg_one_smul])
      exact Or.inr (Or.inl (line_iso X sgnQ x hx (span_of_simple X sgnQ x hx hχ) hχ))
    · have hχ := eigen_of_gen X 1 (x + X.ρ tr x) (by rw [hc, one_apply_val, one_smul])
        (by rw [map_add, htt, one_apply_val, one_smul, add_comm])
      exact Or.inl (line_iso X 1 _ h1 (span_of_simple X 1 _ h1 hχ) hχ)

theorem finrank_end_unit : Module.finrank ℚ (𝟙_ (FDRep ℚ S3) ⟶ 𝟙_ (FDRep ℚ S3)) = 1 := by
  let e : (𝟙_ (FDRep ℚ S3) ⟶ 𝟙_ (FDRep ℚ S3)) ≃ₗ[ℚ] ℚ :=
    { toFun φ := lin φ (1 : ℚ)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun a := a • 𝟙 (𝟙_ (FDRep ℚ S3))
      left_inv φ := by
        apply lin_injective
        rw [lin_smul, lin_id]
        refine LinearMap.ext_ring ?_
        rw [LinearMap.smul_apply, LinearMap.id_apply]
        exact mul_one (M := ℚ) _
      right_inv a := by
        dsimp only
        rw [lin_smul, lin_id, LinearMap.smul_apply, LinearMap.id_apply]
        exact mul_one (M := ℚ) a }
  rw [e.finrank_eq, Module.finrank_self]

/-- Rigidity of `Rep_ℚ(S₃)`: Mathlib's right duals, left duals through the symmetric braiding. -/
noncomputable instance : RigidCategory (FDRep ℚ S3) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

theorem std_not_invertible : ¬ invertibleObjects _ Std := fun h => by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' e1 e1_ne_zero).1
    (finrank_eq_one_of_invertible h) (Std.ρ cy e1)
  have h0 := congrArg (fun z : Std => z.1 0) hc
  change c * e1.1 0 = e1.1 (cy⁻¹ 0) at h0
  rw [cyi0] at h0
  simp [e1] at h0

/-- The class of the standard representation in `O(Rep_ℚ(S₃))`. -/
def stdClass : SimpleClass (FDRep ℚ S3) :=
  ⟨_root_.Quotient.mk _ Std, Simple.of_iso
    (Nonempty.some (α := _ ≅ Std) (_root_.Quotient.mk_out (s := isIsomorphicSetoid _) Std))⟩

end S3

end RepS3

end ZPlusRingExamplesSanity
