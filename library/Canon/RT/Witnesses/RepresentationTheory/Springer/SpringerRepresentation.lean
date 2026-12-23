import Canon.RepresentationTheory.Springer.SpringerRepresentation
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Constructions

noncomputable section

namespace RT.Witnesses.RepresentationTheory.Springer.SpringerRepresentation

open Matrix

/-- `𝔤𝔩₂(ℂ)`, as a type of its own so that `GL₂(ℂ)` acts by conjugation (the adjoint action)
rather than by left multiplication. -/
@[ext]
structure GlTwo where
  /-- The underlying `2 × 2` matrix. -/
  mat : Matrix (Fin 2) (Fin 2) ℂ

/-- The adjoint action `g • X = g X g⁻¹` of `GL₂(ℂ)` on `𝔤𝔩₂(ℂ)`. -/
instance : MulAction (GL (Fin 2) ℂ) GlTwo where
  smul g X := ⟨(g : Matrix (Fin 2) (Fin 2) ℂ) * X.mat * ((g⁻¹ : GL (Fin 2) ℂ) : Matrix _ _ ℂ)⟩
  one_smul X := GlTwo.ext (show ((1 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * X.mat *
    ((1⁻¹ : GL (Fin 2) ℂ) : Matrix _ _ ℂ) = X.mat by simp)
  mul_smul g h X := GlTwo.ext (show ((g * h : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * X.mat *
      (((g * h)⁻¹ : GL (Fin 2) ℂ) : Matrix _ _ ℂ) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) * ((h : Matrix (Fin 2) (Fin 2) ℂ) * X.mat *
        ((h⁻¹ : GL (Fin 2) ℂ) : Matrix _ _ ℂ)) * ((g⁻¹ : GL (Fin 2) ℂ) : Matrix _ _ ℂ)
    by simp only [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc])

/-- The zero matrix of `𝔤𝔩₂(ℂ)`. -/
def zeroGl : GlTwo := ⟨0⟩

/-- Conjugation fixes the zero matrix. -/
theorem smul_zeroGl (g : GL (Fin 2) ℂ) : g • zeroGl = zeroGl :=
  GlTwo.ext (show (g : Matrix (Fin 2) (Fin 2) ℂ) * 0 * ((g⁻¹ : GL (Fin 2) ℂ) : Matrix _ _ ℂ) = 0
    by simp)

/-- `g • x = 0` iff `x = 0`. -/
theorem smul_eq_zeroGl_iff (g : GL (Fin 2) ℂ) (x : GlTwo) : g • x = zeroGl ↔ x = zeroGl :=
  ⟨fun h => by rw [← inv_smul_smul g x, h, smul_zeroGl], fun h => by rw [h, smul_zeroGl]⟩

/-- The Borel subalgebra `𝔟` of upper-triangular matrices. -/
def borelAlg : Set GlTwo := {X | X.mat 1 0 = 0}

/-- The nilpotent cone `𝒩` of `𝔤𝔩₂(ℂ)`. -/
def nilCone : Set GlTwo := {X | IsNilpotent X.mat}

theorem det_ne_zero (g : GL (Fin 2) ℂ) : (g : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 :=
  (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit |>.ne_zero

/-- The Borel subgroup `B ⊆ GL₂(ℂ)` of upper-triangular matrices. -/
def borel : Subgroup (GL (Fin 2) ℂ) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0}
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] at *
    rw [hg, hh]; ring
  one_mem' := by simp
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at *
    have h1 : ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * g = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h10 := congrFun (congrFun h1 1) 0
    have hd := det_ne_zero g
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hg, mul_zero, add_zero,
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at h10
    rw [Matrix.det_fin_two, hg, mul_zero, sub_zero] at hd
    exact (mul_eq_zero.1 h10).resolve_right (left_ne_zero_of_mul hd)

/-- `δ = diag(1, 2)` as a matrix. -/
def dMat : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 2]

/-- `diag(2, 1)`, the conjugate of `δ` by the simple reflection. -/
def dSwap : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![2, 1]

/-- The regular semisimple element `δ = diag(1, 2)` of `GL₂(ℂ)`. -/
def delta : GL (Fin 2) ℂ :=
  ⟨dMat, diagonal ![1, 1 / 2],
    by rw [dMat, diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; fin_cases i <;> norm_num,
    by rw [dMat, diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; fin_cases i <;> norm_num⟩

/-- The diagonal torus `T ⊆ GL₂(ℂ)`, as the centraliser of `δ = diag(1, 2)`. -/
def torus : Subgroup (GL (Fin 2) ℂ) := Subgroup.centralizer {delta}

theorem dMat_entries :
    dMat 0 0 = 1 ∧ dMat 0 1 = 0 ∧ dMat 1 0 = 0 ∧ dMat 1 1 = 2 := by
  simp [dMat]

theorem dSwap_ne_dMat : dSwap ≠ dMat := fun h => by
  have := congrFun (congrFun h 0) 0
  norm_num [dSwap, dMat] at this

theorem three_sub_dMat : (3 : Matrix (Fin 2) (Fin 2) ℂ) - dMat = dSwap := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [dMat, dSwap, Matrix.ofNat_apply]

theorem three_sub_dSwap : (3 : Matrix (Fin 2) (Fin 2) ℂ) - dSwap = dMat := by
  rw [← three_sub_dMat, sub_sub_cancel]

/-- A matrix commuting with `diag(1, 2)` has zero off-diagonal entries. -/
theorem offdiag_of_commute (X : Matrix (Fin 2) (Fin 2) ℂ) (hc : dMat * X = X * dMat) :
    X 0 1 = 0 ∧ X 1 0 = 0 := by
  have h01 := congrFun (congrFun hc 0) 1
  have h10 := congrFun (congrFun hc 1) 0
  simp [dMat, diagonal_mul, mul_diagonal] at h01 h10
  exact ⟨by linear_combination -h01, by linear_combination h10⟩

/-- A matrix commuting with `diag(1, 2)`, of trace `3` and determinant `2`, is `diag(1, 2)` or
`diag(2, 1)`. -/
theorem eq_dMat_or_dSwap (X : Matrix (Fin 2) (Fin 2) ℂ) (hc : dMat * X = X * dMat)
    (ht : X.trace = 3) (hd : X.det = 2) : X = dMat ∨ X = dSwap := by
  obtain ⟨hb, hc'⟩ := offdiag_of_commute X hc
  rw [Matrix.trace_fin_two] at ht
  rw [Matrix.det_fin_two] at hd
  have hq : (X 0 0 - 1) * (X 0 0 - 2) = 0 := by
    linear_combination -hd + X 0 0 * ht - X 1 0 * hb
  rw [Matrix.eta_fin_two X]
  rcases mul_eq_zero.1 hq with h | h
  · have ha : X 0 0 = 1 := by linear_combination h
    have hd' : X 1 1 = 2 := by linear_combination ht - h
    left; rw [ha, hd', hb, hc']
    ext i j; fin_cases i <;> fin_cases j <;> simp [dMat]
  · have ha : X 0 0 = 2 := by linear_combination h
    have hd' : X 1 1 = 1 := by linear_combination ht - h
    right; rw [ha, hd', hb, hc']
    ext i j; fin_cases i <;> fin_cases j <;> simp [dSwap]

theorem mem_torus_iff (h : GL (Fin 2) ℂ) :
    h ∈ torus ↔
      (h : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 ∧ (h : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
  rw [torus, Subgroup.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  constructor
  · intro hc
    have := congrArg Units.val hc
    simp only [Units.val_mul] at this
    exact offdiag_of_commute _ this
  · rintro ⟨h01, h10⟩
    refine Units.ext ?_
    simp only [Units.val_mul]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [delta, dMat, diagonal_mul, mul_diagonal, h01, h10, mul_comm]

/-- The Weyl group `W = N_G(T)/T` of `GL₂(ℂ)`. -/
abbrev WeylGroup : Type :=
  Subgroup.normalizer (torus : Set (GL (Fin 2) ℂ)) ⧸
    torus.subgroupOf (Subgroup.normalizer (torus : Set (GL (Fin 2) ℂ)))

/-- Conjugation `X ↦ g X g⁻¹` of matrices. -/
def conjM (g : GL (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (g : Matrix (Fin 2) (Fin 2) ℂ) * X * ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)

theorem conjM_mul (g h : GL (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    conjM (g * h) X = conjM g (conjM h X) := by
  simp only [conjM, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

theorem conjM_three_sub (g : GL (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    conjM g (3 - X) = 3 - conjM g X := by
  have h3 : (g : Matrix (Fin 2) (Fin 2) ℂ) * 3 = 3 * g := (Commute.ofNat_right _ 3).eq
  rw [conjM, conjM, Matrix.mul_sub, Matrix.sub_mul, h3, Matrix.mul_assoc, Units.mul_inv,
    Matrix.mul_one]

/-- For `n ∈ N_G(T)`, `n δ n⁻¹` is `diag(1, 2)` or `diag(2, 1)`. -/
theorem conjM_cases (n : Subgroup.normalizer (torus : Set (GL (Fin 2) ℂ))) :
    conjM n dMat = dMat ∨ conjM n dMat = dSwap := by
  have hmem : (n : GL (Fin 2) ℂ) * delta * (n : GL (Fin 2) ℂ)⁻¹ ∈ torus :=
    (Subgroup.mem_normalizer_iff.1 n.2 delta).1
      (Subgroup.mem_centralizer_iff.2 fun _ hh => by rw [Set.mem_singleton_iff.1 hh])
  have hc : dMat * conjM n dMat = conjM n dMat * dMat := by
    have := Subgroup.mem_centralizer_iff.1 hmem delta rfl
    have := congrArg Units.val this
    simpa [conjM, delta, Matrix.mul_assoc] using this
  refine eq_dMat_or_dSwap _ hc ?_ ?_
  · rw [conjM, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.one_mul]
    simp [dMat]; norm_num
  · rw [conjM, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, one_mul]
    simp [dMat]

/-- The sign character of `N_G(T)`: `+1` if `n` fixes `δ` (`n ∈ T`), `-1` if `n δ n⁻¹ = diag(2,1)`
(`n` represents the simple reflection). -/
def signN : Subgroup.normalizer (torus : Set (GL (Fin 2) ℂ)) →* ℚˣ where
  toFun n := by
    classical
    exact if conjM n dMat = dMat then 1 else -1
  map_one' := by simp [conjM]
  map_mul' n m := by
    classical
    change (if conjM (n * m : Subgroup.normalizer (torus : Set (GL (Fin 2) ℂ))) dMat = dMat
      then (1 : ℚˣ) else -1) = (if conjM n dMat = dMat then 1 else -1) *
        (if conjM m dMat = dMat then 1 else -1)
    rw [Subgroup.coe_mul, conjM_mul]
    rcases conjM_cases m with hm | hm <;> rw [hm]
    · rw [if_pos rfl, mul_one]
    · rw [if_neg dSwap_ne_dMat, ← three_sub_dMat, conjM_three_sub]
      rcases conjM_cases n with hn | hn <;> rw [hn]
      · rw [three_sub_dMat, if_neg dSwap_ne_dMat, if_pos rfl, one_mul]
      · rw [three_sub_dSwap, if_pos rfl, if_neg dSwap_ne_dMat]; norm_num

theorem torus_le_ker :
    torus.subgroupOf (Subgroup.normalizer (torus : Set (GL (Fin 2) ℂ))) ≤ signN.ker := by
  classical
  intro t ht
  rw [Subgroup.mem_subgroupOf] at ht
  have hc := Subgroup.mem_centralizer_iff.1 ht delta rfl
  have hfix : conjM t dMat = dMat := by
    have := congrArg Units.val hc
    simp only [Units.val_mul] at this
    rw [conjM, show dMat = (delta : Matrix (Fin 2) (Fin 2) ℂ) from rfl, ← this,
      Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  rw [MonoidHom.mem_ker]
  show (if conjM t dMat = dMat then 1 else -1 : ℚˣ) = 1
  rw [if_pos hfix]

/-- The sign character `W = N_G(T)/T → {±1}` of `W ≅ S₂`. -/
def sign : WeylGroup →* ℚˣ := QuotientGroup.lift _ signN torus_le_ker

/-- The antidiagonal permutation matrix, a representative of the simple reflection. -/
def swapMat : GL (Fin 2) ℂ :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

theorem swapMat_inv : swapMat⁻¹ = swapMat :=
  Units.ext (by simp [swapMat])

theorem swapMat_mem_normalizer :
    swapMat ∈ Subgroup.normalizer (torus : Set (GL (Fin 2) ℂ)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  rw [mem_torus_iff, mem_torus_iff, swapMat_inv]
  simp [swapMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  tauto

/-- The simple reflection `s ∈ W`. -/
def simpleRefl : WeylGroup := QuotientGroup.mk ⟨swapMat, swapMat_mem_normalizer⟩

/-- The sign character is nontrivial: `sign s = -1`. -/
theorem sign_simpleRefl : sign simpleRefl = -1 := by
  classical
  show (if conjM swapMat dMat = dMat then 1 else -1 : ℚˣ) = -1
  have : conjM swapMat dMat = dSwap := by
    rw [conjM, swapMat_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [swapMat, dMat, dSwap, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  rw [this, if_neg dSwap_ne_dMat]

open CategoryTheory in
/-- A linear map commutes with multiplication by a scalar. -/
theorem comp_lsmul {M N : ModuleCat ℚ} (f : M ⟶ N) (c : ℚ) :
    f ≫ ModuleCat.ofHom (Algebra.lsmul ℚ ℚ N c) = ModuleCat.ofHom (Algebra.lsmul ℚ ℚ M c) ≫ f :=
  ModuleCat.hom_ext (LinearMap.ext fun v => (map_smul f.hom c v).symm)

open Classical CategoryTheory AlgebraicTopology in
/-- The Springer representation of `GL₂(ℂ)` (`T` diagonal, `B` upper-triangular,
`𝒩` the nilpotent cone): `W ≅ S₂` acts on `H_2(B₀; ℚ) = H_2(G/B) = H_2(ℙ¹)` by its sign
character, and trivially on every other `H_i(Bₓ; ℚ)` (these vanish, except `H_0` of a nonempty
fibre, where the law `rep_zero` asks for the trivial action).
This is only the family of representations, not a term of `SpringerRepresentation`: the laws
`rep_zero` and `rep_equivariant` are proved below, but the law `rep_deck` is not proved here.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
  algebraic maps*, §4.2.2, unnumbered (p. 61-62, prose): at `x = 0` the classical `W`-action on
  `H^*(G/B)`, sign in top degree. Catalogue: rt-con-springer-representation -/
def springerGL2 (x : GlTwo) (i : ℕ) :
    Representation ℚ WeylGroup
      ((TopCat.singularHomology ℚ i).obj
        (TopCat.of ↥{y : FlagVariety borel |
          (y, x) ∈ FlagVariety.springerResolution borel borelAlg nilCone})) :=
  if x = zeroGl ∧ i = 2 then
    (Algebra.lsmul ℚ ℚ _).toMonoidHom.comp ((Units.coeHom ℚ).comp sign)
  else Representation.trivial ℚ _ _

/-- The law `rep_zero`: `W` acts trivially on `H_0(Bₓ; ℚ)`. -/
theorem springerGL2_rep_zero (x : GlTwo) (w : WeylGroup) : springerGL2 x 0 w = 1 := by
  have h : ¬(x = zeroGl ∧ (0 : ℕ) = 2) := fun h => absurd h.2 (by decide)
  unfold springerGL2
  rw [if_neg h]
  rfl

open CategoryTheory AlgebraicTopology in
/-- The law `rep_equivariant`, here for every continuous map `Bₓ → B_{g•x}`: the map induced on
`H_i` intertwines the actions. -/
theorem springerGL2_rep_equivariant (g : GL (Fin 2) ℂ) (x : GlTwo) (i : ℕ)
    (φ : C(↥{y : FlagVariety borel |
        (y, x) ∈ FlagVariety.springerResolution borel borelAlg nilCone},
      ↥{y : FlagVariety borel |
        (y, g • x) ∈ FlagVariety.springerResolution borel borelAlg nilCone}))
    (w : WeylGroup) :
    (TopCat.singularHomology ℚ i).map (TopCat.ofHom φ) ≫
        ModuleCat.ofHom (springerGL2 (g • x) i w) =
      ModuleCat.ofHom (springerGL2 x i w) ≫
        (TopCat.singularHomology ℚ i).map (TopCat.ofHom φ) := by
  have hc : (g • x = zeroGl ∧ i = 2) ↔ (x = zeroGl ∧ i = 2) := by rw [smul_eq_zeroGl_iff]
  unfold springerGL2
  by_cases h : x = zeroGl ∧ i = 2
  · rw [if_pos h, if_pos (hc.2 h)]
    exact comp_lsmul ((TopCat.singularHomology ℚ i).map (TopCat.ofHom φ)) ((sign w : ℚˣ) : ℚ)
  · rw [if_neg h, if_neg (mt hc.1 h)]
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- On `H_2(B₀) = H_2(ℙ¹)` the simple reflection acts by `-1`. -/
theorem springerGL2_rep_two_simpleRefl : springerGL2 zeroGl 2 simpleRefl = -1 := by
  classical
  simp only [springerGL2, and_self, if_true]
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, sign_simpleRefl]
  ext v
  simp

end RT.Witnesses.RepresentationTheory.Springer.SpringerRepresentation
