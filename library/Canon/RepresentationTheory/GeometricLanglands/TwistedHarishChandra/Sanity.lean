import Canon.Lemmas.ComplementaryLemmas.HarishChandraPair.Orthogonal
import Canon.Lemmas.ComplementaryLemmas.HeisenbergPair.Pair
import Canon.Lemmas.ComplementaryLemmas.OperBracket.SlTwoLoop
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Comodule
import Canon.RepresentationTheory.GeometricLanglands.TwistedHarishChandra

universe u v

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaurentSeries

variable (k : Type u) [Field k] (ι : Type v) [Fintype ι] [DecidableEq ι]

/-- `r((t₁ - t₂)^{-1} dt₂) = -id`: `Res_{t₂=t} f(t₂) dt₂ / (t - t₂) = -f(t)`.
Catalogue: rt-con-geometric-construction-central-extension-differential-operat. -/
theorem diagonalResidue_simplePole (f : ι → LaurentSeries k) :
    diagonalResidue k ι (Finsupp.single 0 1) f = -f := by
  funext i
  simp only [diagonalResidue, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finsupp.sum_single_index (by simp)]
  simp [Matrix.one_apply]

/-- `r((t₁ - t₂)^{-2} dt₂) = ∂`: on `t²` it gives `2t`.
Catalogue: rt-con-geometric-construction-central-extension-differential-operat. -/
theorem diagonalResidue_doublePole_sq :
    diagonalResidue k ι (Finsupp.single 1 1) (fun _ ↦ HahnSeries.single 2 1) =
      fun _ ↦ HahnSeries.single 1 2 := by
  funext i
  simp only [diagonalResidue, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finsupp.sum_single_index (by simp)]
  simp [Matrix.one_apply]

/-- The coefficient sits at `t₁`: `r(t₁ (t₁ - t₂)^{-2} dt₂) = t ∂` kills the constants.
Catalogue: rt-con-geometric-construction-central-extension-differential-operat. -/
theorem diagonalResidue_eulerPole_one :
    diagonalResidue k ι (Finsupp.single 1 (Matrix.diagonal fun _ ↦ HahnSeries.single 1 1))
      (fun _ ↦ HahnSeries.single 0 1) = 0 := by
  have h : hasseDeriv k 1 (1 : LaurentSeries k) = 0 := by
    rw [← HahnSeries.single_zero_one, hasseDeriv_single]
    simp
  funext i
  simp only [diagonalResidue, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finsupp.sum_single_index (by simp)]
  simp [h]

end LaurentSeries

namespace LaurentSeries

/-- A coefficient of a product of Laurent series with supports bounded below, as a sum
over an interval. -/
theorem coeff_mul_eq_sum_Icc {k : Type*} [Field k] (x y : LaurentSeries k) (a Mx My : ℤ)
    (hx : ∀ i, x.coeff i ≠ 0 → Mx ≤ i) (hy : ∀ j, y.coeff j ≠ 0 → My ≤ j) :
    (x * y).coeff a = ∑ i ∈ Finset.Icc Mx (a - My), x.coeff i * y.coeff (a - i) := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_bij_ne_zero (fun ij _ _ ↦ ij.1) (fun ij h _ ↦ ?_) (fun ij h _ ij' h' _ e ↦ ?_)
    (fun i hi hne ↦ ?_) (fun ij h _ ↦ ?_)
  · rw [Finset.mem_antidiagonal] at h
    have h1 := hx _ h.1
    have h2 := hy _ h.2.1
    rw [Finset.mem_Icc]; omega
  · rw [Finset.mem_antidiagonal] at h h'
    exact Prod.ext e (by omega)
  · refine ⟨(i, a - i), ?_, ?_, rfl⟩
    · rw [Finset.mem_antidiagonal]
      exact ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne, by ring⟩
    · exact hne
  · rw [Finset.mem_antidiagonal] at h
    rw [← h.2.2, add_sub_cancel_left]

/-- The Leibniz rule `∂^{(n)}(fg) = Σ_{m ≤ n} ∂^{(m)}f ∂^{(n-m)}g` for Hasse derivatives
on `k((t))`. -/
theorem hasseDeriv_mul {k : Type*} [Field k] (n : ℕ) (f g : LaurentSeries k) :
    hasseDeriv k n (f * g) =
      ∑ p ∈ Finset.range (n + 1), hasseDeriv k p f * hasseDeriv k (n - p) g := by
  have hf : ∀ i, f.coeff i ≠ 0 → f.order ≤ i := fun _ ↦ HahnSeries.order_le_of_coeff_ne_zero
  have hg : ∀ i, g.coeff i ≠ 0 → g.order ≤ i := fun _ ↦ HahnSeries.order_le_of_coeff_ne_zero
  have hd : ∀ (h : LaurentSeries k) (M : ℤ) (p : ℕ), (∀ i, h.coeff i ≠ 0 → M ≤ i) →
      ∀ i, (hasseDeriv k p h).coeff i ≠ 0 → M - p ≤ i := by
    intro h M p hM i hi
    rw [hasseDeriv_coeff] at hi
    have := hM _ (right_ne_zero_of_smul hi)
    omega
  ext m
  rw [hasseDeriv_coeff, coeff_mul_eq_sum_Icc _ _ _ _ _ hf hg, HahnSeries.coeff_sum]
  have key : ∀ p ∈ Finset.range (n + 1), (hasseDeriv k p f * hasseDeriv k (n - p) g).coeff m =
      ∑ j ∈ Finset.Icc f.order (m + n - g.order), ((Ring.choose j p : ℤ) : k) *
        ((Ring.choose (m + n - j) (n - p) : ℤ) : k) * (f.coeff j * g.coeff (m + n - j)) := by
    intro p hp
    rw [Finset.mem_range] at hp
    rw [coeff_mul_eq_sum_Icc _ _ _ _ _ (hd f _ p hf) (hd g _ (n - p) hg)]
    refine Finset.sum_nbij' (· + p) (· - p) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      (fun i _ ↦ by simp) (fun i _ ↦ by simp) (fun i _ ↦ ?_)
    · simp only [Finset.mem_Icc] at hi ⊢; omega
    · simp only [Finset.mem_Icc] at hi ⊢; omega
    · simp only [hasseDeriv_coeff, zsmul_eq_mul]
      rw [show m - i + ((n - p : ℕ) : ℤ) = m + n - (i + p) by omega]
      ring
  rw [Finset.sum_congr rfl key, Finset.sum_comm, zsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul]
  congr 1
  have hv := Ring.add_choose_eq (R := ℤ) (r := j) (s := m + n - j) n (Commute.all _ _)
  rw [show j + (m + n - j) = m + n by ring] at hv
  rw [hv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ Ring.choose j a *
    Ring.choose (m + n - j) b)]
  push_cast
  rfl

variable (k : Type u) [Field k] (ι : Type v) [Fintype ι]

/-- `r` is additive in the kernel. -/
noncomputable def diagonalResidueHom :
    (ℕ →₀ Matrix ι ι (LaurentSeries k)) →+ Module.End k (ι → LaurentSeries k) where
  toFun := diagonalResidue k ι
  map_zero' := by ext f i; simp [diagonalResidue]
  map_add' b b' := by
    ext f i
    simp only [diagonalResidue, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      Pi.add_apply]
    rw [Finsupp.sum_add_index' (by simp) (fun n B B' ↦ by
      simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, smul_add])]

/-- `r(bₙ(t₁ - t₂)^{-n-1} dt₂) = (-1)^{n+1} bₙ ∂^{(n)}`. -/
theorem diagonalResidue_single_apply (n : ℕ) (B : Matrix ι ι (LaurentSeries k))
    (f : ι → LaurentSeries k) (i : ι) :
    diagonalResidue k ι (Finsupp.single n B) f i =
      ((-1 : k) ^ (n + 1)) • ∑ j, B i j * hasseDeriv k n (f j) := by
  simp only [diagonalResidue, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finsupp.sum_single_index (by simp)]

/-- `r` intertwines left multiplication in `t₁`: `r(c · κ) = c ∘ r(κ)`.
Catalogue: rt-con-geometric-construction-central-extension-differential-operat. -/
theorem diagonalResidue_mulLeft (c : Matrix ι ι (LaurentSeries k))
    (b : ℕ →₀ Matrix ι ι (LaurentSeries k)) (f : ι → LaurentSeries k) :
    diagonalResidue k ι (diagonalKernelMulLeft k ι c b) f = c.mulVec (diagonalResidue k ι b f) := by
  induction b using Finsupp.induction_linear with
  | zero =>
    change diagonalResidueHom k ι (Finsupp.mapRange _ _ 0) f = c.mulVec (diagonalResidueHom k ι 0 f)
    rw [Finsupp.mapRange_zero, map_zero, LinearMap.zero_apply, Matrix.mulVec_zero]
  | add b b' hb hb' =>
    have h : diagonalKernelMulLeft k ι c (b + b') =
        diagonalKernelMulLeft k ι c b + diagonalKernelMulLeft k ι c b' :=
      Finsupp.mapRange_add (fun _ _ ↦ mul_add c _ _) _ _
    change diagonalResidueHom k ι _ f = c.mulVec (diagonalResidueHom k ι _ f) at hb hb' ⊢
    rw [h, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hb, hb',
      Matrix.mulVec_add]
  | single n B =>
    funext i
    rw [diagonalKernelMulLeft, Finsupp.mapRange_single, diagonalResidue_single_apply]
    simp only [Matrix.mulVec, dotProduct, diagonalResidue_single_apply, Matrix.mul_apply,
      Finset.sum_mul, Finset.mul_sum, mul_smul_comm, Finset.smul_sum, mul_assoc]
    exact Finset.sum_comm

/-- `r` intertwines right multiplication in `t₂` (Taylor expanded at `t₁`): `r(κ · c) = r(κ) ∘ c`.
Catalogue: rt-con-geometric-construction-central-extension-differential-operat. -/
theorem diagonalResidue_mulRight (c : Matrix ι ι (LaurentSeries k))
    (b : ℕ →₀ Matrix ι ι (LaurentSeries k)) (f : ι → LaurentSeries k) :
    diagonalResidue k ι (diagonalKernelMulRight k ι c b) f =
      diagonalResidue k ι b (c.mulVec f) := by
  induction b using Finsupp.induction_linear with
  | zero =>
    change diagonalResidueHom k ι (Finsupp.sum 0 _) f = diagonalResidueHom k ι 0 _
    rw [Finsupp.sum_zero_index, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  | add b b' hb hb' =>
    have h : diagonalKernelMulRight k ι c (b + b') =
        diagonalKernelMulRight k ι c b + diagonalKernelMulRight k ι c b' :=
      Finsupp.sum_add_index' (by simp) (fun n B B' ↦ by
        simp only [add_mul, smul_add, Finsupp.single_add, Finset.sum_add_distrib])
    change diagonalResidueHom k ι _ f = diagonalResidueHom k ι _ _ at hb hb' ⊢
    rw [h, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hb, hb']
  | single n B =>
    funext i
    have h : diagonalKernelMulRight k ι c (Finsupp.single n B) = ∑ m ∈ Finset.range (n + 1),
        Finsupp.single (n - m) (((-1 : k) ^ m) • (B * c.map (hasseDeriv k m))) :=
      Finsupp.sum_single_index (by simp)
    change diagonalResidueHom k ι _ f i = _
    rw [h, map_sum, LinearMap.sum_apply, Finset.sum_apply]
    simp only [diagonalResidueHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      diagonalResidue_single_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply,
      Matrix.mulVec, dotProduct, map_sum, hasseDeriv_mul, Finset.mul_sum, Finset.smul_sum,
      Finset.sum_mul, smul_mul_assoc, smul_smul, mul_assoc]
    symm
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mem_range] at hm
    rw [← pow_add, show n - m + 1 + m = n + 1 by omega]

/-- `r` intertwines `∂` in `t₁`: `r(∂κ) = ∂ ∘ r(κ)`.
Catalogue: rt-con-geometric-construction-central-extension-differential-operat. -/
theorem diagonalResidue_derivLeft (b : ℕ →₀ Matrix ι ι (LaurentSeries k))
    (f : ι → LaurentSeries k) :
    diagonalResidue k ι (diagonalKernelDerivLeft k ι b) f =
      fun i ↦ hasseDeriv k 1 (diagonalResidue k ι b f i) := by
  induction b using Finsupp.induction_linear with
  | zero =>
    change diagonalResidueHom k ι (Finsupp.sum 0 _) f = fun i ↦ _
    rw [Finsupp.sum_zero_index, map_zero]
    funext i
    change (0 : ι → LaurentSeries k) i = hasseDeriv k 1 (diagonalResidueHom k ι 0 f i)
    rw [map_zero, LinearMap.zero_apply, Pi.zero_apply, map_zero]
  | add b b' hb hb' =>
    have h : diagonalKernelDerivLeft k ι (b + b') =
        diagonalKernelDerivLeft k ι b + diagonalKernelDerivLeft k ι b' :=
      Finsupp.sum_add_index' (by simp) (fun n B B' ↦ by
        rw [Matrix.map_add _ (map_add _), Finsupp.single_add, smul_add, Finsupp.single_add]
        abel)
    change diagonalResidueHom k ι _ f = fun i ↦ hasseDeriv k 1 (diagonalResidueHom k ι _ f i)
      at hb hb' ⊢
    rw [h, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hb, hb']
    funext i
    rw [Pi.add_apply, Pi.add_apply, map_add]
  | single n B =>
    funext i
    have h : diagonalKernelDerivLeft k ι (Finsupp.single n B) =
        Finsupp.single n (B.map (hasseDeriv k 1)) - Finsupp.single (n + 1) (((n : k) + 1) • B) :=
      Finsupp.sum_single_index (by simp)
    change diagonalResidueHom k ι _ f i = _
    rw [h, map_sub, LinearMap.sub_apply, Pi.sub_apply]
    simp only [diagonalResidueHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      diagonalResidue_single_apply, map_smul, map_sum, hasseDeriv_mul, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, hasseDeriv_zero, LinearMap.id_apply, hasseDeriv_comp,
      Matrix.map_apply, Matrix.smul_apply, Nat.choose_one_right, Nat.sub_zero, Nat.sub_self]
    rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Nat.choose_zero_right, one_smul, nsmul_eq_mul]
    simp only [Algebra.smul_def, map_pow, map_neg, map_one, map_add, map_natCast]
    push_cast
    rw [show 1 + n = n + 1 from add_comm 1 n]
    ring

/-- `r` intertwines the right action of `∂`: `r(κ · ∂) = r(κ) ∘ ∂`.
Catalogue: rt-con-geometric-construction-central-extension-differential-operat. -/
theorem diagonalResidue_derivRight (b : ℕ →₀ Matrix ι ι (LaurentSeries k))
    (f : ι → LaurentSeries k) :
    diagonalResidue k ι (diagonalKernelDerivRight k ι b) f =
      diagonalResidue k ι b fun j ↦ hasseDeriv k 1 (f j) := by
  induction b using Finsupp.induction_linear with
  | zero =>
    change diagonalResidueHom k ι (Finsupp.sum 0 _) f = diagonalResidueHom k ι 0 _
    rw [Finsupp.sum_zero_index, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  | add b b' hb hb' =>
    have h : diagonalKernelDerivRight k ι (b + b') =
        diagonalKernelDerivRight k ι b + diagonalKernelDerivRight k ι b' :=
      Finsupp.sum_add_index' (by simp) (fun n B B' ↦ by rw [smul_add, Finsupp.single_add])
    change diagonalResidueHom k ι _ f = diagonalResidueHom k ι _ _ at hb hb' ⊢
    rw [h, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hb, hb']
  | single n B =>
    funext i
    have h : diagonalKernelDerivRight k ι (Finsupp.single n B) =
        Finsupp.single (n + 1) (-((n : k) + 1) • B) :=
      Finsupp.sum_single_index (by simp)
    rw [h, diagonalResidue_single_apply, diagonalResidue_single_apply]
    simp only [hasseDeriv_comp, Nat.choose_succ_self_right, Matrix.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [nsmul_eq_mul]
    simp only [Algebra.smul_def, map_pow, map_neg, map_one, map_add, map_natCast]
    push_cast
    ring

end LaurentSeries

namespace ComplementaryLemmas.OperBracket

open LieAlgebra GelfandDickey

variable {k g ι : Type*} [Fintype ι] [DecidableEq ι] [Field k] [CharZero k] [LieRing g]
  [LieAlgebra k g] {D : GelfandDickeyDatum k g ι}

theorem add_smul_mem_opers (η : opers D) (s : k) (v : (operDatum D η).bΩ) :
    (η : formalLoopAlgebra k g) + s • v ∈ opers D := fun f x hx => by
  rw [map_add, η.2 f x hx, map_smul, loopResidueForm_eq_zero_of_orthogonal
    (U := (nilradical D).toSubmodule) (fun x hx _ hy => (orthogonal_nilradical D).ge hy x hx)
    (tmul_mem_loopSubmodule f hx) v.2, smul_zero, add_zero]

theorem IsDifferential.res_eq {φ : opers D → k} {η : opers D} {u w : (operDatum D η).ConormalSpace}
    (hu : IsDifferential D φ η u) (hw : IsDifferential D φ η w) (v) :
    D.res η v u = D.res η v w := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨p, hp, hp1⟩ := hu v
  obtain ⟨q, hq, hq1⟩ := hw v
  rw [← hp1, ← hq1, Polynomial.funext fun s => (hp s (add_smul_mem_opers η s v)).symm.trans
    (hq s (add_smul_mem_opers η s v))]

/-- The differential of a function at an oper is unique.
Catalogue: rt-con-gelfand-dickey-bracket. -/
theorem IsDifferential.unique [FiniteDimensional k g] {φ : opers D → k} {η : opers D}
    {u w : (operDatum D η).ConormalSpace} (hu : IsDifferential D φ η u)
    (hw : IsDifferential D φ η w) : u = w := by
  have h := hu.res_eq hw
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  refine (Submodule.Quotient.eq _).2 ?_
  change (u - w : formalLoopAlgebra k g) ∈ loopSubmodule (nilradical D).toSubmodule
  rw [← D.form.orthogonal_orthogonal D.nondegenerate D.isSymm.isRefl (nilradical D).toSubmodule,
    orthogonal_nilradical]
  refine mem_loopSubmodule_orthogonal.2 fun v hv => ?_
  rw [map_sub, sub_eq_zero]
  exact h (Submodule.Quotient.mk ⟨v, hv⟩)

theorem differential_spec (φ : functions D) (η : opers D) :
    IsDifferential D φ η (differential D φ η) :=
  (φ.2.2 η).choose_spec

theorem res_mk (η : opers D) (v : (operDatum D η).bΩ)
    (u : (operDatum D η).bΩ.comap (operDatum D η).nabla) :
    D.res η (Submodule.Quotient.mk v) (Submodule.Quotient.mk u) =
      loopResidueForm k D.form (v : formalLoopAlgebra k g) u := rfl

theorem res_nabla_mk (η : opers D) (u w : (operDatum D η).bΩ.comap (operDatum D η).nabla) :
    D.res η (D.nabla η (Submodule.Quotient.mk u)) (Submodule.Quotient.mk w) =
      loopResidueForm k D.form (connection (η : formalLoopAlgebra k g) u) w := rfl

end ComplementaryLemmas.OperBracket

namespace LieAlgebra.GelfandDickeyDatum

open ComplementaryLemmas.OperBracket ComplementaryLemmas.GelfandDickey

section

variable {k g ι : Type*} [Fintype ι] [DecidableEq ι] [Field k] [CharZero k] [LieRing g]
  [LieAlgebra k g] (D : GelfandDickeyDatum k g ι)

/-- The operator `∇ : T*_F → T_F` is skew-adjoint: `Res(∇a, b) = -Res(∇b, a)`.
Catalogue: rt-con-gelfand-dickey-bracket. -/
theorem skew (F : opers D) (a b : (operDatum D F).ConormalSpace) :
    D.res F (D.nabla F a) b = -D.res F (D.nabla F b) a := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  exact (res_connection D.lieInvariant _ _ _).trans (congrArg Neg.neg (loopResidueForm_symm D.isSymm _ _))

variable {D} in
/-- The bracket does not depend on the choice of the differentials.
Catalogue: rt-con-gelfand-dickey-bracket. -/
theorem bracket_eq {φ ψ : functions D} {F : opers D} {u w : (operDatum D F).ConormalSpace}
    (hu : IsDifferential D φ F u) (hw : IsDifferential D ψ F w) :
    D.bracket φ ψ F = D.res F (D.nabla F u) w := by
  rw [bracket, (differential_spec ψ F).res_eq hw, skew, (differential_spec φ F).res_eq hu, ← skew]

/-- The bracket is antisymmetric: `{φ, ψ} = -{ψ, φ}`.
Catalogue: rt-con-gelfand-dickey-bracket. -/
theorem bracket_antisymm (φ ψ : functions D) (F : opers D) :
    D.bracket φ ψ F = -D.bracket ψ φ F :=
  D.skew F _ _

/-- The bracket is a derivation in each variable: `{φ, ψχ} = ψ{φ, χ} + χ{φ, ψ}`.
Catalogue: rt-con-gelfand-dickey-bracket. -/
theorem bracket_mul (φ ψ χ : functions D) (F : opers D) :
    D.bracket φ (ψ * χ) F =
      (ψ : opers D → k) F * D.bracket φ χ F + (χ : opers D → k) F * D.bracket φ ψ F := by
  rw [bracket_eq (differential_spec φ F) ((differential_spec ψ F).mul (differential_spec χ F)),
    map_add, map_smul, map_smul]
  rfl

/-- The bracket is additive in each variable.
Catalogue: rt-con-gelfand-dickey-bracket. -/
theorem bracket_add (φ ψ χ : functions D) (F : opers D) :
    D.bracket φ (ψ + χ) F = D.bracket φ ψ F + D.bracket φ χ F := by
  rw [bracket_eq (differential_spec φ F) ((differential_spec ψ F).add (differential_spec χ F)),
    map_add]
  rfl

end

section Jacobi

open ConnectionSpace

variable {k g ι : Type*} [Fintype ι] [DecidableEq ι] [Field k] [CharZero k] [LieRing g]
  [LieAlgebra k g] {D : GelfandDickeyDatum k g ι}

open Classical in
/-- A function on the opers, extended by zero. -/
noncomputable def extend (φ : opers D → k) (η : formalLoopAlgebra k g) : k :=
  if h : η ∈ opers D then φ ⟨η, h⟩ else 0

omit [DecidableEq ι] [CharZero k] in
theorem extend_apply (φ : opers D → k) (F : opers D) : extend φ F = φ F := dif_pos F.2

variable [FiniteDimensional k g]

variable (D) in
/-- The opers `d + η dt` with their operators `∇ = d/dt + ad η`. -/
noncomputable def space : ConnectionSpace k (formalLoopAlgebra k g) :=
  operSpace D.generators D.lieInvariant D.isSymm D.nondegenerate

variable (D) in
theorem space_b : (space D).b = loopSubmodule (borel D) :=
  operSpace_b D.generators D.lieInvariant D.isSymm D.nondegenerate

theorem isDifferential_mk_iff {φ : opers D → k} {F : opers D}
    (u : (operDatum D F).bΩ.comap (operDatum D F).nabla) :
    IsDifferential D φ F (Submodule.Quotient.mk u) ↔ (space D).IsGradient (extend φ) F u := by
  refine ⟨fun h => ⟨(space_b D).ge u.2, fun {v} hv => hasLinearTerm_iff.2 ?_⟩, fun h v => ?_⟩
  · obtain ⟨p, hp, hp1⟩ := h ⟨v, (space_b D).le hv⟩
    exact ⟨p, fun s => (extend_apply φ ⟨_, add_smul_mem_opers F s ⟨v, (space_b D).le hv⟩⟩).trans
      (hp s _), hp1.trans (loopResidueForm_symm D.isSymm _ _)⟩
  · obtain ⟨p, hp, hp1⟩ := hasLinearTerm_iff.1 (h.hasLinearTerm ((space_b D).ge v.2))
    exact ⟨p, fun s hs => (extend_apply φ ⟨_, hs⟩).symm.trans (hp s),
      hp1.trans (loopResidueForm_symm D.isSymm _ _)⟩

theorem mem_functions_iff {φ : opers D → k} :
    φ ∈ functions D ↔ (space D).IsRegular (extend φ) := by
  refine ⟨fun h => ⟨fun N => ?_, fun {η} hη => ?_⟩, fun h => ⟨fun N => ?_, fun η => ?_⟩⟩
  · obtain ⟨P, hP⟩ := h.1 N
    exact ⟨_, ⟨P, rfl⟩, fun η hη hN => (extend_apply φ ⟨η, hη⟩).trans (hP ⟨η, hη⟩ hN)⟩
  · obtain ⟨u, hu⟩ := h.2 ⟨η, hη⟩
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    exact ⟨u, (isDifferential_mk_iff u).1 hu⟩
  · obtain ⟨_, ⟨P, rfl⟩, hP⟩ := h.exists_polynomial N
    exact ⟨P, fun η hη => (extend_apply φ η).symm.trans (hP η η.2 hη)⟩
  · obtain ⟨u, hu⟩ := h.exists_isGradient η.2
    exact ⟨_, (isDifferential_mk_iff ⟨u, (space_b D).le hu.nabla_mem⟩).2 hu⟩

theorem isBracket_bracket (φ ψ : functions D) :
    (space D).IsBracket (extend φ.1) (extend ψ.1) (extend (D.bracket φ ψ)) :=
  fun η hη u w hu hw => by
    obtain ⟨F, rfl⟩ : ∃ F : opers D, (F : formalLoopAlgebra k g) = η := ⟨⟨η, hη⟩, rfl⟩
    obtain ⟨u, rfl⟩ : ∃ u' : (operDatum D F).bΩ.comap (operDatum D F).nabla,
      (u' : formalLoopAlgebra k g) = u := ⟨⟨u, (space_b D).le hu.nabla_mem⟩, rfl⟩
    obtain ⟨w, rfl⟩ : ∃ w' : (operDatum D F).bΩ.comap (operDatum D F).nabla,
      (w' : formalLoopAlgebra k g) = w := ⟨⟨w, (space_b D).le hw.nabla_mem⟩, rfl⟩
    rw [extend_apply, bracket_eq ((isDifferential_mk_iff u).2 hu) ((isDifferential_mk_iff w).2 hw)]
    exact res_nabla_mk F u w

/-- The bracket of two functions on `Op_𝔤(K)` is a function on `Op_𝔤(K)`.
Catalogue: rt-con-gelfand-dickey-bracket. -/
theorem bracket_mem (φ ψ : functions D) : D.bracket φ ψ ∈ functions D :=
  mem_functions_iff.2 ((isBracket_bracket φ ψ).isRegular (mem_functions_iff.1 φ.2)
    (mem_functions_iff.1 ψ.2))

/-- The Jacobi identity.
Catalogue: rt-con-gelfand-dickey-bracket. -/
theorem bracket_jacobi (φ ψ χ : functions D) (F : opers D) :
    D.bracket φ ⟨_, bracket_mem ψ χ⟩ F + D.bracket ψ ⟨_, bracket_mem χ φ⟩ F +
      D.bracket χ ⟨_, bracket_mem φ ψ⟩ F = 0 := by
  have h := IsBracket.jacobi (mem_functions_iff.1 φ.2) (mem_functions_iff.1 ψ.2)
    (mem_functions_iff.1 χ.2) (isBracket_bracket ψ χ) (isBracket_bracket χ φ)
    (isBracket_bracket φ ψ) (isBracket_bracket φ ⟨_, bracket_mem ψ χ⟩)
    (isBracket_bracket ψ ⟨_, bracket_mem χ φ⟩) (isBracket_bracket χ ⟨_, bracket_mem φ ψ⟩) F.2
  rwa [extend_apply, extend_apply, extend_apply] at h

end Jacobi

/-- `𝔰𝔩₂` with its Chevalley generators `e`, `h`, `f` and the form `tr(xy)`. Its opers are the
connections `d + (a h + b e + f) dt`, i.e. the operators `∂² - q` with `q = b + a² + a'`. -/
noncomputable def sl2OperDatum (k : Type*) [Field k] [CharZero k] :
    GelfandDickeyDatum k (SpecialLinear.sl (Fin 2) k) Unit where
  cartan := Sl2Chevalley.cartan k
  generators := Sl2Chevalley.basis k
  form := (SpecialLinear.sl (Fin 2) k).matrixTraceForm
  isSymm := LieSubalgebra.matrixTraceForm_isSymm _
  lieInvariant := LieSubalgebra.matrixTraceForm_lieInvariant _
  nondegenerate := LieSubalgebra.matrixTraceForm_nondegenerate_sl (n := Fin 2) (R := k)
    (isUnit_iff_ne_zero.2 (by rw [Fintype.card_fin]; exact two_ne_zero))

end LieAlgebra.GelfandDickeyDatum

namespace ComplementaryLemmas.OperBracket.SlTwo

open LieAlgebra TensorProduct LieAlgebra.SpecialLinear GelfandDickey
open LieAlgebra.GelfandDickeyDatum (sl2OperDatum)
open LaurentSeries (derivative derivative_mul)

variable {k : Type*} [Field k] [CharZero k]

/-- The oper `d + (a h + b e + f) dt`, i.e. `∂² - q` with `q = b + a² + a'`. -/
noncomputable def oper (a b : LaurentSeries k) : opers (sl2OperDatum k) :=
  ⟨comb a b 1, (comb_mem_operLevelSet_iff _ _ _).2 rfl⟩

theorem exists_oper (η : opers (sl2OperDatum k)) : ∃ a b, η = oper a b := by
  obtain ⟨η, hη⟩ := η
  obtain ⟨a, b, c, rfl⟩ := exists_comb η
  obtain rfl := (comb_mem_operLevelSet_iff a b c).1 hη
  exact ⟨a, b, rfl⟩

theorem comb_mem_loops_borel (a b : LaurentSeries k) :
    comb a b 0 ∈ loopSubmodule (borel (sl2OperDatum k)) := by
  rw [comb, TensorProduct.zero_tmul, add_zero]
  exact add_mem (tmul_mem_loopSubmodule a (Submodule.mem_sup_left (LieSubalgebra.subset_lieSpan ⟨(), rfl⟩)))
    (tmul_mem_loopSubmodule b (Submodule.mem_sup_right (LieSubalgebra.subset_lieSpan ⟨(), rfl⟩)))

omit [CharZero k] in
/-- The connection `∇` on the element of `𝔤((t))` that is the differential of `2 Res αq`. -/
theorem connection_covector (a b α : LaurentSeries k) :
    connection (comb a b 1) (comb (2 * α * a - derivative k α) (2 * α * b) (2 * α)) =
      comb (derivative k (2 * α * a - derivative k α))
        (derivative k (2 * α * b) + 2 * b * derivative k α) 0 := by
  rw [connection_comb]
  congr 1
  · ring
  · ring
  · rw [derivative_mul, derivative_two]
    ring

/-- The differential at `d + (a h + b e + f) dt` of `2 Res αq`. -/
noncomputable def covector (a b α : LaurentSeries k) :
    (operDatum (sl2OperDatum k) (oper a b)).ConormalSpace :=
  Submodule.Quotient.mk ⟨comb (2 * α * a - derivative k α) (2 * α * b) (2 * α), by
    change connection (comb a b 1) _ ∈ loopSubmodule (borel (sl2OperDatum k))
    rw [connection_covector]
    exact comb_mem_loops_borel _ _⟩

/-- The second Adler–Gelfand–Dickey operator `∂³ - 4q∂ - 2q'` of `∂² - q`. -/
noncomputable def agd (q α : LaurentSeries k) : LaurentSeries k :=
  derivative k (derivative k (derivative k α)) - 4 * (q * derivative k α) - 2 * (derivative k q * α)

/-- `Res(∇u, w)` for the differentials `u`, `w` of `2 Res αq` and `2 Res βq`. -/
theorem res_nabla_covector (a b α β : LaurentSeries k) :
    (sl2OperDatum k).res (oper a b) ((sl2OperDatum k).nabla (oper a b) (covector a b α))
        (covector a b β) =
      -2 * (agd (b + a * a + derivative k a) α * β).coeff (-1) := by
  refine (res_nabla_mk _ _ _).trans ?_
  refine (congrArg (loopResidueForm k (sl (Fin 2) k).matrixTraceForm · _)
    (connection_covector a b α)).trans ?_
  rw [res_comb]
  have h : 2 * (derivative k (2 * α * a - derivative k α) * (2 * β * a - derivative k β)) +
      ((derivative k (2 * α * b) + 2 * b * derivative k α) * (2 * β) + 0 * (2 * β * b)) =
      (-2) * (agd (b + a * a + derivative k a) α * β) +
        derivative k (2 * (derivative k (derivative k α) * β) - 2 * (2 * (derivative k α * β * a)) -
          2 * (2 * (α * β * derivative k a))) := by
    simp only [agd, map_sub, map_add, derivative_mul, derivative_two, mul_assoc]
    ring
  rw [h, HahnSeries.coeff_add, coeff_derivative_neg_one, add_zero, neg_mul, HahnSeries.coeff_neg,
    coeff_two_mul, neg_mul]

/-- The function `2 Res αq` of the oper `∂² - q`. -/
noncomputable def potential (α : LaurentSeries k) (η : opers (sl2OperDatum k)) : k :=
  loopResidueForm k (sl (Fin 2) k).matrixTraceForm
      (α • (η : formalLoopAlgebra k (sl (Fin 2) k))) η -
    loopResidueForm k (sl (Fin 2) k).matrixTraceForm (comb (derivative k α) 0 0) η

theorem potential_oper (α a b : LaurentSeries k) :
    potential α (oper a b) = 2 * (α * (b + a * a + derivative k a)).coeff (-1) := by
  change loopResidueForm k _ (α • comb a b 1) (comb a b 1) -
    loopResidueForm k _ (comb (derivative k α) 0 0) (comb a b 1) = _
  rw [smul_comb, res_comb, res_comb, ← HahnSeries.coeff_sub]
  have h : 2 * (α * a * a) + (α * b * 1 + α * 1 * b) -
      (2 * (derivative k α * a) + (0 * 1 + 0 * b)) =
      2 * (α * (b + a * a + derivative k a)) - derivative k (2 * (α * a)) := by
    simp only [derivative_mul, derivative_two]
    ring
  rw [h, HahnSeries.coeff_sub, coeff_derivative_neg_one, sub_zero, coeff_two_mul]

theorem res_covector (a b α : LaurentSeries k) (v : (operDatum (sl2OperDatum k) (oper a b)).bΩ) :
    (sl2OperDatum k).res (oper a b) (Submodule.Quotient.mk v) (covector a b α) =
      loopResidueForm k (sl (Fin 2) k).matrixTraceForm v
        (comb (2 * α * a - derivative k α) (2 * α * b) (2 * α)) := by
  rw [covector]
  exact res_mk _ _ _

theorem isDifferential_potential (α a b : LaurentSeries k) :
    IsDifferential (sl2OperDatum k) (potential α) (oper a b) (covector a b α) := by
  rintro ⟨v, hv⟩
  have hs := LieSubalgebra.matrixTraceForm_isSymm (sl (Fin 2) k)
  obtain ⟨r, hr⟩ : ∃ r, r = loopResidueForm k (sl (Fin 2) k).matrixTraceForm v
    (comb (2 * α * a - derivative k α) (2 * α * b) (2 * α)) := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r', r' = loopResidueForm k (sl (Fin 2) k).matrixTraceForm (α • v) v :=
    ⟨_, rfl⟩
  refine ⟨Polynomial.C (potential α (oper a b)) + Polynomial.C r * Polynomial.X +
    Polynomial.C r' * Polynomial.X ^ 2, fun s h => ?_, ?_⟩
  · have hc : comb (2 * α * a - derivative k α) (2 * α * b) (2 * α) =
        α • comb a b 1 + α • comb a b 1 - comb (derivative k α) 0 0 := by
      rw [smul_comb, comb, comb, comb]
      simp only [two_mul, add_mul, TensorProduct.sub_tmul, TensorProduct.add_tmul, mul_one,
        TensorProduct.zero_tmul, add_zero]
      abel
    have h1 := loopResidueForm_symm hs v (α • comb a b 1)
    have h2 : loopResidueForm k (sl (Fin 2) k).matrixTraceForm (α • v) (comb a b 1) =
        loopResidueForm k (sl (Fin 2) k).matrixTraceForm (α • comb a b 1) v := by rw [res_smul, h1]
    rw [hc, map_sub, map_add, h1, loopResidueForm_symm hs v (comb _ 0 0)] at hr
    change loopResidueForm k _ (α • (comb a b 1 + s • v)) (comb a b 1 + s • v) -
      loopResidueForm k _ (comb (derivative k α) 0 0) (comb a b 1 + s • v) = _
    simp only [smul_add, smul_comm α s v, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, h2, ← hr', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, smul_eq_mul]
    change _ = (loopResidueForm k _ (α • comb a b 1) (comb a b 1) -
      loopResidueForm k _ (comb (derivative k α) 0 0) (comb a b 1)) + _ + _
    rw [hr]
    ring
  · refine Eq.trans ?_ (hr.trans (res_covector a b α ⟨v, hv⟩).symm)
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_succ,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
      Polynomial.coeff_X_pow, if_neg (by norm_num), mul_one, mul_zero, zero_add, add_zero]

theorem coeff_eq_zero_of_pole {a b : LaurentSeries k} {N : ℕ}
    (h : comb a b 1 ∈ loopPower (-N : ℤ)) (i : ℤ) (hi : a.coeff i ≠ 0) : -(N : ℤ) ≤ i := by
  by_contra hlt
  have h1 := loopResidueForm_single (Φ := (sl (Fin 2) k).matrixTraceForm) (-1 - i) (Sl2Chevalley.h k)
    (comb a b 1)
  have h2 : HahnSeries.single (-1 - i) (1 : k) ⊗ₜ[k] Sl2Chevalley.h k =
      comb (HahnSeries.single (-1 - i) 1) 0 0 := by simp [comb]
  have h3 := HahnSeries.coeff_single_mul_add (r := (1 : k)) (x := a) (a := i) (b := -1 - i)
  rw [show i + (-1 - i) = -1 by ring, one_mul] at h3
  rw [h2, res_comb, sub_sub_cancel, mem_loopPower.1 h i (not_le.1 hlt), map_zero, zero_mul, zero_mul,
    add_zero, add_zero, coeff_two_mul, h3] at h1
  exact hi ((mul_eq_zero.mp h1).resolve_left two_ne_zero)

/-- The functions `2 Res αq` lie in `A_𝔤(K)`. -/
theorem potential_mem (α : LaurentSeries k) : potential α ∈ functions (sl2OperDatum k) := by
  refine ⟨fun N => ?_, fun η => ?_⟩
  · let m (j : ℤ) : SymmetricAlgebra k (formalLoopAlgebra k (sl (Fin 2) k)) :=
      SymmetricAlgebra.ι k _ (comb (HahnSeries.single (-1 - j) 1) 0 0)
    refine ⟨(∑ i ∈ Finset.Icc α.order (-1 - (-(N : ℤ) + -N)), ∑ j ∈ Finset.Icc (-(N : ℤ))
      (-1 - i - -N), (α.coeff i / 2) • (m j * m (-1 - i - j))) +
      SymmetricAlgebra.ι k _ (comb 0 0 (2 * α)) -
      SymmetricAlgebra.ι k _ (comb (derivative k α) 0 0), fun η hη => ?_⟩
    obtain ⟨a, b, rfl⟩ := exists_oper η
    have ha := coeff_eq_zero_of_pole hη
    have hm (j : ℤ) : connectionEval k (sl (Fin 2) k).matrixTraceForm (m j) (comb a b 1) =
        2 * a.coeff j := by
      have h1 := HahnSeries.coeff_single_mul_add (r := (1 : k)) (x := a) (a := j) (b := -1 - j)
      rw [show j + (-1 - j) = -1 by ring, one_mul] at h1
      rw [connectionEval_ι, res_comb, zero_mul, zero_mul, add_zero, add_zero, coeff_two_mul, h1]
    have haa (i : ℤ) : (a * a).coeff i =
        ∑ j ∈ Finset.Icc (-(N : ℤ)) (i - -N), a.coeff j * a.coeff (i - j) :=
      LaurentSeries.coeff_mul_eq_sum_Icc a a i _ _ ha ha
    have haa0 (i : ℤ) (hi : (a * a).coeff i ≠ 0) : -(N : ℤ) + -N ≤ i := by
      by_contra hlt
      rw [haa, Finset.Icc_eq_empty (by omega), Finset.sum_empty] at hi
      exact hi rfl
    have h2 : (α * (a * a)).coeff (-1) = ∑ i ∈ Finset.Icc α.order (-1 - (-(N : ℤ) + -N)),
        α.coeff i * ∑ j ∈ Finset.Icc (-(N : ℤ)) (-1 - i - -N), a.coeff j * a.coeff (-1 - i - j) :=
      (LaurentSeries.coeff_mul_eq_sum_Icc α (a * a) (-1) _ _
        (fun i => HahnSeries.order_le_of_coeff_ne_zero) haa0).trans
        (Finset.sum_congr rfl fun i _ => by rw [haa])
    have h3 : potential α (oper a b) = 2 * (α * (a * a)).coeff (-1) +
        (2 * α * b).coeff (-1) - loopResidueForm k (sl (Fin 2) k).matrixTraceForm
          (comb (derivative k α) 0 0) (comb a b 1) := by
      change loopResidueForm k _ (α • comb a b 1) (comb a b 1) - _ = _
      rw [smul_comb, res_comb, ← coeff_two_mul, ← HahnSeries.coeff_add]
      congr 2
      ring
    have h4 : loopResidueForm k (sl (Fin 2) k).matrixTraceForm (comb 0 0 (2 * α)) (comb a b 1) =
        (2 * α * b).coeff (-1) := by
      rw [res_comb]
      congr 1
      ring
    change _ = connectionEval k (sl (Fin 2) k).matrixTraceForm _ (comb a b 1)
    rw [h3, h2, ← h4, map_sub, map_add, map_sum]
    simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, map_sum, map_smul, map_mul,
      Pi.smul_apply, Pi.mul_apply, hm, smul_eq_mul, connectionEval_ι]
    rw [Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · obtain ⟨a, b, rfl⟩ := exists_oper η
    exact ⟨_, isDifferential_potential α a b⟩

/-- `2 Res αq` as an element of `A_𝔤(K)`, `𝔤 = 𝔰𝔩₂`. -/
noncomputable def potentialFunction (α : LaurentSeries k) : functions (sl2OperDatum k) :=
  ⟨potential α, potential_mem α⟩

/-- The bracket of `𝔰𝔩₂`-opers is the second Adler–Gelfand–Dickey (Virasoro) bracket:
`{2 Res αq, 2 Res βq}(∂² - q) = -2 Res (α‴ - 4qα′ - 2q′α) β`.
Catalogue: rt-con-gelfand-dickey-bracket. -/
theorem sl2OperDatum_bracket (α β a b : LaurentSeries k) :
    (sl2OperDatum k).bracket (potentialFunction α) (potentialFunction β) (oper a b) =
      -2 * (agd (b + a * a + derivative k a) α * β).coeff (-1) :=
  (GelfandDickeyDatum.bracket_eq (isDifferential_potential α a b) (isDifferential_potential β a b)).trans
    (res_nabla_covector a b α β)

/-- The coefficients of `h` in the connection are not functions on `Op_𝔤(K)`: the gauge group
`N((t))` changes them.
Catalogue: rt-con-gelfand-dickey-bracket. -/
theorem sl2OperDatum_res_h_not_mem {γ : LaurentSeries k} (hγ : γ ≠ 0) :
    (fun η : opers (sl2OperDatum k) => loopResidueForm k (sl (Fin 2) k).matrixTraceForm
      (comb γ 0 0) η) ∉ functions (sl2OperDatum k) := fun h => by
  obtain ⟨w, hw⟩ := h.2 (oper 0 0)
  obtain ⟨ξ, hξ⟩ : ∃ ξ, γ * ξ = HahnSeries.single (-1) 1 :=
    ⟨γ⁻¹ * HahnSeries.single (-1) 1, mul_inv_cancel_left₀ hγ _⟩
  have hx : comb 0 ξ 0 ∈ (operDatum (sl2OperDatum k) (oper 0 0)).n := by
    rw [comb, TensorProduct.zero_tmul, TensorProduct.zero_tmul, zero_add, add_zero]
    exact tmul_mem_loopSubmodule ξ (LieSubalgebra.subset_lieSpan ⟨(), rfl⟩)
  have hv : connection (comb 0 0 1) (comb 0 ξ 0) = comb (-ξ) (derivative k ξ) 0 := by
    rw [connection_comb]
    congr 1 <;> simp
  have hm := Submodule.mem_map_of_mem (f := (operDatum (sl2OperDatum k) (oper 0 0)).nabla) hx
  let v : (operDatum (sl2OperDatum k) (oper 0 0)).bΩ :=
    ⟨_, (operDatum (sl2OperDatum k) (oper 0 0)).map_n_le hm⟩
  obtain ⟨p, hp, hp1⟩ := hw v
  have hv0 :
      (Submodule.Quotient.mk v : (operDatum (sl2OperDatum k) (oper 0 0)).TangentSpace) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 hm
  rw [hv0, map_zero, LinearMap.zero_apply] at hp1
  have h1 : p = Polynomial.C (-2) * Polynomial.X := Polynomial.funext fun s => by
    rw [← hp s (add_smul_mem_opers _ s _)]
    change loopResidueForm k _ (comb γ 0 0)
      (comb 0 0 1 + s • connection (comb 0 0 1) (comb 0 ξ 0)) = _
    rw [hv, map_add, map_smul, res_comb, res_comb]
    simp [coeff_two_mul, hξ, mul_comm s]
  rw [h1] at hp1
  simp at hp1

/-- The bracket is not zero: `{2 Res t³q, 2 Res t⁻¹q} = -12` at the oper `∂²`.
Catalogue: rt-con-gelfand-dickey-bracket. -/
theorem sl2OperDatum_bracket_zero :
    (sl2OperDatum ℚ).bracket (potentialFunction (HahnSeries.single 3 1))
      (potentialFunction (HahnSeries.single (-1) 1)) (oper 0 0) = -12 := by
  rw [sl2OperDatum_bracket]
  simp only [agd, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single, mul_zero,
    add_zero, map_zero, zero_mul, sub_zero, HahnSeries.single_mul_single]
  norm_num [Ring.choose_one_right]

/-- `Res(∇u, w) = 4` at the oper `∂² - t` for the differentials `u = 2 (t e + f)` of `2 Res q` and
`w = t⁻² h + 2 e + 2 t⁻¹ f` of `2 Res t⁻¹q`: the operator `∇` depends on the oper.
Catalogue: rt-con-gelfand-dickey-bracket. -/
theorem sl2OperDatum_res_nabla_airy (F : opers (sl2OperDatum ℚ))
    (hF : (F : formalLoopAlgebra ℚ (sl (Fin 2) ℚ)) = comb 0 (HahnSeries.single 1 1) 1)
    (u w : (operDatum (sl2OperDatum ℚ) F).bΩ.comap (operDatum (sl2OperDatum ℚ) F).nabla)
    (hu : (u : formalLoopAlgebra ℚ (sl (Fin 2) ℚ)) = comb 0 (HahnSeries.single 1 2) 2)
    (hw : (w : formalLoopAlgebra ℚ (sl (Fin 2) ℚ)) =
      comb (HahnSeries.single (-2) 1) 2 (HahnSeries.single (-1) 2)) :
    (sl2OperDatum ℚ).res F ((sl2OperDatum ℚ).nabla F (Submodule.Quotient.mk u))
      (Submodule.Quotient.mk w) = 4 := by
  refine (res_nabla_mk F u w).trans ?_
  have h2 : (2 : LaurentSeries ℚ) = HahnSeries.single 0 2 := (map_ofNat HahnSeries.C 2).symm
  rw [hF, hu, hw, connection_comb]
  refine (res_comb _ _ _ _ _ _).trans ?_
  simp only [h2, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single,
    HahnSeries.single_mul_single, map_zero, zero_mul, mul_zero, one_mul, zero_sub, sub_zero,
    zero_add, add_zero]
  norm_num [Ring.choose_one_right]

end ComplementaryLemmas.OperBracket.SlTwo

namespace NormalizedEnvelopingAlgebra

variable (k : Type u) [Field k] {L : Type v} [LieRing L] [LieAlgebra k L]
  (one : LieAlgebra.center k L)

/-- `Z` acts on a `U′`-module by maps commuting with `𝔤̃`.
Catalogue: rt-con-twisted-enveloping-algebra-u-g-centre-z-z-category-structure. -/
theorem invariantsAction_commute (M : Type*) [AddCommGroup M] [Module k M]
    [Module (NormalizedEnvelopingAlgebra k one) M]
    [IsScalarTower k (NormalizedEnvelopingAlgebra k one) M] (z : invariants k one) (x : L)
    (m : M) :
    invariantsAction k one M z (mk k one (UniversalEnvelopingAlgebra.ι k x) • m) =
      mk k one (UniversalEnvelopingAlgebra.ι k x) • invariantsAction k one M z m := by
  simp only [invariantsAction, AlgHom.comp_apply, Algebra.lsmul_coe, Subalgebra.coe_val,
    smul_smul]
  rw [(Subalgebra.mem_centralizer_iff (R := k)).1 z.2 _ ⟨x, rfl⟩]

/-- For `𝔤̃` abelian every generator `x ∈ 𝔤̃` of `U′` is invariant.
Catalogue: rt-con-twisted-enveloping-algebra-u-g-centre-z-z-category-structure. -/
theorem mk_ι_mem_invariants [IsLieAbelian L] (x : L) :
    mk k one (UniversalEnvelopingAlgebra.ι k x) ∈ invariants k one := by
  rw [invariants, Subalgebra.mem_centralizer_iff]
  rintro _ ⟨y, rfl⟩
  change mk k one (UniversalEnvelopingAlgebra.ι k y) * mk k one (UniversalEnvelopingAlgebra.ι k x) =
    mk k one (UniversalEnvelopingAlgebra.ι k x) * mk k one (UniversalEnvelopingAlgebra.ι k y)
  have h := (UniversalEnvelopingAlgebra.ι k : L →ₗ⁅k⁆ UniversalEnvelopingAlgebra k L).map_lie y x
  rw [trivial_lie_zero, map_zero, Ring.lie_def, eq_comm, sub_eq_zero] at h
  rw [← map_mul (mk k one), ← map_mul (mk k one), h]

/-- `h` restricts to `Lie_𝔥` on the generators.
Catalogue: rt-con-canonical-morphism-twisted-enveloping-algebra-h-h-0a. -/
theorem lift_mk_ι {A : Type*} [Ring A] [Algebra k A] (f : L →ₗ⁅k⁆ A) (hf : f one = 1) (x : L) :
    lift k one f hf (mk k one (UniversalEnvelopingAlgebra.ι k x)) = f x := by
  rw [lift, mk, RingQuot.liftAlgHom_mkAlgHom_apply, UniversalEnvelopingAlgebra.lift_ι_apply]

end NormalizedEnvelopingAlgebra

namespace LieHom

variable {k L A B : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Ring A] [Algebra k A] [Ring B]
  [Algebra k B]

/-- Central charges add: if `a(z) = α` and `l(z) = β` then `Lie_𝔟(z) = α + β`.
Catalogue: rt-con-canonical-morphism-twisted-enveloping-algebra-h-h-0a. -/
theorem tensorSum_apply_scalar (a : L →ₗ⁅k⁆ A) (l : L →ₗ⁅k⁆ B) (z : L) (α β : k)
    (ha : a z = α • 1) (hl : l z = β • 1) : tensorSum a l z = (α + β) • (1 : A ⊗[k] B) := by
  change a z ⊗ₜ 1 + 1 ⊗ₜ l z = _
  rw [ha, hl, add_smul, Algebra.TensorProduct.one_def, TensorProduct.tmul_smul]
  simp only [TensorProduct.smul_tmul']

end LieHom

namespace LieAlgebra.HarishChandraPair

variable {k g K : Type*} [Field k] [LieRing g] [LieAlgebra k g] [Group K]
  {P : HarishChandraPair k g K} {one : LieAlgebra.center k g} {V : Type*} [AddCommGroup V]
  [Module k V] [LieRingModule g V] [LieModule k g V]

/-- A trivial `𝔤`-module carries no twisted structure unless it is zero.
Catalogue: rt-con-harish-chandra-complexes-aut-o-symmetry. -/
theorem TwistedGKModule.subsingleton_of_isTrivial (M : P.TwistedGKModule one V)
    [LieModule.IsTrivial g V] : Subsingleton V :=
  ⟨fun v w ↦ by rw [← M.one_lie v, ← M.one_lie w, trivial_lie_zero, trivial_lie_zero]⟩

/-- Degenerate case `1 = 0` (`U′ = 0`): only the zero module is twisted.
Catalogue: rt-con-harish-chandra-complexes-aut-o-symmetry. -/
theorem TwistedGKModule.subsingleton_of_one_eq_zero (M : P.TwistedGKModule one V)
    (h : (one : g) = 0) : Subsingleton V :=
  ⟨fun v w ↦ by rw [← M.one_lie v, ← M.one_lie w, h, zero_lie, zero_lie]⟩

end LieAlgebra.HarishChandraPair

namespace Gl2O2

open Matrix

/-- The identity matrix, central in `𝔤𝔩₂(ℂ)`: the element `1` of the twisted pair. -/
def one : LieAlgebra.center ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨1, (LieModule.mem_maxTrivSubmodule _ _ _ _).2 fun y ↦ by
    rw [Ring.lie_def, mul_one, one_mul, sub_self]⟩

open ComplementaryLemmas.RegularFunctions (orthogonalMatrix orthogonalMatrix_apply orthogonalEntries_map
  isAlgebraic_mulVec matrixDifferential)

/-- The standard representation of `O(2)` on `ℂ²`. -/
noncomputable def stdRep : Representation ℂ (Matrix.orthogonalGroup (Fin 2) ℝ) (Fin 2 → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] _).toMonoidHom.comp
    (orthogonalMatrix ℂ (Fin 2))

/-- The standard representation `ℂ²` of Frenkel's pair `(𝔤𝔩₂, O(2))`: `O(2)` acts by matrices and
the central identity matrix `1 ∈ 𝔤𝔩₂` acts by the identity, a twisted Harish-Chandra module. -/
noncomputable def twistedStd :
    LieAlgebra.HarishChandraPair.gl2O2.TwistedGKModule one (Fin 2 → ℂ) where
  rep := stdRep
  locallyFinite v := ⟨⊤, Submodule.mem_top, inferInstance, fun _ ↦ le_top⟩
  hasDerivative := (isAlgebraic_mulVec (orthogonalEntries_map ℂ (Fin 2)) stdRep
    fun _ _ ↦ rfl).hasDerivative
  rep_lie κ x v := by
    change orthogonalMatrix ℂ (Fin 2) κ *ᵥ (x *ᵥ v) =
      (orthogonalMatrix ℂ (Fin 2) κ * (x * orthogonalMatrix ℂ (Fin 2) κ⁻¹)) *ᵥ
        (orthogonalMatrix ℂ (Fin 2) κ *ᵥ v)
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc x, ← map_mul,
      inv_mul_cancel, map_one, Matrix.mul_one]
  one_lie v := by
    change (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = v
    exact one_mulVec v

/-- `O(2)` acts non-trivially: the reflection `diag(1, -1)` sends `e₂` to `-e₂`. -/
theorem twistedStd_rep_reflection :
    ∃ κ, twistedStd.rep κ (Pi.single 1 1) = -Pi.single 1 1 := by
  refine ⟨⟨!![1, 0; 0, -1], ?_⟩, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;>
      simp [twistedStd, stdRep, orthogonalMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Non-instance: a module on which `O(2)` acts as on the plane while the generator of the rotations
acts by zero is no twisted module, whatever the centre does. Catches a twisted module whose action of
`𝔨` is not the derivative of the action of `K`.
Catalogue: rt-con-harish-chandra-complexes-aut-o-symmetry. -/
theorem not_exists_twisted_rotation {V : Type} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (Matrix (Fin 2) (Fin 2) ℂ) V] [LieModule ℂ (Matrix (Fin 2) (Fin 2) ℂ) V]
    (h : ∀ v : V, ⁅(!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ), v⁆ = 0)
    (e : V ≃ₗ[ℂ] (Fin 2 → ℂ)) (z : LieAlgebra.center ℂ (Matrix (Fin 2) (Fin 2) ℂ)) :
    ¬ ∃ M : LieAlgebra.HarishChandraPair.gl2O2.TwistedGKModule z V,
      ∀ κ v, e (M.rep κ v) = orthogonalMatrix ℂ (Fin 2) κ *ᵥ e v := by
  rintro ⟨M, hM⟩
  have hJ : !![0, -1; 1, 0] ∈ LieAlgebra.HarishChandraPair.gl2O2.lieAlgebra := by
    refine (LieAlgebra.Orthogonal.mem_so _ _ _).mpr ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp
  obtain ⟨ξ, hξ⟩ := LieAlgebra.HarishChandraPair.gl2O2.lieEquiv.surjective ⟨_, hJ⟩
  have h₁ := M.isAlgebraic.map_derivative (isAlgebraic_mulVec (orthogonalEntries_map ℂ (Fin 2))
    stdRep fun _ _ ↦ rfl) e.toLinearMap hM ξ (e.symm (Pi.single 0 1))
  have hJ' : matrixDifferential (orthogonalEntries_map ℂ (Fin 2)) ξ = !![0, -1; 1, 0] :=
    congrArg Subtype.val hξ
  have h₂ : LieModule.toEnd ℂ (Matrix (Fin 2) (Fin 2) ℂ) V
      (LieAlgebra.HarishChandraPair.gl2O2.lieEquiv ξ) (e.symm (Pi.single 0 1)) = 0 :=
    (congrArg (fun x : LieAlgebra.HarishChandraPair.gl2O2.lieAlgebra ↦
      ⁅(x : Matrix (Fin 2) (Fin 2) ℂ), e.symm (Pi.single 0 1)⁆) hξ).trans (h _)
  rw [hJ', h₂, map_zero] at h₁
  simpa using congrFun h₁ 1

end Gl2O2

namespace ComplementaryLemmas.HeisenbergPair

/-- The Fock space of the Heisenberg algebra `k((t)) ⊕ k` is a twisted module over the pair given by
the loops and the arcs of the multiplicative group: the central element acts as the identity. -/
noncomputable def twistedFock (k : Type*) [Field k] [CharZero k] :
    (pair k).TwistedGKModule (one k) (FockSpace k) where
  __ := fock k
  one_lie := one_lie

end ComplementaryLemmas.HeisenbergPair

namespace LieModule

variable (k g M : Type*) [Field k] [LieRing g] [LieAlgebra k g] [AddCommGroup M] [Module k M]
  [LieRingModule g M] [LieModule k g M]

/-- The trivialization intertwines the twisted action with the action on the `M`-factor.
Catalogue: rt-con-explicit-twisted-harish-chandra-action-g-g-mod. -/
theorem firstOrderTrivialization_twistedAction (x : g) (p : M × (g →ₗ[k] M)) :
    firstOrderTrivialization k g M (firstOrderTwistedAction k g M x p) =
      (⁅x, (firstOrderTrivialization k g M p).1⁆,
        (toEnd k g M x : Module.End k M) ∘ₗ (firstOrderTrivialization k g M p).2) := by
  refine Prod.ext rfl (LinearMap.ext fun y ↦ ?_)
  change dualAction k g M ⁅x, p.1⁆ y +
      (dualAction k g M p.1 ∘ₗ (LieAlgebra.ad k g x : g →ₗ[k] g) +
        (toEnd k g M x : Module.End k M) ∘ₗ p.2) y =
    (toEnd k g M x : Module.End k M) ((dualAction k g M p.1 + p.2) y)
  simp only [dualAction, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply,
    LieHom.coe_toLinearMap, toEnd_apply_apply, LieAlgebra.ad_apply, lie_add]
  rw [leibniz_lie x y p.1]
  abel

/-- The twisted action is a Lie algebra action.
Catalogue: rt-con-explicit-twisted-harish-chandra-action-g-g-mod. -/
theorem firstOrderTwistedAction_lie (x y : g) (p : M × (g →ₗ[k] M)) :
    firstOrderTwistedAction k g M ⁅x, y⁆ p =
      firstOrderTwistedAction k g M x (firstOrderTwistedAction k g M y p) -
        firstOrderTwistedAction k g M y (firstOrderTwistedAction k g M x p) := by
  apply (firstOrderTrivialization k g M).injective
  simp only [map_sub, firstOrderTrivialization_twistedAction]
  refine Prod.ext ?_ (LinearMap.ext fun z ↦ ?_)
  · simp only [Prod.fst_sub, lie_lie]
  · simp only [Prod.snd_sub, LinearMap.sub_apply, LinearMap.comp_apply, toEnd_apply_apply,
      lie_lie]

end LieModule
