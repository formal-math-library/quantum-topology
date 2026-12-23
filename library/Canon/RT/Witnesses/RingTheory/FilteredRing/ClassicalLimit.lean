import Canon.RingTheory.FilteredRing.ClassicalLimit
import Canon.RingTheory.FilteredRing.ClassicalLimit.Sanity
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Final

open CategoryTheory Limits

namespace RT.Witnesses.RingTheory.FilteredRing.ClassicalLimit

/-- The filtration `ℤ ⥤ ModuleCat ℚ` of `ℚ`-vector spaces with restriction `colim` (Raskin,
*W-algebras and Whittaker categories*, Example A.3.3). -/
noncomputable def moduleCatRat : CategoryFiltration.{1, 0, 1} (ModuleCat.{0} ℚ) :=
  CategoryFiltration.vectFiltration ℚ

/-- Nondegeneracy: `ℏ` is not invertible on the Rees object of the filtration of `ℚ` jumping
at `1`. -/
theorem not_isIso_hbar :
    ¬ IsIso (moduleCatRat.hbar.app (CategoryFiltration.reesStep ℚ)) :=
  CategoryFiltration.not_isIso_hbar ℚ

/-- The monotone map `n ↦ n + 1`, `ℕ ⥤ ℤ`. -/
def natShift : ℕ ⥤ ℤ :=
  Monotone.functor (f := fun n : ℕ => (n : ℤ) + 1) fun a b h => by
    simp only [add_le_add_iff_right, Nat.cast_le]; exact h

/-- `n ↦ n + 1` is final (`ℕ` and `ℤ` are filtered and `ℤ` is thin). -/
instance final_natShift : natShift.Final :=
  Functor.final_of_exists_of_isFiltered _
    (fun d => ⟨d.toNat, ⟨homOfLE (by change d ≤ (d.toNat : ℤ) + 1; omega)⟩⟩)
    (fun _ _ => ⟨_, 𝟙 _, Subsingleton.elim _ _⟩)

/-- `ℕ` is connected (it is filtered). -/
instance isConnected_nat : IsConnected ℕ := IsFiltered.isConnected ℕ

/-- From degree `1` on, the Rees object of the step filtration of `ℚ` is `ℚ`. -/
noncomputable def reesStepShiftIso :
    natShift ⋙ CategoryFiltration.reesStep ℚ ≅ (Functor.const ℕ).obj (ModuleCat.of ℚ ℚ) :=
  NatIso.ofComponents
    (fun n => ((LinearEquiv.ofEq _ ⊤ (if_pos (by change (1 : ℤ) ≤ (n : ℤ) + 1; omega))).trans
      (LinearEquiv.ofTop ⊤ rfl)).toModuleIso)
    (fun _ => by ext; rfl)

/-- Model: the filtration of the line `ℚ` with one jump at `1` (`F_n = 0` for `n ≤ 0`,
`F_n = ℚ` for `n ≥ 1`), as a filtered object of `Fil Vect = ℤ ⥤ ModuleCat ℚ` (Raskin,
*W-algebras and Whittaker categories*, Definition A.3.1 and Example A.3.3) restricting to `ℚ`:
`colim_n F_n ≅ ℚ`. It is not `ℏ`-local (`not_isIso_hbar`), so it is not `j_* ℚ`. -/
noncomputable def stepFiltrationOn :
    (CategoryFiltration.vectFiltration ℚ).FiltrationOn (ModuleCat.of ℚ ℚ) where
  obj := CategoryFiltration.reesStep ℚ
  iso := (Functor.Final.colimitIso natShift (CategoryFiltration.reesStep ℚ)).symm ≪≫
    HasColimit.isoOfNatIso reesStepShiftIso ≪≫
    colimit.isoColimitCocone ⟨_, isColimitConstCocone ℕ (ModuleCat.of ℚ ℚ)⟩

/-- Nondegeneracy: `ℏ` is not invertible on the filtered object of `stepFiltrationOn`. -/
theorem stepFiltrationOn_not_isIso_hbar :
    ¬ IsIso ((CategoryFiltration.vectFiltration ℚ).hbar.app stepFiltrationOn.obj) :=
  CategoryFiltration.not_isIso_hbar ℚ

/-- Model: base change `ℝ ⊗_ℚ − : Vect_ℚ ⥤ Vect_ℝ` is a filtered functor (Raskin, *W-algebras
and Whittaker categories*, Definition A.3.1, for `Fil Vect = ℤ ⥤ Vect` of Example A.3.3):
`Fil F` applies `ℝ ⊗_ℚ −` degreewise, commutes with the shift and with `ℏ` on the nose, and
commutes with restriction `colim` because base change is a left adjoint. -/
noncomputable def baseChangeFilteredFunctor :
    CategoryFiltration.FilteredFunctor (CategoryFiltration.vectFiltration ℚ)
      (CategoryFiltration.vectFiltration ℝ)
      (ModuleCat.extendScalars.{0, 0, 0} (Rat.castHom ℝ)) where
  fil := (Functor.whiskeringRight ℤ _ _).obj
    (ModuleCat.extendScalars.{0, 0, 0} (Rat.castHom ℝ))
  twistIso := Iso.refl _
  hbar_app _ := NatTrans.ext (funext fun _ => Category.comp_id _)
  restrictionIso := preservesColimitNatIso _

open TrivSqZeroExt

/-- The `ℤ`-grading of `ℚ ⊕ ℚ` (as `TrivSqZeroExt ℚ ℚ`) with the first summand in
degree `a` and the second in degree `b`. -/
def twoGrade (a b n : ℤ) : Submodule ℚ (TrivSqZeroExt ℚ ℚ) where
  carrier := {x | (n ≠ a → x.fst = 0) ∧ (n ≠ b → x.snd = 0)}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    exact ⟨fun h => by simp [hx1 h, hy1 h], fun h => by simp [hx2 h, hy2 h]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' := by
    rintro c x ⟨hx1, hx2⟩
    exact ⟨fun h => by simp [hx1 h], fun h => by simp [hx2 h]⟩

theorem mem_twoGrade {a b n : ℤ} {x : TrivSqZeroExt ℚ ℚ} :
    x ∈ twoGrade a b n ↔ (n ≠ a → x.fst = 0) ∧ (n ≠ b → x.snd = 0) := Iff.rfl

/-- A homogeneous element of `twoGrade a b` sits in degree `a`, in degree `b`, or is
zero. -/
theorem twoGrade_cases {a b n : ℤ} (hab : a ≠ b) {x : TrivSqZeroExt ℚ ℚ}
    (hx : x ∈ twoGrade a b n) :
    (n = a ∧ x.snd = 0) ∨ (n = b ∧ x.fst = 0) ∨ x = 0 := by
  by_cases ha : n = a
  · exact Or.inl ⟨ha, hx.2 (ha ▸ hab)⟩
  · by_cases hb : n = b
    · exact Or.inr (Or.inl ⟨hb, hx.1 ha⟩)
    · exact Or.inr (Or.inr (TrivSqZeroExt.ext (hx.1 ha) (hx.2 hb)))

/-- The projection onto the degree-`a` summand. -/
def twoGradeFst (a b : ℤ) : TrivSqZeroExt ℚ ℚ →+ twoGrade a b a :=
  AddMonoidHom.mk' (fun x => ⟨inl x.fst, fun h => (h rfl).elim, fun _ => by simp⟩)
    (fun x y => Subtype.ext (by simp [inl_add]))

/-- The projection onto the degree-`b` summand. -/
def twoGradeSnd (a b : ℤ) : TrivSqZeroExt ℚ ℚ →+ twoGrade a b b :=
  AddMonoidHom.mk' (fun x => ⟨inr x.snd, fun _ => by simp, fun h => (h rfl).elim⟩)
    (fun x y => Subtype.ext (by simp [inr_add]))

/-- The splitting map `ℚ ⊕ ℚ → ⨁ₙ twoGrade a b n`. -/
def twoGradeDecompose (a b : ℤ) :
    TrivSqZeroExt ℚ ℚ →+ DirectSum ℤ (fun n => twoGrade a b n) :=
  (DirectSum.of (fun n => twoGrade a b n) a).comp (twoGradeFst a b) +
    (DirectSum.of (fun n => twoGrade a b n) b).comp (twoGradeSnd a b)

theorem twoGradeDecompose_comp_coe (a b : ℤ) (hab : a ≠ b) :
    (twoGradeDecompose a b).comp (DirectSum.coeAddMonoidHom (twoGrade a b)) =
      AddMonoidHom.id _ := by
  refine DirectSum.addHom_ext fun n w => ?_
  obtain ⟨v, hv⟩ := w
  rcases twoGrade_cases hab hv with ⟨rfl, h2⟩ | ⟨rfl, h1⟩ | rfl
  · have e1 : twoGradeFst n b v = ⟨v, hv⟩ := Subtype.ext (TrivSqZeroExt.ext rfl h2.symm)
    have e2 : twoGradeSnd n b v = 0 := Subtype.ext (by simp [twoGradeSnd, h2])
    simp [twoGradeDecompose, DirectSum.coeAddMonoidHom_of, e1, e2]
  · have e1 : twoGradeFst a n v = 0 := Subtype.ext (by simp [twoGradeFst, h1])
    have e2 : twoGradeSnd a n v = ⟨v, hv⟩ := Subtype.ext (TrivSqZeroExt.ext h1.symm rfl)
    simp [twoGradeDecompose, DirectSum.coeAddMonoidHom_of, e1, e2]
  · have e0 : (⟨0, hv⟩ : twoGrade a b n) = 0 := rfl
    simp [e0]

/-- The decomposition `ℚ ⊕ ℚ = ⨁ₙ twoGrade a b n` for `a ≠ b`. -/
abbrev twoGradeDecomposition (a b : ℤ) (hab : a ≠ b) :
    DirectSum.Decomposition (twoGrade a b) where
  decompose' := twoGradeDecompose a b
  left_inv x := by
    simp [twoGradeDecompose, twoGradeFst, twoGradeSnd, DirectSum.coeAddMonoidHom_of,
      inl_fst_add_inr_snd_eq]
  right_inv y := DFunLike.congr_fun (twoGradeDecompose_comp_coe a b hab) y

/-- `Λ(𝔤𝔩₁*) = ℚ ⊕ ℚ ξ` graded with `ξ` in degree `1`. -/
instance gradedAlgebraExterior : GradedAlgebra (twoGrade 0 1) where
  toDecomposition := twoGradeDecomposition 0 1 (by decide)
  one_mem := ⟨fun h => (h rfl).elim, fun _ => snd_one⟩
  mul_mem := by
    rintro i j x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [fst_mul]
      by_cases hi : i = 0
      · rw [hy1 (by omega), mul_zero]
      · rw [hx1 hi, zero_mul]
    · rw [snd_mul]
      have e1 : x.fst • y.snd = 0 := by
        by_cases hi : i = 0
        · rw [hy2 (by omega), smul_zero]
        · rw [hx1 hi, zero_smul]
      have e2 : MulOpposite.op y.fst • x.snd = 0 := by
        by_cases hj : j = 0
        · rw [hx2 (by omega), smul_zero]
        · rw [hy1 hj, MulOpposite.op_zero, zero_smul]
      rw [e1, e2, add_zero]

/-- `𝔤_Ω = ℚ Lie ⊕ ℚ i` graded with `Lie` in degree `0` and `i` in degree `-1`. -/
instance decompositionCartan : DirectSum.Decomposition (twoGrade 0 (-1)) :=
  twoGradeDecomposition 0 (-1) (by decide)

/-- Contraction `i : Λ(𝔤𝔩₁*) → Λ(𝔤𝔩₁*)`, `c + d ξ ↦ d`. -/
def contraction : TrivSqZeroExt ℚ ℚ →ₗ[ℚ] TrivSqZeroExt ℚ ℚ where
  toFun x := inl x.snd
  map_add' x y := by simp [inl_add]
  map_smul' c x := TrivSqZeroExt.ext (by simp) (by simp)

/-- `ρ : 𝔤_Ω → End Ω`, `Lie` acting by zero (coadjoint action of the abelian `𝔤𝔩₁`) and
`i` by contraction. -/
def cartanRho : TrivSqZeroExt ℚ ℚ →ₗ[ℚ] Module.End ℚ (TrivSqZeroExt ℚ ℚ) :=
  (sndHom ℚ ℚ).smulRight contraction

/-- The action of `𝔤_Ω` on `C·⊗V`, `V` the weight-`1` character: `Lie` acts by the weight
`1`, `i` by contraction. -/
def cartanAct : TrivSqZeroExt ℚ ℚ →ₗ[ℚ] Module.End ℚ (TrivSqZeroExt ℚ ℚ) :=
  (fstHom ℚ ℚ ℚ).toLinearMap.smulRight LinearMap.id + (sndHom ℚ ℚ).smulRight contraction

theorem cartanRho_apply_fst (x m : TrivSqZeroExt ℚ ℚ) : (cartanRho x m).fst = x.snd * m.snd := by
  simp [cartanRho, contraction]

theorem cartanRho_apply_snd (x m : TrivSqZeroExt ℚ ℚ) : (cartanRho x m).snd = 0 := by
  simp [cartanRho, contraction]

theorem cartanAct_apply_fst (x m : TrivSqZeroExt ℚ ℚ) :
    (cartanAct x m).fst = x.fst * m.fst + x.snd * m.snd := by
  simp [cartanAct, contraction]

theorem cartanAct_apply_snd (x m : TrivSqZeroExt ℚ ℚ) :
    (cartanAct x m).snd = x.fst * m.snd := by
  simp [cartanAct, contraction]

/-- Model: the graded `(Ω_g, 𝔤_Ω)`-module `C·⊗V` of Beilinson–Drinfeld, *Quantization of
Hitchin's integrable system*, §7.13.26 (pdf p. 352), at `𝔤 = 𝔤𝔩₁` and `V` the weight-`1`
character: `Ω = Λ(𝔤𝔩₁*) = ℚ ⊕ ℚ ξ` (`ξ` of degree `1`), `𝔤_Ω = ℚ Lie ⊕ ℚ i` (degrees `0`,
`-1`, zero bracket), `M = Ω ⊗ V = Ω` with `Ω` acting by multiplication, `Lie` by `1` and `i` by
contraction, an odd derivation. -/
noncomputable def cartanModule :
    GradedOmegaModule ℚ (twoGrade 0 1) (twoGrade 0 (-1)) 0 cartanRho
      (TrivSqZeroExt ℚ ℚ) (twoGrade 0 1) where
  smulΩ := Algebra.lmul ℚ _
  smulΩ_mem ha hm := by
    simpa [Algebra.coe_lmul_eq_mul] using SetLike.GradedMul.mul_mem ha hm
  act := cartanAct
  act_mem {i j x m} hx hm := by
    rw [mem_twoGrade, cartanAct_apply_fst, cartanAct_apply_snd]
    rcases twoGrade_cases (by decide) hx with ⟨rfl, hx'⟩ | ⟨rfl, hx'⟩ | rfl <;>
      rcases twoGrade_cases (by decide) hm with ⟨rfl, hm'⟩ | ⟨rfl, hm'⟩ | rfl <;>
      simp [*]
  act_bracket {i j x y} hx hy := by
    ext m
    · rcases twoGrade_cases (by decide) hx with ⟨rfl, hx'⟩ | ⟨rfl, hx'⟩ | rfl <;>
        rcases twoGrade_cases (by decide) hy with ⟨rfl, hy'⟩ | ⟨rfl, hy'⟩ | rfl <;>
        simp [cartanAct_apply_fst, cartanAct_apply_snd, *] <;> ring
    · rcases twoGrade_cases (by decide) hx with ⟨rfl, hx'⟩ | ⟨rfl, hx'⟩ | rfl <;>
        rcases twoGrade_cases (by decide) hy with ⟨rfl, hy'⟩ | ⟨rfl, hy'⟩ | rfl <;>
        simp [cartanAct_apply_fst, cartanAct_apply_snd, *] <;> ring
  act_smulΩ {i j x a} hx ha := by
    ext m
    · rcases twoGrade_cases (by decide) hx with ⟨rfl, hx'⟩ | ⟨rfl, hx'⟩ | rfl <;>
        rcases twoGrade_cases (by decide) ha with ⟨rfl, ha'⟩ | ⟨rfl, ha'⟩ | rfl <;>
        simp [cartanAct_apply_fst, cartanAct_apply_snd, cartanRho_apply_fst,
          cartanRho_apply_snd, *] <;> ring
    · rcases twoGrade_cases (by decide) hx with ⟨rfl, hx'⟩ | ⟨rfl, hx'⟩ | rfl <;>
        rcases twoGrade_cases (by decide) ha with ⟨rfl, ha'⟩ | ⟨rfl, ha'⟩ | rfl <;>
        simp [cartanAct_apply_fst, cartanAct_apply_snd, cartanRho_apply_fst,
          cartanRho_apply_snd, *] <;> ring

/-- Nondegeneracy: the odd generator `i` (degree `-1`) acts on `cartanModule` by a nonzero
operator, and so does `Lie` (degree `0`). -/
theorem cartanModule_act_ne_zero :
    cartanModule.act (inr 1) ≠ 0 ∧ cartanModule.act (inl 1) ≠ 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := congrArg (fun f => (f (inr 1 : TrivSqZeroExt ℚ ℚ)).fst) h
    simp [cartanModule, cartanAct_apply_fst] at this
  · have := congrArg (fun f => (f (1 : TrivSqZeroExt ℚ ℚ)).fst) h
    simp [cartanModule, cartanAct_apply_fst] at this

end RT.Witnesses.RingTheory.FilteredRing.ClassicalLimit
