import Canon.RepresentationTheory.Modular.AJS.Category
import Canon.RepresentationTheory.Modular.AJS.Category.Sanity

noncomputable section

open CategoryTheory CategoryTheory.Limits WeightModuleCat

namespace RT.Witnesses.RepresentationTheory.Modular.AJS.Category

/-- `C_A` of rank zero, `A = U = U⁰ = ℚ`, `X = ℤ`. -/
abbrev CQ : Type 1 :=
  WeightModuleCat.{0} RankZero.grading (AlgHom.id ℚ ℚ) (fun _ : ℤ => AlgHom.id ℚ ℚ) (AlgHom.id ℚ ℚ)

/-- The zero module of `C_A`. -/
def zeroObj : CQ where
  carrier := PUnit
  algebraMap_smul _ _ := rfl
  grading _ := ⊥
  iSupIndep_grading _ := disjoint_bot_left
  iSup_grading_eq_top := eq_top_iff.2 fun x _ => by rw [Subsingleton.elim x 0]; exact zero_mem _
  smul_mem _ _ u _ m _ := by rw [Subsingleton.elim (u • m) 0]; exact zero_mem _
  weight_smul _ _ _ _ := Subsingleton.elim _ _

/-- The zero module is a zero object of `C_A`. -/
theorem isZero_zeroObj : IsZero zeroObj where
  unique_to Y := ⟨⟨⟨0⟩, fun f => Hom.ext (DFunLike.ext _ _ fun x => by
    obtain ⟨⟩ := (x : PUnit)
    exact (map_zero f.hom).trans (map_zero (0 : zeroObj ⟶ Y).hom).symm)⟩⟩
  unique_from Y := ⟨⟨⟨0⟩, fun f => Hom.ext (DFunLike.ext _ _ fun _ =>
    Subsingleton.elim (α := PUnit) _ _)⟩⟩

/-- `M = A^0 ⊕ A^0`: `ℚ²` concentrated in weight `0`. -/
abbrev pairObj : CQ where
  carrier := ℚ × ℚ
  algebraMap_smul _ _ := rfl
  grading ν := if ν = 0 then ⊤ else ⊥
  iSupIndep_grading := by
    refine iSupIndep_def.2 fun ν => ?_
    by_cases h : ν = 0
    · subst h
      exact Disjoint.mono_right
        (iSup₂_le fun ν' hν' => by simp only [hν', ↓reduceIte, le_refl]) disjoint_bot_right
    · simp only [h, ↓reduceIte, disjoint_bot_left]
  iSup_grading_eq_top := eq_top_iff.2 (le_iSup_of_le 0 (if_pos rfl).ge)
  smul_mem μ ν u hu m hm := by
    by_cases hμ : μ = 0
    · by_cases hν : ν = 0
      · simp only [hμ, hν, add_zero, ↓reduceIte, Submodule.mem_top]
      · have hu0 : u = 0 := by simpa [RankZero.grading, hν] using hu
        rw [hu0, zero_smul]; exact zero_mem _
    · rw [show m = 0 by simpa only [hμ, ↓reduceIte, Submodule.mem_bot] using hm, smul_zero]
      exact zero_mem _
  weight_smul _ _ _ _ := rfl

/-- The grading of `M`. -/
theorem pairObj_grading (μ : ℤ) :
    pairObj.grading μ = (if μ = 0 then ⊤ else ⊥ : Submodule ℚ (ℚ × ℚ)) := rfl

/-- The inclusion `A^0 ⟶ M` of the first coordinate, `a ↦ (a, 0)`. -/
def inl : RankZero.obj 0 ⟶ pairObj :=
  ⟨⟨⟨fun a => ((show ℚ from a), (0 : ℚ)), fun _ _ => Prod.ext rfl (add_zero 0).symm⟩,
      fun c _ => Prod.ext rfl (mul_zero c).symm⟩,
    fun c _ => Prod.ext rfl (mul_zero c).symm,
    fun μ m hm => by
      rw [pairObj_grading]
      by_cases h : μ = 0
      · rw [if_pos h]; trivial
      · rw [RankZero.obj_grading, if_neg h] at hm
        rw [if_neg h, (Submodule.mem_bot ℚ).1 hm]; exact zero_mem _⟩

/-- The inclusion `A^0 ⟶ M` of the second coordinate, `b ↦ (0, b)`. -/
def inr : RankZero.obj 0 ⟶ pairObj :=
  ⟨⟨⟨fun b => ((0 : ℚ), (show ℚ from b)), fun _ _ => Prod.ext (add_zero 0).symm rfl⟩,
      fun c _ => Prod.ext (mul_zero c).symm rfl⟩,
    fun c _ => Prod.ext (mul_zero c).symm rfl,
    fun μ m hm => by
      rw [pairObj_grading]
      by_cases h : μ = 0
      · rw [if_pos h]; trivial
      · rw [RankZero.obj_grading, if_neg h] at hm
        rw [if_neg h, (Submodule.mem_bot ℚ).1 hm]; exact zero_mem _⟩

/-- The second projection `M ⟶ A^0`, `(a, b) ↦ b`. -/
def snd : pairObj ⟶ RankZero.obj 0 :=
  ⟨⟨⟨fun m : ℚ × ℚ => m.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl,
    fun μ m hm => by
      rw [RankZero.obj_grading]
      by_cases h : μ = 0
      · rw [if_pos h]; trivial
      · rw [pairObj_grading, if_neg h] at hm
        rw [if_neg h, (Submodule.mem_bot ℚ).1 hm]; exact zero_mem _⟩

/-- `inl` is a monomorphism. -/
theorem mono_inl : Mono inl :=
  ⟨fun {W} _ _ e => Hom.ext (DFunLike.ext _ _ fun x =>
    congrArg Prod.fst (congrArg (fun f : W ⟶ pairObj => (show ℚ × ℚ from f.hom x)) e))⟩

/-- `inl ≫ snd = 0`. -/
theorem inl_snd : inl ≫ snd = 0 := Hom.ext (DFunLike.ext _ _ fun _ => rfl)

/-- `A^0 ≅ M / A^0` via `snd`: the cokernel of `inl`; `g` factors as `b ↦ g (0, b)`. -/
def isColimit_snd : IsColimit (CokernelCofork.ofπ snd inl_snd) :=
  CokernelCofork.IsColimit.ofπ _ _ (fun g _ => inr ≫ g)
    (fun {Z'} g hg => Hom.ext (DFunLike.ext _ _ fun m => by
      have h0 : g.hom (m.1, 0) = 0 :=
        congrArg (fun f : RankZero.obj 0 ⟶ Z' => f.hom m.1) hg
      have hm : m = (m.1, 0) + (0, m.2) := Prod.ext (add_zero _).symm (zero_add _).symm
      change g.hom (0, m.2) = g.hom m
      conv_rhs => rw [hm]
      rw [map_add, h0, zero_add]))
    (fun g _ f hf => Hom.ext (DFunLike.ext _ _ fun b => by
      change f.hom b = g.hom (0, b)
      rw [← hf]; rfl))

/-- A `Z_A`-filtration in `C_A` of rank zero (`A = U = U⁰ = ℚ`, `X = ℤ`, `Z_A(λ) = A^λ`):
`0 ⊂ A^0 ⊂ A^0 ⊕ A^0 = M`, of length `2`, with both subquotients `Z_A(0) = A^0`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §2.12, p. 26. -/
def zFiltrationPair : ZFiltration RankZero.obj pairObj where
  length := 2
  step := ![zeroObj, RankZero.obj 0, pairObj]
  isZero_step_zero := isZero_zeroObj
  stepLastIso := Iso.refl _
  incl := fun | ⟨0, _⟩ => (0 : zeroObj ⟶ RankZero.obj 0) | ⟨1, _⟩ => inl
  mono_incl := fun
    | ⟨0, _⟩ => ⟨fun _ _ _ => isZero_zeroObj.eq_of_tgt _ _⟩
    | ⟨1, _⟩ => mono_inl
  weight := fun _ => 0
  proj := fun | ⟨0, _⟩ => 𝟙 (RankZero.obj 0) | ⟨1, _⟩ => snd
  incl_proj := fun | ⟨0, _⟩ => zero_comp | ⟨1, _⟩ => inl_snd
  isColimit := fun
    | ⟨0, _⟩ => CokernelCofork.IsColimit.ofId (Y := RankZero.obj 0) _ rfl
    | ⟨1, _⟩ => isColimit_snd

/-- The filtration `zFiltrationPair` has length `2` (it is not the trivial one-step filtration). -/
theorem zFiltrationPair_length : zFiltrationPair.length = 2 := rfl

end RT.Witnesses.RepresentationTheory.Modular.AJS.Category
