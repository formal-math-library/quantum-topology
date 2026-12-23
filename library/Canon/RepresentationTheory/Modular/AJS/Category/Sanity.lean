import Canon.RepresentationTheory.Modular.AJS.Category
import Mathlib.Algebra.Category.ModuleCat.Basic

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w

section Torus

variable {t X : Type*} [AddCommGroup t] [AddCommGroup X]

/-- `ν̃(H) = H + ν(H)` for `H ∈ t` (not `H - ν(H)`).
Catalogue: rt-def-category-c. -/
theorem WeightModuleCat.torusShift_ι {k : Type*} [CommRing k] [Module k t]
    (d : X →+ Module.Dual k t) (ν : X) (H : t) :
    WeightModuleCat.torusShift d ν (SymmetricAlgebra.ι k t H) =
      SymmetricAlgebra.ι k t H + algebraMap k _ (d ν H) := by
  simp [WeightModuleCat.torusShift]

/-- `(μ + ν)~ = μ̃ ∘ ν̃`: the shifts satisfy AJS 2.1, as `weightTwist` requires.
Catalogue: rt-def-category-c. -/
theorem WeightModuleCat.torusShift_add {k : Type*} [CommRing k] [Module k t]
    (d : X →+ Module.Dual k t) (μ ν : X) :
    WeightModuleCat.torusShift d (μ + ν) =
      (WeightModuleCat.torusShift d μ).comp (WeightModuleCat.torusShift d ν) := by
  refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun H => ?_)
  simp [WeightModuleCat.torusShift_ι, add_assoc]

/-- Over `A = k` with the augmentation `H ↦ 0`, `H ∈ t` acts on `M_ν` by `ν(H)`: `C_k` is the
category of `g_k`-`T_k`-modules.
Catalogue: rt-def-category-c. -/
theorem DeformedRestrictedModuleCat.smul_of_mem {k : Type w} [CommRing k] [Module k t] {B : Type*}
    [Ring B] [Algebra k B] {𝒜 : X → Submodule k B} {j : SymmetricAlgebra k t →ₐ[k] B}
    {d : X →+ Module.Dual k t}
    (M : DeformedRestrictedModuleCat.{w} 𝒜 j d (SymmetricAlgebra.algebraMapInv (R := k) (M := t)))
    {ν : X} {m : M.carrier} (hm : m ∈ M.grading ν) (H : t) :
    j (SymmetricAlgebra.ι k t H) • m = d ν H • m := by
  rw [WeightModuleCat.weight_smul M ν m hm, WeightModuleCat.torusShift_ι, map_add,
    SymmetricAlgebra.algebraMapInv_ι, zero_add, AlgHom.commutes]
  rfl

end Torus

namespace CategoryTheory.ZFiltration

variable {C X : Type*} [Category C] [HasZeroMorphisms C] {Z : X → C} {M : C}

/-- A `Z`-filtration of length `0` exists only on a zero object.
Catalogue: rt-def-z-filtration-module-c. -/
theorem isZero_of_length_eq_zero (F : ZFiltration Z M) (h : F.length = 0) : IsZero M := by
  revert h
  obtain ⟨n, step, hz, e, -, -, -, -, -, -⟩ := F
  intro h
  obtain rfl : n = 0 := h
  exact hz.of_iso e.symm

/-- A `Z`-filtration of length `1` makes `M ≅ Z(λ_1)`.
Catalogue: rt-def-z-filtration-module-c. -/
theorem nonempty_iso_of_length_eq_one (F : ZFiltration Z M) (h : F.length = 1) :
    Nonempty (M ≅ Z (F.weight (Fin.cast h.symm 0))) := by
  revert h
  obtain ⟨n, step, hz, e, incl, -, weight, proj, w, hc⟩ := F
  intro h
  obtain rfl : n = 1 := h
  have h0 : incl 0 = 0 := hz.eq_of_src _ _
  have : IsIso (proj 0) := CokernelCofork.IsColimit.isIso_π _ (hc 0) h0
  exact ⟨e.symm ≪≫ asIso (proj 0)⟩

open ZeroObject in
/-- Every `Z(λ)` has the `Z`-filtration `0 ⊂ Z(λ)` of length `1`.
Catalogue: rt-def-z-filtration-module-c. -/
theorem nonempty_single [HasZeroObject C] (Z : X → C) (l : X) : Nonempty (ZFiltration Z (Z l)) :=
  ⟨{ length := 1
     step := ![0, Z l]
     isZero_step_zero := isZero_zero C
     stepLastIso := Iso.refl _
     incl := fun _ => 0
     mono_incl := fun | ⟨0, _⟩ => mono_of_source_iso_zero _ (Iso.refl _)
     weight := fun _ => l
     proj := fun | ⟨0, _⟩ => 𝟙 (Z l)
     incl_proj := fun | ⟨0, _⟩ => zero_comp
     isColimit := fun | ⟨0, _⟩ => CokernelCofork.IsColimit.ofId (Y := Z l) _ rfl }⟩

end CategoryTheory.ZFiltration

namespace WeightModuleCat

section General

variable {k B U₀ X : Type*} {A : Type w} [CommRing k] [Ring B] [Algebra k B] [Ring U₀]
  [Algebra k U₀] [CommRing A] [Algebra k A] [AddCommGroup X] {𝒜 : X → Submodule k B}
  {j : U₀ →ₐ[k] B} {τ : X → U₀ →ₐ[k] U₀} {π : U₀ →ₐ[k] A}

/-- `O^ν M = M` when `M` lives only in weights `μ ≰ ν`.
Catalogue: rt-def-subcategory-c-truncation-functors-o. -/
theorem truncationKernel_eq_top [LE X] (ν : X) (M : WeightModuleCat.{w} 𝒜 j τ π)
    (h : ∀ μ, μ ≤ ν → M.grading μ = ⊥) : truncationKernel ν M = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hx : x ∈ ⨆ μ, M.grading μ := M.iSup_grading_eq_top ▸ Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun x => x ∈ truncationKernel ν M) hx
    (fun μ m hm => ?_) (zero_mem _) (fun _ _ => add_mem)
  by_cases hμ : μ ≤ ν
  · rw [h μ hμ, Submodule.mem_bot] at hm
    rw [hm]; exact zero_mem _
  · exact Submodule.subset_span (Set.mem_iUnion₂.2 ⟨μ, hμ, hm⟩)

/-- An object of `C_A` whose carrier has at most one element is a zero object. -/
theorem isZero_of_subsingleton_carrier (M : WeightModuleCat.{w} 𝒜 j τ π)
    [Subsingleton M.carrier] : IsZero M where
  unique_to Y := ⟨⟨⟨0⟩, fun f => Hom.ext (LinearMap.ext fun x => by
    rw [Subsingleton.elim x 0, map_zero, map_zero])⟩⟩
  unique_from Y := ⟨⟨⟨0⟩, fun f => Hom.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)⟩⟩

/-- `Γ^ν M = 0` (a zero object of `C_A`) when `M` lives only in weights `μ ≰ ν`.
Catalogue: rt-def-subcategory-c-truncation-functors-o. -/
theorem isZero_truncation [LE X] (h𝒜 : ⨆ ν, 𝒜 ν = ⊤) (ν : X)
    (M : WeightModuleCat.{w} 𝒜 j τ π) (h : ∀ μ, μ ≤ ν → M.grading μ = ⊥) :
    IsZero (truncation h𝒜 ν M) := by
  have htop := truncationKernel_eq_top ν M h
  have : Subsingleton (truncation h𝒜 ν M).carrier :=
    ⟨fun a b => Submodule.Quotient.induction_on _ a fun x =>
      Submodule.Quotient.induction_on _ b fun y => (Submodule.Quotient.eq _).2
        (htop ▸ Submodule.mem_top : x - y ∈ truncationKernel ν M)⟩
  exact isZero_of_subsingleton_carrier _

/-- `Γ'^ν M = 0` (a zero object of `C'_A`) when `M` lives only in weights `μ ≰ ν`.
Catalogue: rt-def-analogous-truncation-category-c-functor-c. -/
theorem isZero_borelTruncation [Preorder X] [AddLeftMono X] (h𝒜 : ⨆ ν, 𝒜 ν = ⊤)
    (hpos : ∀ ν', 𝒜 ν' ≠ ⊥ → 0 ≤ ν') (ν : X) (M : WeightModuleCat.{w} 𝒜 j τ π)
    (h : ∀ μ, μ ≤ ν → M.grading μ = ⊥) : IsZero (borelTruncation h𝒜 hpos ν M) := by
  have htop : borelTruncationKernel ν M = ⊤ := by
    rw [eq_top_iff, ← M.iSup_grading_eq_top]
    refine iSup_le fun μ => ?_
    by_cases hμ : μ ≤ ν
    · rw [h μ hμ]; exact bot_le
    · exact le_iSup₂_of_le μ hμ le_rfl
  have : Subsingleton (borelTruncation h𝒜 hpos ν M).carrier :=
    ⟨fun a b => Submodule.Quotient.induction_on _ a fun x =>
      Submodule.Quotient.induction_on _ b fun y => (Submodule.Quotient.eq _).2
        (htop ▸ Submodule.mem_top : x - y ∈ borelTruncationKernel ν M)⟩
  exact isZero_of_subsingleton_carrier _

/-- `A[λ][λ'] = A[λ + λ']`.
Catalogue: rt-con-weight-twist-functor-m-m-twisted-algebra. -/
theorem weightTwistStructure_add (hτ : ∀ μ ν s, τ (μ + ν) s = τ μ (τ ν s)) (η η' : X) :
    weightTwistStructure (weightTwistStructure π τ η) τ η' = weightTwistStructure π τ (η + η') := by
  ext s
  simp only [weightTwistStructure, AlgHom.comp_apply]
  rw [← hτ, neg_add]

/-- `M[0]` has the grading of `M`.
Catalogue: rt-con-weight-twist-functor-m-m-twisted-algebra. -/
theorem weightTwist_zero_grading (hτ : ∀ μ ν s, τ (μ + ν) s = τ μ (τ ν s))
    (M : WeightModuleCat.{w} 𝒜 j τ π) (μ : X) :
    (weightTwist hτ 0 M).grading μ = M.grading μ := by
  show M.grading (μ - 0) = _
  rw [sub_zero]

end General

namespace RankZero

/-- `U = ℚ` in degree `0`. -/
def grading : ℤ → Submodule ℚ ℚ := fun ν => if ν = 0 then ⊤ else ⊥

/-- `A^μ` over `A = U = U⁰ = ℚ`, `X = ℤ`, trivial `μ̃`. -/
abbrev obj (μ : ℤ) :
    WeightModuleCat.{0} grading (AlgHom.id ℚ ℚ) (fun _ => AlgHom.id ℚ ℚ) (AlgHom.id ℚ ℚ) :=
  oneDim (AlgHom.id ℚ ℚ) (fun ν hν u hu => by simpa [grading, hν] using hu) (fun _ => rfl) μ

/-- The grading of `A^μ`. -/
theorem obj_grading (μ ν : ℤ) : (obj μ).grading ν = if ν = μ then ⊤ else ⊥ := rfl

/-- `A^{-1}` lies in `C_A(<0)`.
Catalogue: rt-def-subcategory-c-truncation-functors-o. -/
theorem isBoundedBy_obj_neg_one : IsBoundedBy (0 : ℤ) (obj (-1)) := by
  intro μ hμ
  by_cases h : μ = -1
  · subst h; norm_num
  · exact absurd (by rw [obj_grading, if_neg h]) hμ

/-- `A^1` does not lie in `C_A(<0)`.
Catalogue: rt-def-subcategory-c-truncation-functors-o. -/
theorem not_isBoundedBy_obj_one : ¬ IsBoundedBy (0 : ℤ) (obj 1) := fun h =>
  absurd (h 1 ((Submodule.ne_bot_iff _).2 ⟨(1 : ℚ), by rw [obj_grading, if_pos rfl]; exact
    Submodule.mem_top, fun h0 => (one_ne_zero : (1 : ℚ) ≠ 0) h0⟩)) (by norm_num)

/-- `O^0 A^0 = 0`: `Γ^0` does not touch a module of `C_A(<0)`.
Catalogue: rt-def-subcategory-c-truncation-functors-o. -/
theorem truncationKernel_obj_zero : truncationKernel (0 : ℤ) (obj 0) = ⊥ := by
  refine Submodule.span_eq_bot.2 fun x hx => ?_
  obtain ⟨μ, hμ, hx⟩ := Set.mem_iUnion₂.1 hx
  have hμ0 : μ ≠ 0 := fun h => hμ (h ▸ le_refl _)
  have hx' : x ∈ (obj 0).grading μ := hx
  rwa [obj_grading, if_neg hμ0, Submodule.mem_bot] at hx'

/-- `O'_0 A^1 = A^1`.
Catalogue: rt-def-analogous-truncation-category-c-functor-c. -/
theorem borelTruncationKernel_obj_one : borelTruncationKernel (0 : ℤ) (obj 1) = ⊤ :=
  eq_top_iff.2 (le_iSup₂_of_le (1 : ℤ) (by norm_num) (by rw [obj_grading, if_pos rfl]))

/-- `O'_0 A^0 = 0`.
Catalogue: rt-def-analogous-truncation-category-c-functor-c. -/
theorem borelTruncationKernel_obj_zero : borelTruncationKernel (0 : ℤ) (obj 0) = ⊥ :=
  iSup₂_eq_bot.2 fun μ hμ => by
    rw [obj_grading, if_neg (by rintro rfl; exact hμ le_rfl)]

/-- `U = ℚ` is spanned by its graded pieces. -/
theorem iSup_grading : ⨆ ν, grading ν = ⊤ :=
  eq_top_iff.2 (le_iSup_of_le 0 (by rw [grading, if_pos rfl]))

/-- `U = ℚ` lives in degree `0 ≥ 0`, as for `C'_A`. -/
theorem grading_nonneg : ∀ ν, grading ν ≠ ⊥ → 0 ≤ ν := fun ν hν => by
  by_cases h : ν = 0
  · exact h.ge
  · exact absurd (if_neg h) hν

/-- `Γ^0 A^0 ≠ 0`: its weight-`0` space, the image of `A`, is nonzero.
Catalogue: rt-def-subcategory-c-truncation-functors-o. -/
theorem truncation_obj_zero_grading_ne_bot :
    (truncation iSup_grading (0 : ℤ) (obj 0)).grading 0 ≠ ⊥ := fun h => by
  change Submodule.map _ ((obj 0).grading 0) = ⊥ at h
  have h0 := (Submodule.eq_bot_iff _).1 h _ (Submodule.mem_map_of_mem
    (show (1 : ℚ) ∈ (obj 0).grading 0 by rw [obj_grading, if_pos rfl]; trivial))
  have h1 : (show (obj 0).carrier from (1 : ℚ)) ∈ truncationKernel (0 : ℤ) (obj 0) :=
    (Submodule.Quotient.mk_eq_zero _).1 h0
  rw [truncationKernel_obj_zero, Submodule.mem_bot] at h1
  exact (one_ne_zero : (1 : ℚ) ≠ 0) h1

/-- `Γ'^0 A^1 = 0` (weight `1 ≰ 0`).
Catalogue: rt-def-analogous-truncation-category-c-functor-c. -/
theorem isZero_borelTruncation_obj_one :
    IsZero (borelTruncation iSup_grading grading_nonneg (0 : ℤ) (obj 1)) :=
  isZero_borelTruncation _ _ _ _ fun μ hμ => by
    rw [obj_grading, if_neg (by rintro rfl; norm_num at hμ)]

/-- `Γ'^0 A^0 ≠ 0`: its weight-`0` space, the image of `A`, is nonzero.
Catalogue: rt-def-analogous-truncation-category-c-functor-c. -/
theorem borelTruncation_obj_zero_grading_ne_bot :
    (borelTruncation iSup_grading grading_nonneg (0 : ℤ) (obj 0)).grading 0 ≠ ⊥ := fun h => by
  change Submodule.map _ ((obj 0).grading 0) = ⊥ at h
  have h0 := (Submodule.eq_bot_iff _).1 h _ (Submodule.mem_map_of_mem
    (show (1 : ℚ) ∈ (obj 0).grading 0 by rw [obj_grading, if_pos rfl]; trivial))
  have h1 : (show (obj 0).carrier from (1 : ℚ)) ∈ borelTruncationKernel (0 : ℤ) (obj 0) :=
    (Submodule.Quotient.mk_eq_zero _).1 h0
  rw [borelTruncationKernel_obj_zero, Submodule.mem_bot] at h1
  exact (one_ne_zero : (1 : ℚ) ≠ 0) h1

/-- `A^0[1]` is concentrated in weight `1` (as `Z_A(μ)[λ] ≅ Z_{A[λ]}(μ + λ)`).
Catalogue: rt-con-weight-twist-functor-m-m-twisted-algebra. -/
theorem weightTwist_obj_grading :
    (weightTwist (fun _ _ _ => rfl) 1 (obj 0)).grading 1 = ⊤ ∧
      (weightTwist (fun _ _ _ => rfl) 1 (obj 0)).grading 0 = ⊥ :=
  ⟨by show (obj 0).grading (1 - 1) = ⊤; rw [obj_grading, if_pos (by norm_num)],
    by show (obj 0).grading (0 - 1) = ⊥; rw [obj_grading, if_neg (by norm_num)]⟩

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
See more: Andersen–Jantzen–Soergel, Astérisque 220, §2.12, p. 26.
Catalogue: rt-def-z-filtration-module-c. -/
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

/-- `zFiltrationPair` has length `2` (not the one-step filtration of `nonempty_single`).
Catalogue: rt-def-z-filtration-module-c. -/
theorem zFiltrationPair_length : zFiltrationPair.length = 2 := rfl

end RankZero

namespace RankOne

/-- The weight spaces of `M = ℚ²`: `M_1 = ℚ × 0`, `M_0 = 0 × ℚ`, all others `0`. -/
def wt (μ : ℤ) : Submodule ℚ (ℚ × ℚ) :=
  if μ = 1 then (⊤ : Submodule ℚ ℚ).prod ⊥ else if μ = 0 then (⊥ : Submodule ℚ ℚ).prod ⊤ else ⊥

/-- `U_d`, the endomorphisms of `ℚ²` moving each `M_μ` into `M_{μ+d}`. -/
def deg (d : ℤ) : Submodule ℚ (Module.End ℚ (ℚ × ℚ)) where
  carrier := {f | ∀ μ, ∀ m ∈ wt μ, f m ∈ wt (μ + d)}
  add_mem' hf hg μ m hm := by rw [LinearMap.add_apply]; exact add_mem (hf μ m hm) (hg μ m hm)
  zero_mem' _ _ _ := zero_mem _
  smul_mem' c f hf μ m hm := by rw [LinearMap.smul_apply]; exact Submodule.smul_mem _ c (hf μ m hm)

/-- `wt μ ≤ ℚ × 0` for `μ ≠ 0`. -/
theorem wt_le_fst {μ : ℤ} (hμ : μ ≠ 0) : wt μ ≤ (⊤ : Submodule ℚ ℚ).prod ⊥ := by
  unfold wt
  split_ifs <;> first | exact le_rfl | exact bot_le

/-- `wt μ ≤ 0 × ℚ` for `μ ≠ 1`. -/
theorem wt_le_snd {μ : ℤ} (hμ : μ ≠ 1) : wt μ ≤ (⊥ : Submodule ℚ ℚ).prod ⊤ := by
  unfold wt
  split_ifs <;> first | exact le_rfl | exact bot_le | (exfalso; omega)

/-- `ℚ × 0` and `0 × ℚ` meet in `0`. -/
theorem disjoint_fst_snd :
    Disjoint ((⊤ : Submodule ℚ ℚ).prod (⊥ : Submodule ℚ ℚ))
      ((⊥ : Submodule ℚ ℚ).prod (⊤ : Submodule ℚ ℚ)) :=
  Submodule.disjoint_def.2 fun _ h1 h2 => Prod.ext
    ((Submodule.mem_bot ℚ).1 (Submodule.mem_prod.1 h2).1)
    ((Submodule.mem_bot ℚ).1 (Submodule.mem_prod.1 h1).2)

/-- `M = ℚ²` in `C_A` of rank one (`A = U⁰ = ℚ`, `U = End(ℚ²)`, `X = ℤ`), with weights
`1` and `0`; `U` contains the lowering operator `F : (a, b) ↦ (0, a)` of degree `-1`. -/
abbrev obj : WeightModuleCat.{0} deg (Algebra.ofId ℚ (Module.End ℚ (ℚ × ℚ)))
    (fun _ : ℤ => AlgHom.id ℚ ℚ) (AlgHom.id ℚ ℚ) where
  carrier := ℚ × ℚ
  algebraMap_smul c m := by simp
  grading := wt
  iSupIndep_grading μ := by
    by_cases h1 : μ = 1
    · subst h1
      exact Disjoint.mono (by rw [wt, if_pos rfl])
        (iSup₂_le fun ν hν => wt_le_snd hν) disjoint_fst_snd
    · by_cases h0 : μ = 0
      · subst h0
        exact Disjoint.mono (by rw [wt, if_neg (by norm_num), if_pos rfl])
          (iSup₂_le fun ν hν => wt_le_fst hν) disjoint_fst_snd.symm
      · rw [wt, if_neg h1, if_neg h0]
        exact disjoint_bot_left
  iSup_grading_eq_top := by
    refine eq_top_iff.2 fun x _ => ?_
    have hx : x = (x.1, 0) + (0, x.2) := Prod.ext (add_zero _).symm (zero_add _).symm
    rw [hx]
    refine add_mem (Submodule.mem_iSup_of_mem 1 ?_) (Submodule.mem_iSup_of_mem 0 ?_)
    · rw [wt, if_pos rfl]; exact Submodule.mem_prod.2 ⟨trivial, rfl⟩
    · rw [wt, if_neg (by norm_num), if_pos rfl]; exact Submodule.mem_prod.2 ⟨rfl, trivial⟩
  smul_mem μ ν u hu m hm := hu μ m hm
  weight_smul μ m hm s := by simp

/-- The lowering operator `F : (a, b) ↦ (0, a)`, an element of `U`. -/
def lower : Module.End ℚ (ℚ × ℚ) := LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ

/-- In rank one, `O^0 M` (a `U`-span) is strictly larger than `O'_0 M` (the plain sum of the
`M_μ`, `μ ≰ 0`, here `M_1`): `F (1, 0) = (0, 1)` lies in `O^0 M` but not in `M_1`.
Catalogue: rt-def-subcategory-c-truncation-functors-o. -/
theorem borelTruncationKernel_ssubset_truncationKernel :
    (borelTruncationKernel (0 : ℤ) obj : Set (ℚ × ℚ)) ⊂ truncationKernel (0 : ℤ) obj := by
  have hsub : (borelTruncationKernel (0 : ℤ) obj : Set (ℚ × ℚ)) ⊆ truncationKernel (0 : ℤ) obj :=
    fun x hx => Submodule.iSup_induction _ (motive := (· ∈ truncationKernel (0 : ℤ) obj))
      (SetLike.mem_coe.1 hx) (fun μ x hx => Submodule.iSup_induction _
        (motive := (· ∈ truncationKernel (0 : ℤ) obj)) hx
        (fun h x hx => Submodule.subset_span (Set.mem_iUnion₂.2 ⟨μ, h, hx⟩))
        (zero_mem _) (fun _ _ => add_mem)) (zero_mem _) (fun _ _ => add_mem)
  refine (Set.ssubset_iff_of_subset hsub).2 ⟨((0 : ℚ), (1 : ℚ)), ?_, fun h => ?_⟩
  · have h10 : ((1 : ℚ), (0 : ℚ)) ∈ truncationKernel (0 : ℤ) obj :=
      Submodule.subset_span (Set.mem_iUnion₂.2 ⟨1, by norm_num, by
        show _ ∈ wt 1
        rw [wt, if_pos rfl]; exact Submodule.mem_prod.2 ⟨trivial, rfl⟩⟩)
    exact Submodule.smul_mem (truncationKernel (0 : ℤ) obj) lower h10
  · have hle : borelTruncationKernel (0 : ℤ) obj ≤ (⊤ : Submodule ℚ ℚ).prod ⊥ :=
      iSup₂_le fun μ hμ => wt_le_fst fun h0 => hμ (h0 ▸ le_rfl)
    exact one_ne_zero ((Submodule.mem_bot ℚ).1 (Submodule.mem_prod.1 (hle h)).2)

/-- The projection `(a, b) ↦ (a, 0)` onto `M_1`. -/
def proj1 : Module.End ℚ (ℚ × ℚ) := LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ

/-- The projection `(a, b) ↦ (0, b)` onto `M_0`. -/
def proj0 : Module.End ℚ (ℚ × ℚ) := LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ

/-- `proj1` lands in `M_1`. -/
theorem proj1_mem (x : ℚ × ℚ) : proj1 x ∈ wt 1 := by
  rw [wt, if_pos rfl]; exact Submodule.mem_prod.2 ⟨trivial, rfl⟩

/-- `proj0` lands in `M_0`. -/
theorem proj0_mem (x : ℚ × ℚ) : proj0 x ∈ wt 0 := by
  rw [wt, if_neg (by norm_num), if_pos rfl]; exact Submodule.mem_prod.2 ⟨rfl, trivial⟩

/-- `proj1` kills `M_μ` for `μ ≠ 1`. -/
theorem proj1_eq_zero : ∀ μ, μ ≠ 1 → ∀ m ∈ wt μ, proj1 m = 0 := fun μ hμ m hm => by
  have h := (Submodule.mem_bot ℚ).1 (Submodule.mem_prod.1 (wt_le_snd hμ hm)).1
  ext <;> simp only [proj1, LinearMap.coe_comp, LinearMap.coe_inl, LinearMap.coe_fst,
    Function.comp_apply, h, Prod.fst_zero, Prod.snd_zero]

/-- `proj0` kills `M_μ` for `μ ≠ 0`. -/
theorem proj0_eq_zero : ∀ μ, μ ≠ 0 → ∀ m ∈ wt μ, proj0 m = 0 := fun μ hμ m hm => by
  have h := (Submodule.mem_bot ℚ).1 (Submodule.mem_prod.1 (wt_le_fst hμ hm)).2
  ext <;> simp only [proj0, LinearMap.coe_comp, LinearMap.coe_inr, LinearMap.coe_snd,
    Function.comp_apply, h, Prod.fst_zero, Prod.snd_zero]

/-- `proj1 + proj0 = 1`. -/
theorem proj1_add_proj0 : proj1 + proj0 = LinearMap.id :=
  LinearMap.ext fun x => by
    ext <;> simp only [proj1, proj0, LinearMap.add_apply, LinearMap.coe_comp, LinearMap.coe_inl,
      LinearMap.coe_fst, Function.comp_apply, LinearMap.coe_inr, LinearMap.coe_snd,
      Prod.mk_add_mk, add_zero, zero_add, LinearMap.id_coe, id_eq]

/-- `pa ∘ f ∘ pb ∈ U_{a-b}` when `pa` lands in `M_a` and `pb` kills `M_μ`, `μ ≠ b`. -/
theorem comp_mem_deg {a b : ℤ} (pa pb f : Module.End ℚ (ℚ × ℚ)) (ha : ∀ x, pa x ∈ wt a)
    (hb : ∀ μ, μ ≠ b → ∀ m ∈ wt μ, pb m = 0) : pa ∘ₗ f ∘ₗ pb ∈ deg (a - b) := by
  intro μ m hm
  by_cases h : μ = b
  · subst h
    rw [show μ + (a - μ) = a by ring]
    exact ha _
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hb μ h m hm, map_zero, map_zero]
    exact zero_mem _

/-- `f = proj1 f proj1 + proj1 f proj0 + proj0 f proj1 + proj0 f proj0`. -/
theorem eq_sum_proj (f : Module.End ℚ (ℚ × ℚ)) :
    f = (proj1 ∘ₗ f ∘ₗ proj1 + proj1 ∘ₗ f ∘ₗ proj0) +
      (proj0 ∘ₗ f ∘ₗ proj1 + proj0 ∘ₗ f ∘ₗ proj0) := by
  conv_lhs => rw [← LinearMap.id_comp f, ← LinearMap.comp_id f, ← proj1_add_proj0]
  rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add, LinearMap.comp_add]

/-- `U = End(ℚ²)` is spanned by its graded pieces (degrees `1`, `0`, `-1`). -/
theorem iSup_deg : ⨆ d, deg d = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  rw [eq_sum_proj f]
  refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_)
  · exact Submodule.mem_iSup_of_mem _ (comp_mem_deg _ _ f proj1_mem proj1_eq_zero)
  · exact Submodule.mem_iSup_of_mem _ (comp_mem_deg _ _ f proj1_mem proj0_eq_zero)
  · exact Submodule.mem_iSup_of_mem _ (comp_mem_deg _ _ f proj0_mem proj1_eq_zero)
  · exact Submodule.mem_iSup_of_mem _ (comp_mem_deg _ _ f proj0_mem proj0_eq_zero)

/-- In rank one (`M = ℚ²`, weights `1` and `0`, `U = End(ℚ²)` with the lowering operator `F`),
`Γ^0 M = 0` although `M_0 ≠ 0`: `O^0 M`, the `U`-span of `M_1`, contains `F (1, 0) = (0, 1)`
and is all of `M`, so the lowered vector of weight `0 ≤ 0` is killed too.
Catalogue: rt-def-subcategory-c-truncation-functors-o. -/
theorem isZero_truncation_obj : IsZero (truncation iSup_deg (0 : ℤ) obj) := by
  have h10 : ((1 : ℚ), (0 : ℚ)) ∈ truncationKernel (0 : ℤ) obj :=
    Submodule.subset_span (Set.mem_iUnion₂.2 ⟨1, by norm_num, proj1_mem (1, 0)⟩)
  have htop : truncationKernel (0 : ℤ) obj = ⊤ := eq_top_iff.2 fun x _ => by
    have := Submodule.smul_mem (truncationKernel (0 : ℤ) obj)
      ((LinearMap.fst ℚ ℚ ℚ).smulRight x) h10
    simpa only [Module.End.smul_def, LinearMap.coe_smulRight, LinearMap.fst_apply, one_smul]
      using this
  have : Subsingleton (truncation iSup_deg (0 : ℤ) obj).carrier :=
    ⟨fun a b => Submodule.Quotient.induction_on _ a fun x =>
      Submodule.Quotient.induction_on _ b fun y => (Submodule.Quotient.eq _).2
        (htop ▸ Submodule.mem_top : x - y ∈ truncationKernel (0 : ℤ) obj)⟩
  exact isZero_of_subsingleton_carrier _

end RankOne

namespace RankOneBorel

open RankOne

/-- `U = U⁰U⁺`, the upper-triangular endomorphisms of `ℚ²` (those keeping `M_1`). -/
def borel : Subalgebra ℚ (Module.End ℚ (ℚ × ℚ)) where
  carrier := {f | ∀ m ∈ wt 1, f m ∈ wt 1}
  mul_mem' hf hg m hm := hf _ (hg m hm)
  add_mem' hf hg m hm := add_mem (hf m hm) (hg m hm)
  algebraMap_mem' c m hm := by
    rw [Module.algebraMap_end_apply]; exact Submodule.smul_mem _ c hm

/-- `U_d`: `0` for `d < 0`, otherwise the elements of `U` of degree `d`. -/
def degB (d : ℤ) : Submodule ℚ borel :=
  if d < 0 then ⊥ else (deg d).comap borel.val.toLinearMap

/-- `U_d ≠ 0` only for `d ≥ 0`. -/
theorem degB_nonneg : ∀ d, degB d ≠ ⊥ → 0 ≤ d := fun d hd => by
  by_contra h
  exact hd (if_pos (not_le.1 h))

/-- An element of `U` of degree `d ≥ 0` lies in `U_d`. -/
theorem mem_degB {d : ℤ} (hd : 0 ≤ d) {f : borel} (hf : (f : Module.End ℚ (ℚ × ℚ)) ∈ deg d) :
    f ∈ degB d := by
  rw [degB, if_neg (not_lt.2 hd)]; exact hf

/-- `U` is spanned by `U_0` and `U_1`. -/
theorem iSup_degB : ⨆ d, degB d = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  have h01 : proj0 ∘ₗ (f : Module.End ℚ (ℚ × ℚ)) ∘ₗ proj1 = 0 := LinearMap.ext fun x =>
    proj0_eq_zero 1 one_ne_zero _ (f.2 _ (proj1_mem x))
  have hb : ∀ g : Module.End ℚ (ℚ × ℚ), proj1 ∘ₗ g ∘ₗ proj1 ∈ borel := fun g m _ => proj1_mem _
  have hc : ∀ pa g : Module.End ℚ (ℚ × ℚ), pa ∘ₗ g ∘ₗ proj0 ∈ borel := fun pa g m hm => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, proj0_eq_zero 1 one_ne_zero m hm, map_zero,
      map_zero]
    exact zero_mem _
  have hf : f = ⟨_, hb f⟩ + ⟨_, hc proj1 f⟩ + ⟨_, hc proj0 f⟩ := by
    refine Subtype.ext ?_
    change (f : Module.End ℚ (ℚ × ℚ)) = _ + _ + _
    conv_lhs => rw [eq_sum_proj (f : Module.End ℚ (ℚ × ℚ)), h01, zero_add]
  rw [hf]
  refine add_mem (add_mem (Submodule.mem_iSup_of_mem 0 (mem_degB le_rfl ?_))
    (Submodule.mem_iSup_of_mem 1 (mem_degB zero_le_one ?_)))
    (Submodule.mem_iSup_of_mem 0 (mem_degB le_rfl ?_))
  · exact comp_mem_deg (a := 1) (b := 1) proj1 proj1 f proj1_mem proj1_eq_zero
  · exact comp_mem_deg (a := 1) (b := 0) proj1 proj0 f proj1_mem proj0_eq_zero
  · exact comp_mem_deg (a := 0) (b := 0) proj0 proj0 f proj0_mem proj0_eq_zero

/-- The raising operator `E : (a, b) ↦ (b, 0)`, an element of `U`. -/
def raise : borel :=
  ⟨LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ, fun m _ => proj1_mem (m.2, 0)⟩

/-- `E ∈ U_1` and `E ≠ 0`. -/
theorem raise_mem_degB : raise ∈ degB 1 ∧ raise ≠ 0 := by
  refine ⟨mem_degB zero_le_one fun μ m hm => ?_, fun h => ?_⟩
  · by_cases h0 : μ = 0
    · subst h0; exact proj1_mem (m.2, 0)
    · have h2 := (Submodule.mem_bot ℚ).1 (Submodule.mem_prod.1 (wt_le_fst h0 hm)).2
      have : (raise : Module.End ℚ (ℚ × ℚ)) m = 0 := by
        simp only [raise, LinearMap.coe_comp, LinearMap.coe_inl, LinearMap.coe_snd,
          Function.comp_apply, h2, Prod.mk_eq_zero, and_self]
      rw [this]; exact zero_mem _
  · have := congrArg (fun g : borel => ((g : Module.End ℚ (ℚ × ℚ)) (0, 1)).1) h
    simp only [raise, LinearMap.coe_comp, LinearMap.coe_inl, LinearMap.coe_snd,
      Function.comp_apply, ZeroMemClass.coe_zero, LinearMap.zero_apply, Prod.fst_zero,
      one_ne_zero] at this

/-- `M = ℚ²` in `C'_A` of rank one (`A = U⁰ = ℚ`, `U` = `borel`, containing `E`), with
weights `1` and `0`. -/
abbrev obj : WeightModuleCat.{0} (k := ℚ) (B := borel) degB (Algebra.ofId ℚ borel)
    (fun _ : ℤ => AlgHom.id ℚ ℚ) (AlgHom.id ℚ ℚ) where
  carrier := ℚ × ℚ
  algebraMap_smul c m := by
    simp only [_root_.algebraMap_smul, Algebra.algebraMap_self, eq_ratCast, Rat.cast_eq_id, id_eq]
  grading := wt
  iSupIndep_grading := RankOne.obj.iSupIndep_grading
  iSup_grading_eq_top := RankOne.obj.iSup_grading_eq_top
  smul_mem μ ν u hu m hm := by
    rw [degB] at hu
    split_ifs at hu with h
    · rw [(Submodule.mem_bot ℚ).1 hu, zero_smul]; exact zero_mem _
    · exact hu μ m hm
  weight_smul μ m hm s := by
    simp only [Algebra.ofId_apply, _root_.algebraMap_smul, eq_ratCast, Rat.cast_eq_id, id_eq]

/-- In rank one for `C'_A` (`M = ℚ²`, weights `1` and `0`, `U` upper-triangular with the raising
operator `E : M_0 → M_1`), `Γ'^0 M ≅ M_0`: its weight-`0` space, the image of `(0, 1)`, is
nonzero, and its weight-`1` space is `0`.
Catalogue: rt-def-analogous-truncation-category-c-functor-c. -/
theorem borelTruncation_obj :
    (borelTruncation iSup_degB degB_nonneg (0 : ℤ) obj).grading 0 ≠ ⊥ ∧
      (borelTruncation iSup_degB degB_nonneg (0 : ℤ) obj).grading 1 = ⊥ := by
  refine ⟨fun h => ?_, ?_⟩
  · change Submodule.map _ (wt 0) = ⊥ at h
    have h0 := (Submodule.eq_bot_iff _).1 h _ (Submodule.mem_map_of_mem (proj0_mem (0, 1)))
    have h1 := (Submodule.Quotient.mk_eq_zero _).1 h0
    have hle : borelTruncationKernel (0 : ℤ) obj ≤ (⊤ : Submodule ℚ ℚ).prod ⊥ :=
      iSup₂_le fun μ hμ => wt_le_fst fun h0 => hμ (h0 ▸ le_rfl)
    have := (Submodule.mem_prod.1 (hle h1)).2
    simp only [proj0, LinearMap.coe_comp, LinearMap.coe_inr, LinearMap.coe_snd,
      Function.comp_apply, Submodule.mem_bot, one_ne_zero] at this
  · refine eq_bot_iff.2 (Submodule.map_le_iff_le_comap.2 fun m hm => ?_)
    exact (Submodule.mem_bot ℚ).2 ((Submodule.Quotient.mk_eq_zero _).2
      ((le_iSup₂_of_le (1 : ℤ) (by norm_num) le_rfl :
        wt 1 ≤ borelTruncationKernel (0 : ℤ) obj) hm))

end RankOneBorel

end WeightModuleCat

namespace LinearMap

variable {A M N : Type*} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- `Z_A(μ)^0 = Z_A(μ)`.
Catalogue: rt-con-jantzen-filtration. -/
theorem jantzenFiltration_zero (φ : M →ₗ[A] N) (x : A) : φ.jantzenFiltration x 0 = ⊤ := by
  simp [LinearMap.jantzenFiltration]

/-- The filtration decreases.
Catalogue: rt-con-jantzen-filtration. -/
theorem jantzenFiltration_succ_le (φ : M →ₗ[A] N) (x : A) (j : ℕ) :
    φ.jantzenFiltration x (j + 1) ≤ φ.jantzenFiltration x j :=
  Submodule.comap_mono (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ j)))

/-- For `φ = id` on `A = ℤ`, `x = 2`: `1 ∉ Z^1`.
Catalogue: rt-con-jantzen-filtration. -/
theorem jantzenFiltration_id_ne_top : (LinearMap.id : ℤ →ₗ[ℤ] ℤ).jantzenFiltration 2 1 ≠ ⊤ := by
  intro h
  have h1 : (1 : ℤ) ∈ (LinearMap.id : ℤ →ₗ[ℤ] ℤ).jantzenFiltration 2 1 := h ▸ Submodule.mem_top
  rw [LinearMap.jantzenFiltration, Submodule.comap_id, pow_one, Ideal.smul_eq_mul, Ideal.mul_top,
    Ideal.mem_span_singleton] at h1
  norm_num at h1

/-- For `φ = 2·id` on `A = ℤ`, `x = 2`: `Z^1` is everything.
Catalogue: rt-con-jantzen-filtration. -/
theorem jantzenFiltration_two_smul :
    ((2 : ℤ) • LinearMap.id : ℤ →ₗ[ℤ] ℤ).jantzenFiltration 2 1 = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  rw [LinearMap.jantzenFiltration, Submodule.mem_comap, pow_one, Ideal.smul_eq_mul, Ideal.mul_top,
    Ideal.mem_span_singleton]
  simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  exact dvd_mul_right 2 v

/-- `Z_F(μ)^0 = Z_F(μ)`.
Catalogue: rt-con-jantzen-filtration. -/
theorem jantzenFiltrationMod_zero (φ : M →ₗ[A] N) (x : A) : φ.jantzenFiltrationMod x 0 = ⊤ := by
  simp [LinearMap.jantzenFiltrationMod, LinearMap.jantzenFiltration]

/-- For `φ` an isomorphism (`id` on `ℤ`, `x = 2`), `Z_F^1 = 0`.
Catalogue: rt-con-jantzen-filtration. -/
theorem jantzenFiltrationMod_id_one : (LinearMap.id : ℤ →ₗ[ℤ] ℤ).jantzenFiltrationMod 2 1 = ⊥ := by
  rw [LinearMap.jantzenFiltrationMod, LinearMap.jantzenFiltration, Submodule.comap_id, pow_one]
  exact Submodule.mkQ_map_self _

end LinearMap

namespace CoxeterSystem

variable {ι W : Type*} [Group W] {Mx : CoxeterMatrix ι} (cs : CoxeterSystem Mx W)

/-- Along a word of length `r`, constant maps `g` compose to `g^r`.
Catalogue: rt-con-composite-homomorphism-z-z-along-reduced-decomposition. -/
theorem wordComposite_const (Y : ModuleCat.{0} ℚ) (g : Y ⟶ Y) (x : W) (ω : List ι) :
    cs.wordComposite (fun _ => Y) (fun _ _ => g) x ω = (show End Y from g) ^ ω.length := by
  induction ω generalizing x with
  | nil =>
    simp only [CoxeterSystem.wordComposite, eqToHom_refl, List.length_nil, pow_zero]; rfl
  | cons i ω ih =>
    simp only [CoxeterSystem.wordComposite, ih, eqToHom_refl, Category.comp_id, List.length_cons,
      pow_succ, End.mul_def]

/-- `φ_1` is applied first: along `[i, i']` the composite is `g i ≫ g i'`.
Catalogue: rt-con-composite-homomorphism-z-z-along-reduced-decomposition. -/
theorem wordComposite_pair {C : Type*} [Category C] (Y : C) (g : ι → (Y ⟶ Y)) (x : W)
    (i i' : ι) : cs.wordComposite (fun _ => Y) (fun _ s => g s) x [i, i'] = g i ≫ g i' := by
  simp [CoxeterSystem.wordComposite]

/-- With constant maps `g` and `e = id`, `φ = g^N`, `N` the length of the word.
Catalogue: rt-con-chain-maps-i-their-composition-built-reduced-decomposition-w. -/
theorem longestWordComposite_const (Y : ModuleCat.{0} ℚ) (g : Y ⟶ Y) (ω : List ι) :
    cs.longestWordComposite (fun _ => Y) (fun _ _ => g) ω (Iso.refl Y) =
      (show End Y from g) ^ ω.length := by
  simp only [CoxeterSystem.longestWordComposite, eqToHom_refl, Iso.refl_hom, Category.comp_id]
  exact cs.wordComposite_const Y g 1 ω

/-- The identification `e` comes last, whatever it is: with constant maps `g` and any
`e : Y ≅ Z` (e.g. `2 • 𝟙`), `φ = g^N ≫ e.hom`; for the empty word, `φ = e.hom`.
Catalogue: rt-con-chain-maps-i-their-composition-built-reduced-decomposition-w. -/
theorem longestWordComposite_const_iso (Y Z : ModuleCat.{0} ℚ) (g : Y ⟶ Y) (ω : List ι)
    (e : Y ≅ Z) : cs.longestWordComposite (fun _ => Y) (fun _ _ => g) ω e =
      ((show End Y from g) ^ ω.length) ≫ e.hom := by
  simp only [CoxeterSystem.longestWordComposite, eqToHom_refl, Category.id_comp]
  rw [cs.wordComposite_const Y g 1 ω]
