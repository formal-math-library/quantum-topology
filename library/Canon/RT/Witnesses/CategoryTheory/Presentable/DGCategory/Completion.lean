import Canon.CategoryTheory.Presentable.DGCategory.Completion
import Canon.CategoryTheory.Presentable.DGCategory.Completion.Sanity
import Mathlib.LinearAlgebra.Prod

noncomputable section

open CategoryTheory DGCategory

namespace RT.Witnesses.CategoryTheory.Presentable.DGCategory.Completion

/-- An object of `Vect ⊗ Λ[ε]`, a `ℚ`-vector space. -/
structure DualVect where
  /-- The underlying vector space. -/
  V : Type
  [addCommGroup : AddCommGroup V]
  [module : Module ℚ V]

attribute [instance] DualVect.addCommGroup DualVect.module

/-- Morphisms `f₀ + εf₁`, as pairs `(f₀, f₁)`. -/
abbrev DualHom (A B : DualVect) := (A.V →ₗ[ℚ] B.V) × (A.V →ₗ[ℚ] B.V)

/-- `Vect ⊗ Λ[ε]` as a category, composition diagrammatic. -/
instance : Category.{0} DualVect where
  Hom A B := DualHom A B
  id A := (LinearMap.id, 0)
  comp f g := (g.1 ∘ₗ f.1, g.1 ∘ₗ f.2 + g.2 ∘ₗ f.1)
  id_comp f := Prod.ext (LinearMap.comp_id _) (by simp)
  comp_id f := Prod.ext (LinearMap.id_comp _) (by simp)
  assoc f g h := Prod.ext (LinearMap.comp_assoc _ _ _).symm
    (by simp only [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_assoc]; abel)

theorem comp_def {A B E : DualVect} (f : A ⟶ B) (g : B ⟶ E) :
    f ≫ g = ((g.1 ∘ₗ f.1, g.1 ∘ₗ f.2 + g.2 ∘ₗ f.1) : DualHom A E) := rfl

/-- The additive structure of `Vect ⊗ Λ[ε]`. -/
instance : Preadditive DualVect where
  homGroup A B := inferInstanceAs (AddCommGroup (DualHom A B))
  add_comp _ _ _ f f' g := Prod.ext (LinearMap.comp_add _ _ _)
    (by change g.1 ∘ₗ (f.2 + f'.2) + g.2 ∘ₗ (f.1 + f'.1) = _
        simp only [LinearMap.comp_add]; change _ = (_ + _) + (_ + _); abel)
  comp_add _ _ _ f g g' := Prod.ext (LinearMap.add_comp _ _ _)
    (by change (g.1 + g'.1) ∘ₗ f.2 + (g.2 + g'.2) ∘ₗ f.1 = _
        simp only [LinearMap.add_comp]; change _ = (_ + _) + (_ + _); abel)

/-- The `ℚ`-linear structure of `Vect ⊗ Λ[ε]`. -/
instance : Linear ℚ DualVect where
  homModule A B := inferInstanceAs (Module ℚ (DualHom A B))
  smul_comp _ _ _ r f g := Prod.ext (LinearMap.comp_smul _ _ _)
    (by change g.1 ∘ₗ (r • f.2) + g.2 ∘ₗ (r • f.1) = r • (_ + _)
        simp only [LinearMap.comp_smul, smul_add])
  comp_smul _ _ _ f r g := Prod.ext (LinearMap.smul_comp _ _ _)
    (by change (r • g.1) ∘ₗ f.2 + (r • g.2) ∘ₗ f.1 = r • (_ + _)
        simp only [LinearMap.smul_comp, smul_add])

section HomLemmas

variable {A B E : DualVect}

@[simp] theorem comp_fst (f : A ⟶ B) (g : B ⟶ E) : (f ≫ g).1 = g.1 ∘ₗ f.1 := rfl
@[simp] theorem comp_snd (f : A ⟶ B) (g : B ⟶ E) :
    (f ≫ g).2 = g.1 ∘ₗ f.2 + g.2 ∘ₗ f.1 := rfl
@[simp] theorem id_fst : (𝟙 A : A ⟶ A).1 = LinearMap.id := rfl
@[simp] theorem id_snd : (𝟙 A : A ⟶ A).2 = 0 := rfl
@[simp] theorem zero_fst : (0 : A ⟶ B).1 = 0 := rfl
@[simp] theorem zero_snd : (0 : A ⟶ B).2 = 0 := rfl
@[simp] theorem add_fst (f g : A ⟶ B) : (f + g).1 = f.1 + g.1 := rfl
@[simp] theorem add_snd (f g : A ⟶ B) : (f + g).2 = f.2 + g.2 := rfl

theorem hom_ext {f g : A ⟶ B} (h₁ : f.1 = g.1) (h₂ : f.2 = g.2) : f = g := Prod.ext h₁ h₂

end HomLemmas

/-- Two complementary submodules at two distinct indices form an internal direct sum. -/
theorem isInternal_ite_pair {M : Type*} [AddCommGroup M] [Module ℚ M] {a b : ℕ} (hab : a ≠ b)
    {P Q : Submodule ℚ M} (h : IsCompl P Q) :
    DirectSum.IsInternal (fun x : ℕ => if x = a then P else if x = b then Q else ⊥) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_def.2 fun i => ?_, eq_top_iff.2 ?_⟩
  · by_cases ha : i = a
    · subst ha
      rw [if_pos rfl]
      refine h.disjoint.mono_right (iSup₂_le fun j hj => ?_)
      rw [if_neg hj]; split_ifs <;> simp
    · by_cases hb : i = b
      · subst hb
        rw [if_neg ha, if_pos rfl]
        refine h.disjoint.symm.mono_right (iSup₂_le fun j hj => ?_)
        rw [if_neg hj]; split_ifs <;> simp
      · rw [if_neg ha, if_neg hb]; exact disjoint_bot_left
  · rw [← h.sup_eq_top]
    exact sup_le (le_iSup_of_le a (by rw [if_pos rfl]))
      (le_iSup_of_le b (by rw [if_neg hab.symm, if_pos rfl]))

/-- The graded pieces: `f₀` in degree `0`, `εf₁` in degree `1`, nothing above. -/
def dualDeg (A B : DualVect) (i : ℕ) : Submodule ℚ (A ⟶ B) :=
  if i = 0 then LinearMap.range (LinearMap.inl ℚ (A.V →ₗ[ℚ] B.V) (A.V →ₗ[ℚ] B.V))
  else if i = 1 then LinearMap.range (LinearMap.inr ℚ (A.V →ₗ[ℚ] B.V) (A.V →ₗ[ℚ] B.V)) else ⊥

theorem mem_dualDeg_zero {A B : DualVect} {f : A ⟶ B} : f ∈ dualDeg A B 0 ↔ f.2 = 0 := by
  simp only [dualDeg]
  exact ⟨fun ⟨g, hg⟩ => hg ▸ rfl, fun h => ⟨f.1, Prod.ext rfl h.symm⟩⟩

theorem mem_dualDeg_one {A B : DualVect} {f : A ⟶ B} : f ∈ dualDeg A B 1 ↔ f.1 = 0 := by
  simp only [dualDeg, if_neg one_ne_zero]
  exact ⟨fun ⟨g, hg⟩ => hg ▸ rfl, fun h => ⟨f.2, Prod.ext h.symm rfl⟩⟩

theorem mem_dualDeg_add_two {A B : DualVect} {i : ℕ} {f : A ⟶ B} :
    f ∈ dualDeg A B (i + 2) ↔ f = 0 := by
  simp only [dualDeg, if_neg (by omega : i + 2 ≠ 0), if_neg (by omega : i + 2 ≠ 1),
    Submodule.mem_bot]

theorem comp_mem_dualDeg {A B E : DualVect} {i j : ℕ} {f : A ⟶ B} {g : B ⟶ E}
    (hf : f ∈ dualDeg A B i) (hg : g ∈ dualDeg B E j) : f ≫ g ∈ dualDeg A E (i + j) := by
  rcases i with _ | _ | i
  · rcases j with _ | _ | j
    · rw [mem_dualDeg_zero] at hf hg ⊢
      change g.1 ∘ₗ f.2 + g.2 ∘ₗ f.1 = 0
      rw [hf, hg]; simp
    · rw [mem_dualDeg_zero] at hf; rw [mem_dualDeg_one] at hg ⊢
      change g.1 ∘ₗ f.1 = 0
      rw [hg]; simp
    · rw [mem_dualDeg_add_two] at hg
      rw [hg, Limits.comp_zero]; exact Submodule.zero_mem _
  · rcases j with _ | _ | j
    · rw [mem_dualDeg_one] at hf ⊢; rw [mem_dualDeg_zero] at hg
      change g.1 ∘ₗ f.1 = 0
      rw [hf]; simp
    · rw [mem_dualDeg_one] at hf hg
      rw [show 0 + 1 + (0 + 1) = 0 + 2 by rfl, mem_dualDeg_add_two]
      refine Prod.ext ?_ ?_
      · change g.1 ∘ₗ f.1 = 0; rw [hf]; simp
      · change g.1 ∘ₗ f.2 + g.2 ∘ₗ f.1 = 0; rw [hf, hg]; simp
    · rw [mem_dualDeg_add_two] at hg
      rw [hg, Limits.comp_zero]; exact Submodule.zero_mem _
  · rw [mem_dualDeg_add_two] at hf
    rw [hf, Limits.zero_comp]; exact Submodule.zero_mem _

/-- `Vect ⊗ Λ[ε]` is a Simpson d.g.c. (`d = 0`). -/
instance dualDG : DGCategory ℚ DualVect where
  homDeg := dualDeg
  isInternal A B := isInternal_ite_pair zero_ne_one LinearMap.isCompl_range_inl_inr
  id_mem A := mem_dualDeg_zero.2 rfl
  comp_mem := comp_mem_dualDeg
  d _ _ := 0
  d_mem _ := Submodule.zero_mem _
  d_d _ := rfl
  d_id _ := rfl
  d_comp _ _ _ := by simp

/-- The line `ℚ`. -/
abbrev line : DualVect := ⟨ℚ⟩

/-- The plane `ℚ²`. -/
abbrev plane : DualVect := ⟨ℚ × ℚ⟩

/-- The nilpotent `N (x, y) = (y, 0)` on `ℚ²`. -/
def nil : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ := LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ

/-- The twist `εN ∈ Hom¹(ℚ², ℚ²)`. -/
def twist : plane ⟶ plane := ((0 : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ), nil)

/-- The degree-`0` map `inl : ℚ → ℚ²`. -/
def inlH : line ⟶ plane := ((LinearMap.inl ℚ ℚ ℚ : ℚ →ₗ[ℚ] ℚ × ℚ), 0)

/-- The degree-`0` map `inr : ℚ → ℚ²`. -/
def inrH : line ⟶ plane := ((LinearMap.inr ℚ ℚ ℚ : ℚ →ₗ[ℚ] ℚ × ℚ), 0)

/-- The degree-`0` map `fst : ℚ² → ℚ`. -/
def fstH : plane ⟶ line := ((LinearMap.fst ℚ ℚ ℚ : ℚ × ℚ →ₗ[ℚ] ℚ), 0)

/-- The degree-`0` map `snd : ℚ² → ℚ`. -/
def sndH : plane ⟶ line := ((LinearMap.snd ℚ ℚ ℚ : ℚ × ℚ →ₗ[ℚ] ℚ), 0)

/-- The twisted object `(ℚ², εN)`: `d(εN) + (εN)² = 0 + ε²N² = 0`. -/
def planeTwist : TwistedObject DualVect where
  U := plane
  η := twist
  η_mem := mem_dualDeg_one.2 rfl
  maurerCartan := by
    rw [show d plane plane twist = 0 from rfl, zero_add]
    exact hom_ext (by simp [twist]) (by simp [twist])

/-- The (non-closed) degree-`0` splitting `g = fst`, `h = inr` of `inl`, `snd`. -/
def planeSplitting :
    Extension.Splitting (C := TwistedObject DualVect) (M := TwistedObject.of line)
      (U := planeTwist) (N := TwistedObject.of line) inlH sndH where
  g := fstH
  h := inrH
  g_mem := mem_dualDeg_zero.2 rfl
  h_mem := mem_dualDeg_zero.2 rfl
  a_g := by
    change inlH ≫ fstH = 𝟙 line
    exact hom_ext (by ext; simp [inlH, fstH]) (by ext; simp [inlH, fstH])
  h_b := by
    change inrH ≫ sndH = 𝟙 line
    exact hom_ext (by ext; simp [inrH, sndH]) (by ext; simp [inrH, sndH])
  h_g := by
    change inrH ≫ fstH = 0
    exact hom_ext (by ext; simp [inrH, fstH]) (by ext; simp [inrH, fstH])
  sum := by
    change fstH ≫ inlH + sndH ≫ inrH = 𝟙 plane
    exact hom_ext (by ext <;> simp [inlH, inrH, fstH, sndH])
      (by ext <;> simp [inlH, inrH, fstH, sndH])

/-- The extension `(ℚ, 0) →inl (ℚ², εN) →snd (ℚ, 0)` in `DualVect~`: `inl`, `snd` are
`d~`-closed because `N ∘ inl = 0` and `snd ∘ N = 0`. -/
def planeExtension : Extension (TwistedObject.of line) (TwistedObject.of line) where
  U := planeTwist
  a := inlH
  b := sndH
  a_mem := mem_dualDeg_zero.2 rfl
  b_mem := mem_dualDeg_zero.2 rfl
  d_a := by
    change d line plane inlH + inlH ≫ twist - (0 : line ⟶ line) ≫ parity line plane inlH = 0
    rw [Limits.zero_comp, sub_zero, show d line plane inlH = 0 from rfl, zero_add]
    refine hom_ext ?_ ?_ <;> ext <;> simp [comp_def, inlH, twist, nil]
  d_b := by
    change d plane line sndH + sndH ≫ (0 : line ⟶ line) - twist ≫ parity plane line sndH = 0
    rw [CompletionSanity.parity_of_mem (k := ℚ) (mem_dualDeg_zero.2 rfl), pow_zero, one_smul,
      Limits.comp_zero, add_zero, show d plane line sndH = 0 from rfl, zero_sub, neg_eq_zero]
    exact hom_ext (by ext <;> simp [sndH, twist]) (by ext <;> simp [sndH, twist, nil])
  a_b := by
    change inlH ≫ sndH = 0
    exact hom_ext (by ext; simp [inlH, sndH]) (by ext; simp [inlH, sndH])
  exists_splitting := ⟨planeSplitting⟩

/-- Model: the object `(ℚ², εN)` of the completion `𝒱` of `Vect ⊗ Λ[ε]` (`|ε| = 1`, `d = 0`),
the successive extension `(ℚ, 0) → (ℚ², εN) → (ℚ, 0)` of class `[ε] ≠ 0` — twist non-zero.
See more: Simpson, Higgs bundles and local systems, §3, prose (the completion `𝒱`).
Catalogue: rt-con-completion-differential-graded-category. -/
def planeCompletion : CategoryTheory.DGCategory.Completion DualVect where
  obj := planeTwist
  isSuccessiveExtension :=
    .extension planeExtension (.of line) (.of line)

/-- Non-degeneracy: the twist of `planeCompletion` is non-zero, so it is not an object `(U, 0)`
of `ℰ'`. -/
theorem planeCompletion_twist_ne_zero : planeCompletion.obj.η ≠ 0 := by
  intro h
  have h2 := congrArg (fun f : plane ⟶ plane => f.2 ((0 : ℚ), (1 : ℚ))) h
  change ((1 : ℚ), (0 : ℚ)) = (0 : ℚ × ℚ) at h2
  simp at h2

/-- Non-split: the cocycle `g d~(h) = ε` of the splitting is non-zero (`d = 0`, so no boundary
other than `0` exists and `[ε] ≠ 0` in `Ext¹((ℚ, 0), (ℚ, 0))`). -/
theorem planeSplitting_δ_ne_zero : planeSplitting.δ ≠ 0 := by
  change (d line plane inrH + inrH ≫ twist - (0 : line ⟶ line) ≫ parity line plane inrH) ≫
    fstH ≠ 0
  rw [Limits.zero_comp, sub_zero, show d line plane inrH = 0 from rfl, zero_add]
  intro h
  have h2 := congrArg (fun f : line ⟶ line => f.2 (1 : ℚ)) h
  simp [inrH, twist, fstH, nil] at h2

end RT.Witnesses.CategoryTheory.Presentable.DGCategory.Completion
