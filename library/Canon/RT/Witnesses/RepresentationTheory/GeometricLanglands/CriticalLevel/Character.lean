import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.Character
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.GradedObject.Bifunctor
import Mathlib.Data.Matrix.Mul
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

noncomputable section

open CategoryTheory CategoryTheory.Limits Matrix

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.CriticalLevel.Character

variable (k : Type) [Field k]

/-- The basic algebra of the principal block of `O(sl₂)`: lower-triangular `3 × 3` matrices with
`M 0 0 = M 2 2` (`1_s = E₀₀ + E₂₂`, `1_e = E₁₁`, `b = E₁₀`, `a = E₂₁`, `a b = E₂₀`). -/
def blockAlgebra : Subalgebra k (Matrix (Fin 3) (Fin 3) k) where
  carrier := {M | M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 2 = 0 ∧ M 0 0 = M 2 2}
  mul_mem' := by
    rintro M N ⟨h1, h2, h3, h4⟩ ⟨h1', h2', h3', h4'⟩
    simp only [Set.mem_ofPred_eq, mul_apply, Fin.sum_univ_three, h1, h2, h3, h1', h2', h3']
    refine ⟨by ring, by ring, by ring, ?_⟩
    rw [h4, h4']; ring
  add_mem' := by
    rintro M N ⟨h1, h2, h3, h4⟩ ⟨h1', h2', h3', h4'⟩
    simp only [Set.mem_ofPred_eq, Matrix.add_apply, h1, h2, h3, h4, h1', h2', h3', h4',
      add_zero, and_self]
  algebraMap_mem' c := by
    simp [Algebra.algebraMap_eq_smul_one, one_apply]

/-- The algebra `A` with `O_0(sl₂) ≃ A-mod`. -/
abbrev BlockAlgebra : Type := blockAlgebra k

variable {k}

theorem blockAlgebra_mem (M : BlockAlgebra k) :
    (M : Matrix (Fin 3) (Fin 3) k) 0 1 = 0 ∧ (M : Matrix (Fin 3) (Fin 3) k) 0 2 = 0 ∧
      (M : Matrix (Fin 3) (Fin 3) k) 1 2 = 0 ∧
        (M : Matrix (Fin 3) (Fin 3) k) 0 0 = (M : Matrix (Fin 3) (Fin 3) k) 2 2 :=
  M.2

/-- The diagonal entries of a lower-triangular matrix are multiplicative. -/
theorem blockAlgebra_mul_diag (M N : BlockAlgebra k) (i : Fin 3) :
    ((M * N : BlockAlgebra k) : Matrix (Fin 3) (Fin 3) k) i i =
      (M : Matrix (Fin 3) (Fin 3) k) i i * (N : Matrix (Fin 3) (Fin 3) k) i i := by
  obtain ⟨h1, h2, h3, -⟩ := blockAlgebra_mem M
  obtain ⟨h1', h2', h3', -⟩ := blockAlgebra_mem N
  rw [Subalgebra.coe_mul]
  fin_cases i <;> simp [mul_apply, Fin.sum_univ_three, h1, h2, h3, h1', h2', h3']

variable (k)

/-- The carrier `k³` of `Π = P(w₀·0)`. -/
def BigProjectiveCarrier : Type := Fin 3 → k

instance : AddCommGroup (BigProjectiveCarrier k) := inferInstanceAs (AddCommGroup (Fin 3 → k))

/-- `A` acts on `Π = k³` by matrix multiplication. -/
instance : Module (BlockAlgebra k) (BigProjectiveCarrier k) where
  smul M v := (M : Matrix (Fin 3) (Fin 3) k) *ᵥ (v : Fin 3 → k)
  one_smul v := one_mulVec (v : Fin 3 → k)
  mul_smul _ _ v := (mulVec_mulVec (v : Fin 3 → k) _ _).symm
  smul_zero _ := mulVec_zero _
  smul_add _ v w := mulVec_add _ (v : Fin 3 → k) w
  add_smul _ _ v := add_mulVec _ _ (v : Fin 3 → k)
  zero_smul v := zero_mulVec (v : Fin 3 → k)

theorem smul_def (M : BlockAlgebra k) (v : BigProjectiveCarrier k) :
    M • v = (M : Matrix (Fin 3) (Fin 3) k) *ᵥ (v : Fin 3 → k) := rfl

variable {k} in
/-- The character `M ↦ M i i` of `A` (multiplicative since `A` is lower-triangular). -/
def diagChar (i : Fin 3) : BlockAlgebra k →+* k where
  toFun M := (M : Matrix (Fin 3) (Fin 3) k) i i
  map_one' := by simp
  map_mul' M N := blockAlgebra_mul_diag M N i
  map_zero' := rfl
  map_add' _ _ := rfl

theorem diagChar_apply (i : Fin 3) (M : BlockAlgebra k) :
    diagChar i M = (M : Matrix (Fin 3) (Fin 3) k) i i := rfl

/-- The carrier `k` of the simple module `L_s` (`i = 0`) or `L_e` (`i = 1`). -/
def SimpleCarrier (_i : Fin 3) : Type := k

instance (i : Fin 3) : AddCommGroup (SimpleCarrier k i) := inferInstanceAs (AddCommGroup k)

instance (i : Fin 3) : Module k (SimpleCarrier k i) := inferInstanceAs (Module k k)

/-- `A` acts on `L` through the character `M ↦ M i i`. -/
instance (i : Fin 3) : Module (BlockAlgebra k) (SimpleCarrier k i) :=
  Module.compHom (SimpleCarrier k i) (diagChar i)

theorem simple_smul_def (i : Fin 3) (M : BlockAlgebra k) (c : SimpleCarrier k i) :
    M • c = diagChar i M • c := rfl

/-- The simple objects of `O_0(sl₂)`: `L_e = L(0)` for `w = 1`, `L_s = L(-2)` for `w = s`. -/
def simples (w : Equiv.Perm (Fin 2)) : ModuleCat (BlockAlgebra k) :=
  ModuleCat.of (BlockAlgebra k) (SimpleCarrier k (if w = 1 then 1 else 0))

/-- The big projective `Π = P(w₀·0)` of `O_0(sl₂)`. -/
abbrev bigProjectiveObj : ModuleCat (BlockAlgebra k) :=
  ModuleCat.of (BlockAlgebra k) (BigProjectiveCarrier k)

variable {k}

/-- `w ↦ w · 1_s`: the element of `A 1_s` with first column `w`. -/
def summandMatrix (w : Fin 3 → k) : BlockAlgebra k :=
  ⟨!![w 0, 0, 0; w 1, 0, 0; w 2, 0, w 0], by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp⟩

/-- The generator `1_s` of `Π`. -/
def generator : BigProjectiveCarrier k := (Pi.single 0 1 : Fin 3 → k)

theorem summandMatrix_smul_generator (w : BigProjectiveCarrier k) :
    summandMatrix w • (generator : BigProjectiveCarrier k) = w := by
  rw [smul_def]
  funext i
  fin_cases i <;> simp [summandMatrix, generator, mulVec, dotProduct, Fin.sum_univ_three]

/-- The inclusion `Π = A 1_s ↪ A`. -/
def summandInclusion : BigProjectiveCarrier k →ₗ[BlockAlgebra k] BlockAlgebra k where
  toFun w := summandMatrix w
  map_add' v w := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [summandMatrix] <;> rfl
  map_smul' M v := by
    obtain ⟨h1, h2, h3, h4⟩ := blockAlgebra_mem M
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [summandMatrix, smul_def, mulVec, dotProduct, mul_apply, Fin.sum_univ_three,
        h1, h2, h3, h4]

/-- The projection `A → A 1_s = Π`, `M ↦ M 1_s`, i.e. the first column. -/
def summandProjection : BlockAlgebra k →ₗ[BlockAlgebra k] BigProjectiveCarrier k where
  toFun M := M • generator
  map_add' M N := add_smul M N _
  map_smul' M N := mul_smul M N _

theorem summandProjection_comp_inclusion :
    summandProjection.comp summandInclusion = (LinearMap.id : BigProjectiveCarrier k →ₗ[_] _) :=
  LinearMap.ext summandMatrix_smul_generator

instance : Module.Projective (BlockAlgebra k) (BigProjectiveCarrier k) :=
  Module.Projective.of_split summandInclusion summandProjection summandProjection_comp_inclusion

/-- An `A`-linear map out of `Π` is determined by the image of `1_s`. -/
theorem hom_apply_eq {i : Fin 3} (f : BigProjectiveCarrier k →ₗ[BlockAlgebra k] SimpleCarrier k i)
    (w : BigProjectiveCarrier k) :
    f w = diagChar i (summandMatrix w) • f generator := by
  conv_lhs => rw [← summandMatrix_smul_generator w]
  rw [map_smul, simple_smul_def]

/-- `Hom(Π, L_e) = 0`: `1_s` acts by `0` on `L_e`. -/
theorem subsingleton_hom_simple_one :
    Subsingleton (bigProjectiveObj k ⟶ ModuleCat.of (BlockAlgebra k) (SimpleCarrier k 1)) := by
  refine ⟨fun f g ↦ ModuleCat.hom_ext (LinearMap.ext fun w ↦ ?_)⟩
  rw [hom_apply_eq f.hom, hom_apply_eq g.hom]
  have h : diagChar 1 (summandMatrix w) = 0 := by simp [diagChar_apply, summandMatrix]
  rw [h, zero_smul, zero_smul]

/-- The map `Π → L_s`, `w ↦ w 0`. -/
def topProjection : BigProjectiveCarrier k →ₗ[BlockAlgebra k] SimpleCarrier k 0 where
  toFun w := (w : Fin 3 → k) 0
  map_add' v w := rfl
  map_smul' M v := by
    obtain ⟨h1, h2, -, -⟩ := blockAlgebra_mem M
    change ((M : Matrix (Fin 3) (Fin 3) k) *ᵥ (v : Fin 3 → k)) 0 =
      (M : Matrix (Fin 3) (Fin 3) k) 0 0 * (v : Fin 3 → k) 0
    simp [mulVec, dotProduct, Fin.sum_univ_three, h1, h2]

theorem topProjection_generator : topProjection (generator : BigProjectiveCarrier k) = (1 : k) := by
  change (Pi.single (0 : Fin 3) (1 : k) : Fin 3 → k) 0 = 1
  simp

/-- A map `Π → L_s` is `w ↦ w 0 · f(1_s)`. -/
theorem hom_apply_eq_zero (f : BigProjectiveCarrier k →ₗ[BlockAlgebra k] SimpleCarrier k 0)
    (w : BigProjectiveCarrier k) :
    f w = (w : Fin 3 → k) 0 * (show k from f generator) := by
  rw [hom_apply_eq f w]
  change (summandMatrix w : Matrix (Fin 3) (Fin 3) k) 0 0 * _ = _
  simp [summandMatrix]

/-- `Hom(Π, L_s) = k`. -/
theorem finrank_hom_simple_zero :
    Module.finrank k (bigProjectiveObj k ⟶ ModuleCat.of (BlockAlgebra k) (SimpleCarrier k 0)) =
      1 := by
  let t : bigProjectiveObj k ⟶ ModuleCat.of (BlockAlgebra k) (SimpleCarrier k 0) :=
    ModuleCat.ofHom topProjection
  refine (finrank_eq_one_iff_of_nonzero' t fun h ↦ ?_).2 fun f ↦
    ⟨(show k from f.hom generator), ?_⟩
  · have h1 : t.hom generator = 0 := by rw [h]; rfl
    rw [ModuleCat.hom_ofHom, topProjection_generator] at h1
    exact one_ne_zero (α := k) h1
  · refine ModuleCat.hom_ext (LinearMap.ext fun w ↦ ?_)
    change (algebraMap k (BlockAlgebra k) (show k from f.hom generator) :
      Matrix (Fin 3) (Fin 3) k) 0 0 * (w : Fin 3 → k) 0 = f.hom w
    rw [hom_apply_eq_zero f.hom w, mul_comm]
    congr 1

variable (k)

theorem simples_swap : simples k (Equiv.swap 0 1) =
    ModuleCat.of (BlockAlgebra k) (SimpleCarrier k 0) := by
  unfold simples
  rw [if_neg (by decide)]

theorem simples_one : simples k 1 = ModuleCat.of (BlockAlgebra k) (SimpleCarrier k 1) := by
  unfold simples
  rw [if_pos rfl]

/-- The big projective `Π = P(w₀·0)` of the principal block `O_0` of `sl₂` (`W = S₂`,
`w₀ = (0 1)`): `Hom(Π, L(-2)) = k`, `Hom(Π, L(0)) = 0`.
See more: frenkel-gaitsgory-local-geometric-langlands, §14.1, unnumbered, and equation (14.1) (p. 90).
Catalogue: rt-con-big-projective-module. -/
def bigProjectiveSlTwo : BigProjective k (simples k) (Equiv.swap 0 1) where
  obj := bigProjectiveObj k
  projective := (IsProjective.iff_projective (BigProjectiveCarrier k)).1 inferInstance
  finrank_hom_longest := by
    rw [simples_swap]
    exact finrank_hom_simple_zero
  subsingleton_hom w hw := by
    have hw1 : w = 1 := by
      revert w; decide
    subst hw1
    rw [simples_one]
    exact subsingleton_hom_simple_one

/-- The big projective `Π = P(w₀·0) = P(-2)` of the principal block `O_0` of `sl₂` over `ℚ`:
Loewy layers `L(-2), L(0), L(-2)`, `Hom(Π, L(-2)) = ℚ`, `Hom(Π, L(0)) = 0`.
See more: frenkel-gaitsgory-local-geometric-langlands, §14.1, unnumbered, and equation (14.1) (p. 90).
Catalogue: rt-con-big-projective-module. -/
def piSlTwoRat : BigProjective ℚ (simples ℚ) (Equiv.swap 0 1) :=
  bigProjectiveSlTwo ℚ

/-- `D^b(Gr_{𝔾_m})`: vector spaces graded by coweight `λ ∈ X_*(𝔾_m) = ℤ` and cohomological
degree `i`. -/
abbrev GmGrassmannianSheaves : Type 1 := GradedObject (ℤ × ℤ) (ModuleCat.{0} ℚ)

/-- `D^b(Gr_{𝔾_m} ×~ Gr_{𝔾_m})`: graded by `(λ, μ) ∈ ℤ × ℤ` and cohomological degree. -/
abbrev GmConvolutionSheaves : Type 1 := GradedObject ((ℤ × ℤ) × ℤ) (ModuleCat.{0} ℚ)

/-- The index map of `⊠~`: `((λ, i), (μ, j)) ↦ ((λ, μ), i + j)`. -/
def gmTwistedIndex (x : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × ℤ :=
  ((x.1.1, x.2.1), x.1.2 + x.2.2)

/-- The multiplication map `m : Gr ×~ Gr → Gr`, `(λ, μ) ↦ λ + μ`, on indices. -/
def gmMultIndex (x : (ℤ × ℤ) × ℤ) : ℤ × ℤ := (x.1.1 + x.1.2, x.2)

/-- `IsZero M → IsZero (M ⊗ N)` in `ModuleCat ℚ`. -/
theorem isZero_tensor_left {M : ModuleCat.{0} ℚ} (N : ModuleCat.{0} ℚ) (hM : IsZero M) :
    IsZero (MonoidalCategory.tensorObj M N) := by
  rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.id_whiskerRight, hM.eq_zero_of_src (𝟙 M),
    MonoidalPreadditive.zero_whiskerRight]

/-- `IsZero N → IsZero (M ⊗ N)` in `ModuleCat ℚ`. -/
theorem isZero_tensor_right (M : ModuleCat.{0} ℚ) {N : ModuleCat.{0} ℚ} (hN : IsZero N) :
    IsZero (MonoidalCategory.tensorObj M N) := by
  rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.whiskerLeft_id, hN.eq_zero_of_src (𝟙 N),
    MonoidalPreadditive.whiskerLeft_zero]

/-- The spherical Hecke category of `G = 𝔾_m`: `𝒟 = D^b(Gr_{𝔾_m})` with heart the complexes
concentrated in degree `0` (`ℤ`-graded vector spaces), `⊠~` the graded exterior tensor product,
`m_!` the pushforward along addition on `ℤ` (summing the graded pieces over each fibre), so
`ℚ_λ ⋆ ℚ_μ = ℚ_{λ+μ}`, exact (`heckeGm_isExact`).
See more: frenkel-langlands-loop-groups, §10.2.3, unnumbered, prose (p. 314).
Catalogue: rt-con-convolution-d-modules-g-k-exactness-k-k0. -/
def heckeGm : HeckeConvolutionDatum GmGrassmannianSheaves GmConvolutionSheaves where
  heart F := ∀ a i, i ≠ 0 → IsZero (F (a, i))
  convolutionHeart H := ∀ ab n, n ≠ 0 → IsZero (H (ab, n))
  twistedProduct :=
    GradedObject.mapBifunctorMap (MonoidalCategory.curriedTensor (ModuleCat.{0} ℚ))
      gmTwistedIndex
  multiplication := GradedObject.map (ModuleCat.{0} ℚ) gmMultIndex
  twistedProduct_heart F G hF hG ab n hn := by
    rw [IsZero.iff_id_eq_zero]
    apply GradedObject.mapBifunctorMapObj_ext
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    have hij : i + j = n := congrArg Prod.snd h
    apply IsZero.eq_of_src
    change IsZero (MonoidalCategory.tensorObj (F (a, i)) (G (b, j)))
    by_cases hi : i = 0
    · subst hi
      exact isZero_tensor_right _ (hG b j (by rintro rfl; exact hn (by simpa using hij.symm)))
    · exact isZero_tensor_left _ (hF a i hi)

/-- `m_!` preserves the heart (the sum over `λ + μ = ν` keeps the cohomological degree). -/
theorem heckeGm_multiplication_heart (H : GmConvolutionSheaves)
    (hH : heckeGm.convolutionHeart H) :
    heckeGm.heart (heckeGm.multiplication.obj H) := by
  change ∀ (ab : ℤ × ℤ) n, n ≠ 0 → IsZero (H (ab, n)) at hH
  change ∀ c n, n ≠ 0 → IsZero (H.mapObj gmMultIndex (c, n))
  intro c n hn
  rw [IsZero.iff_id_eq_zero]
  apply GradedObject.mapObj_ext
  rintro ⟨ab, m⟩ h
  have hm : m = n := congrArg Prod.snd h
  subst hm
  exact (hH ab m hn).eq_of_src _ _

/-- Convolution on the spherical Hecke category of `𝔾_m` is exact (`K = K0 = G[[t]]`).
See more: frenkel-langlands-loop-groups, §10.2.3, unnumbered, prose (p. 314).
Catalogue: rt-con-convolution-d-modules-g-k-exactness-k-k0. -/
theorem heckeGm_isExact : heckeGm.IsExact := fun F G hF hG ↦
  heckeGm_multiplication_heart _ (heckeGm.twistedProduct_heart F G hF hG)

/-- The heart is proper: the constant family `ℚ` (nonzero in every degree) is not a D-module. -/
theorem not_heckeGm_heart_const :
    ¬ heckeGm.heart (fun _ ↦ ModuleCat.of ℚ ℚ) := fun h ↦ by
  have h1 : IsZero (ModuleCat.of ℚ ℚ) := h 0 1 one_ne_zero
  rw [ModuleCat.isZero_of_iff_subsingleton] at h1
  exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)

end RT.Witnesses.RepresentationTheory.GeometricLanglands.CriticalLevel.Character
