import Canon.RingTheory.HopfAlgebra.Divisible
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.SpectralSequence.Basic
import Mathlib.LinearAlgebra.Multilinear.Curry

noncomputable section

universe u

open CategoryTheory Abelian

namespace AlgHom

variable {κ : Type u} [Field κ] {A : Type u} [Ring A] [Algebra κ A] (ε : A →ₐ[κ] κ)

/-- The augmentation module: `κ` as an `A`-module through the augmentation `ε : A → κ`,
`a • c = ε(a) c`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 2.2.1, p. 41.
Catalogue: ht-def-cohomology-of-an-augmented-algebra-ext-against-the-augmentat. -/
def augmentationModule : ModuleCat.{u} A :=
  (ModuleCat.restrictScalars ε.toRingHom).obj (ModuleCat.of κ κ)

/-- The cohomology of the augmented algebra `(A, ε)` in degree `n`: `Ext^n_A(κ, κ)`, computed in
`A`-modules, with `κ` the augmentation module; a `κ`-vector space.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 2.2.1, p. 41.
Catalogue: ht-def-cohomology-of-an-augmented-algebra-ext-against-the-augmentat. -/
abbrev AugmentedExt (n : ℕ) : Type u :=
  Ext.{u} ε.augmentationModule ε.augmentationModule n

/-- The unit `1 ∈ Ext^0_A(κ, κ)` of the cohomology ring: the class of the identity of `κ`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 2.2.1, p. 41.
Catalogue: ht-def-cohomology-of-an-augmented-algebra-ext-against-the-augmentat. -/
def augmentedExtOne : ε.AugmentedExt 0 :=
  Ext.mk₀ (𝟙 _)

/-- The product `Ext^a_A × Ext^b_A → Ext^{a+b}_A` of the cohomology ring: Yoneda composition.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 2.2.1, p. 41.
Catalogue: ht-def-cohomology-of-an-augmented-algebra-ext-against-the-augmentat. -/
def augmentedExtMul {a b : ℕ} (α : ε.AugmentedExt a) (β : ε.AugmentedExt b) :
    ε.AugmentedExt (a + b) :=
  α.comp β rfl

/-- The augmentation ideal `m_A = ker ε`, as a `κ`-subspace of `A`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 2.2.4, p. 41.
Catalogue: ht-con-cobar-complex-2. -/
def augmentationIdeal : Submodule κ A :=
  (RingHom.ker ε).restrictScalars κ

/-- Membership in the augmentation ideal: `x ∈ m_A ↔ ε x = 0`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 2.2.4, p. 41.
Catalogue: ht-con-cobar-complex-2. -/
@[simp]
lemma mem_augmentationIdeal {x : A} : x ∈ ε.augmentationIdeal ↔ ε x = 0 :=
  RingHom.mem_ker

/-- The multiplication `m_A ⊗ m_A → m_A` of the augmentation ideal, as a bilinear map.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 2.2.4, p. 41.
Catalogue: ht-con-cobar-complex-2. -/
def augmentationIdealMul :
    ε.augmentationIdeal →ₗ[κ] ε.augmentationIdeal →ₗ[κ] ε.augmentationIdeal :=
  LinearMap.mk₂ κ (fun x y => ⟨x * y, (RingHom.ker ε).mul_mem_left (x : A) y.2⟩)
    (fun x y z => Subtype.ext (add_mul (x : A) y z))
    (fun c x y => Subtype.ext (smul_mul_assoc c (x : A) y))
    (fun x y z => Subtype.ext (mul_add (x : A) y z))
    (fun c x y => Subtype.ext (mul_smul_comm c (x : A) y))

/-- The reduced cobar cochains `C_A^m = Hom_κ(m_A^{⊗m}, κ)`: `κ`-multilinear maps `m_A^m → κ`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 2.2.4, p. 41.
Catalogue: ht-con-cobar-complex-2. -/
abbrev CobarCochain (m : ℕ) : Type u :=
  MultilinearMap κ (fun _ : Fin m => ε.augmentationIdeal) κ

/-- The `k`-th face `C_A^m → C_A^{m+1}`, `λ ↦ ((a_0, …, a_m) ↦ λ(a_0, …, a_k a_{k+1}, …, a_m))`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 2.2.4, p. 41.
Catalogue: ht-con-cobar-complex-2. -/
def cobarFace {m : ℕ} (k : Fin m) : ε.CobarCochain m →ₗ[κ] ε.CobarCochain (m + 1) :=
  (MultilinearMap.curryMidLinearEquiv κ (fun _ : Fin (m + 1) => ε.augmentationIdeal) κ
      k.castSucc).symm.toLinearMap ∘ₗ
    ((MultilinearMap.compLinearMapMultilinear (R := κ) (M₁ := fun _ : Fin m => ε.augmentationIdeal)
        (M₁' := fun _ => ε.augmentationIdeal) (M₂ := κ)).toLinearMap (fun _ => LinearMap.id) k ∘ₗ
      ε.augmentationIdealMul).flip

/-- The differential of the reduced cobar complex, `d : C_A^m → C_A^{m+1}`,
`(dλ)(a_0, …, a_m) = Σ_{1 ≤ i ≤ m} (-1)^{i+1} λ(a_0, …, a_{i-1} a_i, …, a_m)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 2.2.4, p. 41.
Catalogue: ht-con-cobar-complex-2. -/
def cobarDifferential (m : ℕ) : ε.CobarCochain m →ₗ[κ] ε.CobarCochain (m + 1) :=
  ∑ k : Fin m, ((-1 : κ) ^ (k : ℕ)) • ε.cobarFace k

/-- The augmentation `ε : A → κ` as an `A`-linear map onto the augmentation module, `a ↦ ε(a)`;
its kernel is `m_A` as an `A`-module.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 2.2.4, p. 41.
Catalogue: ht-con-cobar-complex-2. -/
def augmentationLinearMap : A →ₗ[A] ε.augmentationModule where
  toFun a := (ε a : κ)
  map_add' a b := map_add ε a b
  map_smul' a b := map_mul ε a b

/-- The class in `Ext^1_A(κ, m_A)` of the augmentation extension `0 → m_A → A → κ → 0` of
`A`-modules, through which the cobar comparison maps shift degree (`A` is free).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 2.2.4, p. 41.
Catalogue: ht-con-cobar-complex-2. -/
def augmentationExtClass :
    Ext.{u} ε.augmentationModule (ModuleCat.of A (LinearMap.ker ε.augmentationLinearMap)) 1 :=
  (LinearMap.shortExact_shortComplexKer (f := ε.augmentationLinearMap) (fun (c : κ) =>
    ⟨algebraMap κ A c, ε.commutes c⟩)).extClass

/-- The projection `A → m_A`, `a ↦ a - ε(a)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 2.2.4, p. 41.
Catalogue: ht-con-cobar-complex-2. -/
def augmentationProj : A →ₗ[κ] ε.augmentationIdeal :=
  (LinearMap.id - Algebra.linearMap κ A ∘ₗ ε.toLinearMap).codRestrict _ fun a => by
    simp only [LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.coe_comp,
      coe_toLinearMap, Function.comp_apply, Algebra.linearMap_apply, mem_augmentationIdeal,
      map_sub, commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]

/-- A cochain `μ ∈ C_A^2` as a bilinear map `m_A × m_A → κ`, `(x, y) ↦ μ(x, y)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 2.2.4, p. 41.
Catalogue: ht-con-cobar-complex-2. -/
def cobarBilin (μ : ε.CobarCochain 2) :
    ε.augmentationIdeal →ₗ[κ] ε.augmentationIdeal →ₗ[κ] κ :=
  LinearMap.mk₂ κ (fun x y => μ ![x, y])
    (fun x y z => MultilinearMap.cons_add μ ![z] x y)
    (fun c x z => MultilinearMap.cons_smul μ ![z] c x)
    (fun x y z => MultilinearMap.cons_add (μ.curryLeft x) ![] y z)
    (fun c x y => MultilinearMap.cons_smul (μ.curryLeft x) ![] c y)

/-- The action of `a ∈ A` on `κ ⊕ m_A` twisted by `μ ∈ C_A^2`,
`a • (c, x) = (ε(a) c + μ(a - ε(a), x), (a - ε(a)) x + ε(a) x)`, as a `κ`-linear map in `a`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 2.2.4, p. 41.
Catalogue: ht-con-cobar-complex-2. -/
def cobarTwistAction (μ : ε.CobarCochain 2) :
    A →ₗ[κ] Module.End κ (κ × ε.augmentationIdeal) where
  toFun a := LinearMap.prod
    (ε a • LinearMap.fst κ κ ε.augmentationIdeal +
      ε.cobarBilin μ (ε.augmentationProj a) ∘ₗ LinearMap.snd κ κ ε.augmentationIdeal)
    ((ε.augmentationIdealMul (ε.augmentationProj a) + ε a • LinearMap.id) ∘ₗ
      LinearMap.snd κ κ ε.augmentationIdeal)
  map_add' a b := by
    ext <;> simp only [map_add, add_smul, LinearMap.coe_comp, LinearMap.coe_inl,
      LinearMap.coe_inr, Function.comp_apply, LinearMap.prod_apply, LinearMap.coe_snd,
      Function.prod_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
      smul_eq_mul, mul_one, mul_zero, map_zero, add_zero, zero_add, LinearMap.id_coe, id_eq,
      ZeroMemClass.coe_zero, Submodule.coe_add, SetLike.val_smul, Prod.mk_add_mk]; abel
  map_smul' c a := by
    ext <;> simp only [map_smul, smul_eq_mul, mul_smul, LinearMap.coe_comp, LinearMap.coe_inl,
      LinearMap.coe_inr, Function.comp_apply, LinearMap.prod_apply, LinearMap.coe_snd,
      Function.prod_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply, mul_one,
      mul_zero, LinearMap.coe_smul, Pi.smul_apply, map_zero, add_zero, zero_add, smul_zero,
      LinearMap.id_coe, id_eq, ZeroMemClass.coe_zero, Submodule.coe_add, SetLike.val_smul,
      RingHom.id_apply, Prod.smul_mk, smul_add]

/-- The twisted action of `cobarTwistAction` as a `κ`-algebra map `A → End_κ(κ ⊕ m_A)`, for `μ`
with `μ(xy, z) = μ(x, yz)` (that is, `dμ = 0`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 2.2.4, p. 41.
Catalogue: ht-con-cobar-complex-2. -/
def cobarTwistAlgHom (μ : ε.CobarCochain 2)
    (hμ : ∀ x y z, μ ![ε.augmentationIdealMul x y, z] = μ ![x, ε.augmentationIdealMul y z]) :
    A →ₐ[κ] Module.End κ (κ × ε.augmentationIdeal) :=
  AlgHom.ofLinearMap (ε.cobarTwistAction μ)
    (by
      have h1 : ε.augmentationProj 1 = 0 :=
        Subtype.ext (by change (1 : A) - algebraMap κ A (ε 1) = 0; simp only [map_one, sub_self])
      ext <;> simp only [cobarTwistAction, LinearMap.coe_mk, AddHom.coe_mk, map_one, one_smul, h1,
        map_zero, LinearMap.zero_comp, add_zero, zero_add, LinearMap.id_comp,
        LinearMap.pair_fst_snd, LinearMap.coe_inl, LinearMap.coe_inr, ZeroMemClass.coe_zero,
        LinearMap.coe_comp, Function.comp_apply, Module.End.one_apply])
    (fun a b => by
      have hp : ε.augmentationProj (a * b) =
          ε.augmentationIdealMul (ε.augmentationProj a) (ε.augmentationProj b) +
            ε a • ε.augmentationProj b + ε b • ε.augmentationProj a := by
        apply Subtype.ext
        change a * b - algebraMap κ A (ε (a * b)) = (a - algebraMap κ A (ε a)) *
          (b - algebraMap κ A (ε b)) + ε a • (b - algebraMap κ A (ε b)) +
            ε b • (a - algebraMap κ A (ε a))
        simp only [map_mul, Algebra.smul_def, mul_sub, sub_mul, ← Algebra.commutes (ε b) a]
        have hc : algebraMap κ A (ε b) * algebraMap κ A (ε a) =
            algebraMap κ A (ε a) * algebraMap κ A (ε b) := by
          rw [← map_mul, mul_comm, map_mul]
        rw [hc]
        abel
      have hB : ∀ x y z, ε.cobarBilin μ (ε.augmentationIdealMul x y) z =
          ε.cobarBilin μ x (ε.augmentationIdealMul y z) := hμ
      have hA : ∀ x y z, ε.augmentationIdealMul (ε.augmentationIdealMul x y) z =
          ε.augmentationIdealMul x (ε.augmentationIdealMul y z) :=
        fun x y z => Subtype.ext (mul_assoc (x : A) y z)
      ext
      · simp only [cobarTwistAction, LinearMap.coe_mk, AddHom.coe_mk, map_mul, mul_smul, hp,
          map_add, map_smul, LinearMap.coe_comp, LinearMap.coe_inl, Function.comp_apply,
          LinearMap.prod_apply, LinearMap.coe_snd, Function.prod_apply, LinearMap.add_apply,
          LinearMap.smul_apply, LinearMap.fst_apply, smul_eq_mul, mul_one, map_zero, add_zero,
          Module.End.mul_apply]
      · simp only [cobarTwistAction, LinearMap.coe_mk, AddHom.coe_mk, map_mul, mul_smul, hp,
          map_add, map_smul, LinearMap.coe_comp, LinearMap.coe_inl, Function.comp_apply,
          LinearMap.prod_apply, LinearMap.coe_snd, Function.prod_apply, LinearMap.add_apply,
          LinearMap.smul_apply, LinearMap.fst_apply, smul_eq_mul, mul_one, map_zero, add_zero,
          ZeroMemClass.coe_zero, Module.End.mul_apply]
      · simp only [cobarTwistAction, LinearMap.coe_mk, AddHom.coe_mk, map_mul, mul_smul, hp,
          map_add, map_smul, LinearMap.coe_comp, LinearMap.coe_inr, Function.comp_apply,
          LinearMap.prod_apply, LinearMap.coe_snd, Function.prod_apply, LinearMap.add_apply,
          LinearMap.smul_apply, LinearMap.fst_apply, smul_eq_mul, mul_zero, hB, zero_add, hA,
          LinearMap.id_coe, id_eq, Module.End.mul_apply, smul_add]
        ring
      · simp only [cobarTwistAction, LinearMap.coe_mk, AddHom.coe_mk, map_mul, mul_smul, hp,
          map_add, map_smul, LinearMap.coe_comp, LinearMap.coe_inr, Function.comp_apply,
          LinearMap.prod_apply, LinearMap.coe_snd, Function.prod_apply, LinearMap.add_apply,
          LinearMap.smul_apply, LinearMap.fst_apply, smul_eq_mul, mul_zero, hB, zero_add, hA,
          LinearMap.id_coe, id_eq, Submodule.coe_add, SetLike.val_smul, Module.End.mul_apply,
          smul_add]
        rw [smul_comm (ε b) (ε a)]
        abel)

/-- The twisted `A`-module `κ ⊕_μ m_A` of a 2-cocycle `μ`,
`a • (c, x) = (ε(a) c + μ(a - ε(a), x), ax)`: the middle term of the extension
`κ → κ ⊕_μ m_A → m_A` representing `μ`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 2.2.4, p. 41.
Catalogue: ht-con-cobar-complex-2. -/
def CobarTwist (_μ : LinearMap.ker (ε.cobarDifferential 2)) : Type u :=
  κ × ε.augmentationIdeal

/-- The additive group of `κ ⊕_μ m_A`, that of `κ × m_A`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 2.2.4, p. 41.
Catalogue: ht-con-cobar-complex-2. -/
instance (μ : LinearMap.ker (ε.cobarDifferential 2)) : AddCommGroup (ε.CobarTwist μ) :=
  inferInstanceAs (AddCommGroup (κ × ε.augmentationIdeal))

/-- The twisted `A`-module structure of `κ ⊕_μ m_A`; `dμ = 0` makes it associative.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 2.2.4, p. 41.
Catalogue: ht-con-cobar-complex-2. -/
instance (μ : LinearMap.ker (ε.cobarDifferential 2)) : Module A (ε.CobarTwist μ) :=
  Module.compHom (κ × ε.augmentationIdeal) (ε.cobarTwistAlgHom μ.1 (fun x y z => by
    have h : ε.cobarDifferential 2 μ.1 ![x, y, z] = 0 := by
      rw [LinearMap.mem_ker.mp μ.2]
      rfl
    have e0 : ε.cobarFace 0 μ.1 ![x, y, z] = μ.1 ![ε.augmentationIdealMul x y, z] := by
      change μ.1 (fun j => Function.update (fun _ => LinearMap.id) (0 : Fin 2)
        (ε.augmentationIdealMul x) j ((0 : Fin 2).castSucc.removeNth ![x, y, z] j)) = _
      congr 1
      funext j
      fin_cases j <;> rfl
    have e1 : ε.cobarFace 1 μ.1 ![x, y, z] = μ.1 ![x, ε.augmentationIdealMul y z] := by
      change μ.1 (fun j => Function.update (fun _ => LinearMap.id) (1 : Fin 2)
        (ε.augmentationIdealMul y) j ((1 : Fin 2).castSucc.removeNth ![x, y, z] j)) = _
      congr 1
      funext j
      fin_cases j <;> rfl
    simp only [cobarDifferential, Fin.sum_univ_two, LinearMap.add_apply, LinearMap.smul_apply,
      _root_.add_apply, _root_.smul_apply, e0, e1, Fin.val_zero, Fin.val_one,
      smul_eq_mul] at h
    grind)).toRingHom

/-- The extension `0 → κ → κ ⊕_μ m_A → m_A → 0` of `A`-modules of a 2-cocycle `μ`,
`c ↦ (c, 0)` and `(c, x) ↦ x`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 2.2.4, p. 41.
Catalogue: ht-con-cobar-complex-2. -/
def cobarTwistShortComplex (μ : LinearMap.ker (ε.cobarDifferential 2)) :
    ShortComplex (ModuleCat.{u} A) :=
  ModuleCat.shortComplexOfCompEqZero
    (M := ε.augmentationModule) (N := ε.CobarTwist μ)
    (L := LinearMap.ker ε.augmentationLinearMap)
    { toFun := fun c => ((show κ from c), (0 : ε.augmentationIdeal))
      map_add' := fun c d => Prod.ext rfl (add_zero (0 : ε.augmentationIdeal)).symm
      map_smul' := fun a c => Prod.ext
        (by
          change ε a * (show κ from c) = (ε.cobarTwistAction μ.1 a ((show κ from c), 0)).1
          simp only [cobarTwistAction, Nat.reduceAdd, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.prod_apply, LinearMap.coe_comp, LinearMap.coe_snd, Function.prod_apply,
            LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply, Function.comp_apply,
            map_zero, add_zero]
          rfl)
        (by
          change (0 : ε.augmentationIdeal) = (ε.cobarTwistAction μ.1 a ((show κ from c), 0)).2
          simp only [cobarTwistAction, Nat.reduceAdd, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.prod_apply, LinearMap.coe_comp, LinearMap.coe_snd, Function.prod_apply,
            LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply, Function.comp_apply,
            map_zero, add_zero]) }
    { toFun := fun p => ⟨((p : κ × ε.augmentationIdeal).2 : A), (p : κ × ε.augmentationIdeal).2.2⟩
      map_add' := fun p q => rfl
      map_smul' := fun a p => Subtype.ext (by
        change ((ε.augmentationProj a : A) * ((p : κ × ε.augmentationIdeal).2 : A) +
          ε a • ((p : κ × ε.augmentationIdeal).2 : A)) = a * ((p : κ × ε.augmentationIdeal).2 : A)
        rw [Algebra.smul_def]
        change (a - algebraMap κ A (ε a)) * _ + _ = _
        rw [sub_mul, sub_add_cancel]) }
    (by ext; rfl)

/-- A 1-cocycle `λ` (`λ(m_A^2) = 0`) as an `A`-linear map `m_A → κ`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 2.2.4, p. 41.
Catalogue: ht-con-cobar-complex-2. -/
def cobarCocycleHom (l : LinearMap.ker (ε.cobarDifferential 1)) :
    LinearMap.ker ε.augmentationLinearMap →ₗ[A] ε.augmentationModule where
  toFun x := l.1 ![⟨x.1, x.2⟩]
  map_add' x y := MultilinearMap.cons_add l.1 ![] ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
  map_smul' a x := by
    have hl : ∀ y z, l.1 ![ε.augmentationIdealMul y z] = 0 := fun y z => by
      have h : ε.cobarDifferential 1 l.1 ![y, z] = 0 := by
        rw [LinearMap.mem_ker.mp l.2]
        rfl
      have e0 : ε.cobarFace 0 l.1 ![y, z] = l.1 ![ε.augmentationIdealMul y z] := by
        change l.1 (fun j => Function.update (fun _ => LinearMap.id) (0 : Fin 1)
          (ε.augmentationIdealMul y) j ((0 : Fin 1).castSucc.removeNth ![y, z] j)) = _
        congr 1
        funext j
        fin_cases j
        rfl
      simp only [cobarDifferential, Fin.sum_univ_one, LinearMap.smul_apply,
        _root_.smul_apply, e0, Fin.val_zero, smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    have hx : (⟨a * x.1, (RingHom.ker ε).mul_mem_left a x.2⟩ : ε.augmentationIdeal) =
        ε.augmentationIdealMul (ε.augmentationProj a) ⟨x.1, x.2⟩ + ε a • ⟨x.1, x.2⟩ :=
      Subtype.ext (by
        change a * x.1 = (a - algebraMap κ A (ε a)) * x.1 + ε a • x.1
        rw [Algebra.smul_def, sub_mul, sub_add_cancel])
    change l.1 ![⟨a * x.1, _⟩] = ε a * l.1 ![⟨x.1, x.2⟩]
    rw [hx]
    refine (MultilinearMap.cons_add l.1 ![] _ _).trans ?_
    refine (congrArg₂ (· + ·) (hl _ _) (MultilinearMap.cons_smul l.1 ![] (ε a) _)).trans ?_
    exact zero_add _

/-- The comparison `Z^1(C_A^*) → Ext^1_A(κ, κ)`: a 1-cocycle `λ`, an `A`-linear map `m_A → κ`,
is sent to the Yoneda product of the augmentation class `[m_A → A → κ] ∈ Ext^1_A(κ, m_A)` with
`λ ∈ Ext^0_A(m_A, κ)` (the connecting map of `0 → m_A → A → κ → 0`, the first stage of the
normalized bar resolution).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 2.2.4, p. 41.
Catalogue: ht-con-cobar-complex-2. -/
def cobarCocycleToExtOne (l : LinearMap.ker (ε.cobarDifferential 1)) : ε.AugmentedExt 1 :=
  ε.augmentationExtClass.comp (Ext.mk₀ (ModuleCat.ofHom (ε.cobarCocycleHom l))) (add_zero 1)

/-- The comparison `Z^2(C_A^*) → Ext^2_A(κ, κ)`: a 2-cocycle `μ` is sent to the class of the
2-extension `0 → κ → κ ⊕_μ m_A → A → κ → 0`, the Yoneda product of the augmentation class
`[m_A → A → κ]` with `[κ → κ ⊕_μ m_A → m_A] ∈ Ext^1_A(m_A, κ)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 2.2.4, p. 41.
Catalogue: ht-con-cobar-complex-2. -/
def cobarCocycleToExtTwo (μ : LinearMap.ker (ε.cobarDifferential 2)) : ε.AugmentedExt 2 :=
  ε.augmentationExtClass.comp
    (ModuleCat.shortComplex_shortExact (ε.cobarTwistShortComplex μ)
      (fun p => ⟨fun h => ⟨(p : κ × ε.augmentationIdeal).1,
          Prod.ext rfl (Subtype.ext (congrArg Subtype.val h).symm)⟩,
        by rintro ⟨c, rfl⟩; rfl⟩)
      (fun c d h => congrArg (Prod.fst (β := ε.augmentationIdeal)) h)
      (fun x => ⟨((0 : κ), (⟨x.1, x.2⟩ : ε.augmentationIdeal)), rfl⟩)).extClass rfl

end AlgHom

namespace BialgHom

variable {κ : Type u} [Field κ] {B C : Type u} [Ring B] [Ring C] [Bialgebra κ B] [Bialgebra κ C]

/-- A bialgebra map `f : B → C` restricted to augmentation ideals, `m_B → m_C`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 2.2.9, p. 42.
Catalogue: ht-con-explicit-cocycle-description-of-the-map. -/
def augmentationIdealMap (f : B →ₐc[κ] C) :
    (Bialgebra.counitAlgHom κ B).augmentationIdeal →ₗ[κ]
      (Bialgebra.counitAlgHom κ C).augmentationIdeal :=
  (f : B →ₗ[κ] C).restrict fun x hx => by
    rw [AlgHom.mem_augmentationIdeal] at hx ⊢
    exact (CoalgHomClass.counit_comp_apply f x).trans hx

end BialgHom

namespace BialgHom

variable {κ : Type u} [Field κ] {B C : Type u} [CommRing B] [CommRing C] [Bialgebra κ B]
  [Bialgebra κ C]

/-- The map `Ext^n_C(κ, κ) → Ext^n_B(κ, κ)` along a bialgebra map `f : B → C`: restriction of
scalars along `f` (an exact functor, `Ext.mapExactFunctor`) followed by `f^* κ_C ≅ κ_B`, which
holds as `ε_C ∘ f = ε_B`. For `π : A → A''` it is inflation, for `i : A' → A` restriction.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory,
Construction 2.2.8, p. 42.
Catalogue: ht-con-lyndon-hochschild-serre-type-spectral-sequence-for-hopf-alge. -/
def augmentedExtComap (f : B →ₐc[κ] C) {n : ℕ}
    (x : (Bialgebra.counitAlgHom κ C).AugmentedExt n) :
    (Bialgebra.counitAlgHom κ B).AugmentedExt n :=
  let e : (Bialgebra.counitAlgHom κ B).augmentationModule ≅
      (ModuleCat.restrictScalars (f : B →+* C)).obj
        (Bialgebra.counitAlgHom κ C).augmentationModule :=
    ModuleCat.restrictScalarsComp'App (f : B →+* C)
      (Bialgebra.counitAlgHom κ C).toRingHom (Bialgebra.counitAlgHom κ B).toRingHom
      (RingHom.ext fun x => (CoalgHomClass.counit_comp_apply f x).symm) (ModuleCat.of κ κ)
  (Ext.mk₀ e.hom).comp
    ((Ext.mapExactFunctor (ModuleCat.restrictScalars (f : B →+* C)) x).comp (Ext.mk₀ e.inv)
      (add_zero n)) (zero_add n)

end BialgHom

namespace CategoryTheory.E₂CohomologicalSpectralSequenceNat

variable {C : Type*} [Category C] [Abelian C] (E : E₂CohomologicalSpectralSequenceNat C)

/-- The bottom-row edge map `E_2^{s,0} ↠ E_{n+2}^{s,0}`: no differential leaves the row `t = 0`,
so each page is there a quotient of the previous one, `E_r^{s,0} ↠ H(E_r)^{s,0} ≅ E_{r+1}^{s,0}`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory,
Construction 2.2.8, p. 42.
Catalogue: ht-con-lyndon-hochschild-serre-type-spectral-sequence-for-hopf-alge. -/
noncomputable def bottomEdge (s : ℕ) :
    (n : ℕ) → ((E.page 2).X (s, 0) ⟶ (E.page ((n + 2 : ℕ) : ℤ)).X (s, 0))
  | 0 => (E.pageXIsoOfEq (s, 0) 2 ((0 + 2 : ℕ) : ℤ)).hom
  | n + 1 => bottomEdge s n ≫
      ((E.page ((n + 2 : ℕ) : ℤ)).iCyclesIso (s, 0) _ rfl ((E.page _).shape _ _ (by
        rintro ⟨-, h⟩
        omega))).inv ≫
      (E.page ((n + 2 : ℕ) : ℤ)).homologyπ (s, 0) ≫
      (E.iso ((n + 2 : ℕ) : ℤ) ((n + 1 + 2 : ℕ) : ℤ) (s, 0)).hom

/-- The left-column edge map `E_{n+2}^{0,t} ↪ E_2^{0,t}`: no differential enters the column
`s = 0`, so each page is there a subobject of the previous one, `E_{r+1}^{0,t} ≅ Z(E_r)^{0,t}`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory,
Construction 2.2.8, p. 42.
Catalogue: ht-con-lyndon-hochschild-serre-type-spectral-sequence-for-hopf-alge. -/
noncomputable def leftEdge (t : ℕ) :
    (n : ℕ) → ((E.page ((n + 2 : ℕ) : ℤ)).X (0, t) ⟶ (E.page 2).X (0, t))
  | 0 => (E.pageXIsoOfEq (0, t) ((0 + 2 : ℕ) : ℤ) 2).hom
  | n + 1 => (E.iso ((n + 2 : ℕ) : ℤ) ((n + 1 + 2 : ℕ) : ℤ) (0, t)).inv ≫
      ((E.page ((n + 2 : ℕ) : ℤ)).isoHomologyπ _ (0, t) rfl ((E.page _).shape _ _ (by
        rintro ⟨h, -⟩
        omega))).inv ≫
      (E.page ((n + 2 : ℕ) : ℤ)).iCycles (0, t) ≫ leftEdge t n

end CategoryTheory.E₂CohomologicalSpectralSequenceNat

namespace HopfAlgebra

variable {κ : Type u} [Field κ] {A' A A'' : Type u} [CommRing A'] [CommRing A] [CommRing A'']
  [HopfAlgebra κ A'] [HopfAlgebra κ A] [HopfAlgebra κ A'']

/-- A short exact sequence of Hopf algebras `κ → A' → A → A'' → κ`: `i` is injective, `π` is
surjective, `A'` is the kernel of `π` in `Hopf_κ` (the Hopf kernel) and `A'' = A ⊗_{A'} κ`, that is
`ker π` is the ideal generated by `i(m_{A'})`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory,
Construction 2.2.8, p. 42.
Catalogue: ht-con-lyndon-hochschild-serre-type-spectral-sequence-for-hopf-alge. -/
structure IsShortExact (i : A' →ₐc[κ] A) (π : A →ₐc[κ] A'') : Prop where
  injective : Function.Injective i
  surjective : Function.Surjective π
  range_eq_hopfKernel : LinearMap.range (i : A' →ₗ[κ] A) = π.hopfKernel
  ker_eq_map : RingHom.ker π = Ideal.map i (RingHom.ker (Bialgebra.counitAlgHom κ A'))

/-- The Lyndon–Hochschild–Serre-type spectral sequence of a short exact sequence
`h : κ → A' → A → A'' → κ` (`A` cocommutative): a first-quadrant spectral sequence of
`κ`-modules with `E_2^{s,t} ≅ Ext^s_{A''}(κ, Ext^t_{A'})` (trivial action) converging to
`Ext^*_A`: a finite decreasing filtration `F^s Ext^n_A` whose graded pieces are
`E_∞^{s,n-s} = E_{n+2}^{s,n-s}`. The bottom-row edge map
`Ext^s_{A''} ≅ E_2^{s,0} ↠ E_∞^{s,0} = F^s Ext^s_A ⊆ Ext^s_A` is inflation along `π` and the
left-column edge map `Ext^t_A ↠ E_∞^{0,t} ⊆ E_2^{0,t} ≅ Ext^t_{A'}` is restriction along `i`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory,
Construction 2.2.8, p. 42.
Catalogue: ht-con-lyndon-hochschild-serre-type-spectral-sequence-for-hopf-alge. -/
structure LHSSpectralSequence [Coalgebra.IsCocomm κ A] {i : A' →ₐc[κ] A} {π : A →ₐc[κ] A''}
    (h : IsShortExact i π) where
  /-- The pages `E_r`, `r ≥ 2`, with `d_r` of bidegree `(r, 1 - r)`. -/
  spectralSequence : E₂CohomologicalSpectralSequenceNat (ModuleCat.{u} κ)
  /-- `E_2^{s,t} ≅ Ext^s_{A''}(κ, Ext^t_{A'})`, `A''` acting on `Ext^t_{A'}` through `ε''`. -/
  e₂Iso (s t : ℕ) : (spectralSequence.page 2).X (s, t) ≃ₗ[κ]
    Ext.{u} (Bialgebra.counitAlgHom κ A'').augmentationModule
      ((ModuleCat.restrictScalars (Bialgebra.counitAlgHom κ A'').toRingHom).obj
        (ModuleCat.of κ ((Bialgebra.counitAlgHom κ A').AugmentedExt t))) s
  /-- The filtration `F^s Ext^n_A` of the abutment. -/
  filtration (n s : ℕ) : Submodule κ ((Bialgebra.counitAlgHom κ A).AugmentedExt n)
  antitone_filtration (n : ℕ) : Antitone (filtration n)
  filtration_zero (n : ℕ) : filtration n 0 = ⊤
  filtration_succ (n : ℕ) : filtration n (n + 1) = ⊥
  /-- `F^s Ext^{s+t}_A / F^{s+1} Ext^{s+t}_A ≅ E_∞^{s,t} = E_{s+t+2}^{s,t}`. -/
  eInftyIso (s t : ℕ) :
    (filtration (s + t) s ⧸ (filtration (s + t) (s + 1)).comap (filtration (s + t) s).subtype)
      ≃ₗ[κ] (spectralSequence.page ((s + t + 2 : ℕ) : ℤ)).X (s, t)
  /-- Inflation along `π` lands in `F^s Ext^s_A`. -/
  augmentedExtComap_mem_filtration (s : ℕ) (x : (Bialgebra.counitAlgHom κ A'').AugmentedExt s) :
    π.augmentedExtComap x ∈ filtration (s + 0) s
  /-- The bottom-row edge map `Ext^s_{A''} ≅ E_2^{s,0} ↠ E_∞^{s,0} = F^s Ext^s_A` is inflation
  along `π` (`Ext^s_{A''} → Ext^s_{A''}(κ, Ext^0_{A'})` through the unit `κ → Ext^0_{A'}`). -/
  bottomEdge_eq (s : ℕ) (x : (Bialgebra.counitAlgHom κ A'').AugmentedExt s) :
    eInftyIso s 0 (Submodule.Quotient.mk
        ⟨π.augmentedExtComap x, augmentedExtComap_mem_filtration s x⟩) =
      (spectralSequence.bottomEdge s (s + 0)).hom ((e₂Iso s 0).symm (x.comp (Ext.mk₀
        ((ModuleCat.restrictScalars (Bialgebra.counitAlgHom κ A'').toRingHom).map
          (ModuleCat.ofHom (LinearMap.toSpanSingleton κ _
            (Bialgebra.counitAlgHom κ A').augmentedExtOne)))) (add_zero s)))
  /-- The left-column edge map `Ext^t_A ↠ E_∞^{0,t} ↪ E_2^{0,t} ≅ Ext^0_{A''}(κ, Ext^t_{A'})` is
  restriction along `i` (`Ext^t_{A'} ≅ Ext^0_{A''}(κ, Ext^t_{A'})`, `m ↦ (c ↦ c m)`). -/
  leftEdge_eq (t : ℕ) (x : (Bialgebra.counitAlgHom κ A).AugmentedExt t) :
    e₂Iso 0 t ((spectralSequence.leftEdge t (0 + t)).hom (eInftyIso 0 t (Submodule.Quotient.mk
        ⟨x.comp (Ext.mk₀ (𝟙 _)) (by omega), by rw [filtration_zero]; exact Submodule.mem_top⟩))) =
      Ext.mk₀ ((ModuleCat.restrictScalars (Bialgebra.counitAlgHom κ A'').toRingHom).map
        (ModuleCat.ofHom (LinearMap.toSpanSingleton κ _ (i.augmentedExtComap x))))

/-- The explicit cocycle of Remark 2.2.9 for `λ : m_{A'} → κ`: an extension `λ̄ : m_A → κ` of `λ`
vanishing on `m_A · m_{A'}`, and `μ̄ ∈ C^2_{A''}` with `μ̄(π x, π y) = (dλ̄)(x, y) = λ̄(xy)`; it
represents `ψ[λ] ∈ Ext^2_{A''}`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 2.2.9, p. 42.
Catalogue: ht-con-explicit-cocycle-description-of-the-map. -/
structure TransgressionCocycle (i : A' →ₐc[κ] A) (π : A →ₐc[κ] A'')
    (l : (Bialgebra.counitAlgHom κ A').CobarCochain 1) where
  /-- The extension `λ̄ : m_A → κ`. -/
  extension : (Bialgebra.counitAlgHom κ A).CobarCochain 1
  extension_comp : extension.compLinearMap (fun _ => i.augmentationIdealMap) = l
  extension_mul (x : (Bialgebra.counitAlgHom κ A).augmentationIdeal)
    (y : (Bialgebra.counitAlgHom κ A').augmentationIdeal) :
    extension ![(Bialgebra.counitAlgHom κ A).augmentationIdealMul x (i.augmentationIdealMap y)] = 0
  /-- The cocycle `μ̄ ∈ C^2_{A''}`. -/
  cocycle : (Bialgebra.counitAlgHom κ A'').CobarCochain 2
  cocycle_comp : cocycle.compLinearMap (fun _ => π.augmentationIdealMap) =
    (Bialgebra.counitAlgHom κ A).cobarDifferential 1 extension

end HopfAlgebra
