import Canon.RepresentationTheory.GeometricLanglands.Satake.Category
import Canon.RingTheory.HopfAlgebra.Reconstruction
import Mathlib.Algebra.Category.CommHopfAlgCat
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Instances.ZMod

universe w u v u₂ v₂ u₃

open CategoryTheory Limits Triangulated MonoidalCategory
open scoped TensorProduct

noncomputable section

/-- A map `a : W → V → V` is jointly continuous, `V` carrying the `Λ`-module topology.
See more: fargues-scholze-geometrization, §VI (chapter introduction), unnumbered.
Catalogue: nt-con-fibre-functor-of-sat-i-g-via-drinfeld-s-lemma. -/
def Module.IsContinuousAction (Λ : Type*) [CommRing Λ] [TopologicalSpace Λ] {W V : Type*}
    [TopologicalSpace W] [AddCommGroup V] [Module Λ V] (a : W → V → V) : Prop :=
  @Continuous (W × V) V (@instTopologicalSpaceProd W V _ (moduleTopology Λ V))
    (moduleTopology Λ V) fun x => a x.1 x.2

namespace ZMod

/-- The positive integers prime to `p`, ordered by divisibility.
See more: fargues-scholze-geometrization, §VI.10, unnumbered (p. 234, prose).
Catalogue: nt-con-completed-satake-category-and-continuous-representations-of. -/
abbrev PrimeToPIndex (p : ℕ) : Type := {n : ℕ // 0 < n ∧ n.Coprime p}

/-- `Ẑ^p = lim_n ℤ/n` (`n > 0` prime to `p`): the compatible families in `∏_n ℤ/n`, with the
subspace topology of the product of discrete rings.
See more: fargues-scholze-geometrization, §VI.10, unnumbered (p. 234, prose).
Catalogue: nt-con-completed-satake-category-and-continuous-representations-of. -/
def primeToPCompletion (p : ℕ) : Subring (∀ n : PrimeToPIndex p, ZMod n.1) where
  carrier := {x | ∀ m n : PrimeToPIndex p, ∀ h : m.1 ∣ n.1, ZMod.castHom h (ZMod m.1) (x n) = x m}
  mul_mem' hx hy m n h := by simp only [Pi.mul_apply, map_mul, hx m n h, hy m n h]
  one_mem' m n h := by simp only [Pi.one_apply, map_one]
  add_mem' hx hy m n h := by simp only [Pi.add_apply, map_add, hx m n h, hy m n h]
  zero_mem' m n h := by simp only [Pi.zero_apply, map_zero]
  neg_mem' hx m n h := by simp only [Pi.neg_apply, map_neg, hx m n h]

/-- `ℤ/n` as a `Ẑ^p`-algebra, through the projection `Ẑ^p → ℤ/n`.
See more: fargues-scholze-geometrization, §VI.10, unnumbered (p. 234, prose).
Catalogue: nt-con-tannaka-dual-group-of-the-satake-category. -/
instance (p : ℕ) (n : PrimeToPIndex p) : Algebra (primeToPCompletion p) (ZMod n.1) :=
  ((Pi.evalRingHom (fun n : PrimeToPIndex p => ZMod n.1) n).comp
    (primeToPCompletion p).subtype).toAlgebra

section

variable (p : ℕ) (n : PrimeToPIndex p) (H : Type*) [CommRing H] [Algebra (primeToPCompletion p) H]

/-- `ℤ/n ⊗_{Ẑ^p} H`, the reduction modulo `n` of a `Ẑ^p`-algebra `H`.
See more: fargues-scholze-geometrization, §VI.10, unnumbered (p. 234, prose).
Catalogue: nt-con-tannaka-dual-group-of-the-satake-category. -/
abbrev PrimeToPReduction : Type _ := ZMod n.1 ⊗[primeToPCompletion p] H

/-- `ℤ/n ⊗_{Ẑ^p} H` is a commutative ring.
See more: fargues-scholze-geometrization, §VI.10, unnumbered (p. 234, prose).
Catalogue: nt-con-tannaka-dual-group-of-the-satake-category. -/
instance PrimeToPReduction.instCommRing : CommRing (PrimeToPReduction p n H) :=
  Algebra.TensorProduct.instCommRing

/-- `ℤ/n ⊗_{Ẑ^p} H` is a `ℤ/n`-algebra through the first factor.
See more: fargues-scholze-geometrization, §VI.10, unnumbered (p. 234, prose).
Catalogue: nt-con-tannaka-dual-group-of-the-satake-category. -/
instance PrimeToPReduction.instAlgebra : Algebra (ZMod n.1) (PrimeToPReduction p n H) :=
  Algebra.TensorProduct.leftAlgebra

end

/-- `ℤ/n ⊗_{Ẑ^p} H` is a Hopf `ℤ/n`-algebra when `H` is a Hopf `Ẑ^p`-algebra (base change).
See more: fargues-scholze-geometrization, §VI.10, unnumbered (p. 234, prose).
Catalogue: nt-con-tannaka-dual-group-of-the-satake-category. -/
instance PrimeToPReduction.instHopfAlgebra {p : ℕ} {n : PrimeToPIndex p} {H : Type*} [CommRing H]
    [HopfAlgebra (primeToPCompletion p) H] : HopfAlgebra (ZMod n.1) (PrimeToPReduction p n H) :=
  inferInstanceAs (HopfAlgebra (ZMod n.1) (ZMod n.1 ⊗[primeToPCompletion p] H))

end ZMod

namespace Rep

variable (Λ : Type u₃) [CommRing Λ] [TopologicalSpace Λ] (W : Type*) [Group W] [TopologicalSpace W]

/-- `Rep_W(Λ)`: continuous representations of `W` on finite projective `Λ`-modules.
See more: fargues-scholze-geometrization, §VI (chapter introduction), unnumbered.
Catalogue: nt-con-fibre-functor-of-sat-i-g-via-drinfeld-s-lemma. -/
def continuousObjects : ObjectProperty (Rep.{u₃} Λ W) := fun V =>
  Module.Finite Λ V ∧ Module.Projective Λ V ∧ Module.IsContinuousAction Λ fun w (v : V) => V.ρ w v

/-- An object of `Rep^{cont}_W(Ẑ^p) = lim_n Rep_W(ℤ/n)` (the pseudo-limit, in strict form):
`V_n ∈ Rep_W(ℤ/n)` for `n > 0` prime to `p`, with `W`-equivariant, `ℤ/n → ℤ/m`-semilinear
reductions `π : V_n → V_m` (`m ∣ n`) that are surjective with kernel `m V_n`, i.e. induce
`ℤ/m ⊗_{ℤ/n} V_n ≅ V_m`, the identity at `m = n` and transitive.
See more: fargues-scholze-geometrization, §VI.10, unnumbered (p. 234, prose).
Catalogue: nt-con-completed-satake-category-and-continuous-representations-of. -/
structure ContinuousSystem (p : ℕ) where
  /-- `V_n`. -/
  obj (n : ZMod.PrimeToPIndex p) : Rep.{0} (ZMod n.1) W
  mem (n : ZMod.PrimeToPIndex p) : continuousObjects (ZMod n.1) W (obj n)
  /-- The reduction `V_n → V_m = V_n ⊗ ℤ/m`. -/
  π {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) : obj n →+ obj m
  π_smul {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) (r : ZMod n.1) (x : obj n) :
    π h (r • x) = ZMod.castHom h (ZMod m.1) r • π h x
  π_equivariant {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) (w : W) (x : obj n) :
    π h ((obj n).ρ w x) = (obj m).ρ w (π h x)
  π_surjective {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) : Function.Surjective (π h)
  π_eq_zero_iff {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) (x : obj n) :
    π h x = 0 ↔ ∃ y : obj n, x = (m.1 : ZMod n.1) • y
  π_refl (n : ZMod.PrimeToPIndex p) (x : obj n) : π (dvd_refl n.1) x = x
  π_trans {l m n : ZMod.PrimeToPIndex p} (h₁ : l.1 ∣ m.1) (h₂ : m.1 ∣ n.1) (x : obj n) :
    π (h₁.trans h₂) x = π h₁ (π h₂ x)

/-- Morphisms of `Rep^{cont}_W(Ẑ^p)`: families of maps of representations commuting with the
reductions.
See more: fargues-scholze-geometrization, §VI.10, unnumbered (p. 234, prose).
Catalogue: nt-con-completed-satake-category-and-continuous-representations-of. -/
instance (p : ℕ) : Category (ContinuousSystem W p) where
  Hom V V' := {f : ∀ n, V.obj n ⟶ V'.obj n //
    ∀ {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) (x : V.obj n),
      V'.π h ((f n).hom x) = (f m).hom (V.π h x)}
  id V := ⟨fun n => 𝟙 _, fun _ _ => rfl⟩
  comp f g := ⟨fun n => f.1 n ≫ g.1 n, fun h x => by
    change _ = (g.1 _).hom ((f.1 _).hom _)
    rw [← f.2 h x, ← g.2 h]
    rfl⟩
  id_comp f := Subtype.ext (funext fun _ => Category.id_comp _)
  comp_id f := Subtype.ext (funext fun _ => Category.comp_id _)
  assoc f g h := Subtype.ext (funext fun _ => Category.assoc _ _ _)

variable {W} in
/-- Base change `ℤ/m ⊗_{ℤ/n} − : Rep_W(ℤ/n) → Rep_W(ℤ/m)` along `ℤ/n → ℤ/m` (`m ∣ n`), `W` acting
on the second factor.
See more: fargues-scholze-geometrization, §VI.10, unnumbered (p. 234, prose).
Catalogue: nt-con-completed-satake-category-and-continuous-representations-of. -/
def zmodBaseChange {m n : ℕ} (h : m ∣ n) : Rep.{0} (ZMod n) W ⥤ Rep.{0} (ZMod m) W :=
  letI := (ZMod.castHom h (ZMod m)).toAlgebra
  { obj V := Rep.of (X := ZMod m ⊗[ZMod n] V)
      { toFun w := (V.ρ w).baseChange (ZMod m)
        map_one' := by ext; simp only [map_one, LinearMap.baseChange_one,
            TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
            LinearMap.coe_restrictScalars, Module.End.one_apply]
        map_mul' _ _ := by ext; simp only [map_mul, TensorProduct.AlgebraTensorModule.curry_apply,
            TensorProduct.curry_apply, LinearMap.coe_restrictScalars, LinearMap.baseChange_tmul,
            Module.End.mul_apply]}
    map f := Rep.ofHom
      { toLinearMap := f.hom.toLinearMap.baseChange (ZMod m)
        isIntertwining' w := by ext; simp only [MonoidHom.coe_mk, OneHom.coe_mk,
            TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_comp,
            TensorProduct.curry_apply, LinearMap.coe_comp, LinearMap.coe_restrictScalars,
            Function.comp_apply, LinearMap.baseChange_tmul,
            Representation.IntertwiningMap.coe_toLinearMap, hom_comm_apply]}
    map_id _ := by ext; exact (Rep.id_apply _ _).symm
    map_comp _ _ := by ext; rfl }

variable {W} in
/-- The map `V → ℤ/m ⊗_{ℤ/n} V`, `x ↦ 1 ⊗ x`, of base change along `ℤ/n → ℤ/m` (`m ∣ n`).
See more: fargues-scholze-geometrization, §VI.10, unnumbered (p. 234, prose).
Catalogue: nt-con-completed-satake-category-and-continuous-representations-of. -/
def zmodBaseChangeUnit {m n : ℕ} (h : m ∣ n) (V : Rep.{0} (ZMod n) W) :
    V →+ (zmodBaseChange h).obj V :=
  letI := (ZMod.castHom h (ZMod m)).toAlgebra
  (TensorProduct.mk (ZMod n) (ZMod m) V 1).toAddMonoidHom

end Rep

variable {Λ : Type u₃} [CommRing Λ] {W : Type*} [Group W] {H : Type u₃} [CommRing H]
  [HopfAlgebra Λ H]

namespace HopfAlgebra

/-- A representation of `Spec H ⋊ W` internal to `Rep_W(Λ)`: `V ∈ Rep_W(Λ)` with a coassociative,
counital right coaction `V → V ⊗ H` that is `W`-equivariant (`W` acting on `H` by `act`).
See more: fargues-scholze-geometrization, §VI.10, unnumbered (prose applying Proposition VI.10.2).
Catalogue: nt-con-fusion-hopf-algebras-h-i-g. -/
structure EquivariantComodule (act : W →* (H ≃ₐ[Λ] H)) where
  /-- The underlying representation. -/
  V : Rep.{u₃} Λ W
  /-- The coassociative, counital right `H`-coaction `V → V ⊗ H`. -/
  comodule : RightComodule Λ H V
  equivariant (w : W) :
    comodule.coact ∘ₗ V.ρ w = TensorProduct.map (V.ρ w) (act w).toLinearMap ∘ₗ comodule.coact

namespace EquivariantComodule

variable {act : W →* (H ≃ₐ[Λ] H)}

/-- Morphisms: `W`-equivariant maps commuting with the coactions.
See more: fargues-scholze-geometrization, §VI.10, unnumbered (prose applying Proposition VI.10.2).
Catalogue: nt-con-fusion-hopf-algebras-h-i-g. -/
instance : Category (EquivariantComodule act) where
  Hom M N := {f : M.V ⟶ N.V //
    N.comodule.coact ∘ₗ f.hom.toLinearMap = f.hom.toLinearMap.rTensor H ∘ₗ M.comodule.coact}
  id M := ⟨𝟙 M.V, by
    rw [show (𝟙 M.V : M.V ⟶ M.V).hom.toLinearMap = LinearMap.id from rfl, LinearMap.rTensor_id]
    rfl⟩
  comp f g := ⟨f.1 ≫ g.1, by
    rw [show (f.1 ≫ g.1).hom.toLinearMap = g.1.hom.toLinearMap ∘ₗ f.1.hom.toLinearMap from rfl,
      LinearMap.rTensor_comp]
    simp only [← LinearMap.comp_assoc, g.2]
    simp only [LinearMap.comp_assoc, f.2]⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

variable (act) in
/-- The underlying representation of an equivariant comodule.
See more: fargues-scholze-geometrization, §VI.10, unnumbered (prose applying Proposition VI.10.2).
Catalogue: nt-con-fusion-hopf-algebras-h-i-g. -/
def forget : EquivariantComodule act ⥤ Rep.{u₃} Λ W where
  obj M := M.V
  map f := f.1

/-- The tensor product `M ⊗ N` of `Rep(Spec H ⋊ W)`: the representation `M ⊗ N`, coaction
`m ⊗ n ↦ Σ (m_i ⊗ n_j) ⊗ a_i b_j` through the multiplication of `H`.
See more: fargues-scholze-geometrization, §VI.10, unnumbered (prose applying Proposition VI.10.2).
Catalogue: nt-con-fusion-hopf-algebras-h-i-g. -/
def tensorObj (M N : EquivariantComodule act) : EquivariantComodule act where
  V := M.V ⊗ N.V
  comodule :=
    { coact := Bialgebra.tensorCoaction M.comodule.coact N.comodule.coact
      coassoc := by
        let G : (M.V ⊗[Λ] H) ⊗[Λ] (N.V ⊗[Λ] H) →ₗ[Λ] (M.V ⊗[Λ] N.V) ⊗[Λ] H :=
          (LinearMap.mul' Λ H).lTensor _ ∘ₗ
            (TensorProduct.tensorTensorTensorComm Λ M.V H N.V H).toLinearMap
        let Ψ : (M.V ⊗[Λ] (H ⊗[Λ] H)) ⊗[Λ] (N.V ⊗[Λ] (H ⊗[Λ] H)) →ₗ[Λ]
            (M.V ⊗[Λ] N.V) ⊗[Λ] (H ⊗[Λ] H) :=
          (LinearMap.mul' Λ (H ⊗[Λ] H)).lTensor _ ∘ₗ
            (TensorProduct.tensorTensorTensorComm Λ M.V (H ⊗[Λ] H) N.V (H ⊗[Λ] H)).toLinearMap
        have hA : ∀ x y, (TensorProduct.assoc Λ _ H H)
            ((G ∘ₗ TensorProduct.map M.comodule.coact N.comodule.coact).rTensor H (G (x ⊗ₜ y))) =
            Ψ ((TensorProduct.assoc Λ M.V H H (M.comodule.coact.rTensor H x)) ⊗ₜ
              (TensorProduct.assoc Λ N.V H H (N.comodule.coact.rTensor H y))) := by
          intro x y
          induction x using TensorProduct.induction_on with
          | zero => simp only [TensorProduct.zero_tmul, map_zero]
          | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
          | tmul m a =>
            induction y using TensorProduct.induction_on with
            | zero => simp only [TensorProduct.tmul_zero, map_zero, LinearMap.rTensor_tmul]
            | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
            | tmul n c =>
              simp only [G, Ψ, LinearMap.comp_apply, LinearEquiv.coe_coe,
                TensorProduct.tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul,
                LinearMap.mul'_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul]
              induction M.comodule.coact m using TensorProduct.induction_on with
              | zero => simp only [TensorProduct.zero_tmul, map_zero]
              | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
              | tmul m' a' =>
                induction N.comodule.coact n using TensorProduct.induction_on with
                | zero => simp only [TensorProduct.tmul_zero, map_zero, TensorProduct.zero_tmul,
                    TensorProduct.assoc_tmul]
                | add y y' hy hy' =>
                  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hy, hy']
                | tmul n' c' =>
                  simp only [TensorProduct.tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul,
                      LinearMap.mul'_apply, TensorProduct.assoc_tmul,
                      Algebra.TensorProduct.tmul_mul_tmul]
        have hB : ∀ x y, (Coalgebra.comul (R := Λ) (A := H)).lTensor _ (G (x ⊗ₜ y)) =
            Ψ ((Coalgebra.comul (R := Λ) (A := H)).lTensor M.V x ⊗ₜ
              (Coalgebra.comul (R := Λ) (A := H)).lTensor N.V y) := by
          intro x y
          induction x using TensorProduct.induction_on with
          | zero => simp only [TensorProduct.zero_tmul, map_zero]
          | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
          | tmul m a =>
            induction y using TensorProduct.induction_on with
            | zero => simp only [TensorProduct.tmul_zero, map_zero, LinearMap.lTensor_tmul]
            | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
            | tmul n c =>
              simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
                  TensorProduct.tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul,
                  LinearMap.mul'_apply, Bialgebra.comul_mul, G, Ψ]
        refine TensorProduct.ext' fun m n => ?_
        have e := hA (M.comodule.coact m) (N.comodule.coact n)
        simp only [Bialgebra.tensorCoaction, LinearMap.comp_apply, TensorProduct.map_tmul] at e ⊢
        erw [e, LinearMap.congr_fun M.comodule.coassoc m, LinearMap.congr_fun N.comodule.coassoc n]
        exact (hB _ _).symm
      coact_counit := by
        let G : (M.V ⊗[Λ] H) ⊗[Λ] (N.V ⊗[Λ] H) →ₗ[Λ] (M.V ⊗[Λ] N.V) ⊗[Λ] H :=
          (LinearMap.mul' Λ H).lTensor _ ∘ₗ
            (TensorProduct.tensorTensorTensorComm Λ M.V H N.V H).toLinearMap
        have hC : ∀ x y, TensorProduct.rid Λ _
            ((Coalgebra.counit (R := Λ) (A := H)).lTensor _ (G (x ⊗ₜ y))) =
            TensorProduct.rid Λ M.V ((Coalgebra.counit (R := Λ) (A := H)).lTensor _ x) ⊗ₜ
              TensorProduct.rid Λ N.V ((Coalgebra.counit (R := Λ) (A := H)).lTensor _ y) := by
          intro x y
          induction x using TensorProduct.induction_on with
          | zero => simp only [TensorProduct.zero_tmul, map_zero]
          | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
          | tmul m a =>
            induction y using TensorProduct.induction_on with
            | zero => simp only [TensorProduct.tmul_zero, map_zero, LinearMap.lTensor_tmul,
                TensorProduct.rid_tmul]
            | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
            | tmul n c =>
              simp only [G, LinearMap.comp_apply, LinearEquiv.coe_coe,
                TensorProduct.tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul,
                LinearMap.mul'_apply, TensorProduct.rid_tmul, Bialgebra.counit_mul]
              rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm]
        refine TensorProduct.ext' fun m n => ?_
        have e := hC (M.comodule.coact m) (N.comodule.coact n)
        simp only [Bialgebra.tensorCoaction, LinearMap.comp_apply, TensorProduct.map_tmul,
          LinearMap.id_apply] at e ⊢
        erw [e, LinearMap.congr_fun M.comodule.coact_counit m,
          LinearMap.congr_fun N.comodule.coact_counit n]
        rfl }
  equivariant w := by
    let G : (M.V ⊗[Λ] H) ⊗[Λ] (N.V ⊗[Λ] H) →ₗ[Λ] (M.V ⊗[Λ] N.V) ⊗[Λ] H :=
      (LinearMap.mul' Λ H).lTensor _ ∘ₗ
        (TensorProduct.tensorTensorTensorComm Λ M.V H N.V H).toLinearMap
    have hD : ∀ x y,
        G (TensorProduct.map (M.V.ρ w) (act w).toLinearMap x ⊗ₜ
          TensorProduct.map (N.V.ρ w) (act w).toLinearMap y) =
        TensorProduct.map (TensorProduct.map (M.V.ρ w) (N.V.ρ w)) (act w).toLinearMap
          (G (x ⊗ₜ y)) := by
      intro x y
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.zero_tmul]
      | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
      | tmul m a =>
        induction y using TensorProduct.induction_on with
        | zero => simp only [TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply, map_zero,
            TensorProduct.tmul_zero]
        | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
        | tmul n c =>
          simp only [TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply, LinearMap.coe_comp,
              LinearEquiv.coe_coe, Function.comp_apply, TensorProduct.tensorTensorTensorComm_tmul,
              LinearMap.lTensor_tmul, LinearMap.mul'_apply, map_mul, G]
    refine TensorProduct.ext' fun m n => ?_
    have e := hD (M.comodule.coact m) (N.comodule.coact n)
    have hm := LinearMap.congr_fun (M.equivariant w) m
    have hn := LinearMap.congr_fun (N.equivariant w) n
    simp only [LinearMap.comp_apply] at hm hn
    simp only [Bialgebra.tensorCoaction, LinearMap.comp_apply, TensorProduct.map_tmul,
      Rep.tensor_ρ] at e ⊢
    erw [TensorProduct.map_tmul, hm, hn]
    exact e

variable (act) in
/-- The unit `Λ` of `Rep(Spec H ⋊ W)`: the trivial representation, coaction `v ↦ v ⊗ 1`.
See more: fargues-scholze-geometrization, §VI.10, unnumbered (prose applying Proposition VI.10.2).
Catalogue: nt-con-fusion-hopf-algebras-h-i-g. -/
def tensorUnitObj : EquivariantComodule act where
  V := 𝟙_ (Rep.{u₃} Λ W)
  comodule :=
    { coact := (TensorProduct.mk Λ Λ H).flip 1
      coassoc := by ext; simp only [Rep.tensorUnit_V, LinearMap.rTensor_comp_flip_mk,
          LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.flip_apply,
          TensorProduct.mk_apply, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
          Bialgebra.comul_one, Algebra.TensorProduct.one_def]
      coact_counit := by ext; simp only [Rep.tensorUnit_V, LinearMap.coe_comp, LinearEquiv.coe_coe,
          Function.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.lTensor_tmul,
          Bialgebra.counit_one, TensorProduct.rid_tmul, smul_eq_mul, mul_one, LinearMap.id_coe,
          id_eq] }
  equivariant w := by ext; simp only [Rep.tensorUnit_V, Rep.tensorUnit_ρ,
      Representation.isTrivial_def, LinearMap.comp_id, LinearMap.flip_apply, TensorProduct.mk_apply,
      LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
      AlgEquiv.toLinearMap_apply, map_one]

end EquivariantComodule

variable (Λ W) [TopologicalSpace Λ] [TopologicalSpace W] in
/-- `Rep(Spec H ⋊ W)` internal to `Rep_W(Λ)`: the equivariant comodules whose underlying
representation is in `Rep_W(Λ)`.
See more: fargues-scholze-geometrization, §VI.10, unnumbered (p. 234, prose).
Catalogue: nt-con-tannaka-dual-group-of-the-satake-category. -/
abbrev ContinuousComodule (act : W →* (H ≃ₐ[Λ] H)) : Type _ :=
  ((Rep.continuousObjects Λ W).inverseImage (EquivariantComodule.forget act)).FullSubcategory

end HopfAlgebra

/-- `H^i(X) = τ^{≥i}τ^{≤i}(X)[i]`, the `i`-th cohomology object of `X` for `t`, in the heart.
See more: fargues-scholze-geometrization, Definition/Proposition VI.7.10.
Catalogue: nt-con-fibre-functor-of-the-geometric-satake-equivalence. -/
def CategoryTheory.Triangulated.TStructure.cohomology {𝒞 : Type u} [Category.{v} 𝒞]
    [Preadditive 𝒞] [HasZeroObject 𝒞] [HasShift 𝒞 ℤ] [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive]
    [Pretriangulated 𝒞] (t : TStructure 𝒞) (i : ℤ) : 𝒞 ⥤ 𝒞 :=
  t.truncGELE i i ⋙ shiftFunctor 𝒞 i

namespace AlgebraicGeometry.Perfectoid.PerfdData

variable {C : Type u} [Category.{v} C] {P : PerfdData.{u, v, w} C}
  {sm : CohomologicalSmoothness C} {D : (Cᵒᵖ ⥤ Cat.{v, v}) → Type u₂} [∀ X, Category.{v₂} (D X)]

variable (T : P.SheafTheory sm D) [∀ X, MonoidalCategory (D X)]
  [∀ X, Preadditive (D X)] [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]
  (std : ∀ X, TStructure (D X)) {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N]
  {R : RootPairing ι ℤ M N} (b : R.Base)

variable [∀ X, HasCoproductsOfShape ℤ (D X)]

/-- A tower `(Sat_G(ℤ/n))_n` (`n > 0` prime to `p`) of monoidal categories with the base changes
`ℤ/n → ℤ/m` (`m ∣ n`), a pseudo-functor on the divisibility poset (unit and associativity
coherence), and the fibre functors `F_n : Sat_G(ℤ/n) → Rep_W(ℤ/n)`. These are exact (they preserve
finite limits and finite colimits), faithful and conservative, monoidal (natural
`F_n(A ⊗ B) ≅ F_n(A) ⊗ F_n(B)` and `F_n(𝟙) ≅ ℤ/n`) and compatible with base change
(`F_m(A ⊗ ℤ/m) ≅ ℤ/m ⊗_{ℤ/n} F_n(A)`, coherently with the unit and composition of the tower: the
reductions `x ↦ 1 ⊗ x` are the identity at `m = n` and transitive). A morphism of `Sat_G(ℤ/n)` has a
kernel if the kernel of its image under `F_n` is a direct summand, and likewise for cokernels; as the
categories carry no addition here, this is said of the equalizer and the coequalizer of two
morphisms. The symmetry of the tensor product is not part of the structure.
See more: fargues-scholze-geometrization, Definition/Proposition VI.7.10 (the fibre functors).
See more: fargues-scholze-geometrization, §VI.10, unnumbered (p. 234, prose).
Catalogue: nt-con-completed-satake-category-and-continuous-representations-of. -/
structure SatakeTower (p : ℕ) (W : Type*) [Group W] [TopologicalSpace W]
    (sat : ZMod.PrimeToPIndex p → Type u₂) [∀ n, Category.{v₂} (sat n)]
    [∀ n, MonoidalCategory (sat n)] where
  /-- `− ⊗ ℤ/m`. -/
  red {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) : sat n ⥤ sat m
  /-- `− ⊗_{ℤ/n} ℤ/n ≅ 𝟭`. -/
  redId (n : ZMod.PrimeToPIndex p) : red (dvd_refl n.1) ≅ 𝟭 _
  /-- `− ⊗_{ℤ/n} ℤ/l ≅ (− ⊗_{ℤ/n} ℤ/m) ⊗_{ℤ/m} ℤ/l`. -/
  redComp {l m n : ZMod.PrimeToPIndex p} (h₁ : l.1 ∣ m.1) (h₂ : m.1 ∣ n.1) :
    red (h₁.trans h₂) ≅ red h₂ ⋙ red h₁
  redComp_redId_left {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) (X : sat n) :
    (redComp (dvd_refl m.1) h).hom.app X ≫ (redId m).hom.app ((red h).obj X) = 𝟙 _
  redComp_redId_right {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) (X : sat n) :
    (redComp h (dvd_refl n.1)).hom.app X ≫ (red h).map ((redId n).hom.app X) = 𝟙 _
  redComp_assoc {k l m n : ZMod.PrimeToPIndex p} (h₁ : k.1 ∣ l.1) (h₂ : l.1 ∣ m.1)
    (h₃ : m.1 ∣ n.1) (X : sat n) :
    (redComp (h₁.trans h₂) h₃).hom.app X ≫ (redComp h₁ h₂).hom.app ((red h₃).obj X) =
      (redComp h₁ (h₂.trans h₃)).hom.app X ≫ (red h₁).map ((redComp h₂ h₃).hom.app X)
  /-- The fibre functor of `Sat_G(ℤ/n)`. -/
  fibre (n : ZMod.PrimeToPIndex p) : sat n ⥤ (Rep.continuousObjects (ZMod n.1) W).FullSubcategory
  /-- `F_n` is faithful. -/
  fibre_faithful (n : ZMod.PrimeToPIndex p) : (fibre n).Faithful
  /-- `F_n` is conservative. -/
  fibre_reflectsIsomorphisms (n : ZMod.PrimeToPIndex p) : (fibre n).ReflectsIsomorphisms
  /-- `F_n` is left exact. -/
  fibre_preservesFiniteLimits (n : ZMod.PrimeToPIndex p) : PreservesFiniteLimits (fibre n)
  /-- `F_n` is right exact. -/
  fibre_preservesFiniteColimits (n : ZMod.PrimeToPIndex p) : PreservesFiniteColimits (fibre n)
  /-- Two morphisms have an equalizer if that of their images is a direct summand. -/
  hasEqualizer (n : ZMod.PrimeToPIndex p) {A B : sat n} (f g : A ⟶ B)
    (hfg : IsSplitMono (equalizer.ι ((fibre n).map f).hom ((fibre n).map g).hom)) : HasEqualizer f g
  /-- Two morphisms have a coequalizer if that of their images is a direct summand. -/
  hasCoequalizer (n : ZMod.PrimeToPIndex p) {A B : sat n} (f g : A ⟶ B)
    (hfg : IsSplitEpi (coequalizer.π ((fibre n).map f).hom ((fibre n).map g).hom)) :
    HasCoequalizer f g
  /-- `F_n(A ⊗ B) ≅ F_n(A) ⊗ F_n(B)`. -/
  fibreTensor (n : ZMod.PrimeToPIndex p) (A B : sat n) :
    ((fibre n).obj (A ⊗ B)).obj ≅ ((fibre n).obj A).obj ⊗ ((fibre n).obj B).obj
  fibreTensor_natural (n : ZMod.PrimeToPIndex p) {A A' B B' : sat n} (f : A ⟶ A') (g : B ⟶ B') :
    ((fibre n).map (f ⊗ₘ g)).hom ≫ (fibreTensor n A' B').hom =
      (fibreTensor n A B).hom ≫ (((fibre n).map f).hom ⊗ₘ ((fibre n).map g).hom)
  /-- `F_n(𝟙) ≅ ℤ/n`. -/
  fibreUnit (n : ZMod.PrimeToPIndex p) : ((fibre n).obj (𝟙_ (sat n))).obj ≅ 𝟙_ (Rep (ZMod n.1) W)
  /-- `F_m(A ⊗ ℤ/m) ≅ ℤ/m ⊗_{ℤ/n} F_n(A)`. -/
  fibreRed {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) :
    red h ⋙ fibre m ⋙ ObjectProperty.ι _ ≅ fibre n ⋙ ObjectProperty.ι _ ⋙ Rep.zmodBaseChange h
  fibreRed_refl (n : ZMod.PrimeToPIndex p) (A : sat n) (x : ((fibre n).obj A).obj) :
    ((fibreRed (dvd_refl n.1)).inv.app A).hom
        (Rep.zmodBaseChangeUnit (dvd_refl n.1) ((fibre n).obj A).obj x) =
      ((fibre n).map ((redId n).inv.app A)).hom.hom x
  fibreRed_trans {l m n : ZMod.PrimeToPIndex p} (h₁ : l.1 ∣ m.1) (h₂ : m.1 ∣ n.1) (A : sat n)
      (x : ((fibre n).obj A).obj) :
    ((fibre l).map ((redComp h₁ h₂).hom.app A)).hom.hom
        (((fibreRed (h₁.trans h₂)).inv.app A).hom
          (Rep.zmodBaseChangeUnit (h₁.trans h₂) ((fibre n).obj A).obj x)) =
      ((fibreRed h₁).inv.app ((red h₂).obj A)).hom
        (Rep.zmodBaseChangeUnit h₁ ((fibre m).obj ((red h₂).obj A)).obj
          (((fibreRed h₂).inv.app A).hom (Rep.zmodBaseChangeUnit h₂ ((fibre n).obj A).obj x)))

namespace SatakeTower

variable {p : ℕ} {W : Type*} [Group W] [TopologicalSpace W]
  {sat : ZMod.PrimeToPIndex p → Type u₂} [∀ n, Category.{v₂} (sat n)]
  [∀ n, MonoidalCategory (sat n)] (S : SatakeTower p W sat)

/-- An object of `Ŝat_G(Ẑ^p) = lim_n Sat_G(ℤ/n)` (pseudo-limit): `A_n` with `A_n ⊗ ℤ/m ≅ A_m`,
normalised at `m = n` and satisfying the cocycle condition.
See more: fargues-scholze-geometrization, §VI.10, unnumbered (p. 234, prose).
Catalogue: nt-con-completed-satake-category-and-continuous-representations-of. -/
structure Completed where
  /-- `A_n`. -/
  obj (n : ZMod.PrimeToPIndex p) : sat n
  /-- `A_n ⊗ ℤ/m ≅ A_m`. -/
  iso {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) : (S.red h).obj (obj n) ≅ obj m
  iso_refl (n : ZMod.PrimeToPIndex p) : iso (dvd_refl n.1) = (S.redId n).app (obj n)
  cocycle {l m n : ZMod.PrimeToPIndex p} (h₁ : l.1 ∣ m.1) (h₂ : m.1 ∣ n.1) :
    (S.redComp h₁ h₂).hom.app (obj n) ≫ (S.red h₁).map (iso h₂).hom ≫ (iso h₁).hom =
      (iso (h₁.trans h₂)).hom

/-- Morphisms of `Ŝat_G(Ẑ^p)`: families `A_n → B_n` compatible with the isomorphisms.
See more: fargues-scholze-geometrization, §VI.10, unnumbered (p. 234, prose).
Catalogue: nt-con-completed-satake-category-and-continuous-representations-of. -/
instance : Category S.Completed where
  Hom A B := {f : ∀ n, A.obj n ⟶ B.obj n // ∀ {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1),
    (S.red h).map (f n) ≫ (B.iso h).hom = (A.iso h).hom ≫ f m}
  id A := ⟨fun n => 𝟙 _, fun h => by
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨fun n => f.1 n ≫ g.1 n, fun h => by
    dsimp only
    rw [CategoryTheory.Functor.map_comp, Category.assoc, g.2 h, reassoc_of% f.2 h]⟩
  id_comp f := Subtype.ext (funext fun _ => Category.id_comp _)
  comp_id f := Subtype.ext (funext fun _ => Category.comp_id _)
  assoc f g h := Subtype.ext (funext fun _ => Category.assoc _ _ _)

/-- The fibre functor `Ŝat_G(Ẑ^p) → Rep^{cont}_W(Ẑ^p) = lim_n Rep_W(ℤ/n)`, the limit of the
levelwise fibre functors: its level `n` is the fibre functor of `Sat_G(ℤ/n)` at `A_n`, naturally and
`W`-equivariantly, and its reductions are those of the tower (`fibreRed` and `A.iso`).
See more: fargues-scholze-geometrization, §VI.10, unnumbered (p. 234, prose).
Catalogue: nt-con-completed-satake-category-and-continuous-representations-of. -/
structure CompletedFibreFunctor where
  /-- `F̂`. -/
  functor : S.Completed ⥤ Rep.ContinuousSystem W p
  /-- `F̂(A)_n ≅ F_n(A_n)` in `Rep_W(ℤ/n)`. -/
  reduction (A : S.Completed) (n : ZMod.PrimeToPIndex p) :
    (functor.obj A).obj n ≅ ((S.fibre n).obj (A.obj n)).obj
  reduction_naturality {A B : S.Completed} (f : A ⟶ B) (n : ZMod.PrimeToPIndex p) :
    (functor.map f).1 n ≫ (reduction B n).hom = (reduction A n).hom ≫ ((S.fibre n).map (f.1 n)).hom
  /-- The reduction `F̂(A)_n → F̂(A)_m` is
  `F_n(A_n) → ℤ/m ⊗ F_n(A_n) ≅ F_m(A_n ⊗ ℤ/m) ≅ F_m(A_m)`. -/
  reduction_π (A : S.Completed) {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1)
      (x : (functor.obj A).obj n) :
    (reduction A m).hom.hom ((functor.obj A).π h x) =
      ((S.fibre m).map (A.iso h).hom).hom.hom (((S.fibreRed h).inv.app (A.obj n)).hom
        (Rep.zmodBaseChangeUnit h ((S.fibre n).obj (A.obj n)).obj ((reduction A n).hom.hom x)))

/-- The comparison `c : V ≅ F_n(A) → F_m(A ⊗ ℤ/m) ≅ V'` (`m ∣ n`),
`v ↦ e_m⁻¹(fibreRed⁻¹(1 ⊗ e_n v))`, through which a levelwise reconstruction commutes with the
reductions.
See more: fargues-scholze-geometrization, §VI.10, unnumbered (p. 234, prose).
Catalogue: nt-con-tannaka-dual-group-of-the-satake-category. -/
def redComparison {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) (A : sat n)
    {V : Rep.{0} (ZMod n.1) W} {V' : Rep.{0} (ZMod m.1) W} (eₙ : V ≅ ((S.fibre n).obj A).obj)
    (eₘ : V' ≅ ((S.fibre m).obj ((S.red h).obj A)).obj) : V → V' := fun v =>
  eₘ.inv.hom (((S.fibreRed h).inv.app A).hom
    (Rep.zmodBaseChangeUnit h ((S.fibre n).obj A).obj (eₙ.hom.hom v)))

variable {S}

/-- The Tannaka dual group of `Ŝat_G(Ẑ^p)`, `Ǧ = Spec H_G` over `Ẑ^p`: a commutative Hopf
`Ẑ^p`-algebra with a continuous `W`-action by Hopf automorphisms such that, at every level `n`,
`Sat_G(ℤ/n) ≃ Rep(Spec (ℤ/n ⊗ H_G))` internal to `Rep_W(ℤ/n)`, over the fibre functor, as tensor
categories: `⊗` and `𝟙` go to `⊗` and `ℤ/n` of comodules, over the tensor structure of `F_n`.
`H_G` is the reconstruction from `Ŝat_G(Ẑ^p)`: `ℤ/n ⊗ H_G` is spanned by matrix coefficients (the
coend), the equivalences commute with the reductions, and `H_G` is torsion-free and separated
(no component invisible modulo every `n`).
See more: fargues-scholze-geometrization, §VI.10, unnumbered (p. 234, prose).
Catalogue: nt-con-tannaka-dual-group-of-the-satake-category. -/
structure TannakaDualGroup (S : SatakeTower p W sat) where
  /-- `H_G`. -/
  H : Type
  [commRing : CommRing H]
  [hopfAlgebra : HopfAlgebra (ZMod.primeToPCompletion p) H]
  /-- The `W`-action. -/
  act : W →* (H ≃ₐ[ZMod.primeToPCompletion p] H)
  comul_act (w : W) : (Coalgebra.comul (R := ZMod.primeToPCompletion p) (A := H)) ∘ₗ
    (act w).toLinearMap = TensorProduct.map (act w).toLinearMap (act w).toLinearMap ∘ₗ
      Coalgebra.comul
  continuous_act : Module.IsContinuousAction (ZMod.primeToPCompletion p) fun w (h : H) => act w h
  /-- The `W`-action on `ℤ/n ⊗ H_G`. -/
  actMod (n : ZMod.PrimeToPIndex p) :
    W →* (ZMod.PrimeToPReduction p n H ≃ₐ[ZMod n.1] ZMod.PrimeToPReduction p n H)
  actMod_tmul (n : ZMod.PrimeToPIndex p) (w : W) (x : H) :
    actMod n w (1 ⊗ₜ x) = 1 ⊗ₜ act w x
  /-- `Sat_G(ℤ/n) ≃ Rep(Spec (ℤ/n ⊗ H_G))`. -/
  equivalence (n : ZMod.PrimeToPIndex p) :
    sat n ≌ HopfAlgebra.ContinuousComodule (ZMod n.1) W (actMod n)
  /-- The comodule attached to `A` has underlying representation `F_n(A)`. -/
  iso (n : ZMod.PrimeToPIndex p) : (equivalence n).functor ⋙ ObjectProperty.ι _ ⋙
      HopfAlgebra.EquivariantComodule.forget (actMod n) ≅ S.fibre n ⋙ ObjectProperty.ι _
  /-- The comodule of `A ⊗ B` is the tensor product of the comodules of `A` and `B`. -/
  tensorIso (n : ZMod.PrimeToPIndex p) (A B : sat n) :
    ((equivalence n).functor.obj (A ⊗ B)).obj ≅ HopfAlgebra.EquivariantComodule.tensorObj
      ((equivalence n).functor.obj A).obj ((equivalence n).functor.obj B).obj
  /-- `tensorIso` lies over `F_n(A ⊗ B) ≅ F_n(A) ⊗ F_n(B)`. -/
  tensorIso_hom (n : ZMod.PrimeToPIndex p) (A B : sat n) :
    (tensorIso n A B).hom.1 = (iso n).hom.app (A ⊗ B) ≫ (S.fibreTensor n A B).hom ≫
      ((iso n).inv.app A ⊗ₘ (iso n).inv.app B)
  /-- The comodule of `𝟙` is `ℤ/n`. -/
  unitIso (n : ZMod.PrimeToPIndex p) : ((equivalence n).functor.obj (𝟙_ (sat n))).obj ≅
    HopfAlgebra.EquivariantComodule.tensorUnitObj (actMod n)
  /-- `unitIso` lies over `F_n(𝟙) ≅ ℤ/n`. -/
  unitIso_hom (n : ZMod.PrimeToPIndex p) :
    (unitIso n).hom.1 = (iso n).hom.app (𝟙_ (sat n)) ≫ (S.fibreUnit n).hom
  /-- `H_G` has no `n`-torsion (`n > 0` prime to `p`). -/
  torsionFree (n : ZMod.PrimeToPIndex p) (x : H) (hx : n.1 • x = 0) : x = 0
  /-- `H_G` is separated: an element vanishing in every `ℤ/n ⊗ H_G` is `0`. -/
  separated (x : H)
    (hx : ∀ n : ZMod.PrimeToPIndex p, (1 : ZMod n.1) ⊗ₜ[ZMod.primeToPCompletion p] x = 0) : x = 0
  /-- `ℤ/n ⊗ H_G` is spanned by the matrix coefficients of the comodules of `Sat_G(ℤ/n)`. -/
  span_matrixElement (n : ZMod.PrimeToPIndex p) :
    Submodule.span (ZMod n.1) {a | ∃ (A : sat n)
      (f : Module.Dual (ZMod n.1) ((equivalence n).functor.obj A).obj.V)
      (v : ((equivalence n).functor.obj A).obj.V),
      a = ((equivalence n).functor.obj A).obj.comodule.matrixElement f v} = ⊤
  /-- The equivalences commute with the reductions: `c : V_n(A) ≅ F_n(A) → F_m(A ⊗ ℤ/m) ≅
  V_m(A ⊗ ℤ/m)` (`redComparison`, through `fibreRed`) intertwines the coactions, over
  `ℤ/n ⊗ H_G → ℤ/m ⊗ H_G`. -/
  equivalence_red {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) (A : sat n) :
    ∃ Φ : ((equivalence n).functor.obj A).obj.V ⊗[ZMod n.1] ZMod.PrimeToPReduction p n H →+
        ((equivalence m).functor.obj ((S.red h).obj A)).obj.V ⊗[ZMod m.1]
          ZMod.PrimeToPReduction p m H,
      (∀ v (r : ZMod n.1) (a : H),
        Φ (v ⊗ₜ[ZMod n.1] (r ⊗ₜ[ZMod.primeToPCompletion p] a)) =
          S.redComparison h A ((iso n).app A) ((iso m).app ((S.red h).obj A)) v ⊗ₜ[ZMod m.1]
            (ZMod.castHom h (ZMod m.1) r ⊗ₜ[ZMod.primeToPCompletion p] a)) ∧
      ∀ v, ((equivalence m).functor.obj ((S.red h).obj A)).obj.comodule.coact
          (S.redComparison h A ((iso n).app A) ((iso m).app ((S.red h).obj A)) v) =
        Φ (((equivalence n).functor.obj A).obj.comodule.coact v)

attribute [instance] TannakaDualGroup.commRing TannakaDualGroup.hopfAlgebra

/-- `Ǧ = Spec H_G`, the affine group scheme over `Ẑ^p` (Mathlib's `hopfSpec`).
See more: fargues-scholze-geometrization, §VI.10, unnumbered (p. 234, prose).
Catalogue: nt-con-tannaka-dual-group-of-the-satake-category. -/
def TannakaDualGroup.dualGroup (G : TannakaDualGroup S) :
    Grp (Over (Spec (CommRingCat.of (ZMod.primeToPCompletion p)))) :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of (ZMod.primeToPCompletion p))).obj
    (Opposite.op (CommHopfAlgCat.of (ZMod.primeToPCompletion p) G.H))

end SatakeTower

end AlgebraicGeometry.Perfectoid.PerfdData
