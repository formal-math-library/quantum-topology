import Canon.Lemmas.ComplementaryLemmas.SatakeTower.MultiplicativeDual
import Canon.Lemmas.ComplementaryLemmas.SatakeTower.TrivialGroup
import Canon.RepresentationTheory.GeometricLanglands.Satake.Tannakian
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Finiteness.Cardinality

universe w u v u₂ v₂ u₃

open CategoryTheory Limits Triangulated MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace CategoryTheory.Triangulated.TStructure

variable {𝒞 : Type u} [Category.{v} 𝒞] [Preadditive 𝒞] [HasZeroObject 𝒞] [HasShift 𝒞 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [Pretriangulated 𝒞] (t : TStructure 𝒞)

/-- `H^1(A[-1]) ≅ A` for `A` in the heart: `A[-1]` sits in degree `1`.
Catalogue: nt-con-fibre-functor-of-the-geometric-satake-equivalence. -/
theorem cohomology_one_shift (A : 𝒞) (hA : t.heart A) :
    Nonempty ((t.cohomology 1).obj (A⟦(-1 : ℤ)⟧) ≅ A) := by
  have : t.IsLE A 0 := ⟨hA.1⟩
  have : t.IsGE A 0 := ⟨hA.2⟩
  have : t.IsLE (A⟦(-1 : ℤ)⟧) 1 := t.isLE_shift A 0 (-1) 1
  have : t.IsGE (A⟦(-1 : ℤ)⟧) 1 := t.isGE_shift A 0 (-1) 1
  exact ⟨(shiftFunctor 𝒞 (1 : ℤ)).mapIso
    ((t.truncGE 1).mapIso (asIso ((t.truncLEι 1).app (A⟦(-1 : ℤ)⟧))) ≪≫
      (asIso ((t.truncGEπ 1).app (A⟦(-1 : ℤ)⟧))).symm) ≪≫
    (shiftFunctorCompIsoId 𝒞 (-1 : ℤ) 1 (by omega)).app A⟩

/-- `H^0(A) ≅ A` for `A` in the heart.
Catalogue: nt-con-fibre-functor-of-the-geometric-satake-equivalence. -/
theorem cohomology_zero_heart (A : 𝒞) (hA : t.heart A) :
    Nonempty ((t.cohomology 0).obj A ≅ A) := by
  have : t.IsLE A 0 := ⟨hA.1⟩
  have : t.IsGE A 0 := ⟨hA.2⟩
  exact ⟨(shiftFunctor 𝒞 (0 : ℤ)).mapIso ((t.truncGE 0).mapIso (asIso ((t.truncLEι 0).app A)) ≪≫
    (asIso ((t.truncGEπ 0).app A)).symm) ≪≫ (shiftFunctorZero 𝒞 ℤ).app A⟩

end CategoryTheory.Triangulated.TStructure

namespace Rep

/-- The trivial representation of any `W` on `Λ` lies in `Rep_W(Λ)`.
Catalogue: nt-con-fibre-functor-of-sat-i-g-via-drinfeld-s-lemma. -/
theorem trivial_mem_continuousObjects (Λ : Type u₃) [CommRing Λ] [TopologicalSpace Λ] (W : Type*)
    [Group W] [TopologicalSpace W] : continuousObjects Λ W (Rep.trivial Λ W Λ) := by
  refine ⟨inferInstanceAs (Module.Finite Λ Λ), inferInstanceAs (Module.Projective Λ Λ), ?_⟩
  let _ := moduleTopology Λ Λ
  exact continuous_snd

/-- Non-instance: `ℕ →₀ ℤ/2` (trivial action) is not in `Rep_W(ℤ/2)`: not finitely generated.
Catalogue: nt-con-fibre-functor-of-sat-i-g-via-drinfeld-s-lemma. -/
theorem trivial_finsupp_not_mem_continuousObjects (W : Type*) [Group W] [TopologicalSpace W] :
    ¬ continuousObjects (ZMod 2) W (Rep.trivial (ZMod 2) W (ℕ →₀ ZMod 2)) := fun h => by
  have : Module.Finite (ZMod 2) (ℕ →₀ ZMod 2) := h.1
  have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ZMod 2))
  exact not_finite ℕ

/-- `ℤ/2` with the indiscrete topology (a connected topological group). -/
def IndiscreteZ2 : Type := Multiplicative (ZMod 2)

instance : Group IndiscreteZ2 := inferInstanceAs (Group (Multiplicative (ZMod 2)))

instance : Fintype IndiscreteZ2 := inferInstanceAs (Fintype (Multiplicative (ZMod 2)))

instance : DecidableEq IndiscreteZ2 := inferInstanceAs (DecidableEq (Multiplicative (ZMod 2)))

instance : TopologicalSpace IndiscreteZ2 := ⊤

/-- The sign character `ℤ/2 → {±1} ⊆ ℤ/3`. -/
def signChar : IndiscreteZ2 →* ZMod 3 where
  toFun w := if Multiplicative.toAdd (α := ZMod 2) w = 0 then 1 else -1
  map_one' := by decide
  map_mul' := by decide

/-- `ℤ/2` acting on `ℤ/3` through the sign character. -/
def signRep : Representation (ZMod 3) IndiscreteZ2 (ZMod 3) :=
  (Algebra.lmul (ZMod 3) (ZMod 3)).toMonoidHom.comp signChar

/-- Non-instance (continuity): the sign action of the connected group `ℤ/2` (indiscrete) on the
discrete `ℤ/3` is not jointly continuous: the orbit map `w ↦ w • 1` is not constant.
Catalogue: nt-con-fibre-functor-of-sat-i-g-via-drinfeld-s-lemma. -/
theorem not_isContinuousAction_sign :
    ¬ Module.IsContinuousAction (ZMod 3) fun (w : IndiscreteZ2) (v : ZMod 3) => signRep w v := by
  unfold Module.IsContinuousAction
  rw [← eq_moduleTopology (ZMod 3) (ZMod 3)]
  intro h
  have hc : Continuous fun w : IndiscreteZ2 => signRep w 1 :=
    h.comp (continuous_id.prodMk continuous_const)
  have ho := (isOpen_discrete ({1} : Set (ZMod 3))).preimage hc
  rcases (TopologicalSpace.isOpen_top_iff _).mp ho with h0 | h0
  · have h1 : (1 : IndiscreteZ2) ∈ (fun w : IndiscreteZ2 => signRep w 1) ⁻¹' {1} := by
      show signRep 1 1 = 1
      rw [(map_one signRep : signRep 1 = 1)]
      rfl
    rw [h0] at h1
    exact h1
  · have h1 : (Multiplicative.ofAdd (1 : ZMod 2) : IndiscreteZ2) ∈
        (fun w : IndiscreteZ2 => signRep w 1) ⁻¹' {1} := by
      rw [h0]
      trivial
    have h2 : signChar (Multiplicative.ofAdd (1 : ZMod 2) : IndiscreteZ2) * 1 = 1 := h1
    revert h2
    decide

/-- Non-instance (continuity): `ℤ/3` with the sign action of `ℤ/2` (indiscrete) is finite free
over `ℤ/3` but not in `Rep_W(ℤ/3)`: the action is not continuous.
Catalogue: nt-con-fibre-functor-of-sat-i-g-via-drinfeld-s-lemma. -/
theorem signRep_not_mem_continuousObjects :
    ¬ continuousObjects (ZMod 3) IndiscreteZ2 (Rep.of signRep) :=
  fun h => not_isContinuousAction_sign h.2.2

/-- The unit system `(ℤ/n)_n` (trivial action, reductions `ℤ/n → ℤ/m`) of `Rep^{cont}_W(Ẑ^p)`.
Catalogue: nt-con-completed-satake-category-and-continuous-representations-of. -/
def unitSystem (p : ℕ) (W : Type*) [Group W] [TopologicalSpace W] : ContinuousSystem W p where
  obj n := Rep.trivial (ZMod n.1) W (ZMod n.1)
  mem _ := trivial_mem_continuousObjects _ _
  π h := (ZMod.castHom h _).toAddMonoidHom
  π_smul h r x := map_mul (ZMod.castHom h _) r x
  π_equivariant _ _ _ := rfl
  π_surjective {m n} h y := by
    haveI : NeZero m.1 := ⟨m.2.1.ne'⟩
    exact ⟨(y.val : ZMod n.1), by
      change ZMod.castHom h _ (y.val : ZMod n.1) = y
      rw [map_natCast, ZMod.natCast_zmod_val]⟩
  π_eq_zero_iff {m n} h x := by
    haveI : NeZero n.1 := ⟨n.2.1.ne'⟩
    change ZMod.castHom h _ x = 0 ↔ ∃ y : ZMod n.1, x = (m.1 : ZMod n.1) * y
    constructor
    · intro hx
      rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at hx
      obtain ⟨k, hk⟩ := hx
      exact ⟨(k : ZMod n.1), by rw [← ZMod.natCast_zmod_val x, hk, Nat.cast_mul]⟩
    · rintro ⟨y, rfl⟩
      rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  π_refl n x := by
    change ZMod.castHom (dvd_refl n.1) _ x = x
    exact RingHom.congr_fun (Subsingleton.elim _ (RingHom.id _)) x
  π_trans h₁ h₂ x := by
    change ZMod.castHom (h₁.trans h₂) _ x = ZMod.castHom h₁ _ (ZMod.castHom h₂ _ x)
    exact RingHom.congr_fun (Subsingleton.elim _ ((ZMod.castHom h₁ _).comp (ZMod.castHom h₂ _))) x

/-- The unit system of `Rep^{cont}_W(Ẑ^5)`, `W = ℤ`. -/
def unitSystemFive : ContinuousSystem (Multiplicative ℤ) 5 :=
  unitSystem 5 _

/-- The reduction `ℤ/9 → ℤ/3` of the unit system sends `7` to `1`.
Catalogue: nt-con-completed-satake-category-and-continuous-representations-of. -/
theorem unitSystemFive_π :
    unitSystemFive.π (m := ⟨3, by decide⟩) (n := ⟨9, by decide⟩) (by decide) (7 : ZMod 9) =
      (1 : ZMod 3) :=
  rfl

/-- `ℤ/9 → ℤ/3 ⊗_{ℤ/9} ℤ/9 ≅ ℤ/3`, `x ↦ 1 ⊗ x`, sends `7` to `1` (`7 mod 3`), not to
`7 • 1` read in `ℤ/9` or to `0`.
Catalogue: nt-con-completed-satake-category-and-continuous-representations-of. -/
theorem rid_zmodBaseChangeUnit_seven :
    letI := (ZMod.castHom (show 3 ∣ 9 by decide) (ZMod 3)).toAlgebra
    TensorProduct.AlgebraTensorModule.rid (ZMod 9) (ZMod 3) (ZMod 3)
      (zmodBaseChangeUnit (show 3 ∣ 9 by decide)
        (Rep.trivial (ZMod 9) (Multiplicative ℤ) (ZMod 9)) 7) = 1 :=
  rfl

end Rep

namespace HopfAlgebra.EquivariantComodule

variable {Λ : Type u₃} [CommRing Λ] {W : Type*} [Group W] {H : Type u₃} [CommRing H]
  [HopfAlgebra Λ H] (act : W →* (H ≃ₐ[Λ] H))

/-- `V` with the trivial coaction `v ↦ v ⊗ 1`. -/
def trivial (V : Rep.{u₃} Λ W) : EquivariantComodule act where
  V := V
  comodule :=
    { coact := (TensorProduct.mk Λ V H).flip 1
      coassoc := by ext; simp [Algebra.TensorProduct.one_def]
      coact_counit := by ext; simp }
  equivariant w := by ext; simp

/-- `Λ` with `v ↦ v ⊗ 1` is a non-zero equivariant comodule (the unit representation of `Ǧ`).
Catalogue: nt-con-fusion-hopf-algebras-h-i-g. -/
theorem exists_nontrivial [Nontrivial Λ] : ∃ M : EquivariantComodule act, Nontrivial M.V :=
  ⟨trivial act (Rep.trivial Λ W Λ), (inferInstance : Nontrivial Λ)⟩

/-- `forget` is faithful: a morphism of comodules is its underlying map of representations.
Catalogue: nt-con-fusion-hopf-algebras-h-i-g. -/
theorem forget_faithful : (forget act).Faithful :=
  ⟨fun h => Subtype.ext h⟩

/-- `forget` reflects isomorphisms: a map of comodules whose underlying map of representations is
an isomorphism is one (the inverse commutes with the coactions).
Catalogue: nt-con-fusion-hopf-algebras-h-i-g. -/
theorem forget_reflectsIsomorphisms : (forget act).ReflectsIsomorphisms where
  reflects {M N} f hf := by
    have : IsIso f.1 := hf
    let g : N.V ⟶ M.V := inv f.1
    have h₁ : g.hom.toLinearMap ∘ₗ f.1.hom.toLinearMap = LinearMap.id := by
      rw [← show (f.1 ≫ g).hom.toLinearMap =
        g.hom.toLinearMap ∘ₗ f.1.hom.toLinearMap from rfl, IsIso.hom_inv_id]
      rfl
    have h₂ : f.1.hom.toLinearMap ∘ₗ g.hom.toLinearMap = LinearMap.id := by
      rw [← show (g ≫ f.1).hom.toLinearMap =
        f.1.hom.toLinearMap ∘ₗ g.hom.toLinearMap from rfl, IsIso.inv_hom_id]
      rfl
    have hg : M.comodule.coact ∘ₗ g.hom.toLinearMap =
        g.hom.toLinearMap.rTensor H ∘ₗ N.comodule.coact := by
      calc M.comodule.coact ∘ₗ g.hom.toLinearMap
          = (g.hom.toLinearMap ∘ₗ f.1.hom.toLinearMap).rTensor H ∘ₗ M.comodule.coact ∘ₗ
              g.hom.toLinearMap := by rw [h₁, LinearMap.rTensor_id, LinearMap.id_comp]
        _ = g.hom.toLinearMap.rTensor H ∘ₗ (f.1.hom.toLinearMap.rTensor H ∘ₗ M.comodule.coact) ∘ₗ
              g.hom.toLinearMap := by rw [LinearMap.rTensor_comp]; rfl
        _ = g.hom.toLinearMap.rTensor H ∘ₗ N.comodule.coact := by
              rw [← f.2, LinearMap.comp_assoc, h₂, LinearMap.comp_id]
    exact ⟨⟨⟨g, hg⟩, Subtype.ext (IsIso.hom_inv_id f.1), Subtype.ext (IsIso.inv_hom_id f.1)⟩⟩

variable {act}

/-- The coaction is injective (the counit law gives a left inverse).
Catalogue: nt-con-fusion-hopf-algebras-h-i-g. -/
theorem coaction_injective (M : EquivariantComodule act) : Function.Injective M.comodule.coact :=
  fun x y hxy => by
    have hx := LinearMap.congr_fun M.comodule.coact_counit x
    have hy := LinearMap.congr_fun M.comodule.coact_counit y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
    rw [← hx, ← hy, hxy]

/-- `W` moves matrix coefficients to matrix coefficients: `w · c_{f,v} = c_{f ∘ w⁻¹, w v}`
(equivariance of the coaction).
Catalogue: nt-con-fusion-hopf-algebras-h-i-g. -/
theorem act_matrixElement (M : EquivariantComodule act) (w : W) (f : Module.Dual Λ M.V) (v : M.V) :
    act w (M.comodule.matrixElement f v) =
      M.comodule.matrixElement (f ∘ₗ M.V.ρ w⁻¹) (M.V.ρ w v) := by
  have hv := LinearMap.congr_fun (M.equivariant w) v
  simp only [LinearMap.comp_apply] at hv
  rw [RightComodule.matrixElement, RightComodule.matrixElement, hv]
  induction M.comodule.coact v using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x a =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul, TensorProduct.lid_tmul,
      LinearMap.comp_apply, Representation.inv_self_apply, AlgEquiv.toLinearMap_apply, map_smul]

/-- The matrix coefficients of a comodule on a finite projective `Λ`-module lie in a finitely
generated `W`-stable submodule of `H` (the image of `V^∨ × V`).
Catalogue: nt-con-fusion-hopf-algebras-h-i-g. -/
theorem exists_fg_stable_matrixElement (M : EquivariantComodule act) [Module.Finite Λ M.V]
    [Module.Projective Λ M.V] :
    ∃ N : Submodule Λ H, N.FG ∧ (∀ f v, M.comodule.matrixElement f v ∈ N) ∧
      ∀ w, N ≤ N.comap (act w).toLinearMap := by
  let B : Module.Dual Λ M.V →ₗ[Λ] M.V →ₗ[Λ] H :=
    LinearMap.mk₂ Λ (fun f v => M.comodule.matrixElement f v)
      (fun f g v => by simp only [RightComodule.matrixElement, LinearMap.rTensor_add,
        LinearMap.add_apply, map_add])
      (fun c f v => by simp only [RightComodule.matrixElement, LinearMap.rTensor_smul,
        LinearMap.smul_apply, map_smul])
      (fun f v v' => by simp only [RightComodule.matrixElement, map_add])
      (fun c f v => by simp only [RightComodule.matrixElement, map_smul])
  refine ⟨Submodule.map₂ B ⊤ ⊤, Module.Finite.fg_top.map₂ B Module.Finite.fg_top,
    fun f v => Submodule.apply_mem_map₂ B Submodule.mem_top Submodule.mem_top, fun w => ?_⟩
  rw [Submodule.map₂_le]
  intro f _ v _
  rw [Submodule.mem_comap, AlgEquiv.toLinearMap_apply,
    show B f v = M.comodule.matrixElement f v from rfl, act_matrixElement]
  exact Submodule.apply_mem_map₂ B Submodule.mem_top Submodule.mem_top

/-- The weight-one character of `Ǧ = 𝔾_m = Spec ℤ[T, T⁻¹]`: `ℤ`, `W = ℤ` acting trivially,
coaction `v ↦ v ⊗ T`. -/
def gmWeightOneComodule :
    EquivariantComodule (Λ := ℤ) (H := LaurentPolynomial ℤ) (W := Multiplicative ℤ) 1 where
  V := Rep.trivial ℤ (Multiplicative ℤ) ℤ
  comodule :=
    { coact := (TensorProduct.mk ℤ ℤ (LaurentPolynomial ℤ)).flip (LaurentPolynomial.T 1)
      coassoc := by
        ext
        simp [LaurentPolynomial.comul_T]
      coact_counit := by
        ext
        simp [LaurentPolynomial.counit_T] }
  equivariant w := by
    ext
    simp

/-- The underlying representation of the weight-one character of `𝔾_m` is `ℤ`.
Catalogue: nt-con-fusion-hopf-algebras-h-i-g. -/
theorem forget_obj_gmWeightOne :
    (forget (Λ := ℤ) (H := LaurentPolynomial ℤ) (W := Multiplicative ℤ) 1).obj
      gmWeightOneComodule = Rep.trivial ℤ (Multiplicative ℤ) ℤ :=
  rfl

/-- The tensor square of the weight-one character of `𝔾_m` has weight two: its coaction
sends `1 ⊗ 1` to `(1 ⊗ 1) ⊗ T²` (the product `T · T` in `ℤ[T, T⁻¹]`).
Catalogue: nt-con-fusion-hopf-algebras-h-i-g. -/
theorem tensorObj_gmWeightOne_coaction :
    (tensorObj gmWeightOneComodule gmWeightOneComodule).comodule.coact ((1 : ℤ) ⊗ₜ (1 : ℤ)) =
      ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) ⊗ₜ LaurentPolynomial.T 2 := by
  change (LinearMap.mul' ℤ (LaurentPolynomial ℤ)).lTensor _
    (TensorProduct.tensorTensorTensorComm ℤ ℤ _ ℤ _
      ((1 : ℤ) ⊗ₜ LaurentPolynomial.T 1 ⊗ₜ ((1 : ℤ) ⊗ₜ LaurentPolynomial.T 1))) = _
  rw [TensorProduct.tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
    ← LaurentPolynomial.T_add]
  rfl

/-- The unit comodule has weight zero: its coaction sends `5` to `5 ⊗ 1`, not `5 ⊗ T`.
Catalogue: nt-con-fusion-hopf-algebras-h-i-g. -/
theorem tensorUnitObj_coaction_five :
    (tensorUnitObj (Λ := ℤ) (H := LaurentPolynomial ℤ) (W := Multiplicative ℤ) 1).comodule.coact
      (5 : ℤ) = (5 : ℤ) ⊗ₜ LaurentPolynomial.T 0 := by
  rw [LaurentPolynomial.T_zero]
  rfl

end HopfAlgebra.EquivariantComodule

/-- Test (non-member): `ℤ/3` with the sign action of `ℤ/2` (indiscrete) and the trivial coaction
of `H = ℤ/3` is an equivariant comodule, but no object of `Rep(Spec H ⋊ W)` internal to
`Rep_W(ℤ/3)`: its action is not continuous.
Catalogue: nt-con-tannaka-dual-group-of-the-satake-category. -/
theorem HopfAlgebra.ContinuousComodule.obj_ne_trivial_signRep
    (X : HopfAlgebra.ContinuousComodule (ZMod 3) Rep.IndiscreteZ2
      (1 : Rep.IndiscreteZ2 →* (ZMod 3 ≃ₐ[ZMod 3] ZMod 3))) :
    X.obj ≠ HopfAlgebra.EquivariantComodule.trivial 1 (Rep.of Rep.signRep) := fun h =>
  Rep.signRep_not_mem_continuousObjects (by
    have hX := X.property
    rw [h] at hX
    exact hX)

/-- `Ẑ^p → ℤ/n` is surjective for every `n > 0` prime to `p`.
Catalogue: nt-con-completed-satake-category-and-continuous-representations-of. -/
theorem primeToPCompletion_eval_surjective (p : ℕ) (n : ZMod.PrimeToPIndex p) :
    Function.Surjective fun x : ZMod.primeToPCompletion p =>
      (x : ∀ n : ZMod.PrimeToPIndex p, ZMod n.1) n :=
  fun y => ⟨⟨fun m => (y.val : ZMod m.1), fun m _ h => map_natCast (ZMod.castHom h (ZMod m.1)) _⟩,
    have : NeZero n.1 := ⟨n.2.1.ne'⟩
    ZMod.natCast_zmod_val y⟩

/-- Non-instance: for `p` prime, no level `n` of `Ẑ^p` is divisible by `p`.
Catalogue: nt-con-completed-satake-category-and-continuous-representations-of. -/
theorem ZMod.PrimeToPIndex.not_dvd {p : ℕ} (hp : p.Prime) (n : ZMod.PrimeToPIndex p) : ¬ p ∣ n.1 :=
  fun h => hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd n.2.2.symm h)

/-- `6` is not a level of `Ẑ^3`.
Catalogue: nt-con-completed-satake-category-and-continuous-representations-of. -/
theorem ZMod.not_exists_primeToPIndex_three_six : ¬ ∃ n : ZMod.PrimeToPIndex 3, n.1 = 6 := by
  rintro ⟨n, h⟩
  have := n.2.2
  rw [h] at this
  exact absurd this (by decide)

/-- Test (non-member): the family with `x₉ = 0`, `x_n = 1` otherwise is not in `Ẑ^{(2)}`
(`x₉ ↦ 0 ≠ x₃` under `ℤ/9 → ℤ/3`).
Catalogue: nt-con-completed-satake-category-and-continuous-representations-of. -/
theorem ZMod.not_mem_primeToPCompletion_two :
    (fun n : ZMod.PrimeToPIndex 2 => if n.1 = 9 then (0 : ZMod n.1) else 1) ∉
      ZMod.primeToPCompletion 2 := by
  intro h
  have h39 := h ⟨3, by decide⟩ ⟨9, by decide⟩ (by decide)
  revert h39
  decide

/-- `ℤ/3 ⊗_{Ẑ^5} Ẑ^5 = ℤ/3` has three elements (neither `Ẑ^5` nor `0`).
Catalogue: nt-con-tannaka-dual-group-of-the-satake-category. -/
theorem ZMod.card_primeToPReduction_three :
    Nat.card (ZMod.PrimeToPReduction 5 ⟨3, by decide⟩ (ZMod.primeToPCompletion 5)) = 3 :=
  (fun n : ZMod.PrimeToPIndex 5 => (Nat.card_congr (Algebra.TensorProduct.rid
    (ZMod.primeToPCompletion 5) (ZMod.primeToPCompletion 5) (ZMod n.1)).toEquiv).trans
      (Nat.card_zmod n.1)) ⟨3, by decide⟩

namespace AlgebraicGeometry.Perfectoid.PerfdData.SatakeTower

variable {p : ℕ} {W : Type*} [Group W] [TopologicalSpace W]
  {sat : ZMod.PrimeToPIndex p → Type u₂} [∀ n, Category.{v₂} (sat n)]
  [∀ n, MonoidalCategory (sat n)] {S : SatakeTower p W sat}

/-- Left unit coherence: on `red h`, the unit `redId m` inverts `redComp` at `(m, m, n)`.
Catalogue: nt-con-completed-satake-category-and-continuous-representations-of. -/
theorem redId_hom_app_red {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) (X : sat n) :
    (S.redId m).hom.app ((S.red h).obj X) = (S.redComp (dvd_refl m.1) h).inv.app X := by
  rw [← cancel_epi ((S.redComp (dvd_refl m.1) h).hom.app X), S.redComp_redId_left,
    Iso.hom_inv_id_app]

/-- Right unit coherence: `red h` of the unit `redId n` inverts `redComp` at `(m, n, n)`.
Catalogue: nt-con-completed-satake-category-and-continuous-representations-of. -/
theorem red_map_redId_hom_app {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) (X : sat n) :
    (S.red h).map ((S.redId n).hom.app X) = (S.redComp h (dvd_refl n.1)).inv.app X := by
  rw [← cancel_epi ((S.redComp h (dvd_refl n.1)).hom.app X), S.redComp_redId_right,
    Iso.hom_inv_id_app]

/-- A morphism of `Ŝat_G(Ẑ^p)` is determined by its components.
Catalogue: nt-con-completed-satake-category-and-continuous-representations-of. -/
theorem Completed.hom_ext {A B : S.Completed} {f g : A ⟶ B} (h : ∀ n, f.1 n = g.1 n) : f = g :=
  Subtype.ext (funext h)

/-- Normalisation: `A_n ⊗ ℤ/n ≅ A_n` is the unit of the tower.
Catalogue: nt-con-completed-satake-category-and-continuous-representations-of. -/
theorem Completed.iso_refl_hom_comp (A : S.Completed) (n : ZMod.PrimeToPIndex p) :
    (A.iso (dvd_refl n.1)).hom ≫ (S.redId n).inv.app (A.obj n) = 𝟙 _ := by
  rw [A.iso_refl]
  simp

/-- Composition in `Ŝat_G(Ẑ^p)` is componentwise.
Catalogue: nt-con-completed-satake-category-and-continuous-representations-of. -/
theorem Completed.comp_val {A B C : S.Completed} (f : A ⟶ B) (g : B ⟶ C)
    (n : ZMod.PrimeToPIndex p) :
    (f ≫ g).1 n = f.1 n ≫ g.1 n :=
  rfl

/-- An isomorphism of `Ŝat_G(Ẑ^p)` is an isomorphism at every level.
Catalogue: nt-con-completed-satake-category-and-continuous-representations-of. -/
theorem Completed.isIso_val {A B : S.Completed} (f : A ⟶ B) [IsIso f] (n : ZMod.PrimeToPIndex p) :
    IsIso (f.1 n) :=
  ⟨⟨(inv f).1 n, by rw [← Completed.comp_val, IsIso.hom_inv_id]; rfl,
    by rw [← Completed.comp_val, IsIso.inv_hom_id]; rfl⟩⟩

/-- Any two fibre functors of `Ŝat_G(Ẑ^p)` agree at every level.
Catalogue: nt-con-completed-satake-category-and-continuous-representations-of. -/
theorem CompletedFibreFunctor.nonempty_iso_obj (Φ Ψ : S.CompletedFibreFunctor) (A : S.Completed)
    (n : ZMod.PrimeToPIndex p) : Nonempty ((Φ.functor.obj A).obj n ≅ (Ψ.functor.obj A).obj n) :=
  ⟨Φ.reduction A n ≪≫ (Ψ.reduction A n).symm⟩

/-- `F̂` on morphisms is, at level `n`, the fibre functor of `Sat_G(ℤ/n)`.
Catalogue: nt-con-completed-satake-category-and-continuous-representations-of. -/
theorem CompletedFibreFunctor.map_val (Φ : S.CompletedFibreFunctor) {A B : S.Completed}
    (f : A ⟶ B) (n : ZMod.PrimeToPIndex p) :
    (Φ.functor.map f).1 n =
      (Φ.reduction A n).hom ≫ ((S.fibre n).map (f.1 n)).hom ≫ (Φ.reduction B n).inv := by
  rw [← Category.assoc, ← Φ.reduction_naturality, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- The `W`-action on `ℤ/n ⊗ H_G` is the base change of the action on `H_G`.
Catalogue: nt-con-tannaka-dual-group-of-the-satake-category. -/
theorem TannakaDualGroup.actMod_tmul' (G : TannakaDualGroup S) (n : ZMod.PrimeToPIndex p) (w : W)
    (r : ZMod n.1) (x : G.H) : G.actMod n w (r ⊗ₜ x) = r ⊗ₜ G.act w x := by
  have e : ∀ y : G.H, r ⊗ₜ[ZMod.primeToPCompletion p] y = r • ((1 : ZMod n.1) ⊗ₜ y) := fun y => by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [e, map_smul, G.actMod_tmul, e]

/-- The representations of `Ǧ_{ℤ/n}` are determined by `Sat_G(ℤ/n)`: two Tannaka dual groups have
equivalent comodule categories at every level.
Catalogue: nt-con-tannaka-dual-group-of-the-satake-category. -/
theorem TannakaDualGroup.nonempty_equivalence_comod (G G' : TannakaDualGroup S)
    (n : ZMod.PrimeToPIndex p) :
    Nonempty (((Rep.continuousObjects (ZMod n.1) W).inverseImage
        (HopfAlgebra.EquivariantComodule.forget (G.actMod n))).FullSubcategory ≌
      ((Rep.continuousObjects (ZMod n.1) W).inverseImage
        (HopfAlgebra.EquivariantComodule.forget (G'.actMod n))).FullSubcategory) :=
  ⟨(G.equivalence n).symm.trans (G'.equivalence n)⟩

/-- Agreement with `hopfSpec`: `Ǧ ≅ Spec A` as group schemes iff `H_G ≅ A` as Hopf algebras.
Catalogue: nt-con-tannaka-dual-group-of-the-satake-category. -/
theorem TannakaDualGroup.nonempty_iso_dualGroup_iff (G : TannakaDualGroup S)
    (A : CommHopfAlgCat (ZMod.primeToPCompletion p)) :
    Nonempty (G.dualGroup ≅ (AlgebraicGeometry.hopfSpec
        (CommRingCat.of (ZMod.primeToPCompletion p))).obj (Opposite.op A)) ↔
      Nonempty (CommHopfAlgCat.of (ZMod.primeToPCompletion p) G.H ≅ A) :=
  ⟨fun ⟨e⟩ => ⟨(AlgebraicGeometry.hopfSpec.fullyFaithful.preimageIso e).unop.symm⟩,
    fun ⟨e⟩ => ⟨(AlgebraicGeometry.hopfSpec _).mapIso e.op.symm⟩⟩

/-- If every comodule of `Sat_G(ℤ/n)` has the trivial coaction `v ↦ v ⊗ 1` (as for
`G = 1`), the Tannaka dual group is trivial: `H_G = Ẑ^p`. Fails for
`H_G = Ẑ^p + T·(Ẑ^p ⊗ ℚ)[T]`, which is not separated.
Catalogue: nt-con-tannaka-dual-group-of-the-satake-category. -/
theorem TannakaDualGroup.algebraMap_bijective_of_coact_trivial (G : TannakaDualGroup S)
    (htriv : ∀ (n : ZMod.PrimeToPIndex p) (A : sat n) (v : ((G.equivalence n).functor.obj A).obj.V),
      ((G.equivalence n).functor.obj A).obj.comodule.coact v = v ⊗ₜ 1) :
    Function.Bijective (algebraMap (ZMod.primeToPCompletion p) G.H) := by
  refine ⟨fun a b hab => ?_, fun x => ⟨Coalgebra.counit (R := ZMod.primeToPCompletion p) x, ?_⟩⟩
  · simpa [Bialgebra.counit_algebraMap] using
      congrArg (Coalgebra.counit (R := ZMod.primeToPCompletion p)) hab
  · refine (sub_eq_zero.mp (G.separated _ fun n => ?_)).symm
    obtain ⟨c, hc⟩ : ∃ c : ZMod n.1, c • (1 : ZMod n.1 ⊗[ZMod.primeToPCompletion p] G.H) =
        1 ⊗ₜ (x - algebraMap _ _ (Coalgebra.counit (R := ZMod.primeToPCompletion p) x)) := by
      refine Submodule.mem_span_singleton.mp ?_
      have hle : Submodule.span (ZMod n.1) {a | ∃ (A : sat n)
          (f : Module.Dual (ZMod n.1) ((G.equivalence n).functor.obj A).obj.V)
          (v : ((G.equivalence n).functor.obj A).obj.V),
          a = ((G.equivalence n).functor.obj A).obj.comodule.matrixElement f v} ≤
          Submodule.span (ZMod n.1) {1} := by
        rw [Submodule.span_le]
        rintro _ ⟨A, f, v, rfl⟩
        rw [RightComodule.matrixElement, htriv n A v]
        simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      exact hle (G.span_matrixElement n ▸ Submodule.mem_top)
    have h0 := congrArg (Coalgebra.counit (R := ZMod n.1)) hc
    simp [Bialgebra.counit_algebraMap] at h0
    rw [← hc, h0, zero_smul]

/-- The representations of the multiplicative group over the rings `ℤ/n` form a tower, and it has a dual
group. -/
theorem nonempty_tannakaDualGroup_multiplicativeGroup (p : ℕ) :
    Nonempty (TannakaDualGroup (ComplementaryLemmas.SatakeTower.gmSatakeTower p)) :=
  ⟨ComplementaryLemmas.SatakeTower.gmTannakaDual p⟩

end AlgebraicGeometry.Perfectoid.PerfdData.SatakeTower

namespace AlgebraicGeometry.Perfectoid.PerfdData

variable {C : Type u} [Category.{v} C] {P : PerfdData.{u, v, w} C}
  {sm : CohomologicalSmoothness C}

/-- The constant coefficient system `D X = 𝒟`, every functor the identity. -/
private def constT (𝒟 : Type u₂) [Category.{v₂} 𝒟] : P.SheafTheory sm fun _ => 𝒟 where
  pullback _ := 𝟭 𝒟
  pullbackId _ := Iso.refl _
  pullbackComp _ _ := Iso.refl _
  pushforward _ := 𝟭 𝒟
  adj _ := Adjunction.id
  extZero _ _ := 𝟭 𝒟
  extZeroAdj _ _ := Adjunction.id
  supported _ := (Functor.const _).obj (𝟭 𝒟)
  supportedIso _ := Iso.refl _
  supported_map _ := by
    ext
    simp only [Functor.const_obj_obj, Functor.id_obj, Functor.const_obj_map, Iso.refl_hom,
      Adjunction.id_counit, Category.comp_id, NatTrans.id_app]
  shriek _ _ := 𝟭 𝒟
  shriekComp _ _ _ _ _ _ _ := Iso.refl _

variable {D : (Cᵒᵖ ⥤ Cat.{v, v}) → Type u₂} [∀ X, Category.{v₂} (D X)]

/-- `R(f ≫ g)_* ≅ Rf_* ⋙ Rg_*`, right adjoints of `(f ≫ g)^* ≅ g^* ⋙ f^*`. -/
private def pushforwardComp' (T : P.SheafTheory sm D) {X Y Z : Cᵒᵖ ⥤ Cat.{v, v}} (f : X ⟶ Y)
    (g : Y ⟶ Z) : T.pushforward (f ≫ g) ≅ T.pushforward f ⋙ T.pushforward g :=
  ((T.adj (f ≫ g)).ofNatIsoLeft (T.pullbackComp f g)).rightAdjointUniq ((T.adj g).comp (T.adj f))

variable (T : P.SheafTheory sm D) [∀ X, MonoidalCategory (D X)]
  [∀ X, Preadditive (D X)] [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]
  (std : ∀ X, TStructure (D X)) {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N]
  {R : RootPairing ι ℤ M N} (b : R.Base)

variable [∀ X, HasCoproductsOfShape ℤ (D X)] {I : Type} [Fintype I] {Λ : Type u₃} [CommRing Λ]
  [TopologicalSpace Λ] {W : Type*} [Group W] [TopologicalSpace W]

/-- `F_n` sends a terminal object of `Sat_G(ℤ/n)` to the representation `0`: it is left exact. So a
functor constant at `ℤ/n` is no fibre functor.
Catalogue: nt-con-completed-satake-category-and-continuous-representations-of. -/
theorem SatakeTower.subsingleton_fibre_of_isTerminal {p : ℕ} {W : Type*} [Group W]
    [TopologicalSpace W] {sat : ZMod.PrimeToPIndex p → Type u₂} [∀ n, Category.{v₂} (sat n)]
    [∀ n, MonoidalCategory (sat n)] (S : SatakeTower p W sat) (n : ZMod.PrimeToPIndex p) {Z : sat n}
    (hZ : IsTerminal Z) : Subsingleton ((S.fibre n).obj Z).obj := by
  have := S.fibre_preservesFiniteLimits n
  have h : (ObjectProperty.homMk (𝟙 _) : (S.fibre n).obj Z ⟶ (S.fibre n).obj Z) =
      ObjectProperty.homMk 0 := (hZ.isTerminalObj (S.fibre n)).hom_ext _ _
  have h₀ (x : ((S.fibre n).obj Z).obj) : x = 0 := congrArg (fun f => f.hom.hom x) h
  exact ⟨fun x y => (h₀ x).trans (h₀ y).symm⟩

end AlgebraicGeometry.Perfectoid.PerfdData

namespace SatakeTannakianSanity

/-- The (unique) prestack on the empty site. -/
def emptyPre : (Discrete PEmpty.{1})ᵒᵖ ⥤ Cat.{0, 0} where
  obj X := X.unop.as.elim
  map {X} := X.unop.as.elim
  map_id X := X.unop.as.elim
  map_comp {X} := X.unop.as.elim

/-- The (unique) morphism of prestacks on the empty site. -/
def emptyHom (X Y : (Discrete PEmpty.{1})ᵒᵖ ⥤ Cat.{0, 0}) : X ⟶ Y where
  app Z := Z.unop.as.elim
  naturality Z := Z.unop.as.elim

instance (X Y : (Discrete PEmpty.{1})ᵒᵖ ⥤ Cat.{0, 0}) : Subsingleton (X ⟶ Y) :=
  ⟨fun _ _ => NatTrans.ext (funext fun Z => Z.unop.as.elim)⟩

/-- Every cone over the empty site is a limit cone. -/
def emptyIsLimit {J : Type} [Category J] {F : J ⥤ ((Discrete PEmpty.{1})ᵒᵖ ⥤ Cat.{0, 0})}
    (c : Cone F) : IsLimit c where
  lift _ := emptyHom _ _
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

/-- The only level of `Ẑ^0` is `n = 1`. -/
theorem primeToZero_eq_one (n : ZMod.PrimeToPIndex 0) : n.1 = 1 :=
  Nat.coprime_zero_right _ |>.mp n.2.2

instance (n : ZMod.PrimeToPIndex 0) : Subsingleton (ZMod n.1) := by
  rw [primeToZero_eq_one n]
  infer_instance

instance {W : Type*} [Group W] (n : ZMod.PrimeToPIndex 0) (V : Rep.{0} (ZMod n.1) W) :
    Subsingleton V :=
  Module.subsingleton (ZMod n.1) V

instance : Subsingleton (ZMod.primeToPCompletion 0) :=
  ⟨fun _ _ => Subtype.ext (funext fun _ => Subsingleton.elim _ _)⟩

/-- Any two `ℤ/1`-modules are isomorphic. -/
def zeroModuleIso {n : ZMod.PrimeToPIndex 0} (M N : ModuleCat (ZMod n.1)) : M ≅ N where
  hom := ModuleCat.ofHom 0
  inv := ModuleCat.ofHom 0
  hom_inv_id := by ext x; exact (Module.subsingleton (ZMod n.1) M).elim _ _
  inv_hom_id := by ext x; exact (Module.subsingleton (ZMod n.1) N).elim _ _

/-- The trivial representation on `Λ` as an object of `Rep_W(Λ)`. -/
def unitObj (Λ : Type) [CommRing Λ] [TopologicalSpace Λ] :
    (Rep.continuousObjects Λ (Multiplicative ℤ)).FullSubcategory :=
  ⟨Rep.trivial Λ (Multiplicative ℤ) Λ, Rep.trivial_mem_continuousObjects _ _⟩

/-- Representations over `ℤ/1` have singleton hom-sets. -/
theorem levelRep_hom_subsingleton {n : ZMod.PrimeToPIndex 0}
    (A B : Rep.{0} (ZMod n.1) (Multiplicative ℤ)) : Subsingleton (A ⟶ B) :=
  ⟨fun _ _ => Rep.hom_ext (Representation.IntertwiningMap.ext
    (LinearMap.ext fun _ => (Module.subsingleton (ZMod n.1) B).elim _ _))⟩

/-- The zero map of representations over `ℤ/1`. -/
def levelRepHom {n : ZMod.PrimeToPIndex 0} (A B : Rep.{0} (ZMod n.1) (Multiplicative ℤ)) :
    A ⟶ B :=
  ConcreteCategory.ofHom (C := Rep.{0} (ZMod n.1) (Multiplicative ℤ)) 0

/-- Any two representations over `ℤ/1` are isomorphic. -/
def levelRepIso {n : ZMod.PrimeToPIndex 0} (A B : Rep.{0} (ZMod n.1) (Multiplicative ℤ)) :
    A ≅ B :=
  ⟨levelRepHom _ _, levelRepHom _ _, (levelRep_hom_subsingleton _ _).elim _ _,
    (levelRep_hom_subsingleton _ _).elim _ _⟩

/-- The tower at `p = 0` (the single level `ℤ/1`), with `Sat` the point. -/
def pointTower : AlgebraicGeometry.Perfectoid.PerfdData.SatakeTower 0 (Multiplicative ℤ)
    fun _ => Discrete PUnit.{1} where
  red _ := 𝟭 _
  redId _ := Iso.refl _
  redComp _ _ := (Functor.leftUnitor _).symm
  redComp_redId_left _ _ := Subsingleton.elim _ _
  redComp_redId_right _ _ := Subsingleton.elim _ _
  redComp_assoc _ _ _ _ := Subsingleton.elim _ _
  fibre n := (Functor.const _).obj (unitObj (ZMod n.1))
  fibre_faithful _ := ⟨fun _ => Subsingleton.elim _ _⟩
  fibre_reflectsIsomorphisms _ := ⟨fun _ _ => inferInstance⟩
  fibre_preservesFiniteLimits _ := ⟨fun _ _ _ => ⟨fun {_} => ⟨fun _ =>
    ⟨{ lift := fun _ => ObjectProperty.homMk (levelRepHom _ _)
       fac := fun _ _ => ObjectProperty.hom_ext _ ((levelRep_hom_subsingleton _ _).elim _ _)
       uniq := fun _ _ _ => ObjectProperty.hom_ext _
        ((levelRep_hom_subsingleton _ _).elim _ _) }⟩⟩⟩⟩
  fibre_preservesFiniteColimits _ := ⟨fun _ _ _ => ⟨fun {_} => ⟨fun _ =>
    ⟨{ desc := fun _ => ObjectProperty.homMk (levelRepHom _ _)
       fac := fun _ _ => ObjectProperty.hom_ext _ ((levelRep_hom_subsingleton _ _).elim _ _)
       uniq := fun _ _ _ => ObjectProperty.hom_ext _
        ((levelRep_hom_subsingleton _ _).elim _ _) }⟩⟩⟩⟩
  hasEqualizer _ f g _ := Subsingleton.elim f g ▸ inferInstance
  hasCoequalizer _ f g _ := Subsingleton.elim f g ▸ inferInstance
  fibreTensor _ _ _ := levelRepIso _ _
  fibreTensor_natural _ _ _ _ _ _ _ := (levelRep_hom_subsingleton _ _).elim _ _
  fibreUnit _ := levelRepIso _ _
  fibreRed := fun _ => NatIso.ofComponents (fun _ => levelRepIso _ _)
    fun _ => (levelRep_hom_subsingleton _ _).elim _ _
  fibreRed_refl _ _ _ := Subsingleton.elim _ _
  fibreRed_trans := fun _ _ _ _ => Subsingleton.elim _ _

instance (A B : pointTower.Completed) : Subsingleton (A ⟶ B) :=
  ⟨fun _ _ => Subtype.ext (funext fun _ => Subsingleton.elim _ _)⟩

/-- The point of `Ŝat` at `p = 0`. -/
def pointCompleted : pointTower.Completed where
  obj _ := ⟨⟨⟩⟩
  iso _ := Iso.refl _
  iso_refl _ := Iso.ext (Subsingleton.elim _ _)
  cocycle _ _ := Subsingleton.elim _ _

/-- Degenerate `CompletedFibreFunctor`: `p = 0`, `Ẑ^0 = 0`, `F̂` constant at the unit system. -/
def pointCompletedFibreFunctor : pointTower.CompletedFibreFunctor where
  functor := (Functor.const _).obj (Rep.unitSystem 0 (Multiplicative ℤ))
  reduction _ _ := Iso.refl _
  reduction_naturality _ _ := (levelRep_hom_subsingleton _ _).elim _ _
  reduction_π := fun _ _ _ _ _ => Subsingleton.elim _ _

/-- An equivalence between two categories with singleton hom-sets. -/
def equivOfSubsingletonHoms {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    (hC : ∀ X Y : 𝒞, Subsingleton (X ⟶ Y)) (hD : ∀ X Y : 𝒟, Subsingleton (X ⟶ Y))
    (homC : ∀ X Y : 𝒞, X ⟶ Y) (homD : ∀ X Y : 𝒟, X ⟶ Y) (c : 𝒞) (d : 𝒟) : 𝒞 ≌ 𝒟 where
  functor := (Functor.const 𝒞).obj d
  inverse := (Functor.const 𝒟).obj c
  unitIso := NatIso.ofComponents
    (fun _ => ⟨homC _ _, homC _ _, (hC _ _).elim _ _, (hC _ _).elim _ _⟩)
    fun _ => (hC _ _).elim _ _
  counitIso := NatIso.ofComponents
    (fun _ => ⟨homD _ _, homD _ _, (hD _ _).elim _ _, (hD _ _).elim _ _⟩)
    fun _ => (hD _ _).elim _ _
  functor_unitIso_comp _ := (hD _ _).elim _ _

instance {M : Type*} [AddCommGroup M] [Module (ZMod.primeToPCompletion 0) M] : Subsingleton M :=
  Module.subsingleton (ZMod.primeToPCompletion 0) M

/-- `Rep(Spec (ℤ/n ⊗ Ẑ^0))` at a level `n` of `p = 0`. -/
abbrev PointComod (n : ZMod.PrimeToPIndex 0) : Type 1 :=
  ((Rep.continuousObjects (ZMod n.1) (Multiplicative ℤ)).inverseImage
    (HopfAlgebra.EquivariantComodule.forget
      (H := ZMod n.1 ⊗[ZMod.primeToPCompletion 0] ZMod.primeToPCompletion 0)
      (1 : Multiplicative ℤ →* _))).FullSubcategory

theorem pointComod_hom_subsingleton (n : ZMod.PrimeToPIndex 0) (X Y : PointComod n) :
    Subsingleton (X ⟶ Y) :=
  ⟨fun _ _ => ObjectProperty.hom_ext _ (Subtype.ext ((levelRep_hom_subsingleton _ _).elim _ _))⟩

/-- The zero morphism of `PointComod n`. -/
def pointComodHom (n : ZMod.PrimeToPIndex 0) (X Y : PointComod n) : X ⟶ Y :=
  ObjectProperty.homMk ⟨levelRepHom _ _, LinearMap.ext fun _ =>
    (Module.subsingleton (ZMod n.1) _).elim _ _⟩

/-- `ℤ/n = ℤ/1` as a representation of `Spec (ℤ/n ⊗ Ẑ^0)`. -/
def pointComodObj (n : ZMod.PrimeToPIndex 0) : PointComod n :=
  ⟨{ V := (unitObj (ZMod n.1)).obj
     comodule :=
      { coact := 0
        coassoc := LinearMap.ext fun _ => (Module.subsingleton (ZMod n.1) _).elim _ _
        coact_counit := LinearMap.ext fun _ => (Module.subsingleton (ZMod n.1) _).elim _ _ }
     equivariant := fun _ => LinearMap.ext fun _ => (Module.subsingleton (ZMod n.1) _).elim _ _ },
    (unitObj (ZMod n.1)).property⟩

/-- Any two equivariant comodules over `ℤ/1` are isomorphic. -/
def pointComodIso (n : ZMod.PrimeToPIndex 0)
    (X Y : HopfAlgebra.EquivariantComodule (Λ := ZMod n.1)
      (H := ZMod n.1 ⊗[ZMod.primeToPCompletion 0] ZMod.primeToPCompletion 0)
      (1 : Multiplicative ℤ →* _)) : X ≅ Y where
  hom := ⟨levelRepHom _ _, LinearMap.ext fun _ => (Module.subsingleton (ZMod n.1) _).elim _ _⟩
  inv := ⟨levelRepHom _ _, LinearMap.ext fun _ => (Module.subsingleton (ZMod n.1) _).elim _ _⟩
  hom_inv_id := Subtype.ext ((levelRep_hom_subsingleton _ _).elim _ _)
  inv_hom_id := Subtype.ext ((levelRep_hom_subsingleton _ _).elim _ _)

/-- Degenerate `TannakaDualGroup`: `p = 0`, `H_G = Ẑ^0 = 0`. -/
def pointTannakaDualGroup :
    AlgebraicGeometry.Perfectoid.PerfdData.SatakeTower.TannakaDualGroup pointTower where
  H := ZMod.primeToPCompletion 0
  act := 1
  comul_act _ := LinearMap.ext fun _ => Subsingleton.elim _ _
  continuous_act := by
    let _ := moduleTopology (ZMod.primeToPCompletion 0) (ZMod.primeToPCompletion 0)
    exact continuous_snd
  actMod _ := 1
  actMod_tmul n _ _ := (Module.subsingleton (ZMod n.1) _).elim _ _
  equivalence n := equivOfSubsingletonHoms (fun _ _ => inferInstance)
    (pointComod_hom_subsingleton n)
    (fun _ _ => eqToHom (Subsingleton.elim _ _)) (pointComodHom n) ⟨⟨⟩⟩ (pointComodObj n)
  iso _ := NatIso.ofComponents
    (fun _ => ⟨levelRepHom _ _, levelRepHom _ _, (levelRep_hom_subsingleton _ _).elim _ _,
      (levelRep_hom_subsingleton _ _).elim _ _⟩)
    fun _ => (levelRep_hom_subsingleton _ _).elim _ _
  tensorIso n _ _ := pointComodIso n _ _
  tensorIso_hom _ _ _ := (levelRep_hom_subsingleton _ _).elim _ _
  unitIso n := pointComodIso n _ _
  unitIso_hom _ := (levelRep_hom_subsingleton _ _).elim _ _
  torsionFree _ _ _ := Subsingleton.elim _ _
  separated _ _ := Subsingleton.elim _ _
  span_matrixElement n := eq_top_iff.2 fun x _ =>
    (Module.subsingleton (ZMod n.1) _).elim 0 x ▸ Submodule.zero_mem _
  equivalence_red := fun {m} {_} _ _ =>
    ⟨0, fun _ _ _ => (Module.subsingleton (ZMod m.1) _).elim _ _,
    fun _ => (Module.subsingleton (ZMod m.1) _).elim _ _⟩

/-- For every fibre functor `F̂` of the tower of the trivial group, the reduction
`F̂(𝟙)_n → F̂(𝟙)_m` of the unit is, through `F̂(𝟙)_n ≅ ℤ/n`, the canonical `ℤ/n → ℤ/m`.
Catalogue: nt-con-completed-satake-category-and-continuous-representations-of. -/
theorem trivialGroup_reduction_π {p : ℕ}
    (Φ : (ComplementaryLemmas.SatakeTower.trivialGroupSatakeTower p).CompletedFibreFunctor)
    {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) (x : ZMod n.1) :
    (Φ.reduction (ComplementaryLemmas.SatakeTower.trivialGroupUnitCompleted p) m).hom.hom
        ((Φ.functor.obj (ComplementaryLemmas.SatakeTower.trivialGroupUnitCompleted p)).π h
          ((Φ.reduction (ComplementaryLemmas.SatakeTower.trivialGroupUnitCompleted p) n).inv.hom x)) =
      ZMod.castHom h (ZMod m.1) x := by
  rw [Φ.reduction_π]
  have e : (Φ.reduction (ComplementaryLemmas.SatakeTower.trivialGroupUnitCompleted p) n).hom.hom
      ((Φ.reduction (ComplementaryLemmas.SatakeTower.trivialGroupUnitCompleted p) n).inv.hom x) = x :=
    congrArg (fun t => t.hom x)
      (Φ.reduction (ComplementaryLemmas.SatakeTower.trivialGroupUnitCompleted p) n).inv_hom_id
  rw [e]
  exact mul_one (ZMod.castHom h (ZMod m.1) x)

/-- On the tower of the trivial group, `redComparison` of the unit for `ℤ/9 → ℤ/3` sends `7`
to `1` (`7 mod 3`), not to `0`.
Catalogue: nt-con-tannaka-dual-group-of-the-satake-category. -/
theorem trivialGroup_redComparison_seven :
    (ComplementaryLemmas.SatakeTower.trivialGroupSatakeTower 5).redComparison (m := ⟨3, by decide⟩)
      (n := ⟨9, by decide⟩) (by decide) (ComplementaryLemmas.SatakeTower.unitRep 5 ⟨9, by decide⟩)
      (Iso.refl _) ((ObjectProperty.ι _).mapIso (ComplementaryLemmas.SatakeTower.unitIso 5
        (m := ⟨3, by decide⟩) (n := ⟨9, by decide⟩) (by decide)).symm) (7 : ZMod 9) = (1 : ZMod 3) :=
  rfl

/-- The zero category `𝟎`: one object, one morphism. -/
def ZeroCat : Type := PUnit.{1}

/-- The object of `𝟎`. -/
def zeroObj : ZeroCat := PUnit.unit

instance : Category.{0} ZeroCat where
  Hom _ _ := PUnit.{1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

instance (X Y : ZeroCat) : Subsingleton (X ⟶ Y) := inferInstanceAs (Subsingleton PUnit)

/-- Any two objects of `𝟎` are isomorphic. -/
def zeroIso (X Y : ZeroCat) : X ≅ Y where
  hom := PUnit.unit
  inv := PUnit.unit
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

instance : Preadditive ZeroCat where
  homGroup _ _ := inferInstanceAs (AddCommGroup PUnit)
  add_comp _ _ _ _ _ _ := Subsingleton.elim _ _
  comp_add _ _ _ _ _ _ := Subsingleton.elim _ _

theorem isZero_zeroCat (X : ZeroCat) : IsZero X :=
  ⟨fun _ => ⟨⟨⟨PUnit.unit⟩, fun _ => Subsingleton.elim _ _⟩⟩,
    fun _ => ⟨⟨⟨PUnit.unit⟩, fun _ => Subsingleton.elim _ _⟩⟩⟩

instance : HasZeroObject ZeroCat := ⟨⟨zeroObj, isZero_zeroCat zeroObj⟩⟩

instance : HasShift ZeroCat ℤ := hasShiftMk ZeroCat ℤ
  { F := fun _ => 𝟭 _
    zero := Iso.refl _
    add := fun _ _ => Iso.refl _
    assoc_hom_app := fun _ _ _ _ => Subsingleton.elim _ _
    zero_add_hom_app := fun _ _ => Subsingleton.elim _ _
    add_zero_hom_app := fun _ _ => Subsingleton.elim _ _ }

instance (n : ℤ) : (shiftFunctor ZeroCat n).Additive := ⟨Subsingleton.elim _ _⟩

instance : Pretriangulated ZeroCat where
  distinguishedTriangles := Set.univ
  isomorphic_distinguished _ _ _ _ := Set.mem_univ _
  contractible_distinguished _ := Set.mem_univ _
  distinguished_cocone_triangle _ := ⟨zeroObj, PUnit.unit, PUnit.unit, Set.mem_univ _⟩
  rotate_distinguished_triangle _ := ⟨fun _ => Set.mem_univ _, fun _ => Set.mem_univ _⟩
  complete_distinguished_triangle_morphism _ _ _ _ _ _ _ :=
    ⟨PUnit.unit, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- The (only) t-structure on `𝟎`. -/
def zeroT : TStructure ZeroCat where
  le _ := ⊤
  ge _ := ⊤
  le_shift _ _ _ _ _ _ := trivial
  ge_shift _ _ _ _ _ _ := trivial
  zero' _ _ _ _ _ := Subsingleton.elim _ _
  le_zero_le := le_rfl
  ge_one_le := le_rfl
  exists_triangle_zero_one _ :=
    ⟨zeroObj, zeroObj, trivial, trivial, PUnit.unit, PUnit.unit, PUnit.unit, Set.mem_univ _⟩

instance : MonoidalCategory ZeroCat where
  tensorObj _ _ := zeroObj
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  tensorUnit := zeroObj
  associator _ _ _ := zeroIso _ _
  leftUnitor _ := zeroIso _ _
  rightUnitor _ := zeroIso _ _
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

instance : HasCoproductsOfShape ℤ ZeroCat :=
  ⟨fun F => HasColimit.mk
    { cocone := { pt := zeroObj, ι := { app := fun _ => PUnit.unit } }
      isColimit := { desc := fun _ => PUnit.unit } }⟩

/-- The empty `Perfd`. -/
def emptyPerfd : AlgebraicGeometry.Perfectoid.PerfdData.{0, 0, 0} (Discrete PEmpty.{1}) where
  space := Discrete.functor fun x => x.elim
  ring :=
    { obj := fun X => X.unop.as.elim
      map := fun {X} => X.unop.as.elim
      map_id := fun X => X.unop.as.elim
      map_comp := fun {X} => X.unop.as.elim }
  IsAffinoid _ := False
  openImmersion := ⊤
  isOpenEmbedding {X} := X.as.elim
  compactSpace {X} := X.as.elim
  exists_point {X} := X.as.elim

/-- Every map is smooth (over the empty site). -/
def emptySm : AlgebraicGeometry.Perfectoid.PerfdData.CohomologicalSmoothness (Discrete PEmpty.{1})
    where
  IsSmooth _ := True
  isSmooth_of_isIso _ := trivial
  isSmooth_comp _ _ _ _ := trivial
  isSmooth_pullback_snd _ _ _ := trivial

/-- The constant coefficient system `D(X) = 𝟎`. -/
def zeroSheafTheory : emptyPerfd.SheafTheory emptySm fun _ => ZeroCat :=
  AlgebraicGeometry.Perfectoid.PerfdData.constT ZeroCat

/-- The root datum of `𝔾_m`: no roots, coweights `ℤ`. -/
def emptyDatum : RootPairing Empty ℤ (Module.Dual ℤ ℤ) ℤ where
  toLinearMap := LinearMap.id
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.id
  root := ⟨Empty.elim, fun a => a.elim⟩
  coroot := ⟨Empty.elim, fun a => a.elim⟩
  root_coroot_two i := i.elim
  reflectionPerm _ := Equiv.refl _
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- The (empty) base of `emptyDatum`. -/
def emptyBase : emptyDatum.Base where
  support := ∅
  linearIndepOn_root := by simp only [Finset.coe_empty, linearIndepOn_empty]
  linearIndepOn_coroot := by simp only [Finset.coe_empty, linearIndepOn_empty]
  root_mem_or_neg_mem i := i.elim
  coroot_mem_or_neg_mem i := i.elim

/-- Over `Λ = 0` any two representations are isomorphic. -/
def zeroRepIso {W : Type} [Group W] (A B : Rep.{0} PUnit.{1} W) : A ≅ B where
  hom := ConcreteCategory.ofHom (C := Rep.{0} PUnit.{1} W) 0
  inv := ConcreteCategory.ofHom (C := Rep.{0} PUnit.{1} W) 0
  hom_inv_id := Rep.hom_ext (Representation.IntertwiningMap.ext
    (LinearMap.ext fun _ => (Module.subsingleton PUnit.{1} A).elim _ _))
  inv_hom_id := Rep.hom_ext (Representation.IntertwiningMap.ext
    (LinearMap.ext fun _ => (Module.subsingleton PUnit.{1} B).elim _ _))

theorem zeroRep_hom_subsingleton {W : Type} [Group W] (A B : Rep.{0} PUnit.{1} W) :
    Subsingleton (A ⟶ B) :=
  ⟨fun _ _ => Rep.hom_ext (Representation.IntertwiningMap.ext
    (LinearMap.ext fun _ => (Module.subsingleton PUnit.{1} B).elim _ _))⟩

/-- `Λ = 0` with the trivial action, in `Rep_W(Λ)`. -/
def zeroRepObj (W : Type) [Group W] [TopologicalSpace W] :
    (Rep.continuousObjects PUnit.{1} W).FullSubcategory :=
  ⟨Rep.trivial PUnit.{1} W PUnit.{1}, Rep.trivial_mem_continuousObjects _ _⟩

/-- The trivial action of `W^I` on `H = Λ = 0`. -/
abbrev zeroAct (I : Type) : (I → PUnit.{1}) →* (PUnit.{1} ≃ₐ[PUnit.{1}] PUnit.{1}) := 1

/-- `Rep(Ǧ)` internal to `Rep_{W^I}(Λ)`, `Λ = 0`. -/
abbrev ZeroHopfComod (I : Type) : Type 1 :=
  ((Rep.continuousObjects PUnit.{1} (I → PUnit.{1})).inverseImage
    (HopfAlgebra.EquivariantComodule.forget (zeroAct I))).FullSubcategory

/-- `Λ = 0` as a representation of `Ǧ = Spec 0`. -/
def zeroHopfComodObj (I : Type) : ZeroHopfComod I :=
  ⟨{ V := Rep.trivial PUnit.{1} (I → PUnit.{1}) PUnit.{1}
     comodule :=
      { coact := 0
        coassoc := LinearMap.ext fun _ => Subsingleton.elim _ _
        coact_counit := LinearMap.ext fun _ => Subsingleton.elim _ _ }
     equivariant := fun _ => LinearMap.ext fun _ => Subsingleton.elim _ _ },
    Rep.trivial_mem_continuousObjects _ _⟩

theorem zeroHopfComod_hom_subsingleton (I : Type) (X Y : ZeroHopfComod I) :
    Subsingleton (X ⟶ Y) :=
  ⟨fun _ _ => ObjectProperty.hom_ext _ (Subtype.ext ((zeroRep_hom_subsingleton _ _).elim _ _))⟩

/-- Any two equivariant comodules over `Λ = 0` are isomorphic. -/
def zeroComodIso (I : Type) (X Y : HopfAlgebra.EquivariantComodule (zeroAct I)) : X ≅ Y where
  hom := ⟨(zeroRepIso _ _).hom, LinearMap.ext fun _ => Subsingleton.elim _ _⟩
  inv := ⟨(zeroRepIso _ _).inv, LinearMap.ext fun _ => Subsingleton.elim _ _⟩
  hom_inv_id := Subtype.ext ((zeroRep_hom_subsingleton _ _).elim _ _)
  inv_hom_id := Subtype.ext ((zeroRep_hom_subsingleton _ _).elim _ _)

end SatakeTannakianSanity
