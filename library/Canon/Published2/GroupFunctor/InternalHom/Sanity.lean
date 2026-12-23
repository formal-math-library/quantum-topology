/-
Tests of the internal hom from a representation of a factor.
-/
import Canon.Lemmas.Links2.GroupFunctor.Scalar
import Canon.Published2.GroupFunctor.InternalHom
import Canon.Published2.GroupFunctor.InternalHomAdjunction

/-!
# Tests: the internal hom from a representation of a factor

Let `X` be the external tensor product of the lines of weights `m` and `n` of two multiplicative
groups.

* The internal hom from the line of weight `n` to `X` is the line of weight `m`.
* The internal hom from the line of any other weight to `X` is zero.

The internal hom from the trivial line consists of the vectors that are fixed by the second factor,
and the internal hom from `b` to `X` represents the morphisms from external tensor products with `b`
to `X`.
-/

namespace Published2.GroupFunctor.InternalHomTest

universe u

open CategoryTheory TensorProduct MonoidalCategory CartesianMonoidalCategory

noncomputable section

variable (k : Type u) [Field k]

/-- The external tensor product of the lines of weights `m` and `n`. -/
abbrev line (m n : ℤ) : Rep (unitsFunctor k ⊗ unitsFunctor k) :=
  ((Rep.externalProduct (fst _ _) (snd _ _)).obj ⟨k, weight k m⟩).obj ⟨k, weight k n⟩

/-- The point `(s, t)` acts on the external tensor product of the lines of weights `m` and `n` by
`s ^ m * t ^ n`. -/
theorem line_act (m n : ℤ) (R : CommAlgCat.{u} k) (s t : Rˣ) :
    (line k m n).act R (s, t) = (((s ^ m * t ^ n : Rˣ) : R) • LinearMap.id : Module.End R _) :=
  hom_ext_baseMul fun x y => by
    refine (Rep.tensorObj_act ((Rep.restrict (fst _ _)).obj ⟨k, weight k m⟩)
      ((Rep.restrict (snd _ _)).obj ⟨k, weight k n⟩) R (s, t) x y).trans ?_
    change baseMul (((s ^ m : Rˣ) : R) • x) (((t ^ n : Rˣ) : R) • y) = _
    rw [map_smul, LinearMap.map_smul₂, smul_smul, mul_comm, ← Units.val_mul]
    rfl

theorem line_act_inl (m n : ℤ) (R : CommAlgCat.{u} k) (s : Rˣ) :
    (line k m n).act R (((inl _ _).app R).hom s) =
      (((s ^ m : Rˣ) : R) • LinearMap.id : Module.End R _) :=
  (line_act k m n R s 1).trans (by rw [one_zpow, mul_one])

theorem line_act_inr (m n : ℤ) (R : CommAlgCat.{u} k) (t : Rˣ) :
    (line k m n).act R (((inr _ _).app R).hom t) =
      (((t ^ n : Rˣ) : R) • LinearMap.id : Module.End R _) :=
  (line_act k m n R 1 t).trans (by rw [one_zpow, one_mul])

/-- A point of the first factor acts on the internal hom by composition: if it sends `1 ⊗ f` to
`∑ rᵢ ⊗ fᵢ`, then it sends `1 ⊗ f y` to `∑ rᵢ ⊗ fᵢ y`. -/
theorem internalHom_act {k : Type u} [Field k] {G₁ G₂ : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    (b : Rep G₂) [Module.Finite k b] (X : Rep (G₁ ⊗ G₂)) (R : CommAlgCat.{u} k) (g : G₁.obj R)
    (y : R ⊗[k] homSnd b X) : homEval (homSnd b X) R (((Rep.internalHom b).obj X).act R g y) =
      X.act R (((inl G₁ G₂).app R).hom g) ∘ₗ homEval (homSnd b X) R y :=
  homEval_homEnd ..

/-- If a point of the first factor acts on `X` as a scalar, then it acts on the internal homs to `X`
as this scalar. -/
theorem internalHom_act_smul {k : Type u} [Field k] {G₁ G₂ : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    (b : Rep G₂) [Module.Finite k b] (X : Rep (G₁ ⊗ G₂)) {R : CommAlgCat.{u} k} {g : G₁.obj R}
    {c : R}
    (h : X.act R (((inl G₁ G₂).app R).hom g) = (c • LinearMap.id : Module.End R _))
    (y : R ⊗[k] homSnd b X) : ((Rep.internalHom b).obj X).act R g y = c • y := by
  refine injective_homEval (homSnd b X) R ((internalHom_act b X R g y).trans ?_)
  rw [h, map_smul, LinearMap.smul_comp, LinearMap.id_comp]

/-- The internal hom from the line of weight `n` is the line of weight `m`. -/
theorem internalHom_line (m n : ℤ) :
    Nonempty ((Rep.internalHom (⟨k, weight k n⟩ : Rep (unitsFunctor k))).obj
      (((Rep.externalProduct (fst _ _) (snd _ _)).obj ⟨k, weight k m⟩).obj ⟨k, weight k n⟩) ≅
        ⟨k, weight k m⟩) := by
  have h : homSnd (⟨k, weight k n⟩ : Rep (unitsFunctor k)) (line k m n) = ⊤ :=
    eq_top_iff.2 fun f _ R t => LinearMap.ext fun x =>
      (LinearMap.congr_fun (line_act_inr k m n R t) (f.baseChange R x)).trans
        (map_smul (f.baseChange R) ((t ^ n : Rˣ) : R) x).symm
  let e := ((LinearEquiv.ofTop _ h).trans (LinearMap.ringLmapEquivSelf k k (k ⊗[k] k))).trans
    (TensorProduct.lid k k)
  refine ⟨Rep.isoOfLinearEquiv e fun R s => LinearMap.ext fun y => ?_⟩
  exact (map_smul (e.toLinearMap.baseChange R) ((s ^ m : Rˣ) : R) y).symm.trans (congrArg _
    (internalHom_act_smul (⟨k, weight k n⟩ : Rep (unitsFunctor k)) (line k m n)
      (line_act_inl k m n R s) y).symm)

theorem eq_zero_of_mem_homSnd {m n l : ℤ} (h : l ≠ n) (f : k →ₗ[k] k ⊗[k] k)
    (hf : f ∈ homSnd (⟨k, weight k l⟩ : Rep (unitsFunctor k)) (line k m n)) : f = 0 := by
  have e := eq_zero_of_weightHom_comp k h ((TensorProduct.lid k k).toLinearMap ∘ₗ f) fun R t =>
    LinearMap.ext fun x => by
      rw [LinearMap.baseChange_comp]
      exact (map_smul ((TensorProduct.lid k k).toLinearMap.baseChange R) ((t ^ n : Rˣ) : R)
        (f.baseChange R x)).symm.trans (congrArg ((TensorProduct.lid k k).toLinearMap.baseChange R)
          ((LinearMap.congr_fun (line_act_inr k m n R t) (f.baseChange R x)).symm.trans
            (LinearMap.congr_fun (hf R t) x)))
  exact LinearMap.ext fun x => (TensorProduct.lid k k).injective
    ((LinearMap.congr_fun e x).trans (map_zero _).symm)

/-- The internal hom from the line of another weight is zero. -/
theorem internalHom_line_of_ne {m n l : ℤ} (h : l ≠ n) :
    Subsingleton ((Rep.internalHom (⟨k, weight k l⟩ : Rep (unitsFunctor k))).obj (line k m n)) :=
  subsingleton_of_forall_eq 0 fun f => Subtype.ext (eq_zero_of_mem_homSnd k h f.1 f.2)

/-- The internal hom from the trivial line consists of the vectors fixed by the second factor. -/
theorem internalHom_trivial {k : Type u} [Field k] {G₁ G₂ : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    [Module.Finite k (Rep.trivial G₂ k)] (X : Rep (G₁ ⊗ G₂)) (x : X) :
    (∃ f : (Rep.internalHom (Rep.trivial G₂ k)).obj X, f.1 (1 : k) = x) ↔
      ∀ (R : CommAlgCat.{u} k) (h : G₂.obj R),
        X.act R (((inr G₁ G₂).app R).hom h) (1 ⊗ₜ x) = 1 ⊗ₜ x := by
  refine ⟨?_, fun h => ⟨⟨LinearMap.toSpanSingleton k X x, fun R g => hom_ext_one_tmul
    fun (c : k) => ?_⟩, one_smul k x⟩⟩
  · rintro ⟨f, rfl⟩ R h
    exact LinearMap.congr_fun (f.2 R h) (1 ⊗ₜ (1 : k))
  · change X.act R (((inr G₁ G₂).app R).hom g) (1 ⊗ₜ (c • x)) = 1 ⊗ₜ (c • x)
    rw [tmul_smul, ← algebraMap_smul R c, map_smul, h]

/-- The internal hom represents the morphisms from the external tensor products with `b`. -/
theorem internalHom_represents {k : Type u} [Field k] {G₁ G₂ : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    (b : Rep G₂) [Module.Finite k b] (X : Rep (G₁ ⊗ G₂)) (a : Rep G₁) :
    ∃ e : (((Rep.externalProduct (fst G₁ G₂) (snd G₁ G₂)).obj a).obj b ⟶ X) ≃
        (a ⟶ (Rep.internalHom b).obj X), ∀ φ (x : a) (y : b),
      ((e φ).1 x).1 y = Rep.Hom.toLinearMap φ (x ⊗ₜ y) :=
  ⟨(Rep.internalHomAdjunction b).homEquiv a X, fun φ x y => by
    rw [Rep.internalHomAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
    rfl⟩

end

end Published2.GroupFunctor.InternalHomTest
