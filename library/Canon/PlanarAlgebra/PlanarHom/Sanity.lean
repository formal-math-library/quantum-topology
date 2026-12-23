import Canon.PlanarAlgebra.PlanarHom
import Canon.Lemmas.PlanarAlgebra.RelabelOperations
import Canon.Lemmas.PlanarAlgebra.ChargePresentation
import Canon.Lemmas.PlanarAlgebra.ChargeTensor
import Canon.Lemmas.PlanarAlgebra.ColourPermutation
import Canon.Lemmas.PlanarAlgebra.PresentationCongr
import Canon.Lemmas.PlanarAlgebra.SelfLabelled
import Canon.Lemmas.PlanarAlgebra.TensorPresentation
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Tests for homomorphisms of planar algebras

* Properties: a homomorphism is unital, multiplicative, respects inclusions and annular tangles
  without inner labels, is determined by the boxes, composes, and the inverse of a bijective one
  is one (Jones, Proposition 1.19).
* Canonical labels: every presentation extends in exactly one way to one on the elements; two
  presentations, on any labels, define the same structure exactly when their extensions agree;
  a homomorphism commutes with all tangles labelled by elements (Proposition 1.20); the image is
  closed under tangles; a choice of images of the labels gives a homomorphism exactly when the
  relations hold (Definition 1.17).
* Examples: the identity and, for tensors on a set of colours, every permutation of the colours.
* Non-examples: the zero maps; doubling; the identity of scalars between planar algebras with
  different loop values, which is an algebra isomorphism of every level respecting the inclusions.
-/

namespace PlanarAlgebraB.PlanarHomSanity

universe u v v' v'' w

open Presentation WordCalc

section Properties

variable {K : Type w} [CommRing K] {L : ℕ → Type u} {P : ℕ → Type v} {P' : ℕ → Type v'}
  {P'' : ℕ → Type v''} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)] [∀ k, Ring (P' k)]
  [∀ k, Algebra K (P' k)] [∀ k, Ring (P'' k)] [∀ k, Algebra K (P'' k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)} {incl' : ∀ k, P' k →ₐ[K] P' (k + 1)}
  {incl'' : ∀ k, P'' k →ₐ[K] P'' (k + 1)}
  {Φ : Presentation K L P incl} {Φ' : Presentation K P' P' incl'}
  {Φ'' : Presentation K P'' P'' incl''} {Γ : ∀ k, P k →ₗ[K] P' k}

/-- Two linear maps on a level agree if they agree on the values of tangles. -/
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module K M] (Φ : Presentation K L P incl)
    {k : ℕ} {f g : P k →ₗ[K] M}
    (h : ∀ T, f (Φ.toFun k (MonoidAlgebra.of K _ T)) = g (Φ.toFun k (MonoidAlgebra.of K _ T))) :
    f = g := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := Φ.surjective k x
  induction y using MonoidAlgebra.induction_on with
  | of T => exact h T
  | add y y' hy hy' => simp only [map_add, hy, hy']
  | smul c y hy => simp only [map_smul, hy]

/-- A homomorphism takes the unit to the unit. -/
theorem map_one_level (h : Φ.IsPlanarHom Φ' Γ) (k : ℕ) : Γ k 1 = 1 := by
  have e := h.2 k 1
  rwa [Φ.toFun_of_one, TangleB.relabel_one, Φ'.toFun_of_one] at e

/-- A homomorphism is multiplicative. -/
theorem map_mul_level (h : Φ.IsPlanarHom Φ' Γ) (k : ℕ) (x y : P k) :
    Γ k (x * y) = Γ k x * Γ k y := by
  have key : (Γ k).comp (LinearMap.mulRight K y) = (LinearMap.mulRight K (Γ k y)).comp (Γ k) := by
    refine linearMap_ext Φ fun T => ?_
    have key' : (Γ k).comp (LinearMap.mulLeft K (Φ.toFun k (MonoidAlgebra.of K _ T))) =
        (LinearMap.mulLeft K (Γ k (Φ.toFun k (MonoidAlgebra.of K _ T)))).comp (Γ k) := by
      refine linearMap_ext Φ fun T' => ?_
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
      rw [← map_mul, ← map_mul, h.2, h.2, h.2, TangleB.relabel_mul, map_mul, map_mul]
    exact LinearMap.congr_fun key' y
  exact LinearMap.congr_fun key x

/-- A homomorphism respects the inclusions. -/
theorem map_incl (h : Φ.IsPlanarHom Φ' Γ) (k : ℕ) (x : P k) :
    Γ (k + 1) (incl k x) = incl' k (Γ k x) := by
  have key : (Γ (k + 1)).comp (incl k).toLinearMap = (incl' k).toLinearMap.comp (Γ k) := by
    refine linearMap_ext Φ fun T => ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [← Φ.map_addStrand, h.2, h.2, TangleB.relabel_addStrand, Φ'.map_addStrand]
  exact LinearMap.congr_fun key x

/-- A homomorphism intertwines the two closings of strings. -/
theorem map_closings (h : Φ.IsPlanarHom Φ' Γ) (k : ℕ) (T : TangleB L false (k + 1) (k + 1))
    (T' : TangleB P' false (k + 1) (k + 1))
    (e : Γ (k + 1) (Φ.toFun (k + 1) (MonoidAlgebra.of K _ T)) =
      Φ'.toFun (k + 1) (MonoidAlgebra.of K _ T')) :
    Γ k (Φ.toFun k (MonoidAlgebra.of K _ T.closeRight)) =
        Φ'.toFun k (MonoidAlgebra.of K _ T'.closeRight) ∧
      Γ (k + 1) (Φ.toFun (k + 1) (MonoidAlgebra.of K _ T.capLeft)) =
        Φ'.toFun (k + 1) (MonoidAlgebra.of K _ T'.capLeft) := by
  rw [h.2] at e
  rw [h.2, h.2, TangleB.relabel_closeRight, TangleB.relabel_capLeft]
  exact ⟨Φ'.toFun_closeRight_congr e, Φ'.toFun_capLeft_congr e⟩

/-- A homomorphism is determined by its values on the boxes. -/
theorem eq_of_box_eq {Γ' : ∀ k, P k →ₗ[K] P' k} (h : Φ.IsPlanarHom Φ' Γ)
    (h' : Φ.IsPlanarHom Φ' Γ')
    (hb : ∀ j l, Γ j (Φ.toFun j (MonoidAlgebra.of K _ (TangleB.box l))) =
      Γ' j (Φ.toFun j (MonoidAlgebra.of K _ (TangleB.box l)))) (k : ℕ) : Γ k = Γ' k :=
  linearMap_ext Φ fun T => by
    rw [h.2, h'.2, show (fun j l => Γ j (Φ.toFun j (MonoidAlgebra.of K _ (TangleB.box l)))) =
      fun j l => Γ' j (Φ.toFun j (MonoidAlgebra.of K _ (TangleB.box l))) from
      funext fun j => funext (hb j)]

/-- The composite of two homomorphisms is a homomorphism. -/
theorem comp (h : Φ.IsPlanarHom Φ' Γ) {Γ' : ∀ k, P' k →ₗ[K] P'' k}
    (h' : Φ'.IsPlanarHom Φ'' Γ') :
    Φ.IsPlanarHom Φ'' (fun k => (Γ' k).comp (Γ k)) := by
  refine ⟨h'.1, fun k T => ?_⟩
  simp only [LinearMap.comp_apply]
  rw [h.2, h'.2, TangleB.relabel_relabel]
  simp only [h.1]

/-- A presentation labelled by its own elements maps to itself by the identity. -/
theorem id_iff (Ψ : Presentation K P' P' incl') :
    Ψ.IsPlanarHom Ψ (fun _ => LinearMap.id) ↔
      ∀ (k : ℕ) (x : P' k), Ψ.toFun k (MonoidAlgebra.of K _ (TangleB.box x)) = x := by
  refine ⟨fun h => h.1, fun hb => ⟨hb, fun k T => ?_⟩⟩
  simp only [LinearMap.id_apply]
  rw [show (fun j l => Ψ.toFun j (MonoidAlgebra.of K _ (TangleB.box l))) = fun j (l : P' j) => l
    from funext fun j => funext (hb j), TangleB.relabel_id]

/-- The inverse of a bijective homomorphism is one (Jones, Proposition 1.19). -/
theorem symm {Ψ : Presentation K P P incl} (e : ∀ k, P k ≃ₗ[K] P' k)
    (hb : ∀ (k : ℕ) (x : P k), Ψ.toFun k (MonoidAlgebra.of K _ (TangleB.box x)) = x)
    (h : Ψ.IsPlanarHom Φ' fun k => (e k).toLinearMap) :
    Φ'.IsPlanarHom Ψ fun k => (e k).symm.toLinearMap := by
  refine ⟨hb, fun k T => (e k).injective ?_⟩
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  have h2 := h.2 k (TangleB.relabel
    (fun j l => (e j).symm (Φ'.toFun j (MonoidAlgebra.of K _ (TangleB.box l)))) T)
  simp only [LinearEquiv.coe_coe, hb, TangleB.relabel_relabel, h.1,
    LinearEquiv.apply_symm_apply, TangleB.relabel_id] at h2 ⊢
  exact h2.symm

end Properties

section Canonical

variable {K : Type w} [CommRing K] {L : ℕ → Type u} {L₁ : ℕ → Type v''} {P : ℕ → Type v}
  {P' : ℕ → Type v'} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)] [∀ k, Ring (P' k)]
  [∀ k, Algebra K (P' k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}
  {incl' : ∀ k, P' k →ₐ[K] P' (k + 1)} {Φ : Presentation K L P incl}
  {Φ₁ : Presentation K L₁ P incl} {Φ' : Presentation K P' P' incl'}
  {Ψ Ψ₁ : Presentation K P P incl} {Γ : ∀ k, P k →ₗ[K] P' k}

/-- **Every presentation can be altered to one on the elements defining the same structure**
(Jones, Remark (ii) after Definition 1.17). -/
theorem exists_canonical (Φ : Presentation K L P incl) :
    ∃ Ψ : Presentation K P P incl, Φ.IsPlanarHom Ψ fun _ => LinearMap.id := by
  obtain ⟨Ψ, hbox, h⟩ := Φ.exists_selfLabelled
  exact ⟨Ψ, hbox, h⟩

/-- **The altered presentation is unique**, so nothing depends on a choice. -/
theorem canonical_unique (h : Φ.IsPlanarHom Ψ fun _ => LinearMap.id)
    (h₁ : Φ.IsPlanarHom Ψ₁ fun _ => LinearMap.id) (k : ℕ) : Ψ₁.toFun k = Ψ.toFun k :=
  Φ.selfLabelled_unique h.1 h.2 h₁.1 h₁.2 k

/-- **Two presentations on different labels define the same structure exactly when they have
the same extension to the elements.** -/
theorem sameStructure_iff (h : Φ.IsPlanarHom Ψ fun _ => LinearMap.id)
    (h₁ : Φ₁.IsPlanarHom Ψ₁ fun _ => LinearMap.id) :
    (Φ.IsPlanarHom Ψ₁ fun _ => LinearMap.id) ↔ ∀ k, Ψ₁.toFun k = Ψ.toFun k := by
  refine ⟨canonical_unique h, fun e => ⟨h₁.1, fun k T => ?_⟩⟩
  rw [e k]
  exact h.2 k T

/-- To define the same structure is symmetric in the two presentations. -/
theorem sameStructure_comm (h : Φ.IsPlanarHom Ψ fun _ => LinearMap.id)
    (h₁ : Φ₁.IsPlanarHom Ψ₁ fun _ => LinearMap.id) :
    (Φ.IsPlanarHom Ψ₁ fun _ => LinearMap.id) ↔ Φ₁.IsPlanarHom Ψ fun _ => LinearMap.id := by
  rw [sameStructure_iff h h₁, sameStructure_iff h₁ h]
  exact ⟨fun e k => (e k).symm, fun e k => (e k).symm⟩

/-- **Proposition 1.20**: on the source the labels do not matter, a homomorphism commutes with
the tangles labelled by arbitrary elements. -/
theorem isPlanarHom_iff_intertwines (hΨ : Φ.IsPlanarHom Ψ fun _ => LinearMap.id) :
    Φ.IsPlanarHom Φ' Γ ↔ (∀ (k : ℕ) (x : P' k),
        Φ'.toFun k (MonoidAlgebra.of K _ (TangleB.box x)) = x) ∧
      ∀ (k : ℕ) (T : TangleB P false k k), Γ k (Ψ.toFun k (MonoidAlgebra.of K _ T)) =
        Φ'.toFun k (MonoidAlgebra.of K _ (TangleB.relabel (fun j x => Γ j x) T)) := by
  refine ⟨fun h => ⟨h.1, fun k T => ?_⟩, fun h => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := T.exists_ofWord
    have e₁ := Φ.wordValue_map_eq_expand h.1 h.2 v (u := []) rfl hv
    have e₂ := Φ.wordValue_map_eq_expand (Γ := fun _ => LinearMap.id) hΨ.1 hΨ.2 v (u := []) rfl hv
    have e : v.map (Slice.relabel fun _ (x : P _) => x) = v := by
      rw [List.map_congr_left fun g _ => Slice.relabel_id g, List.map_id']
    simp only [List.map_nil, List.nil_append, LinearMap.id_apply, e] at e₁ e₂
    rw [Ψ.wordValue_of_valid hv] at e₂
    rw [Φ'.wordValue_of_valid ((valid_map_relabel _).2 hv)] at e₁
    rw [e₂]
    exact e₁.symm
  · refine ⟨h.1, fun k T => ?_⟩
    have hT := hΨ.2 k T
    simp only [LinearMap.id_apply] at hT
    rw [hT, h.2, TangleB.relabel_relabel]

/-- **Images of the labels give a homomorphism exactly when they send every relation of the
source to a relation of the target** (Jones, Definition 1.17). -/
theorem exists_hom_iff_ker_le (α : ∀ j, L j → P' j)
    (hbox : ∀ (k : ℕ) (x : P' k), Φ'.toFun k (MonoidAlgebra.of K _ (TangleB.box x)) = x) :
    (∀ k y, Φ.toFun k y = 0 →
      Φ'.toFun k (MonoidAlgebra.mapDomain (TangleB.relabel α) y) = 0) ↔
    ∃ Γ : ∀ k, P k →ₗ[K] P' k, Φ.IsPlanarHom Φ' Γ ∧
      ∀ j l, Γ j (Φ.toFun j (MonoidAlgebra.of K _ (TangleB.box l))) = α j l := by
  set R : ∀ k, TangleB L false k k →* TangleB P' false k k := fun k =>
    { toFun := TangleB.relabel α
      map_one' := TangleB.relabel_one α
      map_mul' := TangleB.relabel_mul α }
  constructor
  · intro hker
    have hle : ∀ k, (Φ.toFun k).toLinearMap.ker ≤
        ((Φ'.toFun k).comp (MonoidAlgebra.mapDomainAlgHom K K (R k))).toLinearMap.ker :=
      fun k y hy => hker k y hy
    refine ⟨fun k => ((Φ.toFun k).toLinearMap.ker.liftQ _ (hle k)).comp
      (LinearMap.quotKerEquivOfSurjective _ (Φ.surjective k)).symm.toLinearMap, ?_⟩
    set Γ := fun k => ((Φ.toFun k).toLinearMap.ker.liftQ _ (hle k)).comp
      (LinearMap.quotKerEquivOfSurjective _ (Φ.surjective k)).symm.toLinearMap
    have hΓ : ∀ k T, Γ k (Φ.toFun k (MonoidAlgebra.of K _ T)) =
        Φ'.toFun k (MonoidAlgebra.of K _ (TangleB.relabel α T)) := by
      intro k T
      have e : (LinearMap.quotKerEquivOfSurjective (Φ.toFun k).toLinearMap (Φ.surjective k)).symm
          (Φ.toFun k (MonoidAlgebra.of K _ T)) = Submodule.Quotient.mk (MonoidAlgebra.of K _ T) := by
        rw [LinearEquiv.symm_apply_eq]
        exact (LinearMap.quotKerEquivOfSurjective_apply_mk (Φ.toFun k).toLinearMap _ _).symm
      simp only [Γ, LinearMap.comp_apply, LinearEquiv.coe_coe, e, Submodule.liftQ_apply]
      simp [R]
    have hb : ∀ j l, Γ j (Φ.toFun j (MonoidAlgebra.of K _ (TangleB.box l))) = α j l := fun j l => by
      rw [hΓ, TangleB.relabel_box, hbox]
    exact ⟨⟨hbox, fun k T => by rw [hΓ]; simp only [hb]⟩, hb⟩
  · rintro ⟨Γ, h, hb⟩ k y hy
    have e : ∀ z, Φ'.toFun k (MonoidAlgebra.mapDomain (TangleB.relabel α) z) =
        Γ k (Φ.toFun k z) := by
      intro z
      induction z using MonoidAlgebra.induction_on with
      | of T =>
        rw [h.2, show (fun j l => Γ j (Φ.toFun j (MonoidAlgebra.of K _ (TangleB.box l)))) = α from
          funext fun j => funext (hb j)]
        simp
      | add y y' h₁ h₂ => simp [MonoidAlgebra.mapDomain_add, h₁, h₂]
      | smul c y h₁ => simp [MonoidAlgebra.mapDomain_smul, h₁]
    rw [e, hy, map_zero]

/-- **The image of a homomorphism is a planar subalgebra**: the value of a tangle labelled in the
image lies in it. -/
theorem range_closed (h : Φ.IsPlanarHom Φ' Γ) (k : ℕ)
    (S : TangleB (fun j => (Γ j).range) false k k) :
    Φ'.toFun k (MonoidAlgebra.of K _ (TangleB.relabel (fun _ x => x.1) S)) ∈ (Γ k).range := by
  obtain ⟨Ψ, hΨ⟩ := exists_canonical Φ
  choose g hg using fun (j : ℕ) (x : (Γ j).range) => x.2
  refine ⟨Ψ.toFun k (MonoidAlgebra.of K _ (TangleB.relabel g S)), ?_⟩
  rw [((isPlanarHom_iff_intertwines hΨ).1 h).2, TangleB.relabel_relabel]
  simp only [hg]

end Canonical

section Tensors

open WordCalc

variable (K : Type w) [CommRing K] {I : Type v} [Fintype I] [DecidableEq I] [Nonempty I]

/-- In the tensors on the colours the box labelled `x` has the value `x`. -/
theorem tensor_box (k : ℕ) (x : Matrix (Fin k → I) (Fin k → I) K) :
    (Presentation.ofTensor K I).toFun k
      (MonoidAlgebra.of K _ (TangleB.box (L := fun j => Matrix (Fin j → I) (Fin j → I) K) x)) =
      x := by
  rw [Presentation.ofTensor_toFun_of, Tensor.eval_box]

/-- The renaming of colours by `σ` on the matrices at level `k`. -/
noncomputable def rename (σ : I ≃ I) (k : ℕ) :
    Matrix (Fin k → I) (Fin k → I) K ≃ₗ[K] Matrix (Fin k → I) (Fin k → I) K :=
  Matrix.reindexLinearEquiv K K (Equiv.arrowCongr (Equiv.refl (Fin k)) σ)
    (Equiv.arrowCongr (Equiv.refl (Fin k)) σ)

omit [Nonempty I] in
/-- The operators of a word with changed labels. -/
theorem wordOp_relabel {L : ℕ → Type u} {L' : ℕ → Type v'} (f : ∀ j, L j → L' j)
    (τ : ∀ j, L' j → Matrix (Fin j → I) (Fin j → I) K) :
    ∀ w : List (Slice L), wordOp τ (w.map (Slice.relabel f)) = wordOp (fun j l => τ j (f j l)) w
  | [] => rfl
  | (i, t) :: w => by
    rcases t with (_ | _) | ⟨j, y⟩ <;>
      rw [List.map_cons] <;> simp only [Slice.relabel, wordOp_cons, wordOp_relabel f τ w] <;> rfl

/-- **Every permutation of the colours is an automorphism of the planar algebra of tensors.** -/
theorem isPlanarHom_rename (σ : I ≃ I) :
    (Presentation.ofTensor K I).IsPlanarHom (Presentation.ofTensor K I)
      fun k => (rename K σ k).toLinearMap := by
  refine ⟨tensor_box K, fun k T => ?_⟩
  obtain ⟨w, hw, rfl⟩ := T.exists_ofWord
  simp only [LinearEquiv.coe_coe, tensor_box]
  rw [Presentation.ofTensor_toFun_of, Presentation.ofTensor_toFun_of, TangleB.relabel_ofWord,
    Tensor.eval_ofWord, Tensor.eval_ofWord, wordOp_relabel]
  ext α β
  obtain ⟨α, rfl⟩ : ∃ a : Fin k → I, σ ∘ a = α := ⟨σ.symm ∘ α, by ext; simp⟩
  obtain ⟨β, rfl⟩ : ∃ b : Fin k → I, σ ∘ b = β := ⟨σ.symm ∘ β, by ext; simp⟩
  rw [toMat_wordOp_perm σ (τ := fun j (y : Matrix (Fin j → I) (Fin j → I) K) => y) w
    fun i j y _ α β => by simp [rename, Equiv.arrowCongr, Function.comp_def]]
  simp [rename, Equiv.arrowCongr, Function.comp_def]

/-- On two colours the exchange is an automorphism other than the identity. -/
theorem rename_swap_ne_refl :
    rename ℂ (Equiv.swap false true) 1 ≠ LinearEquiv.refl ℂ _ := by
  intro h
  have h1 := congrFun (congrFun (LinearEquiv.congr_fun h
    (Matrix.single (fun _ => false) (fun _ => false) (1 : ℂ))) fun _ => false) fun _ => false
  simp [rename, Equiv.arrowCongr, Function.comp_def, funext_iff] at h1

/-- The zero maps are no homomorphism. -/
theorem not_isPlanarHom_zero :
    ¬ (Presentation.ofTensor ℂ Bool).IsPlanarHom (Presentation.ofTensor ℂ Bool) fun _ => 0 := by
  intro h
  exact zero_ne_one (congrFun (congrFun (map_one_level h 0) default) default)

/-- Twice the identity is no homomorphism. -/
theorem not_isPlanarHom_two :
    ¬ (Presentation.ofTensor ℂ Bool).IsPlanarHom (Presentation.ofTensor ℂ Bool)
      fun _ => (2 : ℂ) • LinearMap.id := by
  intro h
  have h1 := congrFun (congrFun (map_one_level h 0) default) default
  simp at h1

end Tensors

section Charge

/-- The scalars presented by a unit `c` raised to the charge, labelled by the scalars. -/
theorem charge_box_value (c : ℂˣ) (k : ℕ) (x : ℂ) :
    (Presentation.ofCharge (fun _ => ℂ) c).toFun k
      (MonoidAlgebra.of ℂ _ (TangleB.box (L := fun _ => ℂ) x)) = 1 := by
  rw [Presentation.ofCharge_toFun, chargeFun_of, Tensor.charge_box, zpow_zero, Units.val_one]

/-- A target not labelled by its own elements admits no homomorphism: in the scalars presented
by charges every box has the value `1`. -/
theorem not_isPlanarHom_charge_target (c : ℂˣ) {L : ℕ → Type} {P : ℕ → Type} [∀ k, Ring (P k)]
    [∀ k, Algebra ℂ (P k)] {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} (Φ : Presentation ℂ L P incl)
    (Γ : ∀ k, P k →ₗ[ℂ] ℂ) :
    ¬ Φ.IsPlanarHom (Presentation.ofCharge (fun _ => ℂ) c) Γ := fun h => by
  have h1 := h.1 0 0
  rw [charge_box_value] at h1
  exact one_ne_zero h1

/-- The scalars of level `k` read as the tensors on one colour. -/
noncomputable def toOneColour (k : ℕ) : ℂ →ₐ[ℂ] Matrix (Fin k → Unit) (Fin k → Unit) ℂ :=
  Algebra.ofId ℂ _

/-- Algebra maps of all levels that respect the inclusions need not be a homomorphism: the loops
have different values. -/
theorem not_isPlanarHom_toOneColour {L : ℕ → Type} (c : ℂˣ) (hc : (c : ℂ) ≠ 1) :
    (∀ k x, toOneColour (k + 1) x = inclMat ℂ Unit k (toOneColour k x)) ∧
      ¬ (Presentation.ofCharge L c).IsPlanarHom (Presentation.ofTensor ℂ Unit)
        fun k => (toOneColour k).toLinearMap := by
  refine ⟨fun k x => ((inclMat ℂ Unit k).commutes x).symm, fun h => hc ?_⟩
  have h0 := h.2 0 (TangleB.closeRight (1 : TangleB L false 1 1))
  rw [Presentation.ofCharge_toFun, chargeFun_of, TangleB.charge_closeRight, TangleB.charge_one,
    TangleB.relabel_closeRight, TangleB.relabel_one, Presentation.ofTensor_toFun_of,
    Tensor.eval_closeRight_one] at h0
  have h1 := congrFun (congrFun h0 default) default
  simpa [toOneColour, Algebra.ofId_apply, Matrix.algebraMap_matrix_apply] using h1

/-- Changing labels keeps the charge. -/
theorem charge_relabel {L L₁ : ℕ → Type u} (f : ∀ j, L j → L₁ j) {k : ℕ}
    (T : TangleB L false k k) : (TangleB.relabel f T).charge = T.charge := by
  obtain ⟨w, hw, rfl⟩ := T.exists_ofWord
  show PlanarAlgebraB.charge false (w.map (Slice.relabel f)) = PlanarAlgebraB.charge false w
  simp only [PlanarAlgebraB.charge, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun g _ => ?_)
  rcases g with ⟨i, (_ | _) | x⟩ <;> rfl

/-- **Different structures on one algebra**: for different loop values the presentations by
charges do not define the same structure, although their levels and inclusions are equal. -/
theorem not_sameStructure_ofCharge {L : ℕ → Type} {c c' : ℂˣ} (hc : c ≠ c') :
    ∃ Ψ : Presentation ℂ (fun _ => ℂ) (fun _ => ℂ) (fun _ => AlgHom.id ℂ ℂ),
      (Presentation.ofCharge L c').IsPlanarHom Ψ (fun _ => LinearMap.id) ∧
        ¬ (Presentation.ofCharge L c).IsPlanarHom Ψ fun _ => LinearMap.id := by
  obtain ⟨Ψ, hΨ⟩ := exists_canonical (Presentation.ofCharge L c')
  refine ⟨Ψ, hΨ, fun h => hc ?_⟩
  have h0 := h.2 0 (TangleB.closeRight (1 : TangleB L false 1 1))
  have h1 := hΨ.2 0 (TangleB.closeRight (1 : TangleB L false 1 1))
  rw [TangleB.relabel_closeRight, TangleB.relabel_one] at h0 h1
  simp only [LinearMap.id_apply, Presentation.ofCharge_toFun, chargeFun_of,
    TangleB.charge_closeRight, TangleB.charge_one] at h0 h1
  exact Units.ext (by simpa using h0.trans h1.symm)

/-- **The same structure on different labels**: the loop value decides the extension to the
elements, whatever nonempty labels are used. -/
theorem sameStructure_ofCharge {L L₁ : ℕ → Type} [∀ j, Inhabited (L j)] (c : ℂˣ)
    {Ψ : Presentation ℂ (fun _ => ℂ) (fun _ => ℂ) (fun _ => AlgHom.id ℂ ℂ)}
    (h : (Presentation.ofCharge L c).IsPlanarHom Ψ fun _ => LinearMap.id) :
    (Presentation.ofCharge L₁ c).IsPlanarHom Ψ fun _ => LinearMap.id := by
  refine ⟨h.1, fun k T => ?_⟩
  have hT := h.2 k (TangleB.relabel (fun _ _ => default) T)
  rw [TangleB.relabel_relabel] at hT
  simp only [LinearMap.id_apply, Presentation.ofCharge_toFun, chargeFun_of, charge_relabel,
    Tensor.charge_box, zpow_zero, Units.val_one] at hT ⊢
  exact hT

end Charge

end PlanarAlgebraB.PlanarHomSanity
