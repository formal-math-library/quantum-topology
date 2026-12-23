/-
Tests for tangential structures on submanifolds.
-/
import Canon.Bordism.Higher.StructuredBoxBordism
import Canon.Geometry.Manifold.VectorBundle.TangentialStructure
import Canon.Lemmas.Bordism.Higher.StructuredBoxBordism
import Canon.Lemmas.Bordism.Higher.UnitSphereTangent
import Canon.Lemmas.Links3.Submanifold.CircleFraming
import Canon.Published3.Submanifold.TangentialStructure

/-!
# Tests for tangential structures on submanifolds

* For a bordism embedded in a box, the `(X, E)`-structures are those of
  `HigherBord.IsStructuredBoxBordism`.
* On `ℝⁿ` the structures are those of `VectorBundle.TangentialStructure` for the smooth manifold.
* The bundle has the dimension of the manifold.
* The framings of the unit circle are the continuous functions without zeros.
* The 2-sphere has no framing.
-/

namespace Published3.Submanifold.TangentialStructureSanity

open Bundle HigherBord
open scoped Manifold

section General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
  {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {M : {M : Set V // IsSubmanifold n M}}

/-- Property: a non-empty manifold with an `(X, E)`-structure has the dimension of the fibres. -/
theorem finrank_fibre [FiniteDimensional ℝ V] (σ : TangentialStructure F E M) (x : M.1) :
    Module.finrank ℝ (E (σ.base x)) = n := by
  rw [← (σ.triv x).finrank_eq]
  exact finrank_tangentSpace M.2 x.2

/-- Property: the image of a tangent vector in the total space of `E` depends continuously on it. -/
theorem continuous_image (σ : TangentialStructure F E M) : Continuous fun p : TangentBundle M =>
    TotalSpace.mk' F (σ.base p.1.1) (σ.triv p.1.1 ⟨p.1.2, p.2⟩) :=
  (Pullback.continuous_lift F E σ.base).comp σ.isHomeomorph_triv.continuous

/-- Property: a tangent vector depends continuously on its base point and its image. -/
theorem continuous_preimage (σ : TangentialStructure F E M) :
    Continuous fun z : TotalSpace F (σ.base *ᵖ E) =>
      (((σ.triv z.proj).symm z.2 : tangentSpace M.1 (z.proj : V)) : V) := by
  have h1 := (σ.isHomeomorph_triv.homeomorph _).symm.continuous
  refine (continuous_snd.comp (continuous_subtype_val.comp h1)).congr fun z => ?_
  obtain ⟨p, rfl⟩ := (σ.isHomeomorph_triv.homeomorph _).surjective z
  simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
  exact congrArg Subtype.val ((σ.triv p.1.1).symm_apply_apply ⟨p.1.2, p.2⟩).symm

end General

section Whole

variable {n : ℕ} {X : Type*} [TopologicalSpace X] {E : X → Type*} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

theorem isSubmanifold_univ : IsSubmanifold n (Set.univ : Set (EuclideanSpace ℝ (Fin n))) :=
  fun x _ => ⟨0, 0, by simp, contDiff_const, fun y => ⟨0, Subsingleton.elim _ _⟩, Set.univ,
    isOpen_univ, trivial, by ext; simp⟩

/-- The tangent vectors of the space as a submanifold of itself: pairs of a point and a vector. -/
def tangentBundleUniv : TangentBundle (⟨Set.univ, isSubmanifold_univ⟩ :
    {M : Set (EuclideanSpace ℝ (Fin n)) // IsSubmanifold n M}) ≃ₜ
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) where
  toFun p := (p.1.1, p.1.2)
  invFun p := ⟨(⟨p.1, trivial⟩, p.2), by
    rw [tangentSpace_eq_top_of_mem_nhds Filter.univ_mem]; trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The tangent vectors of the space as a manifold, with the trivial bundle of rank zero added. -/
noncomputable def tangentSumUniv :
    TotalSpace (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n - n)))
      ((TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) → Type _) ×ᵇ
        Bundle.Trivial (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin (n - n)))) ≃ₜ
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) where
  toFun p := (p.1, p.2.1)
  invFun p := ⟨p.1, (p.2, 0)⟩
  left_inv p := by
    have : Subsingleton (EuclideanSpace ℝ (Fin (n - n))) := by
      rw [Nat.sub_self]; infer_instance
    exact congrArg (TotalSpace.mk p.1) (Prod.ext rfl (this.elim _ _))
  right_inv _ := rfl
  continuous_toFun :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n))).continuous.comp
      (continuous_fst.comp (FiberBundle.Prod.isInducing_diag _ _ _ _).continuous)
  continuous_invFun := (FiberBundle.Prod.isInducing_diag _ _ _ _).continuous_iff.2
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n))).symm.continuous.prodMk
      ((Bundle.Trivial.homeomorphProd _ _).symm.continuous.comp
        (continuous_fst.prodMk continuous_const)))

/-- The pullback of a bundle to the space and to the space as a subset of itself. -/
def pullbackUniv (f : C(EuclideanSpace ℝ (Fin n), X)) :
    TotalSpace (EuclideanSpace ℝ (Fin n)) (f *ᵖ E) ≃ₜ
      TotalSpace (EuclideanSpace ℝ (Fin n)) ((f.comp ⟨Subtype.val, continuous_subtype_val⟩ :
        C((Set.univ : Set (EuclideanSpace ℝ (Fin n))), X)) *ᵖ E) where
  toFun p := ⟨⟨p.1, trivial⟩, p.2⟩
  invFun p := ⟨p.1.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (inducing_pullbackTotalSpaceEmbedding _ _ _).continuous_iff.2
    (((Pullback.continuous_proj _ _ _).subtype_mk _).prodMk (Pullback.continuous_lift _ _ _))
  continuous_invFun := (inducing_pullbackTotalSpaceEmbedding _ _ _).continuous_iff.2
    ((continuous_subtype_val.comp (Pullback.continuous_proj _ _ _)).prodMk
      (Pullback.continuous_lift _ _ _))

/-- Link: every `(X, E)`-structure on the space `ℝⁿ` as a smooth manifold is one on `ℝⁿ` as a
submanifold of itself, with the same images of tangent vectors in `E`. -/
theorem exists_of_manifold (σ : VectorBundle.TangentialStructure n n
    𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) E) :
    ∃ τ : TangentialStructure (EuclideanSpace ℝ (Fin n)) E ⟨Set.univ, isSubmanifold_univ⟩,
      ∀ x v, TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (τ.base x) (τ.triv x v) =
        TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (σ.toContinuousMap x) (σ.triv x (v.1, 0)) := by
  have h0 : Subsingleton (EuclideanSpace ℝ (Fin (n - n))) := by
    rw [Nat.sub_self]; infer_instance
  have ht : ∀ x : (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      tangentSpace (Set.univ : Set (EuclideanSpace ℝ (Fin n))) x.1 = ⊤ := fun x =>
    tangentSpace_eq_top_of_mem_nhds Filter.univ_mem
  let e : ∀ x : (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      tangentSpace (Set.univ : Set (EuclideanSpace ℝ (Fin n))) x.1 ≃ₗ[ℝ]
        E (σ.toContinuousMap x.1) := fun x =>
    (LinearEquiv.ofTop _ (ht x)) ≪≫ₗ
      { toFun := fun v => ((v, 0) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n - n)))
        map_add' := fun v w => by simp
        map_smul' := fun c v => by simp
        invFun := Prod.fst
        left_inv := fun _ => rfl
        right_inv := fun _ => Prod.ext rfl (h0.elim _ _) } ≪≫ₗ (σ.triv x.1).toLinearEquiv
  exact ⟨⟨σ.toContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩, e,
    (pullbackUniv σ.toContinuousMap).isHomeomorph.comp (σ.isHomeomorph_triv.comp
      (tangentBundleUniv.trans tangentSumUniv.symm).isHomeomorph)⟩, fun _ _ => rfl⟩

/-- Link: conversely, every `(X, E)`-structure on `ℝⁿ` as a submanifold of itself comes from one on
the smooth manifold `ℝⁿ`. -/
theorem exists_of_submanifold
    (τ : TangentialStructure (EuclideanSpace ℝ (Fin n)) E ⟨Set.univ, isSubmanifold_univ⟩) :
    ∃ σ : VectorBundle.TangentialStructure n n
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) E,
      ∀ x v, TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (τ.base x) (τ.triv x v) =
        TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (σ.toContinuousMap x) (σ.triv x (v.1, 0)) := by
  have h0 : Subsingleton (EuclideanSpace ℝ (Fin (n - n))) := by
    rw [Nat.sub_self]; infer_instance
  have ht : ∀ x : EuclideanSpace ℝ (Fin n),
      tangentSpace (Set.univ : Set (EuclideanSpace ℝ (Fin n))) x = ⊤ := fun x =>
    tangentSpace_eq_top_of_mem_nhds Filter.univ_mem
  have h1 : ∀ x : EuclideanSpace ℝ (Fin n), Continuous
      fun v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n - n)) =>
        τ.triv ⟨x, trivial⟩ ⟨v.1, by rw [ht]; trivial⟩ := fun x =>
    (FiberBundle.totalSpaceMk_isInducing (EuclideanSpace ℝ (Fin n)) E _).continuous_iff.2
      ((continuous_image τ).comp (tangentBundleUniv.symm.continuous.comp
        ((continuous_const (y := x)).prodMk continuous_fst)))
  have h2 : ∀ x : EuclideanSpace ℝ (Fin n), Continuous fun w : E (τ.base ⟨x, trivial⟩) =>
      ((τ.triv ⟨x, trivial⟩).symm w : EuclideanSpace ℝ (Fin n)) := fun x =>
    (continuous_preimage τ).comp (Pullback.continuous_totalSpaceMk _ _ (f := τ.base))
  let f : C(EuclideanSpace ℝ (Fin n), X) := τ.base.comp ⟨fun x => ⟨x, trivial⟩, by fun_prop⟩
  let e : ∀ x : EuclideanSpace ℝ (Fin n),
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n - n))) ≃L[ℝ] E (f x) := fun x =>
    { toFun := fun v => τ.triv ⟨x, trivial⟩ ⟨v.1, by rw [ht]; trivial⟩
      map_add' := fun v w => (τ.triv ⟨x, trivial⟩).map_add ⟨v.1, _⟩ ⟨w.1, _⟩
      map_smul' := fun c v => (τ.triv ⟨x, trivial⟩).map_smul c ⟨v.1, _⟩
      invFun := fun w => ((τ.triv ⟨x, trivial⟩).symm w, 0)
      left_inv := fun v => Prod.ext
        (congrArg Subtype.val ((τ.triv ⟨x, trivial⟩).symm_apply_apply ⟨v.1, _⟩)) (h0.elim _ _)
      right_inv := fun w => (τ.triv ⟨x, trivial⟩).apply_symm_apply w
      continuous_toFun := h1 x
      continuous_invFun := (h2 x).prodMk continuous_const }
  exact ⟨⟨f, e, (pullbackUniv f).symm.isHomeomorph.comp (τ.isHomeomorph_triv.comp
      (tangentSumUniv.trans tangentBundleUniv.symm).isHomeomorph)⟩, fun _ _ => rfl⟩

end Whole

section Box

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {r n d : ℕ} {k : Fin d → ℕ} {I : ∀ i : Fin d, (Fin (k i + 1) → ℝ) × (Fin (k i + 1) → ℝ)}
  {M : Set ((Fin r → ℝ) × (Fin d → ℝ))}

/-- Property: an `(X, E)`-structure on a bordism embedded in a box makes it a bordism with an
`(X, E)`-structure. -/
theorem isStructuredBoxBordism (h : IsBoxBordism r n I M)
    (σ : TangentialStructure F E ⟨M, h.isSubmanifold⟩) :
    IsStructuredBoxBordism F E r n I M σ.base σ.triv :=
  ⟨h, σ.base.continuous, σ.isHomeomorph_triv⟩

/-- Property: the structure of a bordism embedded in a box with an `(X, E)`-structure is an
`(X, E)`-structure on the submanifold. -/
theorem exists_of_isStructuredBoxBordism {f : M → X}
    {triv : ∀ y : M, tangentSpace M (y : (Fin r → ℝ) × (Fin d → ℝ)) ≃ₗ[ℝ] E (f y)}
    (h : IsStructuredBoxBordism F E r n I M f triv) :
    ∃ σ : TangentialStructure F E ⟨M, h.1.isSubmanifold⟩, ∀ y v,
      TotalSpace.mk' F (σ.base y) (σ.triv y v) = ⟨f y, triv y v⟩ :=
  ⟨⟨⟨f, h.2.1⟩, triv, h.2.2⟩, fun _ _ => rfl⟩

end Box

/-- Example: a nowhere vanishing function `c` on the unit circle gives a framing of it, which sends
the tangent vector `t * (I * z)` at `z` to `c z * t`, exactly when `c` is continuous. -/
theorem exists_framing_circle_iff (c : circle.1 → ℝ) (hc : ∀ z, c z ≠ 0) :
    (∃ σ : TangentialStructure ℝ (Bundle.Trivial PUnit.{1} ℝ) circle,
      ∀ (z : circle.1) (t : ℝ), σ.triv z ⟨(t : ℂ) * (Complex.I * (z : ℂ)), mul_I_mul_mem z.2 t⟩ =
        c z * t) ↔ Continuous c := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact (CircleFraming.continuous_speed σ).congr fun z => (hσ z 1).trans (mul_one _)
  · intro h
    refine ⟨CircleFraming.ofSpeed ⟨c, h⟩ hc, fun z t => ?_⟩
    rw [CircleFraming.triv_apply, CircleFraming.speed_ofSpeed]
    have h2 := re_sq_add_im_sq z.2
    refine congrArg (c z * ·) ?_
    simp
    linear_combination t * h2

/-- Non-example: the unit sphere of `ℝ³` has no framing. -/
theorem isEmpty_framing_sphere :
    IsEmpty (TangentialStructure (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 2)))
      ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, isSubmanifold_unitSphere⟩) := by
  refine ⟨fun σ => not_forall_tangent_form_ne_zero (fun v =>
    ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) : _ →ₗ[ℝ] ℝ) ∘ₗ
      (σ.triv v : _ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) ?_ fun v => ?_⟩
  · exact (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
      (continuous_snd.comp ((Bundle.Trivial.homeomorphProd PUnit.{1}
        (EuclideanSpace ℝ (Fin 2))).continuous.comp (continuous_image σ)))
  · exact ⟨(σ.triv v).symm (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)), by simp⟩

end Published3.Submanifold.TangentialStructureSanity
