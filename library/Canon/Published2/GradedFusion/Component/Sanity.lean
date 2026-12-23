/-
Tests for the homogeneous components of a graded fusion category.
-/
import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.Published2.GradedFusion.Component

/-!
# Tests for homogeneous components

* Properties: a simple object lies in `C_g` exactly when its degree is `g`; an object lies in `C_g`
  exactly when all its simple direct summands have degree `g`; the component is the whole category
  when all simple objects have degree `g`; the components multiply, `C_g ⊗ C_h ⊆ C_{gh}`, on simple
  objects.
* Non-example: a direct sum of simple objects of different degrees is not homogeneous.
* Example: in the category `Vec_G^ω` of graded vector spaces the component of degree `g` consists
  of the graded vector spaces concentrated in degree `g`.
-/

namespace Published2.GradedFusion.Sanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w w' v u

section Fusion

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- Property. A simple direct summand of an object of `C_g` has degree `g`. -/
theorem deg_eq_of_retract (γ : FusionGrading k G C) {g : G} {X Z : C} [Simple Z]
    (r : Retract Z X) (hX : component γ g X) : γ.deg (SimpleClass.mk Z) = g := by
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨n, S, b, ⟨hb⟩, ⟨e⟩, hS⟩ := hX
  obtain ⟨i, hi⟩ : ∃ i, r.i ≫ e.hom ≫ b.π i ≠ 0 := by
    by_contra! h
    refine id_nonzero Z ?_
    have h0 : r.i ≫ e.hom = 0 := by
      rw [← Category.comp_id (r.i ≫ e.hom), ← IsBilimit.total hb, Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [← Category.assoc, Category.assoc r.i, h i, zero_comp]
    rw [← r.retract, ← Category.comp_id r.i, ← e.hom_inv_id, ← Category.assoc, h0, zero_comp,
      zero_comp]
  obtain ⟨_, hi'⟩ := hS i
  have := isIso_of_hom_simple hi
  rw [← hi']
  exact congrArg γ.deg ((SimpleClass.mk_eq_mk_iff _ _).2 ⟨asIso (r.i ≫ e.hom ≫ b.π i)⟩)

/-- Property. A simple object lies in `C_g` exactly when its degree is `g`. -/
theorem component_iff_deg_eq (γ : FusionGrading k G C) (g : G) (X : C) [Simple X] :
    component γ g X ↔ γ.deg (SimpleClass.mk X) = g := by
  refine ⟨deg_eq_of_retract γ (Retract.refl X), fun h ↦ ?_⟩
  refine ⟨1, fun _ ↦ X, ⟨X, fun _ ↦ 𝟙 X, fun _ ↦ 𝟙 X, fun i j ↦ ?_⟩, ⟨isBilimitOfTotal _ ?_⟩,
    ⟨Iso.refl X⟩, fun _ ↦ ⟨inferInstance, h⟩⟩
  · obtain rfl := Subsingleton.elim i j
    simp
  · simp

/-- Non-example. The direct sum of two simple objects of different degrees lies in no component. -/
theorem not_component_biprod [HasBinaryBiproducts C] (γ : FusionGrading k G C) (g : G) {X Y : C}
    [Simple X] [Simple Y] (h : γ.deg (SimpleClass.mk X) ≠ γ.deg (SimpleClass.mk Y)) :
    ¬ component γ g (X ⊞ Y) := fun h' ↦
  h ((deg_eq_of_retract γ ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩ h').trans
    (deg_eq_of_retract γ ⟨biprod.inr, biprod.snd, biprod.inr_snd⟩ h').symm)

/-- Property. An object lies in `C_g` exactly when all its simple direct summands have degree
`g`. -/
theorem component_iff_forall_retract (γ : FusionGrading k G C) (g : G) (X : C) :
    component γ g X ↔
      ∀ (Z : C) [Simple Z], Nonempty (Retract Z X) → γ.deg (SimpleClass.mk Z) = g := by
  have := IsLocallyFinite.hasKernels k C
  refine ⟨fun hX Z _ ⟨r⟩ ↦ deg_eq_of_retract γ r hX, fun h ↦ ?_⟩
  obtain ⟨n, S, b, hS, hb, ⟨e⟩⟩ := exists_bicone_simple k X
  refine ⟨n, S, b, hb, ⟨e⟩, fun i ↦ ⟨hS i, ?_⟩⟩
  have := hS i
  exact h (S i) ⟨⟨b.ι i ≫ e.inv, e.hom ≫ b.π i, by simp⟩⟩

/-- Property. The tensor product of simple objects of the degrees `g` and `h` lies in `C_{gh}`. -/
theorem component_tensor (γ : FusionGrading k G C) {g h : G} {X Y : C} [Simple X] [Simple Y]
    (hX : component γ g X) (hY : component γ h Y) : component γ (g * h) (X ⊗ Y) :=
  (component_iff_forall_retract γ _ _).2 fun Z _ hZ ↦ by
    rw [γ.deg_eq_mul X Y Z hZ, (component_iff_deg_eq γ g X).1 hX, (component_iff_deg_eq γ h Y).1 hY]

/-- Property. When every simple object has degree `g`, the component `C_g` is the whole category. -/
theorem component_const (γ : FusionGrading k G C) {g : G} (h : ∀ a, γ.deg a = g) (X : C) :
    component γ g X :=
  (component_iff_forall_retract γ _ X).2 fun _ _ _ ↦ h _

end Fusion

section VecG

variable {k : Type u} [Field k] {G : Type v} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- Example. In the category `Vec_G^ω` the simple objects are the one-dimensional spaces `δ_g`. They
have a grading in which `δ_g` has degree `g`, and a graded vector space lies in the component of
degree `g` exactly when all its basis vectors have degree `g`. -/
theorem exists_component_vecG_iff : ∃ γ : FusionGrading k G (VecG k ω),
    (∀ g, γ.deg (SimpleClass.mk (VecG.single k ω g)) = g) ∧
      ∀ (g : G) (X : VecG k ω), component γ g X ↔ ∀ i : X.ι, X.deg i = g := by
  let deg := (VecG.simpleClassEquiv k ω).symm
  have h1 (g : G) : deg (SimpleClass.mk (VecG.single k ω g)) = g := by
    rw [← VecG.simpleClassEquiv_apply, Equiv.symm_apply_apply]
  have hs (X : VecG k ω) [Simple X] : ∃ g, Nonempty (X ≅ VecG.single k ω g) := by
    obtain ⟨g, hg⟩ := (VecG.simpleClassEquiv k ω).surjective (SimpleClass.mk X)
    rw [VecG.simpleClassEquiv_apply, eq_comm] at hg
    exact ⟨g, (SimpleClass.mk_eq_mk_iff _ _).1 hg⟩
  have hdeg {X : VecG k ω} {g : G} (e : X ≅ VecG.single k ω g) [Simple X] :
      deg (SimpleClass.mk X) = g :=
    (congrArg deg ((SimpleClass.mk_eq_mk_iff _ _).2 ⟨e⟩)).trans (h1 g)
  let γ : FusionGrading k G (VecG k ω) := ⟨deg, fun X Y Z _ _ _ ⟨r⟩ ↦ by
    obtain ⟨x, ⟨eX⟩⟩ := hs X
    obtain ⟨y, ⟨eY⟩⟩ := hs Y
    obtain ⟨z, ⟨eZ⟩⟩ := hs Z
    rw [hdeg eX, hdeg eY, hdeg eZ]
    obtain ⟨e⟩ := VecG.nonempty_single_tensor_single_iso (k := k) (ω := ω) x y
    by_contra h
    have h0 := VecG.eq_zero_of_fibre_ne (MonoidHom.id G) h (VecG.fibre_single (MonoidHom.id G) z)
      (VecG.fibre_single (MonoidHom.id G) (x * y))
      (eZ.inv ≫ r.i ≫ (eX ⊗ᵢ eY).hom ≫ e.hom)
    refine id_nonzero Z ?_
    rw [← r.retract, show r.i = eZ.hom ≫ (eZ.inv ≫ r.i ≫ (eX ⊗ᵢ eY).hom ≫ e.hom) ≫ e.inv ≫
      (eX ⊗ᵢ eY).inv by simp, h0]
    simp⟩
  refine ⟨γ, h1, fun g X ↦ ⟨fun h i ↦ ?_, fun h ↦ ?_⟩⟩
  · exact (h1 _).symm.trans
      (deg_eq_of_retract γ ⟨VecG.incl X i, VecG.proj X i, VecG.incl_proj X i⟩ h)
  · obtain ⟨n, d, b, hd, hb, he⟩ := VecG.exists_decomposition_single X
    refine ⟨n, _, b, hb, he, fun a ↦ ⟨inferInstance, ?_⟩⟩
    obtain ⟨i, hi⟩ := hd a
    exact (h1 _).trans (hi.trans (h i))

end VecG

end Published2.GradedFusion.Sanity
