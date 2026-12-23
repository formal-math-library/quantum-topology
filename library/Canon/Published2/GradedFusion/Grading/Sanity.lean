/-
Tests for the decomposition of a graded fusion category.
-/
import Canon.Lemmas.TensorCat.GCrossed.GradingFinite
import Canon.Lemmas.TensorCat.UniversalGrading
import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.Published2.GradedFusion.Grading

/-!
# Tests for the decomposition of a graded fusion category

* Properties: a simple object is homogeneous of its own degree; the decomposition is faithful
  exactly when every element of the group is the degree of a simple object; the component of degree
  `1` is the whole category exactly when every simple object has degree `1`.
* Non-example: the direct sum of two simple objects of different degrees is not homogeneous.
* Link: every decomposition of a fusion category into homogeneous components, `TensorCat.Grading`,
  comes from exactly one assignment of degrees to the simple objects.
* Example: the category `Vec_G^ω` of graded vector spaces, with its decomposition by the degree, or
  by the image of the degree under a homomorphism.
-/

namespace Published2.GradedFusion.GradingSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w w' v u

section Fusion

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- Property. A simple object is homogeneous of degree `g` exactly when its degree is `g`. -/
theorem grading_component_iff (γ : FusionGrading k G C) (g : G) (X : C) [Simple X] :
    (grading γ).component g X ↔ γ.deg (SimpleClass.mk X) = g := by
  have hX : (grading γ).component (γ.deg (SimpleClass.mk X)) X :=
    ⟨1, fun _ ↦ X, ⟨X, fun _ ↦ 𝟙 X, fun _ ↦ 𝟙 X, fun i j ↦ by simp [Subsingleton.elim i j]⟩,
      ⟨isBilimitOfTotal _ (by simp)⟩, ⟨Iso.refl X⟩, fun _ ↦ ⟨inferInstance, rfl⟩⟩
  exact ⟨fun h ↦ (grading γ).eq_of_hom_ne_zero hX h (id_nonzero X), fun h ↦ h ▸ hX⟩

/-- Property. The decomposition is faithful exactly when every element of the group is the degree
of a simple object. -/
theorem grading_isFaithful_iff (γ : FusionGrading k G C) :
    (grading γ).IsFaithful ↔ Function.Surjective γ.deg := by
  have h a : (grading γ).component (γ.deg a) a.out :=
    (grading_component_iff γ _ _).2 (by rw [SimpleClass.mk_out])
  exact ⟨fun h' g ↦ (grading γ).exists_simpleClass_of_isFaithful k h' h g,
    fun h' g ↦ (h' g).elim fun a ha ↦ ⟨a.out, ha ▸ h a, Simple.not_isZero _⟩⟩

/-- Property. The component of degree `1` is the whole category exactly when every simple object has
degree `1`. -/
theorem grading_component_one_iff (γ : FusionGrading k G C) :
    (∀ X : C, (grading γ).component 1 X) ↔ ∀ a, γ.deg a = 1 := by
  refine ⟨fun h a ↦ ?_, fun h X ↦ ?_⟩
  · rw [← SimpleClass.mk_out a, ← grading_component_iff]
    exact h _
  · obtain ⟨n, S, b, hS, hb, e⟩ := exists_bicone_simple k X
    exact ⟨n, S, b, hb, e, fun i ↦ ⟨hS i, h _⟩⟩

/-- Non-example. The direct sum of two simple objects of different degrees is homogeneous of no
degree. -/
theorem not_grading_component (γ : FusionGrading k G C) {X Y : C} [Simple X] [Simple Y]
    (h : γ.deg (SimpleClass.mk X) ≠ γ.deg (SimpleClass.mk Y)) (b : BinaryBicone X Y) (g : G) :
    ¬ (grading γ).component g b.pt := fun hb ↦ by
  have hX := (grading_component_iff γ _ X).2 rfl
  have hY := (grading_component_iff γ _ Y).2 rfl
  refine h (((grading γ).eq_of_hom_ne_zero hX hb (f := b.inl) fun h0 ↦ id_nonzero X ?_).trans
    ((grading γ).eq_of_hom_ne_zero hY hb (f := b.inr) fun h0 ↦ id_nonzero Y ?_).symm)
  · rw [← b.inl_fst, h0, zero_comp]
  · rw [← b.inr_snd, h0, zero_comp]

/-- Link. Every decomposition of a fusion category into homogeneous components comes from exactly
one assignment of degrees to the simple objects. -/
theorem existsUnique_grading_eq (δ : Grading G C) : ∃! γ : FusionGrading k G C, grading γ = δ := by
  have key (γ : FusionGrading k G C) (h : ∀ a, δ.component (γ.deg a) a.out) : grading γ = δ := by
    obtain ⟨d, -, hd, -⟩ := δ.exists_simpleClassDegree k
    obtain ⟨d', -, hd', -⟩ := (grading γ).exists_simpleClassDegree k
    have hdd : d = d' := funext fun a ↦ by
      have h1 := h a
      rw [hd, ofSimpleClasses_out_iff k] at h1
      have h2 := (grading_component_iff γ (γ.deg a) a.out).2 (by rw [SimpleClass.mk_out])
      rw [hd', ofSimpleClasses_out_iff k] at h2
      exact h1.trans h2.symm
    exact Grading.eq_of_component_eq (funext fun g ↦ by rw [hd, hd', hdd])
  obtain ⟨d, hd⟩ := Grading.exists_degree k δ
  have hX (X : C) [Simple X] : δ.component (d (SimpleClass.mk X)) X :=
    (SimpleClass.nonempty_out_mk_iso X).elim fun e ↦ δ.of_iso e (hd _)
  refine ⟨⟨d, fun X Y Z _ _ _ ⟨r⟩ ↦ δ.eq_of_hom_ne_zero (hX Z) (δ.tensor_mem (hX X) (hX Y))
    (f := r.i) fun h ↦ id_nonzero Z (by rw [← r.retract, h, zero_comp])⟩, key _ hd, ?_⟩
  rintro ⟨d', h'⟩ rfl
  obtain rfl : d' = d := funext fun a ↦ by
    simpa only [SimpleClass.mk_out] using (grading_component_iff _ _ _).1 (hd a)
  rfl

end Fusion

section VecG

variable {k : Type u} [Field k] {G : Type v} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- Example. The category `Vec_G^ω` of graded vector spaces has a grading by `G` in which an object
is homogeneous of degree `g` when all its basis vectors have degree `g`. -/
theorem exists_grading_vecG : ∃ γ : FusionGrading k G (VecG k ω), ∀ (g : G) (X : VecG k ω),
    (grading γ).component g X ↔ ∀ i : X.ι, X.deg i = g := by
  obtain ⟨γ, hγ, -⟩ :=
    existsUnique_grading_eq (k := k) (VecG.gradingOfHom (ω := ω) (MonoidHom.id G))
  exact ⟨γ, fun g X ↦ by rw [hγ]; rfl⟩

/-- Example. For a homomorphism `φ` from `G` to `Z` the category `Vec_G^ω` has a grading by `Z` in
which `δ_g` has the degree `φ g`, and an object is homogeneous of degree `z` when `φ` maps the
degrees of all its basis vectors to `z`. -/
theorem exists_grading_vecG_hom {Z : Type w} [Group Z] (φ : G →* Z) :
    ∃ γ : FusionGrading k Z (VecG k ω), (∀ g, γ.deg (SimpleClass.mk (VecG.single k ω g)) = φ g) ∧
      ∀ z X, (grading γ).component z X ↔ ∀ i : X.ι, φ (X.deg i) = z := by
  obtain ⟨γ, hγ, -⟩ := existsUnique_grading_eq (k := k) (VecG.gradingOfHom (ω := ω) φ)
  refine ⟨γ, fun g ↦ ?_, fun z X ↦ by rw [hγ]; rfl⟩
  rw [← grading_component_iff, hγ]
  exact VecG.fibre_single φ g

end VecG

end Published2.GradedFusion.GradingSanity
