/-
Tests for the support of a grading.
-/
import Canon.Lemmas.TensorCat.GradingSimple
import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.Lemmas.TensorCat.VecG.Tensor
import Canon.Published2.Grading.Support

/-!
# Tests for the support of a grading

* The support is the whole group exactly for a faithful grading; the grading by the support is
  faithful, and it has the components of the given grading.
* Values: the grading of `Vec_G^ω` by a homomorphism `φ` has the image of `φ` as support.
-/

namespace Published2.GradingSupportSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Grading

universe w w' v u

section General

variable (k : Type w') [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsTensor k C] (γ : TensorCat.Grading G C)

/-- The support is the whole group exactly when the grading is faithful. -/
theorem support_eq_top_iff : support k γ = ⊤ ↔ γ.IsFaithful :=
  (Subgroup.eq_top_iff' _).trans Iff.rfl

/-- The support is trivial exactly when the grading is trivial: every object has degree `1`. -/
theorem support_eq_bot_iff : support k γ = ⊥ ↔ ∀ X : C, γ.component 1 X := by
  refine ⟨fun h X => ?_, fun h => (Subgroup.eq_bot_iff_forall _).2 fun g ⟨X, hX, hX0⟩ =>
    γ.eq_of_mem_of_mem hX0 hX (h X)⟩
  obtain ⟨n, g, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  refine γ.of_iso e.symm (γ.biproduct_mem 1 b hb fun i => ?_)
  by_cases h0 : IsZero (Y i)
  · exact γ.of_isZero 1 h0
  · have hg : g i ∈ support k γ := ⟨Y i, hY i, h0⟩
    rw [h, Subgroup.mem_bot] at hg
    exact hg ▸ hY i

/-- The elements of the support are the degrees of the simple objects. -/
theorem mem_support_iff_exists_simple (g : G) :
    g ∈ support k γ ↔ ∃ X : C, Simple X ∧ γ.component g X := by
  refine ⟨fun ⟨X, hX, hX0⟩ => ?_, fun ⟨X, _, hX⟩ => ⟨X, hX, Simple.not_isZero X⟩⟩
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have : IsArtinianObject X :=
    ((hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject _).1
      (IsLocallyFinite.hasFiniteLength k _)).1
  obtain ⟨S, hS⟩ := exists_simple_subobject hX0
  obtain ⟨h, hh⟩ := γ.exists_component_of_simple (S : C)
  have hne : S.arrow ≠ 0 := fun h0 =>
    Simple.not_isZero (S : C) (IsZero.of_mono_eq_zero S.arrow h0)
  exact ⟨S, hS, γ.eq_of_hom_ne_zero hh hX hne ▸ hh⟩

/-- The grading by the support is faithful. -/
theorem toSupport_isFaithful : (toSupport k γ).IsFaithful := fun g => g.2

/-- The grading by the support has the same homogeneous objects as the given grading. -/
theorem exists_toSupport_component_iff {X : C} (hX : ¬ IsZero X) (g : G) :
    (∃ h : g ∈ support k γ, (toSupport k γ).component ⟨g, h⟩ X) ↔ γ.component g X :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨X, h, hX⟩, h⟩⟩

end General

section VecG

attribute [local instance] VecG.isTensor

variable {k : Type u} [Field k] {G : Type v} [Group G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {Z : Type w} [Group Z]

/-- Value. The grading of `Vec_G^ω` by `Z` in which the simple object `δ_g` has the degree `φ g`,
for a homomorphism `φ` from `G` to `Z`, has the image of `φ` as support. -/
theorem support_gradingOfHom (φ : G →* Z) :
    support k (VecG.gradingOfHom (k := k) (ω := ω) φ) = φ.range := by
  ext z
  constructor
  · rintro ⟨X, hX, hX0⟩
    obtain ⟨i⟩ := VecG.nonempty_ι_of_not_isZero hX0
    exact ⟨X.deg i, hX i⟩
  · rintro ⟨g, rfl⟩
    exact ⟨VecG.single k ω g, VecG.fibre_single φ g, VecG.not_isZero_single g⟩

/-- Example. For a subgroup `H` of `Z`, the category `Vec_H` graded by `Z` through the inclusion has
the support `H`. -/
theorem support_gradingOfHom_subtype (H : Subgroup Z) {ω : groupCohomology.mulCocycles₃ H kˣ} :
    support k (VecG.gradingOfHom (k := k) (ω := ω) H.subtype) = H :=
  (support_gradingOfHom H.subtype).trans H.range_subtype

end VecG

end Published2.GradingSupportSanity
