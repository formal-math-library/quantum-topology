import Canon.TensorCat.LinearFunctor
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Tests for right exact linear functors and right exact bilinear functors

* General properties: a linear left adjoint is right exact linear; right exact linear
  functors compose, preserve epimorphisms and zero objects; between abelian categories
  they are the additive linear functors that send a short exact sequence
  `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` to an exact sequence `F X₁ ⟶ F X₂ ⟶ F X₃ ⟶ 0`; a right exact
  bilinear functor vanishes as soon as one of its two arguments is a zero object, and sends
  a pair of epimorphisms to an epimorphism.
* Examples: tensoring with a vector space; the tensor product of vector spaces as a functor
  of two variables.
* Functors that fail: a constant functor (not additive); complex conjugation of complex
  vector spaces (additive and exact, not linear); `Hom (k[X] / (X), -)` on modules over
  `k[X]` (additive and linear, not right exact); the second projection and the direct sum
  as functors of two variables.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Polynomial

universe w v u

section General

variable (k : Type w) [Field k]
variable {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
variable {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]
variable {E' : Type u} [Category.{v} E'] [Preadditive E'] [Linear k E']

/-- An additive `k`-linear functor that is a left adjoint is right exact linear. -/
theorem isRightExactLinear_of_isLeftAdjoint (F : A ⥤ B) [F.Additive] [F.Linear k]
    [F.IsLeftAdjoint] : IsRightExactLinear k F :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- The composite of two right exact linear functors is right exact linear. -/
theorem isRightExactLinear_comp_functor {F : A ⥤ B} {G : B ⥤ E} (hF : IsRightExactLinear k F)
    (hG : IsRightExactLinear k G) : IsRightExactLinear k (F ⋙ G) := by
  obtain ⟨hF₁, hF₂, hF₃⟩ := hF
  obtain ⟨hG₁, hG₂, hG₃⟩ := hG
  exact ⟨inferInstance, inferInstance, comp_preservesFiniteColimits F G⟩

/-- A right exact linear functor preserves epimorphisms. -/
theorem IsRightExactLinear.epi_map {F : A ⥤ B} (hF : IsRightExactLinear k F) {X Y : A}
    (f : X ⟶ Y) [Epi f] : Epi (F.map f) := by
  obtain ⟨_, _, hF₃⟩ := hF
  have := preservesEpimorphisms_of_preservesColimitsOfShape F
  infer_instance

/-- A right exact linear functor sends zero objects to zero objects. -/
theorem IsRightExactLinear.isZero_obj {F : A ⥤ B} (hF : IsRightExactLinear k F) {X : A}
    (hX : IsZero X) : IsZero (F.obj X) := by
  obtain ⟨hF₁, _, _⟩ := hF
  exact F.map_isZero hX

/-- A right exact linear functor preserves cokernels: if `p` is a cokernel of `f`, then
`F p` is a cokernel of `F f`. -/
theorem IsRightExactLinear.exists_isColimit_map_cokernelCofork {F : A ⥤ B}
    (hF : IsRightExactLinear k F) {X Y : A} {f : X ⟶ Y} (c : CokernelCofork f)
    (hc : IsColimit c) :
    ∃ w : F.map f ≫ F.map c.π = 0, Nonempty (IsColimit (CokernelCofork.ofπ (F.map c.π) w)) := by
  obtain ⟨hF₁, _, hF₃⟩ := hF
  exact ⟨by rw [← F.map_comp, c.condition, F.map_zero], ⟨CokernelCofork.mapIsColimit c hc F⟩⟩

/-- Between abelian categories, an additive functor is right exact linear exactly when it
is `k`-linear and sends each short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` to an exact
sequence `F X₁ ⟶ F X₂ ⟶ F X₃ ⟶ 0`. -/
theorem isRightExactLinear_iff_shortExact {A' B' : Type u} [Category.{v} A'] [Abelian A']
    [Linear k A'] [Category.{v} B'] [Abelian B'] [Linear k B'] (F : A' ⥤ B') [F.Additive] :
    IsRightExactLinear k F ↔
      F.Linear k ∧
        ∀ S : ShortComplex A', S.ShortExact → (S.map F).Exact ∧ Epi (F.map S.g) := by
  have h := (Functor.preservesFiniteColimits_tfae F).out 3 0
  constructor
  · rintro ⟨_, h₂, h₃⟩
    exact ⟨h₂, h.1 h₃⟩
  · rintro ⟨h₂, h₃⟩
    exact ⟨inferInstance, h₂, h.2 h₃⟩

/-- A constant functor at an object that is not zero is not right exact linear: it is not
additive. -/
theorem not_isRightExactLinear_const (Y : A) {X : B} (hX : ¬ IsZero X) :
    ¬ IsRightExactLinear k ((Functor.const A).obj X) := by
  rintro ⟨h₁, _, _⟩
  refine hX ((IsZero.iff_id_eq_zero X).2 ?_)
  have h := ((Functor.const A).obj X).map_zero Y Y
  simpa using h

/-- A functor of two variables is right exact bilinear exactly when the functor with its
two variables exchanged is. -/
theorem isRightExactBilinear_flip_iff (F : A ⥤ B ⥤ E) :
    IsRightExactBilinear k F.flip ↔ IsRightExactBilinear k F :=
  ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- A right exact bilinear functor is additive in its first variable. -/
theorem IsRightExactBilinear.map_add_app {F : A ⥤ B ⥤ E} (hF : IsRightExactBilinear k F)
    {X X' : A} (f g : X ⟶ X') (Y : B) :
    (F.map (f + g)).app Y = (F.map f).app Y + (F.map g).app Y :=
  (hF.2 Y).1.map_add

/-- A right exact bilinear functor is `k`-linear in its second variable. -/
theorem IsRightExactBilinear.obj_map_smul {F : A ⥤ B ⥤ E} (hF : IsRightExactBilinear k F)
    (X : A) {Y Y' : B} (a : k) (f : Y ⟶ Y') :
    (F.obj X).map (a • f) = a • (F.obj X).map f :=
  (hF.1 X).2.1.map_smul f a

/-- Composing a right exact bilinear functor with a right exact linear functor gives a
right exact bilinear functor. -/
theorem IsRightExactBilinear.comp_isRightExactLinear {F : A ⥤ B ⥤ E} {G : E ⥤ E'}
    (hF : IsRightExactBilinear k F) (hG : IsRightExactLinear k G) :
    IsRightExactBilinear k (F ⋙ (Functor.whiskeringRight B E E').obj G) :=
  ⟨fun X => isRightExactLinear_comp_functor k (hF.1 X) hG,
    fun Y => isRightExactLinear_comp_functor k (hF.2 Y) hG⟩

/-- A right exact bilinear functor sends a pair of objects one of which is a zero object to
a zero object: `F (0, Y) = 0 = F (X, 0)`. -/
theorem IsRightExactBilinear.isZero_obj_obj {F : A ⥤ B ⥤ E} (hF : IsRightExactBilinear k F)
    {X : A} {Y : B} (h : IsZero X ∨ IsZero Y) : IsZero ((F.obj X).obj Y) := by
  rcases h with h | h
  · exact IsRightExactLinear.isZero_obj k (hF.2 Y) h
  · exact IsRightExactLinear.isZero_obj k (hF.1 X) h

/-- A right exact bilinear functor sends a pair of epimorphisms to an epimorphism: for
epimorphisms `f : X ⟶ X'` and `g : Y ⟶ Y'`, the morphism from `F (X, Y)` to `F (X', Y')`
induced by `f` and `g` is an epimorphism. -/
theorem IsRightExactBilinear.epi_map_app_comp {F : A ⥤ B ⥤ E} (hF : IsRightExactBilinear k F)
    {X X' : A} {Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') [Epi f] [Epi g] :
    Epi ((F.map f).app Y ≫ (F.obj X').map g) := by
  have h1 : Epi ((F.map f).app Y) := IsRightExactLinear.epi_map k (hF.2 Y) f
  have h2 : Epi ((F.obj X').map g) := IsRightExactLinear.epi_map k (hF.1 X') g
  exact epi_comp _ _

end General

section VectorSpaces

variable (k : Type u) [Field k]

/-- Tensoring on the left with a vector space is a right exact linear functor. -/
theorem isRightExactLinear_tensorLeft_moduleCat (V : ModuleCat.{u} k) :
    IsRightExactLinear k (tensorLeft V) :=
  isRightExactLinear_of_isLeftAdjoint k (tensorLeft V)

/-- Tensoring on the right with a vector space is a right exact linear functor. -/
theorem isRightExactLinear_tensorRight_moduleCat (V : ModuleCat.{u} k) :
    IsRightExactLinear k (tensorRight V) :=
  ⟨inferInstance, inferInstance,
    preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight V)⟩

/-- The tensor product of vector spaces, as a functor of two variables, is right exact
bilinear. -/
theorem isRightExactBilinear_curriedTensor_moduleCat :
    IsRightExactBilinear k (curriedTensor (ModuleCat.{u} k)) :=
  ⟨fun V => isRightExactLinear_tensorLeft_moduleCat k V,
    fun V => isRightExactLinear_tensorRight_moduleCat k V⟩

/-- The constant functor of vector spaces at the ground field is not right exact linear. -/
theorem not_isRightExactLinear_const_moduleCat :
    ¬ IsRightExactLinear k ((Functor.const (ModuleCat.{u} k)).obj (ModuleCat.of k k)) :=
  not_isRightExactLinear_const k (ModuleCat.of k k) fun h =>
    one_ne_zero (α := k) (@Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero h) _ _)

/-- The second projection `(V, W) ↦ W` on vector spaces is not right exact bilinear: for
fixed `W` it is constant in `V`. -/
theorem not_isRightExactBilinear_const_id :
    ¬ IsRightExactBilinear k ((Functor.const (ModuleCat.{u} k)).obj (𝟭 (ModuleCat.{u} k))) :=
  fun h => not_isRightExactLinear_const_moduleCat k (h.2 (ModuleCat.of k k))

/-- The direct sum `(V, W) ↦ V × W` of vector spaces, as a functor of two variables, is not
right exact bilinear: at the zero space and the ground field its value is not a zero
object. -/
theorem not_isRightExactBilinear_prod_functor :
    ¬ IsRightExactBilinear k
      (prod.functor : ModuleCat.{u} k ⥤ ModuleCat.{u} k ⥤ ModuleCat.{u} k) := by
  intro h
  have hO : IsZero (ModuleCat.of k PUnit.{u + 1}) := ModuleCat.isZero_of_subsingleton _
  have hz : IsZero (ModuleCat.of k PUnit.{u + 1} ⨯ ModuleCat.of k k) :=
    IsRightExactBilinear.isZero_obj_obj k h (Or.inl hO)
  have h1 : 𝟙 (ModuleCat.of k k) = 0 := by
    have h2 : prod.lift (0 : ModuleCat.of k k ⟶ ModuleCat.of k PUnit.{u + 1})
        (𝟙 (ModuleCat.of k k)) ≫ prod.snd = 𝟙 (ModuleCat.of k k) := prod.lift_snd _ _
    rw [← h2, hz.eq_of_tgt (prod.lift _ _) 0, Limits.zero_comp]
  have h3 : IsZero (ModuleCat.of k k) := (IsZero.iff_id_eq_zero _).2 h1
  exact one_ne_zero (α := k) (@Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero h3) _ _)

end VectorSpaces

section Conjugation

/-- Complex conjugation of complex vector spaces: the same abelian group, with a scalar
acting through its conjugate. -/
noncomputable def conjTwist : ModuleCat.{0} ℂ ⥤ ModuleCat.{0} ℂ :=
  ModuleCat.restrictScalars (starRingEnd ℂ)

/-- Complex conjugation is additive and preserves finite colimits. -/
theorem conjTwist_additive_rightExact :
    conjTwist.Additive ∧ PreservesFiniteColimits conjTwist := by
  unfold conjTwist
  exact ⟨inferInstance, inferInstance⟩

/-- Complex conjugation is not right exact linear: it is conjugate linear on morphisms. -/
theorem not_isRightExactLinear_conjTwist : ¬ IsRightExactLinear ℂ conjTwist := by
  rintro ⟨_, h, _⟩
  have h1 := h.map_smul (𝟙 (ModuleCat.of ℂ ℂ)) Complex.I
  have h2 := congrArg (fun t => t.hom (1 : ℂ)) h1
  have h3 : Complex.I • (1 : ℂ) = (starRingEnd ℂ) Complex.I • (1 : ℂ) := h2
  simp only [smul_eq_mul, mul_one, Complex.conj_I] at h3
  have h4 := congrArg Complex.im h3
  norm_num at h4

end Conjugation

section Polynomials

variable (k : Type u) [Field k]

/-- The quotient `k[X] / (X)` as a module over `k[X]`. -/
noncomputable def polyQuot : ModuleCat.{u} k[X] :=
  ModuleCat.of k[X] (k[X] ⧸ Ideal.span {(X : k[X])})

/-- The functor `Hom (k[X] / (X), -)` from modules over `k[X]` to vector spaces. -/
noncomputable def homPolyQuot : ModuleCat.{u} k[X] ⥤ ModuleCat.{u} k :=
  (linearCoyoneda k (ModuleCat.{u} k[X])).obj (Opposite.op (polyQuot k))

/-- The quotient map `k[X] ⟶ k[X] / (X)` of modules over `k[X]`. -/
noncomputable def polyQuotMap : ModuleCat.of k[X] k[X] ⟶ polyQuot k :=
  ModuleCat.ofHom (Submodule.mkQ (Ideal.span {(X : k[X])}))

/-- The functor `Hom (k[X] / (X), -)` is additive and `k`-linear. -/
theorem homPolyQuot_additive_linear : (homPolyQuot k).Additive ∧ (homPolyQuot k).Linear k := by
  refine ⟨by unfold homPolyQuot; infer_instance, ⟨fun {M N} f r => ?_⟩⟩
  ext g
  exact Linear.comp_smul _ _ _ g r f

/-- The quotient map `k[X] ⟶ k[X] / (X)` is an epimorphism. -/
theorem epi_polyQuotMap : Epi (polyQuotMap k) :=
  (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)

/-- The functor `Hom (k[X] / (X), -)` does not send the quotient map `k[X] ⟶ k[X] / (X)` to
an epimorphism: the identity of `k[X] / (X)` does not lift to `k[X]`, which has no element
killed by `X` other than zero. -/
theorem not_epi_homPolyQuot_map : ¬ Epi ((homPolyQuot k).map (polyQuotMap k)) := by
  intro h
  have hs := (ModuleCat.epi_iff_surjective _).1 h
  obtain ⟨f, hf⟩ := hs (𝟙 (polyQuot k))
  let g : polyQuot k ⟶ ModuleCat.of k[X] k[X] := f
  have hg : g ≫ polyQuotMap k = 𝟙 (polyQuot k) := hf
  let φ : (k[X] ⧸ Ideal.span {(X : k[X])}) →ₗ[k[X]] k[X] := g.hom
  let q : k[X] ⧸ Ideal.span {(X : k[X])} := Submodule.Quotient.mk 1
  have hX : (X : k[X]) • q = 0 := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hp : (X : k[X]) * φ q = 0 := by
    have h1 := φ.map_smul (X : k[X]) q
    rw [hX, map_zero] at h1
    exact h1.symm
  have hp0 : φ q = 0 := (mul_eq_zero.1 hp).resolve_left X_ne_zero
  have hq : q = 0 := by
    have h2 : Submodule.mkQ (Ideal.span {(X : k[X])}) (φ q) = q :=
      congrArg (fun t : polyQuot k ⟶ polyQuot k => t.hom q) hg
    rw [hp0, map_zero] at h2
    exact h2.symm
  have h1 : (1 : k[X]) ∈ Ideal.span {(X : k[X])} := (Submodule.Quotient.mk_eq_zero _).1 hq
  rw [Ideal.mem_span_singleton] at h1
  exact not_isUnit_X (isUnit_of_dvd_one h1)

/-- The functor `Hom (k[X] / (X), -)` is additive and linear but not right exact linear. -/
theorem not_isRightExactLinear_homPolyQuot : ¬ IsRightExactLinear k (homPolyQuot k) :=
  fun h => not_epi_homPolyQuot_map k
    (@IsRightExactLinear.epi_map k _ _ _ _ _ _ _ _ _ _ h _ _ (polyQuotMap k) (epi_polyQuotMap k))

end Polynomials

end TensorCat
