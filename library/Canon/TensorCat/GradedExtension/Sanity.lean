/-
Tests for graded extensions and their equivalences.
-/
import Canon.Lemmas.FurtherTheory.GradedExtension.ToBimodEquivalence
import Canon.Lemmas.TensorCat.GradedExtension.Component
import Canon.Lemmas.TensorCat.GradedExtension.Equivalence
import Canon.Lemmas.TensorCat.GradedExtension.Invertible
import Canon.Lemmas.TensorCat.GradedExtension.ToBimodRegular
import Canon.Lemmas.TensorCat.GradedExtensionEquivalence
import Canon.Lemmas.TensorCat.NilpotentExtension
import Canon.Lemmas.TensorCat.SubcategoryLift
import Canon.Lemmas.TensorCat.VecG.CenterLift
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecG.Cohomologous
import Canon.Lemmas.TensorCat.VecG.FunctorCommutator
import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.Lemmas.TensorCat.VecG.Pushforward
import Canon.Lemmas.TensorCat.VecG.PushforwardComp
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.TensorCat.Graded.Sanity
import Canon.TensorCat.GradedExtension
import Canon.TensorCat.TC.Vect
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Tests for graded extensions

* A short exact sequence of groups `N → Γ → G` gives an extension by `G` of the vector spaces
  graded by `N`; for `ℤ/2 → ℤ/4 → ℤ/2` it does not split.
* The endomorphisms of the unit of the total category are scalars.
* The vector spaces are not the total category of an extension by a non-trivial group.
* A group with an extension is finite, and over an algebraically closed field a category with an
  extension is a fusion category.
* Equivalence is reflexive, symmetric and transitive, relates two different identifications
  that differ by an automorphism of `ℤ/4 × ℤ/2` over `ℤ/2`, and it keeps the identification with `C` (two identifications of the
  trivial component of `Vec(ℤ/4 × ℤ/2)` are not equivalent), also as tensor functors (two
  identifications with the same underlying functor, whose tensorators differ by a bicharacter
  with no extension to `ℤ/4 × ℤ/2`, are not equivalent), and it keeps the degrees (two
  gradings of the same category with the same trivial component are not equivalent).
* The two actions on `toBimod` are the tensor products with the image of the object, and the
  trivial component is the image of `C`: on `Vec(ℤ/4)` the odd line of `Vec(ℤ/2)` exchanges the
  two odd lines, and on `Vec(S₃)` a three-cycle acts differently from the two sides.
* The component of each degree is a bimodule category included in `toBimod` as a fully faithful
  bimodule functor, and that of degree one is `C` with its two tensor actions.
-/

noncomputable section

namespace TensorCat.GradedExtensionSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w t

section General

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]

/-- An extension is equivalent to itself. -/
theorem isEquivalent_refl (E : GradedExtension C G) : E.IsEquivalent E :=
  ⟨𝟭 _, inferInstance, IsTensorFunctor.id k _, inferInstance, fun _ _ h => h,
    E.incl.rightUnitor, inferInstance⟩

/-- The left action is the tensor product with the image of the object. -/
theorem toBimod_left (E : GradedExtension C G) (c : C.carrier) (x : E.total.carrier) :
    (c ⊙ₗ (show E.toBimod.carrier from x)) = E.incl.obj c ⊗ x :=
  rfl

/-- The right action is the tensor product with the image of the object. -/
theorem toBimod_right (E : GradedExtension C G) (x : E.total.carrier) (c : C.carrier) :
    ((show E.toBimod.carrier from x) ⊙ᵣ c) = x ⊗ E.incl.obj c :=
  rfl

/-- The actions on morphisms are the whiskerings. -/
theorem toBimod_left_map (E : GradedExtension C G) {c c' : C.carrier} (f : c ⟶ c')
    (x : E.total.carrier) :
    (f ⊵ₗ (show E.toBimod.carrier from x)) = E.incl.map f ▷ x :=
  rfl

/-- The middle associator is the associator. -/
theorem toBimod_middle (E : GradedExtension C G) (c d : C.carrier) (x : E.total.carrier) :
    (BimoduleCategory.middleAssocIso c (show E.toBimod.carrier from x) d).hom =
      (α_ (E.incl.obj c) x (E.incl.obj d)).hom :=
  rfl

/-- Each component is stable under the two actions. -/
theorem component_action (E : GradedExtension C G) {g : G} {x : E.total.carrier}
    (hx : E.grading.component g x) (c : C.carrier) :
    E.grading.component g (E.incl.obj c ⊗ x) ∧ E.grading.component g (x ⊗ E.incl.obj c) := by
  have h := (E.ι.obj c).property
  have h₁ := E.grading.tensor_mem h hx
  have h₂ := E.grading.tensor_mem hx h
  rw [one_mul] at h₁
  rw [mul_one] at h₂
  exact ⟨h₁, h₂⟩

/-- The objects of degree one are the images of the objects of `C`. -/
theorem component_one_iff (E : GradedExtension C G) (x : E.total.carrier) :
    E.grading.component 1 x ↔ ∃ c, Nonempty (E.incl.obj c ≅ x) := by
  refine ⟨fun h => ?_, fun ⟨c, ⟨e⟩⟩ =>
    GradedSanity.component_of_iso E.grading e (E.ι.obj c).property⟩
  have := E.ι_isEquivalence
  exact ⟨E.ι.objPreimage ⟨x, h⟩,
    ⟨(E.grading.component 1).ι.mapIso (E.ι.objObjPreimageIso ⟨x, h⟩)⟩⟩

/-- The endomorphisms of the unit of an extension are scalars. -/
theorem end_unit_scalar (E : GradedExtension C G) (f : 𝟙_ E.total.carrier ⟶ 𝟙_ E.total.carrier) :
    ∃ a : k, f = a • 𝟙 _ := by
  have := E.isFusion
  obtain ⟨a, ha⟩ := (IsFusion.unit_end (k := k) (C := E.total.carrier)).2 (End.of f)
  exact ⟨a, ha.symm.trans (Algebra.algebraMap_eq_smul_one a)⟩

/-- The group of an extension is finite. -/
theorem finite_group (E : GradedExtension C G) : Finite G := by
  have := E.isFusion
  exact Grading.finite_of_isFusion k E.grading E.isFaithful

/-- Over an algebraically closed field, only fusion categories have extensions. -/
theorem isFusion_base [IsAlgClosed k] (E : GradedExtension C G) : IsFusion k C.carrier := by
  have := E.isFusion
  exact Grading.isFusion_of_isTensorEquivalent_component_one k E.grading E.isTensorEquivalent

/-- The vector spaces are not an extension of anything by a group with two elements. -/
theorem total_ne_vect (E : GradedExtension C (Multiplicative (ZMod 2))) :
    E.total ≠ FinTensorCat.vect k := by
  have hf := E.isFaithful
  revert hf
  generalize E.grading = γ
  generalize E.total = D at γ ⊢
  intro hf he
  subst he
  exact GradedSanity.not_isFaithful_fgModuleCat k _ γ hf

/-- Equivalence is symmetric and transitive. -/
theorem isEquivalent_symm_trans {E E' E'' : GradedExtension C G} (h : E.IsEquivalent E')
    (h' : E'.IsEquivalent E'') : E'.IsEquivalent E ∧ E.IsEquivalent E'' :=
  ⟨h.symm, h.trans h'⟩

/-- The component of each degree is a bimodule category over `C` with a fully faithful bimodule
functor into `toBimod` whose image is that component. -/
theorem toBimod_component (E : GradedExtension C G) (g : G) :
    ∃ (M : FinBimodCat k C C) (F : M ⟶ E.toBimod), F.toFunctor.Full ∧ F.toFunctor.Faithful ∧
      ∀ x : E.total.carrier, F.toFunctor.essImage x ↔ E.grading.component g x :=
  ⟨E.component g, E.componentIncl g, inferInstanceAs (E.grading.component g).ι.Full,
    inferInstanceAs (E.grading.component g).ι.Faithful,
    fun x => (E.componentIncl_essImage g x).symm⟩

/-- The component of degree one is `C` as a bimodule category over itself. -/
theorem toBimod_component_one (E : GradedExtension C G) :
    ∃ F : BimoduleFunctor k C.carrier C.carrier (FinBimodCat.regular C).carrier E.toBimod.carrier,
      F.toFunctor.Full ∧ F.toFunctor.Faithful ∧
        ∀ x : E.total.carrier, F.toFunctor.essImage x ↔ E.grading.component 1 x :=
  GradedExtension.exists_regular_bimoduleFunctor E

/-- The component of each degree is an invertible bimodule category, included in `toBimod`. -/
theorem toBimod_component_invertible (E : GradedExtension C G) (g : G) :
    ∃ (M : FinBimodCat k C C) (F : M ⟶ E.toBimod), M.IsInvertible ∧ F.toFunctor.Full ∧
      F.toFunctor.Faithful ∧ ∀ x : E.total.carrier,
        F.toFunctor.essImage x ↔ E.grading.component g x :=
  ⟨E.component g, E.componentIncl g, E.isInvertible_component g,
    inferInstanceAs (E.grading.component g).ι.Full,
    inferInstanceAs (E.grading.component g).ι.Faithful,
    fun x => (E.componentIncl_essImage g x).symm⟩

/-- Equivalent extensions have equivalent bimodule categories. -/
theorem toBimod_of_isEquivalent {E E' : GradedExtension C G} (h : E.IsEquivalent E') :
    FinBimodCat.IsEquivalent E.toBimod E'.toBimod :=
  FurtherTheory.GradedExtension.isEquivalent_toBimod h

end General

section VecExtension

variable {N Γ G : Type} [Group N] [Finite N] [Group Γ] [Finite Γ] [Group G]

/-- The vector spaces graded by a group, with trivial associator. -/
abbrev vec (N : Type) [Group N] [Finite N] : FinTensorCat.{0, 0, 1} ℚ :=
  FinTensorCat.vecG ℚ (1 : groupCohomology.mulCocycles₃ N ℚˣ)

variable (φ : Γ →* G) (hφ : Function.Surjective φ) (f : N →* Γ) (hf : Function.Injective f)
  (hex : ∀ a, φ a = 1 ↔ a ∈ Set.range f)

/-- The homomorphism `f`, compatible with the trivial cocycles. -/
abbrev cocycleHom : VecG.CocycleHom (1 : groupCohomology.mulCocycles₃ N ℚˣ)
    (1 : groupCohomology.mulCocycles₃ Γ ℚˣ) :=
  ⟨f, fun _ _ _ => rfl⟩

/-- Relabelling along `f`, as a functor of the tensor categories. -/
def push : (vec N).carrier ⥤ (vec Γ).carrier :=
  VecG.pushforward (cocycleHom f)

instance monoidal_push : (push f).Monoidal :=
  inferInstanceAs (VecG.pushforward (cocycleHom f)).Monoidal

instance additive_push : (push f).Additive :=
  inferInstanceAs (VecG.pushforward (cocycleHom f)).Additive

instance linear_push : (push f).Linear ℚ :=
  inferInstanceAs ((VecG.pushforward (cocycleHom f)).Linear ℚ)

instance faithful_push : (push f).Faithful :=
  inferInstanceAs (VecG.pushforward (cocycleHom f)).Faithful

/-- The grading defined by `φ`. -/
def degrees : Grading G (vec Γ).carrier :=
  VecG.gradingOfHom φ

include hex in
/-- The relabelled objects have degree one. -/
theorem push_mem (X : (vec N).carrier) : (degrees φ).component 1 ((push f).obj X) :=
  fun i => (hex _).2 ⟨X.deg i, rfl⟩

/-- The extension of `Vec_N` by `G` of a short exact sequence `N → Γ → G`. -/
def vecExtension (φ : Γ →* G) (hφ : Function.Surjective φ) (f : N →* Γ)
    (hf : Function.Injective f) (hex : ∀ a, φ a = 1 ↔ a ∈ Set.range f) :
    GradedExtension (vec N) G :=
  letI := SubcategoryLift.monoidal ((degrees φ).component 1) (push f) (push_mem φ f hex)
  haveI := SubcategoryLift.additive ((degrees φ).component 1) (push f) (push_mem φ f hex)
  haveI := SubcategoryLift.linear (k := ℚ) ((degrees φ).component 1) (push f) (push_mem φ f hex)
  haveI : (push f).Full := VecG.pushforward_full (cocycleHom f) hf
  haveI : (((degrees φ).component 1).lift (push f) (push_mem φ f hex)).EssSurj := ⟨fun Y => by
    obtain ⟨X, ⟨e⟩⟩ := (VecG.essImage_pushforward_iff (cocycleHom f) Y.obj).2
      fun i => (hex _).1 (Y.property i)
    exact ⟨X, ⟨((degrees φ).component 1).isoMk e⟩⟩⟩
  haveI : (((degrees φ).component 1).lift (push f) (push_mem φ f hex)).IsEquivalence := { }
  { total := vec Γ
    isFusion := VecG.isFusion
    grading := degrees φ
    isFaithful := (VecG.gradingOfHom_isFaithful_iff φ).2 hφ
    ι := ((degrees φ).component 1).lift (push f) (push_mem φ f hex)
    ι_isTensorFunctor := IsTensorFunctor.of_isEquivalence _
    ι_isEquivalence := inferInstance }

/-- The group with two elements. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- The group with two generators of order two. -/
abbrev Z22 : Type := Multiplicative (ZMod 2 × ZMod 2)

/-- The group `ℤ/4`. -/
abbrev Z4 : Type := Multiplicative (ZMod 4)

/-- The group `ℤ/4 × ℤ/2`. -/
abbrev Z42 : Type := Multiplicative (ZMod 4 × ZMod 2)

/-- A homomorphism of multiplicative groups from a decidable additive condition. -/
def mkHom {A B : Type} [AddCommGroup A] [AddCommGroup B] (F : A → B) (h0 : F 0 = 0)
    (hadd : ∀ a b, F (a + b) = F a + F b) : Multiplicative A →* Multiplicative B :=
  AddMonoidHom.toMultiplicative { toFun := F, map_zero' := h0, map_add' := hadd }

/-- An element of `ℤ/2` as an element of `ℤ/4` of order at most two. -/
def double (x : ZMod 2) : ZMod 4 :=
  if x = 0 then 0 else 2

/-- Reduction from `ℤ/4` to `ℤ/2`. -/
def parity (x : ZMod 4) : ZMod 2 :=
  (x.val : ZMod 2)

/-- **An example**: `Vec(ℤ/4)` is an extension by `ℤ/2` of `Vec(ℤ/2)`. -/
def quarterExtension : GradedExtension (vec Z2) Z2 :=
  vecExtension (mkHom parity (by decide) (by decide)) (by decide)
    (mkHom double (by decide) (by decide)) (by decide) (by decide)

/-- As a bimodule category an extension is all of the total category: that of `Vec(ℤ/4)` over
`Vec(ℤ/2)` has four simple objects. -/
theorem rank_toBimod_quarter : rank quarterExtension.toBimod.carrier = 4 :=
  (VecG.rank_eq ℚ (1 : groupCohomology.mulCocycles₃ Z4 ℚˣ)).trans (Nat.card_zmod 4)

/-- The line of odd degree `1` of `Vec(ℤ/4)` moves to the one of degree `3` when the odd line of
`Vec(ℤ/2)` acts on it. -/
theorem toBimod_quarter_moves :
    ¬ Nonempty (((show (vec Z2).carrier from VecG.single ℚ 1 (Multiplicative.ofAdd 1)) ⊙ₗ
          (show quarterExtension.toBimod.carrier from
            VecG.single ℚ (1 : groupCohomology.mulCocycles₃ Z4 ℚˣ) (Multiplicative.ofAdd 1))) ≅
        (show quarterExtension.toBimod.carrier from
          VecG.single ℚ (1 : groupCohomology.mulCocycles₃ Z4 ℚˣ) (Multiplicative.ofAdd 1))) := by
  rintro ⟨e⟩
  obtain ⟨i, hi⟩ := VecG.exists_deg_eq_of_iso (k := ℚ)
    (ω := (1 : groupCohomology.mulCocycles₃ Z4 ℚˣ)) e PUnit.unit
  exact absurd hi
    (by decide : (Multiplicative.ofAdd 3 : Z4) ≠ Multiplicative.ofAdd 1)

/-- The permutations of three letters. -/
abbrev S3 : Type := Equiv.Perm (Fin 3)

/-- `Vec(S₃)` is an extension by `{±1}` of the vector spaces graded by the even permutations. -/
def permExtension : GradedExtension (vec (alternatingGroup (Fin 3))) ℤˣ :=
  vecExtension Equiv.Perm.sign (Equiv.Perm.sign_surjective (Fin 3))
    (alternatingGroup (Fin 3)).subtype (Subgroup.subtype_injective _)
    fun a => ⟨fun h => ⟨⟨a, Equiv.Perm.mem_alternatingGroup.2 h⟩, rfl⟩,
      fun ⟨b, hb⟩ => hb ▸ Equiv.Perm.mem_alternatingGroup.1 b.2⟩

/-- A cycle of length three. -/
abbrev threeCycle : alternatingGroup (Fin 3) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩

/-- **The two sides differ**: in `Vec(S₃)` a three-cycle acting on a transposition from the left
and from the right gives different transpositions, each of them odd again. -/
theorem toBimod_sides_differ :
    ¬ Nonempty (((show (vec (alternatingGroup (Fin 3))).carrier from VecG.single ℚ 1 threeCycle) ⊙ₗ
          (show permExtension.toBimod.carrier from
            VecG.single ℚ (1 : groupCohomology.mulCocycles₃ S3 ℚˣ) (Equiv.swap 0 1))) ≅
        ((show permExtension.toBimod.carrier from
            VecG.single ℚ (1 : groupCohomology.mulCocycles₃ S3 ℚˣ) (Equiv.swap 0 1)) ⊙ᵣ
          (show (vec (alternatingGroup (Fin 3))).carrier from VecG.single ℚ 1 threeCycle))) := by
  rintro ⟨e⟩
  obtain ⟨i, hi⟩ := VecG.exists_deg_eq_of_iso (k := ℚ)
    (ω := (1 : groupCohomology.mulCocycles₃ S3 ℚˣ)) e (PUnit.unit, PUnit.unit)
  exact absurd hi
    (by decide : (threeCycle : S3) * Equiv.swap 0 1 ≠ Equiv.swap 0 1 * (threeCycle : S3))

/-- **The two actions are not interchangeable**: some object of `Vec(A₃)` acts on some object of
the bimodule category of `Vec(S₃)` differently from the two sides. -/
theorem toBimod_perm_not_symmetric :
    ∃ (c : (vec (alternatingGroup (Fin 3))).carrier) (x : permExtension.toBimod.carrier),
      ¬ Nonempty (c ⊙ₗ x ≅ x ⊙ᵣ c) :=
  ⟨_, _, toBimod_sides_differ⟩

/-- The lines of `Vec(A₃)` commute. -/
def commIso (c m : (vec (alternatingGroup (Fin 3))).carrier) : c ⊗ m ≅ m ⊗ c :=
  VecG.monoIso (Equiv.prodComm _ _)
    (fun _ => (by decide : ∀ a b : alternatingGroup (Fin 3), a * b = b * a) _ _) fun _ => 1

/-- **The odd component is twisted**: no fully faithful bimodule functor from `Vec(A₃)` into the
bimodule category of `Vec(S₃)` has the odd component as its image. -/
theorem toBimod_perm_odd_not_regular :
    ¬ ∃ F : BimoduleFunctor ℚ (vec (alternatingGroup (Fin 3))).carrier
        (vec (alternatingGroup (Fin 3))).carrier
        (FinBimodCat.regular (vec (alternatingGroup (Fin 3)))).carrier
        permExtension.toBimod.carrier,
      F.toFunctor.Full ∧ F.toFunctor.Faithful ∧
        ∀ x : permExtension.total.carrier,
          F.toFunctor.essImage x ↔ permExtension.grading.component (-1) x := by
  rintro ⟨F, -, -, hF⟩
  let c : (vec (alternatingGroup (Fin 3))).carrier := VecG.single ℚ 1 threeCycle
  obtain ⟨m, ⟨e⟩⟩ := (hF (show permExtension.total.carrier from
    VecG.single ℚ (1 : groupCohomology.mulCocycles₃ S3 ℚˣ) (Equiv.swap 0 1))).2
      fun _ => Equiv.Perm.sign_swap (by decide)
  refine toBimod_sides_differ ⟨?_⟩
  exact (MonoidalLeftAction.curriedAction _ permExtension.toBimod.carrier |>.obj c).mapIso e.symm ≪≫
    Functor.LeftLinear.μₗIso F.toFunctor c m ≪≫ F.toFunctor.mapIso (commIso c m) ≪≫
    (Functor.RightLinear.μᵣIso F.toFunctor m c).symm ≪≫
      ((MonoidalRightAction.curriedAction _ permExtension.toBimod.carrier).obj c).mapIso e

/-- The identification `(x, y) ↦ (2x, y)` of the trivial component of `Vec(ℤ/4 × ℤ/2)`. -/
def straight : GradedExtension (vec Z22) Z2 :=
  vecExtension (mkHom (fun a : ZMod 4 × ZMod 2 => parity a.1) (by decide) (by decide)) (by decide)
    (mkHom (fun a : ZMod 2 × ZMod 2 => (double a.1, a.2)) (by decide) (by decide)) (by decide)
    (by decide)

/-- The identification `(x, y) ↦ (2y, x)` of the same component. -/
def swapped : GradedExtension (vec Z22) Z2 :=
  vecExtension (mkHom (fun a : ZMod 4 × ZMod 2 => parity a.1) (by decide) (by decide)) (by decide)
    (mkHom (fun a : ZMod 2 × ZMod 2 => (double a.2, a.1)) (by decide) (by decide)) (by decide)
    (by decide)

/-- A monoidal equivalence sends a one-dimensional object to an object with a basis vector. -/
theorem nonempty_ι_obj (F : (vec Z42).carrier ⥤ (vec Z42).carrier) (hF : F.Monoidal)
    (hT : IsTensorFunctor ℚ F) (a : Z42) :
    Nonempty (F.obj (VecG.single ℚ (1 : groupCohomology.mulCocycles₃ Z42 ℚˣ) a)).ι := by
  refine VecG.nonempty_ι_of_not_isZero fun h => VecG.not_isZero_single
    (k := ℚ) (ω := (1 : groupCohomology.mulCocycles₃ Z42 ℚˣ)) a ((IsZero.iff_id_eq_zero _).2 ?_)
  have := hT.additive
  exact hT.map_injective (h.eq_of_src _ _)

/-- **Equivalence keeps the identification with `C`.** -/
theorem not_isEquivalent_straight_swapped : ¬ straight.IsEquivalent swapped := by
  rintro ⟨F, hM, hF, -, -, α, -⟩
  let ω : groupCohomology.mulCocycles₃ Z42 ℚˣ := 1
  let a : Z42 := Multiplicative.ofAdd (1, 0)
  let n : Z22 := Multiplicative.ofAdd (1, 0)
  let c : (vec Z22).carrier := VecG.single ℚ (1 : groupCohomology.mulCocycles₃ Z22 ℚˣ) n
  let x : (vec Z42).carrier := VecG.single ℚ ω a
  have p : x ⊗ x ≅ (show (vec Z42).carrier from straight.incl.obj c) :=
    VecG.monoIso (Equiv.prodPUnit PUnit) (fun _ => rfl) fun _ => 1
  let F' : (vec Z42).carrier ⥤ (vec Z42).carrier := F
  let _ : F'.Monoidal := hM
  let e : F'.obj x ⊗ F'.obj x ≅ (show (vec Z42).carrier from swapped.incl.obj c) :=
    Functor.Monoidal.μIso F' x x ≪≫ F'.mapIso p ≪≫ α.app c
  obtain ⟨⟨i, j⟩, hij⟩ := VecG.exists_deg_eq_of_iso e PUnit.unit
  obtain ⟨⟨i', j'⟩, hi⟩ := VecG.exists_deg_eq_of_iso e.symm ((i, i) : _ × _)
  have key : ∀ d : Z42, d * d ≠ Multiplicative.ofAdd (0, 1) := by decide
  exact key _ hi.symm

/-- The bicharacter `(-1) ^ (x₁ y₂)` of `ℤ/2 × ℤ/2`. -/
def sign (a b : Z22) : ℚˣ :=
  Units.map (Int.castRingHom ℚ).toMonoidHom
    (if a.toAdd.1 = 1 ∧ b.toAdd.2 = 1 then -1 else 1)

/-- The bicharacter is a 2-cocycle. -/
theorem sign_cocycle (a b c : Z22) :
    (1 : groupCohomology.mulCocycles₃ Z22 ℚˣ).1 a b c * sign b c * sign a (b * c) =
      (1 : groupCohomology.mulCocycles₃ Z22 ℚˣ).1 a b c * sign a b * sign (a * b) c := by
  simp only [sign, OneMemClass.coe_one, Pi.one_apply, one_mul, ← map_mul]
  refine congrArg _ ?_
  revert a b c
  decide

/-- The identification `straight` with its tensorator multiplied by the bicharacter. -/
def twisted : GradedExtension (vec Z22) Z2 :=
  let R : (vec Z22).carrier ⥤ (vec Z22).carrier :=
    VecG.relabel (ω := (1 : groupCohomology.mulCocycles₃ Z22 ℚˣ)) 1
  letI : R.Monoidal := VecG.relabelMonoidal sign sign_cocycle
  haveI : R.IsEquivalence := VecG.relabel_isEquivalence
  haveI : R.Additive := VecG.relabel_additive
  haveI : R.Linear ℚ := VecG.relabel_linear
  haveI := straight.ι_isEquivalence
  haveI := straight.ι_isTensorFunctor.additive
  haveI := straight.ι_isTensorFunctor.linear
  { straight with
    ι := R ⋙ straight.ι
    ιMonoidal := inferInstance
    ι_isTensorFunctor := IsTensorFunctor.of_isEquivalence _
    ι_isEquivalence := inferInstance }

/-- The inclusion of the labels `(x, y) ↦ (2x, y)`. -/
abbrev label : Z22 →* Z42 :=
  mkHom (fun a : ZMod 2 × ZMod 2 => (double a.1, a.2)) (by decide) (by decide)

/-- The one-dimensional object of `Vec(ℤ/4 × ℤ/2)` of degree `g`. -/
abbrev line (g : Z42) : VecG ℚ (1 : groupCohomology.mulCocycles₃ Z42 ℚˣ) :=
  VecG.single ℚ 1 g

/-- A monoidal autoequivalence of `Vec(ℤ/4 × ℤ/2)` has no square scalar `-1`, so it cannot
multiply the products of the lines of the labels by the bicharacter. -/
theorem false_of_sign_scalars (F : VecG ℚ (1 : groupCohomology.mulCocycles₃ Z42 ℚˣ) ⥤
      VecG ℚ (1 : groupCohomology.mulCocycles₃ Z42 ℚˣ))
    [F.Monoidal] [F.Additive] [F.Linear ℚ] [F.IsEquivalence]
    (φ : ∀ a : Z22, F.obj (line (label a)) ≅ line (label a))
    (h : ∀ (a b l : Z22) (hl : label l = label a * label b), l = a * b →
      Functor.LaxMonoidal.μ F (line (label a)) (line (label b)) ≫
          F.map (VecG.singleMulIso _ _ _ hl).hom ≫ (φ l).hom =
        ((φ a).hom ⊗ₘ (φ b).hom) ≫ ((sign a b : ℚ) • (VecG.singleMulIso _ _ _ hl).hom)) :
    False := by
  obtain ⟨c, hc0, hc, hcm⟩ :=
    VecG.exists_cocycle_of_monoidal F fun g => VecG.nonempty_unique_ι_obj_single F g
  let u : ∀ g, Unique (F.obj (line g)).ι := fun g =>
    (VecG.nonempty_unique_ι_obj_single F g).some
  let e : Z22 → ℚ := fun a => VecG.mat (φ a).hom (u (label a)).default PUnit.unit
  have key : ∀ (a b l : Z22) (hl : label l = label a * label b), l = a * b →
      c (label a) (label b) * e l = e a * e b * (sign a b : ℚ) := by
    intro a b l hl hab
    have h1 := congrArg (fun t => VecG.mat t ((u (label a)).default, (u (label b)).default)
      PUnit.unit) (h a b l hl hab)
    rw [← Category.assoc, VecG.mat_comp_of_forall_eq _ _ _ _ _ (u (label l)).uniq, hcm] at h1
    rw [VecG.mat_comp_of_forall_eq _ _ _ _ (PUnit.unit, PUnit.unit) (fun _ => rfl),
      VecG.mat_smul_apply, VecG.mat_singleMulIso_hom, mul_one, VecG.mat_tensorHom] at h1
    exact h1
  have he : ∀ a, e a ≠ 0 := by
    intro a h0
    have h1 := congrArg (fun t => VecG.mat t (u (label a)).default (u (label a)).default)
      (φ a).hom_inv_id
    rw [VecG.mat_comp_of_forall_eq _ _ _ _ PUnit.unit (fun _ => rfl), VecG.mat_id_apply_self]
      at h1
    change e a * _ = 1 at h1
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  let a : Z22 := Multiplicative.ofAdd (1, 0)
  let b : Z22 := Multiplicative.ofAdd (0, 1)
  let z : Z42 := Multiplicative.ofAdd (1, 0)
  have hab := key a b (a * b) (map_mul _ _ _) rfl
  have hba := key b a (a * b) (by decide) (mul_comm _ _)
  have hsa : (sign a b : ℚ) = -1 := by
    rw [sign, if_pos (by decide)]; simp
  have hsb : (sign b a : ℚ) = 1 := by
    rw [sign, if_neg (by decide)]; simp
  rw [hsa] at hab
  rw [hsb] at hba
  have hneg : c (z * z) (label b) = -c (label b) (z * z) := by
    rw [show z * z = label a by decide]
    refine mul_right_cancel₀ (he (a * b)) ?_
    linear_combination hab + hba
  have hsq := VecG.commutator_mul_self hc0 hc (Commute.all z (label b))
  rw [hneg] at hsq
  have h2 : c (label b) z ^ 2 + c z (label b) ^ 2 = 0 := by
    refine mul_left_cancel₀ (hc0 (label b) (z * z)) ?_
    linear_combination -hsq
  have h3 : 0 < c (label b) z ^ 2 := pow_two_pos_of_ne_zero (hc0 _ _)
  nlinarith [sq_nonneg (c z (label b))]

/-- **Equivalence keeps the tensor structure of the identification with `C`**: the two
identifications have the same underlying functor and are not equivalent. -/
theorem not_isEquivalent_straight_twisted : ¬ straight.IsEquivalent twisted := by
  rintro ⟨F, hM, hF, hE, -, α, hα⟩
  let L : Z22 → (vec Z22).carrier := fun a => VecG.single ℚ 1 a
  refine @false_of_sign_scalars F hM hF.additive hF.linear hE (fun a => α.app (L a)) ?_
  intro a b l hl hab
  let s : L a ⊗ L b ⟶ L l := (VecG.singleMulIso a b l hab).hom
  have hn : F.map (straight.incl.map s) ≫ α.hom.app (L l) =
      α.hom.app (L a ⊗ L b) ≫ twisted.incl.map s :=
    α.hom.naturality s
  have ht : Functor.LaxMonoidal.μ F (straight.incl.obj (L a)) (straight.incl.obj (L b)) ≫
      F.map (Functor.LaxMonoidal.μ straight.incl (L a) (L b)) ≫ α.hom.app (L a ⊗ L b) =
      (α.hom.app (L a) ⊗ₘ α.hom.app (L b)) ≫ Functor.LaxMonoidal.μ twisted.incl (L a) (L b) :=
    (Category.assoc _ _ _).symm.trans (hα.tensor (L a) (L b))
  have h₁ : Functor.LaxMonoidal.μ straight.incl (L a) (L b) ≫ straight.incl.map s =
      (VecG.singleMulIso (label a) (label b) (label l) hl).hom := by
    change (𝟙 _ ≫ _) ≫ _ = _
    rw [Category.id_comp]
    refine VecG.hom_ext fun p q => (VecG.mat_comp_of_forall_eq _ _ _ _
      (PUnit.unit, PUnit.unit) (fun _ => rfl)).trans ?_
    exact (one_mul _).trans rfl
  have h₂ : Functor.LaxMonoidal.μ twisted.incl (L a) (L b) ≫ twisted.incl.map s =
      (sign a b : ℚ) • (VecG.singleMulIso (label a) (label b) (label l) hl).hom := by
    change (𝟙 _ ≫ _) ≫ _ = _
    rw [Category.id_comp]
    refine VecG.hom_ext fun p q => (VecG.mat_comp_of_forall_eq _ _ _ _
      (PUnit.unit, PUnit.unit) (fun _ => rfl)).trans ?_
    have hμ : VecG.mat (X := line (label a) ⊗ line (label b))
        (Y := VecG.pushObj 1 label (L a ⊗ L b))
        ((twisted.grading.component 1).ι.map (Functor.LaxMonoidal.μ twisted.ι (L a) (L b))) p
        (PUnit.unit, PUnit.unit) = (sign a b : ℚ) :=
      (VecG.mat_comp_of_forall_eq _ _ _ _ (PUnit.unit, PUnit.unit) (fun _ => rfl)).trans
        (one_mul _)
    refine (congrArg₂ (· * ·) hμ (?_ : _ = (1 : ℚ))).trans ?_
    · rfl
    · exact congrArg ((sign a b : ℚ) * ·)
        (VecG.mat_singleMulIso_hom (k := ℚ) (ω := 1) (label a) (label b) (label l) hl p q).symm
  have h3 : Functor.LaxMonoidal.μ F (straight.incl.obj (L a)) (straight.incl.obj (L b)) ≫
      F.map (Functor.LaxMonoidal.μ straight.incl (L a) (L b) ≫ straight.incl.map s) ≫
        α.hom.app (L l) =
      (α.hom.app (L a) ⊗ₘ α.hom.app (L b)) ≫
        Functor.LaxMonoidal.μ twisted.incl (L a) (L b) ≫ twisted.incl.map s := by
    rw [F.map_comp, Category.assoc, hn]
    have h4 := ht =≫ twisted.incl.map s
    simp only [Category.assoc] at h4
    exact h4
  rw [h₁, h₂] at h3
  exact h3

/-- The identification `(x, y) ↦ (2 (x + y), y)` of the same component. -/
def sheared : GradedExtension (vec Z22) Z2 :=
  vecExtension (mkHom (fun a : ZMod 4 × ZMod 2 => parity a.1) (by decide) (by decide)) (by decide)
    (mkHom (fun a : ZMod 2 × ZMod 2 => (double (a.1 + a.2), a.2)) (by decide) (by decide))
    (by decide) (by decide)

/-- The automorphism `(x, y) ↦ (x + 2y, y)` of `ℤ/4 × ℤ/2`. -/
abbrev shear : Z42 →* Z42 :=
  mkHom (fun a : ZMod 4 × ZMod 2 => (a.1 + double a.2, a.2)) (by decide) (by decide)

/-- The two identifications send an object of `Vec(ℤ/2 × ℤ/2)` to different objects. -/
theorem straight_ne_sheared : ¬ Nonempty (straight.incl ≅ sheared.incl) := by
  rintro ⟨e⟩
  obtain ⟨i, hi⟩ := VecG.exists_deg_eq_of_iso
    (X := straight.incl.obj (VecG.single ℚ 1 (Multiplicative.ofAdd (0, 1) : Z22)))
    (Y := sheared.incl.obj (VecG.single ℚ 1 (Multiplicative.ofAdd (0, 1) : Z22)))
    (e.app _) PUnit.unit
  exact absurd hi (by decide : (Multiplicative.ofAdd (0, 1) : Z42) ≠ Multiplicative.ofAdd (2, 1))

/-- **Different identifications can be equivalent**: relabelling along an automorphism of
`ℤ/4 × ℤ/2` over `ℤ/2` carries `straight` to `sheared`. -/
theorem isEquivalent_straight_sheared : straight.IsEquivalent sheared := by
  have hT : IsTensorFunctor ℚ (push shear) := by
    have : (push shear).Full := VecG.pushforward_full (cocycleHom shear) (by decide)
    have : (push shear).EssSurj := ⟨fun Y => (VecG.essImage_pushforward_iff (cocycleHom shear) Y).2
      fun i => (by decide : ∀ a : Z42, ∃ b, shear b = a) (Y.deg i)⟩
    have : (push shear).IsEquivalence := { }
    exact IsTensorFunctor.of_isEquivalence (push shear)
  let χ : Z22 →* Z42 :=
    mkHom (fun a : ZMod 2 × ZMod 2 => (double (a.1 + a.2), a.2)) (by decide) (by decide)
  have hd : ∀ (g : Z2) X, straight.grading.component g X →
      sheared.grading.component g ((push shear).obj X) := fun g X h i =>
    ((by decide : ∀ a : Z42, parity (shear a).toAdd.1 = parity a.toAdd.1) (X.deg i)).trans (h i)
  let α₀ := VecG.pushforwardCompIso (k := ℚ) (cocycleHom label) (cocycleHom shear) (cocycleHom χ)
    (by decide : ∀ a, χ a = shear (label a))
  have hα₀ : NatTrans.IsMonoidal α₀.hom := VecG.isMonoidal_pushforwardCompIso _ _ _ _
  let F : straight.total.carrier ⥤ sheared.total.carrier := push shear
  let hM : F.Monoidal := monoidal_push shear
  let α : straight.incl ⋙ F ≅ sheared.incl := α₀
  refine ⟨F, hM, hT, @GradedExtension.isEquivalence_of_incl _ _ _ _ _ straight sheared F hM hT hd α,
    hd, α, ⟨?_, ?_⟩⟩
  · refine Eq.trans ?_ (hα₀.unit.trans ?_)
    · change (Functor.LaxMonoidal.ε (push shear) ≫ (push shear).map
          (𝟙 _ ≫ Functor.LaxMonoidal.ε (push label))) ≫ α₀.hom.app _ =
        (Functor.LaxMonoidal.ε (push shear) ≫ (push shear).map
          (Functor.LaxMonoidal.ε (push label))) ≫ α₀.hom.app _
      rw [Category.id_comp]
    · exact (Category.id_comp _).symm
  · intro X Y
    refine Eq.trans ?_ ((hα₀.tensor X Y).trans ?_)
    · change (Functor.LaxMonoidal.μ (push shear) _ _ ≫ (push shear).map
          (𝟙 _ ≫ Functor.LaxMonoidal.μ (push label) X Y)) ≫ α₀.hom.app _ =
        (Functor.LaxMonoidal.μ (push shear) _ _ ≫ (push shear).map
          (Functor.LaxMonoidal.μ (push label) X Y)) ≫ α₀.hom.app _
      rw [Category.id_comp]
    · exact congrArg _ (Category.id_comp _).symm

/-- The grading `(a, b) ↦ (a mod 2, b)` of `Vec(ℤ/4 × ℤ/2)`. -/
def firstDegrees : GradedExtension (vec Z2) Z22 :=
  vecExtension (mkHom (fun a : ZMod 4 × ZMod 2 => (parity a.1, a.2)) (by decide) (by decide))
    (by decide) (mkHom (fun x : ZMod 2 => ((double x, 0) : ZMod 4 × ZMod 2)) (by decide) (by decide)) (by decide)
    (by decide)

/-- The grading `(a, b) ↦ (b, a mod 2)` of the same category. -/
def secondDegrees : GradedExtension (vec Z2) Z22 :=
  vecExtension (mkHom (fun a : ZMod 4 × ZMod 2 => (a.2, parity a.1)) (by decide) (by decide))
    (by decide) (mkHom (fun x : ZMod 2 => ((double x, 0) : ZMod 4 × ZMod 2)) (by decide) (by decide)) (by decide)
    (by decide)

/-- **Equivalence keeps the degrees.** -/
theorem not_isEquivalent_first_second : ¬ firstDegrees.IsEquivalent secondDegrees := by
  rintro ⟨F, hM, hF, -, hdeg, -⟩
  let ω : groupCohomology.mulCocycles₃ Z42 ℚˣ := 1
  let x : (vec Z42).carrier := VecG.single ℚ ω (Multiplicative.ofAdd (0, 1))
  have hx := hdeg (Multiplicative.ofAdd (0, 1)) x fun _ => rfl
  have p : x ⊗ x ≅ 𝟙_ (vec Z42).carrier :=
    VecG.monoIso (Equiv.prodPUnit PUnit)
      (fun _ => (by decide : (1 : Z42) = Multiplicative.ofAdd (0, 1) * Multiplicative.ofAdd (0, 1)))
      fun _ => 1
  let e : F.obj x ⊗ F.obj x ≅ 𝟙_ (vec Z42).carrier :=
    Functor.Monoidal.μIso F x x ≪≫ F.mapIso p ≪≫ (Functor.Monoidal.εIso F).symm
  obtain ⟨i⟩ := nonempty_ι_obj F hM hF (Multiplicative.ofAdd (0, 1))
  obtain ⟨j, hj⟩ := VecG.exists_deg_eq_of_iso e.symm ((i, i) : _ × _)
  have key : ∀ d : Z42, Multiplicative.ofAdd (d.toAdd.2, parity d.toAdd.1) =
      (Multiplicative.ofAdd (0, 1) : Z22) → d * d ≠ 1 := by decide
  exact key _ (hx i) hj.symm

end VecExtension

end TensorCat.GradedExtensionSanity

end
