/-
Tests for realised extensions, their equivalences and their twists.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.QuarterTwist
import Canon.Lemmas.FurtherTheory.TensorCat.RealisationLift
import Canon.Lemmas.FurtherTheory.TensorCat.RealisationTransport
import Canon.Lemmas.TensorCat.GradedExtension.CubeTwistExample
import Canon.Lemmas.TensorCat.GradedExtension.ExistsRealisation
import Canon.Lemmas.TensorCat.GradedExtension.RatioClass
import Canon.Lemmas.TensorCat.GradedExtension.SignFibre
import Canon.Lemmas.TensorCat.GradedExtension.SignTwistExample
import Canon.Lemmas.TensorCat.GradedExtension.TrivialLiftSection
import Canon.Lemmas.TensorCat.GradedFamilyExamples
import Canon.Lemmas.TensorCat.Picard.Presentation
import Canon.Lemmas.TensorCat.SubcategoryLift
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.ZeroTensorCat
import Canon.TensorCat.GradedExtension.Realisation
import Canon.TensorCat.GradedExtension.Sanity

/-!
# Tests for realisations of lifts by extensions

* A fusion category, as an extension by the trivial group, realises the trivial lift.
* In every realisation the functor of degree `g` lands in and fills the component of degree `g`;
  for the trivial lift the functor of degree one sends the unit to the unit.
* Equivalence is reflexive, symmetric and transitive, so two realised extensions have the same
  class exactly when they are equivalent; equivalent ones are twists of each other by zero.
* The cocycle of a twisted equivalence is one as soon as an argument is one.
* A twist can only rescale the associativity of three objects of degree one by one.
* No extension realises a lift for the zero category, so it has no class.
* `Vec(ℤ/4)`, an extension of `Vec(ℤ/2)` by a group with two elements, realises a lift and does
  not realise the trivial one; over the lift of `Vec(ℤ/2)` as an extension of the vector spaces
  the twist by the sign cocycle gives an inequivalent realised extension, which has no fibre
  functor.
* An extension realises exactly the monoidal functors isomorphic to its lift, and all of them
  induce its classifying homomorphism, which is nontrivial for `Vec(S₃)` over `Vec(A₃)`.
* A nonzero twist changes the class; equivalence of realised extensions is what classes identify.
* `Vec(ℤ/4)` over `Vec(ℤ/2)` realises one lift in two ways with different classes: the twist by the
  sign cocycle does not change the extension, only the identification of its lift.
* Twisting by a class has a result, and only one class leads from a realised extension to another;
  a nonzero class leads to an inequivalent one and so to another class; multiplying the
  associativity by a cocycle twists by its class and, for a cocycle of the group of order three,
  not by the negative of its class.
-/

noncomputable section

namespace TensorCat.RealisationSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

section Unit

variable {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] {c c' m : A}

/-- The associativity law of an identity lineator on the left. -/
theorem lineator₁ {t : c ⊗ c' ⟶ c ⊗ c'} (h : t = 𝟙 _) :
    𝟙 ((c ⊗ c') ⊗ m) ≫ (α_ c c' m).hom =
      (t ▷ m ≫ (α_ c c' m).hom) ≫ c ◁ 𝟙 (c' ⊗ m) ≫ 𝟙 (c ⊗ c' ⊗ m) := by
  subst h; simp

/-- Its inverse form. -/
theorem lineator₂ {t : c ⊗ c' ⟶ c ⊗ c'} (h : t = 𝟙 _) :
    𝟙 ((c ⊗ c') ⊗ m) ≫ t ▷ m ≫ (α_ c c' m).hom =
      (α_ c c' m).hom ≫ 𝟙 (c ⊗ c' ⊗ m) ≫ c ◁ 𝟙 (c' ⊗ m) := by
  subst h; simp

/-- The associativity law of an identity lineator on the right. -/
theorem lineator₃ {t : c ⊗ c' ⟶ c ⊗ c'} (h : t = 𝟙 _) :
    𝟙 (m ⊗ c ⊗ c') ≫ (α_ m c c').inv =
      (m ◁ t ≫ (α_ m c c').inv) ≫ 𝟙 (m ⊗ c) ▷ c' ≫ 𝟙 ((m ⊗ c) ⊗ c') := by
  subst h; simp

/-- Its inverse form. -/
theorem lineator₄ {t : c ⊗ c' ⟶ c ⊗ c'} (h : t = 𝟙 _) :
    𝟙 (m ⊗ c ⊗ c') ≫ m ◁ t ≫ (α_ m c c').inv =
      (α_ m c c').inv ≫ 𝟙 ((m ⊗ c) ⊗ c') ≫ 𝟙 (m ⊗ c) ▷ c' := by
  subst h; simp

/-- The unit law on the left. -/
theorem lineator₅ {t : 𝟙_ A ⟶ 𝟙_ A} (h : t = 𝟙 _) :
    t ▷ m ≫ (λ_ m).hom = 𝟙 (𝟙_ A ⊗ m) ≫ (λ_ m).hom := by
  subst h; simp

/-- Its inverse form. -/
theorem lineator₆ {t : 𝟙_ A ⟶ 𝟙_ A} (h : t = 𝟙 _) :
    (λ_ m).inv ≫ t ▷ m = (λ_ m).inv ≫ 𝟙 (𝟙_ A ⊗ m) := by
  subst h; simp

/-- The unit law on the right. -/
theorem lineator₇ {t : 𝟙_ A ⟶ 𝟙_ A} (h : t = 𝟙 _) :
    m ◁ t ≫ (ρ_ m).hom = 𝟙 (m ⊗ 𝟙_ A) ≫ (ρ_ m).hom := by
  subst h; simp

/-- Its inverse form. -/
theorem lineator₈ {t : 𝟙_ A ⟶ 𝟙_ A} (h : t = 𝟙 _) :
    (ρ_ m).inv ≫ m ◁ t = (ρ_ m).inv ≫ 𝟙 (m ⊗ 𝟙_ A) := by
  subst h; simp

end Unit

variable {k : Type u} [Field k] (C : FinTensorCat.{u, u, u + 1} k) [IsFusion k C.carrier]
  (G : Type u) [Group G] [Subsingleton G]

/-- All objects in degree one. -/
def trivialDegrees : Grading G C.carrier where
  component := GradedFamily.trivialFamily G C.carrier
  tensor_mem := GradedFamily.trivialFamily_tensor_mem
  eq_zero_of_ne := GradedFamily.trivialFamily_eq_zero_of_ne
  unit_mem := GradedFamily.trivialFamily_unit_mem
  exists_decomposition := GradedFamily.trivialFamily_exists_decomposition
  biproduct_mem := GradedFamily.trivialFamily_biproduct_mem
  isClosedUnderIsomorphisms :=
    GradedFamily.isClosedUnderIsomorphisms _ GradedFamily.trivialFamily_biproduct_mem
  isClosedUnderKernels :=
    GradedFamily.isClosedUnderKernels _ GradedFamily.trivialFamily_biproduct_mem
      GradedFamily.trivialFamily_eq_zero_of_ne GradedFamily.trivialFamily_exists_decomposition
  isClosedUnderCokernels :=
    GradedFamily.isClosedUnderCokernels _ GradedFamily.trivialFamily_biproduct_mem
      GradedFamily.trivialFamily_eq_zero_of_ne GradedFamily.trivialFamily_exists_decomposition
  monoidalPreadditive := inferInstance

omit [IsFusion k C.carrier] in
/-- Every object has every degree, the group being trivial. -/
theorem mem_trivialDegrees (g : G) (X : C.carrier) : (trivialDegrees C G).component g X :=
  Or.inl (Subsingleton.elim g 1)

/-- `C` as an extension of itself by the trivial group. -/
def selfExtension : GradedExtension C G :=
  letI := SubcategoryLift.monoidal ((trivialDegrees C G).component 1) (𝟭 C.carrier)
    (mem_trivialDegrees C G 1)
  haveI := SubcategoryLift.additive ((trivialDegrees C G).component 1) (𝟭 C.carrier)
    (mem_trivialDegrees C G 1)
  haveI := SubcategoryLift.linear (k := k) ((trivialDegrees C G).component 1) (𝟭 C.carrier)
    (mem_trivialDegrees C G 1)
  haveI : (((trivialDegrees C G).component 1).lift (𝟭 C.carrier)
      (mem_trivialDegrees C G 1)).EssSurj :=
    ⟨fun Y => ⟨Y.obj, ⟨((trivialDegrees C G).component 1).isoMk (Iso.refl _)⟩⟩⟩
  haveI : (((trivialDegrees C G).component 1).lift (𝟭 C.carrier)
      (mem_trivialDegrees C G 1)).IsEquivalence := { }
  { total := C
    isFusion := inferInstance
    grading := trivialDegrees C G
    isFaithful := fun g => ⟨𝟙_ C.carrier, mem_trivialDegrees C G g _,
      id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := k) (C := C.carrier)) ∘
        fun h => h.eq_of_src _ _⟩
    ι := ((trivialDegrees C G).component 1).lift (𝟭 C.carrier) (mem_trivialDegrees C G 1)
    ι_isTensorFunctor := IsTensorFunctor.of_isEquivalence _
    ι_isEquivalence := inferInstance }

/-- The inclusion has identity tensorators. -/
theorem μ_incl (c c' : C.carrier) :
    μ (selfExtension C G).incl c c' = 𝟙 (show C.carrier from c ⊗ c') := by
  exact Category.comp_id _

/-- The inverse tensorators are identities. -/
theorem δ_incl (c c' : C.carrier) :
    δ (selfExtension C G).incl c c' = 𝟙 (show C.carrier from c ⊗ c') := by
  exact Category.comp_id _

/-- The unit comparison is the identity. -/
theorem ε_incl : ε (selfExtension C G).incl = 𝟙 (𝟙_ C.carrier) := by
  exact Category.comp_id _

/-- Its inverse is the identity. -/
theorem η_incl : η (selfExtension C G).incl = 𝟙 (𝟙_ C.carrier) := by
  exact Category.comp_id _

/-- The identity of `C`, from the regular bimodule category to the extension. -/
def selfIncl : FinBimodCat.regular C ⟶ (selfExtension C G).toBimod where
  toFunctor := 𝟭 C.carrier
  leftLinear :=
    { μₗ := fun c m => 𝟙 (show C.carrier from c ⊗ m)
      δₗ := fun c m => 𝟙 (show C.carrier from c ⊗ m)
      μₗ_naturality_left := fun {_ _} _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μₗ_naturality_right := fun _ {_ _} _ => (Category.comp_id _).trans (Category.id_comp _).symm
      δₗ_naturality_left := fun {_ _} _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      δₗ_naturality_right := fun _ {_ _} _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μₗ_associativity := fun c c' (m : C.carrier) => lineator₁ (A := C.carrier) (δ_incl C G c c')
      μₗ_unitality := fun (m : C.carrier) => lineator₅ (A := C.carrier) (η_incl C G)
      δₗ_associativity := fun c c' (m : C.carrier) => lineator₂ (A := C.carrier) (δ_incl C G c c')
      δₗ_unitality_inv := fun (m : C.carrier) => lineator₆ (A := C.carrier) (ε_incl C G)
      μₗ_comp_δₗ := fun _ _ => Category.id_comp _
      δₗ_comp_μₗ := fun _ _ => Category.id_comp _ }
  rightLinear :=
    { μᵣ := fun m c => 𝟙 (show C.carrier from m ⊗ c)
      δᵣ := fun m c => 𝟙 (show C.carrier from m ⊗ c)
      μᵣ_naturality_left := fun {_ _} _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μᵣ_naturality_right := fun _ {_ _} _ => (Category.comp_id _).trans (Category.id_comp _).symm
      δᵣ_naturality_left := fun {_ _} _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      δᵣ_naturality_right := fun _ {_ _} _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μᵣ_associativity := fun (m : C.carrier) c c' => lineator₃ (A := C.carrier) (δ_incl C G c c')
      μᵣ_unitality := fun (m : C.carrier) => lineator₇ (A := C.carrier) (η_incl C G)
      δᵣ_associativity := fun (m : C.carrier) c c' => lineator₄ (A := C.carrier) (δ_incl C G c c')
      δᵣ_unitality_inv := fun (m : C.carrier) => lineator₈ (A := C.carrier) (ε_incl C G)
      μᵣ_comp_δᵣ := fun _ _ => Category.id_comp _
      δᵣ_comp_μᵣ := fun _ _ => Category.id_comp _ }
  isRightExactLinear := isRightExactLinear_id
  middle c (m : C.carrier) d := by
    change (α_ c m d).hom ≫ 𝟙 (c ⊗ m ⊗ d) ≫ c ◁ 𝟙 (m ⊗ d) =
      𝟙 ((c ⊗ m) ⊗ d) ≫ 𝟙 (c ⊗ m) ▷ d ≫ (α_ c m d).hom
    simp

/-- The trivial lift. -/
abbrev trivialLift :
    MonoidalFunctor (Discrete G) (EquivClassCat.invertible C).FullSubcategory :=
  MonoidalFunctor.trivial _ _

/-- **An example**: `C` realises the trivial lift. -/
def trivialRealisation :
    GradedExtension.Realisation (brauerPicardPresentation C) (trivialLift C G)
      (selfExtension C G) where
  comp _ := selfIncl C G
  comp_full _ := inferInstanceAs (𝟭 C.carrier).Full
  comp_faithful _ := inferInstanceAs (𝟭 C.carrier).Faithful
  comp_essImage g x := iff_of_true (mem_trivialDegrees C G g x) ⟨x, ⟨Iso.refl _⟩⟩
  exists_tensor g h := by
    obtain ⟨e, he₁, he₂, he₃, he₄⟩ :=
      EquivClassCat.isInduced_rep_leftUnitor (C := C) ⟨FinBimodCat.regular C⟩
    refine ⟨e, ?_, ?_, ?_, ?_⟩
    · intro m m' n n' f f'
      exact (he₁ f f').trans
        (congrArg _ (MonoidalCategory.tensorHom_def (C := C.carrier) f f').symm)
    · intro m β n
      exact he₂ m β n
    · intro a m n
      exact (congrArg (fun t => _ ≫ t ≫ _) (Category.comp_id _)).trans (he₃ a m n)
    · intro m n d
      exact (congrArg (fun t => _ ≫ t ≫ _) (Category.comp_id _)).trans (he₄ m n d)


/-- The trivial lift has a realisation. -/
theorem exists_realisedExtension :
    Nonempty (RealisedExtension (brauerPicardPresentation C) (trivialLift C G)) :=
  ⟨⟨selfExtension C G, trivialRealisation C G⟩⟩

section Consequences

variable {C} {G} {P : Type*} [Category P] [MonoidalCategory P]

omit [IsFusion k C.carrier] [Subsingleton G]

/-- The functor of degree `g` has values of degree `g`. -/
theorem component_comp {S : BrauerPicardPresentation k C P} {T : MonoidalFunctor (Discrete G) P}
    {E : GradedExtension C G} (R : E.Realisation S T) (g : G)
    (m : ((brauerPicardClass k C).toBimod (S.obj (T.obj ⟨g⟩))).carrier) :
    E.grading.component g ((R.comp g).toFunctor.obj m) :=
  (R.comp_essImage g _).2 ⟨m, ⟨Iso.refl _⟩⟩

/-- Every object of degree `g` comes from `T g`. -/
theorem exists_comp_iso {S : BrauerPicardPresentation k C P} {T : MonoidalFunctor (Discrete G) P}
    {E : GradedExtension C G} (R : E.Realisation S T) (g : G) (x : E.total.carrier)
    (hx : E.grading.component g x) : ∃ m, Nonempty ((R.comp g).toFunctor.obj m ≅ x) :=
  (R.comp_essImage g x).1 hx

/-- Over the trivial lift the functor of degree one sends the unit to the unit. -/
theorem comp_one_unit
    (R : RealisedExtension (brauerPicardPresentation C) (trivialLift C G)) :
    Nonempty ((show R.extension.total.carrier from
        (R.realisation.comp 1).toFunctor.obj (𝟙_ C.carrier)) ≅ 𝟙_ R.extension.total.carrier) := by
  let D := R.extension.total.carrier
  obtain ⟨m₀, ⟨p⟩⟩ := exists_comp_iso R.realisation 1 (𝟙_ D) R.extension.grading.unit_mem
  obtain ⟨e, -⟩ := R.realisation.exists_tensor 1 1
  obtain ⟨l, -⟩ := EquivClassCat.isInduced_rep_leftUnitor (C := C) ⟨FinBimodCat.regular C⟩
  let F : C.carrier ⥤ D := (R.realisation.comp 1).toFunctor
  let m : C.carrier := m₀
  let F' : C.carrier ⥤ D := (R.realisation.comp (1 * 1)).toFunctor
  have w : F'.obj m ≅ F.obj m := eqToIso (congrArg
    (fun g => ((R.realisation.comp g).toFunctor.obj m₀ : R.extension.toBimod.carrier)) (mul_one 1))
  let a : F.obj m ⊗ F.obj (𝟙_ C.carrier) ≅ F.obj m :=
    (e m (𝟙_ C.carrier)).symm ≪≫ F'.mapIso (l m (𝟙_ C.carrier) ≪≫ (ρ_ m :)) ≪≫ w
  let p' : F.obj m ≅ 𝟙_ D := p
  exact ⟨((λ_ (F.obj (𝟙_ C.carrier))).symm ≪≫
    (whiskerRightIso p' (F.obj (𝟙_ C.carrier))).symm ≪≫ a ≪≫ p' :)⟩

/-- A realised extension is equivalent to itself. -/
def twistEquivRefl {S : BrauerPicardPresentation k C P} {T : MonoidalFunctor (Discrete G) P}
    (R : RealisedExtension S T) : RealisedExtension.TwistEquiv (fun _ _ _ => 1) R R where
  functor := 𝟭 _
  isRightExactLinear := isRightExactLinear_id
  isEquivalence := inferInstance
  map_component _ _ h := h
  tensorIso _ _ := Iso.refl _
  tensorIso_naturality _ _ := by simp
  tensorIso_assoc _ _ _ := by simp
  exists_unitIso := ⟨Iso.refl _, fun x => by
    constructor <;> simp⟩
  inclIso := R.extension.incl.rightUnitor
  inclIso_tensor c c' := by simp
  isNormalised := ⟨fun _ _ _ _ => by simp, fun _ _ => rfl⟩
  exists_compIso g := ⟨(R.realisation.comp g).toFunctor.rightUnitor,
    fun _ _ => (Category.id_comp _).trans (((congrArg (_ ≫ ·) ((Category.id_comp _).trans
      (MonoidalCategory.id_tensorHom_id (C := R.extension.total.carrier) _ _))).trans
        (Category.comp_id _)).symm),
    fun _ _ => (Category.id_comp _).trans (((congrArg (_ ≫ ·) ((Category.id_comp _).trans
      (MonoidalCategory.id_tensorHom_id (C := R.extension.total.carrier) _ _))).trans
        (Category.comp_id _)).symm)⟩

/-- Equivalence is reflexive. -/
theorem isEquivalent_refl {S : BrauerPicardPresentation k C P}
    {T : MonoidalFunctor (Discrete G) P} (R : RealisedExtension S T) : R.IsEquivalent R :=
  ⟨twistEquivRefl R⟩

/-- Equivalent realised extensions have the same class. -/
theorem mk_eq_mk {S : BrauerPicardPresentation k C P} {T : MonoidalFunctor (Discrete G) P}
    {R R' : RealisedExtension S T} (h : R.IsEquivalent R') :
    RealisationClass.mk R = RealisationClass.mk R' :=
  Quot.sound h

/-- Equivalent realised extensions are twists of each other by zero. -/
theorem isTwist_zero {S : BrauerPicardPresentation k C P} {T : MonoidalFunctor (Discrete G) P}
    {R R' : RealisedExtension S T} (h : R.IsEquivalent R') : RealisedExtension.IsTwist 0 R R' := by
  obtain ⟨t⟩ := h
  have h0 : ∀ v : Fin 3 → G, groupCohomology.iCocycles (unitsModule k G) 3 0 v = 0 :=
    fun v => by rw [map_zero]; rfl
  refine ⟨0, map_zero _, fun g h => ⟨h0 _, h0 _, h0 _⟩, ⟨?_⟩⟩
  simp only [h0]
  exact t

/-- Multiplication transported from the unit is associative, and scaling it keeps this so, so
its associativity cannot be rescaled. -/
theorem eq_one_of_scaled_assoc {D : Type*} [Category D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] {K : D} (u : K ≅ 𝟙_ D)
    (h1 : 𝟙 (𝟙_ D) ≠ 0) {a w : k} (J : K ⊗ K ⟶ K) [IsIso J]
    (hJ : J = a • ((u.hom ⊗ₘ u.hom) ≫ (λ_ (𝟙_ D)).hom ≫ u.inv))
    (h : w • (J ▷ K ≫ J) = (α_ K K K).hom ≫ K ◁ J ≫ J) : w = 1 := by
  let B : K ⊗ K ⟶ K := (u.hom ⊗ₘ u.hom) ≫ (λ_ (𝟙_ D)).hom ≫ u.inv
  have hl : B ▷ K ≫ B =
      ((u.hom ⊗ₘ u.hom) ⊗ₘ u.hom) ≫ (λ_ (𝟙_ D)).hom ▷ 𝟙_ D ≫ (λ_ (𝟙_ D)).hom ≫ u.inv := by
    simp only [B, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  have hr : K ◁ B ≫ B =
      (u.hom ⊗ₘ (u.hom ⊗ₘ u.hom)) ≫ 𝟙_ D ◁ (λ_ (𝟙_ D)).hom ≫ (λ_ (𝟙_ D)).hom ≫ u.inv := by
    simp only [B, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  have hB : (α_ K K K).hom ≫ K ◁ B ≫ B = B ▷ K ≫ B := by
    rw [hl, hr, ← associator_naturality_assoc]
    monoidal
  have : IsIso B := by
    change IsIso ((u ⊗ᵢ u).hom ≫ (λ_ (𝟙_ D)).hom ≫ u.inv)
    infer_instance
  have ha : a ≠ 0 := fun ha => h1 (by
    have hJ0 : J = 0 := by rw [hJ, ha, zero_smul]
    have hK : 𝟙 K = 0 :=
      (IsIso.inv_hom_id J).symm.trans ((congrArg (inv J ≫ ·) hJ0).trans Limits.comp_zero)
    rw [← u.inv_hom_id, ← Category.id_comp u.hom, hK, Limits.zero_comp, Limits.comp_zero])
  subst hJ
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, smul_smul] at h
  change (w * (a * a)) • (B ▷ K ≫ B) = (a * a) • ((α_ K K K).hom ≫ K ◁ B ≫ B) at h
  rw [hB] at h
  have hne : B ▷ K ≫ B ≠ 0 := fun h0 => h1 (by
    have hK : 𝟙 K = 0 :=
      (IsIso.inv_hom_id (B ▷ K ≫ B)).symm.trans
        ((congrArg (inv (B ▷ K ≫ B) ≫ ·) h0).trans Limits.comp_zero)
    rw [← u.inv_hom_id, ← Category.id_comp u.hom, hK, Limits.zero_comp, Limits.comp_zero])
  exact (mul_eq_right₀ (mul_ne_zero ha ha)).1 (smul_left_injective k hne h)

/-- A twist rescales the associativity of objects of degree one by one only. -/
theorem twistEquiv_degree_one {S : BrauerPicardPresentation k C P}
    {T : MonoidalFunctor (Discrete G) P} {R R' : RealisedExtension S T} {ω : G → G → G → kˣ}
    (t : RealisedExtension.TwistEquiv ω R R') : ω 1 1 1 = 1 := by
  let D := R.extension.total.carrier
  let D' := R'.extension.total.carrier
  let F : D ⥤ D' := t.functor
  have := t.isRightExactLinear.1
  have := t.isRightExactLinear.2.1
  have := R'.extension.isFusion
  obtain ⟨u₀, -⟩ := t.exists_unitIso
  let u := u₀.symm
  let K : D' := F.obj (𝟙_ D)
  let J : K ⊗ K ⟶ K := (t.tensorIso (𝟙_ D) (𝟙_ D)).hom ≫ F.map (λ_ (𝟙_ D)).hom
  have hJ : (ω 1 1 1 : k) • (J ▷ K ≫ J) = (α_ K K K).hom ≫ K ◁ J ≫ J := by
    have h := congrArg (fun f => f ≫ F.map (𝟙_ D ◁ (λ_ (𝟙_ D)).hom ≫ (λ_ (𝟙_ D)).hom))
      (t.tensorIso_assoc (g := 1) (h := 1) (l := 1) R.extension.grading.unit_mem
        R.extension.grading.unit_mem R.extension.grading.unit_mem)
    have n₁ := t.tensorIso_naturality (λ_ (𝟙_ D)).hom (𝟙 (𝟙_ D))
    have n₂ := t.tensorIso_naturality (𝟙 (𝟙_ D)) (λ_ (𝟙_ D)).hom
    simp only [CategoryTheory.Functor.map_id, tensorHom_id, id_tensorHom] at n₁ n₂
    have ht : (α_ (𝟙_ D) (𝟙_ D) (𝟙_ D)).hom ≫ 𝟙_ D ◁ (λ_ (𝟙_ D)).hom ≫ (λ_ (𝟙_ D)).hom =
        (λ_ (𝟙_ D)).hom ▷ 𝟙_ D ≫ (λ_ (𝟙_ D)).hom := by monoidal
    simp only [Category.assoc] at h
    rw [Functor.map_smul, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul,
      ← Functor.map_comp, ht, Functor.map_comp, ← reassoc_of% n₁,
      Functor.map_comp, ← reassoc_of% n₂] at h
    simpa [J, K, F] using h
  let J₀ : 𝟙_ D' ⟶ 𝟙_ D' := (λ_ (𝟙_ D')).inv ≫ (u.inv ⊗ₘ u.inv) ≫ J ≫ u.hom
  obtain ⟨a, ha⟩ := (IsFusion.unit_end (k := k) (C := D')).2 (End.of J₀)
  have hJ₀ : J = (a : k) • ((u.hom ⊗ₘ u.hom) ≫ (λ_ (𝟙_ D')).hom ≫ u.inv) := by
    have e : J₀ = a • 𝟙 _ := ha.symm.trans (Algebra.algebraMap_eq_smul_one a)
    have h' := congrArg (fun f => (u.hom ⊗ₘ u.hom) ≫ (λ_ (𝟙_ D')).hom ≫ f ≫ u.inv) e
    simpa [J₀, K, tensorHom_comp_tensorHom_assoc] using h'
  exact Units.ext (eq_one_of_scaled_assoc u
    (id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := k) (C := D'))) J hJ₀ hJ)

end Consequences

/-- The cocycle of a twisted equivalence is one as soon as one of its arguments is one, so that
it leaves the tensor functor from `C` alone. -/
theorem twistEquiv_map_one {k : Type u} [Field k] {C : FinTensorCat.{u, u, u + 1} k} {G : Type u}
    [Group G] {P : Type*} [Category P] [MonoidalCategory P] {S : BrauerPicardPresentation k C P}
    {T : MonoidalFunctor (Discrete G) P} {R R' : RealisedExtension S T} {ω : G → G → G → kˣ}
    (t : RealisedExtension.TwistEquiv ω R R') (g h : G) :
    ω 1 g h = 1 ∧ ω g 1 h = 1 ∧ ω g h 1 = 1 := by
  obtain ⟨hc, hm⟩ := t.isNormalised
  have h₁ := hc 1 1 g h
  have h₂ := hc g h 1 1
  simp only [one_mul, mul_one, hm] at h₁ h₂
  exact ⟨by simpa [hm] using h₁, hm g h, by simpa [hm] using h₂⟩

/-- The rational vector spaces graded by the group of order three realise the trivial lift. -/
theorem vec3_example :
    Nonempty (RealisedExtension
      (brauerPicardPresentation (FinTensorCat.vecG ℚ
        (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 3)) ℚˣ)))
      (trivialLift (FinTensorCat.vecG ℚ
        (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 3)) ℚˣ)) PUnit.{1})) :=
  haveI : IsFusion ℚ (FinTensorCat.vecG ℚ
      (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 3)) ℚˣ)).carrier := VecG.isFusion
  exists_realisedExtension _ _

/-- The zero category has no extensions, so no classes. -/
theorem isEmpty_class_zero :
    IsEmpty (RealisationClass
      (brauerPicardPresentation (FinTensorCat.zero ℚ : FinTensorCat.{0, 0, 1} ℚ))
      (trivialLift (FinTensorCat.zero ℚ : FinTensorCat.{0, 0, 1} ℚ) PUnit.{1})) := by
  refine ⟨fun q => Quot.inductionOn q fun R => ?_⟩
  obtain ⟨hadd, -⟩ := R.extension.incl_isRightExactLinear
  have := R.extension.isFusion
  let D := R.extension.total.carrier
  have hz : IsZero (R.extension.incl.obj (𝟙_ _)) :=
    Functor.map_isZero R.extension.incl (FinTensorCat.isZero_zero _ _)
  exact id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := ℚ) (C := D))
    ((IsZero.iff_id_eq_zero _).1 (hz.of_iso (Functor.Monoidal.εIso R.extension.incl)))

open GradedExtensionSanity in
/-- The non-split extension `Vec(ℤ/4)` of `Vec(ℤ/2)` by a group with two elements realises some
lift. -/
theorem quarter_example :
    ∃ T : MonoidalFunctor (Discrete Z2) (EquivClassCat.invertible (vec Z2)).FullSubcategory,
      Nonempty (quarterExtension.Realisation (brauerPicardPresentation (vec Z2)) T) :=
  quarterExtension.exists_realisation (brauerPicardPresentation (vec Z2))

/-- A realisation turns the tensorator of the lift into the tensor product: the product of the
images of `m` and `n` is the image of the value of the tensorator at `m ⊠ n`. -/
theorem comp_tensor {k : Type u} [Field k] {C : FinTensorCat.{u, u, u + 1} k} {G : Type u}
    [Group G] {P : Type*} [Category P] [MonoidalCategory P] {S : BrauerPicardPresentation k C P}
    {T : MonoidalFunctor (Discrete G) P} {E : GradedExtension C G} (R : E.Realisation S T)
    (g h : G) (m : ((brauerPicardClass k C).toBimod (S.obj (T.obj ⟨g⟩))).carrier)
    (n : ((brauerPicardClass k C).toBimod (S.obj (T.obj ⟨h⟩))).carrier) :
    letI : MonoidalCategory E.toBimod.carrier := E.total.monoidal
    Nonempty ((R.comp g).toFunctor.obj m ⊗ (R.comp h).toFunctor.obj n ≅
      (R.comp (g * h)).toFunctor.obj ((S.map (Functor.Monoidal.μIso T.toFunctor ⟨g⟩ ⟨h⟩).hom
        ).toFunctor.obj (((S.tensor (T.obj ⟨g⟩) (T.obj ⟨h⟩)).functor.functor.obj m).obj n))) := by
  obtain ⟨e, -⟩ := R.exists_tensor g h
  exact ⟨(e m n).symm⟩

open GradedExtensionSanity in
/-- **A non-example**: `Vec(ℤ/4)` does not realise the trivial lift, as no object of odd degree
squares to the unit. -/
theorem isEmpty_quarter_trivial :
    IsEmpty (quarterExtension.Realisation (brauerPicardPresentation (vec Z2))
      (MonoidalFunctor.trivial (Discrete Z2)
        (EquivClassCat.invertible (vec Z2)).FullSubcategory)) := by
  refine GradedExtension.isEmpty_realisation_trivial (g := Multiplicative.ofAdd (1 : ZMod 2))
    (by decide) fun x hx => ⟨fun e => ?_⟩
  obtain ⟨⟨i, j⟩, hij⟩ := VecG.exists_deg_eq_of_iso e PUnit.unit
  obtain ⟨l, hl⟩ := VecG.exists_deg_eq_of_iso e.symm ((i, i) : _ × _)
  have key : ∀ d : Z4, parity d.toAdd = (1 : ZMod 2) → d * d ≠ 1 := by decide
  exact key _ (hx i) hl.symm

section Twist

variable {k : Type u} [Field k] [IsAlgClosed k] {C : FinTensorCat.{u, u, u + 1} k}
  [Simple (𝟙_ C.carrier)] {G : Type u} [Group G] [Finite G] {P : Type*} [Category P]
  [MonoidalCategory P] {S : BrauerPicardPresentation k C P} {T : MonoidalFunctor (Discrete G) P}

/-- Only one class twists a realised extension into another. -/
theorem isTwist_unique {x y : groupCohomology (unitsModule k G) 3} {R R' : RealisedExtension S T}
    (hx : RealisedExtension.IsTwist x R R') (hy : RealisedExtension.IsTwist y R R') : x = y :=
  (RealisedExtension.isTwist_iff_ratioClass_eq.1 hx).symm.trans
    (RealisedExtension.isTwist_iff_ratioClass_eq.1 hy)

/-- Every class twists every realised extension into some realised extension. -/
theorem exists_isTwist (x : groupCohomology (unitsModule k G) 3) (R : RealisedExtension S T) :
    ∃ R', RealisedExtension.IsTwist x R R' := by
  have : Nonempty (RealisedExtension S T) := ⟨R⟩
  obtain ⟨A, hA⟩ := exists_addTorsor_realisationClass (S := S) (T := T)
  obtain ⟨R', h⟩ := Quot.exists_rep (A.vadd x (RealisationClass.mk R))
  exact ⟨R', (hA x R R').1 h.symm⟩

/-- The twist of a realised extension by a class that is not zero is not equivalent to it. -/
theorem not_isEquivalent_of_isTwist {x : groupCohomology (unitsModule k G) 3} (hx : x ≠ 0)
    {R R' : RealisedExtension S T} (h : RealisedExtension.IsTwist x R R') :
    ¬ R.IsEquivalent R' := fun he =>
  hx ((RealisedExtension.isTwist_iff_ratioClass_eq.1 h).symm.trans
    (RealisedExtension.ratioClass_eq_zero_iff.2 he))

/-- Equivalence is symmetric: it is no one-sided compatibility. -/
theorem isEquivalent_symm {R R' : RealisedExtension S T} (h : R.IsEquivalent R') :
    R'.IsEquivalent R :=
  RealisedExtension.ratioClass_eq_zero_iff.1 (by
    have e := RealisedExtension.ratioClass_add (R := R) (R' := R') (R'' := R)
    rwa [RealisedExtension.ratioClass_eq_zero_iff.2 h, zero_add,
      RealisedExtension.ratioClass_self] at e)

/-- Equivalence is transitive. -/
theorem isEquivalent_trans {R R' R'' : RealisedExtension S T} (h : R.IsEquivalent R')
    (h' : R'.IsEquivalent R'') : R.IsEquivalent R'' :=
  RealisedExtension.ratioClass_eq_zero_iff.1 (by
    rw [← RealisedExtension.ratioClass_add (R' := R'),
      RealisedExtension.ratioClass_eq_zero_iff.2 h, RealisedExtension.ratioClass_eq_zero_iff.2 h',
      add_zero])

/-- Equivalence is an equivalence relation, so a class of realised extensions is no larger: two
realised extensions have the same class exactly when they are equivalent. -/
theorem isEquivalent_equivalence :
    Equivalence (RealisedExtension.IsEquivalent (S := S) (T := T)) ∧
      ∀ R R' : RealisedExtension S T,
        RealisationClass.mk R = RealisationClass.mk R' ↔ R.IsEquivalent R' := by
  have he : Equivalence (RealisedExtension.IsEquivalent (S := S) (T := T)) :=
    ⟨fun R => isEquivalent_refl R, isEquivalent_symm, isEquivalent_trans⟩
  exact ⟨he, fun R R' =>
    ⟨fun h => (he.eqvGen_iff).1 (Quot.eqvGen_exact h), fun h => mk_eq_mk h⟩⟩

/-- A twist by the class of a cocycle composed with a twist by that of another is a twist by the
sum of the two classes. -/
theorem isTwist_trans {x y : groupCohomology (unitsModule k G) 3}
    {R R' R'' : RealisedExtension S T} (h : RealisedExtension.IsTwist x R R')
    (h' : RealisedExtension.IsTwist y R' R'') : RealisedExtension.IsTwist (x + y) R R'' :=
  RealisedExtension.isTwist_iff_ratioClass_eq.2 (by
    rw [← RealisedExtension.ratioClass_add (R := R) (R' := R') (R'' := R''),
      RealisedExtension.isTwist_iff_ratioClass_eq.1 h,
      RealisedExtension.isTwist_iff_ratioClass_eq.1 h'])

/-- A twist leads to the same class exactly when the twisting class is zero: the classes of
realised extensions keep twists by different classes apart. -/
theorem mk_eq_iff_twist_eq_zero {x : groupCohomology (unitsModule k G) 3}
    {R R' : RealisedExtension S T} (h : RealisedExtension.IsTwist x R R') :
    RealisationClass.mk R = RealisationClass.mk R' ↔ x = 0 := by
  have : Nonempty (RealisedExtension S T) := ⟨R⟩
  obtain ⟨A, hA⟩ := exists_addTorsor_realisationClass (S := S) (T := T)
  constructor
  · exact fun e => isTwist_unique h ((hA 0 R R').1 ((zero_vadd _ _).trans e))
  · rintro rfl
    exact (zero_vadd _ _).symm.trans ((hA 0 R R').2 h)

omit [IsAlgClosed k] [Simple (𝟙_ C.carrier)] [Finite G] in
/-- A twisted equivalence with the normalised cocycle `ω` twists by the class of `ω`, not by its
negative. -/
theorem isTwist_of_twistEquiv {ω : G → G → G → kˣ} (hω : IsUnitalCocycle ω)
    {R R' : RealisedExtension S T} (t : RealisedExtension.TwistEquiv ω R R') :
    RealisedExtension.IsTwist
      (groupCohomology.π (unitsModule k G) 3 (mkCocycle₃ ω hω.isCocycle)) R R' := by
  have e : ∀ a b c : G, groupCohomology.iCocycles (unitsModule k G) 3
      (mkCocycle₃ ω hω.isCocycle) ![a, b, c] = Additive.ofMul (ω a b c) := fun a b c =>
    iCocycles_mkCocycle₃ hω.isCocycle ![a, b, c]
  have eω : (fun a b c : G => Additive.toMul (α := kˣ) (groupCohomology.iCocycles
      (unitsModule k G) 3 (mkCocycle₃ ω hω.isCocycle) ![a, b, c])) = ω :=
    funext fun a => funext fun b => funext fun c => congrArg Additive.toMul (e a b c)
  refine ⟨mkCocycle₃ ω hω.isCocycle, rfl, fun g h => ?_, ⟨eω.symm ▸ t⟩⟩
  exact ⟨(e 1 g h).trans (congrArg Additive.ofMul (hω.map_one_left g h)),
    (e g 1 h).trans (congrArg Additive.ofMul (hω.map_one_mid g h)),
    (e g h 1).trans (congrArg Additive.ofMul (hω.map_one_right g h))⟩

omit [IsAlgClosed k] [Simple (𝟙_ C.carrier)] [Finite G] in
/-- For every normalised cocycle some realised extension is `R` with the associativity constraint
multiplied by it, and it is the twist of `R` by the class of the cocycle. -/
theorem exists_twistEquiv_isTwist [DecidableEq G] (ω : G → G → G → kˣ) (hω : IsUnitalCocycle ω)
    (R : RealisedExtension S T) :
    ∃ R', Nonempty (RealisedExtension.TwistEquiv ω R R') ∧
      RealisedExtension.IsTwist
        (groupCohomology.π (unitsModule k G) 3 (mkCocycle₃ ω hω.isCocycle)) R R' :=
  ⟨R.twist hω, ⟨R.twistEquiv hω⟩, isTwist_of_twistEquiv hω (R.twistEquiv hω)⟩

omit [IsAlgClosed k] [Simple (𝟙_ C.carrier)] [Finite G] in
/-- The orientation of the twist: a realised extension is carried by an equivalence twisted by
`ω` itself, not by its inverse, to one whose associativity constraint on objects of degrees `a`,
`b`, `c` is `ω (a, b, c)` times that of `R`. -/
theorem exists_twistEquiv_associator [DecidableEq G] (ω : G → G → G → kˣ) (hω : IsUnitalCocycle ω)
    (R : RealisedExtension S T) :
    ∃ R' : RealisedExtension S T, R'.extension = R.extension.twist hω ∧
      Nonempty (RealisedExtension.TwistEquiv ω R R') ∧
        ∀ {a b c : G} {x y z : R.extension.total.carrier}, R.extension.grading.component a x →
          R.extension.grading.component b y → R.extension.grading.component c z →
            (R.extension.grading.twistAssociator ω x y z).hom =
              (ω a b c : k) • (α_ x y z).hom :=
  ⟨R.twist hω, rfl, ⟨R.twistEquiv hω⟩,
    fun hx hy hz => R.extension.twist_associator_hom_of_mem hx hy hz⟩

end Twist

/-- A twist by a class that is not zero: over the lift of `Vec(ℤ/2)` as an extension of the
vector spaces, the sign cocycle leads to an inequivalent realised extension. -/
theorem sign_twist_example :
    ∃ (T : MonoidalFunctor (Discrete SignTwistExample.Z2)
        (EquivClassCat.invertible SignTwistExample.base).FullSubcategory)
      (x : groupCohomology (unitsModule ℂ SignTwistExample.Z2) 3)
      (R R' : RealisedExtension (brauerPicardPresentation SignTwistExample.base) T),
      x ≠ 0 ∧ RealisedExtension.IsTwist x R R' ∧ ¬ R.IsEquivalent R' := by
  have : IsFusion ℂ SignTwistExample.base.carrier := VecG.isFusion
  have := IsFusion.simple_unit ℂ SignTwistExample.base.carrier
  obtain ⟨T, ⟨R⟩⟩ := SignTwistExample.extension.exists_realisation
    (brauerPicardPresentation SignTwistExample.base)
  obtain ⟨R', -, h⟩ := exists_twistEquiv_isTwist SignTwistExample.sign
    SignTwistExample.isUnitalCocycle_sign (⟨SignTwistExample.extension, R⟩ :
      RealisedExtension (brauerPicardPresentation SignTwistExample.base) T)
  exact ⟨T, _, _, R', SignTwistExample.sign_class_ne_zero, h,
    not_isEquivalent_of_isTwist SignTwistExample.sign_class_ne_zero h⟩

/-- Some realised extension has a twist that is not equivalent to it: the associativity constraint
matters. -/
theorem twist_can_be_inequivalent :
    ∃ (k : Type) (_ : Field k) (C : FinTensorCat.{0, 0, 1} k) (G : Type) (_ : Group G)
      (P : Type 2) (_ : Category.{2} P) (_ : MonoidalCategory P)
      (S : BrauerPicardPresentation k C P) (T : MonoidalFunctor (Discrete G) P)
      (x : groupCohomology (unitsModule k G) 3) (R R' : RealisedExtension S T),
      RealisedExtension.IsTwist x R R' ∧ ¬ R.IsEquivalent R' :=
  have ⟨T, x, R, R', _, h⟩ := sign_twist_example
  ⟨ℂ, inferInstance, SignTwistExample.base, SignTwistExample.Z2, inferInstance,
    (EquivClassCat.invertible SignTwistExample.base).FullSubcategory, inferInstance,
    inferInstance, brauerPicardPresentation SignTwistExample.base, T, x, R, R', h⟩

/-- The class of a twist is no free choice: some realised extension is the twist of another by one
class and not by a second one. -/
theorem exists_isTwist_not_isTwist :
    ∃ (k : Type) (_ : Field k) (C : FinTensorCat.{0, 0, 1} k) (G : Type) (_ : Group G)
      (P : Type 2) (_ : Category.{2} P) (_ : MonoidalCategory P)
      (S : BrauerPicardPresentation k C P) (T : MonoidalFunctor (Discrete G) P)
      (x y : groupCohomology (unitsModule k G) 3) (R R' : RealisedExtension S T),
      RealisedExtension.IsTwist x R R' ∧ ¬ RealisedExtension.IsTwist y R R' :=
  have ⟨T, x, R, R', hx, h, _⟩ := sign_twist_example
  have : IsFusion ℂ SignTwistExample.base.carrier := VecG.isFusion
  have := IsFusion.simple_unit ℂ SignTwistExample.base.carrier
  ⟨ℂ, inferInstance, SignTwistExample.base, SignTwistExample.Z2, inferInstance,
    (EquivClassCat.invertible SignTwistExample.base).FullSubcategory, inferInstance,
    inferInstance, brauerPicardPresentation SignTwistExample.base, T, x, 0, R, R', h,
    fun h' => hx (isTwist_unique h h')⟩

/-- The sign of a twist: over the vector spaces, multiplying the associativity of those graded by
the group of order three by the cocycle of the carry is no twist by the negative of its class. -/
theorem exists_twistEquiv_not_isTwist_neg :
    ∃ (k : Type) (_ : Field k) (C : FinTensorCat.{0, 0, 1} k) (G : Type) (_ : Group G)
      (P : Type 2) (_ : Category.{2} P) (_ : MonoidalCategory P)
      (S : BrauerPicardPresentation k C P) (T : MonoidalFunctor (Discrete G) P)
      (ω : G → G → G → kˣ) (z : groupCohomology.cocycles (unitsModule k G) 3)
      (R R' : RealisedExtension S T),
      (∀ a b c : G, groupCohomology.iCocycles (unitsModule k G) 3 z ![a, b, c] =
        Additive.ofMul (ω a b c)) ∧
      Nonempty (RealisedExtension.TwistEquiv ω R R') ∧
        ¬ RealisedExtension.IsTwist (-groupCohomology.π (unitsModule k G) 3 z) R R' := by
  have : IsFusion ℂ SignTwistExample.base.carrier := VecG.isFusion
  have := IsFusion.simple_unit ℂ SignTwistExample.base.carrier
  have hω := CubeTwistExample.isUnitalCocycle_cube
  obtain ⟨T, ⟨R₀⟩⟩ := (SignTwistExample.gradedBy CubeTwistExample.Z3).exists_realisation
    (brauerPicardPresentation SignTwistExample.base)
  let R : RealisedExtension (brauerPicardPresentation SignTwistExample.base) T := ⟨_, R₀⟩
  exact ⟨ℂ, inferInstance, SignTwistExample.base, CubeTwistExample.Z3, inferInstance,
    (EquivClassCat.invertible SignTwistExample.base).FullSubcategory, inferInstance,
    inferInstance, brauerPicardPresentation SignTwistExample.base, T, CubeTwistExample.cube,
    mkCocycle₃ _ hω.isCocycle, R, R.twist hω, fun a b c => iCocycles_mkCocycle₃ _ ![a, b, c],
    ⟨R.twistEquiv hω⟩, fun h => CubeTwistExample.cube_class_ne_neg
      (isTwist_unique (isTwist_of_twistEquiv hω (R.twistEquiv hω)) h)⟩

/-- The twist of `Vec(ℤ/2)` by the class of the sign cocycle has no fibre functor: no linear
tensor functor to the vector spaces. -/
theorem sign_twist_no_fibreFunctor :
    ∃ (T : MonoidalFunctor (Discrete SignTwistExample.Z2)
        (EquivClassCat.invertible SignTwistExample.base).FullSubcategory)
      (x : groupCohomology (unitsModule ℂ SignTwistExample.Z2) 3)
      (R R' : RealisedExtension (brauerPicardPresentation SignTwistExample.base) T),
      R.extension = SignTwistExample.extension ∧ RealisedExtension.IsTwist x R R' ∧
        ∀ (F : R'.extension.total.carrier ⥤ FGModuleCat.{0} ℂ) [F.Additive] [F.Linear ℂ],
          IsEmpty F.Monoidal := by
  have : IsFusion ℂ SignTwistExample.base.carrier := VecG.isFusion
  have := IsFusion.simple_unit ℂ SignTwistExample.base.carrier
  obtain ⟨T, ⟨R⟩⟩ := SignTwistExample.extension.exists_realisation
    (brauerPicardPresentation SignTwistExample.base)
  obtain ⟨R', ⟨t⟩, h⟩ := exists_twistEquiv_isTwist SignTwistExample.sign
    SignTwistExample.isUnitalCocycle_sign (⟨SignTwistExample.extension, R⟩ :
      RealisedExtension (brauerPicardPresentation SignTwistExample.base) T)
  exact ⟨T, _, _, R', rfl, h, fun F _ _ => SignTwistExample.isEmpty_fibreFunctor R t F⟩

section Lift

attribute [local instance] BrauerPicardClasses.group

open FurtherTheory.GradedExtension EquivClassCat

variable {k : Type u} [Field k] {C : FinTensorCat.{u, u, u + 1} k} {G : Type u} [Group G]
  {P : Type*} [Category P] [MonoidalCategory P]
  {S : BrauerPicardPresentation k C P} {T : MonoidalFunctor (Discrete G) P}

/-- Every extension has a lift `T₀` such that it realises exactly the monoidal functors
isomorphic to `T₀`: a realisation says that the lift of the extension is isomorphic to `T`. -/
theorem realisation_iff_iso_lift [IsCategoricalGroup P] (E : GradedExtension C G) :
    ∃ T₀ : MonoidalFunctor (Discrete G) P, ∀ T : MonoidalFunctor (Discrete G) P,
      Nonempty (E.Realisation S T) ↔ Nonempty (T ≅ T₀) := by
  obtain ⟨T₀, ⟨R₀⟩⟩ := E.exists_realisation S
  exact ⟨T₀, fun T => ⟨fun ⟨R⟩ => nonempty_iso_of_realisation R R₀,
    fun ⟨e⟩ => nonempty_realisation_of_iso e R₀⟩⟩

/-- A realised lift induces the classifying homomorphism: `T g` is in the class of `E_g`. -/
theorem classifyingHom_of_realisation {E : GradedExtension C G} (R : E.Realisation S T) (g : G) :
    classifyingHom E g = BrauerPicardClasses.mk (S.obj (T.obj ⟨g⟩)) := by
  have : (GradedExtension.intoTotal (R.comp g)).Full := R.comp_full g
  have : (GradedExtension.intoTotal (R.comp g)).Faithful := R.comp_faithful g
  obtain ⟨L, ⟨i⟩⟩ := exists_comp_componentIncl_iso (R.comp g) (component_comp R g)
  exact Eq.symm (Quot.sound
    ⟨L, isEquivalence_of_comp_componentIncl i fun x => (R.comp_essImage g x).1⟩)

/-- Realised extensions over one lift have one classifying homomorphism. -/
theorem classifyingHom_eq_of_realisedExtension (R R' : RealisedExtension S T) :
    classifyingHom R.extension = classifyingHom R'.extension :=
  MonoidHom.ext fun g => (classifyingHom_of_realisation R.realisation g).trans
    (classifyingHom_of_realisation R'.realisation g).symm

/-- The component of degree one is in the class of `C`. -/
theorem classifyingHom_one (E : GradedExtension C G) :
    BrauerPicardClasses.mk (brauerPicardClass k C).unit = classifyingHom E 1 :=
  Quot.sound ⟨E.ιBimod, E.ι_isEquivalence⟩

open GradedExtensionSanity in
/-- The odd component of `Vec(S₃)` over `Vec(A₃)` is not in the class of `Vec(A₃)`: the
classifying homomorphism is nontrivial. -/
theorem classifyingHom_perm_ne_one : classifyingHom permExtension (-1) ≠ 1 := by
  intro h
  rw [← map_one (classifyingHom permExtension), ← classifyingHom_one] at h
  obtain ⟨e⟩ := _root_.Quotient.exact
    (congrArg Units.val (congrArg BrauerPicardClasses.toUnit h))
  let F := rep e.hom
  have hF : F.toFunctor.IsEquivalence := Class.rep_isEquivalence e.hom
  let c : (vec (alternatingGroup (Fin 3))).carrier := VecG.single ℚ 1 threeCycle
  let X : (vec S3).carrier := VecG.single ℚ 1 (Equiv.swap 0 1)
  have hX : permExtension.grading.component (-1) X := fun _ =>
    (by decide : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1)
  let x : (permExtension.component (-1)).carrier := ⟨X, hX⟩
  let A : (vec (alternatingGroup (Fin 3))).carrier := F.toFunctor.obj x
  have hc : c ⊗ A ≅ A ⊗ c := VecG.monoIso (Equiv.prodComm _ _)
    (fun i => (by decide : ∀ a b : alternatingGroup (Fin 3), b * a = a * b) (c.deg i.1) (A.deg i.2))
    fun _ => 1
  let p : F.toFunctor.obj (c ⊙ₗ x) ≅ F.toFunctor.obj (x ⊙ᵣ c) :=
    asIso (δₗ F.toFunctor c x) ≪≫ hc ≪≫ (asIso (δᵣ F.toFunctor x c)).symm
  exact toBimod_sides_differ
    ⟨(permExtension.grading.component (-1)).ι.mapIso (F.toFunctor.preimageIso p)⟩

/-- Some classifying homomorphism is nontrivial. -/
theorem exists_classifyingHom_ne_one :
    ∃ (k : Type) (_ : Field k) (C : FinTensorCat.{0, 0, 1} k) (G : Type) (_ : Group G)
      (E : GradedExtension C G) (g : G), classifyingHom E g ≠ 1 :=
  ⟨ℚ, inferInstance, _, ℤˣ, inferInstance, GradedExtensionSanity.permExtension, -1,
    classifyingHom_perm_ne_one⟩

end Lift

/-- A twist can change the class: classes remember more than the lift and more than the
extension up to an unspecified twist. -/
theorem exists_twist_mk_ne :
    ∃ (k : Type) (_ : Field k) (C : FinTensorCat.{0, 0, 1} k) (G : Type) (_ : Group G)
      (P : Type 2) (_ : Category.{2} P) (_ : MonoidalCategory P)
      (S : BrauerPicardPresentation k C P) (T : MonoidalFunctor (Discrete G) P)
      (x : groupCohomology (unitsModule k G) 3) (R R' : RealisedExtension S T),
      RealisedExtension.IsTwist x R R' ∧ RealisationClass.mk R ≠ RealisationClass.mk R' :=
  have ⟨T, x, R, R', _, h, hne⟩ := sign_twist_example
  have : IsFusion ℂ SignTwistExample.base.carrier := VecG.isFusion
  have := IsFusion.simple_unit ℂ SignTwistExample.base.carrier
  ⟨ℂ, inferInstance, SignTwistExample.base, SignTwistExample.Z2, inferInstance,
    (EquivClassCat.invertible SignTwistExample.base).FullSubcategory, inferInstance,
    inferInstance, brauerPicardPresentation SignTwistExample.base, T, x, R, R', h,
    fun e => hne ((isEquivalent_equivalence.2 R R').1 e)⟩

open FurtherTheory in
/-- One extension can realise one lift in two ways with different classes: the identification of
its lift is part of a realised extension. -/
theorem exists_mk_ne_of_extension_eq :
    ∃ (k : Type) (_ : Field k) (C : FinTensorCat.{0, 0, 1} k) (G : Type) (_ : Group G)
      (P : Type 2) (_ : Category.{2} P) (_ : MonoidalCategory P)
      (S : BrauerPicardPresentation k C P) (T : MonoidalFunctor (Discrete G) P)
      (R R' : RealisedExtension S T),
      R.extension = R'.extension ∧ RealisationClass.mk R ≠ RealisationClass.mk R' := by
  have : IsFusion ℂ QuarterTwist.base.carrier := VecG.isFusion
  have := IsFusion.simple_unit ℂ QuarterTwist.base.carrier
  obtain ⟨T, ⟨R₀⟩⟩ := QuarterTwist.extension.exists_realisation
    (brauerPicardPresentation QuarterTwist.base)
  let R : RealisedExtension (brauerPicardPresentation QuarterTwist.base) T :=
    ⟨QuarterTwist.extension, R₀⟩
  have h := SignTwistExample.isUnitalCocycle_sign
  obtain ⟨R', hR', he⟩ := GradedExtension.exists_realisedExtension_of_isEquivalent
    (R.twist h) QuarterTwist.isEquivalent_twist
  exact ⟨ℂ, inferInstance, QuarterTwist.base, SignTwistExample.Z2, inferInstance,
    (EquivClassCat.invertible QuarterTwist.base).FullSubcategory, inferInstance,
    inferInstance, brauerPicardPresentation QuarterTwist.base, T, R, R', hR'.symm, fun e =>
      not_isEquivalent_of_isTwist SignTwistExample.sign_class_ne_zero
        (isTwist_of_twistEquiv h (R.twistEquiv h))
        (isEquivalent_trans ((isEquivalent_equivalence.2 R R').1 e) (isEquivalent_symm he))⟩

end TensorCat.RealisationSanity

end
