/-
Tests for gradings of a monoidal category with duals by an abelian group.
-/
import Canon.RelativeModular.Grading
import Canon.TensorCat.Graded
import Canon.Lemmas.TensorCat.Grading
import Canon.Lemmas.TensorCat.PointedFunctor
import Canon.Lemmas.QuantumGroup.UnrolledSigma
import Canon.Lemmas.QuantumGroup.TypicalDegree
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Data.ZMod.Basic

/-!
# Tests for `RelativeModular.IsGrading`

* General properties: a non-zero object has one degree only, the unit object can only have
  degree `0`, the degree of a non-zero tensor product and of a dual are forced, the set of
  degrees of non-zero objects is symmetric, homomorphisms of groups make a grading coarser, and
  not every object need have a degree.
* Examples: the weight modules of the unrolled quantum group of `sl(2)` at a root of unity,
  graded by `ℂ / 2ℤ` through the classes of their weights, with the degrees of the modules
  `V_α`, of their duals and of their tensor products; the pointed category of a bicharacter on a
  group `A`, graded through any additive map out of `A`; the lines indexed by the integers,
  graded by parity; any category, graded by the trivial group.
* Non-examples: the family that puts every object in every degree, a family that is not closed
  under duals, a family whose degrees do not add.
* A grading by a group in the sense of `TensorCat.Grading` is a grading in the present sense.
-/

namespace RelativeModular

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] {G : Type w} [AddCommGroup G] {𝒞 : G → ObjectProperty C}

/-- An object with non-zero identity has at most one degree. -/
theorem IsGrading.degree_unique (h : IsGrading 𝒞) {g g' : G} {V : C} (hV : 𝟙 V ≠ 0)
    (hg : 𝒞 g V) (hg' : 𝒞 g' V) : g = g' := by
  by_contra hne
  exact hV (h.eq_zero_of_ne hg hg' hne (𝟙 V))

/-- Isomorphic non-zero homogeneous objects have the same degree. -/
theorem IsGrading.degree_eq_of_iso (h : IsGrading 𝒞) {g g' : G} {V W : C} (e : V ≅ W)
    (hV : 𝟙 V ≠ 0) (hg : 𝒞 g V) (hg' : 𝒞 g' W) : g = g' := by
  by_contra hne
  apply hV
  rw [← e.hom_inv_id, h.eq_zero_of_ne hg hg' hne e.hom, zero_comp]

/-- If the unit object is homogeneous and not zero, its degree is `0`. -/
theorem IsGrading.unit_degree (h : IsGrading 𝒞) {e : G} (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (he : 𝒞 e (𝟙_ C)) : e = 0 := by
  have h2 : e + e = e := by
    by_contra hne
    apply h1
    rw [← (λ_ (𝟙_ C)).inv_hom_id, h.eq_zero_of_ne (h.tensor_mem he he) he hne (λ_ (𝟙_ C)).hom,
      comp_zero]
  exact add_eq_left.1 h2

/-- A non-zero tensor product of homogeneous objects has the sum of the degrees as its only
degree. -/
theorem IsGrading.tensor_degree (h : IsGrading 𝒞) {g g' j : G} {V W : C}
    (hVW : 𝟙 (V ⊗ W) ≠ 0) (hV : 𝒞 g V) (hW : 𝒞 g' W) (hj : 𝒞 j (V ⊗ W)) : j = g + g' :=
  h.degree_unique hVW hj (h.tensor_mem hV hW)

/-- The object `W ⊗ V^*` of morphisms from `V` to `W` has the difference of the degrees. -/
theorem IsGrading.tensor_rightDual_mem (h : IsGrading 𝒞) {g g' : G} {V W : C} (hV : 𝒞 g V)
    (hW : 𝒞 g' W) : 𝒞 (g' - g) (W ⊗ Vᘁ) := by
  rw [sub_eq_add_neg]
  exact h.tensor_mem hW (h.rightDual_mem hV)

/-- The double dual of a homogeneous object has the same degree. -/
theorem IsGrading.rightDual_rightDual_mem (h : IsGrading 𝒞) {g : G} {V : C} (hV : 𝒞 g V) :
    𝒞 g Vᘁᘁ := by
  have h1 := h.rightDual_mem (h.rightDual_mem hV)
  rwa [neg_neg] at h1

/-- A homomorphism `φ` of groups makes a grading coarser: an object of degree `g` gets the degree
`φ g`. -/
theorem IsGrading.map (h : IsGrading 𝒞) {H : Type*} [AddCommGroup H] (φ : G →+ H) :
    IsGrading fun (j : H) (V : C) => ∃ g, φ g = j ∧ 𝒞 g V where
  tensor_mem := by
    rintro _ _ V W ⟨g, rfl, hV⟩ ⟨g', rfl, hW⟩
    exact ⟨g + g', map_add φ g g', h.tensor_mem hV hW⟩
  rightDual_mem := by
    rintro _ V ⟨g, rfl, hV⟩
    exact ⟨-g, map_neg φ g, h.rightDual_mem hV⟩
  eq_zero_of_ne := by
    rintro _ _ V W ⟨g, rfl, hV⟩ ⟨g', rfl, hW⟩ hne f
    exact h.eq_zero_of_ne hV hW (fun e => hne (congrArg φ e)) f

/-- A grading stays one when only the objects of a class `P` keep their degrees, if `P` is closed
under tensor products and duals.  The unit object need not be in `P`: an example is the class of
the projective modules over a finite-dimensional Hopf algebra. -/
theorem isGrading_inf (h : IsGrading 𝒞) (P : ObjectProperty C)
    (hP : ∀ {V W : C}, P V → P W → P (V ⊗ W)) (hP' : ∀ {V : C}, P V → P Vᘁ) :
    IsGrading fun g => 𝒞 g ⊓ P where
  tensor_mem := fun hV hW => ⟨h.tensor_mem hV.1 hW.1, hP hV.2 hW.2⟩
  rightDual_mem := fun hV => ⟨h.rightDual_mem hV.1, hP' hV.2⟩
  eq_zero_of_ne := fun hV hW => h.eq_zero_of_ne hV.1 hW.1

/-- When the unit object has degree `0`, a non-zero morphism from the unit object to a tensor
product of homogeneous objects forces the degrees to be opposite. -/
theorem IsGrading.add_eq_zero_of_unit_hom_ne_zero (h : IsGrading 𝒞) {g g' : G} {V W : C}
    (h0 : 𝒞 0 (𝟙_ C)) (hV : 𝒞 g V) (hW : 𝒞 g' W) (f : 𝟙_ C ⟶ V ⊗ W) (hf : f ≠ 0) :
    g + g' = 0 := by
  by_contra hne
  exact hf (h.eq_zero_of_ne h0 (h.tensor_mem hV hW) (Ne.symm hne) f)

variable [MonoidalPreadditive C]

/-- The coevaluation of an object with non-zero identity is not zero. -/
theorem coevaluation_ne_zero {V : C} (hV : 𝟙 V ≠ 0) : η_ V Vᘁ ≠ 0 := by
  intro h0
  apply hV
  have h1 := ExactPairing.evaluation_coevaluation V Vᘁ
  rw [h0, MonoidalPreadditive.zero_whiskerRight, zero_comp] at h1
  have h2 : 𝟙 V = (λ_ V).inv ≫ ((λ_ V).hom ≫ (ρ_ V).inv) ≫ (ρ_ V).hom := by simp
  rw [h2, ← h1, zero_comp, comp_zero]

/-- The dual of an object with non-zero identity has non-zero identity. -/
theorem id_rightDual_ne_zero {V : C} (hV : 𝟙 V ≠ 0) : 𝟙 Vᘁ ≠ 0 := by
  intro h0
  apply coevaluation_ne_zero hV
  have h1 : η_ V Vᘁ = η_ V Vᘁ ≫ V ◁ 𝟙 Vᘁ := by simp
  rw [h1, h0, MonoidalPreadditive.whiskerLeft_zero, comp_zero]

/-- The degrees of the non-zero objects form a symmetric set. -/
theorem IsGrading.exists_neg_degree (h : IsGrading 𝒞) {g : G} {V : C} (hV : 𝟙 V ≠ 0)
    (hg : 𝒞 g V) : ∃ W : C, 𝒞 (-g) W ∧ 𝟙 W ≠ 0 :=
  ⟨Vᘁ, h.rightDual_mem hg, id_rightDual_ne_zero hV⟩

/-- When the unit object has degree `0`, the only possible degree of the dual of a non-zero
object of degree `g` is `-g`. -/
theorem IsGrading.rightDual_degree (h : IsGrading 𝒞) {g j : G} {V : C} (h0 : 𝒞 0 (𝟙_ C))
    (hV : 𝟙 V ≠ 0) (hg : 𝒞 g V) (hj : 𝒞 j Vᘁ) : j = -g :=
  (neg_eq_of_add_eq_zero_right
    (h.add_eq_zero_of_unit_hom_ne_zero h0 hg hj (η_ V Vᘁ) (coevaluation_ne_zero hV))).symm

end General

section Unrolled

open QuantumGroup.UnrolledSl2

/-- The example of the source: the weight modules of the unrolled quantum group of `sl(2)` at
`q = exp (π i / r)` are graded by `ℂ / 2ℤ`, a module being homogeneous of degree `g` when all
its weights lie in the class `g`. -/
theorem isGrading_hasDegree (r : ℕ) [NeZero r] : IsGrading (WeightModuleB.hasDegree r) :=
  WeightModuleB.isGrading_hasDegree

/-- In the grading of the weight modules the dual of the module `V_α`, of highest weight
`α + r - 1`, has the degree of `-(α + r - 1)`, the tensor product `V_α ⊗ V_β` has the degree of
`α + β`, and there is no non-zero morphism `V_α ⟶ V_β` unless `α - β` is an even integer. -/
theorem isGrading_hasDegree_typicalModule (r : ℕ) [NeZero r] (α β : ℂ) :
    IsGrading (WeightModuleB.hasDegree r) ∧
      WeightModuleB.hasDegree r (-((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
        (typicalModule r α)ᘁ ∧
      WeightModuleB.hasDegree r ((α + β : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (typicalModule r α ⊗ typicalModule r β) ∧
      (((α - β : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ≠ 0 →
        ∀ f : typicalModule r α ⟶ typicalModule r β, f = 0) := by
  have h := isGrading_hasDegree r
  have hα := (hasDegree_typicalModule_iff r α _).2 rfl
  have hβ := (hasDegree_typicalModule_iff r β _).2 rfl
  refine ⟨h, h.rightDual_mem hα, ?_, fun hne f => h.eq_zero_of_ne hα hβ (fun heq => hne ?_) f⟩
  · have h1 := h.tensor_mem hα hβ
    have h2 : ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) + ((β + r - 1 : ℂ) : ℂ ⧸ _) =
        ((α + β : ℂ) : ℂ ⧸ _) := by
      rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
      exact ⟨1 - (r : ℤ), by simp only [zsmul_eq_mul]; push_cast; ring⟩
    rwa [h2] at h1
  · have h3 := sub_eq_zero.2 heq
    rw [← QuotientAddGroup.mk_sub] at h3
    have h4 : (α + r - 1 - (β + r - 1) : ℂ) = α - β := by ring
    rwa [h4] at h3

end Unrolled

section Trivial

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- Every category is graded by the trivial group, with all objects in its one degree. -/
theorem isGrading_punit : IsGrading fun (_ : PUnit.{w + 1}) => (⊤ : ObjectProperty C) where
  tensor_mem := fun _ _ => trivial
  rightDual_mem := fun _ => trivial
  eq_zero_of_ne := fun _ _ hne => absurd (Subsingleton.elim _ _) hne

end Trivial

section Pointed

variable {A : Type u} {R : Type v} [AddCommGroup A] [CommRing R] {G : Type w} [AddCommGroup G]

/-- The pointed category of a bicharacter on `A` is graded through every additive map `π` out
of `A`: the object of `a` has degree `π a`. -/
theorem isGrading_pointed (b : Bicharacter A R) (π : A →+ G) :
    IsGrading fun (g : G) (x : Pointed b) => π x.deg = g where
  tensor_mem := by
    intro g h V W hV hW
    rw [← hV, ← hW]
    exact map_add π V.deg W.deg
  rightDual_mem := by
    intro g V hV
    rw [← hV]
    exact map_neg π V.deg
  eq_zero_of_ne := by
    intro g h V W hV hW hne f
    refine Pointed.eq_zero_of_deg_ne f fun hdeg => hne ?_
    rw [← hV, ← hW, hdeg]

/-- The pointed category of a bicharacter on `A` is graded by `A` itself. -/
theorem isGrading_pointed_id (b : Bicharacter A R) :
    IsGrading fun (g : A) (x : Pointed b) => x.deg = g :=
  isGrading_pointed b (AddMonoidHom.id A)

/-- The lines indexed by the integers are graded by parity. -/
theorem isGrading_pointed_parity :
    IsGrading fun (g : ZMod 2) (x : Pointed (Pointed.trivialBicharacter ℚ ℤ)) =>
      ((x.deg : ℤ) : ZMod 2) = g :=
  isGrading_pointed _ (Int.castAddHom (ZMod 2))

/-- In the grading by parity the line of index `3` has degree `1` and no other degree. -/
theorem pointed_parity_three (g : ZMod 2) :
    (((⟨3⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ)).deg : ℤ) : ZMod 2) = g ↔ g = 1 := by
  constructor
  · intro h
    rw [← h]
    decide
  · intro h
    rw [h]
    decide

/-- The family that puts every object in every degree is not a grading: the identity of a
non-zero object would be a non-zero morphism between different degrees. -/
theorem not_isGrading_top :
    ¬ IsGrading fun (_ : ZMod 2) =>
      (⊤ : ObjectProperty (Pointed (Pointed.trivialBicharacter ℚ ℤ))) := by
  intro h
  have h1 : (0 : ZMod 2) = 1 :=
    h.degree_unique (Pointed.id_ne_zero (⟨0⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ)))
      trivial trivial
  exact absurd h1 (by decide)

/-- The lines of non-negative index, each in its own degree, do not form a grading: the dual
of the line of index `1` is the line of index `-1`, which has no degree. -/
theorem not_isGrading_nonneg :
    ¬ IsGrading fun (g : ℤ) (x : Pointed (Pointed.trivialBicharacter ℚ ℤ)) =>
      x.deg = g ∧ 0 ≤ g := by
  intro h
  have h1 := h.rightDual_mem (g := 1) (V := (⟨1⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ)))
    ⟨rfl, by decide⟩
  exact absurd h1.2 (by decide)

/-- Giving the line of index `a` the degree `a ^ 3` is not a grading: degrees do not add. -/
theorem not_isGrading_cube :
    ¬ IsGrading fun (g : ℤ) (x : Pointed (Pointed.trivialBicharacter ℚ ℤ)) =>
      x.deg ^ 3 = g := by
  intro h
  have h1 := h.tensor_mem (g := 1) (h := 1)
    (V := (⟨1⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ)))
    (W := (⟨1⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ))) (by decide) (by decide)
  have h2 : ((1 : ℤ) + 1) ^ 3 = 1 + 1 := h1
  exact absurd h2 (by decide)

end Pointed

section Link

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] {G : Type w} [AddCommGroup G]

/-- A grading of `C` by the group `G` in the sense of `TensorCat.Grading` (a decomposition of
`C` into the full subcategories of homogeneous objects) is a grading in the present sense: the
components are then closed under duals. -/
theorem isGrading_of_grading (γ : TensorCat.Grading (Multiplicative G) C) :
    IsGrading fun g : G => γ.component (Multiplicative.ofAdd g) where
  tensor_mem := fun hV hW => γ.tensor_mem hV hW
  rightDual_mem := by
    intro g V hV
    obtain ⟨n, d, Y, bc, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition Vᘁ
    have key : ∀ i, γ.component (Multiplicative.ofAdd (-g)) (Y i) := by
      intro i
      by_cases hi : d i = Multiplicative.ofAdd (-g)
      · exact hi ▸ hY i
      · refine γ.of_isZero _ ((IsZero.iff_id_eq_zero _).2 ?_)
        have hne : (1 : Multiplicative G) ≠ Multiplicative.ofAdd g * d i := by
          intro h1
          exact hi ((eq_inv_of_mul_eq_one_right h1.symm).trans (ofAdd_neg g).symm)
        have hzero : ∀ f : 𝟙_ C ⟶ V ⊗ Y i, f = 0 :=
          γ.eq_zero_of_ne hne γ.unit_mem (γ.tensor_mem hV (hY i))
        have hp : ∀ p : Vᘁ ⟶ Y i, p = 0 := by
          intro p
          have h2 : (ρ_ Vᘁ).hom ≫ p = (ρ_ Vᘁ).hom ≫ 0 :=
            (tensorLeftHomEquiv (𝟙_ C) V Vᘁ (Y i)).injective
              ((hzero _).trans (hzero _).symm)
          exact (cancel_epi _).1 h2
        have h3 : 𝟙 (Y i) = bc.ι i ≫ e.inv ≫ e.hom ≫ bc.π i := by
          rw [e.inv_hom_id_assoc, bicone_ι_π_self]
        rw [h3, hp (e.hom ≫ bc.π i), comp_zero, comp_zero]
    exact γ.of_iso e.symm (γ.biproduct_mem _ bc hb key)
  eq_zero_of_ne := fun hV hW hne f =>
    γ.eq_zero_of_ne (fun h => hne (Multiplicative.ofAdd.injective h)) hV hW f

end Link

end RelativeModular
