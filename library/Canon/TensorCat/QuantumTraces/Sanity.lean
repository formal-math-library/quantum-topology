import Canon.TensorCat.QuantumTraces
import Canon.TensorCat.Pivotal.Sanity
import Canon.Lemmas.TensorCat.PivotalCyclic

/-!
# Tests for the left and right quantum traces

* Names: the left trace of the pair is the right trace of Barrett and Westbury
  (`PivotalCategoryB.rightTrace`), the right trace is their left trace
  (`PivotalCategoryB.leftTrace`).
* Values: on finite-dimensional vector spaces both traces of `s` are the trace of the linear map
  `s`; in the pointed category of the group `ℤ` with the pivotal structure of the character
  `n ↦ 2ⁿ`, the identity of the object `1` has left trace `2` and right trace `1/2`, so the two
  traces differ; the zero endomorphism has traces zero.
* Properties: both traces are cyclic, `tr(f ≫ g) = tr(g ≫ f)`; they are additive; the identity
  of the unit object has both traces equal to the identity; passing to the mate of an
  endomorphism exchanges the two traces; a pivotal category is spherical exactly when the two
  traces of every endomorphism agree.
-/

namespace CategoryTheory

namespace QuantumTracesSanity

open MonoidalCategory TensorCat PivotalCategoryB

universe w v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-! ### The two components -/

/-- The left trace, through `X ⊗ Xᘁ`, is the trace that Barrett and Westbury call right. -/
theorem quantumTraces_fst {X : C} (s : X ⟶ X) : (quantumTraces s).1 = rightTrace s := by
  simp [quantumTraces, rightTrace, comp_whiskerRight]

/-- The right trace, through `Xᘁ ⊗ X`, is the trace that Barrett and Westbury call left. -/
theorem quantumTraces_snd {X : C} (s : X ⟶ X) : (quantumTraces s).2 = leftTrace s := by
  simp [quantumTraces, leftTrace, MonoidalCategory.whiskerLeft_comp]

/-! ### Properties -/

/-- Both traces are cyclic, also for morphisms between two different objects. -/
theorem quantumTraces_comp_comm {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    quantumTraces (f ≫ g) = quantumTraces (g ≫ f) :=
  Prod.ext
    (by rw [quantumTraces_fst, quantumTraces_fst, PivotalSanity.rightTrace_comp_comm])
    (by rw [quantumTraces_snd, quantumTraces_snd, PivotalCategoryB.leftTrace_comp_comm])

/-- Isomorphic endomorphisms have the same traces. -/
theorem quantumTraces_conj {X Y : C} (e : X ≅ Y) (s : X ⟶ X) :
    quantumTraces (e.inv ≫ s ≫ e.hom) = quantumTraces s := by
  rw [quantumTraces_comp_comm, Category.assoc, e.hom_inv_id, Category.comp_id]

/-- The identity of the unit object has both traces equal to the identity. -/
theorem quantumTraces_id_unit : quantumTraces (𝟙 (𝟙_ C)) = (𝟙 (𝟙_ C), 𝟙 (𝟙_ C)) := by
  have h1 : leftTrace (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C) := PivotalSanity.dim_unit
  have h2 : rightTrace (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C) := by
    rw [← PivotalSanity.dim_rightDual]
    exact (PivotalSanity.dim_eq_of_iso (rightDualIso
      (@HasRightDual.exact C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C)))
      exactPairingUnit)).trans h1
  exact Prod.ext ((quantumTraces_fst _).trans h2) ((quantumTraces_snd _).trans h1)

/-- Passing to the mate of an endomorphism exchanges the left and the right trace. -/
theorem quantumTraces_rightAdjointMate {X : C} (s : X ⟶ X) :
    quantumTraces (sᘁ) = ((quantumTraces s).2, (quantumTraces s).1) :=
  Prod.ext
    (by rw [quantumTraces_fst, quantumTraces_snd, PivotalSanity.rightTrace_rightAdjointMate])
    (by rw [quantumTraces_fst, quantumTraces_snd, PivotalSanity.leftTrace_rightAdjointMate])

/-- A pivotal category is spherical exactly when the left and the right trace of every
endomorphism agree. -/
theorem isSpherical_iff_quantumTraces :
    IsSpherical C ↔ ∀ (X : C) (s : X ⟶ X), (quantumTraces s).1 = (quantumTraces s).2 := by
  constructor
  · intro h X s
    rw [quantumTraces_fst, quantumTraces_snd]
    exact (h.leftTrace_eq_rightTrace s).symm
  · intro h
    refine ⟨fun {X} s => ?_⟩
    rw [← quantumTraces_fst, ← quantumTraces_snd]
    exact (h X s).symm

/-- Both traces are additive. -/
theorem quantumTraces_add [Preadditive C] [MonoidalPreadditive C] {X : C} (f g : X ⟶ X) :
    quantumTraces (f + g) = quantumTraces f + quantumTraces g :=
  Prod.ext
    (by rw [Prod.fst_add, quantumTraces_fst, quantumTraces_fst, quantumTraces_fst,
      PivotalCategoryB.rightTrace_add])
    (by rw [Prod.snd_add, quantumTraces_snd, quantumTraces_snd, quantumTraces_snd,
      PivotalCategoryB.leftTrace_add])

end General

/-! ### Finite-dimensional vector spaces -/

section Vec

variable {K : Type u} [Field K] [PivotalCategoryB (FGModuleCat.{u} K)]

/-- Both traces of an endomorphism of a finite-dimensional vector space are its trace as a
linear map. -/
theorem quantumTraces_vec {V : FGModuleCat.{u} K} (s : V ⟶ V) :
    quantumTraces s = (LinearMap.trace K V s.hom.hom • 𝟙 (𝟙_ (FGModuleCat.{u} K)),
      LinearMap.trace K V s.hom.hom • 𝟙 (𝟙_ (FGModuleCat.{u} K))) :=
  Prod.ext ((quantumTraces_fst s).trans (PivotalSanity.rightTrace_vec s))
    ((quantumTraces_snd s).trans (PivotalSanity.leftTrace_vec s))

end Vec

/-! ### Pointed categories -/

section PointedGeneral

variable {k : Type w} [CommRing k] {A : Type u} [Group A] [PivotalCategoryB (PointedSkel k A)]

/-- In the pointed category of a group, whose morphisms are scalars, the left trace of `f` at
an object `X` is `f` times the scalar of the pivotal isomorphism of `X`, and the right trace is
`f` times the scalar of its inverse. -/
theorem quantumTraces_pointed {X : PointedSkel k A} (f : X ⟶ X) :
    (quantumTraces f).1.1 = (pivotalIso X).hom.1 * f.1 ∧
      (quantumTraces f).2.1 = (pivotalIso X).inv.1 * f.1 := by
  constructor
  · simp [quantumTraces, mul_comm]
  · simp [quantumTraces]

end PointedGeneral

/-! ### A pivotal category that is not spherical -/

section Pointed

/-- In the pointed category of the group `ℤ` over `ℚ`, with the pivotal structure of the
character `n ↦ 2ⁿ`, the identity of the object `1` has left trace `2`. -/
theorem quantumTraces_pointed_fst :
    (@quantumTraces (PointedSkel ℚ (Multiplicative ℤ)) _ _ _
      (PivotalSanity.pointedPivotal (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)))
      ⟨Multiplicative.ofAdd 1⟩ (𝟙 _)).1.1 = 2 := by
  simp only [quantumTraces, PointedSkel.comp_val, PointedSkel.coevaluation_val,
    PointedSkel.whiskerRight_val, PointedSkel.id_val, PointedSkel.evaluation_val, one_mul,
    mul_one]
  show ((zpowersHom ℚˣ (Units.mk0 2 two_ne_zero) (Multiplicative.ofAdd 1) : ℚˣ) : ℚ) = 2
  simp

/-- In the same category the identity of the object `1` has right trace `1/2`: the two traces
differ. -/
theorem quantumTraces_pointed_snd :
    (@quantumTraces (PointedSkel ℚ (Multiplicative ℤ)) _ _ _
      (PivotalSanity.pointedPivotal (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)))
      ⟨Multiplicative.ofAdd 1⟩ (𝟙 _)).2.1 = 1 / 2 := by
  simp only [quantumTraces, PointedSkel.comp_val, PointedSkel.coevaluation_val,
    PointedSkel.whiskerLeft_val, PointedSkel.id_val, PointedSkel.evaluation_val, one_mul,
    mul_one]
  show (((zpowersHom ℚˣ (Units.mk0 2 two_ne_zero) (Multiplicative.ofAdd 1))⁻¹ : ℚˣ) : ℚ) = 1 / 2
  simp

/-- In the same category the zero endomorphism of the object `1` has both traces zero. -/
theorem quantumTraces_pointed_zero :
    @quantumTraces (PointedSkel ℚ (Multiplicative ℤ)) _ _ _
      (PivotalSanity.pointedPivotal (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)))
      ⟨Multiplicative.ofAdd 1⟩ 0 = (0, 0) := by
  refine Prod.ext (PointedSkel.hom_ext ?_) (PointedSkel.hom_ext ?_) <;> simp [quantumTraces]

end Pointed

end QuantumTracesSanity

end CategoryTheory
