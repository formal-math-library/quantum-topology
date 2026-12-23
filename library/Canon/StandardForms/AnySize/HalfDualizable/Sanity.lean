import Canon.CobordismProgram.HalfDualizable.Sanity
import Canon.Lemmas.StandardForms.AnySize.HalfDualizable
import Canon.Lemmas.StandardForms.AnySize.HalfDualizableSmall

/-!
# Tests for half dualizable objects in any universe

* For small targets the half dualizable objects and the space of them are those of
  `CobordismProgram.IsHalfDualizable` and `CobordismProgram.halfDualizableCore`.
* The chosen symmetric monoidal structure does not matter: the condition reads the same in every
  structure that the `Γ`-object induces on the homotopy category.
* The condition says that some right adjoint of the evaluation has invertible endomorphism under the
  duality, and also that some coevaluation is right adjoint to some evaluation.
* The vertices of the space of half dualizable objects are the half dualizable objects, and the space
  is a union of path components.
* A half dualizable object is dualizable, an object with an invertible evaluation is half dualizable,
  and maps of targets preserve half dualizable objects.
* In every universe, in the discrete 2-category of a commutative monoid the half dualizable objects
  are the invertible elements: for the natural numbers zero is one and one is not.
* The automorphism is needed: the odd line is half dualizable, and no coevaluation is right adjoint to
  the evaluation of the same pairing.
* Dualizable is not enough: the object `Z` of the target with 2-morphisms going downwards is dualizable
  and not half dualizable, and in the one with 2-morphisms going upwards it is half dualizable.  A dual
  and a right adjoint of the evaluation are not enough: three points in the max-plus target.
-/

namespace StandardForms.AnySize.HalfDualizableSanity

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.monotoneSquareHo
open HigherCat.NUpleSimplicialSpace (truncation objMap)
open CobordismProgram (isSymmetricMonoidal_truncationOne)
open CobordismProgram.HalfDualizableTarget

universe w

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2} (hC : IsSymmetricMonoidalComplete C)

/-- For small targets the half dualizable objects are the small ones. -/
theorem isHalfDualizable_iff_small {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C) (x : (C.obj (1 : ℕ)).Obj) :
    IsHalfDualizable hC x ↔ CobordismProgram.IsHalfDualizable hC x :=
  AnySize.isHalfDualizable_iff_small hC x

/-- For small targets the space of half dualizable objects is the small one. -/
theorem halfDualizableCore_eq_small {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C) :
    halfDualizableCore hC = CobordismProgram.halfDualizableCore hC :=
  AnySize.halfDualizableCore_eq_small hC

/-- The vertices of the space of half dualizable objects are the half dualizable objects. -/
theorem mem_halfDualizableCore_vertex_iff (x : (C.obj (1 : ℕ)).Obj) :
    x ∈ (halfDualizableCore hC).obj (op ⦋0⦌) ↔ IsHalfDualizable hC x := by
  constructor
  · intro h
    have h' := h (𝟙 _)
    rwa [op_id, CategoryTheory.Functor.map_id] at h'
  · intro h v
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    rwa [op_id, CategoryTheory.Functor.map_id]

/-- The space of half dualizable objects is a union of path components: a simplex lies in it as soon
as one of its vertices is half dualizable. -/
theorem mem_halfDualizableCore_iff_exists {Δ : SimplexCategoryᵒᵖ}
    (s : (C.obj (1 : ℕ)).core.obj Δ) :
    s ∈ (halfDualizableCore hC).obj Δ ↔
      ∃ v : ⦋0⦌ ⟶ Δ.unop, IsHalfDualizable hC ((C.obj (1 : ℕ)).core.map v.op s) :=
  AnySize.mem_halfDualizableCore_iff_exists hC s

/-- A map into the space of objects lands in the half dualizable part exactly when all its values at
vertices are half dualizable. -/
theorem range_le_halfDualizableCore_iff {K : SSet.{w}} (f : K ⟶ (C.obj (1 : ℕ)).core) :
    SSet.Subcomplex.range f ≤ halfDualizableCore hC ↔
      ∀ v : K _⦋0⦌, IsHalfDualizable hC (f.app (op ⦋0⦌) v) := by
  constructor
  · intro h v
    exact (mem_halfDualizableCore_vertex_iff hC _).1 (h _ ⟨v, rfl⟩)
  · rintro h Δ _ ⟨s, rfl⟩ v
    have h' := h (K.map v.op s)
    rwa [NatTrans.naturality_apply] at h'

/-- **The choice is harmless.** Half dualizability is the condition read in any symmetric monoidal
structure that the `Γ`-object induces on the homotopy category. -/
theorem isHalfDualizable_iff_induced
    [MonoidalCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
    (h : Nonempty (InducedComparisons (C ⋙ truncation 1 1))) (x : (C.obj (1 : ℕ)).Obj) :
    let x' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)) := hoCat.mk (toTruncObj x)
    IsHalfDualizable hC x ↔
      ∃ (y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) (p : ExactPairing x' y) (S : x' ≅ x'),
        IsRightAdjointHom (C.obj (1 : ℕ)) ((β_ x' y).hom ≫ p.evaluation')
          (p.coevaluation' ≫ S.hom ▷ y) :=
  AnySize.isHalfDualizable_iff_induced hC h x

/-- The form with the endomorphism under the duality: an object is half dualizable exactly when, for
some dual, the evaluation has a right adjoint `f` such that the endomorphism of the object
corresponding to `f` is invertible. -/
theorem isHalfDualizable_iff_rightAdjoint_isIso (x : (C.obj (1 : ℕ)).Obj) :
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
    let x' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)) := hoCat.mk (toTruncObj x)
    IsHalfDualizable hC x ↔
      ∃ (y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) (_ : ExactPairing x' y)
        (f : 𝟙_ _ ⟶ x' ⊗ y),
        IsRightAdjointHom (C.obj (1 : ℕ)) ((β_ x' y).hom ≫ ε_ x' y) f ∧
          IsIso ((λ_ x').inv ≫ (tensorRightHomEquiv (𝟙_ _) x' y x').symm f) :=
  isHalfDualizable_iff_mate hC x

/-- The source's clause (2): an object is half dualizable exactly when, for some dual, a coevaluation
is right adjoint to an evaluation, the two not necessarily paired by the triangle identities. -/
theorem isHalfDualizable_iff_coev_rightAdjoint (x : (C.obj (1 : ℕ)).Obj) :
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
    let x' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)) := hoCat.mk (toTruncObj x)
    IsHalfDualizable hC x ↔
      ∃ (y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) (p q : ExactPairing x' y),
        IsRightAdjointHom (C.obj (1 : ℕ)) ((β_ x' y).hom ≫ p.evaluation') q.coevaluation' :=
  isHalfDualizable_iff_coevaluation hC x

/-- A half dualizable object is dualizable in the truncation. -/
theorem isDualizable_of_isHalfDualizable {x : (C.obj (1 : ℕ)).Obj} (h : IsHalfDualizable hC x) :
    CobordismLow.IsDualizable (C := C ⋙ truncation 1 1) (isSymmetricMonoidal_truncationOne hC.1)
      (toTruncObj x) := by
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
  obtain ⟨y, P, -, -⟩ := h
  exact ⟨{ rightDual := y, exact := P }⟩

/-- An object with an invertible evaluation is half dualizable. -/
theorem isHalfDualizable_of_isIso_evaluation (x : (C.obj (1 : ℕ)).Obj) :
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
    let x' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)) := hoCat.mk (toTruncObj x)
    ∀ (y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) (p : ExactPairing x' y),
      IsIso p.evaluation' → IsHalfDualizable hC x :=
  AnySize.isHalfDualizable_of_isIso_evaluation hC x

/-- A map of symmetric monoidal complete 2-fold Segal spaces takes half dualizable objects to half
dualizable objects. -/
theorem isHalfDualizable_map {C' : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2}
    (hC' : IsSymmetricMonoidalComplete C') (Z : C ⟶ C') {x : (C.obj (1 : ℕ)).Obj}
    (hx : IsHalfDualizable hC x) : IsHalfDualizable hC' (objMap (Z.app (1 : ℕ)) x) :=
  hx.map hC' Z

/-! ### Examples -/

/-- **Example.** In every universe, in the discrete 2-category of a commutative monoid an object is
half dualizable exactly when it is invertible. -/
theorem isHalfDualizable_gammaConst_iff (M : Type w) [AddCommMonoid M] (a : M) :
    IsHalfDualizable (isSymmetricMonoidalComplete_gammaConst 2 M) (fun _ => a) ↔ IsAddUnit a := by
  let hA : IsSymmetricMonoidal (gammaOne M) := isSymmetricMonoidal_gammaOne M
  let _ := (hoSymmMonoidal hA).1
  let _ := (hoSymmMonoidal hA).2
  have h2 := hoSymmMonoidal_gammaOne M
  have thin := hoCat.subsingleton_hom_of_discrete (Fin 1 → M)
  let x' : hoCat ((gammaOne M).obj (1 : ℕ)) := hoCat.mk fun _ => a
  constructor
  · rintro ⟨y, p, -, -⟩
    obtain ⟨t, rfl⟩ := hoCat.mk_bijective.2 y
    obtain ⟨key, -⟩ := hoCat.exists_eq_eqToHom_of_discrete (Fin 1 → M) p.coevaluation'
    have ht : t = fun _ => t 0 := funext fun j => by rw [Subsingleton.elim j 0]
    rw [ht] at key
    exact IsAddUnit.of_add_eq_zero (t 0)
      (congrFun (hoCat.mk_bijective.1 (h2.2.symm.trans (key.trans (h2.1 a (t 0))))) 0).symm
  · intro ha
    obtain ⟨b, hb⟩ := isAddUnit_iff_exists_neg.1 ha
    let y : hoCat ((gammaOne M).obj (1 : ℕ)) := hoCat.mk fun _ => b
    have e : 𝟙_ _ = x' ⊗ y :=
      h2.2.trans ((congrArg (fun t => hoCat.mk (X := (gammaOne M).obj (1 : ℕ)) fun _ => t)
        hb).symm.trans (h2.1 a b).symm)
    have e' : y ⊗ x' = 𝟙_ _ :=
      (h2.1 b a).trans ((congrArg (fun t => hoCat.mk (X := (gammaOne M).obj (1 : ℕ)) fun _ => t)
        ((add_comm b a).trans hb)).trans h2.2.symm)
    let p : ExactPairing x' y :=
      { coevaluation' := eqToHom e
        evaluation' := eqToHom e'
        coevaluation_evaluation' := (thin _ _).elim _ _
        evaluation_coevaluation' := (thin _ _).elim _ _ }
    exact AnySize.isHalfDualizable_of_isIso_evaluation _ _ y p
      (inferInstanceAs (IsIso (eqToHom e')))

/-- In every universe there are a half dualizable object and one that is not: the natural numbers
zero and one. -/
theorem isHalfDualizable_zero_and_not_one :
    IsHalfDualizable (isSymmetricMonoidalComplete_gammaConst 2 (ULift.{w} ℕ))
        (fun _ => ULift.up 0) ∧
      ¬ IsHalfDualizable (isSymmetricMonoidalComplete_gammaConst 2 (ULift.{w} ℕ))
        (fun _ => ULift.up 1) := by
  refine ⟨(isHalfDualizable_gammaConst_iff _ _).2 isAddUnit_zero, fun h => ?_⟩
  obtain ⟨b, hb⟩ := isAddUnit_iff_exists_neg.1 ((isHalfDualizable_gammaConst_iff _ _).1 h)
  exact absurd (congrArg ULift.down hb) (by simp [ULift.add_down])

/-- The space of half dualizable objects is not everything, in any universe. -/
theorem halfDualizableCore_ne_top :
    halfDualizableCore (isSymmetricMonoidalComplete_gammaConst 2 (ULift.{w} ℕ)) ≠ ⊤ := fun h =>
  isHalfDualizable_zero_and_not_one.2 ((mem_halfDualizableCore_vertex_iff
    (isSymmetricMonoidalComplete_gammaConst 2 (ULift.{w} ℕ)) _).1 (h ▸ trivial))

/-- **Example.** With the 2-morphisms going upwards `Z` is half dualizable. -/
theorem isHalfDualizable_object_Z :
    IsHalfDualizable (isSymmetricMonoidalComplete_monotoneSquareGamma true) (object true false) :=
  (isHalfDualizable_iff_small _ _).2
    CobordismProgram.HalfDualizableSanity.isHalfDualizable_object_Z

/-- **Example.** The odd line is half dualizable, and for no pairing is the coevaluation right adjoint
to the evaluation of that same pairing: the automorphism of the object cannot be left out. -/
theorem isHalfDualizable_oddLine :
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne isSymmetricMonoidal_lineTupleGamma)).1
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne isSymmetricMonoidal_lineTupleGamma)).2
    let C := lineTupleGamma ⋙ orderedNerve
    let x' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)) := hoCat.mk (toTruncObj oddLine)
    IsHalfDualizable isSymmetricMonoidalComplete_lineTupleGamma oddLine ∧
      ∀ (y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) (p : ExactPairing x' y),
        ¬ IsRightAdjointHom (C.obj (1 : ℕ)) ((β_ x' y).hom ≫ p.evaluation') p.coevaluation' := by
  obtain ⟨h, h'⟩ :=
    CobordismProgram.HalfDualizableSanity.oddLine_isHalfDualizable_and_no_compatible_pairing
  exact ⟨(isHalfDualizable_iff_small _ _).2 h, fun y p hp =>
    h' y p ((isRightAdjointHom_iff_small _ _ _).1 hp)⟩

/-- **Non-example.** With the 2-morphisms going downwards `Z` is dualizable, and it is not half
dualizable: the evaluation has no right adjoint. -/
theorem dualizable_and_not_isHalfDualizable_object_Z :
    CobordismLow.IsDualizable
        (isSymmetricMonoidal_truncationOne (isSymmetricMonoidal_monotoneSquareGamma false))
        (toTruncObj (object false false)) ∧
      ¬ IsHalfDualizable (isSymmetricMonoidalComplete_monotoneSquareGamma false)
        (object false false) :=
  ⟨CobordismProgram.HalfDualizableSanity.nonempty_hasRightDual_Z false, fun h =>
    CobordismProgram.HalfDualizableSanity.not_isHalfDualizable_object_Z
      ((isHalfDualizable_iff_small _ _).1 h)⟩

/-- **Non-example.** A dual and a right adjoint of the evaluation are not enough: the three-point
space of the max-plus target has both, and the endomorphism of the adjoint is not invertible. -/
theorem not_isHalfDualizable_threePoints :
    ¬ IsHalfDualizable isSymmetricMonoidalComplete_maxPlusGamma
      threePoints := fun h =>
  CobordismProgram.HalfDualizableSanity.not_isHalfDualizable_threePoints
    ((isHalfDualizable_iff_small _ _).1 h)

end StandardForms.AnySize.HalfDualizableSanity
