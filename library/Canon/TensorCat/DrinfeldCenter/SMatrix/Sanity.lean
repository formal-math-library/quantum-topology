import Canon.TensorCat.DrinfeldCenter.SMatrix
import Canon.TensorCat.Modular
import Canon.TensorCat.PivotalTwist
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.DrinfeldCenter.PivotalCategory
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.Conformed
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.PivotalDoubleBraiding
import Canon.Lemmas.TensorCat.PivotalTwistBalanced
import Canon.Lemmas.TensorCat.SphericalDimNeZero
import Canon.Lemmas.TensorCat.VecG.ToricModular

/-!
# Tests for the S-matrix of the quantum double

Throughout, `C` is a linear rigid monoidal category over a field `k` with a spherical pivotal
structure, and the Drinfeld centre of `C` has the pivotal structure lying over that of `C`.

* The matrix is symmetric, and its entry at the classes of two simple objects of the centre is
  the scalar of the trace in `C` of the composite of their half-braidings, whichever
  representatives the classes have.
* The row of the unit object consists of the dimensions in `C` of the underlying objects.
* When `C` is a fusion category the entries are the traces themselves: no default value enters
  the matrix.
* The matrix is the S-matrix `TensorCat.sMatrix` of the centre as a braided category with the
  twist of its pivotal structure.
* For a spherical fusion category over an algebraically closed field of characteristic zero the
  matrix is non-degenerate: the centre is modular.
* The toric code, the centre of the vector spaces graded by the group with two elements: in the
  labelling of the four classes of simple objects by `ℤ/2 × ℤ/2` the entry at `s`, `t` is the
  sign `(-1) ^ (s₁ t₂ + s₂ t₁)`.
-/

namespace TensorCat

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace DrinfeldCenterSMatrixSanity

open CategoryTheory MonoidalCategory groupCohomology

universe w v u

section General

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C]

/-- The S-matrix of the centre is symmetric. -/
theorem sMatrix_symm (a b : SimpleClass (DrinfeldCenter C)) :
    DrinfeldCenter.sMatrix k C a b = DrinfeldCenter.sMatrix k C b a := by
  unfold DrinfeldCenter.sMatrix
  rw [PivotalCategoryB.leftTrace_comp_comm]

/-- **Independence of the representatives, and the entry in terms of `C`.** The entry at the
classes of two simple objects `X`, `Y` of the centre is the scalar of the trace in `C` of the
composite of the half-braiding of `Y` at the underlying object of `X` and the half-braiding of
`X` at the underlying object of `Y`. -/
theorem sMatrix_mk_mk (X Y : DrinfeldCenter C) [Simple X] [Simple Y] :
    DrinfeldCenter.sMatrix k C (SimpleClass.mk X) (SimpleClass.mk Y) =
      endScalar k (PivotalCategoryB.leftTrace
        ((DrinfeldCenter.halfBraiding Y ((DrinfeldCenter.forget C).obj X)).hom ≫
          (DrinfeldCenter.halfBraiding X ((DrinfeldCenter.forget C).obj Y)).hom)) := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  obtain ⟨e'⟩ := SimpleClass.nonempty_out_mk_iso Y
  unfold DrinfeldCenter.sMatrix
  rw [PivotalCategoryB.leftTrace_doubleBraiding_congr e e', ← DrinfeldCenter.endScalar_forget_map,
    DrinfeldCenter.forget_map_leftTrace, Functor.map_comp,
    DrinfeldCenter.forget_map_braiding_hom, DrinfeldCenter.forget_map_braiding_hom]
  rfl

/-- The row of the unit object consists of the dimensions in `C` of the underlying objects of
the simple objects of the centre. -/
theorem sMatrix_unit_left [Simple (𝟙_ (DrinfeldCenter C))]
    (a : SimpleClass (DrinfeldCenter C)) :
    DrinfeldCenter.sMatrix k C (SimpleClass.mk (𝟙_ (DrinfeldCenter C))) a =
      PivotalCategoryB.scalarDim k ((DrinfeldCenter.forget C).obj a.out) := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ (DrinfeldCenter C))
  have h : (β_ a.out (𝟙_ (DrinfeldCenter C))).hom ≫ (β_ (𝟙_ (DrinfeldCenter C)) a.out).hom =
      𝟙 (a.out ⊗ 𝟙_ (DrinfeldCenter C)) := by
    simp
  unfold DrinfeldCenter.sMatrix
  rw [PivotalCategoryB.leftTrace_doubleBraiding_congr e (Iso.refl a.out), h,
    ← DrinfeldCenter.scalarDim_eq_forget]
  exact PivotalCategoryB.scalarDim_eq_of_iso k (ρ_ a.out)

/-- **The source's setting gives the source's scalar.** When `C` is a fusion category, so that
the endomorphisms of its unit object are the scalars, an entry of the matrix is the trace in `C`
of the composite of the two half-braidings: no default value enters. -/
theorem sMatrix_smul_id [IsFusion k C] (a b : SimpleClass (DrinfeldCenter C)) :
    DrinfeldCenter.sMatrix k C a b • 𝟙 (𝟙_ C) =
      PivotalCategoryB.leftTrace
        ((DrinfeldCenter.halfBraiding b.out ((DrinfeldCenter.forget C).obj a.out)).hom ≫
          (DrinfeldCenter.halfBraiding a.out ((DrinfeldCenter.forget C).obj b.out)).hom) := by
  unfold DrinfeldCenter.sMatrix
  rw [← DrinfeldCenter.endScalar_forget_map, DrinfeldCenter.forget_map_leftTrace,
    Functor.map_comp, DrinfeldCenter.forget_map_braiding_hom,
    DrinfeldCenter.forget_map_braiding_hom]
  exact endScalar_smul_id_eq (IsFusion.unit_end (k := k) (C := C)) _

/-- The matrix is the S-matrix `TensorCat.sMatrix` of the centre as a braided category with the
twist of its pivotal structure. -/
theorem sMatrix_eq_sMatrix_pivotalTwist :
    DrinfeldCenter.sMatrix k C = TensorCat.sMatrix k (pivotalTwist (DrinfeldCenter C)
      pivotalIso pivotalIso_naturality) := by
  funext a b
  unfold DrinfeldCenter.sMatrix TensorCat.sMatrix
  rw [sPairing_symm, sPairing, ribbonTrace, pivotalTwist_hom_app_comp_drinfeldMorphism,
    IsSpherical.leftTrace_eq_rightTrace]
  rfl

/-- **Invertibility of the S-matrix.** For a spherical fusion category over an algebraically
closed field of characteristic zero the centre has finitely many classes of simple objects and
its S-matrix is non-degenerate. -/
theorem sMatrix_nondegenerate [IsAlgClosed k] [CharZero k] [IsFusion k C] :
    ∃ _ : Finite (SimpleClass (DrinfeldCenter C)),
      (DrinfeldCenter.sMatrix k C).Nondegenerate := by
  rw [sMatrix_eq_sMatrix_pivotalTwist]
  exact (DrinfeldCenter.isModular_pivotalTwist k inferInstance
    (PivotalCategoryB.categoryDim_out_ne_zero k)).2

end General

section Toric

/-- **The toric code.** Over a field in which `2` is invertible, the classes of simple objects
of the centre of the vector spaces graded by the group with two elements are labelled by
`ℤ/2 × ℤ/2`: the label `0` is the class of the unit object, the tensor product of the
representatives of two classes is the representative of the class whose label is the sum, and
the entry of the S-matrix at the labels `s`, `t` is the sign `(-1) ^ (s₁ t₂ + s₂ t₁)`. -/
theorem exists_equiv_sMatrix_toric (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ e : ZMod 2 × ZMod 2 ≃
        SimpleClass (DrinfeldCenter (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ))),
      Nonempty ((e 0).out ≅
        𝟙_ (DrinfeldCenter (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)))) ∧
      (∀ s t, Nonempty ((e (s + t)).out ≅ (e s).out ⊗ (e t).out)) ∧
      ∀ s t, DrinfeldCenter.sMatrix k (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ))
        (e s) (e t) = (-1) ^ (s.1.val * t.2.val + s.2.val * t.1.val) := by
  obtain ⟨X, h1, hX, h3, ⟨j0⟩, -, -, -, h8⟩ := VecG.exists_toric_modular_data k h2
  have hunit : Simple (𝟙_ (DrinfeldCenter
      (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)))) :=
    have := h1 0
    Simple.of_iso j0.symm
  have hout : ∀ t, Nonempty ((SimpleClass.mk (X t)).out ≅ X t) := fun t =>
    SimpleClass.nonempty_out_mk_iso (X t)
  have hinj : Function.Injective fun t => SimpleClass.mk (X t) := by
    intro s t hst
    obtain ⟨u, -, hu⟩ := hX (X s) (h1 s)
    exact (hu s ⟨Iso.refl _⟩).trans (hu t ((SimpleClass.mk_eq_mk_iff _ _).mp hst)).symm
  have hsurj : Function.Surjective fun t => SimpleClass.mk (X t) := by
    intro a
    obtain ⟨t, ⟨i⟩, -⟩ := hX a.out inferInstance
    refine ⟨t, ?_⟩
    rw [← SimpleClass.mk_out a]
    exact (SimpleClass.mk_eq_mk_iff _ _).mpr ⟨i.symm⟩
  refine ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, ?_, fun s t => ?_, fun s t => ?_⟩
  · obtain ⟨i⟩ := hout 0
    exact ⟨i ≪≫ j0⟩
  · obtain ⟨i⟩ := hout (s + t)
    obtain ⟨is⟩ := hout s
    obtain ⟨it⟩ := hout t
    obtain ⟨j⟩ := h3 s t
    exact ⟨i ≪≫ j ≪≫ (is ⊗ᵢ it).symm⟩
  · have h := congrFun (congrFun (sMatrix_eq_sMatrix_pivotalTwist k
      (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ))) (SimpleClass.mk (X s)))
      (SimpleClass.mk (X t))
    rw [TensorCat.sMatrix_mk_mk, h8, endScalar_smul_id k (id_nonzero _)] at h
    exact h

end Toric

end DrinfeldCenterSMatrixSanity

end TensorCat
