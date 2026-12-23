/-
Tests for the isomorphism between Chekhov–Fock algebras induced by a diffeomorphism.
-/
import Canon.Published2.QuantumTeichmuller.MappingClassIso
import Canon.QuantumTeichmuller.MappingClassAction
import Canon.Lemmas.QuantumTorus.Presentation
import Canon.Lemmas.QuantumTeichmuller.MappingClassAction
import Canon.Lemmas.QuantumTeichmuller.GraphSymmetry
import Canon.Lemmas.QuantumTeichmuller.ModularCurve

/-!
# Tests for `Published2.QuantumTeichmuller.mappingClassIso`

Throughout `φ` is the lift of a diffeomorphism to the Farey set and `T.map φ` is the image of the
triangulation `T`.

* The values on the generators (`mappingClassIso_gen`), which determine the isomorphism
  (`eq_mappingClassIso`).
* A composite of diffeomorphisms induces the composite (`mappingClassIso_mul`).
* The action of the diffeomorphism on the quantum Teichmüller space is given by these isomorphisms
  on the elements that are represented by Laurent polynomials (`apply_map_eq_mappingClassIso`).
* Example: the half-twist of the sphere with three punctures (`mappingClassIso_shift`).
* What fails: the isomorphism that inverts the generators is not the induced one
  (`exists_ne_mappingClassIso`).
-/

namespace Published2.QuantumTeichmuller.MappingClassIsoSanity

open FareySet FareySet.IdealTriangulation Skein

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] {R : Type*} [CommRing R]

/-- The generator of an edge goes to the generator of its image. -/
theorem mappingClassIso_gen [DecidableEq ι] (q : Rˣ) (φ : orderNormalizer G C)
    (T : IdealTriangulation G p cusp ι) (i : ι) (hi : T.IsInnerEdge i)
    (hi' : (T.map φ).IsInnerEdge i) :
    mappingClassIso q φ T (InnerChekhovFock.gen q T i hi) =
      InnerChekhovFock.gen q (T.map φ) i hi' := by
  refine (QuantumTorus.FractionField.mapEquiv_e _ _ _).trans ?_
  rw [innerSymmMap_single]
  rfl

/-- The values on the generators determine the isomorphism. -/
theorem eq_mappingClassIso [DecidableEq ι] (q : Rˣ) (φ : orderNormalizer G C)
    (T : IdealTriangulation G p cusp ι)
    (A : T.InnerChekhovFock R q ≃ₐ[R] (T.map φ).InnerChekhovFock R q)
    (hA : ∀ (i : ι) (hi : T.IsInnerEdge i) (hi' : (T.map φ).IsInnerEdge i),
      A (InnerChekhovFock.gen q T i hi) = InnerChekhovFock.gen q (T.map φ) i hi') :
    A = mappingClassIso q φ T := by
  refine AlgEquiv.coe_toAlgHom_injective (QuantumTorus.algHom_ext_single q T.edgeFormInner ?_)
  rintro ⟨i, hi⟩
  have hi' : (T.map φ).IsInnerEdge i := (isInnerEdge_smul_iff φ T i).2 hi
  exact (hA i hi hi').trans (mappingClassIso_gen q φ T i hi hi').symm

/-- Property: the composite of two diffeomorphisms induces the composite of the isomorphisms. -/
theorem mappingClassIso_mul (q : Rˣ) (φ ψ : orderNormalizer G C)
    (T : IdealTriangulation G p cusp ι) (x : T.InnerChekhovFock R q) :
    HEq (mappingClassIso q φ (T.map ψ) (mappingClassIso q ψ T x))
      (mappingClassIso q (φ * ψ) T x) := by
  classical
  have key : ∀ (T' : IdealTriangulation G p cusp ι), T.map (φ * ψ) = T' →
      ∀ B : T.InnerChekhovFock R q ≃ₐ[R] T'.InnerChekhovFock R q,
      (∀ (i : ι) (hi : T.IsInnerEdge i) (hi' : T'.IsInnerEdge i),
        B (InnerChekhovFock.gen q T i hi) = InnerChekhovFock.gen q T' i hi') →
      HEq (B x) (mappingClassIso q (φ * ψ) T x) := by
    rintro _ rfl B hB
    rw [eq_mappingClassIso q (φ * ψ) T B hB]
  refine key ((T.map ψ).map φ) (mul_smul φ ψ T)
    ((mappingClassIso q ψ T).trans (mappingClassIso q φ (T.map ψ))) fun i hi hi' => ?_
  have hi'' : (T.map ψ).IsInnerEdge i := (isInnerEdge_smul_iff ψ T i).2 hi
  rw [AlgEquiv.trans_apply, mappingClassIso_gen q ψ T i hi hi'', mappingClassIso_gen]

/-- Link with the action on the quantum Teichmüller space: if an element of the space is represented
in the triangulation `T` by a Laurent polynomial `P`, then its image under the action of the
diffeomorphism is represented in the image of `T` by the image of `P`. -/
theorem apply_map_eq_mappingClassIso [DecidableEq ι] [IsDomain R] {q : Rˣ} {φ : orderNormalizer G C}
    {Ψ : quantumTeichmullerSpace G p cusp ι q ≃ₐ[R] quantumTeichmullerSpace G p cusp ι q}
    (hΨ : IsMappingClassAction q φ Ψ) (T : IdealTriangulation G p cusp ι)
    (x : quantumTeichmullerSpace G p cusp ι q) (P : T.InnerChekhovFock R q)
    (hx : x.1 T = QuantumTorus.toFractionField q T.edgeFormInner P) :
    (Ψ x).1 (T.map φ) =
      QuantumTorus.toFractionField q (T.map φ).edgeFormInner (mappingClassIso q φ T P) := by
  obtain ⟨A, hA, hΨ⟩ := hΨ
  rw [hΨ, hx]
  have h : (A T).toAlgHom.comp (QuantumTorus.toFractionField q T.edgeFormInner) =
      (QuantumTorus.toFractionField q (T.map φ).edgeFormInner).comp
        (mappingClassIso q φ T).toAlgHom := by
    refine QuantumTorus.algHom_ext_single q T.edgeFormInner ?_
    rintro ⟨i, hi⟩
    have hi' : (T.map φ).IsInnerEdge i := (isInnerEdge_smul_iff φ T i).2 hi
    exact (hA T i hi hi').trans
      (congrArg (QuantumTorus.toFractionField q (T.map φ).edgeFormInner)
        (mappingClassIso_gen q φ T i hi hi').symm)
  exact AlgHom.congr_fun h P

/-- Non-example: the isomorphism that sends the generator of every edge to the inverse of the
generator of the image is not the one that the diffeomorphism induces. -/
theorem exists_ne_mappingClassIso [DecidableEq ι] [Nontrivial R] (q : Rˣ) (φ : orderNormalizer G C)
    (T : IdealTriangulation G p cusp ι) (i : ι) (hi : T.IsInnerEdge i) :
    ∃ A : T.InnerChekhovFock R q ≃ₐ[R] (T.map φ).InnerChekhovFock R q,
      (∀ (j : ι) (hj : T.IsInnerEdge j) (hj' : (T.map φ).IsInnerEdge j),
        A (InnerChekhovFock.gen q T j hj) * InnerChekhovFock.gen q (T.map φ) j hj' = 1) ∧
      A ≠ mappingClassIso q φ T := by
  have hi' : (T.map φ).IsInnerEdge i := (isInnerEdge_smul_iff φ T i).2 hi
  have key : ∀ (j : ι) (hj : T.IsInnerEdge j) (hj' : (T.map φ).IsInnerEdge j),
      (innerSymmMap φ T).trans (AddEquiv.neg _) (Pi.single (⟨j, hj⟩ : {i : ι // T.IsInnerEdge i}) 1)
        = -Pi.single (⟨j, hj'⟩ : {i : ι // (T.map φ).IsInnerEdge i}) 1 :=
    fun j hj hj' => congrArg Neg.neg (innerSymmMap_single φ T j hj)
  refine ⟨QuantumTorus.FractionField.mapEquiv ((innerSymmMap φ T).trans (AddEquiv.neg _))
    fun a b => ?_, fun j hj hj' => ?_, fun h => ?_⟩
  · refine Eq.trans ?_ (edgeFormInner_innerSymmMap φ T a b)
    simp only [AddEquiv.trans_apply, AddEquiv.neg_apply, map_neg, AddMonoidHom.neg_apply, neg_neg]
    rfl
  · refine (congrArg (· * _) ((QuantumTorus.FractionField.mapEquiv_e _ _ _).trans
      (congrArg _ (key j hj hj')))).trans ((QuantumTorus.e_neg_mul_e _).trans ?_)
    rw [edgeFormInner_apply, edgeForm_self, neg_zero, zpow_zero, Units.val_one, one_smul]
  · have h1 := AlgEquiv.congr_fun h (InnerChekhovFock.gen q T i hi)
    rw [mappingClassIso_gen q φ T i hi hi'] at h1
    have h2 := QuantumTorus.e_injective (((QuantumTorus.FractionField.mapEquiv_e _ _ _).trans
      (congrArg _ (key i hi hi'))).symm.trans h1)
    have h3 := congrFun h2 ⟨i, hi'⟩
    rw [Pi.neg_apply, Pi.single_eq_same] at h3
    omega

section Sphere

open Modular

open scoped MatrixGroups

/-- Example: on the sphere with three punctures the half-twist that exchanges two punctures sends
the generator of the edge `1` of the Farey triangulation to the generator of the edge of the image
triangulation that is the edge `2` of the Farey triangulation. -/
theorem mappingClassIso_shift (q : Rˣ) (h : thricePuncturedSphere.IsInnerEdge 1)
    (h' : (thricePuncturedSphere.map (⟨MulAction.toPerm shift,
      toPerm_mem_orderNormalizer_sanov shift⟩ : orderNormalizer sanov Cusp)).IsInnerEdge 1) :
    mappingClassIso q (⟨MulAction.toPerm shift, toPerm_mem_orderNormalizer_sanov shift⟩ :
        orderNormalizer sanov Cusp) thricePuncturedSphere
        (InnerChekhovFock.gen q thricePuncturedSphere 1 h) =
      InnerChekhovFock.gen q _ 1 h' ∧
    ∀ s : Sym2 Cusp, (thricePuncturedSphere.map (⟨MulAction.toPerm shift,
        toPerm_mem_orderNormalizer_sanov shift⟩ : orderNormalizer sanov Cusp)).label s = some 1 ↔
      thricePuncturedSphere.label s = some 2 := by
  refine ⟨mappingClassIso_gen q _ _ 1 h h', fun s => ?_⟩
  have hT := shift_smul_thricePuncturedSphere (toPerm_mem_orderNormalizer_sanov shift)
  change ((⟨MulAction.toPerm shift, toPerm_mem_orderNormalizer_sanov shift⟩ :
    orderNormalizer sanov Cusp) • thricePuncturedSphere).label s = some 1 ↔ _
  rw [hT, label_reindex_eq_some_iff, Equiv.swap_apply_left]

end Sphere

end Published2.QuantumTeichmuller.MappingClassIsoSanity
