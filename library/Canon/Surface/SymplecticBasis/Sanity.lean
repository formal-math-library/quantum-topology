/-
Tests for the action of mapping classes on homology and for symplectic bases.
-/
import Canon.Surface.SymplecticBasis
import Canon.Manifold.HomologyIntersectionForm.Sanity
import Canon.Surface.ToHomeoMod.Sanity
import Canon.Lemmas.Bordism.StableInvariance.Puncture
import Canon.Lemmas.Manifold.HomologyIntersectionFormMap
import Canon.Lemmas.StableMappingClass.Gluing.Existence
import Canon.Lemmas.Surface.BorderedSymplecticBasis
import Canon.Lemmas.Surface.HomologyActionForm
import Canon.Lemmas.Surface.TorusHomologyAction

/-!
# Tests for `Surface.HomeoMod.homologyAction` and `Surface.IsSymplecticBasis`

* A class acts by the map that its homeomorphism induces; classes act by composition; a class
  that holds a diffeomorphism has a symplectic matrix in a symplectic basis.
* On the torus the Dehn twist and the quarter turn act in the basis of the two circles by their
  matrices, in the order of the composition; the translations act trivially.
* Every integral matrix of determinant one is the matrix of a class of the torus, and these
  classes keep the intersection form; the kernel is the Torelli group.
* The two circles are a symplectic basis of the torus; in the other order they are one for the
  other orientation only, and their image under a twist is one again.
* In every genus there is a surface with one boundary circle and a symplectic basis, in which all
  mapping classes have symplectic matrices; in genus two a basis of dual pairs that is not
  symplectic.
* The conditions on the pairs of basis vectors, spelled out; a basis of the homology of the line
  is not symplectic.
-/

noncomputable section

namespace Surface.SymplecticBasisSanity

open scoped Manifold ContDiff
open CategoryTheory AlgebraicTopology

universe u

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  (o : Manifold.Orientation I S) {g : ℕ}

/-- A class acts by the map that a representative induces. -/
theorem homologyAction_mk (f : homeoGroup o (∅ : Set S)) :
    HomeoMod.homologyAction o (QuotientGroup.mk f) =
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom ((f : S ≃ₜ S) : C(S, S)))).hom :=
  rfl

/-- With marked points the action is that of the class without them. -/
theorem homologyAction_forget {P : Set S} (φ : HomeoMod o P) :
    HomeoMod.homologyAction o (HomeoMod.forget o P φ) = HomeoMod.homologyAction o φ := by
  induction φ using QuotientGroup.induction_on with | H f => rfl

/-- **The classes from the boundary are fixed**, so every class induces an endomorphism of
`H₁(S; ℤ)` modulo them, the homology of the closed surface when `S` is a compact surface. -/
theorem homologyAction_boundary {P : Set S} (φ : HomeoMod o P)
    (x : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of (I.boundary S))) :
    HomeoMod.homologyAction o φ
        ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).hom x) =
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).hom x := by
  induction φ using QuotientGroup.induction_on with | H f => ?_
  have e : TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(I.boundary S, S)) ≫
      TopCat.ofHom ((f : S ≃ₜ S) : C(S, S)) =
        TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(I.boundary S, S)) :=
    TopCat.hom_ext <| ContinuousMap.ext fun z => f.2.2.1 z.1 z.2
  change ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)) ≫
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
      (TopCat.ofHom ((f : S ≃ₜ S) : C(S, S))))).hom x = _
  rw [← Functor.map_comp, e]

/-- The kernel is the Torelli group: a class of diffeomorphisms lies in it exactly when it acts
trivially. -/
theorem mem_torelliGroup_iff_homologyAction_eq_one [IsManifold I ∞ S]
    (φ : Mod o (∅ : Set S)) :
    φ ∈ torelliGroup o ↔ HomeoMod.homologyAction o (Mod.toHomeoMod o ∅ φ) = 1 :=
  Mod.mem_torelliGroup_iff_toHomeoMod o φ

/-- A product acts by the composite, the right factor first. -/
theorem homologyAction_mul_apply (φ ψ : HomeoMod o (∅ : Set S))
    (x : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of S)) :
    HomeoMod.homologyAction o (φ * ψ) x =
      HomeoMod.homologyAction o φ (HomeoMod.homologyAction o ψ x) := by
  rw [map_mul]
  rfl

omit [FiniteDimensional ℝ E] in
/-- **The values on a symplectic basis**: `1` at `(a_i, b_i)`, `-1` at `(b_i, a_i)`, and zero at
the other pairs. -/
theorem isSymplecticBasis_values {b : Module.Basis (Fin g ⊕ Fin g) ℤ
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of S))} (h : IsSymplecticBasis o b)
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of S))}
    (hQ : Manifold.IsHomologyIntersectionForm o Q) (i j : Fin g) :
    Q (b (.inl i)) (b (.inr j)) = (if i = j then 1 else 0) ∧
      Q (b (.inr i)) (b (.inl j)) = (if i = j then -1 else 0) ∧
      Q (b (.inl i)) (b (.inl j)) = 0 ∧ Q (b (.inr i)) (b (.inr j)) = 0 := by
  obtain ⟨Q', hQ', h⟩ := h
  rw [Manifold.HomologyIntersectionFormTest.unique hQ hQ', h, h, h, h]
  simp [Matrix.J, Matrix.one_apply, apply_ite Neg.neg]

omit [FiniteDimensional ℝ E] in
/-- A manifold with a symplectic basis of its first homology has dimension two. -/
theorem finrank_eq_two {b : Module.Basis (Fin g ⊕ Fin g) ℤ
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of S))} (h : IsSymplecticBasis o b) :
    Module.finrank ℝ E = 2 := by
  obtain ⟨Q, hQ, -⟩ := h
  exact Manifold.HomologyIntersectionFormTest.finrank_eq hQ

end General

section Diffeomorph

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {o : Manifold.Orientation I S} {g : ℕ}

/-- A class that holds a diffeomorphism keeps the intersection form: in a symplectic basis its
matrix is symplectic. -/
theorem toMatrix_homologyAction_mem_symplecticGroup
    {b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (hb : IsSymplecticBasis o b) (f : homeoGroup o (∅ : Set S)) (d : S ≃ₘ^∞⟮I, I⟯ S)
    (hd : o.Preserves o d) (he : ⇑d = ⇑(f : S ≃ₜ S)) :
    LinearMap.toMatrix b b (HomeoMod.homologyAction o (QuotientGroup.mk f)) ∈
      Matrix.symplecticGroup (Fin g) ℤ := by
  obtain ⟨Q, hQ, hval⟩ := hb
  set L := HomeoMod.homologyAction o (QuotientGroup.mk f) with hL
  have h : Q.comp L L = Q := LinearMap.ext₂ fun x y => by
    have hc : ((f : S ≃ₜ S) : C(S, S)) = ⟨d, d.continuous⟩ :=
      ContinuousMap.ext fun z => (congrFun he z).symm
    rw [LinearMap.BilinForm.comp_apply, hL, homologyAction_mk, hc]
    exact hQ.apply_map_diffeomorph hQ d hd x y
  have hG : LinearMap.BilinForm.toMatrix b Q = -Matrix.J (Fin g) ℤ := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, hval, Matrix.neg_apply]
  have hm := LinearMap.BilinForm.toMatrix_comp b b Q L L
  rw [h, hG] at hm
  rw [SymplecticGroup.mem_iff']
  simpa [Matrix.mul_neg, Matrix.neg_mul] using hm.symm

end Diffeomorph

section Form

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  {o : Manifold.Orientation I S} {P : Set S}

/-- **Mapping classes keep the intersection form**, whether or not they hold a diffeomorphism. -/
theorem form_homologyAction {Q : LinearMap.BilinForm ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q) (φ : HomeoMod o P) (x y) :
    Q (HomeoMod.homologyAction o φ x) (HomeoMod.homologyAction o φ y) = Q x y :=
  HomeoMod.apply_homologyAction hQ φ x y

end Form

section Bordered

/-- **The surfaces of the source**: for every genus `g` there is an oriented surface with one
boundary circle whose first homology has a symplectic basis, and there all mapping classes, with or
without marked points, have symplectic matrices. -/
theorem exists_isSymplecticBasis_bordered (g : ℕ) :
    ∃ (W : BordismB (BordismB.ClosedOrientedManifold.empty 1) BordismB.circle)
      (b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W.carrier))),
      IsOfType W.carrier g 1 0 ∧ IsSymplecticBasis W.orientation b ∧
        ∀ (P : Set W.carrier) (φ : HomeoMod W.orientation P),
          LinearMap.toMatrix b b (HomeoMod.homologyAction W.orientation φ) ∈
            Matrix.symplecticGroup (Fin g) ℤ := by
  obtain ⟨W, -, hW⟩ := StableMappingClass.exists_isOfType_one_circle g
  obtain ⟨p⟩ : Nonempty BordismB.circle.carrier := ⟨(1 : Circle)⟩
  obtain ⟨b, hb⟩ := hW.exists_isSymplecticBasis W.orientation (W.outEnd_mem_boundary p)
  exact ⟨W, b, hW, hb, fun P φ => HomeoMod.toMatrix_homologyAction_mem_symplecticGroup hb φ⟩

/-- Adding one vector of a basis to another gives a basis. -/
theorem exists_basis_add {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (c : Module.Basis ι R V) {i j : ι} (hij : i ≠ j) :
    ∃ b : Module.Basis ι R V, b i = c i + c j ∧ ∀ x, x ≠ i → b x = c x := by
  have h : c.coord i (c j) = 0 := by simp [hij.symm]
  refine ⟨c.map (LinearEquiv.transvection h), ?_, fun x hx => ?_⟩
  · simp [LinearMap.transvection.apply]
  · simp [LinearMap.transvection.apply, hx]

/-- **Dual pairs are not enough**: on a surface of genus two there is a basis
`(a₁ + a₂, a₂, b₁, b₂)` of the first homology whose vectors have the intersection number `1` at the
two pairs with the same index, and which is not symplectic, as `(a₁ + a₂) · b₂` is `1` too. -/
theorem exists_dual_pairs_not_isSymplecticBasis :
    ∃ (W : BordismB (BordismB.ClosedOrientedManifold.empty 1) BordismB.circle)
      (b : Module.Basis (Fin 2 ⊕ Fin 2) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W.carrier))),
      IsOfType W.carrier 2 1 0 ∧
        (∃ Q, Manifold.IsHomologyIntersectionForm W.orientation (k := 1) Q ∧
          ∀ i, Q (b (.inl i)) (b (.inr i)) = 1) ∧ ¬ IsSymplecticBasis W.orientation b := by
  obtain ⟨W, c, hW, hc, -⟩ := exists_isSymplecticBasis_bordered 2
  obtain ⟨Q, hQ, -⟩ := id hc
  have hv := isSymplecticBasis_values W.orientation hc hQ
  obtain ⟨b, h0, h1⟩ := exists_basis_add c (i := .inl 0) (j := .inl 1) (by simp)
  refine ⟨W, b, hW, ⟨Q, hQ, fun i => ?_⟩, fun h => ?_⟩
  · rw [h1 (.inr i) (by simp)]
    fin_cases i
    · change Q (b (.inl 0)) (c (.inr 0)) = 1
      rw [h0, map_add, LinearMap.add_apply, (hv 0 0).1, (hv 1 0).1]
      rfl
    · change Q (b (.inl 1)) (c (.inr 1)) = 1
      rw [h1 _ (by simp), (hv 1 1).1]
      rfl
  · have e := (isSymplecticBasis_values W.orientation h hQ 0 1).1
    rw [h0, h1 _ (by simp), map_add, LinearMap.add_apply, (hv 0 1).1, (hv 1 1).1] at e
    exact absurd e (by decide)

end Bordered

section Line

/-- No basis of the homology of the real line is symplectic. -/
theorem not_isSymplecticBasis_real (o : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ) {g : ℕ}
    (b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ℝ))) : ¬ IsSymplecticBasis o b := fun h => by
  have h2 := finrank_eq_two o h
  rw [Module.finrank_self] at h2
  omega

end Line

section Torus

open Manifold Manifold.FlatTorus Surface.FlatTorusExample

/-- The Dehn twist acts on the circles by the matrix with the rows `(1, 1)` and `(0, 1)`. -/
theorem toMatrix_shear :
    LinearMap.toMatrix circleBasis circleBasis
        (HomeoMod.homologyAction (FlatTorus.orientation 2) (QuotientGroup.mk shearMember)) =
      sumMatrix dehnTwistMatrix.1 :=
  toMatrix_circleBasis_matrixContinuousMap _

/-- The quarter turn acts on the circles by the matrix with the rows `(0, -1)` and `(1, 0)`. -/
theorem toMatrix_quarterTurn :
    LinearMap.toMatrix circleBasis circleBasis
        (HomeoMod.homologyAction (FlatTorus.orientation 2) (QuotientGroup.mk quarterTurn)) =
      sumMatrix quarterMatrix.1 :=
  toMatrix_circleBasis_matrixContinuousMap _

/-- The twist after the quarter turn takes the first circle to the sum of the two circles. -/
theorem homologyAction_shear_mul_quarterTurn :
    HomeoMod.homologyAction (FlatTorus.orientation 2)
        (QuotientGroup.mk shearMember * QuotientGroup.mk quarterTurn) circleOne =
      circleOne + circleTwo := by
  rw [← circleBasis_apply.1, ← circleBasis_apply.2]
  apply circleBasis.repr.injective
  ext i
  rw [← LinearMap.toMatrix_apply circleBasis circleBasis, map_mul, LinearMap.toMatrix_mul,
    toMatrix_shear, toMatrix_quarterTurn]
  rcases i with i | i <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, sumMatrix, dehnTwistMatrix, quarterMatrix,
      Fin.eq_zero i]

/-- The action of the torus is not trivial. -/
theorem homologyAction_shear_ne_one :
    HomeoMod.homologyAction (FlatTorus.orientation 2) (QuotientGroup.mk shearMember) ≠ 1 :=
  fun h => by
  have h' := congrFun (congrFun toMatrix_shear (.inl 0)) (.inr 0)
  simp [h, sumMatrix, dehnTwistMatrix] at h'

/-- The action of the torus is onto: every integral matrix of determinant one is the matrix of a
class. -/
theorem exists_toMatrix_homologyAction (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∃ φ : HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)), LinearMap.toMatrix circleBasis circleBasis
      (HomeoMod.homologyAction (FlatTorus.orientation 2) φ) = sumMatrix M.1 :=
  ⟨QuotientGroup.mk (member (FlatTorus.matrixDiffeo M) (FlatTorus.preserves_matrixDiffeo M)),
    toMatrix_circleBasis_matrixContinuousMap _⟩

/-- A class of the torus with such a matrix keeps the intersection form. -/
theorem homologyForm_homologyAction {φ : HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))}
    (M : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (h : LinearMap.toMatrix circleBasis circleBasis
      (HomeoMod.homologyAction (FlatTorus.orientation 2) φ) = sumMatrix M.1) (i j : Fin 1 ⊕ Fin 1) :
    homologyForm (HomeoMod.homologyAction (FlatTorus.orientation 2) φ (circleBasis i))
        (HomeoMod.homologyAction (FlatTorus.orientation 2) φ (circleBasis j)) =
      homologyForm (circleBasis i) (circleBasis j) := by
  have hv : ∀ j, HomeoMod.homologyAction (FlatTorus.orientation 2) φ (circleBasis j) =
      ∑ i, sumMatrix M.1 i j • circleBasis i := fun j => by
    conv_lhs => rw [← circleBasis.sum_repr
      (HomeoMod.homologyAction (FlatTorus.orientation 2) φ (circleBasis j))]
    exact Finset.sum_congr rfl fun i _ => by rw [← h, LinearMap.toMatrix_apply]; exact int_smul_eq_zsmul _ _ _
  have hd := M.2
  rw [Matrix.det_fin_two] at hd
  rw [hv, hv]
  rcases i with i | i <;> rcases j with j | j <;> rw [Fin.eq_zero i, Fin.eq_zero j] <;>
    simp [Fintype.sum_sum_type, sumMatrix, Matrix.intCast_apply, circleBasis_apply.1,
      circleBasis_apply.2, homologyForm_self, homologyForm_circleOne_circleTwo,
      homologyForm_circleTwo_circleOne] <;>
    linarith

/-- A translation acts trivially. -/
theorem homologyAction_translation (a : FlatTorus 2) :
    HomeoMod.homologyAction (FlatTorus.orientation 2) (QuotientGroup.mk (translation a)) = 1 := by
  obtain ⟨y, rfl⟩ := proj_surjective a
  rw [homologyAction_mk]
  have hh : ((translation (proj y) : FlatTorus 2 ≃ₜ FlatTorus 2) :
      C(FlatTorus 2, FlatTorus 2)).Homotopic (ContinuousMap.id _) :=
    ⟨{ toFun := fun p => proj ((1 - (p.1 : ℝ)) • y) + p.2
       continuous_toFun :=
        ((contMDiff_proj 1).continuous.comp (((continuous_const.sub
          (continuous_subtype_val.comp continuous_fst)).smul continuous_const))).add continuous_snd
       map_zero_left := fun q => by
        show proj (((1 : ℝ) - ((0 : unitInterval) : ℝ)) • y) + q = proj y + q
        simp
       map_one_left := fun q => by
        show proj (((1 : ℝ) - ((1 : unitInterval) : ℝ)) • y) + q = q
        simp [proj_zero] }⟩
  rw [singularHomologyFunctor_map_eq_of_homotopic _ _ hh]
  exact congrArg ModuleCat.Hom.hom (CategoryTheory.Functor.map_id
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ)))
    (TopCat.of (FlatTorus 2)))

/-- **The two circles are a symplectic basis of the torus.** -/
theorem isSymplecticBasis_circleBasis :
    IsSymplecticBasis (FlatTorus.orientation 2) circleBasis :=
  ⟨homologyForm, HomologyIntersectionFormTest.torus, homologyForm_circleBasis⟩

/-- The circles in the other order are not a symplectic basis. -/
theorem not_isSymplecticBasis_swap :
    ¬ IsSymplecticBasis (FlatTorus.orientation 2) (circleBasis.reindex (Equiv.sumComm _ _)) :=
  fun h => by
  have h' := (isSymplecticBasis_values _ h HomologyIntersectionFormTest.torus 0 0).1
  simp [circleBasis_apply.1, circleBasis_apply.2, homologyForm_circleTwo_circleOne] at h'

/-- The circles are not a symplectic basis for the other orientation. -/
theorem not_isSymplecticBasis_neg :
    ¬ IsSymplecticBasis (-FlatTorus.orientation 2) circleBasis := fun h => by
  have h' := (isSymplecticBasis_values _ h HomologyIntersectionFormTest.torus_neg 0 0).1
  simp [circleBasis_apply.1, circleBasis_apply.2, homologyForm_circleOne_circleTwo] at h'

/-- For the other orientation the circles in the other order are a symplectic basis. -/
theorem isSymplecticBasis_swap_neg :
    IsSymplecticBasis (-FlatTorus.orientation 2) (circleBasis.reindex (Equiv.sumComm _ _)) := by
  refine ⟨-homologyForm, HomologyIntersectionFormTest.torus_neg, fun i j => ?_⟩
  rcases i with i | i <;> rcases j with j | j <;> rw [Fin.eq_zero i, Fin.eq_zero j] <;>
    simp [circleBasis_apply.1, circleBasis_apply.2, Matrix.J, homologyForm_self,
      homologyForm_circleOne_circleTwo, homologyForm_circleTwo_circleOne]

/-- The circle in the first direction and the sum of the two are a symplectic basis too: the
image of the basis of the circles under the Dehn twist. -/
theorem isSymplecticBasis_twisted {b : Module.Basis (Fin 1 ⊕ Fin 1) ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2)))}
    (h1 : b (.inl 0) = circleOne) (h2 : b (.inr 0) = circleOne + circleTwo) :
    IsSymplecticBasis (FlatTorus.orientation 2) b := by
  refine ⟨homologyForm, HomologyIntersectionFormTest.torus, fun i j => ?_⟩
  rcases i with i | i <;> rcases j with j | j <;> rw [Fin.eq_zero i, Fin.eq_zero j] <;>
    simp [h1, h2, Matrix.J, homologyForm_self, homologyForm_circleOne_circleTwo,
      homologyForm_circleTwo_circleOne]

/-- On the torus with every point marked the action is that of the class without marked points. -/
theorem homologyAction_forget_univ (φ : HomeoMod (FlatTorus.orientation 2)
    (Set.univ : Set (FlatTorus 2))) :
    HomeoMod.homologyAction (FlatTorus.orientation 2)
        (HomeoMod.forget (FlatTorus.orientation 2) Set.univ φ) =
      HomeoMod.homologyAction (FlatTorus.orientation 2) φ :=
  homologyAction_forget (FlatTorus.orientation 2) φ

end Torus

end Surface.SymplecticBasisSanity

end
