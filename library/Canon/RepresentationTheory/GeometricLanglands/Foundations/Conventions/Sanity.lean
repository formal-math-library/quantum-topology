import Canon.Lemmas.AffineGroup.Torsor.Trivial
import Canon.Lemmas.ComplementaryLemmas.FormalCoordinate.ChangePair
import Canon.Lemmas.ComplementaryLemmas.GroupSchemeAction.InvariantFields
import Canon.Lemmas.ComplementaryLemmas.GroupSchemeAction.LineScaling
import Canon.Lemmas.ComplementaryLemmas.GroupSchemeAction.LineTranslation
import Canon.Lemmas.ComplementaryLemmas.GroupSchemeAction.OwnPair
import Canon.Lemmas.ComplementaryLemmas.HarishChandraPair.Finite
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.AlgebraAction
import Canon.RepresentationTheory.GeometricLanglands.Foundations.Conventions
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open CategoryTheory Limits Polynomial TensorProduct

universe v u

noncomputable section

open ComplementaryLemmas.RegularFunctions HopfAlgebra LieAlgebra WithConv

namespace ComplementaryLemmas

section Structure

variable {k g K : Type*} [Field k] [LieRing g] [LieAlgebra k g] [Group K]
  {P : HarishChandraPair k g K} {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- The elements of an open subspace come from `𝔨`. -/
theorem mem_openSubspace {T : Finset P.regular.Ring} {x : g} : x ∈ openSubspace P T ↔
    ∃ ξ, (∀ f ∈ T, PointDerivation.toForm k P.regular.Ring ξ f = 0) ∧ (P.lieEquiv ξ : g) = x := by
  simp [openSubspace]

variable (P) in
/-- For finite-dimensional `𝔤` finitely many regular functions separate the elements of `𝔨`: zero is
an open subspace. -/
theorem exists_openSubspace_eq_bot [FiniteDimensional k g] : ∃ T, openSubspace P T = ⊥ := by
  classical
  let V := PointDerivation k P.regular.Ring
  let e : V ≃ₗ[k] P.lieAlgebra := P.lieEquiv.toLinearEquiv
  have : FiniteDimensional k V := e.symm.finiteDimensional
  let F : Finset P.regular.Ring → Submodule k V := fun T ↦
    ⨅ f ∈ T, LinearMap.ker ((PointDerivation.toForm k P.regular.Ring).flip f)
  obtain ⟨_, ⟨T, rfl⟩, hT⟩ :=
    (wellFounded_lt (α := Submodule k V)).has_min (Set.range F) ⟨_, ∅, rfl⟩
  have h0 : F T = ⊥ := (Submodule.eq_bot_iff _).2 fun ξ hξ ↦ PointDerivation.ext fun f ↦ by
    have hle : F (insert f T) ≤ F T :=
      le_iInf₂ fun f' hf' ↦ iInf₂_le f' (Finset.mem_insert_of_mem hf')
    have heq : F (insert f T) = F T := hle.eq_of_not_lt (hT _ ⟨_, rfl⟩)
    have hf : F (insert f T) ≤ LinearMap.ker ((PointDerivation.toForm k P.regular.Ring).flip f) :=
      iInf₂_le f (Finset.mem_insert_self f T)
    exact (hf (heq ▸ hξ)).trans (by rw [map_zero, LinearMap.zero_apply])
  exact ⟨T, (congrArg (Submodule.map _) h0).trans (Submodule.map_bot _)⟩

/-- For finite-dimensional `𝔤` the anchor of a formally free and transitive action is bijective. -/
theorem IsFormallyFreeTransitive.bijective_anchor [FiniteDimensional k g] {a : GKAction P A}
    (h : IsFormallyFreeTransitive a) : Function.Bijective a.anchor := by
  classical
  obtain ⟨T, hT⟩ := exists_openSubspace_eq_bot P
  obtain ⟨s, hs⟩ := h.embedding T
  have hs' : ∀ x, (∀ f ∈ s, a.anchor x f = 0) → x = 0 := fun x hx ↦ by
    obtain ⟨y, rfl⟩ := hs x hx
    have h0 : (openSubspace P T).subtype = 0 := LinearMap.ext fun ξ ↦
      (Submodule.eq_bot_iff _).1 hT _ ξ.2
    rw [h0, LinearMap.lTensor_zero, LinearMap.zero_apply]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ hs' x fun f _ ↦ by rw [hx]; rfl, fun D ↦ ?_⟩
  obtain ⟨x, hx⟩ := h.dense D s
  refine ⟨x, Derivation.ext fun f ↦ ?_⟩
  obtain ⟨y, hy⟩ := h.dense D (insert f s)
  have e : x = y := sub_eq_zero.1 <| hs' _ fun f' hf' ↦ by
    rw [map_sub, Derivation.sub_apply, hx f' hf', hy f' (Finset.mem_insert_of_mem hf'), sub_self]
  rw [e, hy f (Finset.mem_insert_self f s)]

/-- On a scheme of finite type an action with bijective anchor is formally free and transitive. -/
theorem isFormallyFreeTransitive_of_bijective [Algebra.FiniteType k A] {a : GKAction P A}
    (h : Function.Bijective a.anchor) : IsFormallyFreeTransitive a where
  dense D s := (h.2 D).imp fun x hx f _ ↦ by rw [hx]
  embedding T := by
    obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
    refine ⟨s, fun x hx ↦ ?_⟩
    have h0 : a.anchor x = 0 := Derivation.ext_of_adjoin_eq_top _ hs fun f hf ↦ hx f hf
    rw [h.1 (h0.trans (map_zero _).symm)]
    exact zero_mem _

/-- The values of the map of functions on pairs of points of a fibre. -/
theorem torsorMap_tmul {K A B : Type*} [CommRing A] [CommRing B] [Algebra B A]
    (σ : K → (A →ₐ[B] A)) (a b : A) (κ : K) :
    Algebra.TensorProduct.torsorMap σ (a ⊗ₜ b) κ = a * σ κ b :=
  Algebra.TensorProduct.productMap_apply_tmul _ _ _ _

/-- The projection of an `(𝔩, P)`-structure is injective on functions. -/
theorem proj_injective (s : LPStructure P A B) : Function.Injective s.proj := by
  let _ := s.proj.toRingHom.toAlgebra
  have := s.faithfullyFlat
  exact FaithfulSMul.algebraMap_injective B A

/-- The functions on the base of an `(𝔩, P)`-structure are the invariant functions. -/
theorem mem_range_proj_iff (s : LPStructure P A B) (f : A) :
    f ∈ s.proj.range ↔ ∀ κ, s.action.groupAction κ f = f := by
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨b, rfl⟩ κ
    exact s.fibrewise κ b
  · let _ := s.proj.toRingHom.toAlgebra
    have := s.faithfullyFlat
    refine (Algebra.IsEffective.of_faithfullyFlat B A f).1
      (sub_eq_zero.2 (s.torsor.1 (funext fun κ ↦ ?_)))
    refine (torsorMap_tmul _ f 1 κ).trans (.trans ?_ (torsorMap_tmul _ 1 f κ).symm)
    rw [map_one, mul_one, one_mul]
    exact (hf κ).symm

/-- All functions on a finite group with values in a vector space are regular. -/
theorem RegularFunctions.valued_eq_top {k K : Type*} [Field k] [Group K] [Finite K]
    (S : RegularFunctions k K) (V : Type*) [AddCommGroup V] [Module k V] : S.valued V = ⊤ := by
  classical
  have := Fintype.ofFinite K
  refine eq_top_iff.2 fun φ _ ↦ ?_
  have e : φ = ∑ κ, fun κ' ↦ (Pi.single κ 1 : K → k) κ' • φ κ := funext fun κ' ↦ by
    rw [Finset.sum_apply, Finset.sum_eq_single κ' (fun κ _ h ↦ by simp [h.symm]) (by simp)]
    simp
  rw [e]
  refine sum_mem fun κ _ ↦ ?_
  obtain ⟨f, hf⟩ := S.exists_eval_eq (Pi.single κ (1 : k))
  exact Submodule.subset_span ⟨f, φ κ, funext fun κ' ↦ by rw [hf]⟩

end Structure

section Finite

variable {k g K A B : Type*} [Field k] [LieRing g] [LieAlgebra k g] [Group K] [Finite K]
  [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] {P : HarishChandraPair k g K}

/-- An action of the pair of a finite group. -/
def gkActionOfFinite (α : g →ₗ⁅k⁆ Derivation k A A) (σ : K →* (A ≃ₐ[k] A))
    (hσ : ∀ κ ξ f, α ((P.Ad κ : Module.End k g) ξ) f = σ κ (α ξ ((σ κ).symm f))) :
    GKAction P A where
  vectorField := α
  groupAction := σ
  isAlgebraic :=
    { locallyFinite v := ⟨Submodule.span k (Set.range fun κ ↦ σ κ v),
        Submodule.subset_span ⟨1, by simp⟩, FiniteDimensional.span_of_finite k (Set.finite_range _),
        fun κ ↦ Submodule.span_le.mpr fun _ ⟨κ', h⟩ ↦ Submodule.subset_span
          ⟨κ * κ', (congrArg (· v) (map_mul σ κ κ')).trans (congrArg (σ κ) h)⟩⟩
      hasDerivative := P.regular.hasDerivative_of_finite _ <| by
        rw [map_zero]
        exact congrArg (fun D : Derivation k A A ↦ (D : A →ₗ[k] A)) (map_zero α) }
  vectorField_Ad := hσ

/-- A torsor under a finite group, with an action of the pair whose anchor is bijective. -/
def lpStructureOfFinite [Algebra.FiniteType k A] (a : GKAction P A)
    (π : B →ₐ[k] A) (hπ : ∀ κ b, a.groupAction κ (π b) = π b)
    (hflat : letI := π.toRingHom.toAlgebra; Module.FaithfullyFlat B A)
    (htorsor : letI := π.toRingHom.toAlgebra
      Function.Bijective (Algebra.TensorProduct.torsorMap fun κ ↦
        ({ (a.groupAction κ : A →ₐ[k] A) with commutes' := hπ κ } : A →ₐ[B] A)))
    (ha : Function.Bijective a.anchor) : LPStructure P A B where
  proj := π
  action := a
  fibrewise := hπ
  faithfullyFlat := hflat
  torsor := ⟨htorsor.1, htorsor.2.range_eq.trans
    (congrArg (fun W : Submodule k (K → A) ↦ (W : Set (K → A)))
      (P.regular.valued_eq_top A)).symm⟩
  formallyFreeTransitive := isFormallyFreeTransitive_of_bijective ha

end Finite

section AffineGroup

variable {k K : Type*} [Field k] [Group K] {S : RegularFunctions k K}

/-- An algebraic action of an affine group on an affine scheme is an action of the pair of its Lie
algebra and the group: the vector fields are the derivative of the action. -/
def gkActionOfAlgebraic {A : Type*} [CommRing A] [Algebra k A] {σ : K →* (A ≃ₐ[k] A)}
    {b : PointDerivation k S.Ring → Module.End k A}
    (h : S.IsAlgebraic ((AlgEquiv.toLinearMapHom k A).comp σ) b) : GKAction S.ownPair A where
  vectorField := h.vectorField
  groupAction := σ
  isAlgebraic := by
    have e : S.IsAlgebraic ((AlgEquiv.toLinearMapHom k A).comp σ)
        fun ξ ↦ (h.vectorField ξ : A →ₗ[k] A) := by simpa only [h.vectorField_apply] using h
    exact e
  vectorField_Ad κ ξ f := by
    obtain ⟨f, rfl⟩ := (σ κ).surjective f
    have e (η : PointDerivation k S.Ring) (f : A) : h.vectorField η f = b η f :=
      LinearMap.congr_fun (h.vectorField_apply η) f
    rw [AlgEquiv.symm_apply_apply]
    exact (e _ _).trans ((h.apply_derivative κ ξ f).symm.trans (congrArg (σ κ) (e ξ f).symm))

variable (S) (V : Type*) [AddCommGroup V] [Module k V]

/-- A tensor `v ⊗ f` as the function `κ ↦ f(κ) v` on the group. -/
def RegularFunctions.vectorFunction : V ⊗[k] S.Ring →ₗ[k] K → V :=
  TensorProduct.lift <| LinearMap.mk₂ k (fun v f κ ↦ S.eval κ f • v)
    (fun v w _ ↦ funext fun _ ↦ smul_add _ v w) (fun c v _ ↦ funext fun _ ↦ smul_comm _ c v)
    (fun v f h ↦ funext fun _ ↦ (congrArg (· • v) (map_add _ f h)).trans (add_smul _ _ v))
    (fun c v f ↦ funext fun _ ↦ (congrArg (· • v) (map_smul _ c f)).trans (smul_assoc c _ v))

/-- A regular function with values in `V` comes from one tensor only. -/
theorem RegularFunctions.vectorFunction_injective : Function.Injective (S.vectorFunction V) := by
  classical
  let b := Module.Basis.ofVectorSpace k V
  have key (t : V ⊗[k] S.Ring) (i) (κ : K) : b.coord i (S.vectorFunction V t κ) =
      S.eval κ (TensorProduct.equivFinsuppOfBasisLeft b t i) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t u ht hu => simp only [map_add, Pi.add_apply, Finsupp.add_apply, ht, hu]
    | tmul v f => simp [vectorFunction, mul_comm]
  refine (injective_iff_map_eq_zero _).2 fun t ht ↦
    (TensorProduct.equivFinsuppOfBasisLeft b).map_eq_zero_iff.1 (Finsupp.ext fun i ↦
      Ring.ext fun κ ↦ (key t i κ).symm.trans ?_)
  rw [ht]
  exact (map_zero _).trans (map_zero _).symm

/-- The regular functions with values in `V` are those of tensors. -/
theorem RegularFunctions.range_vectorFunction :
    Set.range (S.vectorFunction V) = S.valued V := by
  rw [← LinearMap.coe_range, LinearMap.range_eq_map, ← TensorProduct.span_tmul_eq_top,
    Submodule.map_span, valued]
  congr 2
  ext φ
  constructor
  · rintro ⟨_, ⟨v, f, rfl⟩, rfl⟩
    exact ⟨f, v, rfl⟩
  · rintro ⟨f, v, rfl⟩
    exact ⟨_, ⟨v, f, rfl⟩, rfl⟩

variable {V} in
/-- A comodule over the regular functions is a representation by these functions. -/
theorem points_eq_vectorFunction (Q : RightComodule k S.Ring V) (κ : K) (v : V) :
    ComoduleDerivative.points Q (S.points κ) v = S.vectorFunction V (Q.coact v) κ := by
  change TensorProduct.rid k V (LinearMap.lTensor V _ (Q.coact v)) = _
  induction Q.coact v using TensorProduct.induction_on with
  | zero => simp
  | add t u ht hu => simp only [map_add, Pi.add_apply, ht, hu]
  | tmul w f => rfl

end AffineGroup

section Torsor

variable {k l K A B : Type*} [Field k] [LieRing l] [LieAlgebra k l] [Group K] [CommRing A]
  [Algebra k A] [CommRing B] [Algebra k B] [i : Algebra B A] [IsScalarTower k B A]
  {P : HarishChandraPair k l K} {Q : RightComodule k P.regular.Ring A} {hQ : Q.IsAlgebraCoaction}

/-- On a torsor the function `κ ↦ a κ(b)` on pairs of points of a fibre is that of the tensor that
the shear map gives. -/
theorem torsorMap_eq_vectorFunction (hB : hQ.IsTorsor B) {σ : K → (A →ₐ[B] A)}
    (hσ : ∀ κ f, σ κ f = P.regular.vectorFunction A (Q.coact f) κ) :
    ⇑(Algebra.TensorProduct.torsorMap σ) =
      P.regular.vectorFunction A ∘ hQ.relShear hB.isInvariantOver := by
  have hmul (a : A) (t : A ⊗[k] P.regular.Ring) (κ : K) :
      P.regular.vectorFunction A (a ⊗ₜ 1 * t) κ = a * P.regular.vectorFunction A t κ := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t u ht hu => simp only [mul_add, map_add, Pi.add_apply, ht, hu]
    | tmul b f => simp [RegularFunctions.vectorFunction]
  funext t κ
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t u ht hu => simp only [map_add, Pi.add_apply, Function.comp_apply, ht, hu]
  | tmul a b =>
    rw [torsorMap_tmul, hσ, Function.comp_apply, RightComodule.IsAlgebraCoaction.relShear_tmul,
      hmul]

/-- On a torsor the functions on pairs of points of a fibre are the regular functions on the group
with values in the functions on the torsor. -/
theorem injective_torsorMap_and_range_eq (hB : hQ.IsTorsor B) {j : Algebra B A} (hj : j = i)
    {σ : K → (A →ₐ[B] A)} (hσ : ∀ κ f, σ κ f = P.regular.vectorFunction A (Q.coact f) κ) :
    Function.Injective (Algebra.TensorProduct.torsorMap σ) ∧
      Set.range (Algebra.TensorProduct.torsorMap σ) = P.regular.valued A := by
  subst hj
  rw [torsorMap_eq_vectorFunction hB hσ, Set.range_comp,
    hB.bijective_relShear.surjective.range_eq, Set.image_univ,
    RegularFunctions.range_vectorFunction]
  exact ⟨(P.regular.vectorFunction_injective A).comp hB.bijective_relShear.injective, rfl⟩

/-- A torsor under the group, with an action of the pair that extends that of the group and is
formally free and transitive, is an `(𝔩, P)`-structure. -/
def lpStructureOfTorsor (hB : hQ.IsTorsor B) (a : GKAction P A)
    (ha : ∀ κ f, a.groupAction κ f = P.regular.vectorFunction A (Q.coact f) κ)
    (hfree : IsFormallyFreeTransitive a) : LPStructure P A B where
  proj := IsScalarTower.toAlgHom k B A
  action := a
  fibrewise κ b := by
    refine (ha κ _).trans ?_
    rw [IsScalarTower.coe_toAlgHom', hB.isInvariantOver b]
    simp [RegularFunctions.vectorFunction]
  faithfullyFlat := by
    convert hB.faithfullyFlat
    exact Algebra.algebra_ext _ _ fun _ ↦ rfl
  torsor := by
    have hj : (IsScalarTower.toAlgHom k B A).toRingHom.toAlgebra = i :=
      Algebra.algebra_ext _ _ fun _ ↦ rfl
    exact injective_torsorMap_and_range_eq hB hj fun κ f ↦ ha κ f
  formallyFreeTransitive := hfree

end Torsor

section Point

variable {k K : Type u} [Field k] [Group K] (S : RegularFunctions k K)

/-- The translations of an affine group, with the invariant vector fields. -/
def translationAction : GKAction S.ownPair S.Ring where
  vectorField := GroupSchemeAction.vectorField (isAlgebraCoaction_regular k S.Ring)
  groupAction := (GroupSchemeAction.automorphisms (isAlgebraCoaction_regular k S.Ring)).comp
    S.points
  isAlgebraic := RegularFunctions.isAlgebraic_automorphisms (isAlgebraCoaction_regular k S.Ring)
  vectorField_Ad κ :=
    GroupSchemeAction.vectorField_adjoint (isAlgebraCoaction_regular k S.Ring) (S.points κ)

/-- The vector fields on an affine group are the combinations of the invariant ones, in the limit
over the finite sets of functions. -/
theorem isFormallyFreeTransitive_translationAction :
    IsFormallyFreeTransitive (translationAction S) := by
  refine ⟨GroupSchemeAction.exists_combination_eq, fun T ↦ ?_⟩
  have e : openSubspace S.ownPair T =
      ⨅ f ∈ T, LinearMap.ker ((PointDerivation.toForm k S.Ring).flip f) := by
    ext ξ
    rw [mem_openSubspace]
    simp only [Submodule.mem_iInf, LinearMap.mem_ker]
    exact ⟨fun ⟨_, h, e⟩ ↦ e ▸ h, fun h ↦ ⟨ξ, h, rfl⟩⟩
  rw [e]
  exact GroupSchemeAction.exists_finset_mem_range T

/-- **An affine group is an `(𝔩, P)`-structure on the point**, for its Lie algebra `𝔩` and
itself. -/
def groupStructure : LPStructure S.ownPair S.Ring k :=
  lpStructureOfTorsor (isTorsor_regular k S.Ring) (translationAction S)
    (points_eq_vectorFunction S (.self k S.Ring)) (isFormallyFreeTransitive_translationAction S)

end Point

namespace FormalCoordinate

variable (k : Type u) [Field k] [Infinite k]

/-- The vector fields of the derivations of `k⟦t⟧` and the changes of the coordinate `t` act on the
space of formal coordinate systems of the affine line. -/
def changeAction : GKAction (changePair k) (LineRing k) where
  vectorField := lineAction k
  groupAction := changeAutomorphisms k
  isAlgebraic := by
    have e : (fun ξ ↦ (lineAction k (lieOfChange k ξ) : LineRing k →ₗ[k] LineRing k)) =
        fun ξ ↦ ↑(GroupSchemeAction.vectorField (isAlgebraCoaction_changeComodule k) ξ) :=
      funext fun ξ ↦ congrArg _ (lineAction_lieOfChange k ξ)
    exact e ▸ RegularFunctions.isAlgebraic_automorphisms (isAlgebraCoaction_changeComodule k)
  vectorField_Ad x v f := DFunLike.congr_fun (lineAction_equivariant k x v) f

/-- Each vector field on the space of formal coordinate systems is a limit of combinations of those
of the derivations of `k⟦t⟧`, and these have the right topology. -/
theorem isFormallyFreeTransitive_changeAction : IsFormallyFreeTransitive (changeAction k) := by
  classical
  refine ⟨exists_lineCombination_eq, fun (T : Finset (changeFunctions k).Ring) ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_lieChange_eq_of_forall (T.image (changeEquiv k).symm)
  have hT (v : Derivation k (PowerSeries k) (PowerSeries k))
      (hv : ∀ n < N, PowerSeries.coeff n (v PowerSeries.X) = 0) :
      v ∈ openSubspace (changePair k) T := by
    obtain ⟨ξ, hξ, h0⟩ := hN v hv
    let η : PointDerivation k (changeFunctions k).Ring := PointDerivation.map (changeEquiv k).symm ξ
    have h1 : ∀ f ∈ T, PointDerivation.toForm k (changeFunctions k).Ring η f = 0 :=
      fun f hf ↦ h0 _ (Finset.mem_image_of_mem _ hf)
    have h2 : lieOfChange k η = v := (lieOfChange_map_symm k ξ).trans hξ
    exact mem_openSubspace.2 ⟨η, h1, h2⟩
  exact ⟨(Finset.range N).image fun n ↦ PowerSeries.coeff n (frame k), fun x hx ↦
    mem_range_lTensor_of_forall_eq_zero hT fun n hn ↦
      hx _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hn))⟩

/-- **The formal coordinate systems of the affine line** are an `(𝔩, P)`-structure on it, for the
derivations `𝔩` of `k⟦t⟧` and the group `P` of changes of the coordinate `t`. -/
def coordinateStructure : LPStructure (changePair k) (LineRing k) k[X] :=
  lpStructureOfTorsor
    (GroupSchemeAction.isTorsor_corestrict (isTorsor_lineComodule k) (changeEquiv k))
    (changeAction k) (points_eq_vectorFunction (changeFunctions k) (changeComodule k))
    (isFormallyFreeTransitive_changeAction k)

end FormalCoordinate

end ComplementaryLemmas

namespace LieAlgebra.GKAction

/-- The action of the additive group on the affine line by translations. -/
def lineTranslationAction : GKAction (additive ℚ).ownPair ℚ[X] :=
  ComplementaryLemmas.gkActionOfAlgebraic isAlgebraic_lineTranslate

/-- The vector fields of the translations are the multiples of `d/dX`. -/
theorem lineTranslationAction_vectorField (ξ : PointDerivation ℚ (additive ℚ).Ring) (f : ℚ[X]) :
    lineTranslationAction.vectorField ((additive ℚ).ownPair.lieEquiv ξ) f =
      additiveLieEquiv ℚ ξ • derivative f :=
  LinearMap.congr_fun (isAlgebraic_lineTranslate.vectorField_apply ξ) f

/-- The action of the multiplicative group on the affine line by scalings. -/
def lineScalingAction : GKAction (units ℚ).ownPair ℚ[X] :=
  ComplementaryLemmas.gkActionOfAlgebraic isAlgebraic_lineScale

/-- The vector fields of the scalings are the multiples of `X d/dX`. -/
theorem lineScalingAction_vectorField (ξ : PointDerivation ℚ (units ℚ).Ring) (f : ℚ[X]) :
    lineScalingAction.vectorField ((units ℚ).ownPair.lieEquiv ξ) f =
      unitsLieEquiv ℚ ξ • eulerOp 0 f :=
  LinearMap.congr_fun (isAlgebraic_lineScale.vectorField_apply ξ) f

end LieAlgebra.GKAction

end

namespace ConventionsSanity

/-- Hypothesis (*) fails for `ℓ = 0`: `H⁰(G_k, ℤ/0ℤ) = ℤ` is infinite.
Catalogue: rt-def-standing-hypothesis-base-field-k. -/
theorem not_hasFiniteModPowGaloisCohomology_zero (k : Type u) [Field k] :
    ¬ Field.HasFiniteModPowGaloisCohomology k 0 := by
  intro h
  have h0 := h ⊥ inferInstance 0 1
  let A := TopRep.of (ContRepresentation.trivial (ULift.{u} (ZMod (0 ^ 1)))
    (AlgebraicClosure k ≃ₐ[(⊥ : IntermediateField k (AlgebraicClosure k))] AlgebraicClosure k)
    (ULift.{u} (ZMod (0 ^ 1))))
  have e := (ContinuousCohomology.zeroIso A).toContinuousLinearEquiv.toLinearEquiv.toEquiv
  have : Finite A.ρ.invariants := Finite.of_equiv _ e
  have hinv : ∀ v : ULift.{u} (ZMod (0 ^ 1)), v ∈ A.ρ.invariants := fun v g => rfl
  have : Finite (ULift.{u} (ZMod (0 ^ 1))) := Finite.of_injective
    (fun v => (⟨v, hinv v⟩ : A.ρ.invariants)) (fun a b hab => congrArg Subtype.val hab)
  have : Infinite (ZMod (0 ^ 1)) := inferInstanceAs (Infinite ℤ)
  have : Infinite (ULift.{u} (ZMod (0 ^ 1))) :=
    Infinite.of_injective ULift.up (fun _ _ h => congrArg ULift.down h)
  exact not_finite (ULift.{u} (ZMod (0 ^ 1)))

/-- Homology in `TopModuleCat` of a short complex with finite middle term is finite. (Helper.) -/
theorem finite_homology_topModuleCat {R : Type*} [Ring R] [TopologicalSpace R]
    (S : ShortComplex (TopModuleCat R)) [Finite S.X₂] : Finite S.homology := by
  let F := forget (TopModuleCat R)
  have : Finite (F.obj (TopModuleCat.ker S.g)) :=
    Finite.of_injective (fun x : S.g.hom.ker => (x : S.X₂)) Subtype.val_injective
  have e₁ : TopModuleCat.ker S.g ≅ S.cycles :=
    (S.cyclesIsKernel.conePointUniqueUpToIso (TopModuleCat.isLimitKer S.g)).symm
  have e₂ : TopModuleCat.coker S.toCycles ≅ S.homology :=
    (S.homologyIsCokernel.coconePointUniqueUpToIso (TopModuleCat.isColimitCoker S.toCycles)).symm
  have : Finite (F.obj S.cycles) := Finite.of_equiv _ (F.mapIso e₁).toEquiv
  have : Finite (F.obj (TopModuleCat.coker S.toCycles)) :=
    Finite.of_surjective _ (TopModuleCat.cokerπ_surjective S.toCycles)
  exact Finite.of_equiv _ (F.mapIso e₂).toEquiv

/-- An algebraically closed field satisfies (*) for every `ℓ ≠ 0` (the Galois groups are
trivial, the cochain groups finite, and `H⁰ = ℤ/ℓⁿ ≠ 0`).
Catalogue: rt-def-standing-hypothesis-base-field-k. -/
theorem hasFiniteModPowGaloisCohomology_of_isAlgClosed (k : Type u) [Field k] [IsAlgClosed k]
    (ℓ : ℕ) (hℓ : ℓ ≠ 0) : Field.HasFiniteModPowGaloisCohomology k ℓ := by
  intro k' _ i n
  have : NeZero (ℓ ^ n) := ⟨pow_ne_zero _ hℓ⟩
  have : Subsingleton (AlgebraicClosure k ≃ₐ[k'] AlgebraicClosure k) := ⟨fun σ τ => by
    ext x
    obtain ⟨c, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
      (K := AlgebraicClosure k)).2 x
    exact ((σ.restrictScalars k).commutes c).trans ((τ.restrictScalars k).commutes c).symm⟩
  set A := TopRep.of (ContRepresentation.trivial (ULift.{u} (ZMod (ℓ ^ n)))
      (AlgebraicClosure k ≃ₐ[k'] AlgebraicClosure k) (ULift.{u} (ZMod (ℓ ^ n))))
  have hX : ∀ m, Finite (TopRep.resolutionX A m) := by
    intro m
    induction m with
    | zero => exact inferInstanceAs (Finite (ULift.{u} (ZMod (ℓ ^ n))))
    | succ m ih =>
      exact Finite.of_injective (fun f : C(_, TopRep.resolutionX A m) => (f : _ → _))
        DFunLike.coe_injective
  have : Finite ((TopRep.homogeneousCochains A).sc i).X₂ :=
    Finite.of_injective (Subtype.val : (TopRep.resolutionX A (i + 1)).ρ.invariants → _)
      Subtype.val_injective
  exact finite_homology_topModuleCat _

/-- `pr₁ ∘ (a, b) = a` on elements, for pullbacks in `Type`. (Helper.) -/
theorem fst_lift_apply {W X Y Z : Type u} {f : X ⟶ Z} {g : Y ⟶ Z} (a : W ⟶ X) (b : W ⟶ Y)
    (h : a ≫ f = b ≫ g) (t : W) : pullback.fst f g (pullback.lift a b h t) = a t := by
  rw [← types_comp_apply (pullback.lift a b h) (pullback.fst f g), pullback.lift_fst]

/-- `pr₂ ∘ (a, b) = b` on elements, for pullbacks in `Type`. (Helper.) -/
theorem snd_lift_apply {W X Y Z : Type u} {f : X ⟶ Z} {g : Y ⟶ Z} (a : W ⟶ X) (b : W ⟶ Y)
    (h : a ≫ f = b ≫ g) (t : W) : pullback.snd f g (pullback.lift a b h t) = b t := by
  rw [← types_comp_apply (pullback.lift a b h) (pullback.snd f g), pullback.lift_snd]

/-- The pair groupoid `X × X ⇉ X`, `(x, y) ∘ (y, z) = (x, z)`, a groupoid over `X` in `Type`.
(Helper.) -/
noncomputable def pairGroupoid (X : Type u) : InternalGroupoid (C := Type u) X := by
  let l : (X × X : Type u) ⟶ X := TypeCat.ofHom Prod.fst
  let r : (X × X : Type u) ⟶ X := TypeCat.ofHom Prod.snd
  refine ⟨X × X, l, r, TypeCat.ofHom fun p => ((pullback.fst r l p).1, (pullback.snd r l p).2),
    TypeCat.ofHom Prod.swap, TypeCat.ofHom fun x => (x, x),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    (try intros)
    refine ConcreteCategory.hom_ext _ _ fun t => ?_
    simp [l, r, fst_lift_apply, snd_lift_apply]

/-- The pair groupoid `X × X ⇉ X`, `(x, y) ∘ (y, z) = (x, z)`, is a groupoid over `X` in `Type`.
Catalogue: rt-def-groupoid. -/
theorem exists_pairGroupoid (X : Type u) :
    ∃ Γ : InternalGroupoid (C := Type u) X, Γ.G = (X × X) := by
  let l : (X × X : Type u) ⟶ X := TypeCat.ofHom Prod.fst
  let r : (X × X : Type u) ⟶ X := TypeCat.ofHom Prod.snd
  refine ⟨⟨X × X, l, r, TypeCat.ofHom fun p => ((pullback.fst r l p).1, (pullback.snd r l p).2),
    TypeCat.ofHom Prod.swap, TypeCat.ofHom fun x => (x, x),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  all_goals
    (try intros)
    refine ConcreteCategory.hom_ext _ _ fun t => ?_
    simp [l, r, fst_lift_apply, snd_lift_apply]

/-- Genuine data: the pair groupoid `Bool × Bool ⇉ Bool` of the two-point set, in `Type`: one
arrow between any two objects, `l, r` the projections, `γ` the swap, `u` the diagonal.
Catalogue: rt-def-groupoid. -/
noncomputable def pairGroupoidBool : InternalGroupoid (C := Type) Bool :=
  pairGroupoid Bool

/-- A group is a groupoid over the point (`Type`, `S = PUnit`).
Catalogue: rt-def-groupoid. -/
theorem exists_groupGroupoid (G : Type u) [Group G] :
    ∃ Γ : InternalGroupoid (C := Type u) PUnit.{u + 1}, Γ.G = G := by
  let t : G ⟶ PUnit.{u + 1} := TypeCat.ofHom fun _ => PUnit.unit
  refine ⟨⟨G, t, t, TypeCat.ofHom fun p => pullback.fst t t p * pullback.snd t t p,
    TypeCat.ofHom (·⁻¹), TypeCat.ofHom fun _ => 1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  all_goals
    (try intros)
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    simp [t, fst_lift_apply, snd_lift_apply, mul_assoc]

/-- Restricting the pair groupoid of `X` along an injection `Y → X` gives the pair groupoid of
`Y`: `(l, r) : G|_Y → Y × Y` is an isomorphism.
Catalogue: rt-def-groupoid. -/
theorem isIso_lift_restrict_pairGroupoid {X Y : Type u} (i : Y ⟶ X) [Mono i] :
    IsIso (prod.lift ((pairGroupoid X).restrict i).l ((pairGroupoid X).restrict i).r) := by
  let e₀ : (pairGroupoid X).G ≅ X ⨯ X := (Types.binaryProductIso X X).symm
  have h₀ : prod.lift (pairGroupoid X).l (pairGroupoid X).r = e₀.hom := by
    apply prod.hom_ext
    · exact (prod.lift_fst _ _).trans (Types.binaryProductIso_inv_comp_fst X X).symm
    · exact (prod.lift_snd _ _).trans (Types.binaryProductIso_inv_comp_snd X X).symm
  have h : IsIso (prod.lift (pairGroupoid X).l (pairGroupoid X).r) := by
    rw [h₀]; infer_instance
  have e : prod.lift ((pairGroupoid X).restrict i).l ((pairGroupoid X).restrict i).r =
      pullback.snd (prod.lift (pairGroupoid X).l (pairGroupoid X).r) (prod.map i i) := by
    apply prod.hom_ext
    · exact prod.lift_fst _ _
    · exact prod.lift_snd _ _
  rw [e]
  exact pullback_snd_iso_of_left_iso _ _

/-- The inclusion `ι : G|_{S₁} ⟶ G` of the restriction is compatible with the sources:
`ι ≫ l = l|_{S₁} ≫ i`.
Catalogue: rt-def-groupoid. -/
theorem restrictι_l {C : Type u} [Category.{v} C] [HasPullbacks C] [HasBinaryProducts C]
    {S S₁ : C} (Γ : InternalGroupoid S) (i : S₁ ⟶ S) [Mono i] :
    Γ.restrictι i ≫ Γ.l = (Γ.restrict i).l ≫ i := by
  have h := pullback.condition (f := prod.lift Γ.l Γ.r) (g := prod.map i i) =≫ prod.fst
  simp only [Category.assoc, prod.lift_fst, prod.map_fst] at h
  exact h.trans (Category.assoc _ _ _).symm

/-- The inclusion `ι : G|_{S₁} ⟶ G` of the restriction is compatible with the targets:
`ι ≫ r = r|_{S₁} ≫ i`.
Catalogue: rt-def-groupoid. -/
theorem restrictι_r {C : Type u} [Category.{v} C] [HasPullbacks C] [HasBinaryProducts C]
    {S S₁ : C} (Γ : InternalGroupoid S) (i : S₁ ⟶ S) [Mono i] :
    Γ.restrictι i ≫ Γ.r = (Γ.restrict i).r ≫ i := by
  have h := pullback.condition (f := prod.lift Γ.l Γ.r) (g := prod.map i i) =≫ prod.snd
  simp only [Category.assoc, prod.lift_snd, prod.map_snd] at h
  exact h.trans (Category.assoc _ _ _).symm

/-- The inclusion `ι : G|_{S₁} ⟶ G` of the restriction along a monomorphism is a monomorphism:
`G|_{S₁}` is a subobject of `G`.
Catalogue: rt-def-groupoid. -/
theorem mono_restrictι {C : Type u} [Category.{v} C] [HasPullbacks C] [HasBinaryProducts C]
    {S S₁ : C} (Γ : InternalGroupoid S) (i : S₁ ⟶ S) [Mono i] : Mono (Γ.restrictι i) :=
  inferInstanceAs (Mono (pullback.fst (prod.lift Γ.l Γ.r) (prod.map i i)))

/-- Every 1-automorphism is invertible: they form a group.
Catalogue: rt-def-1-automorphism-object. -/
theorem oneAut_exists_inverse {B : Type u} [Bicategory.{u, u} B] (a : B)
    (φ : Bicategory.OneAut a) : ∃ ψ, φ * ψ = 1 ∧ ψ * φ = 1 :=
  ⟨φ⁻¹, mul_inv_cancel φ, inv_mul_cancel φ⟩

/-- In a locally discrete bicategory (a 1-category) every object has only the trivial
1-automorphism.
Catalogue: rt-def-1-automorphism-object. -/
theorem oneAut_locallyDiscrete_subsingleton (C : Type u) [Category.{u} C] (x : C) :
    Subsingleton (Bicategory.OneAut (LocallyDiscrete.mk x)) :=
  ⟨fun _ _ => Iso.ext (Subsingleton.elim _ _)⟩

/-- The groupoid `SingleObj G` of the group `G = ℤ/2` (an object of the bicategory `Cat`) has a
nontrivial 1-automorphism: the generator of the centre, `z : 𝟙 ⟹ 𝟙`.
Catalogue: rt-def-1-automorphism-object. -/
theorem oneAut_singleObj_nontrivial :
    Nontrivial (Bicategory.OneAut (Cat.of (SingleObj (Multiplicative (ZMod 2))))) := by
  let z : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  let e : 𝟭 (SingleObj (Multiplicative (ZMod 2))) ≅ 𝟭 _ :=
    NatIso.ofComponents (fun _ => ⟨z, z, show z * z = 1 by decide, show z * z = 1 by decide⟩)
      (fun {_ _} (f : Multiplicative (ZMod 2)) => show z * f = f * z from mul_comm _ _)
  refine ⟨⟨Cat.Hom.isoMk e, 1, fun h => ?_⟩⟩
  have := congrArg (fun φ : Bicategory.OneAut (Cat.of (SingleObj (Multiplicative (ZMod 2)))) =>
    (φ.hom.toNatTrans.app (SingleObj.star (Multiplicative (ZMod 2))) :
      Multiplicative (ZMod 2))) h
  have hz : z = 1 := this
  exact absurd hz (by decide)

/-- The empty family is an étale covering of the zero ring (`Spec 0 = ∅`).
Catalogue: rt-def-tale-topology. -/
theorem isEtaleCovering_empty_punit :
    Algebra.IsEtaleCovering (k := ℚ) (A := PUnit.{1}) (B := fun _ : Empty => ℚ)
      (fun i => i.elim) :=
  ⟨inferInstance, fun i => i.elim, fun p =>
    (p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ p.asIdeal.zero_mem
      (isUnit_zero_iff.2 (Subsingleton.elim _ _)))).elim⟩

/-- The empty family is not an étale covering of a field.
Catalogue: rt-def-tale-topology. -/
theorem not_isEtaleCovering_empty_rat :
    ¬ Algebra.IsEtaleCovering (k := ℚ) (A := ℚ) (B := fun _ : Empty => ℚ) (fun i => i.elim) := by
  rintro ⟨-, -, h⟩
  obtain ⟨i, -⟩ := h ⟨⊥, Ideal.isPrime_bot⟩
  exact i.elim

/-- `ℚ → ℚ[X]` is surjective on `Spec` but not étale (`d/dX ≠ 0`, so `Ω ≠ 0`): not a covering.
Catalogue: rt-def-tale-topology. -/
theorem not_isEtaleCovering_polynomial :
    ¬ Algebra.IsEtaleCovering (B := fun _ : Unit => ℚ[X]) (fun _ => Algebra.ofId ℚ ℚ[X]) := by
  rintro ⟨-, he, -⟩
  have h : Algebra.Etale ℚ ℚ[X] := RingHom.etale_algebraMap.1 (he ())
  have hD := (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).liftKaehlerDifferential_comp_D X
  rw [Subsingleton.elim (KaehlerDifferential.D ℚ ℚ[X] X) 0, map_zero] at hD
  simp at hD

/-- `{id : ℚ → ℚ}` is an étale covering of `Spec ℚ`.
Catalogue: rt-def-tale-topology. -/
theorem isEtaleCovering_id_rat :
    Algebra.IsEtaleCovering (B := fun _ : Unit => ℚ) (fun _ => AlgHom.id ℚ ℚ) :=
  ⟨inferInstance, fun _ => RingHom.etale_algebraMap.2 inferInstance, fun p => ⟨(), p, rfl⟩⟩

/-- Agreement with Mathlib (forward direction): an étale covering `{A → Bᵢ}` gives a family
`Spec Bᵢ ⟶ Spec A` in `Scheme.etalePrecoverage`.
Catalogue: rt-def-tale-topology. -/
theorem ofArrows_mem_etalePrecoverage_of_isEtaleCovering {k A ι : Type u} [CommRing k]
    [CommRing A] [Algebra k A] {B : ι → Type u} [∀ i, CommRing (B i)] [∀ i, Algebra k (B i)]
    (f : ∀ i, A →ₐ[k] B i) (h : Algebra.IsEtaleCovering f) :
    Presieve.ofArrows (fun i => AlgebraicGeometry.Spec (CommRingCat.of (B i)))
      (fun i => AlgebraicGeometry.Spec.map (CommRingCat.ofHom (f i).toRingHom)) ∈
      AlgebraicGeometry.Scheme.etalePrecoverage (AlgebraicGeometry.Spec (CommRingCat.of A)) := by
  refine (AlgebraicGeometry.Scheme.ofArrows_mem_precoverage_iff
    (P := @AlgebraicGeometry.Etale)).2 ⟨fun x => ?_, fun i => ?_⟩
  · obtain ⟨i, q, hq⟩ := h.2.2 x
    exact ⟨i, q, hq⟩
  · exact (AlgebraicGeometry.HasRingHomProperty.Spec_iff
      (P := @AlgebraicGeometry.Etale)).2 (h.2.1 i)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `c ↦ c · d/dX`, the translation action of the abelian Lie algebra `ℚ` on `𝔸¹`. (Helper.) -/
noncomputable def dX : ℚ →ₗ⁅ℚ⁆ Derivation ℚ ℚ[X] ℚ[X] :=
  { LinearMap.toSpanSingleton ℚ (Derivation ℚ ℚ[X] ℚ[X]) Polynomial.derivative' with
    map_lie' := by
      intro a b
      rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]
      simp }

/-- `α(c) = c · d/dX`. (Helper.) -/
theorem dX_apply (c : ℚ) : dX c = c • Polynomial.derivative' := rfl

/-- Translations: `𝔤 = ℚ` by `d/dX`, `K` trivial. (Helper.) -/
noncomputable def translation :
    LieAlgebra.GKAction (ComplementaryLemmas.HarishChandraPair.trivial ℚ ℚ) ℚ[X] :=
  ComplementaryLemmas.gkActionOfFinite dX 1 fun _ _ _ => rfl

/-- The zero action of `𝔤 = ℚ` on `𝔸¹`. (Helper.) -/
noncomputable def zeroAction :
    LieAlgebra.GKAction (ComplementaryLemmas.HarishChandraPair.trivial ℚ ℚ) ℚ[X] :=
  ComplementaryLemmas.gkActionOfFinite 0 1 fun _ _ _ => rfl

/-- `f(X) ↦ f(t⁻¹X)`, the action of `t ∈ ℚˣ` on functions on `𝔸¹`. (Helper.) -/
noncomputable def scale (t : ℚˣ) : ℚ[X] ≃ₐ[ℚ] ℚ[X] :=
  algEquivOfCompEqX (C ((t⁻¹ : ℚˣ) : ℚ) * X) (C (t : ℚ) * X)
    (by rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul])
    (by rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, Units.mul_inv, C_1, one_mul])

/-- `t · f = f(t⁻¹X)`. (Helper.) -/
theorem scale_apply (t : ℚˣ) (f : ℚ[X]) : scale t f = f.comp (C ((t⁻¹ : ℚˣ) : ℚ) * X) := by
  simp [scale, comp_eq_aeval]

/-- `t⁻¹ · f = f(tX)`. (Helper.) -/
theorem scale_symm_apply (t : ℚˣ) (f : ℚ[X]) : (scale t).symm f = f.comp (C (t : ℚ) * X) := by
  simp [scale, comp_eq_aeval]

/-- `p(t · t⁻¹X) = p`. (Helper.) -/
theorem comp_scale (t : ℚˣ) (p : ℚ[X]) :
    (p.comp (C (t : ℚ) * X)).comp (C ((t⁻¹ : ℚˣ) : ℚ) * X) = p := by
  rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, Units.mul_inv, C_1, one_mul,
    comp_X]

/-- The scaling action of `ℚˣ` on `𝔸¹`. (Helper.) -/
noncomputable def scaleHom : ℚˣ →* (ℚ[X] ≃ₐ[ℚ] ℚ[X]) where
  toFun := scale
  map_one' := AlgEquiv.ext fun f => by simp [scale_apply]
  map_mul' s t := AlgEquiv.ext fun f => by
    simp only [AlgEquiv.mul_apply, scale_apply, comp_assoc, mul_comp, C_comp, X_comp]
    congr 1
    simp only [mul_inv_rev, Units.val_mul, C_mul]
    ring

/-- The scaling action unfolds to `scale`. (Helper.) -/
theorem scaleHom_apply (t : ℚˣ) : scaleHom t = scale t := rfl

/-- `t` carries `ξ d/dX` to `tξ d/dX`. (Helper.) -/
theorem dX_scale (t : ℚˣ) (ξ : ℚ) (f : ℚ[X]) :
    dX ((t : ℚ) * ξ) f = scaleHom t (dX ξ ((scaleHom t).symm f)) := by
  have hd : derivative (C (t : ℚ) * X) = C (t : ℚ) := by simp
  rw [scaleHom_apply, dX_apply, dX_apply, scale_symm_apply,
    Derivation.smul_apply, Derivation.smul_apply, derivative'_apply, derivative'_apply,
    scale_apply, derivative_comp, hd, smul_eq_C_mul, smul_eq_C_mul, mul_comp, mul_comp,
    C_comp, C_comp, comp_scale, C_mul]
  ring

/-- `ℤˣ = {±1} → ℚˣ`. (Helper.) -/
def signUnits : ℤˣ →* ℚˣ := Units.map (Int.castRingHom ℚ).toMonoidHom

/-- `Ad(±1) = ±1` on `𝔤 = ℚ`. (Helper.) -/
noncomputable def signAd : ℤˣ →* (Module.End ℚ ℚ)ˣ :=
  (Units.map (algebraMap ℚ (Module.End ℚ ℚ)).toMonoidHom).comp signUnits

/-- `Ad κ ξ = κ ξ`. (Helper.) -/
theorem signAd_apply (κ : ℤˣ) (ξ : ℚ) : (signAd κ : Module.End ℚ ℚ) ξ = (signUnits κ : ℚ) * ξ :=
  rfl

/-- The pair `(ℚ, {±1})` with `Ad(-1) = -1`. (Helper.) -/
noncomputable def signPair : LieAlgebra.HarishChandraPair ℚ ℚ ℤˣ :=
  ComplementaryLemmas.HarishChandraPair.ofFinite signAd fun κ x y => by
    rw [LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket, mul_comm y,
      mul_comm ((signAd κ : Module.End ℚ ℚ) y), sub_self, sub_self, map_zero]

/-- Genuine data: `𝔤 = ℚ` acting on the line by translations `ξ ↦ ξ d/dX` and `K = ℤˣ = {±1}`, with
`-1` acting by `X ↦ -X` and `Ad(-1) = -1`: `(-1) ∘ ξ d/dX ∘ (-1) = -ξ d/dX`.  Here `𝔨 = 0`.
Catalogue: rt-def-action. -/
noncomputable def signAction : LieAlgebra.GKAction signPair ℚ[X] :=
  ComplementaryLemmas.gkActionOfFinite dX (scaleHom.comp signUnits) fun κ ξ f => dX_scale (signUnits κ) ξ f

/-- In `signAction`, `-1` acts by `X ↦ -X`. (Helper.) -/
theorem signAction_groupAction_neg_one (f : ℚ[X]) :
    signAction.groupAction (-1) f = f.comp (-X) := by
  change scaleHom (signUnits (-1)) f = _
  simp [signUnits, scaleHom_apply, scale_apply]

/-- In `signAction`, `Ad(-1) = -1`. (Helper.) -/
theorem signAction_Ad_neg_one (ξ : ℚ) : (signPair.Ad (-1) : Module.End ℚ ℚ) ξ = -ξ := by
  change (signAd (-1) : Module.End ℚ ℚ) ξ = -ξ
  simp [signUnits, signAd_apply]

/-- Genuine data: the additive group translates the affine line, and its Lie algebra acts by
multiples of `d/dX`: the tangent vector with coordinate `c` by `c d/dX`.
Catalogue: rt-def-action. -/
theorem exists_gkAction_lineTranslate :
    ∃ a : LieAlgebra.GKAction (ComplementaryLemmas.RegularFunctions.additive ℚ).ownPair ℚ[X],
      a.groupAction = LieAlgebra.GKAction.lineTranslate ∧ ∀ ξ f, a.vectorField ξ f =
        ComplementaryLemmas.RegularFunctions.additiveLieEquiv ℚ ξ • derivative f :=
  ⟨LieAlgebra.GKAction.lineTranslationAction, rfl,
    LieAlgebra.GKAction.lineTranslationAction_vectorField⟩

/-- The action of `𝔨` is determined by the action of the group.
Catalogue: rt-def-action. -/
theorem vectorField_lieEquiv_unique {k g K A : Type*} [Field k] [LieRing g] [LieAlgebra k g]
    [Group K] {P : LieAlgebra.HarishChandraPair k g K} [CommRing A] [Algebra k A]
    (a b : LieAlgebra.GKAction P A) (h : a.groupAction = b.groupAction)
    (ξ : HopfAlgebra.PointDerivation k P.regular.Ring) :
    a.vectorField (P.lieEquiv ξ) = b.vectorField (P.lieEquiv ξ) := by
  have hb := b.isAlgebraic
  rw [← h] at hb
  exact Derivation.ext fun f => LinearMap.congr_fun
    (congrFun (a.isAlgebraic.derivative_unique hb) ξ) f

/-- The additive group cannot translate the line while its Lie algebra acts by zero.
Catalogue: rt-def-action. -/
theorem not_exists_gkAction_lineTranslate_zero :
    ¬ ∃ a : LieAlgebra.GKAction (ComplementaryLemmas.RegularFunctions.additive ℚ).ownPair ℚ[X],
      a.groupAction = LieAlgebra.GKAction.lineTranslate ∧ a.vectorField = 0 := by
  rintro ⟨a, h, h0⟩
  obtain ⟨b, hb, hb'⟩ := exists_gkAction_lineTranslate
  let ξ := (ComplementaryLemmas.RegularFunctions.additiveLieEquiv ℚ).symm 1
  have e : a.vectorField ξ = b.vectorField ξ := vectorField_lieEquiv_unique a b (h.trans hb.symm) ξ
  have e' := (congrArg (fun D : Derivation ℚ ℚ[X] ℚ[X] => D X) e).trans (hb' ξ X)
  rw [h0, LieEquiv.apply_symm_apply] at e'
  simp at e'

/-- The scalings `X ↦ t⁻¹X` and the translations `ξ d/dX` form no action of a pair `(ℚ, ℚˣ)` in
which the Lie algebra of `ℚˣ` is not zero: it would have to act by `X d/dX`.
Catalogue: rt-def-action. -/
theorem not_exists_gkAction_scaling (P : LieAlgebra.HarishChandraPair ℚ ℚ ℚˣ)
    [Nontrivial (HopfAlgebra.PointDerivation ℚ P.regular.Ring)] :
    ¬ ∃ a : LieAlgebra.GKAction P ℚ[X], a.vectorField = dX ∧ a.groupAction = scaleHom := by
  rintro ⟨a, h1, h2⟩
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : HopfAlgebra.PointDerivation ℚ P.regular.Ring)
  obtain ⟨f, hf, hf'⟩ := a.isAlgebraic.hasDerivative (Polynomial.lcoeff ℚ 0) X
  have h0 : f = 0 := ComplementaryLemmas.RegularFunctions.Ring.ext fun t => by
    rw [hf, map_zero, h2]
    change (scale t X).coeff 0 = 0
    simp [scale_apply]
  have h3 := hf' ξ
  rw [h0, map_zero, h1] at h3
  change 0 = (dX (P.lieEquiv ξ) X).coeff 0 at h3
  rw [dX_apply] at h3
  have h4 : (P.lieEquiv ξ : ℚ) = 0 := by simpa using h3.symm
  exact hξ (P.lieEquiv.injective (Subtype.ext (h4.trans (by simp))))

/-- Degenerate case: every `(𝔤, K)`-action on the point `Spec k` is trivial (`Der_k(k, k) = 0`).
Catalogue: rt-def-action. -/
theorem vectorField_eq_zero_point {k g K : Type*} [Field k] [LieRing g] [LieAlgebra k g] [Group K]
    {P : LieAlgebra.HarishChandraPair k g K} (a : LieAlgebra.GKAction P k) : a.vectorField = 0 :=
  LieHom.ext fun ξ => Derivation.ext fun r => by simpa using (a.vectorField ξ).map_algebraMap r

/-- The anchor of the translation action: `a(X ⊗ 1) = X d/dX`, so `a(X ⊗ 1)(X) = X`.
Catalogue: rt-def-anchor-map. -/
theorem translation_anchor_X : translation.anchor (X ⊗ₜ (1 : ℚ)) X = X := by
  change (dX : ℚ →ₗ[ℚ] Derivation ℚ ℚ[X] ℚ[X]).liftBaseChange ℚ[X] (X ⊗ₜ (1 : ℚ)) X = X
  simp [dX_apply]

/-- Characterisation: `a(f ⊗ ξ) = f · α(ξ)`, for the anchor `a`, the `A`-linear extension of `α`.
Catalogue: rt-def-anchor-map. -/
theorem anchor_tmul {k g K A : Type*} [Field k] [LieRing g] [LieAlgebra k g] [Group K]
    {P : LieAlgebra.HarishChandraPair k g K} [CommRing A] [Algebra k A]
    (a : LieAlgebra.GKAction P A) (f : A) (ξ : g) :
    a.anchor (f ⊗ₜ ξ) = f • a.vectorField ξ := by
  simp [LieAlgebra.GKAction.anchor]

/-- Degenerate case: the anchor of every `(𝔤, K)`-action on the point `Spec k` is zero (`Θ = 0`).
Catalogue: rt-def-anchor-map. -/
theorem anchor_eq_zero_point {k g K : Type*} [Field k] [LieRing g] [LieAlgebra k g] [Group K]
    {P : LieAlgebra.HarishChandraPair k g K} (a : LieAlgebra.GKAction P k) : a.anchor = 0 :=
  LinearMap.ext fun x => Derivation.ext fun r => by simpa using (a.anchor x).map_algebraMap r

/-- For a transitive action, `Θ_Z ≅ (𝔤 ⊗ O_Z)/Ker a`.
Catalogue: rt-def-transitive-action. -/
theorem quotKerAnchorEquiv_of_isTransitive {k g K A : Type*} [Field k] [LieRing g]
    [LieAlgebra k g] [Group K] {P : LieAlgebra.HarishChandraPair k g K} [CommRing A] [Algebra k A]
    (a : LieAlgebra.GKAction P A) (h : a.IsTransitive) :
    Nonempty (((A ⊗[k] g) ⧸ LinearMap.ker a.anchor) ≃ₗ[A] Derivation k A A) :=
  ⟨LinearMap.quotKerEquivOfSurjective _ h⟩

/-- Every action on the point `Spec k` is transitive (`Θ = 0`).
Catalogue: rt-def-transitive-action. -/
theorem isTransitive_point {k g K : Type*} [Field k] [LieRing g] [LieAlgebra k g] [Group K]
    {P : LieAlgebra.HarishChandraPair k g K} (a : LieAlgebra.GKAction P k) : a.IsTransitive := by
  intro D
  have hD : D = 0 := by
    ext r
    have := D.map_algebraMap r
    simpa using this
  exact ⟨0, by rw [map_zero, hD]⟩

/-- The anchor of the translation action on pure tensors. (Helper.) -/
theorem translation_anchor_tmul (f : ℚ[X]) (c : ℚ) :
    translation.anchor (f ⊗ₜ c) = f • c • Polynomial.derivative' :=
  anchor_tmul translation f c

/-- Translations of `𝔸¹` are transitive: `D = D(X) d/dX`.
Catalogue: rt-def-transitive-action. -/
theorem translation_isTransitive : translation.IsTransitive := by
  intro D
  refine ⟨D X ⊗ₜ 1, ?_⟩
  rw [translation_anchor_tmul]
  ext
  simp

/-- The zero action of `ℚ` on `𝔸¹` is not transitive.
Catalogue: rt-def-transitive-action. -/
theorem zeroAction_not_isTransitive : ¬ zeroAction.IsTransitive := by
  intro h
  obtain ⟨x, hx⟩ := h Polynomial.derivative'
  have h0 : zeroAction.anchor = 0 := by
    show LinearMap.liftBaseChangeEquiv ℚ[X] (0 : ℚ →ₗ[ℚ] Derivation ℚ ℚ[X] ℚ[X]) = 0
    exact map_zero _
  rw [h0, LinearMap.zero_apply] at hx
  have := congrArg (fun D : Derivation ℚ ℚ[X] ℚ[X] => D X) hx
  simp at this

/-- The anchor `ℚ[X] ⊗ ℚ → Θ` of the translation action is injective (`d/dX` is a basis of `Θ`).
Catalogue: rt-def-anchor-map. -/
theorem translation_anchor_injective : Function.Injective translation.anchor := by
  have key : ∀ x : ℚ[X] ⊗[ℚ] ℚ, x = (TensorProduct.rid ℚ ℚ[X] x) ⊗ₜ 1 := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a c => rw [TensorProduct.rid_tmul, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    | add x y hx hy => rw [map_add, TensorProduct.add_tmul, ← hx, ← hy]
  intro x y hxy
  apply (TensorProduct.rid ℚ ℚ[X]).injective
  have := congrArg (fun D : Derivation ℚ ℚ[X] ℚ[X] => D X) hxy
  rw [key x, key y, translation_anchor_tmul, translation_anchor_tmul] at this
  simpa using this

/-- The Lie algebroid bracket of the translation action: `[X d/dX, d/dX] = −d/dX`, that is
`⁅X ⊗ 1, 1 ⊗ 1⁆ = −(1 ⊗ 1)` in `ℚ[X] ⊗ ℚ`.
Catalogue: rt-def-anchor-map. -/
theorem translation_algebroid_bracket :
    ⁅(show translation.Algebroid from X ⊗ₜ (1 : ℚ)),
      (show translation.Algebroid from (1 : ℚ[X]) ⊗ₜ (1 : ℚ))⁆ =
      -(show translation.Algebroid from (1 : ℚ[X]) ⊗ₜ (1 : ℚ)) := by
  show translation.bracket (X ⊗ₜ 1) (1 ⊗ₜ 1) = -(1 ⊗ₜ 1)
  have h : translation.vectorField = dX := rfl
  simp [LieAlgebra.GKAction.bracket, LieAlgebra.ExtendScalars.bracket_tmul, h, dX_apply]

/-- The Lie–Rinehart anchor of the algebroid `𝔤 ⊗ O_Z` (its action on `A`) is `GKAction.anchor`.
Catalogue: rt-def-anchor-map. -/
theorem algebroid_lie_apply {k g K A : Type*} [Field k] [LieRing g] [LieAlgebra k g]
    [Group K] {P : LieAlgebra.HarishChandraPair k g K} [CommRing A] [Algebra k A]
    (a : LieAlgebra.GKAction P A) (x : A ⊗[k] g) (f : A) :
    ⁅(show a.Algebroid from x), f⁆ = a.anchor x f :=
  rfl

/-- Genuine data, of any dimension: an affine group `K` over a point, for the pair of its Lie
algebra and `K`.  The torsor is `K` itself.
Catalogue: rt-def-structure-variety-x. -/
theorem nonempty_lpStructure_point {k K : Type u} [Field k] [Group K]
    (S : ComplementaryLemmas.RegularFunctions k K) :
    Nonempty (LieAlgebra.LPStructure S.ownPair S.Ring k) :=
  ⟨ComplementaryLemmas.groupStructure S⟩

/-- Genuine data of infinite dimension: the formal coordinate systems on the affine line, for the
derivations of `k⟦t⟧` and the changes of the coordinate `t`.
Catalogue: rt-def-structure-variety-x. -/
theorem nonempty_lpStructure_formalCoordinates (k : Type u) [Field k] [Infinite k] :
    Nonempty (LieAlgebra.LPStructure (ComplementaryLemmas.FormalCoordinate.changePair k)
      (ComplementaryLemmas.FormalCoordinate.LineRing k) k[X]) :=
  ⟨ComplementaryLemmas.FormalCoordinate.coordinateStructure k⟩

/-- The additive group is an `(𝔩, P)`-structure over a point.
Catalogue: rt-def-structure-variety-x. -/
theorem nonempty_lpStructure_additive :
    Nonempty (LieAlgebra.LPStructure (ComplementaryLemmas.RegularFunctions.additive ℚ).ownPair
      (ComplementaryLemmas.RegularFunctions.additive ℚ).Ring ℚ) :=
  nonempty_lpStructure_point _

/-- For finite-dimensional `𝔩` the vector fields of `𝔩` are a basis of all vector fields on `X^`.
Catalogue: rt-def-structure-variety-x. -/
theorem bijective_anchor_lpStructure {k l K A B : Type*} [Field k] [LieRing l] [LieAlgebra k l]
    [FiniteDimensional k l] [Group K] {P : LieAlgebra.HarishChandraPair k l K} [CommRing A]
    [Algebra k A] [CommRing B] [Algebra k B] (s : LieAlgebra.LPStructure P A B) :
    Function.Bijective s.action.anchor :=
  s.formallyFreeTransitive.bijective_anchor

/-- The functions on `X` are the invariant functions on `X^`.
Catalogue: rt-def-structure-variety-x. -/
theorem mem_range_proj_lpStructure {k l K A B : Type*} [Field k] [LieRing l] [LieAlgebra k l]
    [Group K] {P : LieAlgebra.HarishChandraPair k l K} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] (s : LieAlgebra.LPStructure P A B) :
    Function.Injective s.proj ∧ ∀ f, f ∈ s.proj.range ↔ ∀ κ, s.action.groupAction κ f = f :=
  ⟨ComplementaryLemmas.proj_injective s, ComplementaryLemmas.mem_range_proj_iff s⟩

/-- `torsorMap σ (a ⊗ b) κ = a · σ κ (b)`. (Helper.) -/
theorem torsorMap_tmul {B A P : Type*} [CommRing B] [CommRing A] [Algebra B A]
    (σ : P → (A →ₐ[B] A)) (a b : A) (κ : P) :
    Algebra.TensorProduct.torsorMap σ (a ⊗ₜ b) κ = a * σ κ b :=
  ComplementaryLemmas.torsorMap_tmul σ a b κ

/-- `𝔸¹` with `𝔩 = ℚ` acting by `d/dX` and `P` trivial is an `(𝔩, P)`-structure on `𝔸¹`.
Catalogue: rt-def-structure-variety-x. -/
theorem exists_lpStructure_affineLine :
    ∃ s : LieAlgebra.LPStructure (ComplementaryLemmas.HarishChandraPair.trivial ℚ ℚ) ℚ[X] ℚ[X],
      s.action = translation := by
  refine ⟨ComplementaryLemmas.lpStructureOfFinite translation (AlgHom.id ℚ ℚ[X]) (fun _ _ => rfl)
    (Module.FaithfullyFlat.self ℚ[X]) ?_
    ⟨translation_anchor_injective, translation_isTransitive⟩, rfl⟩
  let σ := fun κ : Unit => ({ (translation.groupAction κ : ℚ[X] →ₐ[ℚ] ℚ[X]) with
    commutes' := fun _ => rfl } : ℚ[X] →ₐ[ℚ[X]] ℚ[X])
  show Function.Bijective (Algebra.TensorProduct.torsorMap σ)
  have hσ (f : ℚ[X]) : σ () f = f := rfl
  have key : ∀ w : ℚ[X] ⊗[ℚ[X]] ℚ[X],
      w = (Algebra.TensorProduct.torsorMap σ w ()) ⊗ₜ 1 := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero, Pi.zero_apply, TensorProduct.zero_tmul]
    | tmul a b =>
      rw [torsorMap_tmul, hσ]
      have := TensorProduct.smul_tmul (R := ℚ[X]) (M := ℚ[X]) (N := ℚ[X]) b a 1
      rw [smul_eq_mul, smul_eq_mul, mul_one] at this
      rw [mul_comm]
      exact this.symm
    | add x y hx hy => rw [map_add, Pi.add_apply, TensorProduct.add_tmul, ← hx, ← hy]
  refine ⟨fun x y hxy => by rw [key x, key y, hxy], fun φ => ⟨φ () ⊗ₜ 1, funext fun _ => ?_⟩⟩
  rw [torsorMap_tmul, map_one, mul_one]

/-- With `P` trivial, `𝔸¹ → Spec ℚ` carries no `(𝔩, P)`-structure: a torsor under the trivial
group is an isomorphism, and `X` is not pulled back from the point.
Catalogue: rt-def-structure-variety-x. -/
theorem isEmpty_lpStructure_affineLine_over_point :
    IsEmpty (LieAlgebra.LPStructure (ComplementaryLemmas.HarishChandraPair.trivial ℚ ℚ) ℚ[X] ℚ) := by
  refine ⟨fun s => ?_⟩
  obtain ⟨c, hc⟩ := (AlgHom.mem_range _).1 (((mem_range_proj_lpStructure s).2 X).2 fun κ => by
    rw [Subsingleton.elim κ 1, map_one]; rfl)
  rw [show s.proj c = C c by simpa using s.proj.commutes c] at hc
  exact Polynomial.X_ne_C c hc.symm

/-- The Lie algebra must give all tangent vectors: the line, as a torsor of the trivial group over
itself, is no structure for `𝔩 = 0`.
Catalogue: rt-def-structure-variety-x. -/
theorem isEmpty_lpStructure_zero : IsEmpty
    (LieAlgebra.LPStructure (ComplementaryLemmas.HarishChandraPair.trivial ℚ (Fin 0 → ℚ)) ℚ[X] ℚ[X]) := by
  refine ⟨fun s => ?_⟩
  obtain ⟨x, hx⟩ := (bijective_anchor_lpStructure s).2 Polynomial.derivative'
  have h0 (x : ℚ[X] ⊗[ℚ] (Fin 0 → ℚ)) : x = 0 := by
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul f v => rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  have := congrArg (fun D : Derivation ℚ ℚ[X] ℚ[X] => D X) hx
  simp [h0 x] at this

/-- The Lie algebra must act freely: the point, as a torsor of the trivial group over itself, is no
structure for `𝔩 = ℚ`.
Catalogue: rt-def-structure-variety-x. -/
theorem isEmpty_lpStructure_point :
    IsEmpty (LieAlgebra.LPStructure (ComplementaryLemmas.HarishChandraPair.trivial ℚ ℚ) ℚ ℚ) := by
  refine ⟨fun s => ?_⟩
  have h0 (D : Derivation ℚ ℚ ℚ) : D = 0 := Derivation.ext fun c => D.map_algebraMap c
  have h := (bijective_anchor_lpStructure s).1 (a₁ := (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) (a₂ := 0)
    ((h0 _).trans (h0 _).symm)
  have := congrArg (TensorProduct.rid ℚ ℚ) h
  simp at this

/-- `d/dX` on both copies of `𝔸¹`: `(p, q) ↦ (p', q')`. (Helper.) -/
noncomputable def dXPair : Derivation ℚ (ℚ[X] × ℚ[X]) (ℚ[X] × ℚ[X]) :=
  Derivation.mk' ((derivative : ℚ[X] →ₗ[ℚ] ℚ[X]).prodMap derivative) fun a b => by
    ext <;> simp [derivative_mul] <;> ring_nf

/-- `d/dX` acts componentwise. (Helper.) -/
theorem dXPair_apply (f : ℚ[X] × ℚ[X]) : dXPair f = (derivative f.1, derivative f.2) := rfl

/-- `c ↦ c · d/dX` on `𝔸¹ ⊔ 𝔸¹`. (Helper.) -/
noncomputable def dXPairLie : ℚ →ₗ⁅ℚ⁆ Derivation ℚ (ℚ[X] × ℚ[X]) (ℚ[X] × ℚ[X]) :=
  { LinearMap.toSpanSingleton ℚ (Derivation ℚ (ℚ[X] × ℚ[X]) (ℚ[X] × ℚ[X])) dXPair with
    map_lie' := by
      intro a b
      rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]
      simp }

/-- `α(c) = c · d/dX`. (Helper.) -/
theorem dXPairLie_apply (c : ℚ) : dXPairLie c = c • dXPair := rfl

/-- The swap of the two copies of `𝔸¹`. (Helper.) -/
noncomputable def swapE : (ℚ[X] × ℚ[X]) ≃ₐ[ℚ] (ℚ[X] × ℚ[X]) :=
  { Equiv.prodComm ℚ[X] ℚ[X] with
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl
    commutes' := fun _ => rfl }

/-- The swap on functions. (Helper.) -/
theorem swapE_apply (f : ℚ[X] × ℚ[X]) : swapE f = f.swap := rfl

/-- The inverse swap on functions. (Helper.) -/
theorem swapE_symm_apply (f : ℚ[X] × ℚ[X]) : swapE.symm f = f.swap := rfl

/-- `-1 ≠ 1` in `ℤˣ`. (Helper.) -/
theorem neg_one_ne_one_units : (-1 : ℤˣ) ≠ 1 := by decide

/-- `P = ℤˣ = {±1}` acting on `𝔸¹ ⊔ 𝔸¹`, `-1` by the swap. (Helper.) -/
noncomputable def swapHom : ℤˣ →* ((ℚ[X] × ℚ[X]) ≃ₐ[ℚ] (ℚ[X] × ℚ[X])) where
  toFun u := if u = 1 then 1 else swapE
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;> simp
    exact AlgEquiv.ext fun _ => rfl

/-- `1` acts trivially. (Helper.) -/
theorem swapHom_one (f : ℚ[X] × ℚ[X]) : swapHom 1 f = f := rfl

/-- `-1` acts by the swap. (Helper.) -/
theorem swapHom_neg_one (f : ℚ[X] × ℚ[X]) : swapHom (-1) f = f.swap := by
  simp [swapHom, swapE_apply]

/-- The pair `(ℚ, {±1})` with trivial `Ad`. (Helper.) -/
noncomputable def swapPair : LieAlgebra.HarishChandraPair ℚ ℚ ℤˣ :=
  ComplementaryLemmas.HarishChandraPair.ofFinite 1 fun _ _ _ => rfl

/-- The `(𝔩, P) = (ℚ, ℤˣ)`-action on `𝔸¹ ⊔ 𝔸¹`: `d/dX` on each copy, `-1` swapping the
copies; `Ad` is trivial since the swap commutes with `d/dX`. (Helper.) -/
noncomputable def swapAction : LieAlgebra.GKAction swapPair (ℚ[X] × ℚ[X]) :=
  ComplementaryLemmas.gkActionOfFinite dXPairLie swapHom fun κ ξ f => by
    rw [show (swapPair.Ad κ : Module.End ℚ ℚ) ξ = ξ from rfl]
    rcases Int.units_eq_one_or κ with rfl | rfl
    · simp
      rfl
    · rw [swapHom_neg_one]
      rw [show (swapHom (-1)).symm f = f.swap by
        rw [AlgEquiv.symm_apply_eq, swapHom_neg_one, Prod.swap_swap]]
      ext <;> simp [dXPairLie_apply, dXPair_apply]

/-- `π^* : O_{𝔸¹} → O_{𝔸¹ ⊔ 𝔸¹}`, `p ↦ (p, p)`. (Helper.) -/
noncomputable def diagHom : ℚ[X] →ₐ[ℚ] ℚ[X] × ℚ[X] :=
  (AlgHom.id ℚ ℚ[X]).prod (AlgHom.id ℚ ℚ[X])

/-- Every derivation of `ℚ[X] × ℚ[X]` kills the idempotent `(1, 0)`. (Helper.) -/
theorem derivation_idem (E : Derivation ℚ (ℚ[X] × ℚ[X]) (ℚ[X] × ℚ[X])) : E (1, 0) = 0 := by
  have h := E.leibniz ((1 : ℚ[X]), (0 : ℚ[X])) (1, 0)
  rw [show ((1 : ℚ[X]), (0 : ℚ[X])) * (1, 0) = (1, 0) by simp] at h
  generalize E (1, 0) = y at h
  rw [Prod.ext_iff] at h
  simp at h
  exact Prod.ext h.1 h.2

/-- `ℚ[X] × ℚ[X]` is generated by `(X, X)` and `(1, 0)`. (Helper.) -/
theorem adjoin_pair_eq_top :
    Algebra.adjoin ℚ ({((X : ℚ[X]), (X : ℚ[X])), (1, 0)} : Set (ℚ[X] × ℚ[X])) = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  have hX : ∀ p : ℚ[X],
      (p, p) ∈ Algebra.adjoin ℚ ({((X : ℚ[X]), (X : ℚ[X])), (1, 0)} : Set (ℚ[X] × ℚ[X])) := by
    intro p
    have : (p, p) = aeval ((X : ℚ[X]), (X : ℚ[X])) p := by
      rw [show ((X : ℚ[X]), (X : ℚ[X])) = diagHom X from rfl, aeval_algHom_apply,
        aeval_X_left_apply]
      rfl
    rw [this]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
      (Polynomial.aeval_mem_adjoin_singleton ℚ _)
  have he : ((1 : ℚ[X]), (0 : ℚ[X])) ∈
      Algebra.adjoin ℚ ({((X : ℚ[X]), (X : ℚ[X])), (1, 0)} : Set (ℚ[X] × ℚ[X])) :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  have hf : f = (1, 0) * (f.1, f.1) + (1 - (1, 0)) * (f.2, f.2) := by ext <;> simp
  rw [hf]
  exact add_mem (mul_mem he (hX _)) (mul_mem (sub_mem (one_mem _) he) (hX _))

/-- The anchor of `swapAction` sends `a ⊗ c` to `ca · d/dX`. (Helper.) -/
theorem swapAction_anchor_tmul (a : ℚ[X] × ℚ[X]) (c : ℚ) :
    swapAction.anchor (a ⊗ₜ c) = a • c • dXPair :=
  anchor_tmul swapAction a c

/-- The anchor of `swapAction` is injective. (Helper.) -/
theorem swapAction_anchor_injective : Function.Injective swapAction.anchor := by
  have key : ∀ x : (ℚ[X] × ℚ[X]) ⊗[ℚ] ℚ, x = (TensorProduct.rid ℚ (ℚ[X] × ℚ[X]) x) ⊗ₜ 1 := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a c => rw [TensorProduct.rid_tmul, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    | add x y hx hy => rw [map_add, TensorProduct.add_tmul, ← hx, ← hy]
  intro x y hxy
  apply (TensorProduct.rid ℚ (ℚ[X] × ℚ[X])).injective
  have := congrArg (fun D : Derivation ℚ (ℚ[X] × ℚ[X]) (ℚ[X] × ℚ[X]) => D (X, X)) hxy
  rw [key x, key y] at this
  simpa [swapAction_anchor_tmul, dXPair_apply, Prod.mk_one_one] using this

/-- The anchor of `swapAction` is surjective: `E = E(X, X) · d/dX`. (Helper.) -/
theorem swapAction_anchor_surjective : Function.Surjective swapAction.anchor := by
  intro E
  refine ⟨E (X, X) ⊗ₜ 1, Derivation.ext_of_adjoin_eq_top _ adjoin_pair_eq_top ?_⟩
  rintro _ (rfl | rfl)
  · simp [swapAction_anchor_tmul, dXPair_apply, Prod.mk_one_one]
  · simp [swapAction_anchor_tmul, derivation_idem]

/-- The algebra `ℚ[X] × ℚ[X]` is finitely generated. (Helper.) -/
theorem finiteType_pair : Algebra.FiniteType ℚ (ℚ[X] × ℚ[X]) :=
  ⟨⟨{((X : ℚ[X]), (X : ℚ[X])), (1, 0)}, by rw [Finset.coe_pair]; exact adjoin_pair_eq_top⟩⟩

/-- The maps of functions on pairs of points of a fibre. (Helper.) -/
theorem bijective_torsorMap_swap (σ : ℤˣ → ((ℚ[X] × ℚ[X]) →ₐ[ℚ[X]] (ℚ[X] × ℚ[X])))
    (hσ1 : ∀ f, σ 1 f = f) (hσ2 : ∀ f, σ (-1) f = f.swap) :
    Function.Bijective (Algebra.TensorProduct.torsorMap σ) := by
  let e₁ : ℚ[X] × ℚ[X] := (1, 0)
  let e₂ : ℚ[X] × ℚ[X] := (0, 1)
  have dec : ∀ w : (ℚ[X] × ℚ[X]) ⊗[ℚ[X]] (ℚ[X] × ℚ[X]), ∃ a₁ a₂ : ℚ[X] × ℚ[X],
      w = a₁ ⊗ₜ e₁ + a₂ ⊗ₜ e₂ := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | tmul a b =>
      refine ⟨b.1 • a, b.2 • a, ?_⟩
      rw [TensorProduct.smul_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_add]
      congr 1
      ext <;> simp [e₁, e₂]
    | add x y hx hy =>
      obtain ⟨a₁, a₂, rfl⟩ := hx
      obtain ⟨b₁, b₂, rfl⟩ := hy
      exact ⟨a₁ + b₁, a₂ + b₂, by rw [TensorProduct.add_tmul, TensorProduct.add_tmul]; abel⟩
  have ev (a₁ a₂ : ℚ[X] × ℚ[X]) (κ : ℤˣ) :
      Algebra.TensorProduct.torsorMap σ (a₁ ⊗ₜ e₁ + a₂ ⊗ₜ e₂) κ =
        a₁ * σ κ e₁ + a₂ * σ κ e₂ := by
    rw [map_add, Pi.add_apply, torsorMap_tmul, torsorMap_tmul]
  refine ⟨(injective_iff_map_eq_zero _).2 fun w hw => ?_, fun φ => ?_⟩
  · obtain ⟨a₁, a₂, rfl⟩ := dec w
    have h1 := congrFun hw 1
    have h2 := congrFun hw (-1)
    rw [ev, hσ1, hσ1] at h1
    rw [ev, hσ2, hσ2] at h2
    simp only [e₁, e₂, Prod.swap_prod_mk, Pi.zero_apply, Prod.ext_iff, Prod.fst_add,
      Prod.snd_add, Prod.fst_mul, Prod.snd_mul, Prod.fst_zero, Prod.snd_zero, mul_one,
      mul_zero, add_zero, zero_add] at h1 h2
    have ha₁ : a₁ = 0 := Prod.ext h1.1 h2.2
    have ha₂ : a₂ = 0 := Prod.ext h2.1 h1.2
    rw [ha₁, ha₂, TensorProduct.zero_tmul, TensorProduct.zero_tmul, add_zero]
  · refine ⟨((φ 1).1, (φ (-1)).2) ⊗ₜ e₁ + ((φ (-1)).1, (φ 1).2) ⊗ₜ e₂, funext fun κ => ?_⟩
    rw [ev]
    rcases Int.units_eq_one_or κ with rfl | rfl
    · rw [hσ1, hσ1]
      ext <;> simp [e₁, e₂]
    · rw [hσ2, hσ2]
      ext <;> simp [e₁, e₂]

/-- Genuine data: the trivial `ℤ/2`-torsor `π : 𝔸¹ ⊔ 𝔸¹ → 𝔸¹` (`π^* p = (p, p)`), `P = ℤˣ`
swapping the copies, `𝔩 = ℚ` acting by `d/dX` on each copy, formally freely and transitively.
Catalogue: rt-def-structure-variety-x. -/
noncomputable def doubleCover : LieAlgebra.LPStructure swapPair (ℚ[X] × ℚ[X]) ℚ[X] :=
  have := finiteType_pair
  ComplementaryLemmas.lpStructureOfFinite swapAction diagHom
    (fun κ b => by
      rcases Int.units_eq_one_or κ with rfl | rfl
      · exact swapHom_one _
      · exact swapHom_neg_one _)
    (inferInstance : Module.FaithfullyFlat ℚ[X] (ℚ[X] × ℚ[X]))
    (bijective_torsorMap_swap _ swapHom_one swapHom_neg_one)
    ⟨swapAction_anchor_injective, swapAction_anchor_surjective⟩

/-- The trivial `ℤ/2`-torsor `𝔸¹ ⊔ 𝔸¹ → 𝔸¹` (`π^* p = (p, p)`) carries an `(𝔩, P)`-structure,
`P = ℤˣ` swapping the copies and `𝔩 = ℚ` acting by `d/dX`.
Catalogue: rt-def-structure-variety-x. -/
theorem exists_lpStructure_doubleCover :
    ∃ s : LieAlgebra.LPStructure swapPair (ℚ[X] × ℚ[X]) ℚ[X], s.proj = diagHom :=
  ⟨doubleCover, rfl⟩

/-- The trivial action of `P = ℤˣ` on `𝔸¹ → 𝔸¹` (`π = id`, `𝔩 = ℚ` by `d/dX`) is not an
`(𝔩, P)`-structure: `𝔸¹ → 𝔸¹` is not a `ℤ/2`-torsor (`A ⊗_A A = A` is not `A × A`).
Catalogue: rt-def-structure-variety-x. -/
theorem not_exists_lpStructure_trivialAction :
    ¬ ∃ s : LieAlgebra.LPStructure swapPair ℚ[X] ℚ[X], s.action.groupAction = 1 := by
  rintro ⟨s, hs⟩
  have ht := s.torsor
  let _ : Algebra ℚ[X] ℚ[X] := s.proj.toRingHom.toAlgebra
  set σ := fun κ : ℤˣ => ({ (s.action.groupAction κ : ℚ[X] →ₐ[ℚ] ℚ[X]) with
    commutes' := s.fibrewise κ } : ℚ[X] →ₐ[ℚ[X]] ℚ[X]) with hσ
  obtain ⟨w, hw⟩ := (ht.2 ▸ swapPair.regular.valued_eq_top ℚ[X] ▸ trivial :
    (fun κ => if κ = 1 then 1 else 0) ∈ Set.range (Algebra.TensorProduct.torsorMap σ))
  have e : σ (-1) = σ 1 := AlgHom.ext fun b => by simp [σ, hs]
  have h1 := congrFun hw 1
  have h2 := congrFun hw (-1)
  change Algebra.TensorProduct.productMap (AlgHom.id _ _) (σ 1) w = _ at h1
  change Algebra.TensorProduct.productMap (AlgHom.id _ _) (σ (-1)) w = _ at h2
  rw [e, h1] at h2
  simp at h2

end ConventionsSanity
