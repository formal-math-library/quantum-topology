import Canon.Topology.Stratified.VariFraming.FrameChange
import Canon.Lemmas.Topology.TangentialLift
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.Topology.Homotopy.Equiv


open CategoryTheory MonoidalCategory Simplicial Opposite TopologicalSpace
open scoped unitInterval

namespace TopCat

noncomputable def toSSetEdgeTime {n : ℕ} (τ : Fin (n + 1) → Fin 2)
    (z : stdSimplex ℝ (Fin (n + 1))) : I :=
  ⟨stdSimplex.map τ z 1, stdSimplex.zero_le _ _, stdSimplex.le_one _ _⟩

theorem continuous_toSSetEdgeTime {n : ℕ} (τ : Fin (n + 1) → Fin 2) :
    Continuous (toSSetEdgeTime τ) :=
  ((continuous_apply 1).comp
    (continuous_subtype_val.comp (stdSimplex.continuous_map τ))).subtype_mk _

theorem toSSetEdgeTime_const_zero {n : ℕ} (z : stdSimplex ℝ (Fin (n + 1))) :
    toSSetEdgeTime (fun _ => 0) z = 0 := by
  apply Subtype.ext
  simp [toSSetEdgeTime, FunOnFinite.linearMap_apply_apply]

theorem toSSetEdgeTime_const_one {n : ℕ} (z : stdSimplex ℝ (Fin (n + 1))) :
    toSSetEdgeTime (fun _ => 1) z = 1 := by
  apply Subtype.ext
  simp [toSSetEdgeTime, FunOnFinite.linearMap_apply_apply, stdSimplex.sum_eq_one]

theorem toSSetEdgeTime_map {m n : ℕ} (θ : Fin (m + 1) → Fin (n + 1)) (τ : Fin (n + 1) → Fin 2)
    (z : stdSimplex ℝ (Fin (m + 1))) :
    toSSetEdgeTime τ (stdSimplex.map θ z) = toSSetEdgeTime (τ ∘ θ) z := by
  apply Subtype.ext
  simp only [toSSetEdgeTime, stdSimplex.map_comp_apply]

variable {X Y : TopCat.{0}} {f g : C(X, Y)}

noncomputable def toSSetHomotopy (F : ContinuousMap.Homotopy f g) :
    SSet.Homotopy (toSSet.map (ofHom f)) (toSSet.map (ofHom g)) where
  h :=
    { app n := TypeCat.ofHom fun p => (toSSetObjEquiv Y n).symm
        ⟨fun z => F (toSSetEdgeTime (SSet.stdSimplex.objEquiv p.2).toOrderHom z,
            toSSetObjEquiv X n p.1 z),
          F.continuous.comp ((continuous_toSSetEdgeTime _).prodMk (ContinuousMap.continuous _))⟩
      naturality n m θ := by
        ext p
        apply (toSSetObjEquiv Y m).injective
        ext z
        change F (toSSetEdgeTime (SSet.stdSimplex.objEquiv (Δ[1].map θ p.2)).toOrderHom z, _) =
          F (toSSetEdgeTime (SSet.stdSimplex.objEquiv p.2).toOrderHom
            (stdSimplex.map θ.unop.toOrderHom z), _)
        rw [toSSetEdgeTime_map]
        rfl }
  h₀ := by
    ext n x
    apply (toSSetObjEquiv Y n).injective
    ext z
    change F (toSSetEdgeTime (fun _ => 0) z, _) = _
    rw [toSSetEdgeTime_const_zero, F.apply_zero]
    rfl
  h₁ := by
    ext n x
    apply (toSSetObjEquiv Y n).injective
    ext z
    change F (toSSetEdgeTime (fun _ => 1) z, _) = _
    rw [toSSetEdgeTime_const_one, F.apply_one]
    rfl
  rel := by
    ext n ⟨⟨x, hx⟩, _⟩
    exact hx.elim

end TopCat

namespace SSet

variable {A B C : SSet.{0}}

theorem eqvGen_homotopy_comp_right {a b : A ⟶ B} (k : B ⟶ C)
    (h : Relation.EqvGen (fun a b : A ⟶ B ↦ Nonempty (SSet.Homotopy a b)) a b) :
    Relation.EqvGen (fun a b : A ⟶ C ↦ Nonempty (SSet.Homotopy a b)) (a ≫ k) (b ≫ k) := by
  induction h with
  | rel x y H =>
    exact .rel _ _ (H.map fun (H : SSet.Homotopy x y) => (RelativeMorphism.Homotopy.postcomp H
      (RelativeMorphism.botEquiv.symm k) (φψ := Subcomplex.isInitialBot.to _)
      (Subcomplex.isInitialBot.hom_ext _ _) : SSet.Homotopy (x ≫ k) (y ≫ k)))
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

theorem eqvGen_homotopy_comp_left {a b : B ⟶ C} (k : A ⟶ B)
    (h : Relation.EqvGen (fun a b : B ⟶ C ↦ Nonempty (SSet.Homotopy a b)) a b) :
    Relation.EqvGen (fun a b : A ⟶ C ↦ Nonempty (SSet.Homotopy a b)) (k ≫ a) (k ≫ b) := by
  induction h with
  | rel x y H =>
    exact .rel _ _ (H.map fun (H : SSet.Homotopy x y) => (RelativeMorphism.Homotopy.precomp H
      (RelativeMorphism.botEquiv.symm k) (φψ := Subcomplex.isInitialBot.to _)
      (Subcomplex.isInitialBot.hom_ext _ _) : SSet.Homotopy (k ≫ x) (k ≫ y)))
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

theorem isWeakEquivalence_of_homotopyInverse {f : A ⟶ B} (g : B ⟶ A)
    (H₁ : Nonempty (SSet.Homotopy (f ≫ g) (𝟙 A)))
    (H₂ : Nonempty (SSet.Homotopy (g ≫ f) (𝟙 B))) :
    SSet.IsWeakEquivalence f := by
  intro K _
  refine ⟨fun u => ⟨g ≫ u, ?_⟩, fun h h' hh => ?_⟩
  · have e := eqvGen_homotopy_comp_right u (.rel _ _ H₁)
    rw [Category.assoc, Category.id_comp] at e
    exact e
  · have e := eqvGen_homotopy_comp_left g hh
    have e₁ := eqvGen_homotopy_comp_right h (.rel _ _ H₂)
    have e₂ := eqvGen_homotopy_comp_right h' (.rel _ _ H₂)
    simp only [Category.assoc, Category.id_comp] at e e₁ e₂
    exact .trans _ _ _ (.symm _ _ e₁) (.trans _ _ _ e e₂)

end SSet

namespace TopCat

theorem isWeakEquivalence_toSSet_map {X Y : TopCat.{0}} (e : ContinuousMap.HomotopyEquiv X Y) :
    SSet.IsWeakEquivalence (toSSet.map (ofHom e.toFun)) := by
  refine SSet.isWeakEquivalence_of_homotopyInverse (toSSet.map (ofHom e.invFun)) ?_ ?_
  · have H := toSSetHomotopy e.left_inv.some
    rw [← Functor.map_comp, ← ofHom_comp]
    rw [ofHom_id, CategoryTheory.Functor.map_id] at H
    exact ⟨H⟩
  · have H := toSSetHomotopy e.right_inv.some
    rw [← Functor.map_comp, ← ofHom_comp]
    rw [ofHom_id, CategoryTheory.Functor.map_id] at H
    exact ⟨H⟩

end TopCat

namespace VectInj.Framed

theorem straight_unitTop {m n : NatPoset} (h : m.val ≤ n.val) :
    straight (unitTop.obj m) (unitTop.obj n) h = (unitTop.map m n).hom ⟨(), h⟩ :=
  Subtype.ext (Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ =>
    Subtype.ext (ContinuousLinearMap.ext fun _ => rfl))))

noncomputable def unitHomotopyEquiv (m n : NatPoset) :
    ContinuousMap.HomotopyEquiv {_u : Unit // m.val ≤ n.val}
      (HomSpace (unitTop.obj m) (unitTop.obj n)) where
  toFun := (unitTop.map m n).hom
  invFun := ⟨fun γ => ⟨(), dim_le_of_injective (base_injective γ)⟩,
    continuous_of_const fun _ _ => rfl⟩
  left_inv := by
    rw [show (⟨fun γ => ⟨(), dim_le_of_injective (base_injective γ)⟩,
        continuous_of_const fun _ _ => rfl⟩ :
          C(HomSpace (unitTop.obj m) (unitTop.obj n), {_u : Unit // m.val ≤ n.val})).comp
        (unitTop.map m n).hom = ContinuousMap.id _ from
      ContinuousMap.ext fun _ => Subsingleton.elim _ _]
    exact ContinuousMap.Homotopic.refl _
  right_inv := ⟨{
    toFun := fun q => truncate q.1 q.2
    continuous_toFun := continuous_truncate _ _
    map_zero_left := fun γ => (truncate_zero (dim_le_of_injective (base_injective γ)) γ).trans
      (straight_unitTop _)
    map_one_left := fun γ => truncate_one γ }⟩

theorem isWeakEquivalence_unit_map (m n : NatPoset.Simplicial) :
    SSet.IsWeakEquivalence ((EnrichedFunctor.transport TopCat.toSSet unitTop).map m n) :=
  TopCat.isWeakEquivalence_toSSet_map (X := TopCat.of _) (Y := TopCat.of _)
    (unitHomotopyEquiv m n)

theorem isDwyerKanEquivalence_unit :
    (EnrichedFunctor.transport TopCat.toSSet unitTop).IsDwyerKanEquivalence :=
  ⟨essSurj_homotopyCategoryMap_unit, isWeakEquivalence_unit_map⟩

theorem comp_unit_toVectInj :
    EnrichedFunctor.comp SSet.{0} (EnrichedFunctor.transport TopCat.toSSet unitTop)
      tangential.toVectInj = NatPoset.euclidean := rfl

variable {E : Type} [EnrichedCategory SSet.{0} E]

noncomputable def liftOfStrict {T : EnrichedFunctor SSet.{0} E VectInj.Simplicial}
    (φ : Stratified.StrictVariFraming T) : TangentialStructure.Lift tangential T :=
  TangentialStructure.Lift.ofStrict (τ := tangential)
    (EnrichedFunctor.comp SSet.{0} (Stratified.stratumDimension T)
      (EnrichedFunctor.transport TopCat.toSSet unitTop) : EnrichedFunctor SSet.{0} E Simplicial)
    φ.hom φ.inv φ.hom_inv_id φ.inv_hom_id

end VectInj.Framed

namespace NatPoset

abbrev AtMost (n : ℕ) : Type := {k : NatPoset // k.val ≤ n}

noncomputable instance instEnrichedCategoryAtMost (n : ℕ) :
    EnrichedCategory TopCat.{0} (AtMost n) where
  Hom m k := TopCat.of {_u : Unit // m.1.val ≤ k.1.val}
  id _ := TopCat.ofHom ⟨fun _ => ⟨(), le_rfl⟩, continuous_const⟩
  comp _ _ _ := TopCat.ofHom ⟨fun p => ⟨(), p.1.2.trans p.2.2⟩, continuous_of_const fun _ _ => rfl⟩
  id_comp _ _ := by ext
  comp_id _ _ := by ext
  assoc _ _ _ _ := by ext

end NatPoset

namespace VectInj.Framed

open SimplicialCategory

noncomputable def unitAtMostTop (n : ℕ) :
    EnrichedFunctor TopCat.{0} (NatPoset.AtMost n) (AtMost n) where
  obj k := ⟨unitTop.obj k.1, k.2⟩
  map m k := unitTop.map m.1 k.1
  map_id k := unitTop.map_id k.1
  map_comp l m k := unitTop.map_comp l.1 m.1 k.1

abbrev toHoAtMost {n : ℕ} (a : AtMost n) :
    HomotopyCategory (TransportEnrichment TopCat.toSSet.{0} (AtMost n)) := a

noncomputable def clsAtMost {n : ℕ} (a b : AtMost n) (γ : HomSpace a.1 b.1) :
    toHoAtMost a ⟶ toHoAtMost b :=
  SSet.π₀.mk (X := TopCat.toSSet.obj (TopCat.of (HomSpace a.1 b.1)))
    (vertex (T := TopCat.of (HomSpace a.1 b.1)) γ)

theorem clsAtMost_comp {n : ℕ} (a b c : AtMost n) (γ : HomSpace a.1 b.1)
    (δ : HomSpace b.1 c.1) :
    clsAtMost a b γ ≫ clsAtMost b c δ = clsAtMost a c (compFun (γ, δ)) := by
  change SSet.π₀.mk _ = SSet.π₀.mk _
  congr 1
  apply (TopCat.toSSetObjEquiv _ _).injective
  ext z
  erw [TransportEnrichment.eComp_eq TopCat.toSSet (C := AtMost n) a b c]
  erw [SSet.comp_app]
  erw [toSSetObjEquiv_map, toSSetObjEquiv_μ]
  simp only [vertex]
  rfl

theorem clsAtMost_id {n : ℕ} (a : AtMost n) :
    𝟙 (toHoAtMost a) = clsAtMost a a (idPath a.1) := by
  change SSet.π₀.mk _ = SSet.π₀.mk _
  congr 1

noncomputable def isoUnitAtMost {n : ℕ} (a : AtMost n) :
    toHoAtMost ((unitAtMostTop n).obj ⟨⟨a.1.dim⟩, a.2⟩) ≅ toHoAtMost a where
  hom := clsAtMost ((unitAtMostTop n).obj ⟨⟨a.1.dim⟩, a.2⟩) a
    (straight (unitTop.obj ⟨a.1.dim⟩) a.1 (Nat.le_refl _))
  inv := clsAtMost a ((unitAtMostTop n).obj ⟨⟨a.1.dim⟩, a.2⟩)
    (straight a.1 (unitTop.obj ⟨a.1.dim⟩) (Nat.le_refl _))
  hom_inv_id := (clsAtMost_comp _ _ _ _ _).trans
    ((congrArg _ (compFun_straight_unitTop a.1)).trans (clsAtMost_id _).symm)
  inv_hom_id := (clsAtMost_comp _ _ _ _ _).trans
    ((congrArg _ (compFun_straight_unitTop' a.1)).trans (clsAtMost_id _).symm)

theorem isDwyerKanEquivalence_unitAtMost (n : ℕ) :
    (EnrichedFunctor.transport TopCat.toSSet (unitAtMostTop n)).IsDwyerKanEquivalence where
  essSurj := ⟨fun a => ⟨⟨⟨a.1.dim⟩, a.2⟩, ⟨isoUnitAtMost a⟩⟩⟩
  isWeakEquivalence m k :=
    TopCat.isWeakEquivalence_toSSet_map (X := TopCat.of _) (Y := TopCat.of _)
      (unitHomotopyEquiv m.1 k.1)

variable {E : Type} [EnrichedCategory SSet.{0} E]

noncomputable def liftOfStrictAtMost {T : EnrichedFunctor SSet.{0} E VectInj.Simplicial}
    (φ : Stratified.StrictVariFraming T) (n : ℕ) (hT : ∀ X, (T.obj X).dim ≤ n) :
    TangentialStructure.Lift (tangentialAtMost n) T :=
  TangentialStructure.Lift.ofStrict (τ := tangentialAtMost n)
    { obj X := (⟨unitTop.obj ⟨(T.obj X).dim⟩, hT X⟩ : AtMost n)
      map X Y := (EnrichedFunctor.comp SSet.{0} (Stratified.stratumDimension T)
        (EnrichedFunctor.transport TopCat.toSSet unitTop)).map X Y
      map_id X := (EnrichedFunctor.comp SSet.{0} (Stratified.stratumDimension T)
        (EnrichedFunctor.transport TopCat.toSSet unitTop)).map_id X
      map_comp X Y Z := (EnrichedFunctor.comp SSet.{0} (Stratified.stratumDimension T)
        (EnrichedFunctor.transport TopCat.toSSet unitTop)).map_comp X Y Z }
    φ.hom φ.inv φ.hom_inv_id φ.inv_hom_id

section NoLift

open scoped NNReal

theorem false_of_comp_endpoint_eq_neg {a : Framed} (γ : HomSpace a a)
    {b : EuclideanSpace ℝ (Fin a.dim) →L[ℝ] EuclideanSpace ℝ (Fin 1)}
    (hb : Function.Injective b) (h1 : 1 ≤ a.dim) (hγ : b.comp (endpoint γ).1 = -b) : False := by
  let v : EuclideanSpace ℝ (Fin a.dim) := EuclideanSpace.single ⟨0, h1⟩ 1
  have hv : v ≠ 0 := by
    intro h
    have := congrArg (fun w : EuclideanSpace ℝ (Fin a.dim) => w ⟨0, h1⟩) h
    simp [v] at this
  let φ : ℝ≥0 → ℝ := fun t => b ((γ.1.1.2 t).1 v) 0
  have hφ : Continuous φ := by
    have : Continuous fun t => (γ.1.1.2 t).1 := continuous_subtype_val.comp γ.1.1.2.continuous
    exact (EuclideanSpace.proj (0 : Fin 1)).continuous.comp
      (b.continuous.comp (this.clm_apply continuous_const))
  have h0 : φ 0 = b v 0 := by
    change b ((γ.1.1.2 0).1 v) 0 = b v 0
    rw [γ.2, base_self]
    rfl
  have hL : φ γ.1.1.1 = -(b v 0) := by
    change b ((endpoint γ).1 v) 0 = -(b v 0)
    have := congrArg (fun f => f v 0) hγ
    simpa using this
  have hβ : b v 0 ≠ 0 := by
    intro h
    apply hv
    apply hb
    rw [map_zero]
    ext j
    fin_cases j
    exact h
  have hmem : ∃ t, φ t = 0 := by
    rcases le_total 0 (b v 0) with h | h
    · obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (zero_le : (0 : ℝ≥0) ≤ γ.1.1.1)
        hφ.continuousOn (show (0 : ℝ) ∈ Set.Icc (φ γ.1.1.1) (φ 0) by
          rw [h0, hL]; constructor <;> linarith)
      exact ⟨t, ht⟩
    · obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ γ.1.1.1)
        hφ.continuousOn (show (0 : ℝ) ∈ Set.Icc (φ 0) (φ γ.1.1.1) by
          rw [h0, hL]; constructor <;> linarith)
      exact ⟨t, ht⟩
  obtain ⟨t, ht⟩ := hmem
  have hz : b ((γ.1.1.2 t).1 v) = b 0 := by
    rw [map_zero]
    ext j
    fin_cases j
    exact ht
  exact hv ((γ.1.1.2 t).2 ((hb hz).trans (map_zero _).symm))

theorem toSSetObjEquiv_tensorHom_eComp {U U' : SSet.{0}} {P Q R : VectInj.Simplicial}
    (f : U ⟶ (P ⟶[SSet.{0}] Q)) (g : U' ⟶ (Q ⟶[SSet.{0}] R)) (n : SimplexCategoryᵒᵖ)
    (x : (U ⊗ U').obj n) (z) :
    (TopCat.toSSetObjEquiv ((show VectInj from P) ⟶[TopCat.{0}] (show VectInj from R)) n
      (((f ⊗ₘ g) ≫ eComp SSet.{0} P Q R).app n x) z).1 =
      (TopCat.toSSetObjEquiv ((show VectInj from Q) ⟶[TopCat.{0}] (show VectInj from R)) n
        (g.app n x.2) z).1.comp
      (TopCat.toSSetObjEquiv ((show VectInj from P) ⟶[TopCat.{0}] (show VectInj from Q)) n
        (f.app n x.1) z).1 :=
  congrArg (fun p => p.2.1.comp p.1.1) (toSSetObjEquiv_μ n (f.app n x.1) (g.app n x.2) z)

theorem isEmpty_lift_id :
    IsEmpty (TangentialStructure.Lift tangential
      (EnrichedFunctor.id SSet.{0} VectInj.Simplicial)) := by
  refine ⟨fun L => ?_⟩
  let X₀ : VectInj.Simplicial := show VectInj.Simplicial from VectInj.mk 1
  let m : {f : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) // Function.Injective f} :=
    ⟨-ContinuousLinearMap.id ℝ _, fun x y h => neg_injective (by simpa using h)⟩
  have h := L.vertexPos (fun a γ => ?_) X₀ (fun X hX => congrArg VectInj.mk hX)
    ((TopCat.toSSetObjEquiv ((⟨1⟩ : VectInj) ⟶[TopCat.{0}] ⟨1⟩) (op ⦋0⦌)).symm
      (ContinuousMap.const _ m))
  · change 0 < LinearMap.det (-(LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _)) at h
    rw [← neg_one_smul ℝ (LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _), LinearMap.det_smul,
      finrank_euclideanSpace_fin, pow_one, LinearMap.det_id] at h
    norm_num at h
  · let g : HomSpace a a := TopCat.toSSetObjEquiv (TopCat.of (HomSpace a a)) (op ⦋0⦌) γ default
    have hg := VectInj.det_pos_congr g.1.1.2 0 g.1.1.1
    refine hg.1 ?_
    rw [g.2]
    exact (base_self (show Framed from a)).symm ▸ (by simp)

end NoLift

end VectInj.Framed
