import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.TangleGeneral.Values.Proofs.FibrewiseContractible
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InvertibleSimplices
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Power

/-!
# Universal caps over all parameters from those at aligned ones

The caps over all parameters form a space `Q` fibred over the parameters `T` and the endpoint
`E`, and the universal ones are a union `P` of its components, so they are carried along paths of
parameters.  Hence they are, by their endpoint, the pairs of a parameter and an endpoint as soon
as this holds over one parameter in each component: the aligned ones, where the caps are units of
adjunctions.

A union of components is given as the image of a fibration, for instance of the extensions of a
cap over a birth; being in it then means to extend.

## Main results

* `TangleGeneral.Values.mk_mem_range_mapπ₀_iff`: the image of a fibration.
* `TangleGeneral.Values.isPullback_componentsSubcomplex`: the chosen components over one
  parameter.
* `TangleGeneral.Values.isWeakEquivalence_components_of_aligned`: the criterion.
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd toUnit)
open SSet.modelCategoryQuillen
open Canon (componentsSubcomplex componentsLift)

noncomputable section

namespace TangleGeneral.Values

variable {R Q T E : SSet.{0}}

/-- A point in the component of the image of a point of a fibration over a Kan complex has a
point over it. -/
theorem exists_app_eq_of_π₀_mk_eq [SSet.KanComplex Q] (g : R ⟶ Q) [Fibration g] (r : R _⦋0⦌)
    (q : Q _⦋0⦌) (h : SSet.π₀.mk (g.app (op ⦋0⦌) r) = SSet.π₀.mk q) :
    ∃ r', g.app (op ⦋0⦌) r' = q := by
  obtain ⟨e⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ h
  have hv : ∀ i : Fin 2, SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0}) ≫
        (HigherCat.intervalVertex i : Δ[0] ⟶ Δ[1]) := fun _ ↦ (SSet.comp_const _ _).symm
  obtain ⟨G, hG, -⟩ := HigherCat.exists_lift_homotopy g 0 (SSet.const r : (Δ[0] : SSet.{0}) ⟶ R)
    (snd _ _ ≫ SSet.yonedaEquiv.symm e.edge) (by
      rw [CartesianMonoidalCategory.lift_snd_assoc, hv 0, Category.assoc,
        HigherCat.intervalVertex_zero_comp_edge, SSet.comp_const, SSet.const_comp])
  refine ⟨SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ G), ?_⟩
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hG, CartesianMonoidalCategory.lift_snd_assoc, hv 1,
    Category.assoc, HigherCat.intervalVertex_one_comp_edge, SSet.comp_const,
    SSet.yonedaEquiv_const]

/-- A point is in a component of the image of a fibration exactly when it has a preimage. -/
theorem mk_mem_range_mapπ₀_iff [SSet.KanComplex Q] (g : R ⟶ Q) [Fibration g] (q : Q _⦋0⦌) :
    SSet.π₀.mk q ∈ Set.range (SSet.mapπ₀ g) ↔ ∃ r, g.app (op ⦋0⦌) r = q := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ⟨SSet.π₀.mk r, by rw [SSet.mapπ₀_mk, hr]⟩⟩
  obtain ⟨r, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  exact exists_app_eq_of_π₀_mk_eq g r q hc

/-- The chosen components of caps over one parameter are the chosen components, cut at it. -/
theorem isPullback_componentsSubcomplex (f : Q ⟶ T) (g : Q ⟶ E) (P : Set (SSet.π₀ Q))
    (a : T _⦋0⦌) :
    IsPullback
      (componentsLift P
        ((componentsSubcomplex _
          (SSet.mapπ₀ (pullback.fst f (SSet.const (X := Δ[0]) a)) ⁻¹' P)).ι ≫ pullback.fst _ _)
        fun z ↦ (SSet.mapπ₀_mk (pullback.fst f (SSet.const (X := Δ[0]) a)) _) ▸
          Canon.π₀_mk_mem_of_componentsSubcomplex _ z)
      ((componentsSubcomplex _
          (SSet.mapπ₀ (pullback.fst f (SSet.const (X := Δ[0]) a)) ⁻¹' P)).ι ≫
        pullback.fst f (SSet.const (X := Δ[0]) a) ≫ g)
      ((componentsSubcomplex Q P).ι ≫ lift f g)
      (lift (SSet.const a) (𝟙 E)) := by
  let A := pullback f (SSet.const (X := Δ[0]) a)
  let k : A ⟶ Q := pullback.fst _ _
  let K := componentsSubcomplex A (SSet.mapπ₀ k ⁻¹' P)
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ componentsLift _
    (pullback.lift (s.fst ≫ (componentsSubcomplex Q P).ι)
      (SSet.stdSimplex.isTerminalObj₀.from _) ?_) ?_) (fun s ↦ ?_) (fun s ↦ ?_)
    (fun s m h₁ h₂ ↦ ?_)⟩⟩
  · refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ lift f g) (Canon.componentsLift_ι P _ _))).trans ?_
    rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.comp_lift,
      CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.comp_lift,
      pullback.condition, Category.comp_id, SSet.comp_const, SSet.comp_const,
      CartesianMonoidalCategory.comp_lift]
    exact congrArg (lift · _) (SSet.comp_const _ _).symm
  · have e := congrArg (· ≫ fst T E) s.condition
    simp only [Category.assoc, lift_fst] at e
    rw [Category.assoc, e, SSet.comp_const, SSet.comp_const]
  · intro z
    show SSet.π₀.mk _ ∈ SSet.mapπ₀ k ⁻¹' P
    rw [Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, pullback.lift_fst]
    exact Canon.π₀_mk_mem_of_componentsSubcomplex P _
  · refine (cancel_mono (componentsSubcomplex Q P).ι).1 ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (_ ≫ ·) (Canon.componentsLift_ι P _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ k)
        (Canon.componentsLift_ι _ _ _)).trans (pullback.lift_fst _ _ _)))
  · have e := congrArg (· ≫ snd T E) s.condition
    simp only [Category.assoc, lift_snd, Category.comp_id] at e
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ k ≫ g)
      (Canon.componentsLift_ι _ _ _)).trans ?_)
    rw [pullback.lift_fst_assoc, Category.assoc]
    exact e
  · refine (cancel_mono K.ι).1 (Eq.trans ?_ (Canon.componentsLift_ι _ _ _).symm)
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [pullback.lift_fst, Category.assoc]
    exact (congrArg (m ≫ ·) (Canon.componentsLift_ι P _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁))

/-- A weak equivalence and fibration onto a Kan complex has contractible fibres. -/
theorem isWeakEquivalence_toUnit_fibre [SSet.KanComplex E] (u : R ⟶ E) [Fibration u]
    (h : Canon.IsWeakEquivalence u) (e : E _⦋0⦌) :
    HigherCat.IsWeakEquivalence (toUnit (pullback u (SSet.const (X := Δ[0]) e))) := by
  have hs : Canon.IsWeakEquivalence (pullback.snd u (SSet.const (X := Δ[0]) e)) :=
    Canon.IsWeakEquivalence.of_rlp
      (MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) h.rlp_of_fibration)
  exact (HigherCat.isWeakEquivalence_toUnit_iff
    ((HigherCat.Bridge.isWeakEquivalence_iff _).1 hs)).2
      HigherCat.isWeakEquivalence_toUnit_stdSimplex_zero

/-- **Universal caps from the aligned ones.** Let the caps `Q` be fibred over parameters and
endpoints and `P` a set of components.  If over some parameter in each component of `T` the caps
in `P` are by their endpoints the points of `E`, then they are, over all parameters, the pairs of
a parameter and an endpoint. -/
theorem isWeakEquivalence_components_of_aligned [SSet.KanComplex T] [SSet.KanComplex E]
    (f : Q ⟶ T) (g : Q ⟶ E) [Fibration (lift f g)] (P : Set (SSet.π₀ Q))
    (h : ∀ t : T _⦋0⦌, ∃ a : T _⦋0⦌, SSet.π₀.mk t = SSet.π₀.mk a ∧
      Canon.IsWeakEquivalence ((componentsSubcomplex _
        (SSet.mapπ₀ (pullback.fst f (SSet.const (X := Δ[0]) a)) ⁻¹' P)).ι ≫
          pullback.fst f (SSet.const (X := Δ[0]) a) ≫ g)) :
    Canon.IsWeakEquivalence ((componentsSubcomplex Q P).ι ≫ lift f g) := by
  have := HigherCat.kanComplex_tensor T E
  have := Canon.fibration_componentsSubcomplex_ι Q P
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).2
    (TangleGeneral.isWeakEquivalence_of_contractible_fibres _ fun x ↦ ?_)
  obtain ⟨a, ha, hw⟩ := h x.1
  refine ⟨(a, x.2), ?_, ?_⟩
  · exact HigherCat.π₀_mk_prod_eq ha rfl
  have sq := isPullback_componentsSubcomplex f g P a
  let u := (componentsSubcomplex _
    (SSet.mapπ₀ (pullback.fst f (SSet.const (X := Δ[0]) a)) ⁻¹' P)).ι ≫
      pullback.fst f (SSet.const (X := Δ[0]) a) ≫ g
  have : Fibration u := HigherCat.fibration_of_isPullback sq
  have big := (IsPullback.of_hasPullback u (SSet.const (X := Δ[0]) x.2)).paste_horiz sq
  have e : SSet.const (X := Δ[0]) x.2 ≫ lift (SSet.const a) (𝟙 E) =
      SSet.const (Y := T ⊗ E) (a, x.2) := by
    rw [CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id]
    rfl
  rw [e] at big
  exact (HigherCat.isWeakEquivalence_toUnit_iff
    (HigherCat.isWeakEquivalence_of_isIso big.isoPullback.hom)).1
      (isWeakEquivalence_toUnit_fibre u hw x.2)

end TangleGeneral.Values
