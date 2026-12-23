import Canon.Other.Proofs.Lemmas.Manifold.Loop.HomologyClass
import Canon.Other.Proofs.Lemmas.Manifold.SumFactor
import Canon.Other.Proofs.Manifold.LoopHomology
import Canon.Other.Proofs.Manifold.RelativeCohomology
import Canon.Other.Proofs.Manifold.StandardOrientation
import Canon.Other.Proofs.QuantumGroup.Unrolled.WeightModule
import Canon.Other.Proofs.TQFT.Weighted.ExtendedSurface
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Decorated surfaces of the non-semisimple topological field theory

A decorated surface is a closed oriented surface with a base point on each component and an order
of the components, finitely many framed points coloured by weight modules of unrolled quantum
`sl₂`, a class in the first cohomology of the complement of the points relative to the base points
with values in `ℂ / 2ℤ`, which gives the degrees of the colours, and a Lagrangian.

## Main definitions

* `Canon.IsPointMeridian`: anticlockwise meridians of a point on an oriented surface.
* `Canon.DecoratedSurface r`, with `DecoratedSurface.empty` and `DecoratedSurface.disjointUnion`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

/-- An anticlockwise meridian of the point `p` of the set `P` on an oriented surface: the
image of the unit circle under a positively oriented copy of the plane whose only point in `P` is
its origin, sent to `p`.

-/
def IsPointMeridian (S : ClosedOrientedManifold 2) (P : Set S.carrier) (p : S.carrier)
    (γ : C(Circle, ↥Pᶜ)) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 2) → S.carrier, (∀ x, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ φ x) ∧
    Function.Injective φ ∧ IsOrientationPreserving (standardOrientation 2) S.orientation φ ∧
    (∀ x, φ x ∈ P ↔ x = 0) ∧ φ 0 = p ∧
    ∀ w : Circle, (γ w : S.carrier) = φ !₂[(w : ℂ).re, (w : ℂ).im]

/-- A decorated surface `(Σ, {pᵢ}, ω, L)`: a closed oriented surface whose components are numbered
and each carry one base point; framed signed points off the base points, coloured by weight
modules; a class of the complement of the points relative to the base points with values in
`ℂ / 2ℤ`, whose value on the meridian of a point is the degree of its colour; and a Lagrangian.
The meridian of a negative point runs anticlockwise.

-/
structure DecoratedSurface (r : ℕ) [r.AtLeastTwo] extends ExtendedSurface where
  /-- The number of components. -/
  numComponents : ℕ
  /-- The base points, in the order of the components. -/
  basePoint : Fin numComponents → surface.carrier
  bijective_component :
    Function.Bijective fun i ↦ (ConnectedComponents.mk (basePoint i) :
      ConnectedComponents surface.carrier)
  /-- The number of marked points. -/
  numPoints : ℕ
  /-- The marked points, with their tangent vectors. -/
  point : Fin numPoints → TangentBundle (𝓡 2) surface.carrier
  vector_ne_zero : ∀ i, ((point i).2 : EuclideanSpace ℝ (Fin 2)) ≠ 0
  injective_point : Function.Injective fun i ↦ (point i).proj
  point_ne_basePoint : ∀ i j, (point i).proj ≠ basePoint j
  /-- The signs, `true` for `+`. -/
  sign : Fin numPoints → Bool
  /-- The colours. -/
  colour : Fin numPoints → UnrolledWeightModule r
  /-- The cohomology class. -/
  omega : RelativeCohomologyOne ↥(range fun i ↦ (point i).proj)ᶜ
    (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹' range basePoint)
  omega_meridian : ∀ (i : Fin numPoints) (γ : C(Circle, ↥(range fun i ↦ (point i).proj)ᶜ)),
    IsPointMeridian surface (range fun i ↦ (point i).proj) (point i).proj γ →
      UnrolledWeightModule.weightDegree
        ((if sign i then (-1 : ℤ) else 1) •
          RelativeCohomologyOne.toHomologyHom omega (loopHomologyClass γ)) (colour i)

namespace DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo]

/-- The set of the marked points. -/
abbrev points (S : DecoratedSurface r) : Set S.surface.carrier := range fun i ↦ (S.point i).proj

/-- The complement of the marked points. -/
abbrev Punctured (S : DecoratedSurface r) : Type := ↥S.pointsᶜ

/-- The base points, as points of the complement of the marked points. -/
abbrev baseSet (S : DecoratedSurface r) : Set S.Punctured := Subtype.val ⁻¹' range S.basePoint

variable (r) in
/-- The empty decorated surface, the unit for disjoint union.
-/
def empty : DecoratedSurface r where
  toExtendedSurface := ExtendedSurface.empty
  numComponents := 0
  basePoint := Fin.elim0
  bijective_component :=
    ⟨fun i ↦ i.elim0, fun c ↦ ConnectedComponents.surjective_coe c |>.choose |> isEmptyElim⟩
  numPoints := 0
  point := Fin.elim0
  vector_ne_zero i := i.elim0
  injective_point i := i.elim0
  point_ne_basePoint i := i.elim0
  sign := Fin.elim0
  colour := Fin.elim0
  omega := 0
  omega_meridian i := i.elim0

/-! ### Disjoint union -/

variable (S T : DecoratedSurface r)

/-- The base points of a disjoint union, those of the first surface first. -/
def sumBasePoint :
    Fin (S.numComponents + T.numComponents) → S.surface.carrier ⊕ T.surface.carrier :=
  Sum.map S.basePoint T.basePoint ∘ finSumFinEquiv.symm

/-- The points of a disjoint union, those of the first surface first, with their vectors. -/
def sumPoint (i : Fin (S.numPoints + T.numPoints)) :
    TangentBundle (𝓡 2) (S.surface.carrier ⊕ T.surface.carrier) :=
  match finSumFinEquiv.symm i with
  | Sum.inl a => ⟨Sum.inl (S.point a).proj, (S.point a).2⟩
  | Sum.inr b => ⟨Sum.inr (T.point b).proj, (T.point b).2⟩

lemma sumPoint_proj (i : Fin (S.numPoints + T.numPoints)) :
    (S.sumPoint T i).proj = Sum.map (fun a ↦ (S.point a).proj) (fun b ↦ (T.point b).proj)
      (finSumFinEquiv.symm i) := by
  unfold sumPoint
  cases finSumFinEquiv.symm i <;> rfl

lemma mem_range_sumPoint {x : S.surface.carrier ⊕ T.surface.carrier} :
    x ∈ range (fun i ↦ (S.sumPoint T i).proj) ↔ Sum.elim (· ∈ S.points) (· ∈ T.points) x := by
  simp only [sumPoint_proj, mem_range]
  rw [← finSumFinEquiv.exists_congr_left
    (p := fun j ↦ Sum.map (fun a ↦ (S.point a).proj) (fun b ↦ (T.point b).proj) j = x)]
  rcases x with x | x <;> simp

/-- The complement of the points of a disjoint union as the union of the complements. -/
def puncturedSplit :
    C(↥(range fun i ↦ (S.sumPoint T i).proj)ᶜ, S.Punctured ⊕ T.Punctured) where
  toFun q :=
    match q with
    | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, fun h ↦ hx ((S.mem_range_sumPoint T (x := Sum.inl x)).2 h)⟩
    | ⟨Sum.inr y, hy⟩ => Sum.inr ⟨y, fun h ↦ hy ((S.mem_range_sumPoint T (x := Sum.inr y)).2 h)⟩
  continuous_toFun := by
    have hemb : Topology.IsOpenEmbedding (Sum.map (Subtype.val : S.Punctured → S.surface.carrier)
        (Subtype.val : T.Punctured → T.surface.carrier)) :=
      Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
        (continuous_subtype_val.sumMap continuous_subtype_val)
        (Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩)
        (((finite_range _).isClosed.isOpen_compl.isOpenMap_subtype_val).sumMap
          (finite_range _).isClosed.isOpen_compl.isOpenMap_subtype_val)
    rw [hemb.isEmbedding.continuous_iff]
    exact continuous_subtype_val.congr fun q ↦ by rcases q with ⟨x | x, h⟩ <;> rfl

lemma mapsTo_puncturedSplit :
    MapsTo (S.puncturedSplit T) (Subtype.val ⁻¹' range (S.sumBasePoint T))
      (Sum.elim (· ∈ S.baseSet) (· ∈ T.baseSet)) := by
  rintro ⟨x, hx⟩ ⟨i, hi⟩
  dsimp only [sumBasePoint, Function.comp] at hi
  cases h : finSumFinEquiv.symm i with
  | inl a =>
    rw [h] at hi
    rcases x with x | x
    · exact ⟨a, Sum.inl_injective hi⟩
    · exact absurd hi Sum.inl_ne_inr
  | inr b =>
    rw [h] at hi
    rcases x with x | x
    · exact absurd hi Sum.inr_ne_inl
    · exact ⟨b, Sum.inr_injective hi⟩

/-- The class of a disjoint union. -/
def sumOmega : RelativeCohomologyOne ↥(range fun i ↦ (S.sumPoint T i).proj)ᶜ
    (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹' range (S.sumBasePoint T)) :=
  RelativeCohomologyOne.map (S.puncturedSplit T) (S.mapsTo_puncturedSplit T)
    (RelativeCohomologyOne.sum S.omega T.omega)

/-- The connected components of a disjoint union correspond to those of the parts. -/
lemma bijective_sumBasePoint :
    Function.Bijective fun i ↦ (ConnectedComponents.mk (S.sumBasePoint T i) :
      ConnectedComponents (S.surface.carrier ⊕ T.surface.carrier)) := by
  have hcl : IsClopen
      (range (Sum.inl : S.surface.carrier → S.surface.carrier ⊕ T.surface.carrier)) :=
    ⟨isClosed_range_inl, isOpen_range_inl⟩
  refine ⟨fun i j h ↦ finSumFinEquiv.symm.injective ?_, fun c ↦ ?_⟩
  · dsimp only [sumBasePoint, Function.comp] at h
    have hc := ConnectedComponents.coe_eq_coe'.1 h
    cases hi : finSumFinEquiv.symm i with
    | inl a =>
      cases hj : finSumFinEquiv.symm j with
      | inl b =>
        rw [hi, hj] at h
        let f : S.surface.carrier ⊕ T.surface.carrier → S.surface.carrier :=
          Sum.elim id fun _ ↦ S.basePoint a
        have hf : Continuous f := by fun_prop
        exact congrArg Sum.inl (S.bijective_component.1 (congrArg hf.connectedComponentsMap h))
      | inr b =>
        rw [hi, hj] at hc
        obtain ⟨y, hy⟩ := isPreconnected_connectedComponent.subset_isClopen hcl
          ⟨_, hc, mem_range_self _⟩ mem_connectedComponent
        exact absurd hy Sum.inl_ne_inr
    | inr a =>
      cases hj : finSumFinEquiv.symm j with
      | inl b =>
        rw [hi, hj] at hc
        obtain ⟨y, hy⟩ := isPreconnected_connectedComponent.subset_isClopen hcl
          ⟨_, mem_connectedComponent, mem_range_self _⟩ hc
        exact absurd hy Sum.inl_ne_inr
      | inr b =>
        rw [hi, hj] at h
        let f : S.surface.carrier ⊕ T.surface.carrier → T.surface.carrier :=
          Sum.elim (fun _ ↦ T.basePoint a) id
        have hf : Continuous f := by fun_prop
        exact congrArg Sum.inr (T.bijective_component.1 (congrArg hf.connectedComponentsMap h))
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rcases x with x | x
    · obtain ⟨a, ha⟩ := S.bijective_component.2 (ConnectedComponents.mk x)
      refine ⟨finSumFinEquiv (Sum.inl a), ?_⟩
      simp only [sumBasePoint, Function.comp, Equiv.symm_apply_apply, Sum.map_inl]
      exact congrArg (continuous_inl.connectedComponentsMap :
        ConnectedComponents S.surface.carrier →
          ConnectedComponents (S.surface.carrier ⊕ T.surface.carrier)) ha
    · obtain ⟨b, hb⟩ := T.bijective_component.2 (ConnectedComponents.mk x)
      refine ⟨finSumFinEquiv (Sum.inr b), ?_⟩
      simp only [sumBasePoint, Function.comp, Equiv.symm_apply_apply, Sum.map_inr]
      exact congrArg (continuous_inr.connectedComponentsMap :
        ConnectedComponents T.surface.carrier →
          ConnectedComponents (S.surface.carrier ⊕ T.surface.carrier)) hb

/-- A meridian of a point in the first part of a disjoint union is the image of a meridian in
that part. -/
lemma exists_meridian_inl {a : Fin S.numPoints}
    {γ : C(Circle, ↥(range fun i ↦ (S.sumPoint T i).proj)ᶜ)}
    (hγ : IsPointMeridian (S.surface.disjointUnion T.surface)
      (range fun i ↦ (S.sumPoint T i).proj) (Sum.inl (S.point a).proj) γ) :
    ∃ γ' : C(Circle, S.Punctured), IsPointMeridian S.surface S.points (S.point a).proj γ' ∧
      (S.puncturedSplit T).comp γ = (⟨Sum.inl, continuous_inl⟩ : C(_, _)).comp γ' := by
  obtain ⟨φ, hφ, hinj, hpres, hP, h0, hw⟩ := hγ
  have hcl : IsClopen
      (range (Sum.inl : S.surface.carrier → S.surface.carrier ⊕ T.surface.carrier)) :=
    ⟨isClosed_range_inl, isOpen_range_inl⟩
  have hc : Continuous φ := continuous_iff_continuousAt.2 fun x ↦
      ((hφ x).mdifferentiableAt (by simp)).continuousAt
  have hin : ∀ x, ∃ y, Sum.inl y = φ x := fun x ↦
    (isPreconnected_range hc).subset_isClopen hcl ⟨_, ⟨0, rfl⟩, h0 ▸ mem_range_self _⟩ ⟨x, rfl⟩
  choose ψ hψ using hin
  have e : φ = Sum.inl ∘ ψ := funext fun x ↦ (hψ x).symm
  have hk : ∀ w : Circle, ψ !₂[(w : ℂ).re, (w : ℂ).im] ∉ S.points := fun w hmem ↦ (γ w).2
    (by rw [hw, e]; exact (S.mem_range_sumPoint T).2 hmem)
  have hψc : Continuous ψ := by
    rw [(Topology.IsEmbedding.inl :
      Topology.IsEmbedding (Sum.inl : S.surface.carrier → _ ⊕ T.surface.carrier)).continuous_iff]
    exact e ▸ hc
  let γ' : C(Circle, S.Punctured) := ⟨fun w ↦ ⟨_, hk w⟩, by fun_prop⟩
  refine ⟨γ', ⟨ψ, fun x ↦ ?_, fun x y h ↦ hinj (by rw [e]; exact congrArg Sum.inl h),
    fun x ↦ ?_, fun x ↦ ?_, Sum.inl_injective ((hψ 0).trans h0), fun w ↦ rfl⟩, ?_⟩
  · have h1 : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (Sum.inl ∘ ψ) x := e ▸ hφ x
    exact Manifold.isLocalDiffeomorphAt_of_comp_inl hψc.continuousAt h1
  · have h1 := hpres x
    rw [e] at h1
    exact Manifold.preservesOrientationAt_of_comp_inl
      ((Manifold.isLocalDiffeomorphAt_of_comp_inl hψc.continuousAt (e ▸ hφ x)).mdifferentiableAt
        (by simp)) h1
  · rw [← hP x, e]
    exact (S.mem_range_sumPoint T (x := Sum.inl (ψ x))).symm
  · refine ContinuousMap.ext fun w ↦ ?_
    have h1 : (γ w).1 = Sum.inl (γ' w).1 := (hw w).trans (congrFun e _)
    generalize hq : γ w = q at h1
    obtain ⟨q, hq'⟩ := q
    subst h1
    show S.puncturedSplit T (γ w) = _
    rw [hq]
    rfl

/-- A meridian of a point in the second part of a disjoint union is the image of a meridian in
that part. -/
lemma exists_meridian_inr {b : Fin T.numPoints}
    {γ : C(Circle, ↥(range fun i ↦ (S.sumPoint T i).proj)ᶜ)}
    (hγ : IsPointMeridian (S.surface.disjointUnion T.surface)
      (range fun i ↦ (S.sumPoint T i).proj) (Sum.inr (T.point b).proj) γ) :
    ∃ γ' : C(Circle, T.Punctured), IsPointMeridian T.surface T.points (T.point b).proj γ' ∧
      (S.puncturedSplit T).comp γ = (⟨Sum.inr, continuous_inr⟩ : C(_, _)).comp γ' := by
  obtain ⟨φ, hφ, hinj, hpres, hP, h0, hw⟩ := hγ
  have hcl : IsClopen
      (range (Sum.inr : T.surface.carrier → S.surface.carrier ⊕ T.surface.carrier)) :=
    ⟨isClosed_range_inr, isOpen_range_inr⟩
  have hc : Continuous φ :=
    continuous_iff_continuousAt.2 fun x ↦ ((hφ x).mdifferentiableAt (by simp)).continuousAt
  have hin : ∀ x, ∃ y, Sum.inr y = φ x := fun x ↦
    (isPreconnected_range hc).subset_isClopen hcl ⟨_, ⟨0, rfl⟩, h0 ▸ mem_range_self _⟩ ⟨x, rfl⟩
  choose ψ hψ using hin
  have e : φ = Sum.inr ∘ ψ := funext fun x ↦ (hψ x).symm
  have hk : ∀ w : Circle, ψ !₂[(w : ℂ).re, (w : ℂ).im] ∉ T.points := fun w hmem ↦ (γ w).2
    (by rw [hw, e]; exact (S.mem_range_sumPoint T).2 hmem)
  have hψc : Continuous ψ := by
    rw [(Topology.IsEmbedding.inr :
      Topology.IsEmbedding (Sum.inr : T.surface.carrier → S.surface.carrier ⊕ _)).continuous_iff]
    exact e ▸ hc
  let γ' : C(Circle, T.Punctured) := ⟨fun w ↦ ⟨_, hk w⟩, by fun_prop⟩
  refine ⟨γ', ⟨ψ, fun x ↦ ?_, fun x y h ↦ hinj (by rw [e]; exact congrArg Sum.inr h),
    fun x ↦ ?_, fun x ↦ ?_, Sum.inr_injective ((hψ 0).trans h0), fun w ↦ rfl⟩, ?_⟩
  · exact Manifold.isLocalDiffeomorphAt_of_comp_inr hψc.continuousAt (e ▸ hφ x)
  · have h1 := hpres x
    rw [e] at h1
    exact Manifold.preservesOrientationAt_of_comp_inr
      ((Manifold.isLocalDiffeomorphAt_of_comp_inr hψc.continuousAt (e ▸ hφ x)).mdifferentiableAt
        (by simp)) h1
  · rw [← hP x, e]
    exact (S.mem_range_sumPoint T (x := Sum.inr (ψ x))).symm
  · refine ContinuousMap.ext fun w ↦ ?_
    have h1 : (γ w).1 = Sum.inr (γ' w).1 := (hw w).trans (congrFun e _)
    generalize hq : γ w = q at h1
    obtain ⟨q, hq'⟩ := q
    subst h1
    show S.puncturedSplit T (γ w) = _
    rw [hq]
    rfl

/-- The class of a disjoint union on a closed curve is the value of the class of the part holding
the curve. -/
lemma sumOmega_loop (γ : C(Circle, ↥(range fun i ↦ (S.sumPoint T i).proj)ᶜ)) :
    RelativeCohomologyOne.toHomologyHom (S.sumOmega T) (loopHomologyClass γ) =
      RelativeCohomologyOne.toHomologyHom (RelativeCohomologyOne.sum S.omega T.omega)
        (loopHomologyClass ((S.puncturedSplit T).comp γ)) :=
  (RelativeCohomologyOne.toHomologyHom_map _ _ _ _).trans
    (congrArg _ (singularHomologyMap_loopHomologyClass _ γ))

/-- The disjoint union of two decorated surfaces: components and points of the first are numbered
first, the class restricts to the given ones and the Lagrangian is the sum of theirs.
-/
def disjointUnion : DecoratedSurface r where
  toExtendedSurface := S.toExtendedSurface.disjointUnion T.toExtendedSurface
  numComponents := S.numComponents + T.numComponents
  basePoint := S.sumBasePoint T
  bijective_component := S.bijective_sumBasePoint T
  numPoints := S.numPoints + T.numPoints
  point := S.sumPoint T
  vector_ne_zero i := by
    unfold sumPoint
    rcases finSumFinEquiv.symm i with a | b
    · exact S.vector_ne_zero a
    · exact T.vector_ne_zero b
  injective_point i j h := by
    simp only [sumPoint_proj] at h
    exact finSumFinEquiv.symm.injective
      (Sum.map_injective.2 ⟨S.injective_point, T.injective_point⟩ h)
  point_ne_basePoint i j := by
    rw [sumPoint_proj, sumBasePoint, Function.comp]
    rcases finSumFinEquiv.symm i with a | b <;> rcases finSumFinEquiv.symm j with c | e <;>
      simp [S.point_ne_basePoint, T.point_ne_basePoint]
  sign i := Sum.elim S.sign T.sign (finSumFinEquiv.symm i)
  colour i := Sum.elim S.colour T.colour (finSumFinEquiv.symm i)
  omega := S.sumOmega T
  omega_meridian i γ hγ := by
    rw [sumPoint_proj] at hγ
    rcases hi : finSumFinEquiv.symm i with a | b
    · rw [hi] at hγ
      obtain ⟨γ', hγ', e⟩ := S.exists_meridian_inl T hγ
      have h := S.omega_meridian a γ' hγ'
      rw [S.sumOmega_loop T γ, e, ← singularHomologyMap_loopHomologyClass,
        show RelativeCohomologyOne.toHomologyHom (RelativeCohomologyOne.sum S.omega T.omega)
            (singularHomologyMap 1 ⟨Sum.inl, continuous_inl⟩ (loopHomologyClass γ')) =
          RelativeCohomologyOne.toHomologyHom S.omega (loopHomologyClass γ') from
        (RelativeCohomologyOne.toHomologyHom_map _ (fun _ h ↦ h) _ _).symm.trans
          (DFunLike.congr_fun (congrArg _ (RelativeCohomologyOne.map_inl_sum _ _)) _)]
      exact h
    · rw [hi] at hγ
      obtain ⟨γ', hγ', e⟩ := S.exists_meridian_inr T hγ
      have h := T.omega_meridian b γ' hγ'
      rw [S.sumOmega_loop T γ, e, ← singularHomologyMap_loopHomologyClass,
        show RelativeCohomologyOne.toHomologyHom (RelativeCohomologyOne.sum S.omega T.omega)
            (singularHomologyMap 1 ⟨Sum.inr, continuous_inr⟩ (loopHomologyClass γ')) =
          RelativeCohomologyOne.toHomologyHom T.omega (loopHomologyClass γ') from
        (RelativeCohomologyOne.toHomologyHom_map _ (fun _ h ↦ h) _ _).symm.trans
          (DFunLike.congr_fun (congrArg _ (RelativeCohomologyOne.map_inr_sum _ _)) _)]
      exact h

end DecoratedSurface

end Canon

end
