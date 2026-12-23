import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DegreeCylinder
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.MappingCylinderUnique

/-!
# The calculus of degree shifts

Shifts by degrees add up, are carried along by relabellings of the outgoing surface, and every
degree cylinder is diffeomorphic to the shifted identity cylinder.

## Main results

* `Canon.DecoratedSurface.componentDegree_disjointUnion_inl`,
  `Canon.DecoratedSurface.componentDegree_disjointUnion_inr`;
* `Canon.DecoratedCobordism.degreeShift_zero`, `Canon.DecoratedCobordism.degreeShift_const`,
  `Canon.DecoratedCobordism.degreeShift_degreeShift`;
* `Canon.DecoratedCobordism.isDiffeomorphic_degreeShift_relabel`;
* `Canon.DecoratedCobordism.IsDegreeCylinder.isDiffeomorphic_degreeCylinder`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

variable {r : ℕ} [r.AtLeastTwo]

namespace DecoratedSurface

variable (S T : DecoratedSurface r)
  (a : Fin S.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  (b : Fin T.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))

/-- Locally constant functions that agree on the base points agree. -/
lemma eq_of_forall_basePoint {X : Type*} (f g : LocallyConstant S.surface.carrier X)
    (h : ∀ i, f (S.basePoint i) = g (S.basePoint i)) (x : S.surface.carrier) : f x = g x := by
  obtain ⟨i, hi⟩ := S.bijective_component.2 (ConnectedComponents.mk x)
  have hx : S.basePoint i ∈ connectedComponent x :=
    ConnectedComponents.coe_eq_coe'.1 hi
  exact (f.isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      mem_connectedComponent hx).trans ((h i).trans
    (g.isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      mem_connectedComponent hx).symm)

/-- The degree of a union on its first part. -/
lemma componentDegree_disjointUnion_inl (x : S.surface.carrier) :
    (S.disjointUnion T).componentDegree (Fin.append a b) (Sum.inl x) = S.componentDegree a x := by
  refine S.eq_of_forall_basePoint (((S.disjointUnion T).componentDegree (Fin.append a b)).comap
    ⟨Sum.inl, continuous_inl⟩) _ (fun i ↦ ?_) x
  show (S.disjointUnion T).componentDegree (Fin.append a b) (Sum.inl (S.basePoint i)) = _
  rw [show Sum.inl (S.basePoint i) = (S.disjointUnion T).basePoint (Fin.castAdd T.numComponents i)
    from (congrArg (Sum.map S.basePoint T.basePoint) (finSumFinEquiv_symm_apply_castAdd i)).symm]
  exact ((S.disjointUnion T).componentDegree_basePoint _ _).trans
    ((Fin.append_left a b i).trans (S.componentDegree_basePoint a i).symm)

/-- The degree of a union on its second part. -/
lemma componentDegree_disjointUnion_inr (x : T.surface.carrier) :
    (S.disjointUnion T).componentDegree (Fin.append a b) (Sum.inr x) = T.componentDegree b x := by
  refine T.eq_of_forall_basePoint (((S.disjointUnion T).componentDegree (Fin.append a b)).comap
    ⟨Sum.inr, continuous_inr⟩) _ (fun i ↦ ?_) x
  show (S.disjointUnion T).componentDegree (Fin.append a b) (Sum.inr (T.basePoint i)) = _
  rw [show Sum.inr (T.basePoint i) = (S.disjointUnion T).basePoint (Fin.natAdd S.numComponents i)
    from (congrArg (Sum.map S.basePoint T.basePoint) (finSumFinEquiv_symm_apply_natAdd i)).symm]
  exact ((S.disjointUnion T).componentDegree_basePoint _ _).trans
    ((Fin.append_right a b i).trans (T.componentDegree_basePoint b i).symm)

/-- The zero degree is zero everywhere. -/
@[simp] lemma componentDegree_zero (x : S.surface.carrier) : S.componentDegree 0 x = 0 := rfl

end DecoratedSurface

namespace DecoratedCobordism

open DecoratedSurface

variable {R S T : DecoratedSurface r}

private lemma eq_of_omega_eq {M : DecoratedCobordism R S} {a b} {h₁ h₂ h₃ h₄ h₁' h₂' h₃' h₄'}
    (e : a = b) :
    ({ M with omega := a, omega_inFace := h₁, omega_outFace := h₂, omega_meridian := h₃,
              admissible := h₄ } : DecoratedCobordism R S) =
      { M with omega := b, omega_inFace := h₁', omega_outFace := h₂', omega_meridian := h₃',
               admissible := h₄' } := by
  subst e
  rfl

/-- A shift by zero changes nothing. -/
theorem degreeShift_zero (M : DecoratedCobordism R S) : M.degreeShift 0 = M := by
  refine eq_of_omega_eq (M := M) (b := M.omega) ?_
  refine (congrArg (M.omega + ·) ((congrArg RelativeCohomologyOne.connecting
    (LocallyConstant.ext fun p ↦ ?_ : M.topFunction 0 M.finite_basePoints = 0)).trans
      (map_zero _))).trans (add_zero M.omega)
  show Function.extend M.bordism.outFace (S.componentDegree 0) 0 p.1.1 = 0
  by_cases h : ∃ y, M.bordism.outFace y = p.1.1
  · obtain ⟨y, hy⟩ := h
    rw [← hy, M.bordism.injective_outFace.extend_apply]
    rfl
  · exact Function.extend_apply' _ _ _ h

/-- Out of an empty surface, a shift by one degree on all components changes nothing. -/
theorem degreeShift_const [IsEmpty R.surface.carrier] (M : DecoratedCobordism R S)
    (c : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) : M.degreeShift (fun _ ↦ c) = M := by
  refine eq_of_omega_eq (M := M) (b := M.omega) ?_
  refine (congrArg (M.omega + ·) ((RelativeCohomologyOne.map_id _).symm.trans
    (RelativeCohomologyOne.map_connecting_eq_zero_of_extension (ContinuousMap.id M.Complement)
      (mapsTo_id _) _ (LocallyConstant.const _ c) fun p hp ↦ ?_))).trans (add_zero M.omega)
  show M.topDegree _ p.1 = c
  rcases hp with ⟨x, -, -⟩ | ⟨y, -, hy⟩
  · exact isEmptyElim x
  · rw [← hy, topDegree_outFace]
    rfl

/-- Two shifts one after the other are the shift by the sum. -/
theorem degreeShift_degreeShift (M : DecoratedCobordism R S)
    (ϕ ψ : Fin S.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    (M.degreeShift ϕ).degreeShift ψ = M.degreeShift (ϕ + ψ) := by
  refine eq_of_omega_eq (M := M) ?_
  show M.omega + RelativeCohomologyOne.connecting (M.topFunction ϕ M.finite_basePoints) +
      RelativeCohomologyOne.connecting (M.topFunction ψ M.finite_basePoints) =
    M.omega + RelativeCohomologyOne.connecting (M.topFunction (ϕ + ψ) M.finite_basePoints)
  rw [add_assoc, ← map_add]
  refine congrArg _ (congrArg _ (LocallyConstant.ext fun p ↦ ?_))
  show M.topDegree ϕ p.1.1 + M.topDegree ψ p.1.1 = M.topDegree (ϕ + ψ) p.1.1
  by_cases h : ∃ y, M.bordism.outFace y = p.1.1
  · obtain ⟨y, hy⟩ := h
    rw [← hy, topDegree_outFace, topDegree_outFace, topDegree_outFace]
    rfl
  · simp only [topDegree_of_forall_ne _ _ fun y hy ↦ h ⟨y, hy⟩, add_zero]

/-- A relabelling of the outgoing surface carries a shift to the shift by the carried degree. -/
theorem isDiffeomorphic_degreeShift_relabel (M : DecoratedCobordism R S) (L : Relabelling S T)
    {ϕ : Fin S.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {ψ : Fin T.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : ∀ x, T.componentDegree ψ (L.toDiffeomorph x) = S.componentDegree ϕ x) :
    ((M.degreeShift ϕ).relabel L).IsDiffeomorphic ((M.relabel L).degreeShift ψ) := by
  refine ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _, fun _ ↦ rfl, fun _ ↦ rfl,
    M.graph.isCarriedBy_id, ContinuousMap.id _, fun _ hp ↦ hp, fun _ ↦ rfl, ?_⟩
  have e : RelativeCohomologyOne.connecting ((M.relabel L).topFunction ψ
      (M.relabel L).finite_basePoints) = RelativeCohomologyOne.map (ContinuousMap.id M.Complement)
        (fun _ hp ↦ (postcomp_basePoints M.bordism L).subset hp)
        (RelativeCohomologyOne.connecting (M.topFunction ϕ M.finite_basePoints)) := by
    refine (RelativeCohomologyOne.map_connecting_eq (ContinuousMap.id M.Complement)
      (fun _ hp ↦ (postcomp_basePoints M.bordism L).subset hp)
      (M.topFunction ϕ M.finite_basePoints) _ fun p hp ↦ ?_).symm
    show M.topDegree ϕ p.1 = (M.relabel L).topDegree ψ p.1
    rcases (postcomp_basePoints M.bordism L).subset hp with ⟨x, -, hx⟩ | ⟨y, -, hy⟩
    · rw [← hx, topDegree_inFace]
      exact ((M.relabel L).topDegree_inFace ψ x).symm
    · rw [← hy, topDegree_outFace, ← h y]
      exact ((M.relabel L).topDegree_outFace ψ (L.toDiffeomorph y)).symm.trans
        (congrArg ((M.relabel L).topDegree ψ)
          (congrArg M.bordism.outFace (L.toDiffeomorph.symm_apply_apply y)))
  exact (RelativeCohomologyOne.map_id _).trans
    (((congrArg ((M.relabel L).omega + ·) e)).trans (map_add _ _ _).symm)

/-- Every degree cylinder is diffeomorphic to the shifted identity cylinder. -/
theorem IsDegreeCylinder.isDiffeomorphic_degreeCylinder {M : DecoratedCobordism S S}
    {ϕ : Fin S.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (h : M.IsDegreeCylinder ϕ) :
    M.IsDiffeomorphic (S.degreeCylinder ϕ) := by
  obtain ⟨ψ, hψ, π, hπ, g, hπv, hg₀, hg₁, hω⟩ := h
  obtain ⟨χ, hχ, π', hπ', g', hπv', hg₀', hg₁', hω'⟩ :=
    S.isDegreeCylinder_degreeCylinder ϕ
  have hG : EmbeddedRibbonGraph.IsCarriedBy (ψ.trans χ.symm) M.graph (S.degreeCylinder ϕ).graph :=
    EmbeddedRibbonGraph.IsCarriedBy.trans (g := χ.symm) ψ.contMDiff χ.symm.contMDiff
      (fun x ↦ (χ.symm.mfderivToContinuousLinearEquiv (by simp) x).injective) hψ.isCarriedBy
        hχ.isCarriedBy.symm
  obtain ⟨hw, -, -, ho, hin, hout, himg, -⟩ := hψ
  obtain ⟨hw', -, -, ho', hin', hout', himg', -⟩ := hχ
  refine ⟨hw.trans hw'.symm, ψ.trans χ.symm, ho'.symm_diffeomorph.comp ho
      (χ.symm.mdifferentiable (by simp)) (ψ.mdifferentiable (by simp)),
    fun x ↦ χ.symm_apply_eq.2 ((hin x).trans (hin' x).symm),
    fun y ↦ χ.symm_apply_eq.2 ((hout y).trans (hout' y).symm), hG, ?_⟩
  let f : C(M.Complement, (S.degreeCylinder ϕ).Complement) :=
    ⟨fun p ↦ ⟨χ.symm (ψ p.1), fun hp ↦ p.2 (ψ.injective.mem_set_image.1 (himg.superset
      (himg'.subset ⟨_, hp, χ.apply_symm_apply (ψ p.1)⟩)))⟩,
      ((χ.symm.continuous.comp ψ.continuous).comp continuous_subtype_val).subtype_mk _⟩
  have hx : ∀ p : M.Complement, ∀ x, p.1 = M.bordism.inFace x →
      (f p).1 = (S.degreeCylinder ϕ).bordism.inFace x := fun p x e ↦
    (congrArg (fun z ↦ χ.symm (ψ z)) e).trans (χ.symm_apply_eq.2 ((hin x).trans (hin' x).symm))
  have hy : ∀ p : M.Complement, ∀ y, p.1 = M.bordism.outFace y →
      (f p).1 = (S.degreeCylinder ϕ).bordism.outFace y := fun p y e ↦
    (congrArg (fun z ↦ χ.symm (ψ z)) e).trans (χ.symm_apply_eq.2 ((hout y).trans (hout' y).symm))
  refine ⟨f, ?_, fun _ ↦ rfl, ?_⟩
  · rintro p (⟨x, hx', e⟩ | ⟨y, hy', e⟩)
    exacts [Or.inl ⟨x, hx', (hx p x e.symm).symm⟩, Or.inr ⟨y, hy', (hy p y e.symm).symm⟩]
  rw [hω, hω', map_add]
  refine congrArg₂ (· + ·) ((RelativeCohomologyOne.map_map _ _ _ _ _).trans
      (RelativeCohomologyOne.map_congr (ContinuousMap.ext fun p ↦ Subtype.ext ?_) _ _ _))
    (RelativeCohomologyOne.map_connecting_eq f _ _ _ fun p hp ↦ ?_)
  · show (π' (f p) : S.surface.carrier) = π p
    rw [hπv', hπv]
    exact congrArg Prod.fst (χ.apply_symm_apply _)
  · rcases hp with ⟨_, ⟨i, rfl⟩, e⟩ | ⟨_, ⟨i, rfl⟩, e⟩
    · exact (hg₀' _ i (hx p _ e.symm)).trans (hg₀ _ i e.symm).symm
    · exact (hg₁' _ i (hy p _ e.symm)).trans (hg₁ _ i e.symm).symm

end DecoratedCobordism

end Canon

end
