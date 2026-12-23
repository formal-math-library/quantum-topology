import Canon.Other.Proofs.TQFT.NonSemisimple.CobordismCategory

/-!
# Degree shifts of decorated cobordisms

The class of a decorated cobordism can be changed by the coboundary of the function on its base
points that is zero below and a given degree above. The changed cobordism is again decorated, and
gluings, diffeomorphisms and composites are kept when the upper part and the whole are changed by
the same degree.

## Main results

* `Canon.DecoratedCobordism.degreeShift`;
* `Canon.DecoratedCobordism.IsGluing.degreeShift`;
* `Canon.DecoratedCobordism.IsComposite.degreeShift`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

namespace RelativeCohomologyOne

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Type} [AddCommGroup A]
  {s : Set X} {t : Set Y}

/-- A connecting class vanishes under pullback along a map on whose base points its function
agrees with one that is locally constant on the whole space. -/
lemma map_connecting_eq_zero_of_extension (f : C(X, Y)) (h : MapsTo f s t)
    (g : LocallyConstant t A) (G : LocallyConstant X A)
    (hG : ∀ x, ∀ hx : x ∈ s, g ⟨f x, h hx⟩ = G x) :
    map f h (connecting g) = 0 := by
  refine mk_eq_zero.2 ⟨cochainPullback f 0 (extendCochain g) -
    fun σ ↦ G (σ (stdSimplex.vertex 0)), fun σ hσ ↦ ?_, ?_⟩
  · have hx : σ (stdSimplex.vertex 0) ∈ s := hσ ⟨_, rfl⟩
    simp [cochainPullback, extendCochain, h hx, hG _ hx]
  · rw [map_sub, show singularCoboundary X A 0 (fun σ ↦ G (σ (stdSimplex.vertex 0))) = 0 from
      funext fun σ ↦ ?_, sub_zero]
    · exact (cochainPullback_coboundary f 0 _).symm
    · have hc : ∀ u v, G (σ u) = G (σ v) := fun u v ↦
        G.isLocallyConstant.apply_eq_of_isPreconnected (isPreconnected_range σ.continuous)
          ⟨u, rfl⟩ ⟨v, rfl⟩
      simp [singularCoboundary, Fin.sum_univ_two, SingularSimplex.face, hc _ (stdSimplex.vertex 0)]

/-- A connecting class pulls back to that of the function it gives on the base points. -/
lemma map_connecting_eq (f : C(X, Y)) (h : MapsTo f s t) (g : LocallyConstant t A)
    (g' : LocallyConstant s A) (hg : ∀ x, ∀ hx : x ∈ s, g ⟨f x, h hx⟩ = g' ⟨x, hx⟩) :
    map f h (connecting g) = connecting g' := by
  refine sub_eq_zero.1 ((map_sub (mk (A := A) (s := s)) _ _).symm.trans (mk_eq_zero.2
    ⟨cochainPullback f 0 (extendCochain g) - extendCochain g', fun σ hσ ↦ ?_,
      (map_sub _ _ _).trans ?_⟩))
  · have hx : σ (stdSimplex.vertex 0) ∈ s := hσ ⟨_, rfl⟩
    simp [cochainPullback, extendCochain, h hx, hx, hg _ hx]
  · exact congrArg₂ (· - ·) (cochainPullback_coboundary f 0 (extendCochain g)).symm rfl

/-- A connecting class has value zero on every homology class. -/
lemma toHomologyHom_connecting (g : LocallyConstant t A) :
    toHomologyHom (connecting g) = 0 :=
  AddMonoidHom.ext fun h ↦ by
    obtain ⟨z, rfl⟩ := cycleClass_surjective h
    refine (toHomologyHom_cycleClass _ z).trans ?_
    show evalChain (singularCoboundary Y A 0 (extendCochain g)) z.1 = 0
    rw [evalChain_singularCoboundary, show singularBoundary Y 0 z.1 = 0 from z.2, map_zero]

end RelativeCohomologyOne

variable {r : ℕ} [r.AtLeastTwo]

namespace DecoratedSurface

variable (S : DecoratedSurface r)
  (ϕ : Fin S.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))

/-- A degree as a function of the points of the surface, constant on each component. -/
def componentDegree : LocallyConstant S.surface.carrier (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) where
  toFun x := ϕ ((Equiv.ofBijective _ S.bijective_component).symm (ConnectedComponents.mk x))
  isLocallyConstant :=
    have : LocallyConnectedSpace S.surface.carrier :=
      ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.surface.carrier
    (IsLocallyConstant.iff_exists_open _).2 fun x ↦
      ⟨connectedComponent x, isOpen_connectedComponent, mem_connectedComponent,
        fun _ hy ↦ congrArg (fun c ↦ ϕ ((Equiv.ofBijective _ S.bijective_component).symm c))
          (ConnectedComponents.coe_eq_coe'.2 hy)⟩

lemma componentDegree_basePoint (i : Fin S.numComponents) :
    S.componentDegree ϕ (S.basePoint i) = ϕ i :=
  congrArg ϕ ((Equiv.ofBijective _ S.bijective_component).symm_apply_apply i)

end DecoratedSurface

namespace DecoratedCobordism

variable {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
  (ϕ : Fin T.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))

/-- The degree on the outgoing boundary, zero on all other points. -/
def topDegree : M.Carrier → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
  Function.extend M.bordism.outFace (T.componentDegree ϕ) 0

lemma topDegree_outFace (y : T.surface.carrier) :
    M.topDegree ϕ (M.bordism.outFace y) = T.componentDegree ϕ y :=
  M.bordism.injective_outFace.extend_apply _ _ y

lemma topDegree_of_forall_ne {x : M.Carrier} (h : ∀ y, M.bordism.outFace y ≠ x) :
    M.topDegree ϕ x = 0 :=
  Function.extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ h y hy

lemma topDegree_inFace (x : S.surface.carrier) : M.topDegree ϕ (M.bordism.inFace x) = 0 :=
  M.topDegree_of_forall_ne ϕ fun y e ↦ M.bordism.inFace_ne_outFace x y e.symm

/-- The degree on a finite set of the complement of the graph. -/
def topFunction {A : Set M.Carrier} (hA : A.Finite) :
    LocallyConstant ↥(Subtype.val ⁻¹' A : Set M.Complement)
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) where
  toFun p := M.topDegree ϕ p.1.1
  isLocallyConstant :=
    have : Finite ↥(Subtype.val ⁻¹' A : Set M.Complement) :=
      (hA.preimage Subtype.val_injective.injOn).to_subtype
    IsLocallyConstant.of_discrete _

lemma finite_basePoints : M.basePoints.Finite :=
  ((finite_range _).image _).union ((finite_range _).image _)

/-- The class of `M` changed by the degree `ϕ` above. -/
def degreeShift : DecoratedCobordism S T :=
  { M with
    omega := M.omega + RelativeCohomologyOne.connecting (M.topFunction ϕ M.finite_basePoints)
    omega_inFace := fun f h hf ↦
      (map_add _ _ _).trans ((congrArg₂ (· + ·) (M.omega_inFace f h hf)
        (RelativeCohomologyOne.map_connecting_eq_zero_of_extension f h _
          (LocallyConstant.const _ 0) fun x _ ↦
            (congrArg (M.topDegree ϕ) (hf x)).trans (M.topDegree_inFace ϕ x))).trans
        (add_zero S.omega))
    omega_outFace := fun f h hf ↦
      (map_add _ _ _).trans ((congrArg₂ (· + ·) (M.omega_outFace f h hf)
        (RelativeCohomologyOne.map_connecting_eq_zero_of_extension f h _
          (LocallyConstant.comap ⟨Subtype.val, continuous_subtype_val⟩ (T.componentDegree ϕ))
          fun x _ ↦ (congrArg (M.topDegree ϕ) (hf x)).trans (M.topDegree_outFace ϕ x))).trans
        (add_zero T.omega))
    omega_meridian := fun e γ hγ ↦ by
      rw [map_add, RelativeCohomologyOne.toHomologyHom_connecting, add_zero]
      exact M.omega_meridian e γ hγ
    admissible := fun x hx ↦ by
      rw [map_add, RelativeCohomologyOne.toHomologyHom_connecting, add_zero]
      exact M.admissible x hx }

variable {M}

/-- Diffeomorphic cobordisms stay diffeomorphic after the same shift. -/
theorem IsDiffeomorphic.degreeShift {N : DecoratedCobordism S T} (h : M.IsDiffeomorphic N) :
    (M.degreeShift ϕ).IsDiffeomorphic (N.degreeShift ϕ) := by
  obtain ⟨hw, φ, hφ, hin, hout, hg, f, hf, e, c⟩ := h
  refine ⟨hw, φ, hφ, hin, hout, hg, f, hf, e, (map_add _ _ _).trans
    (congrArg₂ (· + ·) c (RelativeCohomologyOne.map_connecting_eq f hf _ _ fun p hp ↦ ?_))⟩
  show N.topDegree ϕ (f p).1 = M.topDegree ϕ p.1
  rw [e]
  rcases hp with ⟨x, -, hx⟩ | ⟨y, -, hy⟩
  · rw [← hx, hin, topDegree_inFace, topDegree_inFace]
  · rw [← hy, hout, topDegree_outFace, topDegree_outFace]

/-- A gluing stays one when the upper part and the whole are shifted by the same degree. -/
theorem IsGluing.degreeShift {M₁ : DecoratedCobordism S T} {M₂ : DecoratedCobordism T U}
    {M : DecoratedCobordism S U} (h : IsGluing M₁ M₂ M)
    (ϕ : Fin U.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    IsGluing M₁ (M₂.degreeShift ϕ) (M.degreeShift ϕ) := by
  obtain ⟨hw, j₁, j₂, e₁, e₂, hu, hi, hseam, hin, hout, himg, hcp, hst, c,
    ⟨f₁, h₁, p₁, c₁⟩, ⟨f₂, h₂, p₂, c₂⟩, c₃⟩ := h
  have hmid : ∀ y, M.topDegree ϕ (j₁ (M₁.bordism.outFace y)) = 0 := fun y ↦
    M.topDegree_of_forall_ne ϕ fun z e ↦
      M₂.bordism.inFace_ne_outFace y z
        (e₂.2.1 ((hseam y).symm.trans (e.symm.trans (hout z).symm)))
  have hA : (M.basePoints ∪ j₁ '' (M₁.bordism.outFace '' range T.basePoint)).Finite :=
    M.finite_basePoints.union (((finite_range _).image _).image _)
  refine ⟨hw, j₁, j₂, e₁, e₂, hu, hi, hseam, hin, hout, himg, hcp, hst,
    c + RelativeCohomologyOne.connecting (M.topFunction ϕ hA), ⟨f₁, h₁, p₁, ?_⟩,
    ⟨f₂, h₂, p₂, ?_⟩, ?_⟩
  · refine (map_add _ _ _).trans ((congrArg₂ (· + ·) c₁
      (RelativeCohomologyOne.map_connecting_eq_zero_of_extension f₁ h₁ _
        (LocallyConstant.const _ 0) fun p hp ↦ ?_)).trans (add_zero M₁.omega))
    show M.topDegree ϕ (f₁ p).1 = 0
    rw [p₁]
    rcases hp with ⟨x, -, hx⟩ | ⟨y, -, hy⟩
    · rw [← hx, hin, topDegree_inFace]
    · rw [← hy, hmid]
  · refine (map_add _ _ _).trans (congrArg₂ (· + ·) c₂
      (RelativeCohomologyOne.map_connecting_eq f₂ h₂ _ _ fun p hp ↦ ?_))
    show M.topDegree ϕ (f₂ p).1 = M₂.topDegree ϕ p.1
    rw [p₂]
    rcases hp with ⟨y, -, hy⟩ | ⟨z, -, hz⟩
    · rw [← hy, ← hseam, hmid, topDegree_inFace]
    · rw [← hz, hout, topDegree_outFace, topDegree_outFace]
  · exact (map_add _ _ _).trans (congrArg₂ (· + ·) c₃
      (RelativeCohomologyOne.map_connecting_eq _ _ _ _ fun _ _ ↦ rfl))

/-- So does a composite. -/
theorem IsComposite.degreeShift {M₁ : DecoratedCobordism S T} {M₂ : DecoratedCobordism T U}
    {M : DecoratedCobordism S U} (h : IsComposite M₁ M₂ M)
    (ϕ : Fin U.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    IsComposite M₁ (M₂.degreeShift ϕ) (M.degreeShift ϕ) :=
  let ⟨N₁, N₂, N, h₁, h₂, hN, hg⟩ := h
  ⟨N₁, N₂.degreeShift ϕ, N.degreeShift ϕ, h₁, h₂.degreeShift ϕ, hN.degreeShift ϕ,
    hg.degreeShift ϕ⟩

end DecoratedCobordism

end Canon

end
