import Canon.Other.Proofs.Lemmas.Manifold.SumFour
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DiffeomorphRefl
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DisjointUnion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelUnion

/-!
# Empty parts of decorated surfaces and cobordisms

Relabellings of disjoint unions: with empty surfaces, of both parts, by the exchange of two parts
and of the middle two of four parts; a cobordism out of an empty surface, entered from another empty
surface, is a composite
of itself with any cobordism without points between the two; a class of the complement of two
graphs side by side is given by its two restrictions.

## Main results

* `Canon.DecoratedSurface.Relabelling.sum`, `Canon.DecoratedSurface.Relabelling.sumComm`,
  `Canon.DecoratedSurface.Relabelling.sumFour`;
* `Canon.DecoratedCobordism.isComposite_changeEmptyIn`;
* `Canon.DecoratedCobordism.eq_sumClass`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

namespace RelativeCohomologyOne

/-- An empty space has only the zero class. -/
theorem eq_zero_of_isEmpty {X A : Type} [TopologicalSpace X] [IsEmpty X] [AddCommGroup A]
    {s : Set X} (c : RelativeCohomologyOne X A s) : c = 0 := by
  obtain ⟨f, rfl⟩ := mk_surjective c
  exact (congrArg mk (Subtype.ext (funext fun τ ↦ isEmptyElim (τ (stdSimplex.vertex 0))) :
    f = 0)).trans (map_zero _)

end RelativeCohomologyOne

variable {r : ℕ} [r.AtLeastTwo]

namespace DecoratedSurface.Relabelling

variable {S S' T T' : DecoratedSurface r}

/-- A surface as its union with an empty one on the left. -/
def ofEmptyLeft (A : DecoratedSurface r) [IsEmpty A.surface.carrier] (S : DecoratedSurface r) :
    Relabelling S (A.disjointUnion S) :=
  Relabelling.emptySum S A
    ((Diffeomorph.sumComm (𝓡 2) A.surface.carrier ∞ S.surface.carrier).trans
      (Diffeomorph.sumEmpty (𝓡 2) S.surface.carrier (M' := A.surface.carrier) ∞)).symm
    ((isOrientationPreserving_sumEmpty (M' := A.surface.carrier) _ A.surface.orientation
        (by simp : (∞ : ℕ∞ω) ≠ 0)).comp (isOrientationPreserving_sumComm _ _)
      ((Diffeomorph.sumEmpty (𝓡 2) _ (M' := A.surface.carrier) ∞).mdifferentiable (by simp))
      ((Diffeomorph.sumComm (𝓡 2) _ ∞ _).mdifferentiable (by simp))).symm_diffeomorph
    fun _ ↦ rfl

lemma sumPointEquiv_apply {a b c d : ℕ} (e : Fin a ≃ Fin c) (e' : Fin b ≃ Fin d)
    (i : Fin a ⊕ Fin b) :
    (finSumFinEquiv.symm.trans ((e.sumCongr e').trans finSumFinEquiv)) (finSumFinEquiv i) =
      finSumFinEquiv (Sum.map e e' i) := by
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply]

/-- The union of two relabellings. -/
def sum (L : Relabelling S T) (L' : Relabelling S' T') :
    Relabelling (S.disjointUnion S') (T.disjointUnion T') where
  toDiffeomorph := Diffeomorph.sumCongr L.toDiffeomorph L'.toDiffeomorph
  preserves := L.preserves.sumMap L'.preserves (L.toDiffeomorph.mdifferentiable (by simp))
    (L'.toDiffeomorph.mdifferentiable (by simp))
  pointEquiv :=
    finSumFinEquiv.symm.trans ((L.pointEquiv.sumCongr L'.pointEquiv).trans finSumFinEquiv)
  range_basePoint := by
    show Sum.map _ _ '' range (S.sumBasePoint S') = range (T.sumBasePoint T')
    rw [range_sumBasePoint, range_sumBasePoint, ← L.range_basePoint, ← L'.range_basePoint,
      image_union]
    simp only [image_image, Sum.map_inl, Sum.map_inr]
    rfl
  point_eq p := by
    have hF := (L.toDiffeomorph.sumCongr L'.toDiffeomorph).mdifferentiable
      (by simp : (∞ : ℕ∞ω) ≠ 0)
    obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective p
    · refine (congrArg (T.disjointUnion T').point
        (sumPointEquiv_apply L.pointEquiv L'.pointEquiv (Sum.inl a))).trans ?_
      refine (disjointUnion_point_inl _).trans ?_
      rw [disjointUnion_point_inl, L.point_eq]
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      refine Eq.trans ?_ (differential_sum_inl hF _ _).symm
      exact ((DFunLike.congr_fun (mfderiv_comp (S.point a).proj
        (mdifferentiableAt_inl (I := 𝓡 2) (M' := T'.surface.carrier) _)
        ((L.toDiffeomorph.mdifferentiable (by simp)) _)) _).trans
          (DFunLike.congr_fun (mfderiv_sumInl (I := 𝓡 2)) _)).symm
    · refine (congrArg (T.disjointUnion T').point
        (sumPointEquiv_apply L.pointEquiv L'.pointEquiv (Sum.inr b))).trans ?_
      refine (disjointUnion_point_inr _).trans ?_
      rw [disjointUnion_point_inr, L'.point_eq]
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      refine Eq.trans ?_ (differential_sum_inr hF _ _).symm
      exact ((DFunLike.congr_fun (mfderiv_comp (S'.point b).proj
        (mdifferentiableAt_inr (I := 𝓡 2) (M := T.surface.carrier) _)
        ((L'.toDiffeomorph.mdifferentiable (by simp)) _)) _).trans
          (DFunLike.congr_fun (mfderiv_sumInr (I := 𝓡 2)) _)).symm
  sign_eq p := by
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective p
    refine (congrArg (T.disjointUnion T').sign
      (sumPointEquiv_apply L.pointEquiv L'.pointEquiv x)).trans ?_
    rw [disjointUnion_sign, disjointUnion_sign]
    rcases x with a | b
    exacts [L.sign_eq a, L'.sign_eq b]
  colour_eq p := by
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective p
    refine (congrArg (T.disjointUnion T').colour
      (sumPointEquiv_apply L.pointEquiv L'.pointEquiv x)).trans ?_
    rw [disjointUnion_colour, disjointUnion_colour]
    rcases x with a | b
    exacts [L.colour_eq a, L'.colour_eq b]
  omega_eq g h hg := by
    refine map_eq_disjointUnion_omega _ g h (fun f hf e ↦ ?_) fun f hf e ↦ ?_
    · obtain ⟨f', hf', e', he⟩ := exists_map_omega_inl f hf
        ⟨fun x : T.Punctured ↦ L.toDiffeomorph.symm x.1,
          L.toDiffeomorph.symm.continuous.comp continuous_subtype_val⟩ fun x ↦ by
          obtain ⟨hx, ex⟩ := e x
          rw [ex, hg]
          rfl
      rw [he]
      exact L.omega_eq f' hf' e'
    · obtain ⟨f', hf', e', he⟩ := exists_map_omega_inr f hf
        ⟨fun x : T'.Punctured ↦ L'.toDiffeomorph.symm x.1,
          L'.toDiffeomorph.symm.continuous.comp continuous_subtype_val⟩ fun x ↦ by
          obtain ⟨hx, ex⟩ := e x
          rw [ex, hg]
          rfl
      rw [he]
      exact L'.omega_eq f' hf' e'
  lagrangian_eq := Submodule.ext fun u ↦ by
    show RealFirstCohomology.map inlMap u ∈ T.lagrangian ∧
        RealFirstCohomology.map inrMap u ∈ T'.lagrangian ↔
      RealFirstCohomology.map inlMap (RealFirstCohomology.map _ u) ∈ S.lagrangian ∧
        RealFirstCohomology.map inrMap (RealFirstCohomology.map _ u) ∈ S'.lagrangian
    rw [L.lagrangian_eq, L'.lagrangian_eq, Submodule.mem_comap, Submodule.mem_comap]
    erw [realFirstCohomology_map_map, realFirstCohomology_map_map, realFirstCohomology_map_map,
      realFirstCohomology_map_map]
    rfl

/-- The identity as a relabelling. -/
protected def refl (S : DecoratedSurface r) : Relabelling S S where
  toDiffeomorph := Diffeomorph.refl _ _ _
  preserves := isOrientationPreserving_id _
  pointEquiv := Equiv.refl _
  range_basePoint := image_id _
  point_eq p := Bundle.TotalSpace.ext rfl
    (heq_of_eq (DFunLike.congr_fun (mfderiv_id (I := 𝓡 2)) _).symm)
  sign_eq _ := rfl
  colour_eq _ := rfl
  omega_eq g h hg := map_omega_of_val g h hg
  lagrangian_eq := Submodule.ext fun u ↦ by
    rw [Submodule.mem_comap]
    convert Iff.rfl using 2
    exact AddMonoidHom.ext fun a ↦ congrArg u (singularHomologyMap_id a)

/-- The two orders of a union of two surfaces. -/
def sumComm (S T : DecoratedSurface r) : Relabelling (S.disjointUnion T) (T.disjointUnion S) where
  toDiffeomorph := Diffeomorph.sumComm (𝓡 2) S.surface.carrier ∞ T.surface.carrier
  preserves := isOrientationPreserving_sumComm _ _
  pointEquiv := finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  range_basePoint := by
    show Sum.swap '' range (S.sumBasePoint T) = range (T.sumBasePoint S)
    rw [range_sumBasePoint, range_sumBasePoint, image_union, image_image, image_image,
      union_comm]
    rfl
  point_eq p := by
    have hF := (Diffeomorph.sumComm (𝓡 2) S.surface.carrier ∞ T.surface.carrier).mdifferentiable
      (by simp : (∞ : ℕ∞ω) ≠ 0)
    obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective p
    · refine (congrArg (fun i ↦ (T.disjointUnion S).point (finSumFinEquiv (Sum.swap i)))
        (Equiv.symm_apply_apply finSumFinEquiv (Sum.inl a))).trans ?_
      refine (disjointUnion_point_inr _).trans ?_
      rw [disjointUnion_point_inl]
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      refine Eq.trans ?_ (differential_sum_inl hF _ _).symm
      exact (DFunLike.congr_fun (mfderiv_sumInr (I := 𝓡 2)) _).symm
    · refine (congrArg (fun i ↦ (T.disjointUnion S).point (finSumFinEquiv (Sum.swap i)))
        (Equiv.symm_apply_apply finSumFinEquiv (Sum.inr b))).trans ?_
      refine (disjointUnion_point_inl _).trans ?_
      rw [disjointUnion_point_inr]
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      refine Eq.trans ?_ (differential_sum_inr hF _ _).symm
      exact (DFunLike.congr_fun (mfderiv_sumInl (I := 𝓡 2)) _).symm
  sign_eq p := by
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective p
    refine ((congrArg (fun i ↦ (T.disjointUnion S).sign (finSumFinEquiv (Sum.swap i)))
      (Equiv.symm_apply_apply _ _)).trans (disjointUnion_sign _)).trans ?_
    rw [disjointUnion_sign]
    rcases x with a | b <;> rfl
  colour_eq p := by
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective p
    refine ((congrArg (fun i ↦ (T.disjointUnion S).colour (finSumFinEquiv (Sum.swap i)))
      (Equiv.symm_apply_apply _ _)).trans (disjointUnion_colour _)).trans ?_
    rw [disjointUnion_colour]
    rcases x with a | b <;> rfl
  omega_eq g h hg := by
    refine map_eq_disjointUnion_omega _ g h (fun f hf e ↦ ?_) fun f hf e ↦ ?_
    · obtain ⟨f', hf', e', he⟩ := exists_map_omega_inr f hf
        ⟨fun x : T.Punctured ↦ x.1, continuous_subtype_val⟩ fun x ↦ by
          obtain ⟨hx, ex⟩ := e x
          rw [ex, hg]
          rfl
      rw [he]
      exact map_omega_of_val f' hf' e'
    · obtain ⟨f', hf', e', he⟩ := exists_map_omega_inl f hf
        ⟨fun x : S.Punctured ↦ x.1, continuous_subtype_val⟩ fun x ↦ by
          obtain ⟨hx, ex⟩ := e x
          rw [ex, hg]
          rfl
      rw [he]
      exact map_omega_of_val f' hf' e'
  lagrangian_eq := Submodule.ext fun u ↦ by
    show RealFirstCohomology.map inlMap u ∈ T.lagrangian ∧
        RealFirstCohomology.map inrMap u ∈ S.lagrangian ↔
      RealFirstCohomology.map inlMap (RealFirstCohomology.map _ u) ∈ S.lagrangian ∧
        RealFirstCohomology.map inrMap (RealFirstCohomology.map _ u) ∈ T.lagrangian
    erw [realFirstCohomology_map_map, realFirstCohomology_map_map]
    exact and_comm

/-- Four parts with the middle two exchanged. -/
def sumFour (A B S T : DecoratedSurface r) :
    Relabelling ((A.disjointUnion S).disjointUnion (B.disjointUnion T))
      ((A.disjointUnion B).disjointUnion (S.disjointUnion T)) :=
  ((sumAssoc A S (B.disjointUnion T)).trans ((Relabelling.refl A).sum
    ((sumAssoc S B T).symm.trans (((sumComm S B).sumRight T).trans (sumAssoc B S T))))).trans
      (sumAssoc A B (S.disjointUnion T)).symm

lemma sumFour_toDiffeomorph (A B S T : DecoratedSurface r) :
    (sumFour A B S T).toDiffeomorph = diffeomorphSumFour (𝓡 2) A.surface.carrier S.surface.carrier
      B.surface.carrier T.surface.carrier ∞ :=
  Diffeomorph.ext fun
    | Sum.inl (Sum.inl _) => rfl
    | Sum.inl (Sum.inr _) => rfl
    | Sum.inr (Sum.inl _) => rfl
    | Sum.inr (Sum.inr _) => rfl

end DecoratedSurface.Relabelling

namespace DecoratedCobordism

open DecoratedSurface

variable {S S' T T' : DecoratedSurface r}

/-- The identity cylinder relabelled by the exchange is its mapping cylinder. -/
theorem isMappingCylinder_sumFour (A B S T : DecoratedSurface r) :
    ((((A.disjointUnion S).disjointUnion (B.disjointUnion T))).identityCylinder.relabel
      (Relabelling.sumFour A B S T)).IsMappingCylinder
        (diffeomorphSumFour (𝓡 2) _ _ _ _ ∞)
        (isOrientationPreserving_diffeomorphSumFour (𝓡 2) _ _ _ _) := by
  have key : ∀ f hf, f = (Relabelling.sumFour A B S T).toDiffeomorph →
      ((((A.disjointUnion S).disjointUnion (B.disjointUnion T))).identityCylinder.relabel
        (Relabelling.sumFour A B S T)).IsMappingCylinder f hf := by
    rintro f hf rfl
    exact (DecoratedSurface.isIdentity_identityCylinder _).relabel _
  exact key _ _ (Relabelling.sumFour_toDiffeomorph A B S T).symm

/-- A class of the complement of two graphs side by side with the two given restrictions is the
class of the disjoint union. -/
theorem eq_sumClass (M : DecoratedCobordism S T) (N : DecoratedCobordism S' T')
    (d : RelativeCohomologyOne ↥(M.sumGraph N).imageᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' M.sumBase N))
    (hl : RelativeCohomologyOne.map (M.complementInl N) (fun _ h ↦ (M.inl_mem_sumBase N).2 h) d =
      M.omega)
    (hr : RelativeCohomologyOne.map (M.complementInr N) (fun _ h ↦ (M.inr_mem_sumBase N).2 h) d =
      N.omega) :
    d = M.sumClass N := by
  let e : C(M.Complement ⊕ N.Complement, ↥(M.sumGraph N).imageᶜ) :=
    ⟨Sum.elim (M.complementInl N) (M.complementInr N),
      (M.complementInl N).continuous.sumElim (M.complementInr N).continuous⟩
  have he : MapsTo e (Sum.elim (· ∈ Subtype.val ⁻¹' M.basePoints)
      (· ∈ Subtype.val ⁻¹' N.basePoints)) (Subtype.val ⁻¹' M.sumBase N) := by
    rintro (x | x) hx
    exacts [(M.inl_mem_sumBase N).2 hx, (M.inr_mem_sumBase N).2 hx]
  rw [sumClass, ← hl, ← hr]
  refine Eq.trans ?_ (congrArg _ (RelativeCohomologyOne.map_sumElim (M.complementInl N) _
    (M.complementInr N) _ he d))
  refine ((RelativeCohomologyOne.map_id d).symm.trans
    (RelativeCohomologyOne.map_congr (ContinuousMap.ext fun q ↦ ?_) _ _ _)).trans
      (RelativeCohomologyOne.map_map _ _ _ _ _).symm
  obtain ⟨x | x, hx⟩ := q <;> rfl

section ChangeEmpty

variable {A B : DecoratedSurface r}

/-- A cobordism out of an empty surface, entered from another empty surface. -/
@[reducible]
def changeEmptyIn [IsEmpty A.surface.carrier] [IsEmpty B.surface.carrier]
    (M : DecoratedCobordism A T) : DecoratedCobordism B T where
  bordism :=
    { M.bordism with
      inCollar := isEmptyElim
      isOpenEmbedding_inCollar :=
        ⟨⟨⟨Subsingleton.elim _ _⟩, isEmptyElim⟩, by simp [range_eq_empty]⟩
      isLocalDiffeomorph_inCollar := isEmptyElim
      isOrientationPreserving_inCollar := isEmptyElim
      disjoint_collars := by simp [range_eq_empty]
      boundary_eq := by
        rw [M.bordism.boundary_eq]
        simp [Set.eq_empty_of_isEmpty] }
  weight := M.weight
  graph := M.graph
  endEquiv :=
    have : IsEmpty (Fin A.numPoints) := Function.isEmpty fun i ↦ (A.point i).proj
    have : IsEmpty (Fin B.numPoints) := Function.isEmpty fun i ↦ (B.point i).proj
    M.endEquiv.trans ((Equiv.equivOfIsEmpty _ _).sumCongr (Equiv.refl _))
  isMarkedEnd i b e h := by
    have h0 := M.isMarkedEnd i b e h
    rw [Equiv.trans_apply]
    revert h0
    rcases M.endEquiv e with p | p
    · exact isEmptyElim (A.point p).proj
    · exact id
  image_inter_boundary := M.image_inter_boundary.trans (by simp [Set.eq_empty_of_isEmpty]; rfl)
  omega := RelativeCohomologyOne.map (ContinuousMap.id ↥M.graph.imageᶜ) (fun p hp ↦ by
    rcases hp with ⟨x, -, -⟩ | hp
    exacts [isEmptyElim x, Or.inr hp]) M.omega
  omega_inFace f h hf :=
    have : IsEmpty B.Punctured := ⟨fun x ↦ isEmptyElim x.1⟩
    (RelativeCohomologyOne.eq_zero_of_isEmpty _).trans
      (RelativeCohomologyOne.eq_zero_of_isEmpty _).symm
  omega_outFace f h hf := (RelativeCohomologyOne.map_map _ _ _ _ _).trans
    (M.omega_outFace f (fun y hy ↦ by
      rcases h hy with ⟨x, -, -⟩ | h'
      exacts [isEmptyElim x, Or.inr h']) hf)
  omega_meridian e γ hγ := by
    refine (congrArg (UnrolledWeightModule.weightDegree · (M.graph.strandColour e)) ?_).mpr
      (M.omega_meridian e γ hγ)
    exact (RelativeCohomologyOne.toHomologyHom_map _ _ _ _).trans
      (congrArg _ (singularHomologyMap_id _))
  admissible x _ := (M.admissible x (by
      rw [Bordism.inBoundary, range_eq_empty]
      exact disjoint_empty _)).imp id
    fun ⟨γ, hγ, hn⟩ ↦ ⟨γ, hγ, fun m hm ↦ hn m
      (((RelativeCohomologyOne.toHomologyHom_map _ _ _ _).trans
        (congrArg _ (singularHomologyMap_id _))).symm.trans hm)⟩

/-- A cobordism without points into an empty surface, followed by a cobordism out of it, is the
latter entered from the first surface, with the weights added. -/
theorem isComposite_changeEmptyIn [IsEmpty A.surface.carrier] [IsEmpty B.surface.carrier]
    (D : DecoratedCobordism B A) [IsEmpty D.Carrier] (hD : D.weight = 0)
    (M : DecoratedCobordism A T) : IsComposite D M M.changeEmptyIn := by
  refine ⟨D, M, _, isDiffeomorphic_refl _, isDiffeomorphic_refl _, isDiffeomorphic_refl _,
    ?_, isEmptyElim, id,
    ⟨fun x ↦ isEmptyElim x, injective_of_subsingleton _, isEmptyElim, isEmptyElim⟩,
    ⟨contMDiff_id, injective_id, fun x ↦ ?_, isOrientationPreserving_id _⟩, ?_, ?_, isEmptyElim,
    isEmptyElim, fun _ ↦ rfl, ?_, ?_, ?_,
    RelativeCohomologyOne.map (ContinuousMap.id M.Complement) (fun p hp ↦ ?_) M.omega, ?_, ?_, ?_⟩
  · rw [hD, zero_add, Subsingleton.elim (D.bordism.pushLagrangian B.lagrangian) A.lagrangian,
      maslovIndex_self (ClosedOrientedManifold.cupForm_isAlt _), sub_zero]
  · rw [differential, mfderiv_id]
    exact injective_id
  · rw [range_id, union_univ]
  · simp [range_eq_empty, Set.eq_empty_of_isEmpty]
  · simp [Set.eq_empty_of_isEmpty]
  · have : IsEmpty (Fin D.graph.numCoupons) := Function.isEmpty fun c ↦ D.graph.coupon c 0
    rw [show D.graph.couponsAlong (isEmptyElim : D.Carrier → M.Carrier) = ∅ from range_eq_empty _,
      empty_union]
  · have : D.graph.strandsAlong (collarModel 2) (isEmptyElim : D.Carrier → M.Carrier) univ = ∅ :=
      eq_empty_iff_forall_notMem.2 fun _ ⟨e, t, _, _, _⟩ ↦ isEmptyElim (D.graph.curve e t)
    rw [this, empty_union]
  · rcases hp with (⟨x, -, -⟩ | hp) | ⟨x, -, -⟩
    exacts [isEmptyElim x, Or.inr hp, isEmptyElim x]
  · have : IsEmpty D.Complement := ⟨fun p ↦ isEmptyElim p.1⟩
    exact ⟨⟨isEmptyElim, continuous_of_discreteTopology⟩, fun p ↦ isEmptyElim p, isEmptyElim,
      (RelativeCohomologyOne.eq_zero_of_isEmpty _).trans
        (RelativeCohomologyOne.eq_zero_of_isEmpty _).symm⟩
  · refine ⟨ContinuousMap.id _, fun p hp ↦ ?_, fun _ ↦ rfl, ?_⟩
    · rcases hp with ⟨x, -, -⟩ | hp
      exacts [isEmptyElim x, Or.inl (Or.inr hp)]
    · exact (RelativeCohomologyOne.map_map _ _ _ _ _).trans
        (RelativeCohomologyOne.map_id M.omega)
  · exact RelativeCohomologyOne.map_map _ _ _ _ _

end ChangeEmpty

end DecoratedCobordism

end Canon

end
