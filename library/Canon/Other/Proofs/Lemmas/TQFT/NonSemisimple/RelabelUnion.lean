import Canon.Other.Proofs.Lemmas.Manifold.SumOrientation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelSum
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SurfaceSum

/-!
# Relabellings of disjoint unions

A relabelling of one summand relabels a disjoint union, a surface is relabelled as its union with
an empty surface on the right, and the two bracketings of a union of three surfaces are
relabelled into each other.

## Main definitions

* `Canon.DecoratedSurface.Relabelling.sumRight`, `Canon.DecoratedSurface.Relabelling.sumEmpty`,
  `Canon.DecoratedSurface.Relabelling.sumAssoc`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {r : ℕ} [r.AtLeastTwo]

/-- The differential of a map out of a disjoint union at a point of the first part. -/
lemma differential_sum_inl {M M' N : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M'] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] {F : M ⊕ M' → N}
    (hF : MDifferentiable (𝓡 2) (𝓡 2) F) (x : M) (v : EuclideanSpace ℝ (Fin 2)) :
    differential (𝓡 2) (𝓡 2) F (Sum.inl x) v =
      differential (𝓡 2) (𝓡 2) (F ∘ Sum.inl) x v := by
  have h := mfderiv_comp x (hF (Sum.inl x)) (mdifferentiableAt_inl (I := 𝓡 2) (M' := M') x)
  rw [mfderiv_sumInl (q := x) (p := Sum.inl x)] at h
  exact (DFunLike.congr_fun h v).symm

/-- The differential of a map out of a disjoint union at a point of the second part. -/
lemma differential_sum_inr {M M' N : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M'] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] {F : M ⊕ M' → N}
    (hF : MDifferentiable (𝓡 2) (𝓡 2) F) (x : M') (v : EuclideanSpace ℝ (Fin 2)) :
    differential (𝓡 2) (𝓡 2) F (Sum.inr x) v =
      differential (𝓡 2) (𝓡 2) (F ∘ Sum.inr) x v := by
  have h := mfderiv_comp x (hF (Sum.inr x)) (mdifferentiableAt_inr (I := 𝓡 2) (M := M) x)
  rw [mfderiv_sumInr (q' := x)] at h
  exact (DFunLike.congr_fun h v).symm

namespace DecoratedSurface

variable {S T U : DecoratedSurface r}

lemma range_sumBasePoint : range (S.sumBasePoint T) =
    Sum.inl '' range S.basePoint ∪ Sum.inr '' range T.basePoint := by
  rw [sumBasePoint, EquivLike.range_comp, Sum.map, Sum.elim_range, range_comp, range_comp]

lemma disjointUnion_point_inl (a : Fin S.numPoints) :
    (S.disjointUnion T).point (finSumFinEquiv (Sum.inl a)) =
      ⟨Sum.inl (S.point a).proj, (S.point a).2⟩ := by
  show S.sumPoint T _ = _
  rw [sumPoint, Equiv.symm_apply_apply]
  rfl

lemma disjointUnion_point_inr (b : Fin T.numPoints) :
    (S.disjointUnion T).point (finSumFinEquiv (Sum.inr b)) =
      ⟨Sum.inr (T.point b).proj, (T.point b).2⟩ := by
  show S.sumPoint T _ = _
  rw [sumPoint, Equiv.symm_apply_apply]
  rfl

/-- The class of a union pulls back along a map into the first part to the class pulled back from
that part. -/
lemma exists_map_omega_inl {Z : Type} [TopologicalSpace Z] {u : Set Z}
    (g : C(Z, (S.disjointUnion T).Punctured)) (h : MapsTo g u (S.disjointUnion T).baseSet)
    (k : C(Z, S.surface.carrier)) (hk : ∀ z, (g z).1 = Sum.inl (k z)) :
    ∃ (g' : C(Z, S.Punctured)) (h' : MapsTo g' u S.baseSet), (∀ z, (g' z).1 = k z) ∧
      RelativeCohomologyOne.map g h (S.disjointUnion T).omega =
        RelativeCohomologyOne.map g' h' S.omega := by
  let g' : C(Z, S.Punctured) := ⟨fun z ↦ ⟨k z, fun hm ↦ (g z).2
    (hk z ▸ (S.mem_range_sumPoint T (x := Sum.inl (k z))).2 hm :)⟩,
    k.continuous.subtype_mk _⟩
  have e : (S.puncturedSplit T).comp g =
      (⟨Sum.inl, continuous_inl⟩ : C(S.Punctured, S.Punctured ⊕ T.Punctured)).comp g' :=
    ContinuousMap.ext fun z ↦ by
      have : g z = ⟨Sum.inl (k z), hk z ▸ (g z).2⟩ := Subtype.ext (hk z)
      show S.puncturedSplit T (g z) = _
      rw [this]
      rfl
  have h' : MapsTo g' u S.baseSet := fun z hz ↦ by
    have h0 := S.mapsTo_puncturedSplit T (h hz)
    rw [show S.puncturedSplit T (g z) = Sum.inl (g' z) from DFunLike.congr_fun e z] at h0
    exact h0
  refine ⟨g', h', fun _ ↦ rfl, ?_⟩
  refine ((RelativeCohomologyOne.map_map _ _ _ _ _).trans
    (RelativeCohomologyOne.map_congr e _ (fun z hz ↦ h' hz) _)).trans ?_
  refine ((RelativeCohomologyOne.map_map _ h' ⟨Sum.inl, continuous_inl⟩ (fun _ hx ↦
    hx) _).symm).trans
    ?_
  exact congrArg _ (RelativeCohomologyOne.map_inl_sum _ _)

/-- The class of a union pulls back along a map into the second part to the class pulled back from
that part. -/
lemma exists_map_omega_inr {Z : Type} [TopologicalSpace Z] {u : Set Z}
    (g : C(Z, (S.disjointUnion T).Punctured)) (h : MapsTo g u (S.disjointUnion T).baseSet)
    (k : C(Z, T.surface.carrier)) (hk : ∀ z, (g z).1 = Sum.inr (k z)) :
    ∃ (g' : C(Z, T.Punctured)) (h' : MapsTo g' u T.baseSet), (∀ z, (g' z).1 = k z) ∧
      RelativeCohomologyOne.map g h (S.disjointUnion T).omega =
        RelativeCohomologyOne.map g' h' T.omega := by
  let g' : C(Z, T.Punctured) := ⟨fun z ↦ ⟨k z, fun hm ↦ (g z).2
    (hk z ▸ (S.mem_range_sumPoint T (x := Sum.inr (k z))).2 hm :)⟩,
    k.continuous.subtype_mk _⟩
  have e : (S.puncturedSplit T).comp g =
      (⟨Sum.inr, continuous_inr⟩ : C(T.Punctured, S.Punctured ⊕ T.Punctured)).comp g' :=
    ContinuousMap.ext fun z ↦ by
      have : g z = ⟨Sum.inr (k z), hk z ▸ (g z).2⟩ := Subtype.ext (hk z)
      show S.puncturedSplit T (g z) = _
      rw [this]
      rfl
  have h' : MapsTo g' u T.baseSet := fun z hz ↦ by
    have h0 := S.mapsTo_puncturedSplit T (h hz)
    rw [show S.puncturedSplit T (g z) = Sum.inr (g' z) from DFunLike.congr_fun e z] at h0
    exact h0
  refine ⟨g', h', fun _ ↦ rfl, ?_⟩
  refine ((RelativeCohomologyOne.map_map _ _ _ _ _).trans
    (RelativeCohomologyOne.map_congr e _ (fun z hz ↦ h' hz) _)).trans ?_
  refine ((RelativeCohomologyOne.map_map _ h' ⟨Sum.inr, continuous_inr⟩ (fun _ hx ↦
    hx) _).symm).trans
    ?_
  exact congrArg _ (RelativeCohomologyOne.map_inr_sum _ _)

/-- The class of a surface pulls back along a map over the identity to itself. -/
lemma map_omega_of_val (g : C(S.Punctured, S.Punctured)) (h : MapsTo g S.baseSet S.baseSet)
    (hg : ∀ x, (g x).1 = x.1) : RelativeCohomologyOne.map g h S.omega = S.omega :=
  (RelativeCohomologyOne.map_congr (g := ContinuousMap.id _)
    (ContinuousMap.ext fun x ↦ Subtype.ext (hg x)) h (mapsTo_id _) _).trans
      (RelativeCohomologyOne.map_id _)

lemma realFirstCohomology_map_map {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (u : RealFirstCohomology Z) :
    RealFirstCohomology.map f (RealFirstCohomology.map g u) =
      RealFirstCohomology.map (g.comp f) u := by
  refine AddMonoidHom.ext fun a ↦ ?_
  show u (singularHomologyMap 1 _ (singularHomologyMap 1 _ a)) = u (singularHomologyMap 1 _ a)
  rw [← singularHomologyMap_comp]

lemma disjointUnion_sign (x : Fin S.numPoints ⊕ Fin T.numPoints) :
    (S.disjointUnion T).sign (finSumFinEquiv x) = Sum.elim S.sign T.sign x :=
  congrArg (Sum.elim S.sign T.sign) (Equiv.symm_apply_apply _ _)

lemma disjointUnion_colour (x : Fin S.numPoints ⊕ Fin T.numPoints) :
    (S.disjointUnion T).colour (finSumFinEquiv x) = Sum.elim S.colour T.colour x :=
  congrArg (Sum.elim S.colour T.colour) (Equiv.symm_apply_apply _ _)

namespace Relabelling

/-- A relabelling of the first summand of a disjoint union. -/
def sumRight (L : Relabelling S T) (U : DecoratedSurface r) :
    Relabelling (S.disjointUnion U) (T.disjointUnion U) where
  toDiffeomorph := L.toDiffeomorph.sumCongr (Diffeomorph.refl (𝓡 2) U.surface.carrier ∞)
  preserves := L.preserves.sumMap (isOrientationPreserving_id _)
    (L.toDiffeomorph.mdifferentiable (by simp)) mdifferentiable_id
  pointEquiv :=
    finSumFinEquiv.symm.trans ((L.pointEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv)
  range_basePoint := by
    show Sum.map _ _ '' range (S.sumBasePoint U) = range (T.sumBasePoint U)
    rw [range_sumBasePoint, range_sumBasePoint, ← L.range_basePoint, image_union]
    simp only [image_image, Sum.map_inl, Sum.map_inr]
    rfl
  point_eq p := by
    obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective p
    · refine (congrArg (fun i ↦ (T.disjointUnion U).point
        (finSumFinEquiv (Sum.map L.pointEquiv id i))) (Equiv.symm_apply_apply _ _)).trans ?_
      refine (disjointUnion_point_inl _).trans ?_
      rw [disjointUnion_point_inl, L.point_eq]
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      refine Eq.trans ?_ (differential_sum_inl
        ((L.toDiffeomorph.sumCongr (Diffeomorph.refl (𝓡 2) U.surface.carrier ∞)).mdifferentiable
          (by simp)) _ _).symm
      exact ((DFunLike.congr_fun (mfderiv_comp (S.point a).proj
        (mdifferentiableAt_inl (I := 𝓡 2) (M' := U.surface.carrier) _)
        ((L.toDiffeomorph.mdifferentiable (by simp)) _)) _).trans
          (DFunLike.congr_fun (mfderiv_sumInl (I := 𝓡 2)) _)).symm
    · refine (congrArg (fun i ↦ (T.disjointUnion U).point
        (finSumFinEquiv (Sum.map L.pointEquiv id i))) (Equiv.symm_apply_apply _ _)).trans ?_
      refine (disjointUnion_point_inr _).trans ?_
      rw [disjointUnion_point_inr]
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      refine Eq.trans ?_ (differential_sum_inr
        ((L.toDiffeomorph.sumCongr (Diffeomorph.refl (𝓡 2) U.surface.carrier ∞)).mdifferentiable
          (by simp)) _ _).symm
      exact (DFunLike.congr_fun (mfderiv_sumInr (I := 𝓡 2)) _).symm
  sign_eq p := by
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective p
    refine ((congrArg (fun i ↦ (T.disjointUnion U).sign
      (finSumFinEquiv (Sum.map L.pointEquiv id i)))
      (Equiv.symm_apply_apply _ _)).trans (disjointUnion_sign _)).trans ?_
    rw [disjointUnion_sign]
    rcases x with a | b
    exacts [L.sign_eq a, rfl]
  colour_eq p := by
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective p
    refine ((congrArg (fun i ↦ (T.disjointUnion U).colour
      (finSumFinEquiv (Sum.map L.pointEquiv id i)))
      (Equiv.symm_apply_apply _ _)).trans (disjointUnion_colour _)).trans ?_
    rw [disjointUnion_colour]
    rcases x with a | b
    exacts [L.colour_eq a, rfl]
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
        ⟨fun x : U.Punctured ↦ x.1, continuous_subtype_val⟩ fun x ↦ by
          obtain ⟨hx, ex⟩ := e x
          rw [ex, hg]
          rfl
      rw [he]
      exact map_omega_of_val f' hf' e'
  lagrangian_eq := Submodule.ext fun u ↦ by
    show RealFirstCohomology.map inlMap u ∈ T.lagrangian ∧
        RealFirstCohomology.map inrMap u ∈ U.lagrangian ↔
      RealFirstCohomology.map inlMap (RealFirstCohomology.map _ u) ∈ S.lagrangian ∧
        RealFirstCohomology.map inrMap (RealFirstCohomology.map _ u) ∈ U.lagrangian
    rw [L.lagrangian_eq, Submodule.mem_comap]
    erw [realFirstCohomology_map_map, realFirstCohomology_map_map, realFirstCohomology_map_map]
    rfl

/-- A surface is relabelled from its union with an empty surface on the right. -/
def sumEmpty (S A : DecoratedSurface r) [IsEmpty A.surface.carrier] :
    Relabelling (S.disjointUnion A) S where
  toDiffeomorph := Diffeomorph.sumEmpty (𝓡 2) S.surface.carrier (M' := A.surface.carrier) ∞
  preserves := isOrientationPreserving_sumEmpty _ _ (by simp)
  pointEquiv :=
    have : IsEmpty (Fin A.numPoints) := Function.isEmpty fun i ↦ (A.point i).proj
    finSumFinEquiv.symm.trans (Equiv.sumEmpty _ _)
  range_basePoint := by
    show _ '' range (S.sumBasePoint A) = _
    have hA : range A.basePoint = ∅ := Set.eq_empty_of_isEmpty _
    rw [range_sumBasePoint, hA, image_empty, union_empty]
    exact (image_image _ _ _).trans (image_id' _)
  point_eq p := by
    obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective p
    · have : IsEmpty (Fin A.numPoints) := Function.isEmpty fun i ↦ (A.point i).proj
      refine (congrArg (fun i ↦ S.point (Equiv.sumEmpty _ (Fin A.numPoints) i))
        (Equiv.symm_apply_apply finSumFinEquiv (Sum.inl a))).trans ?_
      rw [disjointUnion_point_inl]
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      refine Eq.trans ?_ (differential_sum_inl ((Diffeomorph.sumEmpty (𝓡 2) S.surface.carrier
        (M' := A.surface.carrier) ∞).mdifferentiable (by simp)) _ _).symm
      exact (DFunLike.congr_fun (mfderiv_id (I := 𝓡 2)) _).symm
    · exact isEmptyElim (A.point b).proj
  sign_eq p := by
    obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective p
    · have : IsEmpty (Fin A.numPoints) := Function.isEmpty fun i ↦ (A.point i).proj
      exact (congrArg (fun i ↦ S.sign (Equiv.sumEmpty _ (Fin A.numPoints) i))
        (Equiv.symm_apply_apply finSumFinEquiv (Sum.inl a))).trans
          (disjointUnion_sign (T := A) (Sum.inl a)).symm
    · exact isEmptyElim (A.point b).proj
  colour_eq p := by
    obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective p
    · have : IsEmpty (Fin A.numPoints) := Function.isEmpty fun i ↦ (A.point i).proj
      exact (congrArg (fun i ↦ S.colour (Equiv.sumEmpty _ (Fin A.numPoints) i))
        (Equiv.symm_apply_apply finSumFinEquiv (Sum.inl a))).trans
          (disjointUnion_colour (T := A) (Sum.inl a)).symm
    · exact isEmptyElim (A.point b).proj
  omega_eq g h hg := by
    obtain ⟨g', h', e', he⟩ := exists_map_omega_inl g h
      ⟨fun x : S.Punctured ↦ x.1, continuous_subtype_val⟩ fun x ↦ hg x
    rw [he]
    exact map_omega_of_val g' h' e'
  lagrangian_eq := by
    have hA : A.lagrangian = ⊤ :=
      eq_top_iff.2 fun u _ ↦ Subsingleton.elim (0 : RealFirstCohomology A.surface.carrier) u ▸
        A.lagrangian.zero_mem
    refine Submodule.ext fun u ↦ ?_
    show u ∈ S.lagrangian ↔
      RealFirstCohomology.map inlMap (RealFirstCohomology.map _ u) ∈ S.lagrangian ∧
        RealFirstCohomology.map inrMap (RealFirstCohomology.map _ u) ∈ A.lagrangian
    erw [hA, realFirstCohomology_map_map]
    refine ⟨fun h ↦ ⟨?_, trivial⟩, fun h ↦ ?_⟩
    · convert h using 1
      exact AddMonoidHom.ext fun a ↦ congrArg u (singularHomologyMap_id a)
    · convert h.1 using 1
      exact AddMonoidHom.ext fun a ↦ congrArg u (singularHomologyMap_id a).symm

/-- The two bracketings of a union of three surfaces. -/
def sumAssoc (S T U : DecoratedSurface r) :
    Relabelling ((S.disjointUnion T).disjointUnion U) (S.disjointUnion (T.disjointUnion U)) where
  toDiffeomorph := Diffeomorph.sumAssoc (𝓡 2) _ ∞ _ _
  preserves := isOrientationPreserving_sumAssoc _ _ _ (by simp)
  pointEquiv := finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans
      ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)))
  range_basePoint := by
    have key : ∀ {A B C : Type} (a : Set A) (b : Set B) (c : Set C),
        Equiv.sumAssoc A B C '' (Sum.inl '' (Sum.inl '' a ∪ Sum.inr '' b) ∪ Sum.inr '' c) =
          Sum.inl '' a ∪ Sum.inr '' (Sum.inl '' b ∪ Sum.inr '' c) := fun a b c ↦ by
      simp only [image_union, image_image, union_assoc]
      rfl
    refine ((congrArg _ ?_).trans (key (range S.basePoint) (range T.basePoint)
      (range U.basePoint))).trans ?_
    · exact range_sumBasePoint.trans
        (congrArg (Sum.inl '' · ∪ _) range_sumBasePoint)
    · exact ((congrArg (_ ∪ Sum.inr '' ·) (range_sumBasePoint (S := T) (T := U)).symm).trans
        (range_sumBasePoint (S := S) (T := T.disjointUnion U)).symm)
  point_eq p := by
    have hF := (Diffeomorph.sumAssoc (𝓡 2) S.surface.carrier ∞ T.surface.carrier
      U.surface.carrier).mdifferentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
    let f' := fun x : (Fin S.numPoints ⊕ Fin T.numPoints) ⊕ Fin U.numPoints ↦
      finSumFinEquiv (Sum.map id finSumFinEquiv (Equiv.sumAssoc _ _ _ x))
    let f := fun x ↦ f' (Sum.map finSumFinEquiv.symm id x)
    obtain ⟨q | c, rfl⟩ := finSumFinEquiv.surjective p
    · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective q
      · refine ((congrArg (fun i ↦ (S.disjointUnion (T.disjointUnion U)).point (f i))
          (Equiv.symm_apply_apply finSumFinEquiv
            (Sum.inl (finSumFinEquiv (Sum.inl a))))).trans (congrArg (fun i ↦
            (S.disjointUnion (T.disjointUnion U)).point (f' (Sum.inl i)))
          (Equiv.symm_apply_apply finSumFinEquiv (Sum.inl a)))).trans ?_
        refine (disjointUnion_point_inl _).trans ?_
        erw [disjointUnion_point_inl (S := S.disjointUnion T) (T := U),
          disjointUnion_point_inl (S := S) (T := T)]
        refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
        refine Eq.trans ?_ (((differential_sum_inl hF _ _).trans (differential_sum_inl
          (fun x ↦ (hF _).comp x (mdifferentiableAt_inl x)) _ _))).symm
        exact (DFunLike.congr_fun (mfderiv_sumInl (I := 𝓡 2)) _).symm
      · refine ((congrArg (fun i ↦ (S.disjointUnion (T.disjointUnion U)).point (f i))
          (Equiv.symm_apply_apply finSumFinEquiv
            (Sum.inl (finSumFinEquiv (Sum.inr b))))).trans (congrArg (fun i ↦
            (S.disjointUnion (T.disjointUnion U)).point (f' (Sum.inl i)))
          (Equiv.symm_apply_apply finSumFinEquiv (Sum.inr b)))).trans ?_
        refine (disjointUnion_point_inr _).trans ?_
        erw [disjointUnion_point_inl (S := S.disjointUnion T) (T := U),
          disjointUnion_point_inr (S := S) (T := T), disjointUnion_point_inl (S := T) (T := U)]
        refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
        refine Eq.trans ?_ (((differential_sum_inl hF _ _).trans (differential_sum_inr
          (fun x ↦ (hF _).comp x (mdifferentiableAt_inl x)) _ _))).symm
        exact ((DFunLike.congr_fun (mfderiv_comp _
          (mdifferentiableAt_inr (I := 𝓡 2) (M := S.surface.carrier) _)
          (mdifferentiableAt_inl (I := 𝓡 2) (M' := U.surface.carrier) (T.point b).proj)) _).trans
            ((DFunLike.congr_fun (mfderiv_sumInr (I := 𝓡 2)) _).trans
              (DFunLike.congr_fun (mfderiv_sumInl (I := 𝓡 2)) _))).symm
    · refine (congrArg (fun i ↦ (S.disjointUnion (T.disjointUnion U)).point (f i))
        (Equiv.symm_apply_apply _ _)).trans ?_
      refine (disjointUnion_point_inr _).trans ?_
      erw [disjointUnion_point_inr (S := S.disjointUnion T) (T := U),
        disjointUnion_point_inr (S := T) (T := U)]
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      refine Eq.trans ?_ (differential_sum_inr hF _ _).symm
      exact ((DFunLike.congr_fun (mfderiv_comp _
        (mdifferentiableAt_inr (I := 𝓡 2) (M := S.surface.carrier) _)
        (mdifferentiableAt_inr (I := 𝓡 2) (M := T.surface.carrier) (U.point c).proj)) _).trans
          ((DFunLike.congr_fun (mfderiv_sumInr (I := 𝓡 2)) _).trans
            (DFunLike.congr_fun (mfderiv_sumInr (I := 𝓡 2)) _))).symm
  sign_eq p := by
    let f' := fun x : (Fin S.numPoints ⊕ Fin T.numPoints) ⊕ Fin U.numPoints ↦
      (S.disjointUnion (T.disjointUnion U)).sign
        (finSumFinEquiv (Sum.map id finSumFinEquiv (Equiv.sumAssoc _ _ _ x)))
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective p
    refine (congrArg (fun i ↦ f' (Sum.map finSumFinEquiv.symm id i))
      (Equiv.symm_apply_apply _ _)).trans (Eq.trans ?_ (disjointUnion_sign _).symm)
    rcases x with q | c
    · obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective q
      refine (congrArg (fun i ↦ f' (Sum.inl i)) (Equiv.symm_apply_apply _ _)).trans
        (Eq.trans ?_ (disjointUnion_sign _).symm)
      rcases y with a | b
      · exact disjointUnion_sign _
      · exact (disjointUnion_sign _).trans (disjointUnion_sign _)
    · exact (disjointUnion_sign _).trans (disjointUnion_sign _)
  colour_eq p := by
    let f' := fun x : (Fin S.numPoints ⊕ Fin T.numPoints) ⊕ Fin U.numPoints ↦
      (S.disjointUnion (T.disjointUnion U)).colour
        (finSumFinEquiv (Sum.map id finSumFinEquiv (Equiv.sumAssoc _ _ _ x)))
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective p
    refine (congrArg (fun i ↦ f' (Sum.map finSumFinEquiv.symm id i))
      (Equiv.symm_apply_apply _ _)).trans (Eq.trans ?_ (disjointUnion_colour _).symm)
    rcases x with q | c
    · obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective q
      refine (congrArg (fun i ↦ f' (Sum.inl i)) (Equiv.symm_apply_apply _ _)).trans
        (Eq.trans ?_ (disjointUnion_colour _).symm)
      rcases y with a | b
      · exact disjointUnion_colour _
      · exact (disjointUnion_colour _).trans (disjointUnion_colour _)
    · exact (disjointUnion_colour _).trans (disjointUnion_colour _)
  omega_eq g h hg := by
    refine map_eq_disjointUnion_omega _ g h (fun f hf e ↦ ?_) fun f hf e ↦ ?_
    · obtain ⟨f₁, hf₁, e₁, he₁⟩ := exists_map_omega_inl f hf
        ⟨fun x : S.Punctured ↦ (Sum.inl x.1 : (S.disjointUnion T).surface.carrier),
          continuous_inl.comp continuous_subtype_val⟩ fun x ↦ by
          obtain ⟨hx, ex⟩ := e x
          rw [ex, hg]
          rfl
      obtain ⟨f₂, hf₂, e₂, he₂⟩ := exists_map_omega_inl f₁ hf₁
        ⟨fun x : S.Punctured ↦ x.1, continuous_subtype_val⟩ e₁
      rw [he₁, he₂]
      exact map_omega_of_val f₂ hf₂ e₂
    refine map_eq_disjointUnion_omega _ f hf (fun k hk d ↦ ?_) fun k hk d ↦ ?_
    · obtain ⟨f₁, hf₁, e₁, he₁⟩ := exists_map_omega_inl k hk
        ⟨fun x : T.Punctured ↦ (Sum.inr x.1 : (S.disjointUnion T).surface.carrier),
          continuous_inr.comp continuous_subtype_val⟩ fun x ↦ by
          obtain ⟨hx, dx⟩ := d x
          obtain ⟨hy, ey⟩ := e ⟨Sum.inl x.1, hx⟩
          rw [dx, ey, hg]
          rfl
      obtain ⟨f₂, hf₂, e₂, he₂⟩ := exists_map_omega_inr f₁ hf₁
        ⟨fun x : T.Punctured ↦ x.1, continuous_subtype_val⟩ e₁
      rw [he₁, he₂]
      exact map_omega_of_val f₂ hf₂ e₂
    · obtain ⟨f₁, hf₁, e₁, he₁⟩ := exists_map_omega_inr k hk
        ⟨fun x : U.Punctured ↦ x.1, continuous_subtype_val⟩ fun x ↦ by
          obtain ⟨hx, dx⟩ := d x
          obtain ⟨hy, ey⟩ := e ⟨Sum.inr x.1, hx⟩
          rw [dx, ey, hg]
          rfl
      rw [he₁]
      exact map_omega_of_val f₁ hf₁ e₁
  lagrangian_eq := Submodule.ext fun u ↦ by
    show RealFirstCohomology.map inlMap u ∈ S.lagrangian ∧
        (RealFirstCohomology.map inlMap (RealFirstCohomology.map inrMap u) ∈ T.lagrangian ∧
          RealFirstCohomology.map inrMap (RealFirstCohomology.map inrMap u) ∈ U.lagrangian) ↔
      (RealFirstCohomology.map inlMap
          (RealFirstCohomology.map inlMap (RealFirstCohomology.map _ u)) ∈ S.lagrangian ∧
        RealFirstCohomology.map inrMap
          (RealFirstCohomology.map inlMap (RealFirstCohomology.map _ u)) ∈ T.lagrangian) ∧
        RealFirstCohomology.map inrMap (RealFirstCohomology.map _ u) ∈ U.lagrangian
    erw [realFirstCohomology_map_map, realFirstCohomology_map_map, realFirstCohomology_map_map,
      realFirstCohomology_map_map, realFirstCohomology_map_map, realFirstCohomology_map_map,
      realFirstCohomology_map_map, and_assoc]
    rfl

end Relabelling

end DecoratedSurface

end Canon

end
