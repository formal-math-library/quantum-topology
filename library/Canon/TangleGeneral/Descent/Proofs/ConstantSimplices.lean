import Canon.TangleGeneral.Descent.Proofs.ReadingPoint
import Canon.TangleGeneral.Glued.Proofs.SingularOverVertex
import Canon.TangleGeneral.Local.Proofs.DiagonalFibre
import Canon.TangleGeneral.Slices.Proofs.RegularStrict

/-!
# Theories over the constant simplices at a plane

The tangles labelled over the constant simplices at a plane project to those labelled at the
point by local maps, a simplex being contractible.  So the value at the point of the theories on
the tangles labelled there is a weak equivalence onto the theories over the constant simplices.

## Main definitions

* `TangleGeneral.Descent.vertexLabels v`: the tangles labelled over the simplices of a vertex.

## Main results

* `TangleGeneral.Descent.isWeakEquivalence_pointValue`
* `TangleGeneral.Descent.isWeakEquivalence_reading_point`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HigherTangle TangleGeneral.Labels TangleGeneral.Local
open TangleGeneral.Glued (vertexSimplex vertexSimplex_map)
open Canon (mapSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Descent

variable {r e n : ℕ}

/-- Moving labels affinely along a composite is moving them twice. -/
theorem labelled_affine_comp {a b d : SimplexCategory} (f : a ⟶ b) (g : b ⟶ d)
    {u : C(stdSimplex ℝ (Fin (a.len + 1)), Planes r e n)}
    {v : C(stdSimplex ℝ (Fin (b.len + 1)), Planes r e n)}
    {w : C(stdSimplex ℝ (Fin (d.len + 1)), Planes r e n)}
    (h₁ : ∀ z, v (affineMap f z) = u z) (h₂ : ∀ z, w (affineMap g z) = v z)
    (h₃ : ∀ z, w (affineMap (f ≫ g) z) = u z) :
    Labelled.map (a := pathStart u) (a' := pathStart w) (pathMap (affineMap (f ≫ g)) h₃)
        (fun _ ↦ rfl) =
      Labelled.map (a := pathStart u) (a' := pathStart v) (pathMap (affineMap f) h₁)
          (fun _ ↦ rfl) ≫
        Labelled.map (a := pathStart v) (a' := pathStart w) (pathMap (affineMap g) h₂)
          (fun _ ↦ rfl) := by
  refine NatTrans.ext (funext fun K ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
    fun σ ↦ ?_)
  refine LabelledSimplex.ext_label
    (σ := ((Labelled.map (a := pathStart u) (a' := pathStart w) (pathMap (affineMap (f ≫ g)) h₃)
      fun _ ↦ rfl).app K).app l σ)
    (τ := ((Labelled.map (a := pathStart v) (a' := pathStart w) (pathMap (affineMap g) h₂)
      fun _ ↦ rfl).app K).app l
      (((Labelled.map (a := pathStart u) (a' := pathStart v) (pathMap (affineMap f) h₁)
        fun _ ↦ rfl).app K).app l σ))
    rfl fun q _ _ ↦ Subtype.ext (Prod.ext ?_ rfl)
  exact (stdSimplex.map_comp_apply (⇑f.toOrderHom) (⇑g.toOrderHom) _).symm

/-- **The tangles labelled over the simplices of a vertex.** -/
def vertexLabels (v : (planeSimplices r e n) _⦋0⦌) : SimplexCategory ⥤ Diagram (e + n) where
  obj m := Labelled (pathStart (planesAlong (vertexSimplex v (op m))))
  map f := Labelled.map (pathMap (affineMap f)
    (planesAlong_of_map f.op (vertexSimplex_map v f.op))) fun _ ↦ rfl
  map_id m := by
    refine NatTrans.ext (funext fun K ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
      fun σ ↦ ?_)
    exact LabelledSimplex.ext_label rfl fun _ _ _ ↦
      Subtype.ext (Prod.ext (stdSimplex.map_id_apply _) rfl)
  map_comp f g := labelled_affine_comp f g _ _ _

/-- The empty tangles among them. -/
def vertexLabelsBase (v : (planeSimplices r e n) _⦋0⦌) :
    (Functor.const _).obj (HigherBord.IntN (e + n)) ⟶ vertexLabels v where
  app m := emptyLabelled (pathStart (planesAlong (vertexSimplex v (op m))))
  naturality _ _ _ := (Category.id_comp _).trans (emptyLabelled_map _ fun _ ↦ rfl).symm

variable (π : C(PUnit, Planes r e n))

/-- The planes over the simplices of the vertex of a point are those at the point. -/
theorem planesAlong_pointVertex (m : SimplexCategory) (z : stdSimplex ℝ (Fin (m.len + 1))) :
    π PUnit.unit =
      planesAlong (vertexSimplex ((singPlanes π).app (op ⦋0⦌) pointVertex) (op m)) z :=
  planesAlong_of_map (m.const ⦋0⦌ 0).op (s := (singPlanes π).app (op ⦋0⦌) pointVertex) rfl z

/-- The projection to the tangles labelled at the point. -/
def pointProjection : vertexLabels ((singPlanes π).app (op ⦋0⦌) pointVertex) ⟶
    (Functor.const _).obj (Labelled (pathStart π)) where
  app m := Labelled.map (pathMap (ContinuousMap.const _ PUnit.unit)
    fun z ↦ planesAlong_pointVertex π m z) fun _ ↦ rfl
  naturality _ _ _ := NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦
    ConcreteCategory.hom_ext _ _ fun _ ↦ LabelledSimplex.ext_label rfl fun _ _ _ ↦ rfl)

/-- The contraction of a simplex to its barycentre. -/
def simplexContractionMap (m : ℕ) :
    C(unitInterval × stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (m + 1))) where
  toFun w :=
    ⟨(1 - (w.1 : ℝ)) • (stdSimplex.barycenter (X := Fin (m + 1))).1 + (w.1 : ℝ) • w.2.1,
      convex_stdSimplex ℝ _ (stdSimplex.barycenter (X := Fin (m + 1))).2 w.2.2
        (sub_nonneg.2 w.1.2.2) w.1.2.1 (sub_add_cancel _ _)⟩
  continuous_toFun := by fun_prop

/-- The projection is local in each degree. -/
theorem isLocal_pointProjection (m : SimplexCategory) :
    IsLocal ((pointProjection π).app m) := by
  refine isLocal_of_levelwise fun K ↦ (HigherCat.Bridge.isWeakEquivalence_iff _).2 ?_
  exact Labelled.isWeakEquivalence_map_app _ (fun _ ↦ rfl)
    (pathMap (ContinuousMap.const PUnit stdSimplex.barycenter)
      fun _ ↦ (planesAlong_pointVertex π m _).symm) (fun _ ↦ rfl)
    (pathHomotopy (simplexContractionMap m.len) fun _ _ ↦
      (planesAlong_pointVertex π m _).symm.trans (planesAlong_pointVertex π m _)) (fun _ _ ↦ rfl)
    (fun z ↦ Subtype.ext (Prod.ext (Subtype.ext (by
      simp [simplexContractionMap, pathHomotopy, pathMap])) rfl))
    (fun z ↦ Subtype.ext (Prod.ext (Subtype.ext (by
      simp [simplexContractionMap, pathHomotopy])) rfl))
    ContinuousMap.snd (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) K

variable {Z : Diagram (e + n)} (c : HigherBord.IntN (e + n) ⟶ Z) (v : (planeSimplices r e n) _⦋0⦌)

/-- The maps out of the tangles labelled over the simplices of a vertex which are `c` on the
empty tangles. -/
abbrev vertexTheories : SSet.{0} :=
  pullback (singMap (baseMap (vertexLabelsBase v)) Z :
      sing (prismed (vertexLabels v)) Z ⟶ mapSpace (HigherBord.IntN (e + n)) Z)
    (SSet.const (X := Δ[0]) (mapSpace.ofHom c))

/-- Such a map is `c` on the empty tangles. -/
theorem vertexTheories_base {L : SimplexCategoryᵒᵖ} (z : (vertexTheories c v).obj L) :
    emptyAlong r e n (vertexSimplex v L) ≫
        ((pullback.fst _ _ : vertexTheories c v ⟶ sing (prismed (vertexLabels v)) Z).app L z :) =
      tensorFst _ _ ≫ c := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := (singMap (baseMap (vertexLabelsBase v)) Z :
      sing (prismed (vertexLabels v)) Z ⟶ mapSpace (HigherBord.IntN (e + n)) Z))
    (g := SSet.const (X := Δ[0]) (mapSpace.ofHom c))) L) z).trans ?_
  refine NatTrans.ext (funext fun K ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  rfl

/-- They are theories over the simplices of the vertex. -/
def vertexTheoriesIncl : vertexTheories c v ⟶ space r c where
  app L := ↾fun z ↦ ⟨vertexSimplex v L,
    (pullback.fst _ _ : vertexTheories c v ⟶ sing (prismed (vertexLabels v)) Z).app L z,
    vertexTheories_base c v z⟩
  naturality L L' θ := by
    ext z
    refine Simplex.ext' (vertexSimplex_map v θ).symm fun h ↦ ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply
      (pullback.fst _ _ : vertexTheories c v ⟶ sing (prismed (vertexLabels v)) Z) θ z).symm
    exact (act_comp_assoc θ (𝟙 L') rfl h (by
      rw [Category.comp_id]; exact vertexSimplex_map v θ) _).trans
      (by simp only [Category.comp_id]; rfl)

/-- **The theories over the simplices of a vertex are the fibre over it.** -/
theorem isPullback_vertexTheoriesIncl :
    IsPullback (vertexTheoriesIncl c v) (SSet.stdSimplex.isTerminalObj₀.from _) (proj r c)
      (SSet.const (X := Δ[0]) v) := by
  have : Mono (SSet.const (X := Δ[0]) v) :=
    ⟨fun _ _ _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have : Mono (pullback.fst _ _ : vertexTheories c v ⟶ sing (prismed (vertexLabels v)) Z) :=
    ⟨fun _ _ e ↦ pullback.hom_ext e (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  have : ∀ L, Mono ((pullback.fst _ _ :
      vertexTheories c v ⟶ sing (prismed (vertexLabels v)) Z).app L) := fun L ↦ inferInstance
  have w : vertexTheoriesIncl c v ≫ proj r c =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (X := Δ[0]) v := rfl
  let u := pullback.lift (f := proj r c) (g := SSet.const (X := Δ[0]) v) (vertexTheoriesIncl c v)
    (SSet.stdSimplex.isTerminalObj₀.from _) w
  suffices IsIso u from IsPullback.of_iso (IsPullback.of_hasPullback _ _) (asIso u).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [u]; exact pullback.lift_fst _ _ _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp) (by simp)
  have : ∀ L, IsIso (u.app L) := fun L ↦ by
    refine (isIso_iff_bijective _).2 ⟨fun y z h ↦ ?_, fun z ↦ ?_⟩
    · have h' := congrArg ((pullback.fst (proj r c) (SSet.const (X := Δ[0]) v)).app L) h
      rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, pullback.lift_fst] at h'
      exact (mono_iff_injective _).1 (inferInstance : Mono
        ((pullback.fst _ _ : vertexTheories c v ⟶ sing (prismed (vertexLabels v)) Z).app L))
          (eq_of_heq (Simplex.mk.inj (h' :)).2)
    · let x := (pullback.fst (proj r c) (SSet.const (X := Δ[0]) v)).app L z
      have hx : x.base = vertexSimplex v L := by
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
          (f := proj r c) (g := SSet.const (X := Δ[0]) v)) L) z
        rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h
        exact h
      have hbase : emptyAlong r e n (vertexSimplex v L) ≫
          act (𝟙 L) (show (planeSimplices r e n).map (𝟙 L) x.base = vertexSimplex v L by
            simp [hx]) ≫ x.map = tensorFst _ _ ≫ c := by
        rw [← Category.assoc, emptyAlong_act, Category.assoc, x.map_base]
        rfl
      let φ : (sing (prismed (vertexLabels v)) Z).obj L := act (𝟙 L)
        (show (planeSimplices r e n).map (𝟙 L) x.base = vertexSimplex v L by simp [hx]) ≫ x.map
      let y : SSet.stdSimplex.obj L.unop ⟶ vertexTheories c v :=
        pullback.lift (SSet.yonedaEquiv.symm φ) (SSet.stdSimplex.isTerminalObj₀.from _) (by
          refine SSet.yonedaEquiv.injective ?_
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          refine hbase.trans ?_
          refine NatTrans.ext (funext fun K ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
            fun p ↦ ?_)
          rfl)
      have hy : (pullback.fst _ _ : vertexTheories c v ⟶
          sing (prismed (vertexLabels v)) Z).app L (SSet.yonedaEquiv y) = φ := by
        refine (SSet.yonedaEquiv_comp y _).symm.trans ?_
        rw [pullback.lift_fst, Equiv.apply_symm_apply]
      refine ⟨SSet.yonedaEquiv y, ?_⟩
      refine (mono_iff_injective _).1 (inferInstance : Mono
        ((pullback.fst (proj r c) (SSet.const (X := Δ[0]) v)).app L)) ?_
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.lift_fst _ _ w) L) (SSet.yonedaEquiv y)).trans ?_
      exact Simplex.ext' hx.symm fun _ ↦ hy.symm
  exact NatIso.isIso_of_isIso_app u

/-- **The value at a point is a weak equivalence** for a target. -/
theorem isWeakEquivalence_pointValue (hZ : IsTarget Z) :
    Canon.IsWeakEquivalence (pointValue c π) := by
  let v := (singPlanes π).app (op ⦋0⦌) pointVertex
  let e : singularSpace PUnit ≅ (Δ[0] : SSet.{0}) :=
    isTerminalSingularPoint.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
  have hv : SSet.const (X := Δ[0]) v = e.inv ≫ singPlanes π := by
    rw [isTerminalSingularPoint.hom_ext e.inv (SSet.const pointVertex)]
    rfl
  have sq : IsPullback (vertexTheoriesIncl c v) (SSet.stdSimplex.isTerminalObj₀.from _ ≫ e.inv)
      (proj r c) (singPlanes π) :=
    (isPullback_vertexTheoriesIncl c v).of_iso (Iso.refl _) (Iso.refl _) e.symm (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp [hv])
  have hp : ∀ m, (vertexLabelsBase v).app m ≫ (pointProjection π).app m =
      emptyLabelled (pathStart π) := fun _ ↦ emptyLabelled_map _ _
  have hfib := isWeakEquivalence_fibreProjection (vertexLabelsBase v) c (pointProjection π) hp
    (fun _ ↦ inferInstanceAs (Mono (emptyLabelled _))) (isLocal_pointProjection π) hZ
  have key : pointValue c π =
      fibreProjection (vertexLabelsBase v) c (pointProjection π) hp ≫ sq.isoPullback.hom := by
    refine pullback.hom_ext ?_ (isTerminalSingularPoint.hom_ext _ _)
    rw [Category.assoc, IsPullback.isoPullback_hom_fst, pointValue, Category.assoc, readingValue,
      pullback.lift_fst]
    refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    have hfst := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
      fibreProjection (vertexLabelsBase v) c (pointProjection π) hp ≫ pullback.fst _ _ =
        theoriesι c π ≫ singMap (projection (pointProjection π)) Z) L) z
    have hbase : (singPlanes π).app L ((SSet.const pointVertex).app L z) = vertexSimplex v L :=
      NatTrans.naturality_apply (singPlanes π) _ _
    refine Simplex.ext' hbase fun h ↦ ?_
    refine Eq.trans (congrArg (act (𝟙 L) h ≫ ·) hfst) ?_
    refine NatTrans.ext (funext fun K ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
      fun p ↦ ?_)
    refine congrArg (fun w ↦ ((((theoriesι c π).app L z :) : _ ⟶ Z).app K).app l w) ?_
    exact Prod.ext (LabelledSimplex.ext_label rfl fun _ _ _ ↦ Subtype.ext (Prod.ext rfl rfl))
      (SSet.stdSimplex.objEquiv.injective (Category.comp_id (SSet.stdSimplex.objEquiv p.2)))
  rw [key]
  exact hfib.comp (.of_isIso _)

/-- **Reading at a point is a weak equivalence** for a target. -/
theorem isWeakEquivalence_reading_point (hZ : IsTarget Z) :
    Canon.IsWeakEquivalence (reading c π) :=
  (isWeakEquivalence_reading_point_iff c π).2 (isWeakEquivalence_pointValue π c hZ)

end TangleGeneral.Descent
