import Canon.PrTensor.Presentation.Proofs.Model.Spine.GlueHom
import Canon.PrTensor.Presentation.Proofs.Model.Spine.GlueIcons
import Canon.PrTensor.Presentation.Proofs.Model.Spine.GlueTransport

/-!
# Gluing morphisms and icons of simplicial data

Morphisms and icons between data on `[a + 1]` are glued from those between their fronts on `[a]`
and between their last edges.

## Main results

* `CollageHom.exists_simplex_glue_hom`, `CollageHom.exists_simplex_glue_icon`,
  `CollageHom.simplex_glue_hom_ext`.
-/

noncomputable section

open CategoryTheory Simplicial

namespace BraidedDualizability.TensModel

open Canon

universe u

/-- The face of `[a + 1]` omitting the last vertex. -/
abbrev frontPoints (a : ℕ) : Fin (a + 1) →o Fin (a + 2) :=
  (SimplicialSpace.frontIncl a 1).toOrderHom

/-- The edge from vertex `a` to `a + 1`. -/
abbrev backPoints (a : ℕ) : Fin 2 →o Fin (a + 2) :=
  (SimplicialSpace.backIncl a 1).toOrderHom

/-- The vertex `a` of `[a]`. -/
abbrev lastVertexPoint (a : ℕ) : Fin 1 →o Fin (a + 1) :=
  (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).toOrderHom

/-- The vertex `0` of `[1]`. -/
abbrev firstVertexPoint : Fin 1 →o Fin 2 :=
  (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).toOrderHom

theorem frontPoints_lastVertexPoint (a : ℕ) :
    (frontPoints a).comp (lastVertexPoint a) = (backPoints a).comp firstVertexPoint :=
  OrderHom.ext _ _ (funext fun _ ↦ rfl)

/-- The renaming back from two added top elements to `[a + 1]`. -/
abbrev ofSpinePoints (a : ℕ) : WithTop (WithTop (Fin a)) →o Fin (a + 2) :=
  (ofTopLast (a + 1)).comp (ofTopLast a).withTopMap

/-- Rename the last two vertices of `[a + 1]` as two top elements. -/
abbrev spinePoints (a : ℕ) : Fin (a + 2) →o WithTop (WithTop (Fin a)) :=
  (topLast a).withTopMap.comp (topLast (a + 1))

theorem topLast_ofTopLast (n : ℕ) : (topLast n).comp (ofTopLast n) = OrderHom.id := by
  refine OrderHom.ext _ _ (funext fun x ↦ ?_)
  cases x with
  | top => exact topLast_last n
  | coe i => exact topLast_castSucc n i

theorem ofTopLast_comp_topLast (n : ℕ) : (ofTopLast n).comp (topLast n) = OrderHom.id :=
  OrderHom.ext _ _ (funext (ofTopLast_topLast n))

theorem spinePoints_ofSpinePoints (a : ℕ) :
    (spinePoints a).comp (ofSpinePoints a) = OrderHom.id := by
  refine OrderHom.ext _ _ (funext fun x ↦ ?_)
  change (topLast a).withTopMap (((topLast (a + 1)).comp (ofTopLast (a + 1)))
    ((ofTopLast a).withTopMap x)) = x
  rw [topLast_ofTopLast]
  cases x with
  | top => rfl
  | coe i => exact congrArg WithTop.some (DFunLike.congr_fun (topLast_ofTopLast a) i)

theorem ofSpinePoints_spinePoints (a : ℕ) :
    (ofSpinePoints a).comp (spinePoints a) = OrderHom.id := by
  refine OrderHom.ext _ _ (funext fun i ↦ ?_)
  change ofTopLast (a + 1) ((ofTopLast a).withTopMap ((topLast a).withTopMap (topLast (a + 1) i))) =
    i
  refine Eq.trans (congrArg _ ?_) (ofTopLast_topLast (a + 1) i)
  cases topLast (a + 1) i with
  | top => rfl
  | coe j => exact congrArg WithTop.some (ofTopLast_topLast a j)

theorem ofSpinePoints_lastPoints (a : ℕ) :
    (ofSpinePoints a).comp (Tail.lastPoints (Fin a)) = (backPoints a).comp ofEdgePoints :=
  OrderHom.ext _ _ (funext fun | none => rfl | some ⟨⟩ => rfl)

theorem edgePoints_ofEdgePoints : edgePoints.comp ofEdgePoints = OrderHom.id :=
  OrderHom.ext _ _ (funext fun | none => rfl | some ⟨⟩ => rfl)

theorem ofEdgePoints_comp_edgePoints : ofEdgePoints.comp edgePoints = OrderHom.id :=
  OrderHom.ext _ _ (funext ofEdgePoints_edgePoints)

namespace CollageHom

variable {k : Type u} [Field k] {a : ℕ} {B B' : Collage k (Fin (a + 2))}
  (hB : B.IsMoritaDiagram) {F G : CollageHom B B'}

include hB

/-- Icons on `[a + 1]` are equal if they agree on the front and on the last edge. -/
theorem simplex_glue_hom_ext {η θ : F ⟶ G}
    (h₁ : (restrictFunctor (frontPoints a)).map η = (restrictFunctor (frontPoints a)).map θ)
    (h₂ : (restrictFunctor (backPoints a)).map η = (restrictFunctor (backPoints a)).map θ) :
    η = θ := by
  refine (bijective_restrict_map (e := ofSpinePoints a) (d := spinePoints a)
    (ofSpinePoints_spinePoints a) (spinePoints_ofSpinePoints a)).1
    (glue_hom_ext (hB.restrict _ _) (congrArg (restrictFunctor (ofTopLast a)).map h₁) ?_)
  have e := ofSpinePoints_lastPoints a
  exact eq_of_heq ((heq_restrict_map e η).trans
    ((heq_of_eq (congrArg (restrictFunctor ofEdgePoints).map h₂)).trans
      (heq_restrict_map e θ).symm))

/-- Icons on the front and last edge that agree at vertex `a` come from an icon on `[a + 1]`. -/
theorem exists_simplex_glue_icon (u : F.restrict (frontPoints a) ⟶ G.restrict (frontPoints a))
    (v : F.restrict (backPoints a) ⟶ G.restrict (backPoints a))
    (h : HEq ((restrictFunctor (lastVertexPoint a)).map u)
      ((restrictFunctor firstVertexPoint).map v)) :
    ∃ η : F ⟶ G, (restrictFunctor (frontPoints a)).map η = u ∧
      (restrictFunctor (backPoints a)).map η = v := by
  have e := ofSpinePoints_lastPoints a
  obtain ⟨v₀, hv₀⟩ := exists_icon_of_eq (F := F) (G := G) e.symm
    ((restrictFunctor ofEdgePoints).map v)
  have hmid := heq_app (frontPoints_lastVertexPoint a) h 0 0 le_rfl
  have hv₁ := heq_app e hv₀ firstLast firstLast le_rfl
  obtain ⟨η₀, h₁, h₂⟩ := exists_glue_icon (B := B.restrict (ofSpinePoints a))
    (F := F.restrict (ofSpinePoints a)) (G := G.restrict (ofSpinePoints a)) (hB.restrict _ _)
    ((restrictFunctor (ofTopLast a)).map u) v₀
    (fun X ↦ NatTrans.congr_app (eq_of_heq (hmid.trans hv₁.symm)) X)
  obtain ⟨η, hη⟩ := (bijective_restrict_map (F := F) (G := G) (e := ofSpinePoints a)
    (d := spinePoints a) (ofSpinePoints_spinePoints a) (spinePoints_ofSpinePoints a)).2 η₀
  subst hη
  refine ⟨η, ?_, ?_⟩
  · exact (bijective_restrict_map (e := ofTopLast a) (d := topLast a) (ofTopLast_comp_topLast a)
      (topLast_ofTopLast a)).1 h₁
  · refine (bijective_restrict_map (e := ofEdgePoints) (d := edgePoints)
      ofEdgePoints_comp_edgePoints edgePoints_ofEdgePoints).1 (eq_of_heq ?_)
    exact (heq_restrict_map e.symm η).trans ((heq_of_eq h₂).trans hv₀)

/-- Morphisms on the front and last edge that agree at vertex `a` come, up to icons agreeing
there, from a morphism on `[a + 1]`. -/
theorem exists_simplex_glue_hom
    (s : CollageHom (B.restrict (frontPoints a)) (B'.restrict (frontPoints a)))
    (t : CollageHom (B.restrict (backPoints a)) (B'.restrict (backPoints a)))
    (h : HEq (s.restrict (lastVertexPoint a)) (t.restrict firstVertexPoint)) :
    ∃ (F : CollageHom B B') (u : F.restrict (frontPoints a) ≅ s)
      (v : F.restrict (backPoints a) ≅ t),
      HEq ((restrictFunctor (lastVertexPoint a)).map u.hom)
        ((restrictFunctor firstVertexPoint).map v.hom) := by
  have e := ofSpinePoints_lastPoints a
  obtain ⟨t₀, ht₀⟩ := exists_hom_of_eq (B := B) (B' := B') e.symm (t.restrict ofEdgePoints)
  let s₀ : CollageHom ((B.restrict (ofSpinePoints a)).restrict (Tail.oldPoints (Fin a)))
      ((B'.restrict (ofSpinePoints a)).restrict (Tail.oldPoints (Fin a))) :=
    s.restrict (ofTopLast a)
  let toPoint : PUnit.{1} →o Fin 1 := OrderHom.const PUnit.{1} 0
  have hc : ∀ {p q : Fin 1 →o Fin (a + 2)} (_ : p = q)
      {x : CollageHom (B.restrict p) (B'.restrict p)}
      {y : CollageHom (B.restrict q) (B'.restrict q)},
      HEq x y → HEq (x.restrict toPoint) (y.restrict toPoint) := by
    intro p q hpq x y hxy
    subst hpq
    cases hxy
    rfl
  have hl : ∀ {p q : WithTop PUnit.{1} →o Fin (a + 2)} (_ : p = q)
      {x : CollageHom (B.restrict p) (B'.restrict p)}
      {y : CollageHom (B.restrict q) (B'.restrict q)},
      HEq x y → HEq (x.restrict (OrderHom.const PUnit.{1} firstLast))
        (y.restrict (OrderHom.const PUnit.{1} firstLast)) := by
    intro p q hpq x y hxy
    subst hpq
    cases hxy
    rfl
  have hξ : atJunctionOld (B := B.restrict (ofSpinePoints a)) (B' := B'.restrict (ofSpinePoints a))
      s₀ = atJunctionLast t₀ :=
    eq_of_heq ((hc (frontPoints_lastVertexPoint a) h).trans (hl e ht₀).symm)
  obtain ⟨F₀, u₀, v₀, hj⟩ := CollageHom.exists_glue_hom (B := B.restrict (ofSpinePoints a))
    (B' := B'.restrict (ofSpinePoints a)) s₀ t₀ (eqToIso hξ) (hB.restrict _ _)
  obtain ⟨F, rfl⟩ := surjective_restrict (B := B) (B' := B') (e := ofSpinePoints a)
    (d := spinePoints a) (ofSpinePoints_spinePoints a) (spinePoints_ofSpinePoints a) F₀
  obtain ⟨v₁, hv₁⟩ := exists_iso_of_eq (F := F) e ht₀ v₀
  obtain ⟨u, hu⟩ : ∃ u : F.restrict (frontPoints a) ≅ s,
      (restrictFunctor (ofTopLast a)).map u.hom = u₀.hom := by
    have hb := fun X Y ↦ bijective_restrict_map (B := B.restrict (frontPoints a))
      (B' := B'.restrict (frontPoints a)) (F := X) (G := Y) (e := ofTopLast a) (d := topLast a)
      (ofTopLast_comp_topLast a) (topLast_ofTopLast a)
    obtain ⟨η, hη⟩ := (hb (F.restrict (frontPoints a)) s).2 u₀.hom
    obtain ⟨θ, hθ⟩ := (hb s (F.restrict (frontPoints a))).2 u₀.inv
    refine ⟨⟨η, θ, (hb _ _).1 ?_, (hb _ _).1 ?_⟩, hη⟩
    · exact ((restrictFunctor (ofTopLast a)).map_comp η θ).trans
        ((congrArg₂ (· ≫ ·) hη hθ).trans u₀.hom_inv_id)
    · exact ((restrictFunctor (ofTopLast a)).map_comp θ η).trans
        ((congrArg₂ (· ≫ ·) hθ hη).trans u₀.inv_hom_id)
  obtain ⟨v, hv⟩ : ∃ v : F.restrict (backPoints a) ≅ t,
      (restrictFunctor ofEdgePoints).map v.hom = v₁.hom := by
    have hb := fun X Y ↦ bijective_restrict_map (B := B.restrict (backPoints a))
      (B' := B'.restrict (backPoints a)) (F := X) (G := Y) (e := ofEdgePoints) (d := edgePoints)
      ofEdgePoints_comp_edgePoints edgePoints_ofEdgePoints
    obtain ⟨η, hη⟩ := (hb (F.restrict (backPoints a)) t).2 v₁.hom
    obtain ⟨θ, hθ⟩ := (hb t (F.restrict (backPoints a))).2 v₁.inv
    refine ⟨⟨η, θ, (hb _ _).1 ?_, (hb _ _).1 ?_⟩, hη⟩
    · exact ((restrictFunctor ofEdgePoints).map_comp η θ).trans
        ((congrArg₂ (· ≫ ·) hη hθ).trans v₁.hom_inv_id)
    · exact ((restrictFunctor ofEdgePoints).map_comp θ η).trans
        ((congrArg₂ (· ≫ ·) hθ hη).trans v₁.inv_hom_id)
  refine ⟨F, u, v, ?_⟩
  have hξ' : ∀ {X Y : CollageHom
      (((B.restrict (ofSpinePoints a)).restrict (Tail.oldPoints (Fin a))).restrict
        (OrderHom.const PUnit.{1} (⊤ : WithTop (Fin a))))
      (((B'.restrict (ofSpinePoints a)).restrict (Tail.oldPoints (Fin a))).restrict
        (OrderHom.const PUnit.{1} (⊤ : WithTop (Fin a))))} (w : X = Y),
      HEq ((eqToIso w).hom.app PUnit.unit PUnit.unit le_rfl)
        (𝟙 (X.app PUnit.unit PUnit.unit le_rfl)) := by
    intro X Y w
    subst w
    rfl
  have hcomp : HEq (u₀.hom.app ⊤ ⊤ le_rfl) (v₀.hom.app firstLast firstLast le_rfl) := by
    refine HEq.trans ?_ (heq_of_eq hj)
    have hid : ∀ {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] {X Y Z : C ⥤ D} (f : X ⟶ Y)
        {g : Y ⟶ Z} (_ : Y = Z), HEq g (𝟙 Y) → HEq f (f ≫ g) := by
      intro C D _ _ X Y Z f g hYZ hg
      subst hYZ
      cases hg
      rw [Category.comp_id]
    exact hid _ (congrArg (fun K ↦ CollageHom.app K PUnit.unit PUnit.unit le_rfl) hξ) (hξ' hξ)
  have hp := frontPoints_lastVertexPoint a
  have hu' : HEq (u.hom.app (ofTopLast a ⊤) (ofTopLast a ⊤) le_rfl) (u₀.hom.app ⊤ ⊤ le_rfl) :=
    heq_of_eq (congrArg (fun η ↦ Icon.app η ⊤ ⊤ le_rfl) hu)
  have hv' : HEq (v₀.hom.app firstLast firstLast le_rfl) (v.hom.app 0 0 le_rfl) := by
    have hap : ∀ {p q : WithTop PUnit.{1} →o Fin (a + 2)} (_ : p = q)
        {X : CollageHom (B.restrict p) (B'.restrict p)}
        {Y : CollageHom (B.restrict q) (B'.restrict q)} (_ : HEq X Y)
        {x : F.restrict p ⟶ X} {y : F.restrict q ⟶ Y}, HEq x y →
        HEq (x.app firstLast firstLast le_rfl) (y.app firstLast firstLast le_rfl) := by
      intro p q hpq X Y hXY x y hxy
      subst hpq
      cases hXY
      cases hxy
      rfl
    exact (hap e ht₀ hv₁.symm).trans
      (heq_of_eq (congrArg (fun η ↦ Icon.app η firstLast firstLast le_rfl) hv).symm)
  exact heq_of_app hp
    (by
      have hr : ∀ {p q : Fin 1 →o Fin (a + 2)} (_ : p = q), HEq (F.restrict p) (F.restrict q) := by
        intro p q hpq
        subst hpq
        rfl
      exact hr hp) h fun i j _ ↦ by
      obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim j 0
      exact (hu'.trans hcomp).trans hv'

omit hB in
/-- An icon on `[a + 1]` is invertible on every endomorphism category once its restrictions to the
front and to the last edge are. -/
theorem isIso_app_diag_of_restrict {η : F ⟶ G}
    (h₁ : ∀ i (X : (B.restrict (frontPoints a)).Cell i i le_rfl),
      IsIso ((((restrictFunctor (frontPoints a)).map η).app i i le_rfl).app X))
    (h₂ : ∀ i (X : (B.restrict (backPoints a)).Cell i i le_rfl),
      IsIso ((((restrictFunctor (backPoints a)).map η).app i i le_rfl).app X)) :
    ∀ i (X : B.Cell i i le_rfl), IsIso ((η.app i i le_rfl).app X) := by
  intro i
  induction i using Fin.lastCases with
  | last => exact h₂ 1
  | cast j => exact h₁ j

end CollageHom

end BraidedDualizability.TensModel

end
