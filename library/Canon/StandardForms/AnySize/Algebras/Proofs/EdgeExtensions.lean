import Canon.CobordismGeneral.Algebras.Proofs.FramedEdges
import Canon.StandardForms.AnySize.Algebras.Proofs.SegalCategories
import Canon.StandardForms.AnySize.Algebras.Proofs.Subcategory

/-!
# Framed edges from the Segal conditions

Framed edges at all single labels come from one framed edge at `⟨m⟩`, and two framed edges at
`⟨1⟩` with a common end are the short sides of a framed object of the level `2`.

## Main results

* `StandardForms.AnySize.Algebras.IsSegalCategories.exists_framedEdge`
* `StandardForms.AnySize.Algebras.IsSegalCategories.exists_framedTriangle`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace StandardForms.AnySize.Algebras

open CobordismGeneral.Algebras

variable {G : SegalGamma ⥤ SimplexCategoryᵒᵖ ⥤ Cat.{u, u}}

/-- Framed edges at all single labels come from a framed edge at `⟨m⟩`. -/
theorem IsSegalCategories.exists_framedEdge (hG : IsSegalCategories G) (m : ℕ)
    {x y : (G.obj m).obj (op ⦋0⦌)}
    (E : ∀ β : Fin m, FramedEdge (G.obj (1 : ℕ))
      (((G.map (SegalGamma.segalMorphism m β)).app (op ⦋0⦌)).toFunctor.obj x)
      (((G.map (SegalGamma.segalMorphism m β)).app (op ⦋0⦌)).toFunctor.obj y)) :
    ∃ F : FramedEdge (G.obj m) x y,
      ∀ β, (F.map (G.map (SegalGamma.segalMorphism m β))).Rel (E β) := by
  have := hG.singletons m (op ⦋1⦌)
  have := hG.singletons m (op ⦋0⦌)
  let π₁ := Functor.pi' fun β : Fin m =>
    ((G.map (SegalGamma.segalMorphism m β)).app (op ⦋1⦌)).toFunctor
  let π₀ := Functor.pi' fun β : Fin m =>
    ((G.map (SegalGamma.segalMorphism m β)).app (op ⦋0⦌)).toFunctor
  let z := π₁.objPreimage fun β => (E β).obj
  let e := fun β => Pi.isoApp (π₁.objObjPreimageIso fun β => (E β).obj) β
  let f : ∀ (i : Fin 2) (β : Fin m),
      (π₀.obj ((vertexPull (G.obj m) 1 i).obj z)) β ≅
        (vertexPull (G.obj (1 : ℕ)) 1 i).obj (E β).obj := fun i β =>
    eqToIso (Functor.congr_obj
      (FramedEdge.app_vertexPull (G.map (SegalGamma.segalMorphism m β)) 1 i) z).symm ≪≫
      (vertexPull (G.obj (1 : ℕ)) 1 i).mapIso (e β)
  let l := π₀.preimageIso (X := (vertexPull (G.obj m) 1 0).obj z) (Y := x)
    (Pi.isoMk fun β => f 0 β ≪≫ (E β).left)
  let r := π₀.preimageIso (X := (vertexPull (G.obj m) 1 1).obj z) (Y := y)
    (Pi.isoMk fun β => f 1 β ≪≫ (E β).right)
  refine ⟨⟨z, l, r⟩, fun β => ⟨e β, ?_, ?_⟩⟩
  · have h : ((G.map (SegalGamma.segalMorphism m β)).app (op ⦋0⦌)).toFunctor.map l.hom =
        (f 0 β ≪≫ (E β).left).hom :=
      congrFun (π₀.map_preimage (X := (vertexPull (G.obj m) 1 0).obj z) (Y := x) _) β
    simp only [FramedEdge.map, Iso.trans_hom, Functor.mapIso_hom]
    rw [h]
    simp [f]
    exact Eq.symm ((eqToHom_trans_assoc _ (Functor.congr_obj
      (FramedEdge.app_vertexPull (G.map (SegalGamma.segalMorphism m β)) 1 0) z).symm _).trans
        (Category.id_comp _))
  · have h : ((G.map (SegalGamma.segalMorphism m β)).app (op ⦋0⦌)).toFunctor.map r.hom =
        (f 1 β ≪≫ (E β).right).hom :=
      congrFun (π₀.map_preimage (X := (vertexPull (G.obj m) 1 1).obj z) (Y := y) _) β
    simp only [FramedEdge.map, Iso.trans_hom, Functor.mapIso_hom]
    rw [h]
    simp [f]
    exact Eq.symm ((eqToHom_trans_assoc _ (Functor.congr_obj
      (FramedEdge.app_vertexPull (G.map (SegalGamma.segalMorphism m β)) 1 1) z).symm _).trans
        (Category.id_comp _))

/-- Two framed edges with a common end are the short sides of a framed object of the level
`2`. -/
theorem IsSegalCategories.exists_framedTriangle (hG : IsSegalCategories G)
    {a b c : (G.obj (1 : ℕ)).obj (op ⦋0⦌)} (E : FramedEdge (G.obj (1 : ℕ)) a b)
    (E' : FramedEdge (G.obj (1 : ℕ)) b c) :
    ∃ (T : (G.obj (1 : ℕ)).obj (op ⦋2⦌)) (t₀ : (vertexPull (G.obj (1 : ℕ)) 2 0).obj T ≅ a)
      (t₁ : (vertexPull (G.obj (1 : ℕ)) 2 1).obj T ≅ b)
      (t₂ : (vertexPull (G.obj (1 : ℕ)) 2 2).obj T ≅ c),
      (FramedEdge.side₀₁ T t₀ t₁).Rel E ∧ (FramedEdge.side₁₂ T t₁ t₂).Rel E' := by
  obtain ⟨T, e₁, e₂, he⟩ := hG.glue_essSurj 1 1 E.obj E'.obj (E.right ≪≫ E'.left.symm)
  have h₁ : headFunctor G (1 : ℕ) 1 1 =
      ((G.obj (1 : ℕ)).map (SimplexCategory.δ (2 : Fin 3)).op).toFunctor :=
    congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => ((G.obj (1 : ℕ)).map θ.op).toFunctor)
      (by ext i; fin_cases i <;> rfl)
  have h₂ : tailFunctor G (1 : ℕ) 1 1 =
      ((G.obj (1 : ℕ)).map (SimplexCategory.δ (0 : Fin 3)).op).toFunctor :=
    congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => ((G.obj (1 : ℕ)).map θ.op).toFunctor)
      (by ext i; fin_cases i <;> rfl)
  let d₁ := eqToIso (Functor.congr_obj h₁ T).symm ≪≫ e₁
  let d₂ := eqToIso (Functor.congr_obj h₂ T).symm ≪≫ e₂
  let ι : ∀ (j : Fin 3) (i : Fin 2),
      (vertexPull (G.obj (1 : ℕ)) 2 ((SimplexCategory.δ j).toOrderHom i)).obj T ≅
        (vertexPull (G.obj (1 : ℕ)) 1 i).obj
          (((G.obj (1 : ℕ)).map (SimplexCategory.δ j).op).toFunctor.obj T) :=
    fun j i => eqToIso (Functor.congr_obj (face_vertexPull j i) T).symm
  let t₁ := ι 2 1 ≪≫ (vertexPull (G.obj (1 : ℕ)) 1 1).mapIso d₁ ≪≫ E.right
  have ht₁ : t₁.hom = (ι 0 0 ≪≫ (vertexPull (G.obj (1 : ℕ)) 1 0).mapIso d₂ ≪≫ E'.left).hom := by
    have e := (conj_eqToHom_iff_heq _ _ (vertex_head_eq_tail 1 1 T) rfl).2 he
    simp only [Iso.trans_hom, Iso.symm_hom, eqToHom_refl, Category.comp_id] at e
    have e' := congrArg (· ≫ E'.left.hom) e
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at e'
    simp [t₁, d₁, d₂, ι, eqToHom_map]
    erw [e']
    simp
    rfl
  refine ⟨T, ι 2 0 ≪≫ (vertexPull (G.obj (1 : ℕ)) 1 0).mapIso d₁ ≪≫ E.left, t₁,
    ι 0 1 ≪≫ (vertexPull (G.obj (1 : ℕ)) 1 1).mapIso d₂ ≪≫ E'.right, ⟨d₁, ?_, ?_⟩, ⟨d₂, ?_, ?_⟩⟩
  · simp [FramedEdge.side₀₁, FramedEdge.face, d₁, ι, eqToHom_map]
    exact Eq.symm ((eqToIso_eqToIso_hom _ _ _).trans (by simp [eqToHom_map]))
  · simp [FramedEdge.side₀₁, FramedEdge.face, t₁, d₁, ι, eqToHom_map]
  · simp [FramedEdge.side₁₂, FramedEdge.face, d₂, ι, eqToHom_map]
    erw [Iso.trans_hom, ht₁]
    simp [d₂, ι, eqToHom_map]
  · simp [FramedEdge.side₁₂, FramedEdge.face, d₂, ι, eqToHom_map]
    exact Eq.symm ((eqToIso_eqToIso_hom _ _ _).trans (by simp [eqToHom_map]))

end StandardForms.AnySize.Algebras
