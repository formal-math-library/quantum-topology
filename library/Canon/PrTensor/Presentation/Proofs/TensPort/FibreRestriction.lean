import Canon.PrTensor.Presentation.Proofs.TensPort.FibreClasses

/-!
# Restriction of components of homotopy fibres

Restriction along operators is functorial and commutes with maps of simplicial spaces; the
homotopy fibre over a single object is connected.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace BraidedDualizability.BrTensModel.Universe

open Canon

namespace SimplicialSpace

open Canon.SimplicialSpace

namespace vertexFibre



variable {X Y : SimplicialSpace} {a b c : SimplexCategory}
  {x : Fin (a.len + 1) → (X _⦋0⦌) _⦋0⦌} {y : Fin (b.len + 1) → (X _⦋0⦌) _⦋0⦌}
  {z : Fin (c.len + 1) → (X _⦋0⦌) _⦋0⦌}

theorem reindex_reindex (θ : b ⟶ c) (θ' : a ⟶ b) (h : ∀ i, y i = z (θ.toOrderHom i))
    (h' : ∀ i, x i = y (θ'.toOrderHom i)) (w : ∀ i, x i = z ((θ' ≫ θ).toOrderHom i)) :
    reindex θ h ≫ reindex θ' h' = reindex (θ' ≫ θ) w := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun s ↦ VertexFibreSimplex.ext ?_ ?_
  · exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (X.map_comp θ.op θ'.op) l) s.simplex).symm
  · rfl

theorem restrict_restrict (θ : b ⟶ c) (θ' : a ⟶ b) {θ'' : a ⟶ c}
    (h : ∀ i, y i = z (θ.toOrderHom i)) (h' : ∀ i, x i = y (θ'.toOrderHom i))
    (e : θ' ≫ θ = θ'') (d : SSet.π₀ ((vertexFibre X) z)) :
    SSet.mapπ₀ (reindex θ' h') (SSet.mapπ₀ (reindex θ h) d) =
      SSet.mapπ₀ (reindex θ'' fun i ↦ (h' i).trans
        ((h _).trans (by rw [← e]; rfl))) d := by
  subst e
  rw [← SSet.mapπ₀_comp_apply, reindex_reindex θ θ' h h']

theorem restrict_congr {θ θ' : a ⟶ b} (e : θ = θ') (h : ∀ i, x i = y (θ.toOrderHom i))
    (h' : ∀ i, x i = y (θ'.toOrderHom i)) (d : SSet.π₀ ((vertexFibre X) y)) :
    SSet.mapπ₀ (reindex θ h) d = SSet.mapπ₀ (reindex θ' h') d := by
  subst e; rfl

theorem restrict_id (h : ∀ i, x i = x ((𝟙 a : a ⟶ a).toOrderHom i))
    (d : SSet.π₀ ((vertexFibre X) x)) : SSet.mapπ₀ (reindex (𝟙 a) h) d = d := by
  have : reindex (𝟙 a) h = 𝟙 ((vertexFibre X) x) := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun s ↦ VertexFibreSimplex.ext ?_ ?_
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id (op a)) l) s.simplex
    · rfl
  rw [this, SSet.mapπ₀_id_apply]

theorem reindex_map (F : X ⟶ Y) (θ : a ⟶ b) (h : ∀ i, x i = y (θ.toOrderHom i))
    {x' : Fin (a.len + 1) → (Y _⦋0⦌) _⦋0⦌} {y' : Fin (b.len + 1) → (Y _⦋0⦌) _⦋0⦌}
    (hx : ∀ i, x' i = (F.app (op ⦋0⦌)).app _ (x i))
    (hy : ∀ i, y' i = (F.app (op ⦋0⦌)).app _ (y i)) :
    reindex θ h ≫ map F hx =
      map F hy ≫ reindex θ (fun i ↦ (hx i).trans ((congrArg _ (h i)).trans (hy _).symm)) := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun s ↦ VertexFibreSimplex.ext ?_ ?_
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality θ.op) l) s.simplex
  · rfl

theorem map_id_eq (h : ∀ i, x i = ((𝟙 X : X ⟶ X).app (op ⦋0⦌)).app _ (x i)) :
    map (𝟙 X) h = 𝟙 ((vertexFibre X) x) := rfl

theorem map_comp_eq {Z : SimplicialSpace} (F : X ⟶ Y) (G : Y ⟶ Z)
    {x' : Fin (a.len + 1) → (Y _⦋0⦌) _⦋0⦌} {x'' : Fin (a.len + 1) → (Z _⦋0⦌) _⦋0⦌}
    (h : ∀ i, x' i = (F.app (op ⦋0⦌)).app _ (x i))
    (h' : ∀ i, x'' i = (G.app (op ⦋0⦌)).app _ (x' i))
    (w : ∀ i, x'' i = ((F ≫ G).app (op ⦋0⦌)).app _ (x i)) :
    map (F ≫ G) w = map F h ≫ map G h' := rfl

end vertexFibre

variable {X : SimplicialSpace} [∀ a, SSet.KanComplex (X.obj a)]

open PathGroupoid VertexFibreSimplex in
/-- The homotopy fibre over a single object is connected. -/
theorem vertexFibre.subsingleton_π₀ (x : Fin 1 → (X _⦋0⦌) _⦋0⦌) :
    Subsingleton (SSet.π₀ ((vertexFibre X (a := ⦋0⦌)) x)) := by
  refine ⟨fun c c' ↦ ?_⟩
  obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective c'
  have hid : ∀ σ : (X _⦋0⦌) _⦋0⦌, ((vertexMap X) ⦋0⦌ (0 : Fin 1)).app _ σ = σ := fun σ ↦ by
    rw [show (vertexMap X) ⦋0⦌ (0 : Fin 1) = 𝟙 (X _⦋0⦌) from
      (congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ X.map f.op)
        (Subsingleton.elim _ _)).trans (X.map_id _)]
    rfl
  let a := (VertexFibreSimplex.edge s (0 : Fin 1)).ofEq (y₁ := s.simplex) rfl (hid _)
  let b := (VertexFibreSimplex.edge t (0 : Fin 1)).ofEq (y₁ := t.simplex) rfl (hid _)
  obtain ⟨e, he⟩ := cls_surjective (inv (cls a) ≫ cls b)
  refine π₀_mk_eq_of_related ⟨e, fun i ↦ ?_⟩
  obtain rfl : i = (0 : Fin 1) := Fin.ext (Nat.lt_one_iff.1 i.isLt)
  have h : cls a ≫ cls e = cls b := by rw [he, IsIso.hom_inv_id_assoc]
  refine triangle_congr h rfl ?_ rfl
  rw [SSet.Edge.map_edge, show (vertexMap X) ⦋0⦌ (0 : Fin 1) = 𝟙 (X _⦋0⦌) from
    (congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ X.map f.op)
      (Subsingleton.elim _ _)).trans (X.map_id _)]
  rfl

end SimplicialSpace

end BraidedDualizability.BrTensModel.Universe
