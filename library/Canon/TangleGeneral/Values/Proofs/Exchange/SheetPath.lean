import Canon.TangleGeneral.Values.Proofs.Exchange.Sheet

/-!
# Edges between points of two sheets

A path between the values of parts of two sheets, filled at the vertices, gives an edge between
their points; when two such paths, one over a map of sequences and one under an operator of the
middle direction, are the same over their common part, so are the two edges.

## Main results

* `TangleGeneral.Values.Sheet.exists_edges_of_squares`: edges with a common face.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Exchange

noncomputable section

namespace TangleGeneral.Values

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))} {A G E A' G' E' : ℕ}
  (S : Sheet W A G E) (S' : Sheet W A' G' E')

/-- **Edges with a common face.** Paths between the values of two parts of two sheets, and between
those of two others, filled at the vertices and equal over the face along a map of sequences of
the second and a face of the middle direction of the first, give edges with that common face. -/
theorem Sheet.exists_edges_of_squares {a b e a₃ b₃ : ℕ} {f : ⦋a⦌ ⟶ ⦋A⦌} {g : ⦋b⦌ ⟶ ⦋G⦌}
    {k : ⦋e⦌ ⟶ ⦋E⦌} {f' : ⦋a⦌ ⟶ ⦋A'⦌} {g' : ⦋b⦌ ⟶ ⦋G'⦌} {k' : ⦋e⦌ ⟶ ⦋E'⦌}
    {mk : Fin (a + 1) → Objects W} (h : S.IsPiece f g k)
    (hmk : ∀ i, S.mark (f.toOrderHom i) = mk i) (h' : S'.IsPiece f' g' k')
    (hmk' : ∀ i, S'.mark (f'.toOrderHom i) = mk i)
    {f₃ : ⦋a₃⦌ ⟶ ⦋A⦌} {g₃ : ⦋b₃⦌ ⟶ ⦋G⦌} {f₃' : ⦋a₃⦌ ⟶ ⦋A'⦌} {g₃' : ⦋b₃⦌ ⟶ ⦋G'⦌}
    {mk₃ : Fin (a₃ + 1) → Objects W} (h₃ : S.IsPiece f₃ g₃ k)
    (hmk₃ : ∀ i, S.mark (f₃.toOrderHom i) = mk₃ i) (h₃' : S'.IsPiece f₃' g₃' k')
    (hmk₃' : ∀ i, S'.mark (f₃'.toOrderHom i) = mk₃ i)
    (θ : (⟨a₃, mk₃⟩ : ChainShape (Objects W)) ⟶ ⟨a, mk⟩) (β : ⦋b₃⦌ ⟶ ⦋b⦌)
    {Γ : Δ[1] ⟶ ((W.obj (op ⦋a⦌)).obj (op ⦋b⦌)).obj (op ⦋e⦌)}
    (Q : VertexSquares (⟨a, mk⟩ : ChainShape (Objects W)) Γ)
    (h₀ : intervalVertex 0 ≫ Γ = S.value h) (h₁ : intervalVertex 1 ≫ Γ = S'.value h')
    (hQ : ∀ i l, intervalVertex l ≫ Q.square i =
      pathSpace.ofHom (![S.path (S.isPiece_vertex h i), S'.path (S'.isPiece_vertex h' i)] l))
    {Γ₃ : Δ[1] ⟶ ((W.obj (op ⦋a₃⦌)).obj (op ⦋b₃⦌)).obj (op ⦋e⦌)}
    (Q₃ : VertexSquares (⟨a₃, mk₃⟩ : ChainShape (Objects W)) Γ₃)
    (h₃₀ : intervalVertex 0 ≫ Γ₃ = S.value h₃) (h₃₁ : intervalVertex 1 ≫ Γ₃ = S'.value h₃')
    (hQ₃ : ∀ i l, intervalVertex l ≫ Q₃.square i =
      pathSpace.ofHom (![S.path (S.isPiece_vertex h₃ i), S'.path (S'.isPiece_vertex h₃' i)] l))
    (hΓ : Γ₃ ≫ ((W.map (ChainShape.Hom.index θ).op).app (op ⦋b₃⦌)).app (op ⦋e⦌) =
      Γ ≫ ((W.obj (op ⦋a⦌)).map β.op).app (op ⦋e⦌))
    (hsq : ∀ u, Q₃.square ((ChainShape.Hom.index θ).toOrderHom u) =
      Q.square u ≫ (ihom Δ[1]).map (((W _⦋0⦌).map β.op).app (op ⦋e⦌))) :
    ∃ (E₁ : SSet.Edge (S.point h hmk) (S'.point h' hmk'))
      (E₃ : SSet.Edge (S.point h₃ hmk₃) (S'.point h₃' hmk₃')),
      imageAt ((chainFibre W).map θ) E₃.edge = faceAt β E₁.edge := by
  refine ⟨Q.edge (S.paths h hmk) (S'.paths h' hmk') h₀ h₁ hQ,
    Q₃.edge (S.paths h₃ hmk₃) (S'.paths h₃' hmk₃') h₃₀ h₃₁ hQ₃, ?_⟩
  -- the squares over the common face
  let R : VertexSquares (⟨a, mk⟩ : ChainShape (Objects W))
      (Γ ≫ ((W.obj (op ⦋a⦌)).map β.op).app (op ⦋e⦌)) :=
    { square := fun v ↦ Q.square v ≫ (ihom Δ[1]).map (((W _⦋0⦌).map β.op).app (op ⦋e⦌))
      square_fst := fun v ↦ by
        rw [Category.assoc, pathSpace.map_ev, ← Category.assoc, Q.square_fst, Category.assoc,
          Category.assoc]
        exact congrArg (Γ ≫ ·) (congrArg (fun t ↦ t.app (op ⦋e⦌))
          ((W.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ v).op).naturality β.op)).symm
      square_snd := fun v ↦ by
        rw [Category.assoc, pathSpace.map_ev, ← Category.assoc, Q.square_snd, Category.assoc]
        exact congrArg (SSet.stdSimplex.isTerminalObj₀.from _ ≫ ·)
          ((congrArg (fun t ↦ t.app (op ⦋e⦌)) ((pointRows (mk v)).naturality β.op)).symm.trans
            (Category.id_comp _)) }
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _))
  exact congrArg SSet.yonedaEquiv ((Q₃.path_map θ R hΓ hsq).trans
    (Q.path_level β.op R rfl fun _ ↦ rfl).symm)

end TangleGeneral.Values
