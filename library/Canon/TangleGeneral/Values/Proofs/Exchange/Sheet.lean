import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.Coherent
import Canon.TangleGeneral.Values.Proofs.Exchange.Split
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ConstantPins

/-!
# Sheets of values and their points of fibres

A sheet in a trisimplicial space over numbers of steps `A`, `G`, `E` gives values at some parts of
the grid of these steps, natural in the parts, and at every part over one vertex of the first
direction a path from its value to the degenerate point on the object of the vertex, natural in
the other two directions.  So every part gives a point of the fibre over the objects of its
vertices, and faces of these points are the points of smaller parts.

## Main definitions

* `TangleGeneral.Values.Sheet`: the sheets.
* `TangleGeneral.Values.Sheet.point`: the points.

## Main results

* `TangleGeneral.Values.Sheet.imageAt_point`, `faceAt_point`, `rowAt_point`: faces.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Exchange

noncomputable section

namespace TangleGeneral.Values

/-- **A sheet**: values at parts of a grid with paths at the vertices of the first direction to
objects. -/
structure Sheet (W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0})))
    (A G E : ℕ) where
  /-- The admissible parts. -/
  IsPiece {a b e : ℕ} : (⦋a⦌ ⟶ ⦋A⦌) → (⦋b⦌ ⟶ ⦋G⦌) → (⦋e⦌ ⟶ ⦋E⦌) → Prop
  /-- Parts of admissible parts are admissible. -/
  isPiece_comp {a a' b b' e e' : ℕ} {f : ⦋a⦌ ⟶ ⦋A⦌} {g : ⦋b⦌ ⟶ ⦋G⦌} {k : ⦋e⦌ ⟶ ⦋E⦌}
    (h : IsPiece f g k) (f' : ⦋a'⦌ ⟶ ⦋a⦌) (g' : ⦋b'⦌ ⟶ ⦋b⦌) (k' : ⦋e'⦌ ⟶ ⦋e⦌) :
    IsPiece (f' ≫ f) (g' ≫ g) (k' ≫ k)
  /-- The objects at the vertices of the first direction. -/
  mark : Fin (A + 1) → Objects W
  /-- The values. -/
  value {a b e : ℕ} {f : ⦋a⦌ ⟶ ⦋A⦌} {g : ⦋b⦌ ⟶ ⦋G⦌} {k : ⦋e⦌ ⟶ ⦋E⦌} :
    IsPiece f g k → (Δ[0] ⟶ ((W.obj (op ⦋a⦌)).obj (op ⦋b⦌)).obj (op ⦋e⦌))
  /-- Values commute with the first direction. -/
  value_fst {a a' b e : ℕ} {f : ⦋a⦌ ⟶ ⦋A⦌} {g : ⦋b⦌ ⟶ ⦋G⦌} {k : ⦋e⦌ ⟶ ⦋E⦌}
    (h : IsPiece f g k) (f' : ⦋a'⦌ ⟶ ⦋a⦌) (h' : IsPiece (f' ≫ f) g k) :
    value h ≫ ((W.map f'.op).app (op ⦋b⦌)).app (op ⦋e⦌) = value h'
  /-- Values commute with the middle direction. -/
  value_snd {a b b' e : ℕ} {f : ⦋a⦌ ⟶ ⦋A⦌} {g : ⦋b⦌ ⟶ ⦋G⦌} {k : ⦋e⦌ ⟶ ⦋E⦌}
    (h : IsPiece f g k) (g' : ⦋b'⦌ ⟶ ⦋b⦌) (h' : IsPiece f (g' ≫ g) k) :
    value h ≫ ((W.obj (op ⦋a⦌)).map g'.op).app (op ⦋e⦌) = value h'
  /-- Values commute with the last direction. -/
  value_last {a b e e' : ℕ} {f : ⦋a⦌ ⟶ ⦋A⦌} {g : ⦋b⦌ ⟶ ⦋G⦌} {k : ⦋e⦌ ⟶ ⦋E⦌}
    (h : IsPiece f g k) (k' : ⦋e'⦌ ⟶ ⦋e⦌) (h' : IsPiece f g (k' ≫ k)) :
    value h ≫ ((W.obj (op ⦋a⦌)).obj (op ⦋b⦌)).map k'.op = value h'
  /-- The paths at the parts over one vertex. -/
  path {b e : ℕ} {v : ⦋0⦌ ⟶ ⦋A⦌} {g : ⦋b⦌ ⟶ ⦋G⦌} {k : ⦋e⦌ ⟶ ⦋E⦌} :
    IsPiece v g k → (Δ[1] ⟶ ((W _⦋0⦌).obj (op ⦋b⦌)).obj (op ⦋e⦌))
  /-- They start at the values. -/
  path_start {b e : ℕ} {v : ⦋0⦌ ⟶ ⦋A⦌} {g : ⦋b⦌ ⟶ ⦋G⦌} {k : ⦋e⦌ ⟶ ⦋E⦌} (h : IsPiece v g k) :
    intervalVertex 0 ≫ path h = value h
  /-- They end at the objects. -/
  path_finish {b e : ℕ} {v : ⦋0⦌ ⟶ ⦋A⦌} {g : ⦋b⦌ ⟶ ⦋G⦌} {k : ⦋e⦌ ⟶ ⦋E⦌} (h : IsPiece v g k) :
    intervalVertex 1 ≫ path h = objectValue (mark (v.toOrderHom 0)) (op ⦋b⦌) (op ⦋e⦌)
  /-- Paths commute with the middle direction. -/
  path_snd {b b' e : ℕ} {v : ⦋0⦌ ⟶ ⦋A⦌} {g : ⦋b⦌ ⟶ ⦋G⦌} {k : ⦋e⦌ ⟶ ⦋E⦌} (h : IsPiece v g k)
    (g' : ⦋b'⦌ ⟶ ⦋b⦌) (h' : IsPiece v (g' ≫ g) k) :
    path h ≫ ((W _⦋0⦌).map g'.op).app (op ⦋e⦌) = path h'
  /-- Paths commute with the last direction. -/
  path_last {b e e' : ℕ} {v : ⦋0⦌ ⟶ ⦋A⦌} {g : ⦋b⦌ ⟶ ⦋G⦌} {k : ⦋e⦌ ⟶ ⦋E⦌} (h : IsPiece v g k)
    (k' : ⦋e'⦌ ⟶ ⦋e⦌) (h' : IsPiece v g (k' ≫ k)) :
    path h ≫ ((W _⦋0⦌).obj (op ⦋b⦌)).map k'.op = path h'

namespace Sheet

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))} {A G E : ℕ}
  (S : Sheet W A G E) {a a' b b' e e' : ℕ} {f : ⦋a⦌ ⟶ ⦋A⦌} {g : ⦋b⦌ ⟶ ⦋G⦌} {k : ⦋e⦌ ⟶ ⦋E⦌}

/-- A part given by compositions with an admissible one is admissible. -/
theorem isPiece_of_comp (h : S.IsPiece f g k) (f' : ⦋a'⦌ ⟶ ⦋a⦌) (g' : ⦋b'⦌ ⟶ ⦋b⦌)
    (k' : ⦋e'⦌ ⟶ ⦋e⦌) {f₁ : ⦋a'⦌ ⟶ ⦋A⦌} {g₁ : ⦋b'⦌ ⟶ ⦋G⦌} {k₁ : ⦋e'⦌ ⟶ ⦋E⦌}
    (ef : f' ≫ f = f₁) (eg : g' ≫ g = g₁) (ek : k' ≫ k = k₁) : S.IsPiece f₁ g₁ k₁ :=
  ef ▸ eg ▸ ek ▸ S.isPiece_comp h f' g' k'

/-- The part over a vertex of an admissible part. -/
theorem isPiece_vertex (h : S.IsPiece f g k) (i : Fin (a + 1)) :
    S.IsPiece (SimplexCategory.const ⦋0⦌ ⦋a⦌ i ≫ f) g k :=
  S.isPiece_of_comp h _ (𝟙 _) (𝟙 _) rfl (Category.id_comp _) (Category.id_comp _)

/-- Paths over equal vertices are equal. -/
theorem path_congr {v v' : ⦋0⦌ ⟶ ⦋A⦌} (e₀ : v = v') (h : S.IsPiece v g k)
    (h' : S.IsPiece v' g k) : S.path h = S.path h' := by
  subst e₀
  rfl

variable {mk : Fin (a + 1) → Objects W}

/-- The paths at the vertices of an admissible part. -/
def paths (h : S.IsPiece f g k) (hmk : ∀ i, S.mark (f.toOrderHom i) = mk i) :
    VertexPaths (⟨a, mk⟩ : ChainShape (Objects W)) (S.value h) where
  path i := S.path (S.isPiece_vertex h i)
  start _ := (S.path_start _).trans (S.value_fst h _ _).symm
  finish i := (S.path_finish _).trans (congrArg (objectValue · _ _) (hmk i))

/-- **The point of the fibre of an admissible part.** -/
def point (h : S.IsPiece f g k) (hmk : ∀ i, S.mark (f.toOrderHom i) = mk i) :
    ((((chainFibre W).obj ⟨a, mk⟩) _⦋b⦌) _⦋e⦌) _⦋0⦌ :=
  SSet.yonedaEquiv (S.paths h hmk).point

/-- Points of equal parts are equal. -/
theorem point_congr {f₁ : ⦋a⦌ ⟶ ⦋A⦌} {g₁ : ⦋b⦌ ⟶ ⦋G⦌} {k₁ : ⦋e⦌ ⟶ ⦋E⦌} (h : S.IsPiece f g k)
    (hmk : ∀ i, S.mark (f.toOrderHom i) = mk i) (h₁ : S.IsPiece f₁ g₁ k₁) (ef : f = f₁)
    (eg : g = g₁) (ek : k = k₁) (hmk₁ : ∀ i, S.mark (f₁.toOrderHom i) = mk i) :
    S.point h hmk = S.point h₁ hmk₁ := by
  subst ef eg ek
  rfl

/-- Forgetting the paths gives the value. -/
theorem chainForget_point (h : S.IsPiece f g k) (hmk : ∀ i, S.mark (f.toOrderHom i) = mk i) :
    (((chainForget (⟨a, mk⟩ : ChainShape (Objects W))).app (op ⦋b⦌)).app (op ⦋e⦌)).app (op ⦋0⦌)
        (S.point h hmk) = SSet.yonedaEquiv (S.value h) :=
  (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (S.paths h hmk).point_fst)

/-- **Faces in the first direction** are points of parts. -/
theorem imageAt_point (h : S.IsPiece f g k) (hmk : ∀ i, S.mark (f.toOrderHom i) = mk i)
    {mk' : Fin (a' + 1) → Objects W}
    (θ : (⟨a, mk⟩ : ChainShape (Objects W)) ⟶ ⟨a', mk'⟩)
    (h' : S.IsPiece (ChainShape.Hom.index θ ≫ f) g k)
    (hmk' : ∀ i, S.mark ((ChainShape.Hom.index θ ≫ f).toOrderHom i) = mk' i) :
    imageAt ((chainFibre W).map θ) (S.point h hmk) = S.point h' hmk' := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  refine ((S.paths h hmk).map_point θ (S.value_fst h _ h')).trans (congrArg VertexPaths.point ?_)
  exact VertexPaths.ext (funext fun i ↦
    S.path_congr (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))) _ _)

/-- **Faces in the middle direction** are points of parts. -/
theorem faceAt_point (h : S.IsPiece f g k) (hmk : ∀ i, S.mark (f.toOrderHom i) = mk i)
    (θ : ⦋b'⦌ ⟶ ⦋b⦌) (h' : S.IsPiece f (θ ≫ g) k) :
    faceAt θ (S.point h hmk) = S.point h' hmk := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  refine ((S.paths h hmk).level_point θ.op (S.value_snd h θ h')).trans
    (congrArg VertexPaths.point ?_)
  exact VertexPaths.ext (funext fun i ↦ S.path_snd _ θ _)

/-- **Faces in the last direction** are points of parts. -/
theorem rowAt_point (h : S.IsPiece f g k) (hmk : ∀ i, S.mark (f.toOrderHom i) = mk i)
    (θ : ⦋e'⦌ ⟶ ⦋e⦌) (h' : S.IsPiece f g (θ ≫ k)) :
    rowAt θ (S.point h hmk) = S.point h' hmk := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  refine ((S.paths h hmk).last_point θ.op (S.value_last h θ h')).trans
    (congrArg VertexPaths.point ?_)
  exact VertexPaths.ext (funext fun i ↦ S.path_last _ θ _)

/-- A face in the first direction, as the point of a given part. -/
theorem imageAt_point_eq (h : S.IsPiece f g k) (hmk : ∀ i, S.mark (f.toOrderHom i) = mk i)
    {mk' : Fin (a' + 1) → Objects W}
    (θ : (⟨a, mk⟩ : ChainShape (Objects W)) ⟶ ⟨a', mk'⟩) {f₁ : ⦋a'⦌ ⟶ ⦋A⦌}
    (e : ChainShape.Hom.index θ ≫ f = f₁) (h₁ : S.IsPiece f₁ g k)
    (hmk₁ : ∀ i, S.mark (f₁.toOrderHom i) = mk' i) :
    imageAt ((chainFibre W).map θ) (S.point h hmk) = S.point h₁ hmk₁ := by
  subst e
  exact S.imageAt_point h hmk θ h₁ hmk₁

/-- A face in the middle direction, as the point of a given part. -/
theorem faceAt_point_eq (h : S.IsPiece f g k) (hmk : ∀ i, S.mark (f.toOrderHom i) = mk i)
    (θ : ⦋b'⦌ ⟶ ⦋b⦌) {g₁ : ⦋b'⦌ ⟶ ⦋G⦌} (e : θ ≫ g = g₁) (h₁ : S.IsPiece f g₁ k) :
    faceAt θ (S.point h hmk) = S.point h₁ hmk := by
  subst e
  exact S.faceAt_point h hmk θ h₁

/-- A face in the last direction, as the point of a given part. -/
theorem rowAt_point_eq (h : S.IsPiece f g k) (hmk : ∀ i, S.mark (f.toOrderHom i) = mk i)
    (θ : ⦋e'⦌ ⟶ ⦋e⦌) {k₁ : ⦋e'⦌ ⟶ ⦋E⦌} (eq : θ ≫ k = k₁) (h₁ : S.IsPiece f g k₁) :
    rowAt θ (S.point h hmk) = S.point h₁ hmk := by
  subst eq
  exact S.rowAt_point h hmk θ h₁

end Sheet

end TangleGeneral.Values
