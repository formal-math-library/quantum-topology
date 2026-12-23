import Canon.TangleGeneral.Values.Proofs.Exchange.Sheet

/-!
# The data of the two members of an exchange

Two sheets over three steps, three rows and one strip of a last time give the members of an
exchange; two more give their middle rows cut in two.  What the exchange principle uses of them is
which parts are admissible and which points of parts are equal or in one component.  The objects
at the four vertices of the first direction are the one above and the one below in turn.  The
first member has its handle over the vertices `0`, `2`, `3` and the row before it cut at `1`; the
second has its handle over `0`, `1`, `3` and the row before it cut at `2`.

## Main definitions

* `TangleGeneral.Values.Sheet.Joins`, `Sheet.Agrees`: parts with points in one component, equal.
* `TangleGeneral.Values.IsFirstMember`, `IsSecondMember`: the two members.
* `TangleGeneral.Values.IsFirstCut`, `IsSecondCut`: their middle rows cut in two.

## Main results

* `TangleGeneral.Values.Sheet.Joins.π₀_mk_eq_faceAt`, `π₀_mk_eq_rowAt`: idle parts.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Exchange

noncomputable section

namespace TangleGeneral.Values

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))}

namespace Sheet

variable {A G E A' G' E' : ℕ} {a b e : ℕ}

/-- The points of two parts over any common objects are in one component. -/
def Joins (S : Sheet W A G E) (S' : Sheet W A' G' E') (f : ⦋a⦌ ⟶ ⦋A⦌) (g : ⦋b⦌ ⟶ ⦋G⦌)
    (k : ⦋e⦌ ⟶ ⦋E⦌) (f' : ⦋a⦌ ⟶ ⦋A'⦌) (g' : ⦋b⦌ ⟶ ⦋G'⦌) (k' : ⦋e⦌ ⟶ ⦋E'⦌) : Prop :=
  ∀ {mk : Fin (a + 1) → Objects W} (h : S.IsPiece f g k)
    (hmk : ∀ i, S.mark (f.toOrderHom i) = mk i) (h' : S'.IsPiece f' g' k')
    (hmk' : ∀ i, S'.mark (f'.toOrderHom i) = mk i),
    SSet.π₀.mk (S.point h hmk) = SSet.π₀.mk (S'.point h' hmk')

/-- The points of two parts over any common objects are equal. -/
def Agrees (S : Sheet W A G E) (S' : Sheet W A' G' E') (f : ⦋a⦌ ⟶ ⦋A⦌) (g : ⦋b⦌ ⟶ ⦋G⦌)
    (k : ⦋e⦌ ⟶ ⦋E⦌) (f' : ⦋a⦌ ⟶ ⦋A'⦌) (g' : ⦋b⦌ ⟶ ⦋G'⦌) (k' : ⦋e⦌ ⟶ ⦋E'⦌) : Prop :=
  ∀ {mk : Fin (a + 1) → Objects W} (h : S.IsPiece f g k)
    (hmk : ∀ i, S.mark (f.toOrderHom i) = mk i) (h' : S'.IsPiece f' g' k')
    (hmk' : ∀ i, S'.mark (f'.toOrderHom i) = mk i),
    S.point h hmk = S'.point h' hmk'

variable {S : Sheet W A G E} {f : ⦋a⦌ ⟶ ⦋A⦌} {mk : Fin (a + 1) → Objects W}

/-- A part joined to one repeating a vertex of the middle direction is idle there. -/
theorem Joins.π₀_mk_eq_faceAt {g : ⦋1⦌ ⟶ ⦋G⦌} {g₀ : ⦋0⦌ ⟶ ⦋G⦌} {k : ⦋e⦌ ⟶ ⦋E⦌}
    (J : S.Joins S f g k f (SimplexCategory.σ (0 : Fin 1) ≫ g₀) k) (h : S.IsPiece f g k)
    (h₀ : S.IsPiece f g₀ k) (hmk : ∀ i, S.mark (f.toOrderHom i) = mk i) :
    SSet.π₀.mk (S.point h hmk) =
      SSet.π₀.mk (faceAt (SimplexCategory.σ (0 : Fin 1)) (S.point h₀ hmk)) :=
  have h' := S.isPiece_of_comp h₀ (𝟙 _) (SimplexCategory.σ (0 : Fin 1)) (𝟙 _) (Category.id_comp _)
    rfl (Category.id_comp _)
  (J h hmk h' hmk).trans (congrArg SSet.π₀.mk (S.faceAt_point h₀ hmk _ h').symm)

/-- A part joined to one repeating a vertex of the last direction is idle there. -/
theorem Joins.π₀_mk_eq_rowAt {g : ⦋b⦌ ⟶ ⦋G⦌} {k : ⦋1⦌ ⟶ ⦋E⦌} {k₀ : ⦋0⦌ ⟶ ⦋E⦌}
    (J : S.Joins S f g k f g (SimplexCategory.σ (0 : Fin 1) ≫ k₀)) (h : S.IsPiece f g k)
    (h₀ : S.IsPiece f g k₀) (hmk : ∀ i, S.mark (f.toOrderHom i) = mk i) :
    SSet.π₀.mk (S.point h hmk) =
      SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) (S.point h₀ hmk)) :=
  have h' := S.isPiece_of_comp h₀ (𝟙 _) (𝟙 _) (SimplexCategory.σ (0 : Fin 1)) (Category.id_comp _)
    (Category.id_comp _) rfl
  (J h hmk h' hmk).trans (congrArg SSet.π₀.mk (S.rowAt_point h₀ hmk _ h').symm)

end Sheet

/-- An edge repeating the vertex `v` of a simplex. -/
abbrev idleEdge (n : ℕ) (v : Fin (n + 1)) : ⦋1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋n⦌ v

/-- The vertex `v` of a simplex. -/
abbrev vertexInto (n : ℕ) (v : Fin (n + 1)) : ⦋0⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.const ⦋0⦌ ⦋n⦌ v

variable (o : Bool → Objects W)

/-- **The first member of an exchange.** -/
structure IsFirstMember (S : Sheet W 3 3 1) : Prop where
  /-- The objects in turn. -/
  mark_eq : ∀ i, S.mark i = ![o true, o false, o true, o false] i
  /-- The three rows between the ends. -/
  whole : S.IsPiece (between (m := 3) 0 3) (𝟙 ⦋3⦌) (𝟙 ⦋1⦌)
  /-- The handle. -/
  handle : S.IsPiece (SimplexCategory.δ (1 : Fin 4)) (between (m := 3) 1 2) (𝟙 ⦋1⦌)
  /-- The columns of the middle row at all vertices. -/
  column : ∀ v : Fin 2,
    S.IsPiece (𝟙 ⦋3⦌) (vertexInto 3 ((between (m := 3) 1 2).toOrderHom v)) (𝟙 ⦋1⦌)
  /-- The middle row at all vertices over the upper end of the last time. -/
  idle : S.IsPiece (𝟙 ⦋3⦌) (between (m := 3) 1 2) (vertexInto 1 1)
  /-- The row after the handle at all vertices. -/
  after : S.IsPiece (𝟙 ⦋3⦌) (between (m := 3) 2 3) (𝟙 ⦋1⦌)
  /-- The row before the handle cut at the first cut. -/
  before : S.IsPiece (SimplexCategory.δ (2 : Fin 4)) (between (m := 3) 0 1) (𝟙 ⦋1⦌)
  /-- The outer rows are idle in the last time. -/
  outer_idle : ∀ i : Fin 3, i ≠ 1 →
    S.Joins S (between (m := 3) 0 3) (between i.castSucc i.succ (Fin.castSucc_le_succ i)) (𝟙 ⦋1⦌)
      (between (m := 3) 0 3) (between i.castSucc i.succ (Fin.castSucc_le_succ i)) (idleEdge 1 0)
  /-- The middle row over the upper end of the last time slides to its upper side. -/
  middle_idle : S.Joins S (𝟙 ⦋3⦌) (between (m := 3) 1 2) (vertexInto 1 1) (𝟙 ⦋3⦌)
    (idleEdge 3 2) (vertexInto 1 1)
  /-- The row after the handle slides to its upper side. -/
  after_idle : S.Joins S (𝟙 ⦋3⦌) (between (m := 3) 2 3) (𝟙 ⦋1⦌) (𝟙 ⦋3⦌) (idleEdge 3 3) (𝟙 ⦋1⦌)
  /-- The first letter of the highest row is that of the lowest between the ends. -/
  first_letter : S.Joins S (between (m := 3) 0 1) (vertexInto 3 3) (vertexInto 1 0)
    (between (m := 3) 0 3) (vertexInto 3 0) (vertexInto 1 0)
  /-- The last letter of the highest row is that of the lowest between the ends. -/
  last_letter : S.Joins S (between (m := 3) 2 3) (vertexInto 3 3) (vertexInto 1 0)
    (between (m := 3) 0 3) (vertexInto 3 0) (vertexInto 1 0)
  /-- The letter before the first cut in the lowest row is that between the ends. -/
  start_letter : S.Joins S (between (m := 3) 0 1) (vertexInto 3 0) (vertexInto 1 0)
    (between (m := 3) 0 3) (vertexInto 3 0) (vertexInto 1 0)
  /-- After the first cut the lowest row is empty. -/
  start_empty : S.Joins S (between (m := 3) 1 3) (vertexInto 3 0) (vertexInto 1 0)
    (idleEdge 3 3) (vertexInto 3 0) (vertexInto 1 0)
  /-- The row before the handle is idle beside the first letter. -/
  before_idle : S.Joins S (between (m := 3) 0 1) (between (m := 3) 0 1) (vertexInto 1 0)
    (between (m := 3) 0 1) (idleEdge 3 0) (vertexInto 1 0)
  /-- The factor beside the handle is idle. -/
  beside_idle : S.Joins S (between (m := 3) 2 3) (between (m := 3) 1 2) (𝟙 ⦋1⦌)
    (between (m := 3) 2 3) (between (m := 3) 1 2) (idleEdge 1 0)

/-- **The second member of an exchange**, its letters compared with those of the first. -/
structure IsSecondMember (S S' : Sheet W 3 3 1) : Prop where
  /-- The objects in turn. -/
  mark_eq : ∀ i, S'.mark i = ![o true, o false, o true, o false] i
  /-- The three rows between the ends. -/
  whole : S'.IsPiece (between (m := 3) 0 3) (𝟙 ⦋3⦌) (𝟙 ⦋1⦌)
  /-- The handle. -/
  handle : S'.IsPiece (SimplexCategory.δ (2 : Fin 4)) (between (m := 3) 1 2) (𝟙 ⦋1⦌)
  /-- The columns of the middle row at all vertices. -/
  column : ∀ v : Fin 2, S'.IsPiece
    (𝟙 ⦋3⦌) (vertexInto 3 ((between (m := 3) 1 2).toOrderHom v)) (𝟙 ⦋1⦌)
  /-- The middle row at all vertices over the lower end of the last time. -/
  idle : S'.IsPiece (𝟙 ⦋3⦌) (between (m := 3) 1 2) (vertexInto 1 0)
  /-- The row after the handle at all vertices. -/
  after : S'.IsPiece (𝟙 ⦋3⦌) (between (m := 3) 2 3) (𝟙 ⦋1⦌)
  /-- The row before the handle cut at the second cut. -/
  before : S'.IsPiece (SimplexCategory.δ (1 : Fin 4)) (between (m := 3) 0 1) (𝟙 ⦋1⦌)
  /-- The outer rows are idle in the last time. -/
  outer_idle : ∀ i : Fin 3, i ≠ 1 →
    S'.Joins S' (between (m := 3) 0 3) (between i.castSucc i.succ (Fin.castSucc_le_succ i))
      (𝟙 ⦋1⦌) (between (m := 3) 0 3) (between i.castSucc i.succ (Fin.castSucc_le_succ i))
      (idleEdge 1 0)
  /-- The middle row over the lower end of the last time slides to its upper side. -/
  middle_idle : S'.Joins S' (𝟙 ⦋3⦌) (between (m := 3) 1 2) (vertexInto 1 0) (𝟙 ⦋3⦌)
    (idleEdge 3 2) (vertexInto 1 0)
  /-- The row after the handle slides to its lower side. -/
  after_idle : S'.Joins S' (𝟙 ⦋3⦌) (between (m := 3) 2 3) (𝟙 ⦋1⦌) (𝟙 ⦋3⦌) (idleEdge 3 2) (𝟙 ⦋1⦌)
  /-- The first letter of the highest row is that of the first member. -/
  first_letter : S'.Joins S (between (m := 3) 0 1) (vertexInto 3 3) (vertexInto 1 0)
    (between (m := 3) 0 3) (vertexInto 3 0) (vertexInto 1 0)
  /-- The middle letter of the highest row is that of the first member. -/
  middle_letter : S'.Joins S (between (m := 3) 1 2) (vertexInto 3 3) (vertexInto 1 0)
    (between (m := 3) 1 2) (vertexInto 3 3) (vertexInto 1 0)
  /-- The last letter of the highest row is that of the first member. -/
  last_letter : S'.Joins S (between (m := 3) 2 3) (vertexInto 3 3) (vertexInto 1 0)
    (between (m := 3) 0 3) (vertexInto 3 0) (vertexInto 1 0)
  /-- The letter after the second cut in the lowest row is that of the first member. -/
  start_letter : S'.Joins S (between (m := 3) 2 3) (vertexInto 3 0) (vertexInto 1 0)
    (between (m := 3) 0 3) (vertexInto 3 0) (vertexInto 1 0)
  /-- Before the second cut the lowest row is empty. -/
  start_empty : S'.Joins S' (between (m := 3) 0 2) (vertexInto 3 0) (vertexInto 1 0)
    (idleEdge 3 0) (vertexInto 3 0) (vertexInto 1 0)
  /-- The row before the handle is idle beside the last letter. -/
  before_idle : S'.Joins S' (between (m := 3) 2 3) (between (m := 3) 0 1) (vertexInto 1 0)
    (between (m := 3) 2 3) (idleEdge 3 0) (vertexInto 1 0)
  /-- The factor beside the handle is idle. -/
  beside_idle : S'.Joins S' (between (m := 3) 0 1) (between (m := 3) 1 2) (𝟙 ⦋1⦌)
    (between (m := 3) 0 1) (between (m := 3) 1 2) (idleEdge 1 0)

/-- **The middle row of the first member cut in two**: in `C` the vertices `1` and `3` of the
rows are the sides of that row. -/
structure IsFirstCut (S C : Sheet W 3 3 1) : Prop where
  /-- The objects are those of the member. -/
  mark_eq : C.mark = S.mark
  /-- The triangle on the source of the handle. -/
  triangle : C.IsPiece (SimplexCategory.δ (1 : Fin 4))
    (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide)) (vertexInto 1 0)
  /-- The triangle of the curves. -/
  curve : C.IsPiece (between (m := 3) 0 3)
    (SimplexCategory.mkOfLeComp (n := 3) 0 1 2 (by decide) (by decide)) (vertexInto 1 0)
  /-- The long side of the triangle is the source of the handle. -/
  long_eq : C.Agrees S (SimplexCategory.δ (1 : Fin 4)) (between (m := 3) 1 3) (vertexInto 1 0)
    (SimplexCategory.δ (1 : Fin 4)) (between (m := 3) 1 2) (vertexInto 1 0)
  /-- The first side of the curves is the source of the row before the handle. -/
  first_eq : C.Agrees S (between (m := 3) 0 3) (between (m := 3) 0 1) (vertexInto 1 0)
    (between (m := 3) 0 3) (between (m := 3) 0 1) (vertexInto 1 0)
  /-- Left of the middle cut the new vertex is empty. -/
  middle_empty : C.Joins C (between (m := 3) 0 2) (vertexInto 3 2) (vertexInto 1 0)
    (idleEdge 3 0) (vertexInto 3 2) (vertexInto 1 0)
  /-- Right of the middle cut the new vertex is the letter. -/
  middle_letter : C.Joins S (between (m := 3) 2 3) (vertexInto 3 2) (vertexInto 1 0)
    (between (m := 3) 0 3) (vertexInto 3 0) (vertexInto 1 0)
  /-- The lower part of the row is idle beside the middle cut. -/
  triangle_idle : C.Joins C (between (m := 3) 2 3) (between (m := 3) 1 2) (vertexInto 1 0)
    (between (m := 3) 2 3) (idleEdge 3 1) (vertexInto 1 0)
  /-- The long side of the curves is idle. -/
  curve_idle : C.Joins C (between (m := 3) 0 3) (between (m := 3) 0 2) (vertexInto 1 0)
    (between (m := 3) 0 3) (idleEdge 3 0) (vertexInto 1 0)

/-- **The middle row of the second member cut in two**, its new vertex compared with the letters
of the first member. -/
structure IsSecondCut (S S' C' : Sheet W 3 3 1) : Prop where
  /-- The objects are those of the member. -/
  mark_eq : C'.mark = S'.mark
  /-- The triangle on the target of the handle. -/
  triangle : C'.IsPiece (SimplexCategory.δ (2 : Fin 4))
    (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide)) (vertexInto 1 1)
  /-- The triangle of the curves. -/
  curve : C'.IsPiece (between (m := 3) 0 3)
    (SimplexCategory.mkOfLeComp (n := 3) 0 1 2 (by decide) (by decide)) (vertexInto 1 1)
  /-- The long side of the triangle is the target of the handle. -/
  long_eq : C'.Agrees S' (SimplexCategory.δ (2 : Fin 4)) (between (m := 3) 1 3) (vertexInto 1 1)
    (SimplexCategory.δ (2 : Fin 4)) (between (m := 3) 1 2) (vertexInto 1 1)
  /-- The first side of the curves is the target of the row before the handle. -/
  first_eq : C'.Agrees S' (between (m := 3) 0 3) (between (m := 3) 0 1) (vertexInto 1 1)
    (between (m := 3) 0 3) (between (m := 3) 0 1) (vertexInto 1 1)
  /-- Left of the first cut the new vertex is the letter. -/
  middle_letter : C'.Joins S (between (m := 3) 0 1) (vertexInto 3 2) (vertexInto 1 1)
    (between (m := 3) 0 3) (vertexInto 3 0) (vertexInto 1 0)
  /-- Right of the first cut the new vertex is empty. -/
  middle_empty : C'.Joins C' (between (m := 3) 1 3) (vertexInto 3 2) (vertexInto 1 1)
    (idleEdge 3 3) (vertexInto 3 2) (vertexInto 1 1)
  /-- The lower part of the row is idle beside the first cut. -/
  triangle_idle : C'.Joins C' (between (m := 3) 0 1) (between (m := 3) 1 2) (vertexInto 1 1)
    (between (m := 3) 0 1) (idleEdge 3 1) (vertexInto 1 1)
  /-- The long side of the curves is idle. -/
  curve_idle : C'.Joins C' (between (m := 3) 0 3) (between (m := 3) 0 2) (vertexInto 1 1)
    (between (m := 3) 0 3) (idleEdge 3 0) (vertexInto 1 1)

end TangleGeneral.Values
