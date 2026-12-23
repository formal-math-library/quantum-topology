import Canon.TangleGeneral.Higher.Proofs.Birth.ScaleMargins
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.FarWalls

/-!
# A natural number beyond which walls are far

Let the simplices of a simplicial set have paths of straight members and windows of the two last
directions, pulled back along maps of vertices.  Being far enough is then natural, open and closed
upwards, so these numbers are margins and can be chosen smoothly for all simplices at once.

## Main definitions

* `TangleGeneral.Higher.SaddlePath.comap`, `AxisWindow.comap`: pullbacks in the parameter.
* `TangleGeneral.Higher.NaturalPath`: paths and windows natural in the simplices.
* `TangleGeneral.Higher.NaturalPath.farMargins`: **the numbers which are far enough, as margins.**

## Main results

* `TangleGeneral.Higher.NaturalPath.isFar_far`: the chosen natural number is far enough.
-/

open CategoryTheory Opposite Set Function HigherBord

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {S S' T : Type} [TopologicalSpace S] [TopologicalSpace S'] [TopologicalSpace T]

/-- The map of parameters with the time unchanged. -/
def parameterMap (φ : C(S', S)) : C(S' × T, S × T) :=
  φ.prodMap (ContinuousMap.id T)

/-- The path at the parameters of a map. -/
def SaddlePath.comap (Q : SaddlePath k n S T) (φ : C(S', S)) : SaddlePath k n S' T where
  centre := Q.centre.comp (parameterMap φ)
  speed := Q.speed.comp (parameterMap φ)
  acrossProj := Q.acrossProj.comp (parameterMap φ)
  restProj := Q.restProj.comp (parameterMap φ)
  form := Q.form.comp (parameterMap φ)
  profile := Q.profile.comp ((ContinuousMap.id ℝ).prodMap (parameterMap φ))

/-- The bounds at the parameters of a map. -/
def AxisWindow.comap (W : AxisWindow S) (φ : C(S', S)) : AxisWindow S' where
  left := W.left.comp φ
  right := W.right.comp φ
  low := W.low.comp φ
  high := W.high.comp φ

variable {p : Fin (n + 1)} {σ : ℝ} {Q : SaddlePath k n S T} {W : AxisWindow S}

/-- **Far enough pulls back.** -/
theorem isFar_comap_iff (φ : C(S', S)) (s : S') (N : ℝ) :
    IsFar p σ (Q.comap φ) (W.comap φ) s N ↔ IsFar p σ Q W (φ s) N := by
  constructor <;> rintro ⟨ε, a, C, D, b, H, h⟩ <;>
    exact ⟨ε, a, C, D, b, H, h.steep_pos, h.rest_pos, h.share_nonneg, h.room_nonneg,
      h.base_nonneg, h.height_nonneg, h.neg, h.confined, h.base, h.value, h.room, h.gap, h.far⟩

/-- The parameters of a simplex at the points of another. -/
def simplexParameter {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') :
    C(ExtSimplex L'.unop.len, ExtSimplex L.unop.len) :=
  ⟨ExtSimplex.map f.unop.toOrderHom, ExtSimplex.continuous_map _⟩

/-- **Paths of saddles and windows, natural in the simplices.** -/
structure NaturalPath (p : Fin (n + 1)) (σ : ℝ) (k : ℕ) (T : Type) [TopologicalSpace T]
    (X : SSet.{0}) where
  /-- The paths. -/
  path : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L → SaddlePath k n (ExtSimplex L.unop.len) T
  /-- The windows. -/
  window : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L → AxisWindow (ExtSimplex L.unop.len)
  /-- The paths pull back. -/
  path_map : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : X.obj L),
    path (X.map f x) = (path x).comap (simplexParameter f)
  /-- So do the windows. -/
  window_map : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : X.obj L),
    window (X.map f x) = (window x).comap (simplexParameter f)
  /-- The members are saddles. -/
  isSaddle : ∀ ⦃L⦄ (x : X.obj L), (path x).IsSaddle p σ

namespace NaturalPath

variable [CompactSpace T] {X : SSet.{0}} (P : NaturalPath p σ k T X)

/-- **The numbers which are far enough, as margins.** -/
def farMargins : SmoothMargins X ℝ where
  Allows _ x s N := IsFar p σ (P.path x) (P.window x) s N
  map_iff _ _ f x s N := by
    rw [P.path_map, P.window_map]
    exact isFar_comap_iff _ s N
  isOpen _ _ := isOpen_setOf_isFar
  convex _ _ _ := OrdConnected.convex
    (IsUpperSet.ordConnected fun _ _ hle h ↦ IsFar.mono h hle)
  exists_allows _ x s := (P.isSaddle x).exists_isFar _ s

/-- The chosen number. -/
def far : NaturalFunction X :=
  .choice P.farMargins

/-- **It is far enough.** -/
theorem isFar_far ⦃L : SimplexCategoryᵒᵖ⦄ (x : X.obj L) (s : ExtSimplex L.unop.len) :
    IsFar p σ (P.path x) (P.window x) s (P.far.value x s) :=
  P.farMargins.allows_choice x s

end NaturalPath

end TangleGeneral.Higher
