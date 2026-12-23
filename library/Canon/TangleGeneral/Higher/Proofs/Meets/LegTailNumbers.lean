import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.LegRestartPath
import Canon.TangleGeneral.Higher.Proofs.Meets.LegEnds
import Canon.TangleGeneral.Higher.Proofs.Meets.LegTargets
import Canon.TangleGeneral.Higher.Proofs.Meets.LegWallNumbers

/-!
# The numbers of walls out of a leg at a meet

For natural data at inflections with start intervals and natural parameters of a meet, the radius of
the tail exceeds the ends of the straight move and what the cubic asks, and with a natural weight
the number exceeds what the move to the chosen maps, the restart at this weight and that at the
weight of the zoomed end ask for through the zoom of the leg, over the window of this radius.

## Main definitions

* `TangleGeneral.Higher.legTailRadius`: **the radius.**
* `TangleGeneral.Higher.legZoomedWeight`, `legZoomedWeightFunction`: the weight of the zoomed
  end, as a natural function.
* `TangleGeneral.Higher.legBeforeBound`: what the moves before the last ask.
* `TangleGeneral.Higher.legTailNumber`: **the number.**

## Main results

* `TangleGeneral.Higher.legTailRadius_spec`: the radius exceeds the ends of the straight move.
* `TangleGeneral.Higher.legTailNumber_spec`: **the number serves the three moves.**
* `TangleGeneral.Higher.zoomIntervals_legTailWalls`: **the zoomed walls are those of the targets.**
-/

open CategoryTheory Simplicial Opposite Matrix Set HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Generation.OpenCurve (simplexPoint_val)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 1 + 1)} {ι : Type} [Fintype ι]
  {A : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {a₀ : ι} (hA : A a₀ = 1)
  {hi : (p : ℕ) + 1 ≤ m + 1} {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {X : Type} [TopologicalSpace X] {π : C(X, Plane k (m + 1 + 1))}
  {Z : ((Labelled (r := 0) (e := k) (n := m + 1 + 1)
    (pathStart (markProj π (Mark k (m + 1))))).obj d).Subcomplex}
  (S : SimplexData (Z : SSet))
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := m + 1 + 1)
    (pathStart (markProj π (Mark k (m + 1))))).obj d)
  {b : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → C(ExtSimplex L.unop.len, Mark k (m + 1))}
  {D : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L →
    ExtSimplex L.unop.len → BirthPoint k (m + 1)}
  {g : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
  {μ : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ExtSimplex L.unop.len → ℝ}
  (h : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    IsFrameData (k := k) (n := m + 1) (Fin.last (k + m)) hi A p (r.app L z) (b z) (D z) (g z)
      (μ z))
  (hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len),
    D ((Z : SSet).map f z) s = D z (ExtSimplex.map f.unop.toOrderHom s) ∧
      (∀ Y, g ((Z : SSet).map f z) (Y, s.1) =
        g z (Y, (ExtSimplex.map f.unop.toOrderHom s).1)) ∧
      μ ((Z : SSet).map f z) s = μ z (ExtSimplex.map f.unop.toOrderHom s))
  (J : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ∀ a, IntSimplex (d.unop a).len L.unop.len)
  (hJ : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L),
    J ((Z : SSet).map f z) = fun a ↦ (J z a).spatial f.unop.toOrderHom)
  (u : (Z : SSet) ⟶ (meetFrameSet p A : SSet.{0}))
  (slot : ∀ {L}, S.Data L → (d.unop ⟶ HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))))
  (hslot : ∀ {L} {E E' : S.Data L}, S.toSimplex E = S.toSimplex E' → slot E = slot E')
  (hslot' : ∀ {L L'} (f : L ⟶ L') (E : S.Data L), slot (S.comap f E) = slot E)

/-- The targets of the leg at the parameters of the data. -/
abbrev legTargets : InTargets (n := m + 1) S d :=
  legInTargets ⟨a₀, hA⟩ S r h hnat (by simp; omega) hA (fun E ↦ u.app _ (S.toSimplex E))
    (fun e ↦ by rw [e])
    (fun f E ↦ (congrArg (fun z ↦ u.app _ z) (S.toSimplex_comap f E)).trans
      (ConcreteCategory.congr_hom (u.naturality f) _))
    slot hslot hslot'

/-- The starts of the data over the intervals. -/
abbrev legStarts :
    StraightStarts (SimplexData.self (Z : SSet)) d a₀ fun z ↦
      birthSlopeAt (k := k) (n := m + 1) (Fin.last (k + m)) hi (D z) A :=
  StraightStarts.ofFrameData r h hnat J hJ (Nat.le_add_left 1 m) hA

variable (g₀ : NaturalFunction (Z : SSet))

/-- **The radius of walls out of the tail**, above a given function. -/
def legTailRadius : NaturalFunction (Z : SSet) :=
  let G := legTargets hA S r h hnat u slot hslot hslot'
  G.radiusBound (G.tailRadius (legStarts hA r h hnat J hJ) g₀)

/-- **It exceeds the ends of the straight move.** -/
theorem legTailRadius_spec {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) :
    ((legStarts hA r h hnat J hJ).frame z).endReach ((legStarts hA r h hnat J hJ).intervals z) s ≤
      (legTailRadius hA S r h hnat J hJ u slot hslot hslot' g₀).value z s :=
  ((legTargets hA S r h hnat u slot hslot hslot').tailRadius_spec (legStarts hA r h hnat J hJ)
    g₀ z s).2.1

/-- **The weight of the zoomed end** at all parameters: that of the frame over the last size. -/
def legZoomedWeight {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) (v : Fin (L.unop.len + 1) → ℝ) :
    ℝ :=
  let F := inflectionFrame (k := k) (n := m + 1) (Fin.last (k + m)) hi A
    (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z) (μ z)
  F.weight v / F.weightedNormalSize (dataWeights (D z)) v (Fin.last (k + (m + 1)))

include hA h in
/-- It is smooth and positive. -/
theorem contDiff_legZoomedWeight {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    ContDiff ℝ ∞ (legZoomedWeight (A := A) (hi := hi) (D := D) (g := g) (μ := μ) r z) ∧
      ∀ v, 0 < legZoomedWeight (A := A) (hi := hi) (D := D) (g := g) (μ := μ) r z v :=
  have hn : 1 ≤ m + 1 := Nat.le_add_left 1 m
  ⟨((h z).isStraightFrame hn).contDiff_weight.div
      (contDiff_pi.1 ((h z).contDiff_legZoom hn (by simp; omega) hA).2 _)
      fun v ↦ ((h z).legSize_pos hn v _).ne',
    fun v ↦ div_pos (((h z).isStraightFrame hn).weight_pos v) ((h z).legSize_pos hn v _)⟩

include hnat in
/-- It commutes with maps of vertices. -/
theorem legZoomedWeight_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len) :
    legZoomedWeight (A := A) (hi := hi) (D := D) (g := g) (μ := μ) r ((Z : SSet).map f z) s.1 =
      legZoomedWeight (A := A) (hi := hi) (D := D) (g := g) (μ := μ) r z
        (ExtSimplex.map f.unop.toOrderHom s).1 :=
  congrArg₂ (· / ·) (legFrameWeight_natural r hnat f rfl s)
    (congrFun (legZoom_natural r hnat f rfl s).2 _)

/-- The weight of the zoomed end as a natural function on the parameters. -/
def legZoomedWeightFunction : NaturalFunction (Z : SSet) where
  value _ z :=
    ⟨fun s ↦ legZoomedWeight (A := A) (hi := hi) (D := D) (g := g) (μ := μ) r z s.1,
      (contDiff_legZoomedWeight hA r h z).1.continuous.comp continuous_subtype_val⟩
  value_map _ _ f z s := legZoomedWeight_map r hnat f z s

variable (M : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
  (hM : ∀ {L} (z : (Z : SSet).obj L), ContDiff ℝ ∞ (M z) ∧ ∀ v, 0 < M z v)
  (hMmap : ∀ {L L'} (f : L ⟶ L') (z : (Z : SSet).obj L) (s : ExtSimplex L'.unop.len),
    M ((Z : SSet).map f z) s.1 = M z (ExtSimplex.map f.unop.toOrderHom s).1)
  (hrange : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len),
    let F := inflectionFrame (k := k) (n := m + 1) (Fin.last (k + m)) hi A
      (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z) (μ z)
    LinearMap.range (startDir (smoothPoint (u.app L z) s).1).toLinearMap = LinearMap.range
      (zoomedPlane (F.weightedNormalSize (dataWeights (D z))) F.plane s.1).toLinearMap)

/-- The ends at the meet over a simplex, at the weight. -/
abbrev legEndsAt {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    DualEnds k (m + 1) (p : ℕ) L.unop.len :=
  legMeetEnds A hi ⟨a₀, hA⟩ (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z) (μ z)
    (u.app L z) (M z)

include hnat hMmap in
/-- They commute with maps of vertices. -/
theorem legEndsAt_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len) :
    (legEndsAt (hi := hi) (g := g) (μ := μ) (D := D) hA r u M ((Z : SSet).map f z)).fixed s.1 =
      (legEndsAt (hi := hi) (g := g) (μ := μ) (D := D) hA r u M z).fixed
        (ExtSimplex.map f.unop.toOrderHom s).1 := by
  have hσ : r.app L' ((Z : SSet).map f z) =
      (r.app L z : LabelledSimplex _ _ _).spatial f.unop.toOrderHom :=
    ConcreteCategory.congr_hom (r.naturality f) z
  have hM' : (LabelledSimplex.toPBordSimplex (r.app L' ((Z : SSet).map f z))).M =
      Total.map f.unop.toOrderHom ⁻¹' (LabelledSimplex.toPBordSimplex (r.app L z)).M := by
    rw [hσ]
    rfl
  have hI' : ∀ t, ((LabelledSimplex.toPBordSimplex (r.app L' ((Z : SSet).map f z))).I
        (Fin.last (k + (m + 1)))).a 0 t =
      ((LabelledSimplex.toPBordSimplex (r.app L z)).I (Fin.last (k + (m + 1)))).a 0
        (ExtSimplex.map f.unop.toOrderHom t) := fun t ↦ by
    rw [hσ]
    rfl
  obtain ⟨hD, hg, hμ⟩ := hnat f z s
  have hu : u.app L' ((Z : SSet).map f z) =
      (meetFrameSet p A : SSet.{0}).map f (u.app L z) :=
    ConcreteCategory.congr_hom (u.naturality f) z
  exact legMeetEnds_fixed_map (A := A) (hi := hi) ⟨a₀, hA⟩ f (z := u.app L z)
    (z' := u.app L' ((Z : SSet).map f z)) hu hM' hI' hD hg hμ (hMmap f z s)

/-- The saddles of the restart of the leg over a simplex, at the weight. -/
abbrev legRestartAt {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    SaddlePath k (m + 1) (ExtSimplex L.unop.len) unitInterval :=
  (h z).legRestartPath (Nat.le_add_left 1 m) (by simp; omega) hA
    ((h z).isDualEnds_legMeetEnds ⟨a₀, hA⟩ hA (z := u.app L z) (hM z).1 (hM z).2 (hrange z))

include hnat hMmap in
/-- They pull back with the simplices. -/
theorem legRestartAt_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L) :
    legRestartAt hA r h u M hM hrange ((Z : SSet).map f z) =
      (legRestartAt hA r h u M hM hrange z).comap (simplexParameter f) := by
  have e := (h z).legRestartPath_comap (Nat.le_add_left 1 m) (by simp; omega) hA
    ((h z).isDualEnds_legMeetEnds ⟨a₀, hA⟩ hA (z := u.app L z) (hM z).1 (hM z).2 (hrange z))
    (h ((Z : SSet).map f z))
    ((h ((Z : SSet).map f z)).isDualEnds_legMeetEnds ⟨a₀, hA⟩ hA
      (z := u.app L' ((Z : SSet).map f z)) (hM _).1 (hM _).2 (hrange _))
    (ConcreteCategory.congr_hom (r.naturality f) z)
    (fun s ↦ hnat f z s) fun s ↦ legEndsAt_map hA r hnat u M hMmap f z s
  exact e

include hA in
omit [Fintype ι] in
/-- The timed rows at the reference matrix read the coordinates. -/
theorem timedSelection_reads (a : Fin ((p : ℕ) + 1)) (c : Fin (k + (m + 1)))
    (hc : (c : ℕ) = k + (m + 1) + a - ((p : ℕ) + 1)) (y : Fin (k + (m + 1)) → ℝ) :
    (((timedSelection hi : Matrix (Fin ((p : ℕ) + 1)) _ ℝ) * A a₀) *ᵥ y) a = y c := by
  rw [show c = ⟨k + (m + 1) - ((p : ℕ) + 1) + a, by omega⟩ from Fin.ext (by simp; omega), hA,
    Matrix.mul_one, timedSelection_mulVec]

/-- The saddles of the move to the chosen maps over a simplex. -/
abbrev legMoveAt {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    SaddlePath k (m + 1) (ExtSimplex L.unop.len) unitInterval :=
  ((h z).isDualEnds_legMeetEnds ⟨a₀, hA⟩ hA (z := u.app L z) (hM z).1 (hM z).2
    (hrange z)).saddlePath (ax := (Fin.last (k + m) : Fin (k + (m + 1)))) (by simp; omega)
      (Nat.succ_pos m) fun a c _ hc ↦ timedSelection_reads hA a c hc

include hnat hMmap in
/-- They pull back with the simplices. -/
theorem legMoveAt_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L) :
    legMoveAt hA r h u M hM hrange ((Z : SSet).map f z) =
      (legMoveAt hA r h u M hM hrange z).comap (simplexParameter f) :=
  IsDualEnds.saddlePath_comap _ _ _ _ _ (simplexParameter f)
    fun s ↦ legEndsAt_map hA r hnat u M hMmap f z s

/-- They are saddles. -/
theorem isSaddle_legMoveAt {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    (legMoveAt hA r h u M hM hrange z).IsSaddle p (straightRestSign (m + 1) p) :=
  IsDualEnds.isSaddle_saddlePath _ _ _ _ rfl

variable (f₀ : NaturalFunction (Z : SSet))

/-- **What the two moves before the last ask of the number** over the radius of the tail, with a
given function: the restart at the weight and that at the weight of the zoomed end. -/
def legBeforeBound : NaturalFunction (Z : SSet) :=
  let G := legTargets hA S r h hnat u slot hslot hslot'
  let T₀ := legStarts hA r h hnat J hJ
  G.tailBound (k := k) (n := m + 1) (G.tailRadius T₀ g₀) f₀
    (Fin.last (k + m) : Fin (k + (m + 1))) (T₀.onData S)
    (fun E ↦ legRestartAt hA r h u M hM hrange (S.toSimplex E))
    (fun E ↦ (h _).isSaddle_legRestartPath _ _ _ _ rfl) (fun e ↦ by rw [e])
    (fun f E ↦ by
      rw [S.toSimplex_comap]
      exact legRestartAt_map hA r h hnat u M hM hMmap hrange f _)
    (fun E ↦ legRestartAt hA r h u (legZoomedWeight r)
      (contDiff_legZoomedWeight hA r h) hrange (S.toSimplex E))
    (fun E ↦ (h _).isSaddle_legRestartPath _ _ _ _ rfl) (fun e ↦ by rw [e])
    (fun f E ↦ by
      rw [S.toSimplex_comap]
      exact legRestartAt_map hA r h hnat u _ _ (legZoomedWeight_map r hnat) hrange f _)

/-- **The number of walls out of the tail**, above a given function: what walls in at the meet,
the move to the chosen maps and the two moves before it ask. -/
def legTailNumber : NaturalFunction (Z : SSet) :=
  let G := legTargets hA S r h hnat u slot hslot hslot'
  let T₀ := legStarts hA r h hnat J hJ
  G.numberBound (T₀.onData S) (G.tailRadius T₀ g₀) (Fin.last (k + m) : Fin (k + (m + 1)))
    (fun E ↦ legMoveAt hA r h u M hM hrange (S.toSimplex E))
    (fun E ↦ isSaddle_legMoveAt hA r h u M hM hrange _) (fun e ↦ by rw [e])
    (fun f E ↦ by rw [S.toSimplex_comap]; exact legMoveAt_map hA r h hnat u M hM hMmap hrange f _)
    (legBeforeBound hA S r h hnat J hJ u slot hslot hslot' g₀ M hM hMmap hrange f₀)

/-- **It serves the three moves**: it is far enough through the zoom for the move to the chosen
maps, the restart and the raise, above the given function. -/
theorem legTailNumber_spec {L : SimplexCategoryᵒᵖ} (E : S.Data L) (t : ExtSimplex L.unop.len) :
    let G := legTargets hA S r h hnat u slot hslot hslot'
    let T₀ := legStarts hA r h hnat J hJ
    let W := G.window (T₀.onData S) (G.tailRadius T₀ g₀)
      (Fin.last (k + m) : Fin (k + (m + 1))) E
    let Λ := zoomBound (G.shift E t.1) (G.size E t.1)
    let N := (T₀.number (legTailRadius hA S r h hnat J hJ u slot hslot hslot' g₀)
      (ax := (Fin.last (k + m) : Fin (k + (m + 1)))) (by simp; omega) (Nat.succ_pos m) (p := p) rfl
      (legTailNumber hA S r h hnat J hJ u slot hslot hslot' g₀ M hM hMmap hrange f₀)).value
        (S.toSimplex E) t
    (∃ N₁, IsFar p (straightRestSign (m + 1) p)
        (legMoveAt hA r h u M hM hrange (S.toSimplex E)) W t N₁ ∧
        zoomFarBound Λ N₁ ≤ N) ∧
      (∃ N₁, IsFar p (straightRestSign (m + 1) p)
          (legRestartAt hA r h u M hM hrange (S.toSimplex E)) W t N₁ ∧ zoomFarBound Λ N₁ ≤ N) ∧
      (∃ N₁, IsFar p (straightRestSign (m + 1) p)
          (legRestartAt hA r h u (legZoomedWeight r) (contDiff_legZoomedWeight hA r h) hrange
            (S.toSimplex E)) W t N₁ ∧ zoomFarBound Λ N₁ ≤ N) ∧
      f₀.value (S.toSimplex E) t < N := by
  intro G T₀ W Λ N
  have := G.tail_spec (k := k) (n := m + 1) (G.tailRadius T₀ g₀) f₀
    (Fin.last (k + m) : Fin (k + (m + 1)))
    (by simp; omega) (Nat.succ_pos m) (p := p) rfl (T₀.onData S)
    (fun E ↦ legMoveAt hA r h u M hM hrange (S.toSimplex E))
    (fun E ↦ isSaddle_legMoveAt hA r h u M hM hrange _) (fun e ↦ by rw [e])
    (fun f E ↦ by rw [S.toSimplex_comap]; exact legMoveAt_map hA r h hnat u M hM hMmap hrange f _)
    (fun E ↦ legRestartAt hA r h u M hM hrange (S.toSimplex E))
    (fun E ↦ (h _).isSaddle_legRestartPath _ _ _ _ rfl) (fun e ↦ by rw [e])
    (fun f E ↦ by
      rw [S.toSimplex_comap]
      exact legRestartAt_map hA r h hnat u M hM hMmap hrange f _)
    (fun E ↦ legRestartAt hA r h u (legZoomedWeight r)
      (contDiff_legZoomedWeight hA r h) hrange (S.toSimplex E))
    (fun E ↦ (h _).isSaddle_legRestartPath _ _ _ _ rfl) (fun e ↦ by rw [e])
    (fun f E ↦ by
      rw [S.toSimplex_comap]
      exact legRestartAt_map hA r h hnat u _ _ (legZoomedWeight_map r hnat) hrange f _) E t
  rw [T₀.number_onData S] at this
  exact this

/-- **The walls at these numbers zoomed by maps with the values of the targets are their zoomed
walls out.** -/
theorem zoomIntervals_legTailWalls {L : SimplexCategoryᵒᵖ} (E : S.Data L)
    {c a : (Fin (L.unop.len + 1) → ℝ) → Fin (k + (m + 2)) → ℝ} (hc : ContDiff ℝ ∞ c)
    (ha : ContDiff ℝ ∞ a) (hpos : ∀ w i, 0 < a w i)
    (heq : ∀ s : ExtSimplex L.unop.len,
      c s.1 = (legTargets hA S r h hnat u slot hslot hslot').shift E s.1 ∧
        a s.1 = (legTargets hA S r h hnat u slot hslot hslot').size E s.1) :
    let G := legTargets hA S r h hnat u slot hslot hslot'
    let T₀ := legStarts hA r h hnat J hJ
    zoomIntervals hc ha hpos (T₀.wallsAt (legTailRadius hA S r h hnat J hJ u slot hslot hslot' g₀)
        (legTailNumber hA S r h hnat J hJ u slot hslot hslot' g₀ M hM hMmap hrange f₀)
        (ax := (Fin.last (k + m) : Fin (k + (m + 1)))) (by simp; omega) (Nat.succ_pos m) (p := p)
        rfl (fun _ ↦ 1) (S.toSimplex E)) =
      G.zoomedOut (T₀.onData S) (G.tailRadius T₀ g₀) (Fin.last (k + m) : Fin (k + (m + 1)))
        (fun E ↦ legMoveAt hA r h u M hM hrange (S.toSimplex E))
        (fun E ↦ isSaddle_legMoveAt hA r h u M hM hrange _) (fun e ↦ by rw [e])
        (fun f E ↦ by
          rw [S.toSimplex_comap]; exact legMoveAt_map hA r h hnat u M hM hMmap hrange f _)
        (legBeforeBound hA S r h hnat J hJ u slot hslot hslot' g₀ M hM hMmap hrange f₀)
        (Nat.succ_pos m) rfl (by simp; omega) E ((T₀.frame (S.toSimplex E)).startPoint
          (Fin.last (k + m) : Fin (k + (m + 1)))) := by
  intro G T₀
  exact G.zoomIntervals_wallsAt T₀ (G.tailRadius T₀ g₀)
    (legBeforeBound hA S r h hnat J hJ u slot hslot hslot' g₀ M hM hMmap hrange f₀)
    (ax := (Fin.last (k + m) : Fin (k + (m + 1)))) (by simp; omega) (Nat.succ_pos m) (p := p) rfl
    (fun E ↦ legMoveAt hA r h u M hM hrange (S.toSimplex E))
    (fun E ↦ isSaddle_legMoveAt hA r h u M hM hrange _) _ _ E hc ha hpos heq

end TangleGeneral.Higher

end
