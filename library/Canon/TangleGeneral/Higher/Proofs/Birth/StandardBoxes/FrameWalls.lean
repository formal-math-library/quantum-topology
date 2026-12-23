import Canon.TangleGeneral.Higher.Proofs.Birth.FrameProducer
import Canon.TangleGeneral.Higher.Proofs.Birth.LabelStage
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.OutJoin
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.StartBox
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.StraightOut

/-!
# Walls out of natural straight starts

Let natural straight frames start at the ends of contractions along the axis over natural
intervals where their profiles are straight folds which descend at the inflections.  Then the
intervals on the way to walls at the natural radius and number, with the sides of the points over
the centres, are natural, they start at the given ones and over their ends the straight move is
placed at all times.  So for frames over these walls they are a move of the intervals.

## Main definitions

* `TangleGeneral.Higher.IsStraightStart`: what walls out ask of a start.
* `TangleGeneral.Higher.StraightStarts.ofFrameData`: the starts of data at the inflections.
* `TangleGeneral.Higher.StraightStarts.endBound`: the natural bound of the models.
* `TangleGeneral.Higher.StraightStarts.wallsAt`: **the intervals on the way out.**
* `TangleGeneral.Higher.FrameChoice.startWalls`: **the move of the intervals.**

## Main results

* `TangleGeneral.Higher.StraightStarts.isPlanePlaced_wallsAt`: **the straight move is placed.**
* `TangleGeneral.Higher.StraightStarts.wallsAt_map`: they are natural.
* `TangleGeneral.Higher.IsFrameData.isStraightStart`: such data give straight starts.
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open CobordismLow.Sites (IsStraightFold spanFold)
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Generation.OpenCurve (simplexPoint_val)
open TangleGeneral.Labels (LabelledSimplex pathStart points Labelled)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i : ℕ}

/-- **What walls out ask of a straight frame** at the start over intervals `J`. -/
structure IsStraightStart {l : ℕ} {K K' : Fin (k + (n + 1)) → ℕ} (p : Fin (n + 1))
    (ax : Fin (k + n)) (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
    (J : ∀ b, IntSimplex (K' b) l) (ζ : (Fin (l + 1) → ℝ) → ℝ) (F : StraightFrame k n i l) :
    Prop where
  /-- It starts at the end of the contraction along the axis. -/
  alongEnd : IsAlongEnd p σ ζ F.centre F.plane (F.timedHeight ax fun _ ↦ 0) J
  /-- The centre is in the span. -/
  centre_mem : ∀ s : ExtSimplex l,
    ζ s.1 ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s)
  /-- The rows have margins. -/
  margins : ∀ s, HasAlongMargins p σ J ζ s
  /-- The centre is the inflection along the fold. -/
  inflection : ∀ s : ExtSimplex l, IsFoldInflection σ s (ζ s.1)
  /-- The profiles descend at their inflections. -/
  descends : ∀ s : ExtSimplex l, ∃ x₀, IsInflectedProfile (fun x ↦ F.profile (x, s.1)) x₀ ∧
    deriv (fun x ↦ F.profile (x, s.1)) x₀ ≤ 0
  /-- The chords at scale `0` keep the box. -/
  chord_box : ChordKeepsBox σ J ζ fun _ ↦ 0
  /-- The intervals before the axis hold the old ones. -/
  rows : ∀ (s : ExtSimplex l) b, b < axisDir k n →
    (J b).a 0 s ≤ (σ.I b).a 0 s ∧ (σ.I b).b (Fin.last _) s ≤ (J b).b (Fin.last _) s
  /-- The profiles are straight folds. -/
  fold : ∃ t₁ t₂, IsStraightFold (lastTwoIntervals J) (fun z ↦ F.profile (z.1, z.2.1)) t₁ t₂
  /-- The profile at the end is the chosen one. -/
  model_eq : F.model = modelProfile F.profile

namespace IsStraightStart

variable {l : ℕ} {ι : Type*} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {K K' : Fin (k + (n + 1)) → ℕ} {p : Fin (n + 1)} {ax : Fin (k + n)}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {J : ∀ b, IntSimplex (K' b) l}
  {ζ : (Fin (l + 1) → ℝ) → ℝ} {F : StraightFrame k n i l} (hS : IsStraightStart p ax σ J ζ F)
  (h : IsStraightFrame R F) {a₀ : ι} (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n)
  (hR : ∀ (s : ExtSimplex l) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
    (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R s.1 a₀ *ᵥ x) a = F.lift s.1 x r)
  (hp : (p : ℕ) = i)
include hS h hax hn hR hp

/-- **The point over the centre is surrounded**, the fold does not rise there and the axis over
its span is in the box. -/
theorem spec :
    (∀ s : ExtSimplex l, IsInflectedProfile (fun x ↦ F.profile (x, s.1)) (F.centre s.1 ax) ∧
      deriv (fun x ↦ F.profile (x, s.1)) (F.centre s.1 ax) ≤ 0) ∧
    (∀ s : ExtSimplex l, F.centre s.1 ax = ζ s.1) ∧
    (∀ s : ExtSimplex l, ∀ Y ∈ spanFold (lastTwoIntervals J)
        (fun z ↦ F.profile (z.1, z.2.1)) s, (F.axisPoint ax 0 Y s.1, s) ∈ boxFamily J) ∧
    IsSurrounded (F.startPoint ax) J ∧
      Avoids (F.startPoint ax (Fin.last (k + n))) (J (Fin.last (k + n))) := by
  have hdown := h.inflected_centre hax hn hR hp hS.alongEnd hS.centre_mem hS.inflection hS.descends
  have hin := fun (s : ExtSimplex l) Y hY ↦ h.axisPoint_zero_mem hax hn hR hp hS.alongEnd
    (hS.centre_mem s) (T := fun _ ↦ 0) rfl hS.chord_box (hS.rows s) (Y := Y) hY
  obtain ⟨t₁, t₂, hμ⟩ := hS.fold
  obtain ⟨hs, hl, -⟩ := h.isSurrounded_startPoint hax hn hR hp hS.alongEnd hS.centre_mem
    hS.margins hμ hdown hin
  refine ⟨hdown, fun s ↦ ?_, hin, hs, hl⟩
  obtain ⟨-, -, -, -, -, -, hcax, -⟩ :=
    h.exists_startChart hax hn hR hp hS.alongEnd (hS.centre_mem s)
  exact hcax

end IsStraightStart

namespace StraightStarts

variable {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {X : SSet.{0}} {ι : Type} [Fintype ι]
  {a₀ : ι} {R : ∀ {L}, (SimplexData.self X).Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  (T : StraightStarts (SimplexData.self X) d a₀ R)

/-- **The bound beyond which the profiles at the end have left the windows**, natural. -/
def endBound : NaturalFunction X :=
  NaturalFunction.ofData (SimplexData.self X)
    (fun z ↦ ⟨(T.frame z).endReach (T.intervals z),
      (T.isStraightFrame z).continuous_endReach (T.intervals z)⟩)
    (fun h ↦ ContinuousMap.ext fun s ↦ StraightFrame.endReach_congr ((T.congr h).2 s).1
      (by rw [(T.congr h).1]) (by rw [(T.congr h).1]))
    fun f z ↦ ContinuousMap.ext fun s ↦ StraightFrame.endReach_congr ((T.natural f z).2 s).1
      (by rw [(T.natural f z).1]; rfl) (by rw [(T.natural f z).1]; rfl)

/-- Its values. -/
theorem endBound_value {L : SimplexCategoryᵒᵖ} (z : X.obj L) (s : ExtSimplex L.unop.len) :
    T.endBound.value z s = (T.frame z).endReach (T.intervals z) s := by
  have h := T.congr ((SimplexData.self X).toSimplex_choose z)
  exact StraightFrame.endReach_congr (h.2 s).1 (by rw [h.1]) (by rw [h.1])

variable (g f : NaturalFunction X) {ax : Fin (k + n)} (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n)
  {p : Fin (n + 1)} (hp : (p : ℕ) = i)

/-- The walls of a start: the sides of the point over the centre at the radius and number. -/
abbrev walls {L : SimplexCategoryᵒᵖ} (z : X.obj L) :
    WallPlaces (fun a ↦ (d.unop a).len) L.unop.len :=
  outPlaces p ((T.frame z).startPoint ax) (T.intervals z) (T.number_spec g hax hn hp f z).1
    (T.radius_spec g z).1 (fun s ↦ ((T.number_spec g hax hn hp f z).2.2 s).2.1)
    fun s ↦ ((T.number_spec g hax hn hp f z).2.2 s).2.2.1

/-- **The intervals on the way out** to the walls of the start at times of the vertices. -/
def wallsAt {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : X.obj L) :
    ∀ a, IntSimplex (d.unop a).len L.unop.len :=
  outIntervals p (T.walls g f hax hn hp z) (T.intervals z) w

/-- They start at the given ones. -/
theorem wallsAt_zero {L : SimplexCategoryᵒᵖ} (z : X.obj L) :
    T.wallsAt g f hax hn hp (fun _ ↦ 0) z = T.intervals z :=
  outIntervals_zero _ _ _

variable {K : Fin (k + (n + 1)) → ℕ}
  {σ : ∀ {L}, X.obj L → PBordSimplex 0 (n + 1) (k + (n + 1)) K L.unop.len}
  {ζ : ∀ {L}, X.obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ}
  (hT : ∀ {L} (z : X.obj L), IsStraightStart p ax (σ z) (T.intervals z) (ζ z) (T.frame z))
include hT

/-- **They commute with maps of vertices.** -/
theorem wallsAt_map {L L' : SimplexCategoryᵒᵖ} (e : L ⟶ L') (w : Fin (L.unop.len + 1) → ℝ)
    (z : X.obj L) :
    T.wallsAt g f hax hn hp (w ∘ e.unop.toOrderHom) (X.map e z) =
      fun a ↦ (T.wallsAt g f hax hn hp w z a).spatial e.unop.toOrderHom := by
  have key : ∀ {c' J' N' M'} (hN' : ExtSimplex.IsSmooth N') (hM' : ExtSimplex.IsSmooth M')
      (hN₀' : ∀ s, 0 ≤ N' s) (hM₀' : ∀ s, 0 ≤ M' s),
      c' = (fun a s ↦ (T.frame z).startPoint ax a (ExtSimplex.map e.unop.toOrderHom s)) →
      J' = (fun a ↦ (T.intervals z a).spatial e.unop.toOrderHom) →
      N' = (fun s ↦ (T.number g hax hn hp f).value z (ExtSimplex.map e.unop.toOrderHom s)) →
      M' = (fun s ↦ (T.radius g).value z (ExtSimplex.map e.unop.toOrderHom s)) →
      outIntervals p (outPlaces p c' J' hN' hM' hN₀' hM₀') J' (w ∘ e.unop.toOrderHom) =
        fun a ↦ (outIntervals p (T.walls g f hax hn hp z) (T.intervals z) w a).spatial
          e.unop.toOrderHom := by
    rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl
    exact outIntervals_outPlaces_spatial _ _ _ _
      ((hT z).spec (T.isStraightFrame z) hax hn (T.reads z) hp).2.2.2.1 _ w
  exact key _ _ _ _ (funext fun a ↦ funext fun s ↦
      StraightFrame.startPoint_congr ((T.natural e z).2 s).1 ax a) (T.natural e z).1
    (funext fun s ↦ (T.number g hax hn hp f).value_map e z s)
    (funext fun s ↦ (T.radius g).value_map e z s)

/-- **The straight move over the walls is placed** at all times, for radii above the bound of the
profiles at the end. -/
theorem isPlanePlaced_wallsAt
    (hg : ∀ {L} (z : X.obj L) s, (T.frame z).endReach (T.intervals z) s ≤ g.value z s)
    {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : X.obj L) :
    IsPlanePlaced (T.frame z).centre (T.frame z).plane ((T.frame z).timedHeight ax w)
      (T.wallsAt g f hax hn hp (fun _ ↦ 1) z) := by
  obtain ⟨hdown, hc, -, hs, hl⟩ := (hT z).spec (T.isStraightFrame z) hax hn (T.reads z) hp
  obtain ⟨t₁, t₂, hμ⟩ := (hT z).fold
  obtain ⟨hN, hC, hfar⟩ := T.number_spec g hax hn hp f z
  exact (T.isStraightFrame z).isPlanePlaced_startPoint_out hax hn (T.reads z) hp hμ hdown
    (fun s ↦ by rw [hc]; exact (hT z).centre_mem s) hC (hT z).model_eq
    (fun s ↦ (hg z s).trans ((T.radius_spec g z).2 s).2.le) (T.continuous z) hN
    (T.radius_spec g z).1 (fun s ↦ (hfar s).2.1) (fun s ↦ (hfar s).2.2.1) hs hl
    (fun s ↦ (hfar s).1) w

/-- **The numbers are far and the start is between walls**, for any name of the frames. -/
theorem start_spec {L : SimplexCategoryᵒᵖ} (z : X.obj L) {F : StraightFrame k n i L.unop.len}
    (e : F = T.frame z) (h : IsStraightFrame (R z) F)
    (hR : ∀ (s : ExtSimplex L.unop.len) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
      (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R z s.1 a₀ *ᵥ x) a = F.lift s.1 x r)
    (t : ExtSimplex L.unop.len) :
    let Q := h.saddlePath hax hn hR (T.continuous z)
    let side := (T.walls g f hax hn hp z).side
    let W := reachWindow (T.intervals z) ((T.radius g).value z)
    let M₀ := Q.member (t, (0 : unitInterval)) (fun a b ↦ (T.intervals z a).a b t)
      fun a b ↦ (T.intervals z a).b b t
    IsFar p (straightRestSign n i) Q W t ((T.number g hax hn hp f).value z t) ∧
      IsWalledFold side M₀ ∧
        ∃ B₀, IsWalled p side B₀ M₀ ∧ W.left t ≤ B₀.left ∧ B₀.right ≤ W.right t := by
  subst e
  obtain ⟨hdown, -, hin, -, -⟩ := (hT z).spec (T.isStraightFrame z) hax hn (T.reads z) hp
  obtain ⟨t₁, t₂, hμ⟩ := (hT z).fold
  obtain ⟨hN, hC, hfar⟩ := T.number_spec g hax hn hp f z
  exact ⟨(hfar t).1, (T.isStraightFrame z).walled_startPoint hax hn (T.reads z) hp (hT z).alongEnd
    (hT z).centre_mem (hT z).margins hμ hdown hin (T.continuous z) hN (T.radius_spec g z).1
    (fun s ↦ (hfar s).2.1) (fun s ↦ (hfar s).2.2.1) hC t⟩

end StraightStarts

section Move

variable {V Y : Type} [TopologicalSpace V] [TopologicalSpace Y] {π : C(Y, Plane k (n + 1))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  {ι : Type} [Fintype ι] {a₀ : ι} {S : SimplexData (Z : SSet)} {ax : Fin (k + n)}
  {R : ∀ {L}, (SimplexData.self (Z : SSet)).Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  (T : StraightStarts (SimplexData.self (Z : SSet)) d a₀ R) (g f : NaturalFunction (Z : SSet))
  (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n) {p : Fin (n + 1)} (hp : (p : ℕ) = i)
  {K : Fin (k + (n + 1)) → ℕ}
  {σ : ∀ {L}, (Z : SSet).obj L → PBordSimplex 0 (n + 1) (k + (n + 1)) K L.unop.len}
  {ζ : ∀ {L}, (Z : SSet).obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ}
  (hT : ∀ {L} (z : (Z : SSet).obj L),
    IsStraightStart p ax (σ z) (T.intervals z) (ζ z) (T.frame z))
  (C : FrameChoice S ax fun E ↦ R (S.toSimplex E))
  (hfr : ∀ {L} (E : S.Data L), C.frame E = T.frame (S.toSimplex E))
  (hmem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (E : S.Data L)
    (hJ : IsPlanePlaced (C.frame E).centre (C.frame E).plane
      ((C.frame E).timedHeight ax fun _ ↦ 0) (T.wallsAt g f hax hn hp w (S.toSimplex E))),
    frameGraph (C.isStraightFrame E) hJ C.action (C.source E) (C.point E) (C.point_mem E)
      (C.isSource E) ∈ Z.obj L)

include hT hfr hmem in
/-- **Walls out from the starts as a move of the intervals** of frames at the time zero. -/
def FrameChoice.startWalls : IntervalMove C.toGraphChoice :=
  C.wallsOut hn hp hax a₀ (fun E ↦ by rw [hfr E]; exact T.reads (S.toSimplex E))
    (fun E ↦ T.continuous (S.toSimplex E))
    (fun E ↦ (T.frame (S.toSimplex E)).startPoint ax) (fun E ↦ T.intervals (S.toSimplex E))
    (fun E ↦ (T.number g hax hn hp f).value (S.toSimplex E))
    (fun E ↦ (T.radius g).value (S.toSimplex E))
    (fun E ↦ (T.number_spec g hax hn hp f (S.toSimplex E)).1)
    (fun E ↦ (T.radius_spec g (S.toSimplex E)).1)
    (fun E s ↦ ((T.number_spec g hax hn hp f (S.toSimplex E)).2.2 s).2.1)
    (fun E s ↦ ((T.number_spec g hax hn hp f (S.toSimplex E)).2.2 s).2.2.1)
    (fun E ↦ ((hT _).spec (T.isStraightFrame (S.toSimplex E)) hax hn (T.reads _) hp).2.2.2.1)
    (fun h ↦ by rw [h]; exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun e E ↦ by
      rw [S.toSimplex_comap]
      exact ⟨funext fun a ↦ funext fun s ↦
          StraightFrame.startPoint_congr ((T.natural e (S.toSimplex E)).2 s).1 ax a,
        (T.natural e (S.toSimplex E)).1,
        funext fun s ↦ (T.number g hax hn hp f).value_map e (S.toSimplex E) s,
        funext fun s ↦ (T.radius g).value_map e (S.toSimplex E) s⟩)
    (fun E ↦ reachWindow (T.intervals (S.toSimplex E)) ((T.radius g).value (S.toSimplex E)))
    (fun E ↦ (T.number_spec g hax hn hp f (S.toSimplex E)).2.1)
    (fun E t ↦ (T.start_spec g f hax hn hp hT (S.toSimplex E) (hfr E) (C.isStraightFrame E)
      _ t).1)
    (fun E t ↦ (T.start_spec g f hax hn hp hT (S.toSimplex E) (hfr E) (C.isStraightFrame E)
      _ t).2)
    hmem

/-- **It starts at the start intervals.** -/
theorem FrameChoice.startWalls_zero {L : SimplexCategoryᵒᵖ} (E : S.Data L) :
    (C.startWalls T g f hax hn hp hT hfr hmem).intervals (fun _ ↦ 0) E =
      T.intervals (S.toSimplex E) :=
  T.wallsAt_zero g f hax hn hp _

/-- **It ends at the walls**, where the intervals of the frames are. -/
theorem FrameChoice.startWalls_one
    (hI : ∀ {L} (E : S.Data L),
      C.intervals E = T.wallsAt g f hax hn hp (fun _ ↦ 1) (S.toSimplex E))
    {L : SimplexCategoryᵒᵖ} (E : S.Data L) :
    (C.startWalls T g f hax hn hp hT hfr hmem).intervals (fun _ ↦ 1) E = C.intervals E :=
  (hI E).symm

end Move

section Data

variable {Y : Type} [TopologicalSpace Y] {π : C(Y, Plane k (n + 1))} {p : Fin (n + 1)}
  {ι : Type} [Fintype ι] {ax : Fin (k + n)} {hi : i + 1 ≤ n}
  {A : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}

/-- **Data at the inflections give straight starts**, where the profiles are the values along the
fold over the span. -/
theorem IsFrameData.isStraightStart {l : ℕ} {K K' : Fin (k + (n + 1)) → ℕ}
    {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l}
    {b : ExtSimplex l → Mark k n} {D : ExtSimplex l → BirthPoint k n}
    {g : ℝ × (Fin (l + 1) → ℝ) → ℝ} {μ : ExtSimplex l → ℝ}
    (h : IsFrameData ax hi A p σ b D g μ) (hn : 1 ≤ n) (hax : (ax : ℕ) + 1 = k + n)
    {J : ∀ a, IntSimplex (K' a) l} {ζ : (Fin (l + 1) → ℝ) → ℝ}
    (hζ : ∀ s : ExtSimplex l, IsFoldInflection σ.toPBordSimplex s (ζ s.1))
    (hprof : ∀ s : ExtSimplex l,
      ∀ Y ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
        Y ∈ foldSet σ.toPBordSimplex s ∧ g (Y, s.1) = foldValue σ.toPBordSimplex (Y, s))
    (hc : ∀ s : ExtSimplex l,
      ζ s.1 ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s))
    (hm : ∀ s, HasAlongMargins p σ.toPBordSimplex J ζ s)
    (hbox : ChordKeepsBox σ.toPBordSimplex J ζ fun _ ↦ 0)
    (hrows : ∀ (s : ExtSimplex l) a, a < axisDir k n →
      (J a).a 0 s ≤ (σ.toPBordSimplex.I a).a 0 s ∧
        (σ.toPBordSimplex.I a).b (Fin.last _) s ≤ (J a).b (Fin.last _) s)
    (hfold : ∃ t₁ t₂, IsStraightFold (lastTwoIntervals J) (fun z ↦ g (z.1, z.2.1)) t₁ t₂) :
    IsStraightStart p ax σ.toPBordSimplex J ζ (inflectionFrame ax hi A σ.toPBordSimplex D g μ) where
  alongEnd := h.isAlongEnd hn hax hζ hprof
  centre_mem := hc
  margins := hm
  inflection := hζ
  descends s := let ⟨x₀, hx, hd⟩ := h.inflected s.1; ⟨x₀, hx, hd.le⟩
  chord_box := hbox
  rows := hrows
  fold := hfold
  model_eq := rfl

variable {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d)
  {b : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → C(ExtSimplex L.unop.len, Mark k n)}
  {D : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ExtSimplex L.unop.len → BirthPoint k n}
  {g : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
  {μ : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ExtSimplex L.unop.len → ℝ}
  (h : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    IsFrameData ax hi A p (r.app L z) (b z) (D z) (g z) (μ z))
  (hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len),
    D ((Z : SSet).map f z) s = D z (ExtSimplex.map f.unop.toOrderHom s) ∧
      (∀ Y, g ((Z : SSet).map f z) (Y, s.1) =
        g z (Y, (ExtSimplex.map f.unop.toOrderHom s).1)) ∧
      μ ((Z : SSet).map f z) s = μ z (ExtSimplex.map f.unop.toOrderHom s))
  (J : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ∀ a, IntSimplex (d.unop a).len L.unop.len)
  (hJ : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L),
    J ((Z : SSet).map f z) = fun a ↦ (J z a).spatial f.unop.toOrderHom)
  (hn : 1 ≤ n) {a₀ : ι} (hA : A a₀ = 1)

include h hnat hJ hn hA in
/-- **The starts of natural data at the inflections** over natural intervals. -/
def StraightStarts.ofFrameData :
    StraightStarts (SimplexData.self (Z : SSet)) d a₀ fun z ↦ birthSlopeAt ax hi (D z) A where
  frame z := inflectionFrame ax hi A (LabelledSimplex.toPBordSimplex (r.app _ z)) (D z) (g z) (μ z)
  intervals z := J z
  isStraightFrame z := (h z).isStraightFrame hn
  reads z t a c _ hc x := (h z).slope_lift hA t a c hc x
  continuous z a c :=
    (contDiff_birthSlopeAt (h z).isSmoothFamily (h z).isAllowed _ a c).continuous.comp
      continuous_subtype_val
  congr := by
    intro L z z' e
    obtain rfl : z = z' := e
    exact ⟨rfl, fun _ ↦ ⟨rfl, rfl⟩⟩
  natural {L L'} f z := by
    refine ⟨hJ f z, fun s ↦ ⟨?_, ?_⟩⟩
    · have hσ : r.app L' ((Z : SSet).map f z) =
          (r.app L z : LabelledSimplex _ _ _).spatial f.unop.toOrderHom :=
        ConcreteCategory.congr_hom (r.naturality f) _
      exact inflectionFrame_fixed_map ax hi A (σ := LabelledSimplex.toPBordSimplex (r.app L z))
        (σ' := LabelledSimplex.toPBordSimplex (r.app L' ((Z : SSet).map f z)))
        (by rw [hσ]; rfl) (fun t ↦ by rw [hσ]; rfl) (hnat f z s).1 (hnat f z s).2.1
        (hnat f z s).2.2
    · rw [birthSlopeAt, birthSlopeAt, simplexPoint_val, simplexPoint_val]
      exact congrArg (fun P : BirthPoint k n ↦ P.slopeAt ax hi (A a₀)) (hnat f z s).1

end Data

end TangleGeneral.Higher

end
