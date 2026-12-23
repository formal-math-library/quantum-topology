import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.CubicFold
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.FrameWalls

/-!
# The numbers of walls out for the moves after them

Walls out from natural starts are chosen once for all the moves after them: the radius exceeds the
bound of the ends of the straight move and what walls in ask, and then the number exceeds what the
straight move asks and, through the zoom, every natural path of the later moves over the window of
this radius.  Starts of the simplices give those of any data, with the same numbers.

## Main definitions

* `TangleGeneral.Higher.StraightStarts.onData`: the starts of any data.
* `TangleGeneral.Higher.InTargets.farBound`: what a path asks for through the zoom.
* `TangleGeneral.Higher.InTargets.tailRadius`, `tailBound`: **the bounds of the one choice.**

## Main results

* `TangleGeneral.Higher.StraightStarts.radius_onData`, `number_onData`: the same numbers.
* `TangleGeneral.Higher.InTargets.zoomedOut_onData`: the zoomed walls are those of the starts.
* `TangleGeneral.Higher.InTargets.tailRadius_spec`, `tail_spec`: **they serve all the moves.**
-/

open CategoryTheory Opposite Matrix Set HigherBord
open scoped ContDiff

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i : ℕ} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {X : SSet.{0}}
  {ι : Type} [Fintype ι] {a₀ : ι}
  {R : ∀ {L}, (SimplexData.self X).Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  (T₀ : StraightStarts (SimplexData.self X) d a₀ R) (S : SimplexData X)

/-- Natural functions are their values. -/
theorem NaturalFunction.eq_of_value {Y : SSet.{0}} {f g : NaturalFunction Y}
    (h : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : Y.obj L), f.value x = g.value x) : f = g := by
  cases f
  cases g
  simp only [NaturalFunction.mk.injEq]
  exact funext fun L ↦ funext fun x ↦ h x

/-- **The starts of data** from those of the simplices. -/
def StraightStarts.onData : StraightStarts S d a₀ fun D ↦ R (S.toSimplex D) where
  frame D := T₀.frame (S.toSimplex D)
  intervals D := T₀.intervals (S.toSimplex D)
  isStraightFrame D := T₀.isStraightFrame (S.toSimplex D)
  reads D := T₀.reads (S.toSimplex D)
  continuous D := T₀.continuous (S.toSimplex D)
  congr h := ⟨by rw [h], fun s ↦ ⟨by rw [h], by rw [h]⟩⟩
  natural f D := by
    rw [S.toSimplex_comap]
    exact T₀.natural f (S.toSimplex D)

variable (g f : NaturalFunction X)

/-- They have the bound of the ends of the starts. -/
theorem StraightStarts.reach_onData : (T₀.onData S).reach = T₀.reach :=
  NaturalFunction.eq_of_value fun _ x ↦
    (congrArg (fun z ↦ boxReach (T₀.intervals z)) (S.toSimplex_choose x)).trans
      (congrArg (fun z ↦ boxReach (T₀.intervals z))
        ((SimplexData.self X).toSimplex_choose x).symm)

/-- **They have the radius of the starts.** -/
theorem StraightStarts.radius_onData : (T₀.onData S).radius g = T₀.radius g := by
  rw [StraightStarts.radius, StraightStarts.radius, T₀.reach_onData S]

variable {ax : Fin (k + n)} (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n)
  {p : Fin (n + 1)} (hp : (p : ℕ) = i)

/-- **They have the number of the starts.** -/
theorem StraightStarts.number_onData :
    (T₀.onData S).number g hax hn hp f = T₀.number g hax hn hp f := by
  have er := T₀.radius_onData S g
  have key : (T₀.onData S).path g hax hn hp = T₀.path g hax hn hp := by
    unfold StraightStarts.path NaturalPath.ofData
    congr 1 <;> refine funext fun L ↦ funext fun x ↦ ?_
    · exact (congrArg (fun z ↦ (T₀.isStraightFrame z).saddlePath hax hn (T₀.reads z)
        (T₀.continuous z)) (S.toSimplex_choose x)).trans
          (congrArg (fun z ↦ (T₀.isStraightFrame z).saddlePath hax hn (T₀.reads z)
            (T₀.continuous z)) ((SimplexData.self X).toSimplex_choose x).symm)
    · rw [er]
      exact (congrArg (fun z ↦ reachWindow (T₀.intervals z) ((T₀.radius g).value z))
        (S.toSimplex_choose x)).trans
          (congrArg (fun z ↦ reachWindow (T₀.intervals z) ((T₀.radius g).value z))
            ((SimplexData.self X).toSimplex_choose x).symm)
  rw [StraightStarts.number, StraightStarts.number, key, T₀.reach_onData S]

namespace InTargets

variable {S} (G : InTargets S d)

section Far

variable {R' : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  (T : StraightStarts S d a₀ R') (ax) {sgn : ℝ} {T' : Type} [TopologicalSpace T'] [CompactSpace T']
  (Q : ∀ {L}, S.Data L → SaddlePath k n (ExtSimplex L.unop.len) T')
  (hQ : ∀ {L} (D : S.Data L), (Q D).IsSaddle p sgn)
  (hQc : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → Q D = Q D')
  (hQn : ∀ {L L'} (e : L ⟶ L') (D : S.Data L),
    Q (S.comap e D) = (Q D).comap (simplexParameter e))

/-- **What a path over the window asks for through the zoom.** -/
def farBound : NaturalFunction X :=
  (G.path T g ax Q hQ hQc hQn).zoomFar G.bound

/-- **Numbers above it are far enough** for the path after the zoom. -/
theorem farBound_spec {L : SimplexCategoryᵒᵖ} (D : S.Data L) (t : ExtSimplex L.unop.len) {v : ℝ}
    (hv : (G.farBound g ax T Q hQ hQc hQn).value (S.toSimplex D) t ≤ v) :
    ∃ N₁, IsFar p sgn (Q D) (G.window T g ax D) t N₁ ∧
      zoomFarBound (zoomBound (G.shift D t.1) (G.size D t.1)) N₁ ≤ v := by
  have hP := (G.path T g ax Q hQ hQc hQn).isFar_far (S.toSimplex D) t
  obtain ⟨e₁, e₂⟩ := NaturalPath.ofData_apply S (path := Q) (window := fun D ↦ G.window T g ax D)
    (fun h ↦ ⟨hQc h, G.window_congr T g ax h⟩)
    (fun f D ↦ ⟨hQn f D, G.window_natural T g ax f D⟩) hQ D
  rw [show (G.path T g ax Q hQ hQc hQn).path (S.toSimplex D) = Q D from e₁,
    show (G.path T g ax Q hQ hQc hQn).window (S.toSimplex D) = G.window T g ax D from e₂] at hP
  refine ⟨_, hP, le_of_eq_of_le ?_ hv⟩
  have h := G.congr (S.toSimplex_choose (S.toSimplex D))
  show _ = zoomFarBound (zoomBound _ _) _
  rw [(h.2 t).1, (h.2 t).2]

end Far

/-- **What the radius exceeds**: the bound of the ends of the straight move, what the cubic asks
and a given function. -/
def tailRadius : NaturalFunction X :=
  NaturalFunction.map₂ max continuous_max T₀.endBound
    (NaturalFunction.map₂ max continuous_max (G.foldReach (T₀.onData S)) g)

/-- **It exceeds them**, also once the bound of the targets is taken with it. -/
theorem tailRadius_spec {L : SimplexCategoryᵒᵖ} (z : X.obj L) (s : ExtSimplex L.unop.len) :
    (T₀.frame z).endReach (T₀.intervals z) s ≤ (G.tailRadius T₀ g).value z s ∧
      (T₀.frame z).endReach (T₀.intervals z) s ≤
        (G.radiusBound (G.tailRadius T₀ g)).value z s ∧
      (G.foldReach (T₀.onData S)).value z s ≤ (G.tailRadius T₀ g).value z s ∧
      g.value z s ≤ (G.tailRadius T₀ g).value z s := by
  have h : (T₀.frame z).endReach (T₀.intervals z) s ≤ (G.tailRadius T₀ g).value z s :=
    (T₀.endBound_value z s).ge.trans (le_max_left _ _)
  exact ⟨h, h.trans (le_max_right _ _), (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

section Tail

variable {R' : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  (T : StraightStarts S d a₀ R') (ax) {sgn sgn₁ sgn₂ : ℝ} {T' T₁ T₂ : Type}
  [TopologicalSpace T'] [CompactSpace T'] [TopologicalSpace T₁] [CompactSpace T₁]
  [TopologicalSpace T₂] [CompactSpace T₂]
  (Q : ∀ {L}, S.Data L → SaddlePath k n (ExtSimplex L.unop.len) T')
  (hQ : ∀ {L} (D : S.Data L), (Q D).IsSaddle p sgn)
  (hQc : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → Q D = Q D')
  (hQn : ∀ {L L'} (e : L ⟶ L') (D : S.Data L),
    Q (S.comap e D) = (Q D).comap (simplexParameter e))
  (Q₁ : ∀ {L}, S.Data L → SaddlePath k n (ExtSimplex L.unop.len) T₁)
  (hQ₁ : ∀ {L} (D : S.Data L), (Q₁ D).IsSaddle p sgn₁)
  (hQ₁c : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → Q₁ D = Q₁ D')
  (hQ₁n : ∀ {L L'} (e : L ⟶ L') (D : S.Data L),
    Q₁ (S.comap e D) = (Q₁ D).comap (simplexParameter e))
  (Q₂ : ∀ {L}, S.Data L → SaddlePath k n (ExtSimplex L.unop.len) T₂)
  (hQ₂ : ∀ {L} (D : S.Data L), (Q₂ D).IsSaddle p sgn₂)
  (hQ₂c : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → Q₂ D = Q₂ D')
  (hQ₂n : ∀ {L L'} (e : L ⟶ L') (D : S.Data L),
    Q₂ (S.comap e D) = (Q₂ D).comap (simplexParameter e))

/-- **What two moves before the last ask of the number**, with a given function. -/
def tailBound : NaturalFunction X :=
  NaturalFunction.map₂ max continuous_max (G.farBound g ax T Q₁ hQ₁ hQ₁c hQ₁n)
    (NaturalFunction.map₂ max continuous_max (G.farBound g ax T Q₂ hQ₂ hQ₂c hQ₂n) f)

/-- **The one number serves all**: it is far enough through the zoom for the last path and the two
before it, above the function. -/
theorem tail_spec {L : SimplexCategoryᵒᵖ} (D : S.Data L) (t : ExtSimplex L.unop.len) :
    let W := G.window T g ax D
    let Λ := zoomBound (G.shift D t.1) (G.size D t.1)
    let N := (T.number (G.radiusBound g) hax hn hp (G.numberBound T g ax Q hQ hQc hQn
      (G.tailBound g f ax T Q₁ hQ₁ hQ₁c hQ₁n Q₂ hQ₂ hQ₂c hQ₂n))).value (S.toSimplex D) t
    (∃ N₁, IsFar p sgn (Q D) W t N₁ ∧ zoomFarBound Λ N₁ ≤ N) ∧
      (∃ N₁, IsFar p sgn₁ (Q₁ D) W t N₁ ∧ zoomFarBound Λ N₁ ≤ N) ∧
      (∃ N₁, IsFar p sgn₂ (Q₂ D) W t N₁ ∧ zoomFarBound Λ N₁ ≤ N) ∧
      f.value (S.toSimplex D) t < N := by
  intro W Λ N
  obtain ⟨N₁, hfar, hb, -, -, -, hf⟩ := G.number_spec T g ax Q hQ hQc hQn
    (G.tailBound g f ax T Q₁ hQ₁ hQ₁c hQ₁n Q₂ hQ₂ hQ₂c hQ₂n) hn hp hax D t
  have hf' : max ((G.farBound g ax T Q₁ hQ₁ hQ₁c hQ₁n).value (S.toSimplex D) t)
      (max ((G.farBound g ax T Q₂ hQ₂ hQ₂c hQ₂n).value (S.toSimplex D) t)
        (f.value (S.toSimplex D) t)) < N := hf
  rw [max_lt_iff, max_lt_iff] at hf'
  exact ⟨⟨N₁, hfar, hb⟩, G.farBound_spec g ax T Q₁ hQ₁ hQ₁c hQ₁n D t hf'.1.le,
    G.farBound_spec g ax T Q₂ hQ₂ hQ₂c hQ₂n D t hf'.2.1.le, hf'.2.2⟩

end Tail

variable {sgn : ℝ} {T' : Type} [TopologicalSpace T'] [CompactSpace T']
  (Q : ∀ {L}, S.Data L → SaddlePath k n (ExtSimplex L.unop.len) T')
  (hQ : ∀ {L} (D : S.Data L), (Q D).IsSaddle p sgn)
  (hQc : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → Q D = Q D')
  (hQn : ∀ {L L'} (e : L ⟶ L') (D : S.Data L),
    Q (S.comap e D) = (Q D).comap (simplexParameter e))

/-- **The zoomed walls out are the walls of the starts, zoomed.** -/
theorem zoomedOut_onData {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    G.zoomedOut (T₀.onData S) g ax Q hQ hQc hQn f hn hp hax D
        ((T₀.frame (S.toSimplex D)).startPoint ax) =
      zoomIntervals (G.smooth_shift D) (G.smooth_size D) (G.pos D)
        (T₀.wallsAt (G.radiusBound g) (G.numberBound (T₀.onData S) g ax Q hQ hQc hQn f) hax hn hp
          (fun _ ↦ 1) (S.toSimplex D)) := by
  have key : ∀ {N' M' : ExtSimplex L.unop.len → ℝ} (hN : ExtSimplex.IsSmooth N')
      (hM : ExtSimplex.IsSmooth M') (hN₀ : ∀ s, 0 ≤ N' s) (hM₀ : ∀ s, 0 ≤ M' s),
      N' = ⇑((T₀.number (G.radiusBound g) hax hn hp
        (G.numberBound (T₀.onData S) g ax Q hQ hQc hQn f)).value (S.toSimplex D)) →
      M' = ⇑((T₀.radius (G.radiusBound g)).value (S.toSimplex D)) →
      zoomIntervals (G.smooth_shift D) (G.smooth_size D) (G.pos D)
          (outIntervals p (outPlaces p ((T₀.frame (S.toSimplex D)).startPoint ax)
            (T₀.intervals (S.toSimplex D)) hN hM hN₀ hM₀) (T₀.intervals (S.toSimplex D))
              fun _ ↦ 1) =
        zoomIntervals (G.smooth_shift D) (G.smooth_size D) (G.pos D)
          (T₀.wallsAt (G.radiusBound g) (G.numberBound (T₀.onData S) g ax Q hQ hQc hQn f) hax hn hp
            (fun _ ↦ 1) (S.toSimplex D)) := by
    rintro _ _ _ _ _ _ rfl rfl
    rfl
  exact key _ _ _ _ (by rw [T₀.number_onData S _ _ hax hn hp]) (by rw [T₀.radius_onData S])

end InTargets

end TangleGeneral.Higher

end
