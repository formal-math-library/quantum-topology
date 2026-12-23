import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.FarIn

/-!
# The numbers of walls out for walls in

Where the walls out are later zoomed and move in to given intervals, both natural in the data, the
numbers of the walls exceed the bounds of the ends of these intervals times those of the zooms,
and what a natural path of straight members over the zoomed walls asks for through the zooms.  The
window of this path holds the zoomed walls, the given intervals and a given width of the axis.  So
its far numbers, bounds and window are those asked for at the corners of walls in.

## Main definitions

* `TangleGeneral.Higher.inWindow`: the window of the zoomed walls and the given intervals.
* `TangleGeneral.Higher.InTargets`: natural zooms and intervals to move in to.
* `TangleGeneral.Higher.InTargets.radiusBound`, `numberBound`: **what the numbers exceed.**

## Main results

* `TangleGeneral.Higher.InTargets.number_spec`: **they suffice at the corners of walls in.**
-/

open CategoryTheory Opposite Matrix Set HigherBord
open scoped ContDiff unitInterval

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Window

variable {k n l m : ℕ} {kk : Fin (k + (n + 1)) → ℕ} (ax : Fin (k + n))
  {b a : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ} (hb : ContDiff ℝ ∞ b) (ha : ContDiff ℝ ∞ a)
  (hpos : ∀ w r, 0 < a w r) (J J₁ : ∀ r, IntSimplex (kk r) l) (M e : C(ExtSimplex l, ℝ))

/-- **The window of zoomed walls and given intervals**: it holds the zoomed walls of the axis and a
width, the zoomed intervals of the last time and the bound of the given ones. -/
def inWindow : AxisWindow (ExtSimplex l) where
  left := ⟨fun s ↦ min ((-(M s + 1) - b s.1 ax.castSucc) / a s.1 ax.castSucc) (-e s), by
    have hb' : Continuous fun s : ExtSimplex l ↦ b s.1 ax.castSucc :=
      (continuous_apply _).comp (hb.continuous.comp continuous_subtype_val)
    have ha' : Continuous fun s : ExtSimplex l ↦ a s.1 ax.castSucc :=
      (continuous_apply _).comp (ha.continuous.comp continuous_subtype_val)
    exact (Continuous.div₀ ((M.continuous.add continuous_const).neg.sub hb') ha'
      fun s ↦ (hpos s.1 _).ne').min e.continuous.neg⟩
  right := ⟨fun s ↦ max ((M s + 1 - b s.1 ax.castSucc) / a s.1 ax.castSucc) (e s), by
    have hb' : Continuous fun s : ExtSimplex l ↦ b s.1 ax.castSucc :=
      (continuous_apply _).comp (hb.continuous.comp continuous_subtype_val)
    have ha' : Continuous fun s : ExtSimplex l ↦ a s.1 ax.castSucc :=
      (continuous_apply _).comp (ha.continuous.comp continuous_subtype_val)
    exact (Continuous.div₀ ((M.continuous.add continuous_const).sub hb') ha'
      fun s ↦ (hpos s.1 _).ne').max e.continuous⟩
  low := ⟨fun s ↦ min ((zoomIntervals hb ha hpos J (Fin.last (k + n))).a 0 s) (-boxReach J₁ s),
    ((zoomIntervals hb ha hpos J _).continuous_a 0).min (boxReach J₁).continuous.neg⟩
  high := ⟨fun s ↦ max ((zoomIntervals hb ha hpos J (Fin.last (k + n))).b (Fin.last _) s)
      (boxReach J₁ s),
    ((zoomIntervals hb ha hpos J _).continuous_b _).max (boxReach J₁).continuous⟩

/-- It pulls back. -/
theorem inWindow_spatial (f : Fin (m + 1) → Fin (l + 1))
    {b' a' : (Fin (m + 1) → ℝ) → Fin (k + (n + 1)) → ℝ} (hb' : ContDiff ℝ ∞ b')
    (ha' : ContDiff ℝ ∞ a') (hpos' : ∀ w r, 0 < a' w r)
    (eb : ∀ s : ExtSimplex m, b' s.1 = b (ExtSimplex.map f s).1)
    (ea : ∀ s : ExtSimplex m, a' s.1 = a (ExtSimplex.map f s).1) :
    inWindow ax hb' ha' hpos' (fun r ↦ (J r).spatial f) (fun r ↦ (J₁ r).spatial f)
        (M.comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩)
        (e.comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩) =
      (inWindow ax hb ha hpos J J₁ M e).comap
        ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩ := by
  unfold inWindow AxisWindow.comap
  congr 1 <;> ext s <;>
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, boxReach_spatial,
      (zoomIntervals_eq hb' ha' hpos' _ _ _ _).1, (zoomIntervals_eq hb' ha' hpos' _ _ _ _).2,
      (zoomIntervals_eq hb ha hpos _ _ _ _).1, (zoomIntervals_eq hb ha hpos _ _ _ _).2, eb, ea,
      IntSimplex.spatial_a, IntSimplex.spatial_b]

/-- It depends on the zoom over the simplex alone. -/
theorem inWindow_congr {b' a' : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
    (hb' : ContDiff ℝ ∞ b') (ha' : ContDiff ℝ ∞ a') (hpos' : ∀ w r, 0 < a' w r)
    (eb : ∀ s : ExtSimplex l, b' s.1 = b s.1) (ea : ∀ s : ExtSimplex l, a' s.1 = a s.1) :
    inWindow ax hb' ha' hpos' J J₁ M e = inWindow ax hb ha hpos J J₁ M e := by
  unfold inWindow
  congr 1 <;> ext s <;>
    simp only [ContinuousMap.coe_mk, (zoomIntervals_eq hb' ha' hpos' _ _ _ _).1,
      (zoomIntervals_eq hb' ha' hpos' _ _ _ _).2, (zoomIntervals_eq hb ha hpos _ _ _ _).1,
      (zoomIntervals_eq hb ha hpos _ _ _ _).2, eb, ea]

end Window

variable {k n i : ℕ} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {X : SSet.{0}}
  {ι : Type} [Fintype ι]

/-- **Natural zooms and intervals to move in to**, with a width of the axis to be seen. -/
structure InTargets (S : SimplexData X) (d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ) where
  /-- The shifts. -/
  shift : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (k + (n + 1)) → ℝ
  /-- The sizes. -/
  size : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (k + (n + 1)) → ℝ
  /-- The intervals. -/
  target : ∀ {L}, S.Data L → ∀ a, IntSimplex (d.unop a).len L.unop.len
  /-- The width. -/
  width : NaturalFunction X
  /-- The shifts are smooth. -/
  smooth_shift : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (shift D)
  /-- So are the sizes. -/
  smooth_size : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (size D)
  /-- They are positive. -/
  pos : ∀ {L} (D : S.Data L) u r, 0 < size D u r
  /-- All depend over the simplex on the simplices alone. -/
  congr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
    target D = target D' ∧
      ∀ s : ExtSimplex L.unop.len, shift D s.1 = shift D' s.1 ∧ size D s.1 = size D' s.1
  /-- They commute with maps of vertices. -/
  natural : ∀ {L L'} (f : L ⟶ L') (D : S.Data L),
    target (S.comap f D) = (fun a ↦ (target D a).spatial f.unop.toOrderHom) ∧
      ∀ s : ExtSimplex L'.unop.len,
        shift (S.comap f D) s.1 = shift D (ExtSimplex.map f.unop.toOrderHom s).1 ∧
          size (S.comap f D) s.1 = size D (ExtSimplex.map f.unop.toOrderHom s).1

namespace InTargets

variable {S : SimplexData X} (G : InTargets S d)

/-- The bounds of the zooms. -/
def bound : NaturalFunction X :=
  NaturalFunction.ofData S
    (fun D ↦ ⟨fun s ↦ zoomBound (G.shift D s.1) (G.size D s.1), by
      have hb := (G.smooth_shift D).continuous
      have ha := (G.smooth_size D).continuous
      unfold zoomBound
      refine continuous_const.add (continuous_finsetSum _ fun r _ ↦ ?_)
      have ha' : Continuous fun s : ExtSimplex _ ↦ G.size D s.1 r :=
        (continuous_apply r).comp (ha.comp continuous_subtype_val)
      exact (((continuous_apply r).comp (hb.comp continuous_subtype_val)).abs.add ha'.abs).add
        (ha'.inv₀ fun s ↦ (G.pos D s.1 r).ne').abs⟩)
    (fun h ↦ ContinuousMap.ext fun s ↦
      congrArg₂ zoomBound ((G.congr h).2 s).1 ((G.congr h).2 s).2)
    fun f D ↦ ContinuousMap.ext fun s ↦
      congrArg₂ zoomBound ((G.natural f D).2 s).1 ((G.natural f D).2 s).2

/-- What the numbers exceed for the intervals: a bound of their ends times that of the zoom. -/
def reach : NaturalFunction X :=
  NaturalFunction.map₂ (fun x y ↦ x * (y + 1)) (by unfold Function.uncurry; fun_prop) G.bound
    (NaturalFunction.ofData S (fun D ↦ boxReach (G.target D))
      (fun h ↦ by rw [(G.congr h).1]) fun f D ↦ by
        rw [(G.natural f D).1, boxReach_spatial]
        rfl)

/-- The bound at data. -/
theorem reach_value {L : SimplexCategoryᵒᵖ} (D : S.Data L) (s : ExtSimplex L.unop.len) :
    G.reach.value (S.toSimplex D) s =
      zoomBound (G.shift D s.1) (G.size D s.1) * (boxReach (G.target D) s + 1) := by
  have h := G.congr (S.toSimplex_choose (S.toSimplex D))
  show zoomBound _ _ * (boxReach (G.target (S.choose (S.toSimplex D))) s + 1) = _
  rw [h.1, (h.2 s).1, (h.2 s).2]

/-- **What the radius exceeds**, with a given function. -/
def radiusBound (g : NaturalFunction X) : NaturalFunction X :=
  NaturalFunction.map₂ max continuous_max G.reach g

variable {a₀ : ι} {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  (T : StraightStarts S d a₀ R) (g : NaturalFunction X) (ax : Fin (k + n))

/-- The window at data. -/
def window {L : SimplexCategoryᵒᵖ} (D : S.Data L) : AxisWindow (ExtSimplex L.unop.len) :=
  inWindow ax (G.smooth_shift D) (G.smooth_size D) (G.pos D) (T.intervals D) (G.target D)
    ((T.radius (G.radiusBound g)).value (S.toSimplex D)) (G.width.value (S.toSimplex D))

variable {p : Fin (n + 1)} {sgn : ℝ} {T' : Type} [TopologicalSpace T']
  (Q : ∀ {L}, S.Data L → SaddlePath k n (ExtSimplex L.unop.len) T')
  (hQ : ∀ {L} (D : S.Data L), (Q D).IsSaddle p sgn)
  (hQc : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → Q D = Q D')
  (hQn : ∀ {L L'} (f : L ⟶ L') (D : S.Data L),
    Q (S.comap f D) = (Q D).comap (simplexParameter f))

/-- The windows depend on the simplices alone. -/
theorem window_congr {L : SimplexCategoryᵒᵖ} {D D' : S.Data L}
    (h : S.toSimplex D = S.toSimplex D') : G.window T g ax D = G.window T g ax D' := by
  unfold window
  rw [(T.congr h).1, (G.congr h).1, h]
  exact inWindow_congr ax _ _ _ _ _ _ _ _ _ _ (fun s ↦ ((G.congr h).2 s).1)
    fun s ↦ ((G.congr h).2 s).2

/-- They pull back. -/
theorem window_natural {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (D : S.Data L) :
    G.window T g ax (S.comap f D) = (G.window T g ax D).comap (simplexParameter f) := by
  have e : ∀ F : NaturalFunction X, F.value (S.toSimplex (S.comap f D)) =
      (F.value (S.toSimplex D)).comp (simplexParameter f) := fun F ↦ ContinuousMap.ext fun s ↦ by
    rw [S.toSimplex_comap, F.value_map]
    rfl
  unfold window
  rw [(T.natural f D).1, (G.natural f D).1, e, e]
  exact inWindow_spatial ax _ _ _ _ _ _ _ _ _ _ _ (fun s ↦ ((G.natural f D).2 s).1)
    fun s ↦ ((G.natural f D).2 s).2

/-- The paths over the windows, natural. -/
def path : NaturalPath p sgn k T' X :=
  NaturalPath.ofData S Q (fun D ↦ G.window T g ax D)
    (fun h ↦ ⟨hQc h, G.window_congr T g ax h⟩) (fun f D ↦ ⟨hQn f D, G.window_natural T g ax f D⟩)
    hQ

variable [CompactSpace T'] (f : NaturalFunction X)

/-- **What the number of the other walls exceeds**, with a given function: the reach and what the
paths ask for through the zooms. -/
def numberBound : NaturalFunction X :=
  NaturalFunction.map₂ max continuous_max
    (NaturalFunction.map₂ max continuous_max G.reach
      ((G.path T g ax Q hQ hQc hQn).zoomFar G.bound)) f

/-- **The numbers suffice at the corners of walls in**, over the windows of the paths. -/
theorem number_spec (hn : 0 < n) (hp : (p : ℕ) = i)
    (hax : (ax : ℕ) + 1 = k + n) {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (t : ExtSimplex L.unop.len) :
    let M := (T.radius (G.radiusBound g)).value (S.toSimplex D)
    let N := (T.number (G.radiusBound g) hax hn hp (G.numberBound T g ax Q hQ hQc hQn f)).value
      (S.toSimplex D)
    let W := G.window T g ax D
    let b := G.shift D
    let a := G.size D
    ∃ N₁, IsFar p sgn (Q D) W t N₁ ∧ zoomFarBound (zoomBound (b t.1) (a t.1)) N₁ ≤ N t ∧
      zoomBound (b t.1) (a t.1) * (boxReach (G.target D) t + 1) ≤ N t ∧
      zoomBound (b t.1) (a t.1) * (boxReach (G.target D) t + 1) ≤ M t ∧
      g.value (S.toSimplex D) t < M t ∧ f.value (S.toSimplex D) t < N t := by
  intro M N W b a
  obtain ⟨-, -, hN⟩ := T.number_spec (G.radiusBound g) hax hn hp
    (G.numberBound T g ax Q hQ hQc hQn f) D
  have hN' : max (max (G.reach.value (S.toSimplex D) t)
      (((G.path T g ax Q hQ hQc hQn).zoomFar G.bound).value (S.toSimplex D) t))
        (f.value (S.toSimplex D) t) < N t := (hN t).2.2.2
  have hM' : max (G.reach.value (S.toSimplex D) t) (g.value (S.toSimplex D) t) < M t :=
    ((T.radius_spec (G.radiusBound g) D).2 t).2
  rw [max_lt_iff, G.reach_value] at hM'
  rw [max_lt_iff, max_lt_iff, G.reach_value] at hN'
  have hP := (G.path T g ax Q hQ hQc hQn).isFar_far (S.toSimplex D) t
  obtain ⟨e₁, e₂⟩ := NaturalPath.ofData_apply S (path := Q) (window := fun D ↦ G.window T g ax D)
    (fun h ↦ ⟨hQc h, G.window_congr T g ax h⟩)
    (fun f D ↦ ⟨hQn f D, G.window_natural T g ax f D⟩) hQ D
  rw [show (G.path T g ax Q hQ hQc hQn).path (S.toSimplex D) = Q D from e₁,
    show (G.path T g ax Q hQ hQc hQn).window (S.toSimplex D) = W from e₂] at hP
  refine ⟨_, hP, le_of_eq_of_le ?_ hN'.1.2.le, hN'.1.1.le, hM'.1.le, hM'.2, hN'.2⟩
  have h := G.congr (S.toSimplex_choose (S.toSimplex D))
  show _ = zoomFarBound (zoomBound _ _) _
  rw [(h.2 t).1, (h.2 t).2]

omit [CompactSpace T'] in
/-- **The window holds** the zoomed walls of the axis, the intervals of the last time and the
width. -/
theorem window_holds (hax : (ax : ℕ) + 1 = k + n) {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (t : ExtSimplex L.unop.len) :
    let M := (T.radius (G.radiusBound g)).value (S.toSimplex D)
    let W := G.window T g ax D
    let Z := zoomIntervals (G.smooth_shift D) (G.smooth_size D) (G.pos D) (T.intervals D)
    (∀ r : Fin (k + n), (r : ℕ) + 1 = k + n →
      W.left t ≤ (-(M t + 1) - G.shift D t.1 r.castSucc) / G.size D t.1 r.castSucc ∧
        (M t + 1 - G.shift D t.1 r.castSucc) / G.size D t.1 r.castSucc ≤ W.right t) ∧
    (W.low t ≤ (Z (Fin.last (k + n))).a 0 t ∧
      W.low t ≤ (G.target D (Fin.last (k + n))).a 0 t) ∧
    ((Z (Fin.last (k + n))).b (Fin.last _) t ≤ W.high t ∧
      (G.target D (Fin.last (k + n))).b (Fin.last _) t ≤ W.high t) ∧
    W.left t ≤ -G.width.value (S.toSimplex D) t ∧ G.width.value (S.toSimplex D) t ≤ W.right t := by
  intro M W Z
  obtain ⟨-, h₁, h₂⟩ := boxReach_spec (G.target D) (Fin.last (k + n)) t
  refine ⟨fun r hr ↦ ?_, ⟨min_le_left _ _, (min_le_right _ _).trans h₁⟩,
    ⟨le_max_left _ _, h₂.trans (le_max_right _ _)⟩, min_le_right _ _, le_max_right _ _⟩
  obtain rfl : r = ax := Fin.ext (by omega)
  exact ⟨min_le_left _ _, le_max_left _ _⟩

end InTargets

end TangleGeneral.Higher
