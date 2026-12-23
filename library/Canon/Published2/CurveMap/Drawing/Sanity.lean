/-
Tests for the combinatorial maps of two families of circles on a surface.
-/
import Canon.Lemmas.Links2.Heegaard.CircleEmbeddings
import Canon.Lemmas.Manifold.Intersection
import Canon.Lemmas.Surface.CircleIntersection
import Canon.Published2.CurveMap.Drawing
import Canon.Published2.CurveMap.Sanity
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Tests for `Published2.CurveMap.Drawing`

* The vertices of the map of two families of circles are the crossings, which are transverse, and
  going straight on at a crossing stays on the circle.
* Two maps of the same circles are isomorphic.
* The horizontal and vertical circles of a grid on the torus have the map of the square lattice; the
  map of two circles that cross twice on the sphere is not theirs.
-/

namespace Published2.CurveMapDrawingSanity

open CurveMap Function Manifold Set
open scoped Manifold ContDiff

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S]
  [IsManifold J ∞ S] {ι κ D V A F : Type*} [Finite ι] [Finite κ] [Finite D]
  {M : CurveMap D V A F} {o : Manifold.Orientation J S} {α : ι → Circle → S} {β : κ → Circle → S}
  (Δ : M.Drawing o α β)

/-- The crossing at which a dart starts. -/
def point (d : D) : S := Sum.elim α β (Δ.circle d) (Δ.start d)

/-- A dart and the next one start at the same crossing. -/
theorem point_rot (d : D) : point Δ (M.rot d) = point Δ d := by
  by_contra hne
  have h := Δ.rot d
  rw [intersectionSign_of_ne (show Sum.elim α β (Δ.circle d) (Δ.start d) ≠
    Sum.elim α β (Δ.circle (M.rot d)) (Δ.start (M.rot d)) from Ne.symm hne), ← Units.val_mul] at h
  exact (Units.ne_zero _) h.symm

/-- The next dart runs along a circle of the other family. -/
theorem isLeft_circle_rot (d : D) : (Δ.circle (M.rot d)).isLeft ↔ ¬ (Δ.circle d).isLeft := by
  rw [Δ.isLeft_circle, Δ.isLeft_circle, M.edge_rot_mem_iff]

/-- Darts of one family that start at the same crossing run on the same circle. -/
theorem circle_eq_of_point_eq {d d' : D} (h : point Δ d = point Δ d')
    (hc : (Δ.circle d).isLeft ↔ (Δ.circle d').isLeft) :
    Δ.circle d = Δ.circle d' ∧ Δ.start d = Δ.start d' := by
  unfold point at h
  have hT := Δ.isSuturedDiagram
  generalize Δ.start d = s at *
  generalize Δ.start d' = s' at *
  generalize Δ.circle d = c at *
  generalize Δ.circle d' = c' at *
  rcases c with i | j <;> rcases c' with i' | j' <;> simp at hc h ⊢
  · by_cases hi : i = i'
    · subst hi
      exact ⟨rfl, (hT.isSmoothEmbedding_left i).isEmbedding.injective h⟩
    · exact absurd h (disjoint_iff_forall_ne.1 (hT.disjoint_left hi) (mem_range_self s)
        (mem_range_self s'))
  · by_cases hi : j = j'
    · subst hi
      exact ⟨rfl, (hT.isSmoothEmbedding_right j).isEmbedding.injective h⟩
    · exact absurd h (disjoint_iff_forall_ne.1 (hT.disjoint_right hi) (mem_range_self s)
        (mem_range_self s'))

include Δ in
/-- Circles of different families are transverse. -/
theorem transverse (i : ι) (j : κ) : Transverse (𝓡 1) (𝓡 1) J (α i) (β j) := by
  intro s t h
  obtain ⟨⟨d, hd, hs, -⟩, d', hd', ht, -⟩ := Δ.exists_dart i j s t h 1
  have h1 := circle_eq_of_point_eq Δ (d := M.rot d) (d' := d')
    ((point_rot Δ d).trans (by simp [point, hd, hs, hd', ht, h]))
    (by simp [isLeft_circle_rot, hd, hd'])
  have h2 := Δ.rot d
  rw [h1.1, h1.2, hd, hs, hd', ht, ← Units.val_mul] at h2
  exact (intersectionSign_ne_zero_iff.1 (h2.trans_ne (Units.ne_zero _))).2.surjective

/-- Two quarter turns lead to the other direction of the same circle. -/
theorem rot_rot (d : D) : Δ.circle (M.rot (M.rot d)) = Δ.circle d ∧
    Δ.start (M.rot (M.rot d)) = Δ.start d ∧ Δ.sign (M.rot (M.rot d)) = -Δ.sign d := by
  have h := circle_eq_of_point_eq Δ ((point_rot Δ _).trans (point_rot Δ d))
    (by rw [isLeft_circle_rot, isLeft_circle_rot, not_not])
  refine ⟨h.1, h.2, ?_⟩
  have h2 : Δ.sign (M.rot (M.rot d)) ≠ Δ.sign d := fun hs =>
    M.rot_two_ne d (Δ.injective (by simp only [h.1, h.2, hs]))
  exact Int.units_ne_iff_eq_neg.1 h2

/-- The vertices of the map are the crossings. -/
theorem vert_eq_iff (d d' : D) : M.vert d = M.vert d' ↔ point Δ d = point Δ d' := by
  rw [M.toCombinatorialMapB.vert_eq_iff]
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [ih, pow_succ', Equiv.Perm.mul_apply, point_rot]
  · intro h
    have key : ∀ {d₁ d₂ : D}, point Δ d₁ = point Δ d₂ →
        ((Δ.circle d₁).isLeft ↔ (Δ.circle d₂).isLeft) → M.rot.SameCycle d₁ d₂ := by
      intro d₁ d₂ h hc
      obtain ⟨h1, h2⟩ := circle_eq_of_point_eq Δ h hc
      by_cases hs : Δ.sign d₂ = Δ.sign d₁
      · rw [Δ.injective (a₁ := d₁) (a₂ := d₂) (by simp only [h1, h2, hs])]
      · obtain ⟨h3, h4, h5⟩ := rot_rot Δ d₁
        rw [← Δ.injective (a₁ := M.rot (M.rot d₁)) (a₂ := d₂)
          (by simp only [h1, h2, h3, h4, h5, Int.units_ne_iff_eq_neg.1 hs])]
        exact ⟨2, by simp [zpow_ofNat, pow_succ]⟩
    by_cases hc : (Δ.circle d).isLeft ↔ (Δ.circle d').isLeft
    · exact key h hc
    · refine (key (d₁ := M.rot d) ((point_rot Δ d).trans h) ?_).symm.trans ?_ |>.symm
      · rw [isLeft_circle_rot]
        tauto
      · exact ⟨-1, by simp⟩

/-- A dart starts at a crossing, and every crossing is the start of a dart. -/
theorem range_point : range (point Δ) = (⋃ i, range (α i)) ∩ ⋃ j, range (β j) := by
  ext x
  simp only [mem_range, mem_inter_iff, mem_iUnion]
  constructor
  · rintro ⟨d, rfl⟩
    have h1 := point_rot Δ d
    have h2 := isLeft_circle_rot Δ d
    unfold point at h1 ⊢
    generalize Δ.circle d = c at *
    generalize Δ.circle (M.rot d) = c' at *
    rcases c with i | j <;> rcases c' with i' | j' <;> simp at h2 ⊢
    · exact ⟨j', _, h1⟩
    · exact ⟨i', _, h1⟩
  · rintro ⟨⟨i, s, rfl⟩, j, t, h⟩
    obtain ⟨⟨d, h1, h2, -⟩, -⟩ := Δ.exists_dart i j s t h.symm 1
    exact ⟨d, by simp [point, h1, h2]⟩

include Δ in
/-- The vertices of the map correspond to the crossings. -/
theorem exists_vertex_equiv : ∃ e : V ≃ ↥((⋃ i, range (α i)) ∩ ⋃ j, range (β j)),
    ∀ d, (e (M.vert d) : S) = point Δ d := by
  have h : ∀ d, point Δ (surjInv M.vert_surjective (M.vert d)) = point Δ d := fun d =>
    (vert_eq_iff Δ _ _).1 (surjInv_eq M.vert_surjective _)
  refine ⟨Equiv.ofBijective
    (fun v => ⟨point Δ (surjInv M.vert_surjective v), range_point Δ ▸ mem_range_self _⟩)
    ⟨fun v w hvw => ?_, fun ⟨x, hx⟩ => ?_⟩, h⟩
  · rw [← surjInv_eq M.vert_surjective v, ← surjInv_eq M.vert_surjective w, vert_eq_iff Δ]
    exact congrArg Subtype.val hvw
  · rw [← range_point Δ] at hx
    obtain ⟨d, rfl⟩ := hx
    exact ⟨M.vert d, Subtype.ext (h d)⟩

end General

section Unique

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S]
  [IsManifold J ∞ S] {ι κ D V A F D' V' A' F' : Type*} [Finite ι] [Finite κ] [Finite D] [Finite D']
  {M : CurveMap D V A F} {M' : CurveMap D' V' A' F'} {o : Manifold.Orientation J S}
  {α : ι → Circle → S} {β : κ → Circle → S}

/-- Every dart of one map of the circles has its counterpart in the other. -/
theorem exists_counterpart (Δ : M.Drawing o α β) (Δ' : M'.Drawing o α β) (d : D) :
    ∃ d', Δ'.circle d' = Δ.circle d ∧ Δ'.start d' = Δ.start d ∧ Δ'.sign d' = Δ.sign d := by
  have h1 := point_rot Δ d
  have h2 := isLeft_circle_rot Δ d
  unfold point at h1
  generalize Δ.circle d = c at *
  generalize Δ.circle (M.rot d) = c' at *
  rcases c with i | j <;> rcases c' with i' | j' <;> simp at h2
  · exact (Δ'.exists_dart i j' _ _ h1.symm _).1
  · exact (Δ'.exists_dart i' j _ _ h1 _).2

/-- **The circles determine the map**: the darts of two maps of the same circles correspond to each
other, and so do their rotations, flips and families. -/
theorem exists_equiv (Δ : M.Drawing o α β) (Δ' : M'.Drawing o α β) : ∃ e : D ≃ D',
    ∀ d, e (M.rot d) = M'.rot (e d) ∧ e (M.flip d) = M'.flip (e d) ∧
      (M'.edge (e d) ∈ M'.first ↔ M.edge d ∈ M.first) := by
  choose f hf using exists_counterpart Δ Δ'
  have hinj : Injective f := fun d₁ d₂ h => Δ.injective (by
    simp only [← (hf d₁).1, ← (hf d₁).2.1, ← (hf d₁).2.2, h, ← (hf d₂).1, ← (hf d₂).2.1,
      ← (hf d₂).2.2])
  have hsurj : Surjective f := fun d' => by
    obtain ⟨d, h1, h2, h3⟩ := exists_counterpart Δ' Δ d'
    exact ⟨d, Δ'.injective (by simp only [(hf d).1, (hf d).2.1, (hf d).2.2, h1, h2, h3])⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun d => ⟨?_, ?_, ?_⟩⟩
  · change f (M.rot d) = M'.rot (f d)
    have h := circle_eq_of_point_eq Δ' (d := f (M.rot d)) (d' := M'.rot (f d)) (by
      rw [point_rot Δ']
      simp only [point, hf]
      exact point_rot Δ d) (by
      rw [isLeft_circle_rot Δ', (hf _).1, (hf _).1, isLeft_circle_rot Δ])
    have h1 := Δ.rot d
    have h2 := Δ'.rot (f d)
    rw [← h.1, ← h.2, (hf _).1, (hf _).1, (hf _).2.1, (hf _).2.1, h1, (hf _).2.2] at h2
    refine Δ'.injective (Prod.ext h.1 (Prod.ext h.2 ?_))
    change Δ'.sign (f (M.rot d)) = Δ'.sign (M'.rot (f d))
    rw [(hf _).2.2]
    exact mul_left_cancel (Units.ext h2)
  · change f (M.flip d) = M'.flip (f d)
    obtain ⟨θ, h0, h1, h2, h3, h4⟩ := Δ.flip d
    obtain ⟨θ', h0', h1', h2', h3', h4'⟩ := Δ'.flip (f d)
    obtain ⟨d₂, hd₂⟩ := hsurj (M'.flip (f d))
    have hθ : θ = θ' := by
      refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
      · refine h4 θ' ⟨h0', h⟩ d₂ ?_ ?_
        · rw [← (hf d₂).1, hd₂, h1', (hf d).1]
        · rw [← (hf d₂).2.1, hd₂, h2', (hf d).2.1, (hf d).2.2]
      · refine h4' θ ⟨h0, h⟩ (f (M.flip d)) ?_ ?_
        · rw [(hf _).1, h1, (hf d).1]
        · rw [(hf _).2.1, h2, (hf d).2.1, (hf d).2.2]
    refine Δ'.injective (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact ((hf _).1.trans h1).trans ((hf d).1.symm.trans h1'.symm)
    · change Δ'.start (f (M.flip d)) = Δ'.start (M'.flip (f d))
      rw [(hf _).2.1, h2, h2', (hf d).2.1, (hf d).2.2, hθ]
    · change Δ'.sign (f (M.flip d)) = Δ'.sign (M'.flip (f d))
      rw [(hf _).2.2, h3, h3', (hf d).2.2]
  · change M'.edge (f d) ∈ M'.first ↔ M.edge d ∈ M.first
    rw [← Δ'.isLeft_circle, ← Δ.isLeft_circle, (hf d).1]

end Unique

/-! ### A grid on the torus -/

section Torus

variable (L : ℕ) [NeZero L]

/-- Horizontal and vertical circles of the torus, at equal distances, are a Heegaard diagram. -/
theorem isSuturedDiagram_grid : Heegaard.IsSuturedDiagram Surface.torusOrientation
    (fun (y : ZMod L) (z : Circle) => (z, ZMod.toCircle y)) (fun (x : ZMod L) w =>
      (ZMod.toCircle x, w)) where
  finrank_eq_two := by simp
  compactSpace := inferInstance
  isSmoothEmbedding_left _ := Torus.isSmoothEmbedding_prodMk_const _
  isSmoothEmbedding_right _ := Heegaard.isSmoothEmbedding_longitude _
  isInteriorPoint_left _ _ := BoundarylessManifold.isInteriorPoint
  isInteriorPoint_right _ _ := BoundarylessManifold.isInteriorPoint
  disjoint_left i i' h := disjoint_iff_forall_ne.2 (by
    rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ hzw
    exact h (ZMod.injective_toCircle (congrArg Prod.snd hzw)))
  disjoint_right i i' h := disjoint_iff_forall_ne.2 (by
    rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ hzw
    exact h (ZMod.injective_toCircle (congrArg Prod.fst hzw)))

/-- A vertical circle followed by a horizontal one is a negative frame. -/
theorem intersectionSign_vertical_horizontal (c d : Circle) :
    intersectionSign Surface.circleOrientation Surface.circleOrientation Surface.torusOrientation
      (fun w : Circle => (d, w)) (fun z : Circle => (z, c)) c d = -1 := by
  rw [intersectionSign_swap, Surface.intersectionSign_horizontal_vertical]
  simp

/-- The next point of the grid on a circle. -/
theorem toCircle_add_one (x : ZMod L) :
    ZMod.toCircle (x + 1) = ZMod.toCircle x * Circle.exp (2 * Real.pi / L) := by
  rw [AddChar.map_add_eq_mul]
  congr 1
  apply Circle.ext
  rw [← Nat.cast_one, ZMod.toCircle_natCast, Circle.coe_exp]
  push_cast
  congr 1
  ring

/-- No point of the grid lies between. -/
theorem toCircle_ne {u : ℝ} (hu : u ∈ Ioo 0 (2 * Real.pi / L)) (x x' : ZMod L) :
    ZMod.toCircle x' ≠ ZMod.toCircle x * Circle.exp u := by
  intro h
  have h1 : ZMod.toCircle (x' - x) = Circle.exp u := by
    rw [AddChar.map_sub_eq_div, h, mul_div_cancel_left]
  rw [ZMod.toCircle_eq_circleExp] at h1
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hv : ((x' - x).val : ℝ) < L := Nat.cast_lt.2 (ZMod.val_lt _)
  have hπ := Real.two_pi_pos
  have h2 : 2 * Real.pi * ((x' - x).val / L) = u := by
    refine Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp) ⟨by positivity, ?_⟩
      ⟨hu.1.le, hu.2.trans_le ?_⟩ h1
    · exact mul_lt_of_lt_one_right hπ ((div_lt_one hL).2 hv)
    · exact div_le_self hπ.le (Nat.one_le_cast.2 (NeZero.pos L))
  obtain ⟨hu1, hu2⟩ := hu
  rw [← h2] at hu1 hu2
  have h3 : 0 < (x' - x).val := by
    by_contra h0
    simp [Nat.eq_zero_of_not_pos h0] at hu1
  have h4 : (1 : ℝ) ≤ (x' - x).val := Nat.one_le_cast.2 h3
  rw [mul_div_assoc', div_lt_div_iff_of_pos_right hL] at hu2
  nlinarith

/-- **The map of the circles of a grid on the torus is the square lattice.** -/
noncomputable def gridDrawing : (CurveMapSanity.grid L).Drawing Surface.torusOrientation
    (fun (y : ZMod L) z => (z, ZMod.toCircle y)) (fun (x : ZMod L) w => (ZMod.toCircle x, w)) where
  isSuturedDiagram := isSuturedDiagram_grid L
  circle d := ![.inl d.2.1, .inr d.1, .inl d.2.1, .inr d.1] d.2.2
  start d := ![ZMod.toCircle d.1, ZMod.toCircle d.2.1, ZMod.toCircle d.1, ZMod.toCircle d.2.1] d.2.2
  sign d := ![1, 1, -1, -1] d.2.2
  injective := by
    rintro ⟨x, y, k⟩ ⟨x', y', k'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    fin_cases k <;> fin_cases k' <;> simp [ZMod.injective_toCircle.eq_iff] at h1 h2 h3 ⊢ <;>
      simp [h1, h2]
  exists_dart := by
    rintro y x s t h ε
    obtain ⟨rfl, rfl⟩ : s = ZMod.toCircle x ∧ ZMod.toCircle y = t := by
      simpa using h
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact ⟨⟨(x, y, 0), rfl, rfl, rfl⟩, (x, y, 1), rfl, rfl, rfl⟩
    · exact ⟨⟨(x, y, 2), rfl, rfl, rfl⟩, (x, y, 3), rfl, rfl, rfl⟩
  rot := by
    rintro ⟨x, y, k⟩
    fin_cases k
    · exact Surface.intersectionSign_horizontal_vertical _ _
    · exact intersectionSign_vertical_horizontal _ _
    · exact Surface.intersectionSign_horizontal_vertical _ _
    · exact intersectionSign_vertical_horizontal _ _
  flip := by
    have hθ : 0 < 2 * Real.pi / L := div_pos Real.two_pi_pos (Nat.cast_pos.2 (NeZero.pos L))
    rintro ⟨x, y, k⟩
    refine ⟨2 * Real.pi / L, hθ, ?_⟩
    have hs : ∀ d : ZMod L × ZMod L × Fin 4, ∃ a : ZMod L, ZMod.toCircle a = ![ZMod.toCircle d.1,
        ZMod.toCircle d.2.1, ZMod.toCircle d.1, ZMod.toCircle d.2.1] d.2.2 := by
      rintro ⟨x', y', k'⟩
      fin_cases k'
      exacts [⟨x', rfl⟩, ⟨y', rfl⟩, ⟨x', rfl⟩, ⟨y', rfl⟩]
    have h1 : ∀ a : ZMod L, ZMod.toCircle (a + 1) =
        ZMod.toCircle a * Circle.exp (((1 : ℤˣ) : ℤ) * (2 * Real.pi / L)) := fun a => by
      rw [toCircle_add_one]
      simp
    have h2 : ∀ a : ZMod L, ZMod.toCircle (a - 1) =
        ZMod.toCircle a * Circle.exp (((-1 : ℤˣ) : ℤ) * (2 * Real.pi / L)) := fun a => by
      rw [eq_comm, ← sub_add_cancel a 1, toCircle_add_one]
      simp
    have h3 : ∀ (a : ZMod L) (ε : ℤˣ), ∀ u ∈ Ioo 0 (2 * Real.pi / L), ∀ d : ZMod L × ZMod L × Fin 4,
        ![ZMod.toCircle d.1, ZMod.toCircle d.2.1, ZMod.toCircle d.1, ZMod.toCircle d.2.1] d.2.2 ≠
          ZMod.toCircle a * Circle.exp ((ε : ℤ) * u) := by
      intro a ε u hu d h
      obtain ⟨b, hb⟩ := hs d
      rw [← hb] at h
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact toCircle_ne L hu a b (by simpa using h)
      · exact toCircle_ne L hu b a (by rw [h]; simp)
    fin_cases k
    · exact ⟨rfl, h1 x, rfl, fun u hu d _ => h3 x 1 u hu d⟩
    · exact ⟨rfl, h1 y, rfl, fun u hu d _ => h3 y 1 u hu d⟩
    · exact ⟨rfl, h2 x, by simp; rfl, fun u hu d _ => h3 x (-1) u hu d⟩
    · exact ⟨rfl, h2 y, by simp; rfl, fun u hu d _ => h3 y (-1) u hu d⟩
  isLeft_circle := by
    rintro ⟨x, y, k⟩
    fin_cases k
    · exact iff_of_true rfl rfl
    · exact iff_of_false (by simp) (show (1 : Fin 2) ≠ 0 by decide)
    · exact iff_of_true rfl rfl
    · exact iff_of_false (by simp) (show (1 : Fin 2) ≠ 0 by decide)

/-- Equal circles have no map. -/
theorem isEmpty_drawing_equal {D V A F : Type} [Finite D] (M : CurveMap D V A F) :
    IsEmpty (M.Drawing Surface.torusOrientation (fun (_ : Fin 2) z => (z, (1 : Circle)))
      (fun (_ : Fin 2) w => ((1 : Circle), w))) :=
  ⟨fun Δ => disjoint_iff_forall_ne.1 (Δ.isSuturedDiagram.disjoint_left (zero_ne_one (α := Fin 2)))
    (mem_range_self 1) (mem_range_self 1) rfl⟩

/-- Two circles that cross twice on the sphere have another map than the circles of a grid. -/
theorem isEmpty_drawing_twoCircles : IsEmpty (CurveMapSanity.twoCircles.Drawing
    Surface.torusOrientation (fun (y : ZMod L) z => (z, ZMod.toCircle y))
      (fun (x : ZMod L) w => (ZMod.toCircle x, w))) := by
  refine ⟨fun Δ => ?_⟩
  obtain ⟨e, -⟩ := exists_equiv Δ (gridDrawing L)
  have h := Nat.card_congr e
  simp only [Nat.card_prod, Nat.card_zmod, Nat.card_fin] at h
  have h2 : L * L = 2 := by linarith
  have : L < 2 := by nlinarith
  interval_cases L <;> omega

variable {D V A F : Type} [Finite D] {M : CurveMap D V A F} (Δ : M.Drawing Surface.torusOrientation
  (fun (y : ZMod L) z => (z, ZMod.toCircle y)) (fun (x : ZMod L) w => (ZMod.toCircle x, w)))

include Δ in
/-- Every map of the circles of the grid has `L²` vertices. -/
theorem card_vertices_grid : Nat.card V = L * L := by
  obtain ⟨e, -⟩ := exists_vertex_equiv Δ
  obtain ⟨e', -⟩ := exists_vertex_equiv (gridDrawing L)
  rw [Nat.card_congr (e.trans e'.symm), Nat.card_prod, Nat.card_zmod]

/-- The dart after one to the right is one upwards. -/
theorem rot_right {d : D} {y : ZMod L} (hd : Δ.circle d = .inl y) (h : Δ.sign d = 1) :
    (∃ x, Δ.circle (M.rot d) = .inr x) ∧ Δ.sign (M.rot d) = 1 := by
  have h1 := point_rot Δ d
  have h2 := isLeft_circle_rot Δ d
  have h3 := Δ.rot d
  unfold point at h1
  rw [hd, h] at h3
  rw [hd] at h1 h2
  generalize Δ.circle (M.rot d) = c at *
  generalize Δ.start (M.rot d) = t at *
  generalize Δ.start d = s at *
  rcases c with y' | x
  · simp at h2
  · obtain ⟨rfl, rfl⟩ : ZMod.toCircle x = s ∧ t = ZMod.toCircle y := by simpa using h1
    refine ⟨⟨x, rfl⟩, ?_⟩
    have h4 := (Surface.intersectionSign_horizontal_vertical (ZMod.toCircle y)
      (ZMod.toCircle x)).symm.trans h3
    exact Units.ext (by simpa using h4.symm)

include Δ in
/-- If there are at least two circles of each family, no edge is a loop. -/
theorem vert_flip_ne (hL : 1 < L) (d : D) : M.vert (M.flip d) ≠ M.vert d := by
  obtain ⟨e, he⟩ := exists_equiv Δ (gridDrawing L)
  intro h
  obtain ⟨n, hn⟩ := ((M.vert_eq_iff _ _).1 h).symm.exists_nat_pow_eq
  have h1 : ∀ n : ℕ, e ((M.rot ^ n) d) = ((CurveMapSanity.grid L).rot ^ n) (e d) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, (he _).1, ih]
  have h2 : (CurveMapSanity.grid L).vert (e d) =
      (CurveMapSanity.grid L).vert ((CurveMapSanity.grid L).flip (e d)) :=
    ((CurveMapSanity.grid L).vert_eq_iff _ _).2 ⟨n, by rw [zpow_natCast, ← h1, hn, (he d).2.1]⟩
  have : Fact (1 < L) := ⟨hL⟩
  generalize e d = d' at h2
  obtain ⟨x, y, k⟩ := d'
  fin_cases k
  · exact one_ne_zero (left_eq_add.1 (congrArg Prod.fst h2))
  · exact one_ne_zero (left_eq_add.1 (congrArg Prod.snd h2))
  · exact one_ne_zero (sub_eq_self.1 (congrArg Prod.fst h2).symm)
  · exact one_ne_zero (sub_eq_self.1 (congrArg Prod.snd h2).symm)

end Torus

end Published2.CurveMapDrawingSanity
