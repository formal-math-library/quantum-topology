/-
Barriers of the opened pieces and the conditions on a field of a diagram.
-/
import Canon.Trisection.Proofs.Node.FaceField

/-!
# The conditions on the field of a diagram

Inside each opened piece a function `u`, which tends to zero at the frontier, and a barrier `B`
with finitely many critical points rise in a common direction near the frontier.  A field is fitted
to such barriers, a cut and a field of the face when it rises the cut on a band above its level,
leaves the first piece, enters the other two, rises or falls the barriers deep inside and
continues the field of the face.

## Main definitions

* `HandleCalculus.IsBarrierSystem`: the barriers of the three pieces below a band of the cut.
* `HandleCalculus.IsFittedField`: the conditions on the field.

## Main results

* `HandleCalculus.IsFittedField.eq_zero_cases`: where such a field vanishes.
-/

open Set Filter Metric Topology Function
open Canon (IsLinearZero IsLinearChart IsNondegenerateCriticalPoint linField differential)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}

/-- The functions `u c` tend to zero at the frontier of the pieces and with the barriers `B c`,
whose critical points are `S c`, rise in a common direction where `u c` is at most `ε c`; deep in
the second and third piece the cut `τ` exceeds `δ`. -/
structure IsBarrierSystem (T : Trisection.Diagram) {X : Manifold.OrientedManifold.{0} (𝓡 4)}
    (Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier)
    (piece : Fin 3 → Set X.carrier) (τ : X.carrier → ℝ) (δ : ℝ) (u B : Fin 3 → X.carrier → ℝ)
    (ε : Fin 3 → ℝ) (S : Fin 3 → Finset X.carrier) : Prop where
  /-- The band of the cut is not empty. -/
  pos : 0 < δ
  /-- The bands of the pieces are not empty. -/
  pos_width : ∀ c, 0 < ε c
  /-- The functions are smooth inside the pieces. -/
  contMDiffOn_depth : ∀ c, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (u c) (interior (openedPart Φ piece c))
  /-- So are the barriers. -/
  contMDiffOn_barrier : ∀ c, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (B c) (interior (openedPart Φ piece c))
  /-- The functions are positive. -/
  depth_pos : ∀ c, ∀ y ∈ interior (openedPart Φ piece c), 0 < u c y
  /-- They tend to zero at the frontier. -/
  isClosed_deep : ∀ c a, 0 < a →
    IsClosed {y | y ∈ interior (openedPart Φ piece c) ∧ a ≤ u c y}
  /-- The critical points of the barriers are among `S c`. -/
  critical : ∀ c, ∀ y ∈ interior (openedPart Φ piece c),
    differential (𝓡 4) 𝓘(ℝ, ℝ) (B c) y = 0 → y ∈ S c
  /-- These are deep, non-degenerate and have linear fields along which the barrier rises. -/
  saddle : ∀ c, ∀ z ∈ S c, z ∈ interior (openedPart Φ piece c) ∧ ε c < u c z ∧
    IsNondegenerateCriticalPoint (𝓡 4) (B c) z ∧
    ∃ i, i ≤ 1 ∧ ∃ (W : Set X.carrier) (L : X.carrier → EuclideanSpace ℝ (Fin 4)),
      IsOpen W ∧ z ∈ W ∧ W ⊆ interior (openedPart Φ piece c) ∧
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun y => (⟨y, L y⟩ : TangentBundle (𝓡 4) X.carrier)) W ∧
      IsLinearZero L z i ∧ ∀ y ∈ W, y ≠ z → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (B c) y (L y)
  /-- In the bands the function falls along a vector along which the barrier rises. -/
  band : ∀ c, ∀ y ∈ interior (openedPart Φ piece c), u c y ≤ ε c →
    ∃ v, differential (𝓡 4) 𝓘(ℝ, ℝ) (u c) y v < 0 ∧ 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (B c) y v
  /-- Deep in the second and third piece the cut exceeds the band. -/
  lt_cut : ∀ c, c ≠ 0 → ∀ y ∈ interior (openedPart Φ piece c), ε c / 2 ≤ u c y → δ < τ y

/-- The field `Z` is fitted to the cut `τ` with the band `δ`, to the barriers and to the field `V`
of the side `A` with the rising function of the face. -/
structure IsFittedField (T : Trisection.Diagram) {X : Manifold.OrientedManifold.{0} (𝓡 4)}
    (Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier)
    (piece : Fin 3 → Set X.carrier) (τ : X.carrier → ℝ) (δ : ℝ) (u B : Fin 3 → X.carrier → ℝ)
    (ε : Fin 3 → ℝ) (S : Fin 3 → Finset X.carrier)
    (A : Set (PieceSplitting.boundary (T.k 1)).carrier)
    (J : (PieceSplitting.boundary (T.k 1)).carrier → X.carrier)
    (V : (PieceSplitting.boundary (T.k 1)).carrier → EuclideanSpace ℝ (Fin 3))
    (Z : X.carrier → EuclideanSpace ℝ (Fin 4)) : Prop where
  /-- The field is smooth. -/
  contMDiff_field :
    ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 4) X.carrier)
  /-- It rises the cut on the band above the level. -/
  level : ∀ y, 0 ≤ τ y → τ y ≤ δ → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) τ y (Z y)
  /-- It leaves the first piece. -/
  leave : ∀ y ∈ interior (openedPart Φ piece 0), u 0 y ≤ ε 0 →
    differential (𝓡 4) 𝓘(ℝ, ℝ) (u 0) y (Z y) < 0
  /-- It rises the barrier of the first piece. -/
  rise : ∀ y ∈ interior (openedPart Φ piece 0), ε 0 / 2 ≤ u 0 y → y ∉ S 0 →
    0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (B 0) y (Z y)
  /-- It enters the other pieces. -/
  enter : ∀ c, c ≠ 0 → ∀ y ∈ interior (openedPart Φ piece c), u c y ≤ ε c → δ ≤ τ y →
    0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (u c) y (Z y)
  /-- It falls their barriers. -/
  fall : ∀ c, c ≠ 0 → ∀ y ∈ interior (openedPart Φ piece c), ε c / 2 ≤ u c y → y ∉ S c →
    differential (𝓡 4) 𝓘(ℝ, ℝ) (B c) y (Z y) < 0
  /-- At the critical points in the first piece it has zeros of index at most one. -/
  low : ∀ z ∈ S 0, ∃ i, i ≤ 1 ∧ IsLinearZero Z z i
  /-- At those in the others zeros of index at least three. -/
  high : ∀ c, c ≠ 0 → ∀ z ∈ S c, ∃ i, 3 ≤ i ∧ IsLinearZero Z z i
  /-- On the face it is the field of the face. -/
  apply_face : ∀ y ∈ A, Z (J y) = mfderiv (𝓡 3) (𝓡 4) J y (V y)
  /-- At the zeros of that field, which lie past the band, it is linear across the face. -/
  saddle : ∀ y ∈ A, V y = 0 → δ < τ (J y) ∧ ∃ i χ, (i = 2 ∨ i = 3) ∧
    IsLinearChart V y i χ ∧ ∃ θ : EuclideanSpace ℝ (Fin 3) × ℝ → X.carrier,
      IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡 4) ∞ θ 0 ∧ θ 0 = J y ∧
        (∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), θ (v, 0) = J (χ.symm v)) ∧
        (∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin 3) × ℝ),
          θ z ∈ J '' A ↔ z.2 = 0 ∧ χ.symm z.1 ∈ A) ∧
        ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin 3) × ℝ),
          Z (θ z) = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡 4) θ z (linField i z.1, z.2)

variable {Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier}
  {piece : Fin 3 → Set X.carrier} {τ : X.carrier → ℝ} {δ : ℝ} {u B : Fin 3 → X.carrier → ℝ}
  {ε : Fin 3 → ℝ} {S : Fin 3 → Finset X.carrier}
  {c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → (PieceSplitting.boundary (T.k 1)).carrier}
  {A U : Set (PieceSplitting.boundary (T.k 1)).carrier}
  {J : (PieceSplitting.boundary (T.k 1)).carrier → X.carrier}
  {V : (PieceSplitting.boundary (T.k 1)).carrier → EuclideanSpace ℝ (Fin 3)}
  {Z : X.carrier → EuclideanSpace ℝ (Fin 4)}

/-- A point above the level is inside the second or third piece or on the face. -/
theorem IsFaceMap.cases_of_cut_pos (hJ : IsFaceMap T Φ piece c A U J)
    (h : IsDiagramTube T X Φ piece) (hle : ∀ y, τ y ≤ 0 ↔ y ∈ openedPart Φ piece 0) {y : X.carrier}
    (hy : 0 < τ y) :
    (∃ d, d ≠ 0 ∧ y ∈ interior (openedPart Φ piece d)) ∨ y ∈ J '' A := by
  have h0 : y ∉ openedPart Φ piece 0 := fun h' => ((hle y).2 h').not_gt hy
  by_cases hy1 : y ∈ openedPart Φ piece 1
  · by_cases hy2 : y ∈ openedPart Φ piece 2
    · exact Or.inr (hJ.image_eq ▸ ⟨hy1, hy2⟩)
    · refine Or.inl ⟨1, by decide, interior_maximal (fun z hz => ?_)
        ((h.isClosed_openedPart 0).union (h.isClosed_openedPart 2)).isOpen_compl
        (by rintro (h' | h') <;> contradiction : y ∈ (openedPart Φ piece 0 ∪ openedPart Φ piece 2)ᶜ)⟩
      obtain ⟨d, hd⟩ := mem_iUnion.1 (h.iUnion_openedPart.ge (mem_univ z))
      fin_cases d
      exacts [absurd (Or.inl hd) hz, hd, absurd (Or.inr hd) hz]
  · refine Or.inl ⟨2, by decide, interior_maximal (fun z hz => ?_)
      ((h.isClosed_openedPart 0).union (h.isClosed_openedPart 1)).isOpen_compl
      (by rintro (h' | h') <;> contradiction : y ∈ (openedPart Φ piece 0 ∪ openedPart Φ piece 1)ᶜ)⟩
    obtain ⟨d, hd⟩ := mem_iUnion.1 (h.iUnion_openedPart.ge (mem_univ z))
    fin_cases d
    exacts [absurd (Or.inl hd) hz, absurd (Or.inr hd) hz, hd]

/-- A fitted field vanishes only at the critical points of the barriers and at the zeros of the
field of the face. -/
theorem IsFittedField.eq_zero_cases
    (hZ : IsFittedField T Φ piece τ δ u B ε S A J V Z) (hB : IsBarrierSystem T Φ piece τ δ u B ε S)
    (hJ : IsFaceMap T Φ piece c A U J) (h : IsDiagramTube T X Φ piece)
    (hle : ∀ y, τ y ≤ 0 ↔ y ∈ openedPart Φ piece 0)
    (hlt : ∀ y, τ y < 0 ↔ y ∈ interior (openedPart Φ piece 0)) {y : X.carrier} (hy : Z y = 0) :
    (∃ d, y ∈ S d) ∨ ∃ y' ∈ A, J y' = y ∧ V y' = 0 := by
  have hno : ∀ (g : X.carrier → ℝ), ¬ 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) g y (Z y) ∧
      ¬ differential (𝓡 4) 𝓘(ℝ, ℝ) g y (Z y) < 0 := fun g => by rw [hy, map_zero]; simp
  rcases lt_or_ge (τ y) 0 with hneg | hnn
  · have hi := (hlt y).1 hneg
    refine Or.inl ⟨0, by_contra fun hS => ?_⟩
    rcases le_or_gt (u 0 y) (ε 0) with h1 | h1
    · exact (hno _).2 (hZ.leave y hi h1)
    · exact (hno _).1 (hZ.rise y hi (by linarith [hB.pos_width 0]) hS)
  have hband : δ < τ y := not_le.1 fun hle' => (hno _).1 (hZ.level y hnn hle')
  rcases hJ.cases_of_cut_pos h hle (hB.pos.trans hband) with ⟨d, hd, hi⟩ | ⟨y', hy', rfl⟩
  · refine Or.inl ⟨d, by_contra fun hS => ?_⟩
    rcases le_or_gt (u d y) (ε d) with h1 | h1
    · exact (hno _).1 (hZ.enter d hd y hi h1 hband.le)
    · exact (hno _).2 (hZ.fall d hd y hi (by linarith [hB.pos_width d]) hS)
  · rw [hZ.apply_face y' hy'] at hy
    exact Or.inr ⟨y', hy', rfl, hJ.injective_mfderiv y' (hJ.subset hy')
      (hy.trans (map_zero _).symm)⟩

end HandleCalculus

end
