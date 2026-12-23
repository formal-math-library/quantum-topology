/-
Tests of flat normal discs and flat normal surfaces.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.FlatSurface
import Canon.NormalSurfaces.Counting.Sanity
import Canon.Published3.NormalSurface.FlatSurface
import Mathlib.Analysis.Convex.Basic

/-!
# Tests of flat normal surfaces

Flat normal discs are convex normal discs.  In every space glued from tetrahedra the links of all
corners together are a flat normal surface, and every flat normal surface is a normal surface with
the same coordinates, which it determines and which satisfy Haken's conditions.
-/

namespace Published3.FlatSurfaceSanity

open NormalSurface NormalSurfaces Set

/-! ### Discs -/

variable {P : Finset (Fin 4)} {D : Set (stdSimplex ℝ (Fin 4))}

/-- A flat normal disc is a normal disc, in general a curved one, that separates the same
corners. -/
theorem isDiscSeparating (h : IsFlatNormalDisc P D) : IsDiscSeparating P D := by
  obtain ⟨c, hneg, hpos, rfl⟩ := h
  exact ⟨Homeomorph.refl _, c, isFacePreserving_refl, hneg, hpos, by simp⟩

/-- The normal discs that separate the corners in `P` are the images of the flat ones under the
homeomorphisms of the tetrahedron that keep every face. -/
theorem isDiscSeparating_iff : IsDiscSeparating P D ↔
    ∃ φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4), IsFacePreserving φ ∧
      ∃ D₀, IsFlatNormalDisc P D₀ ∧ D = φ '' D₀ :=
  ⟨fun ⟨φ, c, hφ, hneg, hpos, h⟩ => ⟨φ, hφ, _, ⟨c, hneg, hpos, rfl⟩, h⟩,
    fun ⟨φ, hφ, _, ⟨c, hneg, hpos, rfl⟩, h⟩ => ⟨φ, c, hφ, hneg, hpos, h⟩⟩

/-- An affine function that is positive at the corners is positive. -/
theorem affineValue_pos {c : Fin 4 → ℝ} (hc : ∀ b, 0 < c b) (y : stdSimplex ℝ (Fin 4)) :
    0 < affineValue c y := by
  have h0 : ∀ b, 0 ≤ (y : Fin 4 → ℝ) b := y.2.1
  have h1 : ∑ b, (y : Fin 4 → ℝ) b = 1 := y.2.2
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
  exact Finset.sum_pos' (fun b _ => mul_nonneg (hc b).le (h0 b))
    ⟨b, Finset.mem_univ b, mul_pos (hc b) ((h0 b).lt_of_ne' hb)⟩

/-- No disc separates all corners from none. -/
theorem eq_empty (h : IsFlatNormalDisc ∅ D) : D = ∅ := by
  obtain ⟨c, -, hc, rfl⟩ := h
  exact eq_empty_of_forall_notMem fun y hy => (affineValue_pos (fun b => hc b (by simp)) y).ne' hy

/-- Value: the points whose coordinate at the corner `a` is `s` are a flat triangle at this
corner. -/
theorem corner (a : Fin 4) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    IsFlatNormalDisc {a} {y | (y : Fin 4 → ℝ) a = s} := by
  refine ⟨fun i => if i = a then s - 1 else s, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · simp only [if_pos (Finset.mem_singleton.1 hi)]
    linarith
  · simpa only [if_neg fun h => hi (Finset.mem_singleton.2 h)]
  · ext y
    have hy : ∑ i, (y : Fin 4 → ℝ) i = 1 := y.2.2
    have : affineValue (fun i => if i = a then s - 1 else s) y = s - (y : Fin 4 → ℝ) a := by
      have : ∀ i, (if i = a then s - 1 else s) * (y : Fin 4 → ℝ) i =
          s * (y : Fin 4 → ℝ) i - if i = a then (y : Fin 4 → ℝ) i else 0 := by
        intro i
        split <;> ring
      rw [affineValue, Finset.sum_congr rfl fun i _ => this i, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hy, Finset.sum_ite_eq' Finset.univ a]
      simp
    simp only [mem_ofPred_eq, this]
    constructor <;> intro h <;> linarith

/-- Value: the points where the coordinates at the corners `0` and `1` have the sum `1 / 2` are a
flat square. -/
theorem square : IsFlatNormalDisc {0, 1}
    {y | (y : Fin 4 → ℝ) 0 + (y : Fin 4 → ℝ) 1 = 1 / 2} := by
  refine ⟨![-1, -1, 1, 1], fun i hi => ?_, fun i hi => ?_, ?_⟩
  · fin_cases i <;> simp at hi ⊢
  · fin_cases i <;> simp at hi ⊢
  · ext y
    have hy : ∑ i, (y : Fin 4 → ℝ) i = 1 := y.2.2
    rw [Fin.sum_univ_four] at hy
    simp only [mem_ofPred_eq, affineValue, Fin.sum_univ_four, Matrix.cons_val]
    constructor <;> intro h <;> linarith

/-- A flat normal disc is convex. -/
theorem convex (h : IsFlatNormalDisc P D) : Convex ℝ ((↑) '' D : Set (Fin 4 → ℝ)) := by
  obtain ⟨c, -, -, rfl⟩ := h
  have : ((↑) '' {y : stdSimplex ℝ (Fin 4) | affineValue c y = 0} : Set (Fin 4 → ℝ)) =
      stdSimplex ℝ (Fin 4) ∩ {y | ∑ i, c i * y i = 0} := by
    ext y
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · exact fun hy => ⟨⟨y, hy.1⟩, hy.2, rfl⟩
  rw [this]
  refine (convex_stdSimplex ℝ (Fin 4)).inter fun x hx y hy a b _ _ _ => ?_
  simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  calc ∑ i, c i * (a * x i + b * y i) = a * ∑ i, c i * x i + b * ∑ i, c i * y i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [hx, hy]; simp

/-- A flat normal disc meets an edge in one point when it separates its ends. -/
theorem existsUnique_edge (h : IsFlatNormalDisc P D) {a b : Fin 4} (ha : a ∈ P) (hb : b ∉ P) :
    ∃! y, y ∈ D ∩ edgeOf a b := by
  have hab : a ≠ b := fun e => hb (e ▸ ha)
  have hD := isDiscSeparating h
  obtain ⟨y, hy⟩ := (hD.inter_edgeOf_nonempty_iff hab).2 (by simp [ha, hb])
  exact ⟨y, hy, fun z hz => (hD.isNormalDisc ⟨a, ha⟩ fun e => hb (e ▸ Finset.mem_univ b)
    ).inter_edgeOf_subsingleton hab hz hy⟩

/-- The curved triangle at the corner `0` on which the square root of the coordinate there is the
sum of the other three square roots is not flat. -/
theorem not_curved : ¬ IsFlatNormalDisc {0} {y | √((y : Fin 4 → ℝ) 0) =
    √((y : Fin 4 → ℝ) 1) + √((y : Fin 4 → ℝ) 2) + √((y : Fin 4 → ℝ) 3)} := by
  rintro ⟨c, -, hc, h⟩
  have key : ∀ y : Fin 4 → ℝ, (∀ i, 0 ≤ y i) → y 0 + y 1 + y 2 + y 3 = 1 →
      √(y 0) = √(y 1) + √(y 2) + √(y 3) → c 0 * y 0 + c 1 * y 1 + c 2 * y 2 + c 3 * y 3 = 0 := by
    intro y h0 h1 hy
    have hm : y ∈ stdSimplex ℝ (Fin 4) := ⟨h0, by rwa [Fin.sum_univ_four]⟩
    have : affineValue c ⟨y, hm⟩ = 0 := (Set.ext_iff.1 h ⟨y, hm⟩).1 hy
    rwa [affineValue, Fin.sum_univ_four] at this
  have h1 := key ![1 / 2, 1 / 2, 0, 0] (fun i => by fin_cases i <;> simp) (by simp; norm_num)
    (by simp)
  have h2 := key ![1 / 2, 0, 1 / 2, 0] (fun i => by fin_cases i <;> simp) (by simp; norm_num)
    (by simp)
  have h3 := key ![4 / 6, 1 / 6, 1 / 6, 0] (fun i => by fin_cases i <;> norm_num)
    (by simp; norm_num) (by
      have : √(4 / 6) = 2 * √(1 / 6) := by
        rw [show (4 / 6 : ℝ) = 2 ^ 2 * (1 / 6) by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
      simp only [Matrix.cons_val, Real.sqrt_zero]
      linarith)
  have h0 := hc 1 (by decide)
  simp only [Matrix.cons_val] at h1 h2 h3
  linarith

/-! ### Surfaces -/

variable {n : ℕ} {G : PartialGluing n} {S : Set G.space} {x y : Fin n × Fin 7 → ℕ}

/-- A flat normal surface is a normal surface with the same coordinates. -/
theorem hasNormalCoordinates (h : IsFlatNormalSurface G S x) : HasNormalCoordinates G S x :=
  fun t => (h t).imp fun _ hD => ⟨fun p => isDiscSeparating (hD.1 p), hD.2⟩

/-- A flat normal surface determines its coordinates. -/
theorem unique (hx : IsFlatNormalSurface G S x) (hy : IsFlatNormalSurface G S y) : x = y :=
  CountingSanity.hasNormalCoordinates_unique (hasNormalCoordinates hx) (hasNormalCoordinates hy)

/-- Value: in every glued space the points that have the coordinate `3 / 4` at some corner are a
flat normal surface, made of the links of the corners.  It has one triangle at every corner of every
tetrahedron and no squares. -/
theorem cornerLinks (G : PartialGluing n) : IsFlatNormalSurface G
    {q | ∃ t y a, Quot.mk G.Glued ⟨t, y⟩ = q ∧ (y : Fin 4 → ℝ) a = 3 / 4}
    fun p => if p.2.val < 4 then 1 else 0 := by
  intro t
  have hk : ∀ p : Σ k : Fin 7, Fin (if k.val < 4 then 1 else 0), p.1.val < 4 := fun p => by
    by_contra h
    exact (if_neg h ▸ p.2).elim0
  refine ⟨fun p => {y | (y : Fin 4 → ℝ) ⟨p.1, hk p⟩ = 3 / 4}, fun p => ?_, fun p q hpq => ?_, ?_⟩
  · have : discSide p.1 = {⟨p.1, hk p⟩} :=
      (by decide : ∀ b : Fin 4, discSide (b.castLE (Nat.le_add_right 4 3)) = {b}) ⟨p.1, hk p⟩
    exact this ▸ corner _ (by norm_num) (by norm_num)
  · refine Set.disjoint_left.2 fun y (h1 : _ = _) (h2 : _ = _) => hpq ?_
    have h : p.1 = q.1 := by
      by_contra h
      have h3 : (y : Fin 4 → ℝ) _ + (y : Fin 4 → ℝ) _ ≤ ∑ i, (y : Fin 4 → ℝ) i :=
        Finset.add_le_sum (fun i _ => y.2.1 i) (Finset.mem_univ (⟨p.1, hk p⟩ : Fin 4))
          (Finset.mem_univ ⟨q.1, hk q⟩) fun e => h (Fin.ext (Fin.mk.inj e))
      have h4 : ∑ i, (y : Fin 4 → ℝ) i = 1 := y.2.2
      linarith
    obtain ⟨k, i⟩ := p
    obtain ⟨l, j⟩ := q
    obtain rfl : k = l := h
    have := hk ⟨k, i⟩
    have : Subsingleton (Fin (if k.val < 4 then 1 else 0)) := by
      rw [if_pos this]
      infer_instance
    rw [Subsingleton.elim i j]
  · have hinv : ∀ x y : Σ _ : Fin n, stdSimplex ℝ (Fin 4), G.Glued x y →
        (∃ a, (x.2 : Fin 4 → ℝ) a = 3 / 4) = ∃ a, (y.2 : Fin 4 → ℝ) a = 3 / 4 := by
      rintro x y ⟨-, -, σ, -, -, -, h⟩
      exact propext (σ.exists_congr fun a => by rw [h])
    ext y
    rw [mem_iUnion]
    constructor
    · rintro ⟨t', y', b, h, hb⟩
      obtain ⟨a, ha⟩ := (congrArg (Quot.lift (fun x : Σ _ : Fin n, stdSimplex ℝ (Fin 4) =>
        ∃ a, (x.2 : Fin 4 → ℝ) a = 3 / 4) hinv) h).mp ⟨b, hb⟩
      exact ⟨⟨a.castLE (by norm_num), ⟨0, by simp⟩⟩, ha⟩
    · exact fun ⟨p, hp⟩ => ⟨t, y, _, rfl, hp⟩

/-- In a tetrahedron that carries a single disc a flat normal surface is convex. -/
theorem convex_of_sum_eq_one (h : IsFlatNormalSurface G S x) {t : Fin n}
    (ht : ∑ k, x (t, k) = 1) :
    Convex ℝ ((↑) '' {y : stdSimplex ℝ (Fin 4) | Quot.mk G.Glued ⟨t, y⟩ ∈ S} :
      Set (Fin 4 → ℝ)) := by
  obtain ⟨D, hD, -, hS⟩ := h t
  obtain ⟨p, hp⟩ := Fintype.card_eq_one_iff.1 (by simpa using ht :
    Fintype.card (Σ k : Fin 7, Fin (x (t, k))) = 1)
  have : ⋃ q, D q = D p := subset_antisymm (iUnion_subset fun q => (hp q ▸ subset_rfl))
    (subset_iUnion D p)
  rw [hS, this]
  exact convex (hD p)

/-- The flat discs with numbered levels are flat normal discs of their types. -/
theorem isFlatNormalDisc_flatPiece {τ : Type} {g : TetrahedralGluing τ} {z : τ × Fin 10 → ℕ}
    (hz : IsFlatCoordinates g z) {t : τ} {k : Fin 7} {j : ℕ}
    (hj : j < z (t, k.castLE (by norm_num))) :
    IsFlatNormalDisc (discSide k) (flatPiece z t k j) := by
  have hsum : ∀ (f : Fin 4 → ℝ) (y : stdSimplex ℝ (Fin 4)),
      affineValue (fun b => f b - (j + 1)) y = ∑ b, (y : Fin 4 → ℝ) b * f b - (j + 1) := by
    intro f y
    have hy : ∑ i, (y : Fin 4 → ℝ) i = 1 := y.2.2
    simp only [affineValue, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hy, mul_one]
    exact congrArg (· - _) (Finset.sum_congr rfl fun b _ => mul_comm _ _)
  have h0 : (0 : ℝ) ≤ j := j.cast_nonneg
  obtain ⟨k, hk7⟩ := k
  by_cases hk : k < 4
  · obtain ⟨a, rfl⟩ : ∃ a : Fin 4, a.val = k := ⟨⟨k, hk⟩, rfl⟩
    have hside : ∀ b, b ∈ discSide ⟨a.val, hk7⟩ ↔ b = a := fun b =>
      (by decide : ∀ a b : Fin 4, b ∈ discSide (a.castLE (Nat.le_add_right 4 3)) ↔ b = a) a b
    refine ⟨fun b => (edgeGaps z t a b : ℝ) - (j + 1), fun b hb => ?_, fun b hb => ?_, ?_⟩
    · simp only [(hside b).1 hb, edgeGaps_self]
      push_cast
      linarith
    · have hj' : j < triangles z t a := hj
      have hab : a ≠ b := fun e => hb ((hside b).2 e.symm)
      have : j + 1 < edgeGaps z t a b := by
        rw [hz.edgeGaps_eq hab]
        omega
      have : ((j + 1 : ℕ) : ℝ) < edgeGaps z t a b := Nat.cast_lt.2 this
      push_cast at this
      linarith
    · ext y
      rw [mem_ofPred_eq, hsum, sub_eq_zero, mem_flatPiece_iff, discLevel, dif_pos hk, cornerLevel]
  · obtain ⟨l, rfl⟩ : ∃ l : Fin 3, l.val + 4 = k := ⟨⟨k - 4, by omega⟩, by simp; omega⟩
    have hside : ∀ b, b ∈ discSide ⟨l.val + 4, hk7⟩ ↔ IsNearSide l b := fun b =>
      (by decide : ∀ (l : Fin 3) (b : Fin 4),
        b ∈ discSide ⟨l.val + 4, Nat.add_lt_add_right l.isLt 4⟩ ↔ IsNearSide l b) l b
    have hj' : (j : ℝ) + 1 ≤ squares z t l := by exact_mod_cast Nat.succ_le_of_lt hj
    have hpos : ∀ b, (0 : ℝ) ≤ triangles z t b := fun b => Nat.cast_nonneg _
    refine ⟨fun b => (if IsNearSide l b then -(triangles z t b : ℝ)
      else triangles z t b + squares z t l + 1) - (j + 1), fun b hb => ?_, fun b hb => ?_, ?_⟩
    · simp only [if_pos ((hside b).1 hb)]
      linarith [hpos b]
    · simp only [if_neg fun h => hb ((hside b).2 h)]
      linarith [hpos b]
    · ext y
      rw [mem_ofPred_eq, hsum, sub_eq_zero, mem_flatPiece_iff, discLevel, dif_neg hk, squareLevel]
      simp only [Nat.add_sub_cancel]

/-- **Existence.**  To every normal surface there is a flat one with the same coordinates. -/
theorem exists_iff_exists_hasNormalCoordinates :
    (∃ S, IsFlatNormalSurface G S x) ↔ ∃ S, HasNormalCoordinates G S x := by
  refine ⟨fun ⟨S, h⟩ => ⟨S, hasNormalCoordinates h⟩, fun ⟨S, h⟩ => ?_⟩
  let z : Fin n × Fin 10 → ℕ := fun p => if h : p.2.val < 7 then x (p.1, ⟨p.2.val, h⟩) else 0
  have h8 : ∀ t k, 7 ≤ (k : Fin 10).val → z (t, k) = 0 := fun _ k hk =>
    dif_neg (Nat.not_lt.2 hk)
  have hx : ∀ t (k : Fin 7), z (t, k.castLE (by norm_num)) = x (t, k) := fun t k => by simp [z]
  have hd := hasPieceCoordinates_foldMap_preimage G
    ((CountingSanity.hasNormalCoordinates_iff_forall_pieces z h8).1
      (CountingSanity.HasNormalCoordinates.congr h fun p => (hx p.1 p.2).symm))
  have hz : IsFlatCoordinates (mirrorDouble G) (mirrorCoordinates z) :=
    ⟨(mirrorDouble G).arcSum_eq_of_hasPieceCoordinates hd,
      TetrahedralGluing.HasPieceCoordinates.isCompatible (mirrorDouble G) hd fun t => by
        simp [mirrorCoordinates, fun j : Fin 3 => h8 t.1 (j.natAdd 7) (by simp)],
      fun p k hk => h8 p.1 k hk⟩
  have hj : ∀ t (p : Σ k : Fin 7, Fin (x (t, k))),
      p.2.val < mirrorCoordinates z ((t, false), p.1.castLE (by norm_num)) := fun t p =>
    p.2.isLt.trans_eq (hx t p.1).symm
  refine ⟨mirrorInclusion G false ⁻¹' flatSurface (mirrorCoordinates z) (mirrorDouble G),
    fun t => ⟨fun p => flatPiece (mirrorCoordinates z) (t, false) p.1 p.2,
      fun p => isFlatNormalDisc_flatPiece hz (hj t p), fun p q hpq => ?_, ?_⟩⟩
  · refine hz.disjoint_flatPiece (hj t p) (hj t q) fun e => hpq ?_
    obtain ⟨k, i⟩ := p
    obtain ⟨l, j⟩ := q
    obtain ⟨rfl, e⟩ : k = l ∧ i.val = j.val := e
    exact congrArg _ (Fin.ext e)
  · refine (hz.tetrahedronPart_flatSurface (t, false)).trans ?_
    rw [flatBand_singleton]
    ext y
    simp only [mem_iUnion]
    exact ⟨fun ⟨k, j, hj, hy⟩ => ⟨⟨k, ⟨j, hj.trans_eq (hx t k)⟩⟩, hy⟩,
      fun ⟨p, hp⟩ => ⟨p.1, p.2, hj t p, hp⟩⟩

/-- A vector is that of a flat normal surface exactly when it satisfies Haken's conditions: the
discs of glued faces match, and no tetrahedron has two types of squares. -/
theorem exists_iff :
    (∃ S, IsFlatNormalSurface G S x) ↔ SatisfiesMatching G x ∧ HasOneSquareType x :=
  exists_iff_exists_hasNormalCoordinates.trans (CountingSanity.exists_hasNormalCoordinates_iff G x)

end Published3.FlatSurfaceSanity
