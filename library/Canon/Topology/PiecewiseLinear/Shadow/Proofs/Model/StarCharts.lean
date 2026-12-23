/-
A star of half lines over the plane in normal form, and the pieces of a shadow over it.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.PlaneMoves

/-!
# Stars over the plane and the pieces of a shadow over them

A star is a finite union of half lines from one point of `ℝ² × ℝ`, none of them vertical and no
two over one half line of the plane.  With one, two or three of them a PL homeomorphism of the
plane and a piecewise affine height make it the graph of that height over a normal form.

Over a set `L` of `ℝ² × ℝ` the piece of a shadow consists of the wall between the plane and `L`
in `w = 0` and of the collar over `L` up to a given level.

## Main definitions and results

* `HandleCalculus.Shadow.star`, `HandleCalculus.Shadow.IsStarChart`: stars and their normal form.
* `HandleCalculus.Shadow.exists_isStarChart_half`, `exists_isStarChart_line`,
  `exists_isStarChart_triple`: existence.
* `HandleCalculus.Shadow.pieceOver`: the piece over a set.
-/

noncomputable section

open Set Function Topology Canon Canon.Ends

namespace HandleCalculus.Shadow

/-- The first two coordinates of a point of `ℝ⁴`. -/
def planePos (y : Fin 4 → ℝ) : ℝ × ℝ := (y 0, y 1)

/-- The number `h` lies between `0` and `r`. -/
def IsBetweenZero (r h : ℝ) : Prop := (0 ≤ h ∧ h ≤ r) ∨ (r ≤ h ∧ h ≤ 0)

/-- The piece of a shadow over the lifted set `L`: the wall between the plane and `L`, and the
collar over `L` up to the level `τ`. -/
def pieceOver (L : Set ((ℝ × ℝ) × ℝ)) (τ : ℝ) : Set (Fin 4 → ℝ) :=
  {y | ∃ h : ℝ, (planePos y, h) ∈ L ∧
    ((y 3 = 0 ∧ IsBetweenZero h (y 2)) ∨ (y 2 = h ∧ 0 ≤ y 3 ∧ y 3 ≤ τ))}

/-- The half lines from `c` in the directions in `D`. -/
def star (c : (ℝ × ℝ) × ℝ) (D : Set ((ℝ × ℝ) × ℝ)) : Set ((ℝ × ℝ) × ℝ) :=
  {p | ∃ δ ∈ D, ∃ t : ℝ, 0 ≤ t ∧ c + t • δ = p}

/-- In the coordinates `φ` of the plane the star is the graph of `κ`, raised to `c`, over `G`. -/
structure IsStarChart (c : (ℝ × ℝ) × ℝ) (D : Set ((ℝ × ℝ) × ℝ)) (φ : (ℝ × ℝ) ≃ (ℝ × ℝ))
    (κ : ℝ × ℝ → ℝ) (G : Set (ℝ × ℝ)) : Prop where
  isPlaneAut : IsPlaneAut φ
  height_pa : IsPiecewiseAffineOn κ univ
  height_zero : κ 0 = 0
  mem_iff : ∀ p : (ℝ × ℝ) × ℝ, p ∈ star c D ↔
    φ (p.1 - c.1) ∈ G ∧ p.2 = c.2 + κ (φ (p.1 - c.1))

/-- One half line of a star in a chart of the plane. -/
theorem mem_star_singleton_iff {c δ : (ℝ × ℝ) × ℝ} {φ : (ℝ × ℝ) ≃ (ℝ × ℝ)} (hφ : IsPlaneAut φ)
    {v : ℝ × ℝ} (hv : φ δ.1 = v) {κ : ℝ × ℝ → ℝ} (hκ : ∀ t : ℝ, 0 ≤ t → κ (t • v) = t * δ.2)
    (p : (ℝ × ℝ) × ℝ) :
    p ∈ star c {δ} ↔ φ (p.1 - c.1) ∈ ray v ∧ p.2 = c.2 + κ (φ (p.1 - c.1)) := by
  simp only [star, mem_singleton_iff, exists_eq_left, mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      add_sub_cancel_left, hφ.map_smul t ht, hv, hκ t ht]
    exact ⟨⟨t, ht, rfl⟩, trivial⟩
  · rintro ⟨⟨t, ht, he⟩, h2⟩
    refine ⟨t, ht, Prod.ext ?_ ?_⟩
    · have : p.1 - c.1 = t • δ.1 := φ.injective (by rw [hφ.map_smul t ht, hv, he])
      simp [← this]
    · simp [h2, ← he, hκ t ht]

theorem star_union (c : (ℝ × ℝ) × ℝ) (D D' : Set ((ℝ × ℝ) × ℝ)) :
    star c (D ∪ D') = star c D ∪ star c D' := by
  ext p
  simp only [star, mem_union, mem_ofPred_eq]
  grind

/-- A star of one half line. -/
theorem exists_isStarChart_half (c : (ℝ × ℝ) × ℝ) {δ : (ℝ × ℝ) × ℝ} (hd : δ.1 ≠ 0) :
    ∃ φ κ, IsStarChart c {δ} φ κ halfGraph := by
  obtain ⟨φ, hφ, h1, -⟩ := exists_planeAut_half hd
  refine ⟨φ, fun u => δ.2 * u.1, hφ, isPiecewiseAffineOn_const_mul _ isPiecewiseAffineOn_fst,
    by simp, fun p => ?_⟩
  rw [mem_star_singleton_iff hφ h1 (κ := fun u => δ.2 * u.1) (fun t _ => by simp; ring) p,
    ray_one_zero]

/-- A star of two half lines. -/
theorem exists_isStarChart_line (c : (ℝ × ℝ) × ℝ) {δ δ' : (ℝ × ℝ) × ℝ} (hd : δ.1 ≠ 0)
    (hd' : δ'.1 ≠ 0) (hne : ∀ t : ℝ, 0 < t → δ'.1 ≠ t • δ.1) :
    ∃ φ κ, IsStarChart c {δ, δ'} φ κ lineGraph ∧ φ δ.1 = (1, 0) ∧
      ∃ r : ℝ, 0 < r ∧ φ δ'.1 = (-r, 0) := by
  obtain ⟨φ, r, hφ, hr, h1, h2, hline⟩ := exists_planeAut_line hd hd' hne
  refine ⟨φ, fun u => δ.2 * max u.1 0 + δ'.2 / r * max (-1 * u.1) 0, ⟨hφ,
    isPiecewiseAffineOn_add (isPiecewiseAffineOn_const_mul _
      (isPiecewiseAffineOn_fst.max (isPiecewiseAffineOn_const 0 _)))
      (isPiecewiseAffineOn_const_mul _ ((isPiecewiseAffineOn_const_mul (-1)
        isPiecewiseAffineOn_fst).max (isPiecewiseAffineOn_const 0 _))), by simp, fun p => ?_⟩, h1, r, hr, h2⟩
  rw [insert_eq, star_union, mem_union,
    mem_star_singleton_iff hφ h1 (κ := fun u => δ.2 * max u.1 0 + δ'.2 / r * max (-1 * u.1) 0)
      (fun t ht => by simp [ht]; ring) p,
    mem_star_singleton_iff hφ h2 (κ := fun u => δ.2 * max u.1 0 + δ'.2 / r * max (-1 * u.1) 0)
      (fun t ht => by
        have : 0 ≤ t * r := by positivity
        simp [this]; field_simp) p,
    ← or_and_right]
  refine and_congr_left' ?_
  have := hline (p.1 - c.1)
  rwa [mem_union, hφ.mem_ray_iff δ.1, hφ.mem_ray_iff δ'.1, h1, h2] at this

/-- A star of three half lines. -/
theorem exists_isStarChart_triple (c : (ℝ × ℝ) × ℝ) {δ δ' δ'' : (ℝ × ℝ) × ℝ} (hd : δ.1 ≠ 0)
    (hd' : δ'.1 ≠ 0) (hd'' : δ''.1 ≠ 0) (hne : ∀ t : ℝ, 0 < t → δ'.1 ≠ t • δ.1)
    (hne₁ : ∀ t : ℝ, 0 < t → δ''.1 ≠ t • δ.1) (hne₂ : ∀ t : ℝ, 0 < t → δ''.1 ≠ t • δ'.1) :
    ∃ φ κ, IsStarChart c {δ, δ', δ''} φ κ tripleGraph := by
  obtain ⟨φ, r, hφ, hr, h1, h2, h3, htr⟩ := exists_planeAut_triple hd hd' hd'' hne hne₁ hne₂
  let κ : ℝ × ℝ → ℝ := fun u =>
    δ.2 * max u.1 0 + δ'.2 / r * max (-1 * u.1) 0 + δ''.2 * max u.2 0
  refine ⟨φ, κ, hφ, isPiecewiseAffineOn_add (isPiecewiseAffineOn_add
    (isPiecewiseAffineOn_const_mul _ (isPiecewiseAffineOn_fst.max (isPiecewiseAffineOn_const 0 _)))
    (isPiecewiseAffineOn_const_mul _ ((isPiecewiseAffineOn_const_mul (-1)
      isPiecewiseAffineOn_fst).max (isPiecewiseAffineOn_const 0 _))))
    (isPiecewiseAffineOn_const_mul _ (isPiecewiseAffineOn_snd.max
      (isPiecewiseAffineOn_const 0 _))), by simp [κ], fun p => ?_⟩
  rw [insert_eq, insert_eq, star_union, star_union, mem_union, mem_union,
    mem_star_singleton_iff hφ h1 (κ := κ) (fun t ht => by simp [κ, ht]; ring) p,
    mem_star_singleton_iff hφ h2 (κ := κ) (fun t ht => by
      have : 0 ≤ t * r := by positivity
      simp [κ, this]; field_simp) p,
    mem_star_singleton_iff hφ h3 (κ := κ) (fun t ht => by simp [κ, ht]; ring) p,
    ← or_and_right, ← or_and_right]
  refine and_congr_left' ?_
  have := htr (p.1 - c.1)
  rw [mem_union, mem_union, hφ.mem_ray_iff δ.1, hφ.mem_ray_iff δ'.1, hφ.mem_ray_iff δ''.1, h1, h2,
    h3, or_assoc] at this
  exact this

/-- The piece over a star in its chart. -/
theorem IsStarChart.mem_pieceOver_iff {c : (ℝ × ℝ) × ℝ} {D : Set ((ℝ × ℝ) × ℝ)}
    {φ : (ℝ × ℝ) ≃ (ℝ × ℝ)} {κ : ℝ × ℝ → ℝ} {G : Set (ℝ × ℝ)} (hc : IsStarChart c D φ κ G)
    (τ : ℝ) (y : Fin 4 → ℝ) :
    y ∈ pieceOver (star c D) τ ↔ φ (planePos y - c.1) ∈ G ∧
      ((y 3 = 0 ∧ IsBetweenZero (c.2 + κ (φ (planePos y - c.1))) (y 2)) ∨
        (y 2 = c.2 + κ (φ (planePos y - c.1)) ∧ 0 ≤ y 3 ∧ y 3 ≤ τ)) := by
  simp only [pieceOver, mem_ofPred_eq, hc.mem_iff]
  constructor
  · rintro ⟨h, ⟨hG, rfl⟩, hy⟩
    exact ⟨hG, hy⟩
  · rintro ⟨hG, hy⟩
    exact ⟨_, ⟨hG, rfl⟩, hy⟩

/-- The chart of space centred at `x` that straightens the graph of `κ` over the coordinates
`φ` of the plane. -/
def graphChart (x : Fin 4 → ℝ) (φ : (ℝ × ℝ) ≃ (ℝ × ℝ)) (κ : ℝ × ℝ → ℝ) :
    (Fin 4 → ℝ) ≃ (Fin 4 → ℝ) :=
  ((translateBy x).trans (liftPlane φ)).trans
    (shearCoord 2 (fun y => -1 * κ (y 0, y 1)) (by simp))

theorem graphChart_apply (x : Fin 4 → ℝ) (φ : (ℝ × ℝ) ≃ (ℝ × ℝ)) (κ : ℝ × ℝ → ℝ)
    (y : Fin 4 → ℝ) :
    graphChart x φ κ y = ![(φ (planePos y - planePos x)).1, (φ (planePos y - planePos x)).2,
      y 2 - x 2 - κ (φ (planePos y - planePos x)), y 3 - x 3] := by
  ext i
  fin_cases i <;> simp [graphChart, planePos, sub_eq_add_neg]

/-- The centre goes to the origin. -/
theorem graphChart_self (x : Fin 4 → ℝ) {φ : (ℝ × ℝ) ≃ (ℝ × ℝ)} (hφ : IsPlaneAut φ)
    {κ : ℝ × ℝ → ℝ} (hκ : κ 0 = 0) : graphChart x φ κ x = 0 := by
  rw [graphChart_apply]
  ext i
  fin_cases i <;> simp [hφ.map_zero, hκ]

/-- The chart is a PL homeomorphism. -/
theorem isPLAut_graphChart (x : Fin 4 → ℝ) {φ : (ℝ × ℝ) ≃ (ℝ × ℝ)} (hφ : IsPlaneAut φ)
    {κ : ℝ × ℝ → ℝ} (hκ : IsPiecewiseAffineOn κ univ) : IsPLAut (graphChart x φ κ) :=
  ((isPLAut_translateBy x).trans (isPLAut_liftPlane hφ)).trans
    (isPLAut_shearCoord 2 (by simp) (isPiecewiseAffineOn_const_mul (-1)
      (hκ.comp ((isPiecewiseAffineOn_coord 0).prodMk (isPiecewiseAffineOn_coord 1))
        (mapsTo_univ _ _))))

end HandleCalculus.Shadow
