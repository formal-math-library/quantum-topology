/-
The collapse of the cube onto the sheared shadow of a diagram and its top.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.DiagramBody
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.DiagramShear

/-!
# The cube over a diagram

The cube of `ℝ⁴` collapses onto the sheared shadow of a diagram together with a polyhedron in its
top that collapses onto the sheared graph of the high edges: below the level `0` and above `1 / 2`
vertically onto these levels and the cylinder of the top, this cylinder onto its ends and the
collars, and the level `0` onto the rectangle and the walls.

* `HandleCalculus.Shadow.edgeGraph`: the sheared graph of all edges.
* `HandleCalculus.Shadow.IsDiagram.polyhedronCollapses_cube`: the collapse.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines

namespace HandleCalculus.Shadow

variable {σ ρ : ℝ} {S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool)} {g : ℝ × ℝ → ℝ}

/-- The sheared graph of all edges of a diagram. -/
def edgeGraph (S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool)) (g : ℝ × ℝ → ℝ) :
    Set (Fin 3 → ℝ) :=
  {z | ∃ e ∈ S, ((z 0, z 1), z 2 - g (z 0, z 1)) ∈ liftedEdge e}

/-- The shear of space by a function of the plane. -/
def spaceShear (g : ℝ × ℝ → ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ := update q 2 (q 2 + g (q 0, q 1))

/-- The sheared image of a set. -/
theorem mem_spaceShear_image {Z : Set (Fin 3 → ℝ)} {q : Fin 3 → ℝ} :
    q ∈ spaceShear g '' Z ↔ update q 2 (q 2 - g (q 0, q 1)) ∈ Z := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa [spaceShear] using hp
  · exact fun h => ⟨_, h, by simp [spaceShear]⟩

/-- The sheared graph of all edges is a compact polyhedron. -/
theorem isCompactPolyhedron_edgeGraph (hg : IsPiecewiseAffineOn g univ) :
    IsCompactPolyhedron (edgeGraph S g) := by
  let F : (ℝ × ℝ) × ℝ → (Fin 3 → ℝ) := fun p => ![p.1.1, p.1.2, p.2 + g p.1]
  have h12 : ∀ s : Set ((ℝ × ℝ) × ℝ), IsPiecewiseAffineOn (fun p : (ℝ × ℝ) × ℝ => p.1) s :=
    fun s => isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap s
  have hF : ∀ s : Set ((ℝ × ℝ) × ℝ), IsPiecewiseAffineOn F s := fun s => by
    refine isPiecewiseAffineOn_pi fun i => ?_
    fin_cases i
    · exact isPiecewiseAffineOn_fst.comp (h12 s) (mapsTo_univ _ _)
    · exact isPiecewiseAffineOn_snd.comp (h12 s) (mapsTo_univ _ _)
    · exact isPiecewiseAffineOn_add (isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap s)
        (hg.comp (h12 s) (mapsTo_univ _ _))
  have e : edgeGraph S g = ⋃ e ∈ S, F '' liftedEdge e := by
    ext z
    simp only [edgeGraph, mem_ofPred_eq, mem_iUnion, exists_prop, mem_image]
    refine exists_congr fun e => and_congr_right fun _ => ⟨fun h => ⟨_, h, ?_⟩, ?_⟩
    · ext i
      fin_cases i <;> simp [F]
    · rintro ⟨p, hp, rfl⟩
      simpa [F] using hp
  rw [e]
  refine isCompactPolyhedron_biUnion S fun e _ => isCompactPolyhedron_image ?_ (hF _)
  rw [liftedEdge, ← convexHull_pair]
  exact isCompactPolyhedron_convexHull ((finite_singleton _).insert _)

/-- The cube of space collapses onto the sheared rectangle and walls. -/
theorem IsDiagram.collapse_spaceCube (h : IsDiagram σ ρ S) (hσ : σ ≤ 1) (hρ : ρ ≤ 1)
    (hg : IsPiecewiseAffineOn g univ)
    (hg1 : ∀ q : ℝ × ℝ, |q.1| ≤ 1 → |q.2| ≤ 1 → |g q| < 1)
    (hS : ∀ e ∈ S, ∀ p ∈ liftedEdge e, |p.2 + g p.1| < 1) :
    PolyhedronCollapses (Icc (-1 : Fin 3 → ℝ) 1)
      (spaceShear g '' (plateBase σ ρ ∪ wallSet S)) := by
  have hb := h.collapse_body hσ hρ hg hg1 hS
  have hsh : IsPiecewiseAffineOn (spaceShear g) (body g) := isPiecewiseAffineOn_pi fun i => by
    fin_cases i
    · exact isPiecewiseAffineOn_proj 0 _
    · exact isPiecewiseAffineOn_proj 1 _
    · exact (isPiecewiseAffineOn_add (isPiecewiseAffineOn_proj 2 _)
        (isPiecewiseAffineOn_planar hg _)).congr fun q _ => by simp [spaceShear]
  have hinj : InjOn (spaceShear g) (body g) := fun p _ q _ e => by
    have e0 : p 0 = q 0 := by simpa [spaceShear] using congrFun e 0
    have e1 : p 1 = q 1 := by simpa [spaceShear] using congrFun e 1
    have e2 : p 2 = q 2 := by simpa [spaceShear, e0, e1] using congrFun e 2
    ext i
    fin_cases i <;> assumption
  have := polyhedronCollapses_image
    (isPLEmbeddingOn_of_injOn (isCompactPolyhedron_of_collapse hb).1 hsh hinj) subset_rfl hb
  suffices e : spaceShear g '' body g = Icc (-1 : Fin 3 → ℝ) 1 by rwa [e] at this
  ext q
  simp only [mem_spaceShear_image, body, mem_ofPred_eq, update_self, ne_eq, Fin.reduceEq,
    not_false_eq_true, update_of_ne, sub_add_cancel, mem_Icc, Pi.le_def, Fin.forall_fin_succ,
    Pi.neg_apply, Pi.one_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff,
    and_true, abs_le]
  exact ⟨fun ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩ => ⟨⟨a, b, c⟩, a', b', c'⟩,
    fun ⟨⟨a, b, c⟩, a', b', c'⟩ => ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩⟩

/-- The cube of `ℝ⁴` is the band on the cube of space. -/
theorem band_cube : band (Icc (-1 : Fin 3 → ℝ) 1) (-1) 1 = Icc (-1 : Fin 4 → ℝ) 1 := by
  ext y
  simp only [band, mem_ofPred_eq, mem_Icc, Pi.le_def, Pi.neg_apply, Pi.one_apply, Fin.init_def,
    Fin.forall_fin_succ' (P := fun i => (-1 : ℝ) ≤ y i),
    Fin.forall_fin_succ' (P := fun i => y i ≤ (1 : ℝ))]
  exact ⟨fun ⟨⟨a, a'⟩, b, b'⟩ => ⟨⟨a, b⟩, a', b'⟩, fun ⟨⟨a, b⟩, a', b'⟩ => ⟨⟨a, a'⟩, b, b'⟩⟩

/-- The sheared shadow and its top, as bands. -/
theorem sheared_union_top (σ ρ : ℝ) (S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool))
    (g : ℝ × ℝ → ℝ) (A : Set (Fin 3 → ℝ)) :
    heightShear g '' diagramSpace σ ρ S ∪ {p | p 3 = 1 ∧ Fin.init p ∈ A} =
      band (spaceShear g '' (plateBase σ ρ ∪ wallSet S)) 0 0 ∪
        (band (edgeGraph S g) 0 (1 / 2) ∪
          (band A 1 1 ∪ band (highGraph S g) (1 / 2) 1)) := by
  ext y
  simp only [Equiv.image_eq_preimage_symm, mem_preimage, mem_union, mem_ofPred_eq,
    mem_diagramSpace_iff, heightShear_symm_apply, plate, pieceOver, planePos, band,
    mem_spaceShear_image, plateBase, wallSet, edgeGraph, highGraph, init_eq, update_self, ne_eq,
    Fin.reduceEq, not_false_eq_true, update_of_ne, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mem_Icc]
  constructor
  · rintro ((⟨a, b, c, d⟩ | ⟨e, he, r, hr, ⟨h3, hb⟩ | ⟨h2, h30, h3t⟩⟩) | ⟨h3, hA⟩)
    · exact Or.inl ⟨Or.inl ⟨a, b, c⟩, d.ge, d.le⟩
    · exact Or.inl ⟨Or.inr ⟨e, he, r, hr, hb⟩, h3.ge, h3.le⟩
    · rcases le_total (y 3) (1 / 2) with hle | hle
      · exact Or.inr (Or.inl ⟨⟨e, he, h2 ▸ hr⟩, h30, hle⟩)
      rcases hf : e.2 with _ | _
      · simp only [edgeTop, hf, Bool.false_eq_true, if_false] at h3t
        exact Or.inr (Or.inl ⟨⟨e, he, h2 ▸ hr⟩, h30, h3t⟩)
      · simp only [edgeTop, hf, if_true] at h3t
        exact Or.inr (Or.inr (Or.inr ⟨⟨e, he, hf, h2 ▸ hr⟩, hle, h3t⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hA, h3.ge, h3.le⟩))
  · rintro (⟨⟨a, b, c⟩ | ⟨e, he, r, hr, hb⟩, h0, h0'⟩ | ⟨⟨e, he, hr⟩, h0, h1⟩ |
      ⟨hA, h1, h1'⟩ | ⟨⟨e, he, hf, hr⟩, h0, h1⟩)
    · exact Or.inl (Or.inl ⟨a, b, c, le_antisymm h0' h0⟩)
    · exact Or.inl (Or.inr ⟨e, he, r, hr, Or.inl ⟨le_antisymm h0' h0, hb⟩⟩)
    · refine Or.inl (Or.inr ⟨e, he, _, hr, Or.inr ⟨rfl, h0, h1.trans ?_⟩⟩)
      rw [edgeTop]
      split_ifs <;> norm_num
    · exact Or.inr ⟨le_antisymm h1' h1, hA⟩
    · refine Or.inl (Or.inr ⟨e, he, _, hr, Or.inr ⟨rfl, by linarith, ?_⟩⟩)
      rw [edgeTop, hf]
      simpa using h1

/-- **The cube over a diagram** collapses onto the sheared shadow and any polyhedron in its top
that collapses onto the sheared graph of the high edges. -/
theorem IsDiagram.polyhedronCollapses_cube (h : IsDiagram σ ρ S) (hσ : σ < 1) (hρ : ρ < 1)
    (hg : IsPiecewiseAffineOn g univ) (hg1 : ∀ q, |g q| < 1)
    (hS : ∀ e ∈ S, ∀ q ∈ liftedEdge e, |q.2 + g q.1| < 1) {A : Set (Fin 3 → ℝ)}
    (hA1 : A ⊆ Icc (-1) 1) (hA : PolyhedronCollapses A (highGraph S g)) :
    PolyhedronCollapses (Icc (-1 : Fin 4 → ℝ) 1)
      (heightShear g '' diagramSpace σ ρ S ∪ {p | p 3 = 1 ∧ Fin.init p ∈ A}) := by
  have hX3 := h.collapse_spaceCube hσ.le hρ.le hg (fun q _ _ => hg1 q) hS
  set C : Set (Fin 3 → ℝ) := Icc (-1) 1 with hC
  set X := spaceShear g '' (plateBase σ ρ ∪ wallSet S) with hX
  set K := highGraph S g with hK
  set L := edgeGraph S g with hL
  have hCp : IsCompactPolyhedron C := (isCompactPolyhedron_of_collapse hX3).1
  have hLp : IsCompactPolyhedron L := isCompactPolyhedron_edgeGraph hg
  obtain ⟨hAp, hKp⟩ := isCompactPolyhedron_of_collapse hA
  have hLX : L ⊆ X := by
    rintro z ⟨e, he, hr⟩
    rw [hX, mem_spaceShear_image]
    refine Or.inr ⟨e, he, z 2 - g (z 0, z 1), by simpa using hr, ?_⟩
    rcases le_total 0 (z 2 - g (z 0, z 1)) with h0 | h0
    · exact Or.inl ⟨by simpa using h0, by simp⟩
    · exact Or.inr ⟨by simp, by simpa using h0⟩
  have hXC : X ⊆ C := subset_of_polyhedronCollapses hX3
  have hLC : L ⊆ C := hLX.trans hXC
  have hKL : K ⊆ L := fun z ⟨e, he, _, hr⟩ => ⟨e, he, hr⟩
  have hband : ∀ {Z : Set (Fin 3 → ℝ)} {s t : ℝ} {y : Fin 4 → ℝ},
      y ∈ band Z s t ↔ Fin.init y ∈ Z ∧ s ≤ y 3 ∧ y 3 ≤ t := Iff.rfl
  have hempty : ∀ s t : ℝ, band ∅ s t = ∅ := fun s t => by simp [band]
  -- below the level zero
  have h1 := collapse_union
    (collapse_band_top hCp isCompactPolyhedron_empty (empty_subset C)
      (show (-1 : ℝ) ≤ 0 by norm_num))
    (isCompactPolyhedron_band hCp (show (0 : ℝ) ≤ 1 by norm_num)) fun y ⟨hy, hy'⟩ =>
      Or.inl ⟨hy.1, hy'.2.1, hy.2.2⟩
  have e1 : band C (-1) 0 ∪ band C 0 1 = Icc (-1 : Fin 4 → ℝ) 1 := by
    rw [← band_cube]
    ext y
    simp only [mem_union, hband]
    grind
  have e1' : band C 0 0 ∪ band ∅ (-1) 0 ∪ band C 0 1 = band C 0 1 := by
    ext y
    simp only [hempty, mem_union, hband, mem_empty_iff_false, or_false]
    grind
  rw [e1, e1'] at h1
  -- above the level one half
  have h2 := collapse_union
    (collapse_band_bot hCp hAp hA1 (show (1 / 2 : ℝ) ≤ 1 by norm_num))
    (isCompactPolyhedron_band hCp (show (0 : ℝ) ≤ 1 / 2 by norm_num)) fun y ⟨hy, hy'⟩ =>
      Or.inl ⟨hy.1, hy.2.1, hy'.2.2⟩
  have e2 : band C (1 / 2) 1 ∪ band C 0 (1 / 2) = band C 0 1 := by
    ext y
    simp only [mem_union, hband]
    grind
  have e2' : band C (1 / 2) (1 / 2) ∪ band A (1 / 2) 1 ∪ band C 0 (1 / 2) =
      band A (1 / 2) 1 ∪ band C 0 (1 / 2) := by
    ext y
    simp only [mem_union, hband]
    grind
  rw [e2, e2'] at h2
  -- the cylinder of the top
  have h3 := collapse_union (collapse_band_ends hA (show (1 / 2 : ℝ) ≤ 1 by norm_num))
    (isCompactPolyhedron_band hCp (show (0 : ℝ) ≤ 1 / 2 by norm_num)) fun y ⟨hy, hy'⟩ =>
      Or.inl (Or.inl ⟨hy.1, hy.2.1, hy'.2.2⟩)
  have e3 : band A (1 / 2) (1 / 2) ∪ band A 1 1 ∪ band K (1 / 2) 1 ∪ band C 0 (1 / 2) =
      band C 0 (1 / 2) ∪ (band A 1 1 ∪ band K (1 / 2) 1) := by
    ext y
    simp only [mem_union, hband]
    constructor
    · rintro (((⟨a, b, c⟩ | h) | h) | h)
      · exact Or.inl ⟨hA1 a, by linarith, c⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    · rintro (h | h | h)
      · exact Or.inr h
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
  rw [e3] at h3
  -- between the levels
  have hrest : IsCompactPolyhedron (band A 1 1 ∪ band K (1 / 2) 1) :=
    isCompactPolyhedron_union (isCompactPolyhedron_band hAp le_rfl)
      (isCompactPolyhedron_band hKp (by norm_num))
  have h4 := collapse_union
    (collapse_band_bot hCp hLp hLC (show (0 : ℝ) ≤ 1 / 2 by norm_num)) hrest fun y ⟨hy, hy'⟩ => by
      rcases hy' with hy' | hy'
      · have h0 := hy.2.2
        have h0' := hy'.2.1
        linarith
      · exact Or.inr ⟨hKL hy'.1, hy.2⟩
  rw [union_assoc] at h4
  -- the level zero
  have h5 : PolyhedronCollapses (band C 0 0) (band X 0 0) := by
    have := polyhedronCollapses_image (isPLEmbeddingOn_hyperplane hCp) subset_rfl hX3
    have e : ∀ Z : Set (Fin 3 → ℝ), band Z 0 0 = hyperplane '' Z := fun Z => by
      rw [image_hyperplane, ← image_add_axis]
      simp
    rwa [e, e]
  have h6 := collapse_union h5
    (isCompactPolyhedron_union (isCompactPolyhedron_band hLp (show (0 : ℝ) ≤ 1 / 2 by norm_num))
      hrest) fun y ⟨hy, hy'⟩ => by
      rcases hy' with hy' | hy' | hy'
      · exact ⟨hLX hy'.1, hy.2⟩
      · have h0 := hy.2.2
        have h0' := hy'.2.1
        linarith
      · have h0 := hy.2.2
        have h0' := hy'.2.1
        linarith
  rw [sheared_union_top]
  exact polyhedronCollapses_trans h1 (polyhedronCollapses_trans h2
    (polyhedronCollapses_trans h3 (polyhedronCollapses_trans h4 h6)))

end HandleCalculus.Shadow
