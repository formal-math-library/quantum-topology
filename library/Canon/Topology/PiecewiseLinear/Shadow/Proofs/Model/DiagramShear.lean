/-
The shadow of a diagram as a polyhedron, sheared by a height function of the plane.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.PolytopeCut
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.Diagram

/-!
# The sheared shadow of a diagram

The shadow of a diagram is a compact polyhedron.  Sheared by a function `g` of the plane it lies
in the cube when the rectangle and the heights fit, and above the level `1 / 2` it is the
cylinder over the sheared graph of its high edges.

## Main definitions and results

* `HandleCalculus.Shadow.heightShear`: the shear of the height by a function of the plane.
* `HandleCalculus.Shadow.highGraph`: the sheared graph of the high edges.
* `HandleCalculus.Shadow.isCompactPolyhedron_sheared`: the sheared shadow is a compact polyhedron.
* `HandleCalculus.Shadow.IsDiagram.sheared_bounds`: it lies in the cube.
* `HandleCalculus.Shadow.mem_sheared_iff_of_lt`: the sheared shadow near the top.
-/

noncomputable section

open Set Function Canon Canon.Ends Geometry.SimplicialComplex

namespace HandleCalculus.Shadow

variable {σ ρ : ℝ} {S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool)} {g : ℝ × ℝ → ℝ}

/-- The height is sheared by a function of the plane. -/
def heightShear (g : ℝ × ℝ → ℝ) : (Fin 4 → ℝ) ≃ (Fin 4 → ℝ) :=
  shearCoord 2 (fun y => g (planePos y)) fun y a => by simp [planePos]

theorem heightShear_apply (g : ℝ × ℝ → ℝ) (y : Fin 4 → ℝ) :
    heightShear g y = update y 2 (y 2 + g (planePos y)) := rfl

theorem heightShear_symm_apply (g : ℝ × ℝ → ℝ) (y : Fin 4 → ℝ) :
    (heightShear g).symm y = update y 2 (y 2 - g (planePos y)) := rfl

/-- The shear by a piecewise affine function is a PL homeomorphism. -/
theorem isPLAut_heightShear (hg : IsPiecewiseAffineOn g univ) : IsPLAut (heightShear g) :=
  isPLAut_shearCoord 2 _ (hg.comp
    ((isPiecewiseAffineOn_coord 0).prodMk (isPiecewiseAffineOn_coord 1)) (mapsTo_univ _ _))

/-- The sheared graph of the high edges. -/
def highGraph (S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool)) (g : ℝ × ℝ → ℝ) :
    Set (Fin 3 → ℝ) :=
  {z | ∃ e ∈ S, e.2 = true ∧ ((z 0, z 1), z 2 - g (z 0, z 1)) ∈ liftedEdge e}

/-- A clamp of a number to the interval between zero and another. -/
theorem isBetweenZero_iff_exists {a s B : ℝ} (hB : |a| ≤ B) :
    IsBetweenZero a s ↔
      ∃ u ∈ Icc (0 : ℝ) 1, min (max 0 a) (max (min 0 a) ((2 * u - 1) * B)) = s := by
  obtain ⟨hB1, hB2⟩ := abs_le.1 hB
  constructor
  · intro h
    rcases (abs_nonneg a).trans hB |>.lt_or_eq with hpos | h0
    · refine ⟨(s / B + 1) / 2, ⟨?_, ?_⟩, ?_⟩
      · have : -1 ≤ s / B := by
          rw [le_div_iff₀ hpos]
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
        linarith
      · have : s / B ≤ 1 := by
          rw [div_le_one hpos]
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
        linarith
      · rw [show (2 * ((s / B + 1) / 2) - 1) * B = s by field_simp; ring]
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, h1.trans h2, h2]
        · simp [h2, h1.trans h2, h1]
    · have hs : s = 0 ∧ a = 0 := by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
      exact ⟨0, by simp, by simp [hs.1, hs.2]⟩
  · rintro ⟨u, -, rfl⟩
    rcases le_total 0 a with ha | ha
    · exact Or.inl ⟨by simp [ha], by simp [ha]⟩
    · exact Or.inr ⟨by simp [ha], by simp [ha]⟩

/-- The piece over an edge is a compact polyhedron. -/
theorem isCompactPolyhedron_pieceOver_liftedEdge
    (e : (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool) {τ : ℝ} (hτ : 0 < τ) :
    IsCompactPolyhedron (pieceOver (liftedEdge e) τ) := by
  set a := e.1.1
  set d := e.1.2 - e.1.1
  set B := |a.2| + |d.2|
  have hcoord : ∀ i : Fin 2, IsPiecewiseAffineOn (fun z : Fin 2 → ℝ => z i) univ := fun i =>
    isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).toContinuousAffineMap _
  have hline : ∀ c m : ℝ, IsPiecewiseAffineOn (fun z : Fin 2 → ℝ => c + m * z 0) univ :=
    fun c m => isPiecewiseAffineOn_add (isPiecewiseAffineOn_const c _)
      (isPiecewiseAffineOn_const_mul m (hcoord 0))
  let wall : (Fin 2 → ℝ) → (Fin 4 → ℝ) := fun z => ![a.1.1 + d.1.1 * z 0, a.1.2 + d.1.2 * z 0,
    min (max 0 (a.2 + d.2 * z 0)) (max (min 0 (a.2 + d.2 * z 0)) (B * (2 * z 1 + -1))), 0]
  let collar : (Fin 2 → ℝ) → (Fin 4 → ℝ) := fun z =>
    ![a.1.1 + d.1.1 * z 0, a.1.2 + d.1.2 * z 0, a.2 + d.2 * z 0, τ * z 1]
  have hwall : IsPiecewiseAffineOn wall univ := by
    refine isPiecewiseAffineOn_pi fun i => ?_
    fin_cases i
    · exact hline _ _
    · exact hline _ _
    · exact ((isPiecewiseAffineOn_const 0 _).max (hline _ _)).min
        (((isPiecewiseAffineOn_const 0 _).min (hline _ _)).max (isPiecewiseAffineOn_const_mul B
          (isPiecewiseAffineOn_add (isPiecewiseAffineOn_const_mul 2 (hcoord 1))
            (isPiecewiseAffineOn_const (-1) _))))
    · exact isPiecewiseAffineOn_const 0 _
  have hcollar : IsPiecewiseAffineOn collar univ := by
    refine isPiecewiseAffineOn_pi fun i => ?_
    fin_cases i
    · exact hline _ _
    · exact hline _ _
    · exact hline _ _
    · exact isPiecewiseAffineOn_const_mul τ (hcoord 1)
  have hsq := isCompactPolyhedron_Icc (0 : Fin 2 → ℝ) 1
  have himage : pieceOver (liftedEdge e) τ = wall '' Icc 0 1 ∪ collar '' Icc 0 1 := by
    have hB : ∀ t ∈ Icc (0 : ℝ) 1, |a.2 + d.2 * t| ≤ B := fun t ht => by
      refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
      rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_right (abs_nonneg _) ht.2
    ext y
    simp only [pieceOver, mem_ofPred_eq, mem_liftedEdge_iff, mem_union, mem_image]
    constructor
    · rintro ⟨h, ⟨t, ht, he⟩, hy⟩
      have e1 : y 0 = a.1.1 + d.1.1 * t := by
        have := congrArg (fun q : (ℝ × ℝ) × ℝ => q.1.1) he
        simpa [planePos, a, d, mul_comm t] using this.symm
      have e2 : y 1 = a.1.2 + d.1.2 * t := by
        have := congrArg (fun q : (ℝ × ℝ) × ℝ => q.1.2) he
        simpa [planePos, a, d, mul_comm t] using this.symm
      have e3 : h = a.2 + d.2 * t := by
        have := congrArg (fun q : (ℝ × ℝ) × ℝ => q.2) he
        simpa [a, d, mul_comm t] using this.symm
      rcases hy with ⟨h3, hb⟩ | ⟨h2, h30, h3τ⟩
      · obtain ⟨u, hu, hus⟩ := (isBetweenZero_iff_exists (e3 ▸ hB t ht)).1 hb
        refine Or.inl ⟨![t, u], ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
        · fin_cases i <;> simp [ht.1, hu.1]
        · fin_cases i <;> simp [ht.2, hu.2]
        · ext i
          fin_cases i <;> simp [wall, e1, e2, h3]
          rw [← hus, e3]
          ring_nf
      · refine Or.inr ⟨![t, y 3 / τ], ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
        · fin_cases i <;> simp [ht.1]
          positivity
        · fin_cases i <;> simp [ht.2]
          rwa [div_le_one hτ]
        · ext i
          fin_cases i <;> simp [collar, e1, e2, h2, e3]
          field_simp
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · refine ⟨a.2 + d.2 * z 0, ⟨z 0, ⟨hz.1 0, hz.2 0⟩, ?_⟩, Or.inl ⟨rfl, ?_⟩⟩
        · refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [wall, planePos, a, d, mul_comm (z 0)]
        · refine (isBetweenZero_iff_exists (hB _ ⟨hz.1 0, hz.2 0⟩)).2
            ⟨z 1, ⟨hz.1 1, hz.2 1⟩, ?_⟩
          simp [wall]
          ring_nf
      · refine ⟨a.2 + d.2 * z 0, ⟨z 0, ⟨hz.1 0, hz.2 0⟩, ?_⟩, Or.inr ⟨rfl, ?_, ?_⟩⟩
        · refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [collar, planePos, a, d, mul_comm (z 0)]
        · simpa [collar] using mul_nonneg hτ.le (hz.1 1)
        · simpa [collar] using mul_le_of_le_one_right hτ.le (hz.2 1)
  rw [himage]
  exact GluingSpines.isCompactPolyhedron_union
    (GluingSpines.isCompactPolyhedron_image hsq (hwall.mono (subset_univ _)))
    (GluingSpines.isCompactPolyhedron_image hsq (hcollar.mono (subset_univ _)))

/-- The shadow of a diagram is a compact polyhedron. -/
theorem isCompactPolyhedron_diagramSpace (σ ρ : ℝ)
    (S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool)) :
    IsCompactPolyhedron (diagramSpace σ ρ S) := by
  refine GluingSpines.isCompactPolyhedron_union ?_ ?_
  · convert isCompactPolyhedron_Icc ![-σ, -ρ, 0, 0] ![σ, ρ, 0, 0] using 1
    ext y
    simp [plate, Pi.le_def, Fin.forall_fin_succ, abs_le, le_antisymm_iff]
    grind
  · rw [← Finset.set_biUnion_coe, biUnion_eq_iUnion]
    exact GluingSpines.isCompactPolyhedron_iUnion fun e =>
      isCompactPolyhedron_pieceOver_liftedEdge e.1 (by unfold edgeTop; split <;> norm_num)

/-- The sheared shadow of a diagram is a compact polyhedron. -/
theorem isCompactPolyhedron_sheared (σ ρ : ℝ)
    (S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool)) (hg : IsPiecewiseAffineOn g univ) :
    IsCompactPolyhedron (heightShear g '' diagramSpace σ ρ S) :=
  GluingSpines.isCompactPolyhedron_image (isCompactPolyhedron_diagramSpace σ ρ S)
    ((isPLAut_heightShear hg).1.mono (subset_univ _))

/-- The sheared shadow stays inside the cube, off its top. -/
theorem IsDiagram.sheared_bounds (h : IsDiagram σ ρ S) (hσ : σ < 1) (hρ : ρ < 1)
    (hg : ∀ q, |g q| < 1) (hS : ∀ e ∈ S, ∀ q ∈ liftedEdge e, |q.2 + g q.1| < 1)
    {y : Fin 4 → ℝ} (hy : y ∈ heightShear g '' diagramSpace σ ρ S) :
    |y 0| < 1 ∧ |y 1| < 1 ∧ |y 2| < 1 ∧ 0 ≤ y 3 ∧ y 3 ≤ 1 := by
  obtain ⟨x, hx, rfl⟩ := hy
  simp only [heightShear_apply, update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]
  rcases mem_diagramSpace_iff.1 hx with ⟨h0, h1, h2, h3⟩ | ⟨e, he, k, hk, hx'⟩
  · exact ⟨h0.trans_lt hσ, h1.trans_lt hρ, by rw [h2, zero_add]; exact hg _, h3.ge,
      h3.le.trans zero_le_one⟩
  have hbd : |x 0| ≤ σ ∧ |x 1| ≤ ρ := by
    rcases (h.shape he hk).1 with ⟨a, b, -⟩ | ⟨⟨a, b⟩, -⟩ | ⟨⟨a, b⟩, -⟩
    · exact ⟨a.le, by simp only [planePos] at b; simp [b, abs_of_pos h.ρ_pos]⟩
    all_goals exact ⟨a.le, b.le⟩
  refine ⟨hbd.1.trans_lt hσ, hbd.2.trans_lt hρ, ?_, ?_, ?_⟩
  · obtain ⟨l, u⟩ := abs_lt.1 (hg (planePos x))
    have hk' := abs_lt.1 (hS e he _ hk)
    rw [abs_lt]
    rcases hx' with ⟨-, ⟨a, b⟩ | ⟨a, b⟩⟩ | ⟨e2, -⟩ <;> constructor <;> linarith
  · rcases hx' with ⟨e3, -⟩ | ⟨-, e3, -⟩
    exacts [e3.ge, e3]
  · rcases hx' with ⟨e3, -⟩ | ⟨-, -, e3⟩
    · exact e3.le.trans zero_le_one
    · exact e3.trans (by unfold edgeTop; split <;> norm_num)

/-- Above the level `1 / 2` the sheared shadow is the cylinder over the sheared high edges. -/
theorem mem_sheared_iff_of_lt {y : Fin 4 → ℝ} (hy : 1 / 2 < y 3) :
    y ∈ heightShear g '' diagramSpace σ ρ S ↔ y 3 ≤ 1 ∧ Fin.init y ∈ highGraph S g := by
  rw [Equiv.image_eq_preimage_symm, mem_preimage, mem_diagramSpace_iff]
  simp only [heightShear_symm_apply, pieceOver, plate, planePos, mem_ofPred_eq, update_self,
    ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne, highGraph, init_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro (⟨-, -, -, h3⟩ | ⟨e, he, k, hk, ⟨h3, -⟩ | ⟨h2, -, h3⟩⟩)
    · linarith
    · linarith
    · rcases hf : e.2 with _ | _
      · simp [edgeTop, hf] at h3
        linarith
      · exact ⟨by simpa [edgeTop, hf] using h3, e, he, hf, h2 ▸ hk⟩
  · rintro ⟨h1, e, he, hf, hk⟩
    exact Or.inr ⟨e, he, _, hk, Or.inr ⟨rfl, by linarith, by simpa [edgeTop, hf] using h1⟩⟩

end HandleCalculus.Shadow
