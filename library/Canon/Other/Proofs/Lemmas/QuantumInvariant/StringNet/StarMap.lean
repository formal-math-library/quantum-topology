import Canon.Other.Proofs.Lemmas.Manifold.Surface.Orientation
import Canon.Other.Proofs.Manifold.Surface.CellDecomposition
import Canon.Other.Proofs.QuantumInvariant.StringNet.SlicedNet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The picture of one vertex carried to the spokes of a polygon

An orientation-preserving embedding of the plane carries the vertex of the picture with one vertex
to the centre of the standard polygon and its half-edges, in their order from left to right, along
the radii to the midpoints of the sides, in their anticlockwise order.
-/

open Set Metric
open scoped Real

noncomputable section

namespace Canon.StringNet

/-- The middle of side number `i` of the standard polygon with `n` sides. -/
abbrev sideMiddle (n i : ℕ) : ℂ :=
  polygonSidePoint n i (1 / 2)

/-- The middle of a side has absolute value one. -/
theorem norm_sideMiddle (n i : ℕ) : ‖sideMiddle n i‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- The place of the only vertex of a picture with one vertex and `n` ends. -/
theorem eventPoint_single (n : ℕ) : SlicedNet.eventPoint 0 0 0 n = (⟨1 / 2, 1 / 4⟩ : ℂ) := by
  have h : (0 : ℝ) < n + 1 := by positivity
  apply Complex.ext
  · simp only [SlicedNet.eventPoint, Nat.cast_zero, add_zero, zero_add, zero_div]
    field_simp
    ring
  · simp [SlicedNet.eventPoint]

/-- The vertex and the half-edges of a picture with one vertex go to the origin and to segments on
any rays listed anticlockwise within one turn, by an orientation-preserving embedding of the
plane that carries the square inside the open disc. -/
theorem exists_pictureMap {n : ℕ} (β : Fin n → ℝ) (hβ : StrictMono β)
    (hβ' : ∀ i j, β i < β j + 2 * π) :
    ∃ g : ℂ → ℂ, Continuous g ∧ Function.Injective g ∧
      (∀ p, IsPlaneOrientationPreservingAt g p) ∧
      g (SlicedNet.eventPoint 0 0 0 n) = 0 ∧
      (∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → z.im ∈ Icc (0 : ℝ) 1 → g z ∈ ball 0 1) ∧
      ∀ i : Fin n, ∃ R ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t →
        g ((1 - t : ℝ) * SlicedNet.eventPoint 0 0 0 n + (t : ℝ) * SlicedNet.bottomPoint n i) =
          (t * R : ℝ) * Complex.exp (β i * Complex.I) := by
  let u : Fin n → ℝ := fun i => 4 * (SlicedNet.abscissa n i - 1 / 2)
  let α : Fin n → ℝ := fun i => Real.arctan (u i) - π / 2
  have hu : StrictMono u := fun i j hij => by
    have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    simp only [u, SlicedNet.abscissa]
    gcongr
  have hα : StrictMono α := fun i j hij => by
    have := Real.arctan_strictMono (hu hij)
    simp only [α]
    linarith
  have hα' : ∀ i j, α i < α j + 2 * π := fun i j => by
    have := Real.arctan_lt_pi_div_two (u i)
    have := Real.neg_pi_div_two_lt_arctan (u j)
    simp only [α]
    linarith [Real.pi_pos]
  obtain ⟨f, hf0, hfn, hfα, hfo⟩ := exists_fanMap α β hα hα' hβ hβ'
  set c : ℂ := ⟨1 / 2, 1 / 4⟩ with hc
  refine ⟨fun z => f (z - c), f.continuous.comp (by fun_prop),
    f.injective.comp (sub_left_injective), fun p => ?_, ?_, fun z hre him => ?_, fun j => ?_⟩
  · have ht : IsPlaneOrientationPreservingAt (fun z => z - c) p :=
      (isPlaneOrientationPreservingAt_affine one_ne_zero (-c) p).congr
        (Filter.Eventually.of_forall fun z => by ring)
    exact SurfaceOrientation.IsPositiveAt.preserves
      (SurfaceOrientation.IsPositiveAt.comp (f := fun z => z - c) (p := p)
        (SurfaceOrientation.isPositiveAt_plane (by fun_prop) (hfo (p - c))) ht
        (by fun_prop) Filter.univ_mem f.continuous.continuousOn f.injective.injOn)
  · show f (_ - c) = 0
    rw [eventPoint_single, sub_self, hf0]
  · rw [mem_ball_zero_iff, hfn]
    have : Complex.normSq (z - c) < 1 := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hc]
      nlinarith [hre.1, hre.2, him.1, him.2]
    calc ‖z - c‖ = Real.sqrt (Complex.normSq (z - c)) := by rw [Complex.norm_def]
      _ < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using this
  · obtain ⟨i, hi⟩ := j
    set j : Fin n := ⟨i, hi⟩
    have hs : 0 < Real.sqrt (1 + u j ^ 2) := Real.sqrt_pos.2 (by positivity)
    have huj : u j ^ 2 < 4 := by
      have h0 : (0 : ℝ) < n + 1 := by positivity
      have h1 : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
      have h2 : 0 < SlicedNet.abscissa n i ∧ SlicedNet.abscissa n i < 1 :=
        ⟨by unfold SlicedNet.abscissa; positivity, (div_lt_one h0).2 (by linarith)⟩
      simp only [u, j]
      nlinarith
    refine ⟨Real.sqrt (1 + u j ^ 2) / 4, ⟨by positivity, ?_⟩, fun t ht => ?_⟩
    · rw [div_lt_one (by norm_num), Real.sqrt_lt' (by norm_num)]
      linarith
    · have key : ((1 - t : ℝ) : ℂ) * SlicedNet.eventPoint 0 0 0 n +
          (t : ℝ) * SlicedNet.bottomPoint n i - c =
          (t * (Real.sqrt (1 + u j ^ 2) / 4) : ℝ) * Complex.exp (α j * Complex.I) := by
        rw [eventPoint_single]
        apply Complex.ext <;>
          simp only [hc, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, SlicedNet.bottomPoint,
            α, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, Real.sin_arctan,
            Real.cos_arctan]
        · field_simp
          simp only [u, j]
          ring
        · field_simp
          ring
      show f _ = _
      rw [key, hfα j _ (by positivity)]

/-- The vertex and the half-edges of a picture with one vertex go to the centre and the radii to
the middles of the sides of the standard polygon, by an orientation-preserving embedding of the
plane that carries the square inside the open disc. -/
theorem exists_starMap (n : ℕ) :
    ∃ g : ℂ → ℂ, Continuous g ∧ Function.Injective g ∧
      (∀ p, IsPlaneOrientationPreservingAt g p) ∧
      g (SlicedNet.eventPoint 0 0 0 n) = 0 ∧
      (∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → z.im ∈ Icc (0 : ℝ) 1 → g z ∈ ball 0 1) ∧
      ∀ i, i < n → ∃ R ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t →
        g ((1 - t : ℝ) * SlicedNet.eventPoint 0 0 0 n + (t : ℝ) * SlicedNet.bottomPoint n i) =
          (t * R : ℝ) * sideMiddle n i := by
  let β : Fin n → ℝ := fun i => 2 * π * (((i : ℕ) + 1 / 2) / n)
  have hn : ∀ i : Fin n, (0 : ℝ) < n := fun i => by exact_mod_cast i.pos
  have hβ : StrictMono β := fun i j hij => by
    have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    have := hn i
    simp only [β]
    gcongr
  have hβ' : ∀ i j, β i < β j + 2 * π := fun i j => by
    have h1 : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    have h2 : (((i : ℕ) : ℝ) + 1 / 2) / n < 1 := (div_lt_one (hn i)).2 (by linarith)
    have h3 : (0 : ℝ) ≤ (((j : ℕ) : ℝ) + 1 / 2) / n := by positivity
    simp only [β]
    nlinarith [Real.pi_pos]
  obtain ⟨g, h1, h2, h3, h4, h5, h6⟩ := exists_pictureMap β hβ hβ'
  exact ⟨g, h1, h2, h3, h4, h5, fun i hi => h6 ⟨i, hi⟩⟩

end Canon.StringNet
