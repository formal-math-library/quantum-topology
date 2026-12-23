/-
Tests for the relative links and the relative skein modules.
-/
import Canon.Skein.Module.RelativeSkein
import Canon.Homfly.SkeinModule
import Canon.Lemmas.Skein.RelativeSkein.Framed
import Canon.Lemmas.Skein.RelativeSkein.Translation
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Tests for relative skein modules

* Marked points: they lie on the boundary and each oriented arc joins an input to an output; an
  arc is in the interior between its ends and transverse to the boundary at them.
* Structures: an oriented link does not contain its reverse and an unoriented one does; a framing
  counts up to positive multiples and multiples of the velocity; at a marked point it is the given
  vector, tangent to the boundary.
* Pictures: the crossings and the smoothing of the HOMFLYPT construction have the standard shapes
  and directions.
* Isotopy: it identifies a link with its translates, and in the slab, where it fixes the boundary,
  it keeps the pairs of marked points that the arcs join.
* The module: it has the universal property for any expressions, is free when there are none, and
  in the slab the HOMFLYPT relations hold between two-strand braids, whose classes are not zero
  for `z = v⁻¹ - v`.
-/

noncomputable section

namespace RelativeSkeinSanity

open Set Finsupp Skein Skein.RelativeLink
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : LinkStructure} {inputs outputs : Finset M}
  {ν : ∀ x : M, TangentSpace I x}

/-! ### Marked points -/

/-- An oriented relative link has one arc for each input and one for each output. -/
theorem numArcs_eq_card (T : RelativeLink I M σ inputs outputs ν) (h : σ.oriented) :
    T.numArcs = inputs.card ∧ T.numArcs = outputs.card := by
  have h0 : Function.Injective fun i => T.arc i 0 := fun i j h =>
    (T.injective_arc' i j 0 (left_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one) h).1
  have h1 : Function.Injective fun i => T.arc i 1 := fun i j h =>
    (T.injective_arc' i j 1 (right_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one) h).1
  constructor
  · rw [← Set.ncard_coe_finset inputs, ← (T.range_oriented' h).1,
      Set.ncard_range_of_injective h0, Nat.card_fin]
  · rw [← Set.ncard_coe_finset outputs, ← (T.range_oriented' h).2,
      Set.ncard_range_of_injective h1, Nat.card_fin]

/-- With or without orientation, every marked point lies on the boundary, at the end of an arc. -/
theorem mem_boundary_of_mem (T : RelativeLink I M σ inputs outputs ν) {x : M}
    (hx : x ∈ inputs ∨ x ∈ outputs) :
    x ∈ I.boundary M ∧ ∃ i, T.arc i 0 = x ∨ T.arc i 1 = x := by
  have h : x ∈ range (fun i => T.arc i 0) ∪ range (fun i => T.arc i 1) := by
    rw [T.range_ends']
    exact hx
  rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨(T.arc_mem_boundary_iff' i 0 (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl), i, Or.inl rfl⟩
  · exact ⟨(T.arc_mem_boundary_iff' i 1 (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl), i,
      Or.inr rfl⟩

/-- Without marked points a relative link has no arcs: it is a link in the interior. -/
theorem numArcs_eq_zero (T : RelativeLink I M σ ∅ ∅ ν) : T.numArcs = 0 := by
  by_contra h
  have h' : T.arc ⟨0, Nat.pos_of_ne_zero h⟩ 0 ∈ (∅ : Set M) := by
    have := T.range_ends'
    simp only [Finset.coe_empty, union_self] at this
    rw [← this]
    exact Or.inl ⟨_, rfl⟩
  exact h'

/-- In the slab an arc touches the two planes at its ends only. -/
theorem slab_arc_mem_interior :
    ∀ {inputs outputs : Finset RibbonGraphB.SlabSpace}
      (T : RelativeLink RibbonGraphB.slabModel RibbonGraphB.SlabSpace LinkStructure.orientedOnly
        inputs outputs fun _ => 0)
      (i : Fin T.numArcs) {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 →
        T.arc i t ∈ RibbonGraphB.slabModel.interior RibbonGraphB.SlabSpace := by
  intro inputs outputs T i t ht
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff,
    T.arc_mem_boundary_iff' i t (Ioo_subset_Icc_self ht)]
  rintro (h | h) <;> linarith [ht.1, ht.2]

/-- An output needs an input: no oriented relative link of the slab has no input and one
output. -/
theorem slab_output_needs_input (x : RibbonGraphB.SlabSpace) :
    IsEmpty (RelativeLink RibbonGraphB.slabModel RibbonGraphB.SlabSpace
      LinkStructure.orientedOnly ∅ {x} fun _ => 0) :=
  ⟨fun T => by
    obtain ⟨h0, h1⟩ := numArcs_eq_card T rfl
    simp at h0 h1
    omega⟩

/-- In the slab an arc leaves its input with a velocity of non-zero height. -/
theorem velocity_height_ne_zero {inputs outputs : Finset RibbonGraphB.SlabSpace}
    (T : RelativeLink RibbonGraphB.slabModel RibbonGraphB.SlabSpace LinkStructure.orientedOnly
      inputs outputs fun _ => 0)
    (i : Fin T.numArcs) :
    (show ℝ × ℝ × ℝ from mfderivWithin 𝓘(ℝ, ℝ) RibbonGraphB.slabModel (T.arc i) (Icc 0 1) 0
      (1 : ℝ)).2.2 ≠ 0 := fun h =>
  T.transverse' i 0 (Or.inl rfl) (RibbonGraphB.mem_boundaryTangentSpace_of_height_eq_zero
    ((T.arc_mem_boundary_iff' i 0 (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl)) h)

/-- The curve `u ↦ (u, 0, u²)` of the slab, tangent to the bottom plane at its start, is not an
arc of a relative oriented link. -/
theorem tangent_curve_not_arc {inputs outputs : Finset RibbonGraphB.SlabSpace}
    (T : RelativeLink RibbonGraphB.slabModel RibbonGraphB.SlabSpace LinkStructure.orientedOnly
      inputs outputs fun _ => 0)
    (i : Fin T.numArcs) :
    T.arc i ≠ fun u => RibbonGraphB.slabClamp (u, 0, u ^ 2) := by
  intro h
  apply velocity_height_ne_zero T i
  have hc : ContDiff ℝ ∞ fun u : ℝ => ((u, 0, u ^ 2) : ℝ × ℝ × ℝ) :=
    contDiff_id.prodMk (contDiff_const.prodMk (contDiff_id.pow 2))
  rw [h, RibbonGraphB.mfderivWithin_slabCurve hc
    (fun u hu => ⟨sq_nonneg u, pow_le_one₀ hu.1 hu.2⟩) (left_mem_Icc.2 zero_le_one)]
  have hd : HasDerivAt (fun u : ℝ => ((u, 0, u ^ 2) : ℝ × ℝ × ℝ)) (1, 0, 0) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).prodMk
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_pow 2 (0 : ℝ)))
  rw [hd.deriv]

/-! ### Structures -/

/-- The orientation is recorded: an oriented link whose only component is the standard unknot
does not pass through `(1, 0, 0)` with the velocity `(0, -1, 0)`. -/
theorem figure_unknot
    (T : RelativeLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) LinkStructure.orientedOnly ∅ ∅ fun _ => 0)
    (h : T.numArcs = 0) (hL : ∀ j t, T.loops j t = Knot.unknot 0 t) :
    (⟨!₂[1, 0, 0], !₂[0, -1, 0], 0⟩ : Σ p : EuclideanSpace ℝ (Fin 3),
      TangentSpace (𝓡 3) p × TangentSpace (𝓡 3) p) ∉ T.figure := by
  rw [mem_figure_iff]
  rintro (⟨i, -⟩ | ⟨j, t, c, hc, hw⟩)
  · exact (Fin.cast h i).elim0
  · have hd : HasDerivAt (Knot.unknot 0) !₂[-Real.sin t, Real.cos t, 0] t :=
      Knot.hasDerivAt_unknotCurve t
    have hfun : (T.loops j : ℝ → EuclideanSpace ℝ (Fin 3)) = Knot.unknot 0 := funext (hL j)
    have h1 : Knot.unknot 0 t = !₂[1, 0, 0] := (hL j t).symm.trans (congrArg (fun w => w.1) hw).symm
    have h2 : (show EuclideanSpace ℝ (Fin 3) from
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (T.loops j) t (1 : ℝ)) = !₂[0, -1, 0] :=
      (congrArg (fun w : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) =>
        (show EuclideanSpace ℝ (Fin 3) from w.2)) hw).symm
    rw [hfun, mfderiv_eq_fderiv] at h2
    have h3 : c • deriv (Knot.unknot 0) t = !₂[0, -1, 0] := h2
    rw [hd.deriv] at h3
    have hcos : Real.cos t = 1 := by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h1
      simpa [Knot.unknot, Knot.unknotCurve] using this
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h3
    simp [hcos] at this
    linarith

/-- An unoriented unframed curve has both velocities and every second vector; an oriented one
only the positive velocities. -/
theorem pointFigure_orientation :
    let v : TangentSpace (𝓡 3) (0 : EuclideanSpace ℝ (Fin 3)) :=
      (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))
    (⟨0, -v, v⟩ : Σ p : EuclideanSpace ℝ (Fin 3),
        TangentSpace (𝓡 3) p × TangentSpace (𝓡 3) p) ∈
        pointFigure (I := 𝓡 3) ⟨false, false⟩ (0 : EuclideanSpace ℝ (Fin 3)) v
          (fun h => absurd h Bool.false_ne_true) ∧
      (⟨0, -v, v⟩ : Σ p : EuclideanSpace ℝ (Fin 3),
        TangentSpace (𝓡 3) p × TangentSpace (𝓡 3) p) ∉
        pointFigure (I := 𝓡 3) ⟨true, false⟩ (0 : EuclideanSpace ℝ (Fin 3)) v
          (fun h => absurd h Bool.false_ne_true) := by
  intro v
  refine ⟨⟨-1, v, by norm_num, fun h => absurd h Bool.false_ne_true,
    fun h => absurd h Bool.false_ne_true, by rw [neg_one_smul]⟩, ?_⟩
  rintro ⟨c, u, -, hc, -, h⟩
  have h1 : (-v : TangentSpace (𝓡 3) (0 : EuclideanSpace ℝ (Fin 3))) = c • v :=
    congrArg Prod.fst (eq_of_heq (Sigma.mk.inj h).2)
  have h1' : -(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) = c • !₂[1, 0, 0] := h1
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h1'
  simp at h2
  linarith [hc rfl]

/-- A framing counts up to positive multiples and up to multiples of the velocity: for the
velocity `(1, 0, 0)` and the framing `(0, 1, 0)` the vector `(5, 2, 0)` is allowed, the opposite
framing and the velocity are not. -/
theorem pointFigure_framing :
    let v : TangentSpace (𝓡 3) (0 : EuclideanSpace ℝ (Fin 3)) :=
      (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))
    let f : TangentSpace (𝓡 3) (0 : EuclideanSpace ℝ (Fin 3)) :=
      (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3))
    let P := pointFigure (I := 𝓡 3) ⟨true, true⟩ (0 : EuclideanSpace ℝ (Fin 3)) v fun _ => f
    (⟨0, v, 5 • v + 2 • f⟩ : Σ p : EuclideanSpace ℝ (Fin 3),
        TangentSpace (𝓡 3) p × TangentSpace (𝓡 3) p) ∈ P ∧
      (⟨0, v, -f⟩ : Σ p : EuclideanSpace ℝ (Fin 3),
        TangentSpace (𝓡 3) p × TangentSpace (𝓡 3) p) ∉ P ∧
      (⟨0, v, v⟩ : Σ p : EuclideanSpace ℝ (Fin 3),
        TangentSpace (𝓡 3) p × TangentSpace (𝓡 3) p) ∉ P := by
  intro v f P
  refine ⟨⟨1, 5 • v + 2 • f, one_ne_zero, fun _ => one_pos, fun _ => ⟨2, two_pos, 5, ?_⟩,
    by rw [one_smul]⟩, ?_, ?_⟩
  · rw [add_comm, ← Nat.cast_smul_eq_nsmul ℝ 5 v, ← Nat.cast_smul_eq_nsmul ℝ 2 f]
    norm_num
  all_goals
    rintro ⟨c, u, -, -, hu, h⟩
    obtain ⟨a, ha, b, rfl⟩ := hu rfl
    have h1 := congrArg (fun p : TangentSpace (𝓡 3) (0 : EuclideanSpace ℝ (Fin 3)) ×
      TangentSpace (𝓡 3) (0 : EuclideanSpace ℝ (Fin 3)) => (show EuclideanSpace ℝ (Fin 3) from p.2))
      (eq_of_heq (Sigma.mk.inj h).2)
  · have h2 : -(!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) =
        a • !₂[0, 1, 0] + b • !₂[1, 0, 0] := h1
    have h3 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h2
    simp at h3
    linarith
  · have h2 : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) =
        a • !₂[0, 1, 0] + b • !₂[1, 0, 0] := h1
    have h3 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h2
    simp at h3
    linarith

/-- The framing at the start of an arc is the given vector, and in the slab it is horizontal. -/
theorem slab_framing_start {inputs outputs : Finset RibbonGraphB.SlabSpace}
    {ν : ∀ x : RibbonGraphB.SlabSpace, TangentSpace RibbonGraphB.slabModel x}
    (T : RelativeLink RibbonGraphB.slabModel RibbonGraphB.SlabSpace ⟨true, true⟩ inputs outputs ν)
    (i : Fin T.numArcs) :
    T.arcFraming rfl i 0 = ν (T.arc i 0) ∧
      (show ℝ × ℝ × ℝ from ν (T.arc i 0)).2.2 = 0 :=
  ⟨(T.arcFraming_end' rfl i 0 (Or.inl rfl)).1,
    RibbonGraphB.height_eq_zero_of_mem_boundaryTangentSpace
      (T.arcFraming_end' rfl i 0 (Or.inl rfl)).2⟩

/-- The identity braid framed by `(0, 1, 0)` is an oriented framed relative link with two inputs
and two outputs. -/
theorem framed_example :
    RelativeSkeinSlab.framedBraid.numArcs = RelativeSkeinSlab.bottomPoints.card ∧
      RelativeSkeinSlab.framedBraid.numArcs = RelativeSkeinSlab.topPoints.card :=
  numArcs_eq_card RelativeSkeinSlab.framedBraid rfl

/-- A map carries a point with both of its vectors by its differential: doubling space doubles
all three. -/
theorem mapFigurePoint_double (v u : EuclideanSpace ℝ (Fin 3)) :
    mapFigurePoint (I := 𝓡 3) (J := 𝓡 3) (fun p : EuclideanSpace ℝ (Fin 3) => (2 : ℝ) • p)
        ⟨!₂[1, 0, 0], v, u⟩ =
      ⟨(2 : ℝ) • !₂[1, 0, 0], (2 : ℝ) • v, (2 : ℝ) • u⟩ := by
  have h : ∀ w : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) (𝓡 3) (fun p : EuclideanSpace ℝ (Fin 3) => (2 : ℝ) • p) !₂[1, 0, 0] w =
        (2 : ℝ) • w := fun w => by
    rw [mfderiv_eq_fderiv,
      (show HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => (2 : ℝ) • p) _ _ from
        (hasFDerivAt_id (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))).const_smul (2 : ℝ)).fderiv]
    rfl
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (h v) (h u)))

/-- Without orientation an arc may have both its ends among the inputs: a framed cap on the
bottom plane of the slab, as for the Kauffman bracket. -/
theorem unoriented_cap :
    ∃ T : RelativeLink RibbonGraphB.slabModel RibbonGraphB.SlabSpace ⟨false, true⟩
        (open scoped Classical in
          {RibbonGraphB.slabClamp (1, 0, 0), RibbonGraphB.slabClamp (-1, 0, 0)}) ∅
        (fun _ => ((0, 1, 0) : ℝ × ℝ × ℝ)),
      T.numArcs = 1 :=
  ⟨RelativeSkeinSlab.capLink, rfl⟩

/-! ### The standard pictures -/

theorem hasDerivAt_of_coords {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    {v : EuclideanSpace ℝ (Fin 3)} (h : ∀ k, HasDerivAt (fun u => γ u k) (v k) t) :
    HasDerivAt γ v t := by
  have := (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.2 h)
  exact this

/-- The strand along the first axis runs over in the positive crossing and under in the negative
one, in the direction of increasing first coordinate in both. -/
theorem crossing_overStrand :
    (⟨!₂[2, 0, 0], !₂[1, 0, 0], 0⟩ : Σ p : EuclideanSpace ℝ (Fin 3),
        TangentSpace (𝓡 3) p × TangentSpace (𝓡 3) p) ∈ orientedPicture positiveCrossing ∧
      (∀ t, positiveCrossing 0 t = !₂[t, 0, Skein.hill t]) ∧
      ∀ t, negativeCrossing 0 t = !₂[t, 0, -Skein.hill t] := by
  refine ⟨mem_orientedPicture_iff.2 ⟨0, 2, 1, one_pos, ?_⟩, fun t => rfl, fun t => by
    simp [negativeCrossing, Knot.mirrorMap_apply, Knot.overArc]⟩
  have hh : Skein.hill =ᶠ[nhds (2 : ℝ)] fun _ => 0 :=
    (lt_mem_nhds (show (1 : ℝ) < 2 by norm_num)).mono fun x hx =>
      Skein.hill_of_one_le (by rw [abs_of_pos (by linarith)]; linarith)
  have hd : HasDerivAt (positiveCrossing 0) !₂[1, 0, 0] 2 := hasDerivAt_of_coords fun k => by
    fin_cases k
    · simpa [positiveCrossing, Knot.overArc, Function.id_def] using hasDerivAt_id (2 : ℝ)
    · simpa [positiveCrossing, Knot.overArc] using hasDerivAt_const (2 : ℝ) (0 : ℝ)
    · simpa [positiveCrossing, Knot.overArc] using
        (hasDerivAt_const (2 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hh
  refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
  · show !₂[(2 : ℝ), 0, 0] = !₂[2, 0, Skein.hill 2]
    rw [Skein.hill_of_one_le (by norm_num)]
  · rw [hd.deriv, one_smul]

/-- As sets the standard positive crossing and the smoothing are those of the skein triples of
links of a manifold. -/
theorem range_pictures :
    (⋃ i, range (positiveCrossing i)) = Knot.crossingArcs ∧
      (⋃ i, range (orientedSmoothing i)) = Knot.smoothingArcs := by
  constructor <;> ext p <;> simp only [mem_iUnion, mem_range, Fin.exists_fin_two]
  · constructor
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨p 0, by ext k; fin_cases k <;>
          simp [positiveCrossing, Knot.overArc, h1, h2]⟩
      · exact Or.inr ⟨p 1, by ext k; fin_cases k <;>
          simp [positiveCrossing, Knot.underArc, h1, h2]⟩
  · constructor
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> refine ⟨rfl, ?_⟩ <;>
        simp [orientedSmoothing, orientedSmoothingArc] <;> ring_nf <;>
        simp [abs_of_pos (Skein.smoothAbs_pos t)]
    · rintro ⟨h1, h2⟩
      rcases (abs_eq (Skein.smoothAbs_pos _).le).1 h2 with h | h
      · exact Or.inl ⟨p 0 + p 1, by
          ext k; fin_cases k <;> simp [orientedSmoothing, orientedSmoothingArc, h1] <;> linarith⟩
      · exact Or.inr ⟨p 0 + p 1, by
          ext k; fin_cases k <;> simp [orientedSmoothing, orientedSmoothingArc, h1] <;> linarith⟩

/-- Both strands of the smoothing advance in the directions of the strands of the crossing: the
sum of the first two coordinates increases along them. -/
theorem smoothing_advances (i : Fin 2) (s : ℝ) :
    orientedSmoothing i s 0 + orientedSmoothing i s 1 = s := by
  fin_cases i <;> simp [orientedSmoothing, orientedSmoothingArc] <;> ring

/-! ### The module -/

variable (o : Manifold.Orientation I M) (R : Type*) [CommRing R]
  (rels : Set (List (R × LinkFigure (𝓡 3) (EuclideanSpace ℝ (Fin 3)))))

/-- Isotopic relative links have the same class. -/
theorem mk_eq_of_isotopic {T T' : RelativeLink I M σ inputs outputs ν} (h : T.Isotopic T') :
    relativeSkeinModule.mk o R rels T = relativeSkeinModule.mk o R rels T' := by
  rw [relativeSkeinModule.mk, relativeSkeinModule.mk,
    show Class.of T = Class.of T' from Quot.sound h]

/-- Every relative link is isotopic to itself. -/
theorem isotopic_refl (T : RelativeLink I M σ inputs outputs ν) : T.Isotopic T := by
  refine ⟨fun _ => id, contMDiff_snd, fun _ => rfl, fun _ => ⟨Diffeomorph.refl I M ∞, rfl⟩,
    fun _ _ _ => rfl, ?_⟩
  have h : (mapFigurePoint (I := I) (J := I) (id : M → M)) = id := funext fun w => by
    simp only [mapFigurePoint, mfderiv_id, ContinuousLinearMap.id_apply, id_eq]
  rw [h, image_id]

/-- A skein expression formed from relative links is zero in the module. -/
theorem mk_relation {e : List (R × LinkFigure (𝓡 3) (EuclideanSpace ℝ (Fin 3)))} (he : e ∈ rels)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ)
    (T : Fin e.length → RelativeLink I M σ inputs outputs ν)
    (hT : ∀ k, (T k).HasPicture φ (e.get k).2) (hout : ∀ k l, CoincideOutside φ (T k) (T l)) :
    ∑ k, (e.get k).1 • relativeSkeinModule.mk o R rels (T k) = 0 := by
  let q := Submodule.mkQ (Submodule.span R (relativeRelators o R σ rels inputs outputs ν))
  have h : q (∑ k, single (Class.of (T k)) (e.get k).1) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.subset_span ⟨e, he, φ, hφ, T, hT, hout, rfl⟩)
  rw [map_sum] at h
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h
  rw [← mul_one (e.get k).1, ← smul_eq_mul, ← smul_single, map_smul, smul_eq_mul, mul_one]
  rfl

/-- The universal property: a function of relative links that is invariant under isotopy and
satisfies every skein expression extends uniquely to a linear map. -/
theorem exists_lift {N : Type*} [AddCommGroup N] [Module R N]
    (g : RelativeLink I M σ inputs outputs ν → N)
    (hg : ∀ T T' : RelativeLink I M σ inputs outputs ν, T.Isotopic T' → g T = g T')
    (hrel : ∀ e ∈ rels, ∀ φ : EuclideanSpace ℝ (Fin 3) → M, IsOrientedBall o φ →
      ∀ T : Fin e.length → RelativeLink I M σ inputs outputs ν,
        (∀ k, (T k).HasPicture φ (e.get k).2) → (∀ k l, CoincideOutside φ (T k) (T l)) →
        ∑ k, (e.get k).1 • g (T k) = 0) :
    ∃! f : relativeSkeinModule o R σ rels inputs outputs ν →ₗ[R] N,
      ∀ T, f (relativeSkeinModule.mk o R rels T) = g T := by
  let gc : Class I M σ inputs outputs ν → N := Quot.lift g hg
  have hle : Submodule.span R (relativeRelators o R σ rels inputs outputs ν) ≤
      LinearMap.ker (Finsupp.linearCombination R gc) := by
    rw [Submodule.span_le]
    rintro x ⟨e, he, φ, hφ, T, hT, hout, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sum, linearCombination_single]
    exact hrel e he φ hφ T hT hout
  let f : relativeSkeinModule o R σ rels inputs outputs ν →ₗ[R] N :=
    Submodule.liftQ _ (Finsupp.linearCombination R gc) hle
  refine ⟨f, fun T => ?_, fun ψ hψ => ?_⟩
  · show Finsupp.linearCombination R gc (single (Class.of T) 1) = g T
    rw [linearCombination_single, one_smul]
    rfl
  · refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective
      (Submodule.span R (relativeRelators o R σ rels inputs outputs ν)) x
    induction y using Finsupp.induction_linear with
    | zero =>
      exact (map_zero (ψ.comp (Submodule.mkQ _))).trans (map_zero (f.comp (Submodule.mkQ _))).symm
    | add a b ha hb =>
      exact (map_add (ψ.comp (Submodule.mkQ _)) a b).trans
        ((congrArg₂ (· + ·) ha hb).trans (map_add (f.comp (Submodule.mkQ _)) a b).symm)
    | single c r =>
      induction c using Quot.inductionOn with
      | h T =>
        have e : (single (Quot.mk _ T) r : Class I M σ inputs outputs ν →₀ R) =
            r • single (Class.of T) 1 := by
          rw [smul_single, smul_eq_mul, mul_one]; rfl
        rw [e]
        refine (map_smul (ψ.comp (Submodule.mkQ _)) r _).trans
          (Eq.trans ?_ (map_smul (f.comp (Submodule.mkQ _)) r _).symm)
        refine congrArg (r • ·) ((hψ T).trans ?_)
        show g T = Finsupp.linearCombination R gc (single (Class.of T) 1)
        rw [linearCombination_single, one_smul]
        rfl

/-- Without expressions the module is free on the isotopy classes. -/
theorem free_of_no_expressions :
    ∃ e : relativeSkeinModule o R σ ∅ inputs outputs ν ≃ₗ[R] (Class I M σ inputs outputs ν →₀ R),
      ∀ T, e (relativeSkeinModule.mk o R ∅ T) = single (Class.of T) 1 := by
  have h : relativeRelators o R σ ∅ inputs outputs ν = ∅ :=
    eq_empty_of_forall_notMem fun x ⟨e, he, _⟩ => he
  exact ⟨Submodule.quotEquivOfEqBot _ (by rw [h, Submodule.span_empty]), fun T => rfl⟩

variable (v : Rˣ) (z : R)

/-- For `z = v⁻¹ - v` a linear form of the HOMFLYPT module takes the value `1` on every link. -/
theorem exists_augmentation :
    ∃ ε : relativeSkeinModule o R LinkStructure.orientedOnly
        (homflyptExpressions R v (((v⁻¹ : Rˣ) : R) - (v : R))) inputs outputs ν →ₗ[R] R,
      ∀ T, ε (relativeSkeinModule.mk o R _ T) = 1 := by
  obtain ⟨ε, hε, -⟩ := exists_lift (inputs := inputs) (outputs := outputs) (ν := ν)
    (σ := LinkStructure.orientedOnly) o R
    (homflyptExpressions R v (((v⁻¹ : Rˣ) : R) - (v : R))) (fun _ => (1 : R))
    (fun _ _ _ => rfl) (by
      rintro e (rfl | rfl) φ hφ T hT hout <;> simp [Fin.sum_univ_three, Fin.sum_univ_two]
      ring)
  exact ⟨ε, hε⟩

/-- In space, without marked points, a linear form takes the value `1` on every link when
`z = v⁻¹ - v`. -/
theorem space_augmentation :
    ∀ (v : ℚˣ),
      ∃ ε : relativeSkeinModule (Manifold.Orientation.euclidean 3) ℚ LinkStructure.orientedOnly
          (homflyptExpressions ℚ v (((v⁻¹ : ℚˣ) : ℚ) - (v : ℚ)))
          (∅ : Finset (EuclideanSpace ℝ (Fin 3))) ∅ (fun _ => 0) →ₗ[ℚ] ℚ,
        ∀ T, ε (relativeSkeinModule.mk (Manifold.Orientation.euclidean 3) ℚ _ T) = 1 :=
  fun v => exists_augmentation _ ℚ v

/-- With different numbers of inputs and outputs the oriented module is zero. -/
theorem subsingleton_of_card_ne (hσ : σ.oriented) (h : inputs.card ≠ outputs.card) :
    Subsingleton (relativeSkeinModule o R σ rels inputs outputs ν) := by
  have : IsEmpty (Class I M σ inputs outputs ν) :=
    ⟨fun c => Quot.inductionOn c fun T =>
      h ((numArcs_eq_card T hσ).1.symm.trans (numArcs_eq_card T hσ).2)⟩
  exact Function.Surjective.subsingleton (Submodule.mkQ_surjective
    (Submodule.span R (relativeRelators o R σ rels inputs outputs ν)))

/-- An expression applies only to links that show its pictures: when a ball with a trivial knot
is set to zero, the empty link of space is not zero. -/
theorem emptyLink_ne_zero :
    ∀ T : RelativeLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) LinkStructure.orientedOnly ∅ ∅
      (fun _ => 0), T.figure = ∅ →
      relativeSkeinModule.mk (Manifold.Orientation.euclidean 3) ℚ
        {[((1 : ℚ), orientedPicture fun _ : Fin 1 => Knot.unknot 0)]} T ≠ 0 := by
  classical
  intro T hT h
  obtain ⟨f, hf, -⟩ := exists_lift (inputs := (∅ : Finset (EuclideanSpace ℝ (Fin 3))))
    (outputs := ∅) (σ := LinkStructure.orientedOnly) (ν := fun _ => 0)
    (Manifold.Orientation.euclidean 3) ℚ
    {[((1 : ℚ), orientedPicture fun _ : Fin 1 => Knot.unknot 0)]}
    (fun T => if T.figure = ∅ then (1 : ℚ) else 0)
    (fun T T' ⟨Φ, _, _, _, _, h⟩ => by simp only [← h, image_eq_empty])
    (by
      rintro e (rfl : e = _) φ - T hT -
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [if_neg, smul_zero]
      intro h0
      have hk := hT k
      simp only [List.get_eq_getElem] at hk
      obtain ⟨k, hk'⟩ := k
      obtain rfl : k = 0 := by simpa using hk'
      simp only [HasPicture, h0, mem_empty_iff_false, false_and, ofPred_false,
        List.getElem_cons_zero] at hk
      have hmem : (⟨Knot.unknot 0 0, deriv (Knot.unknot 0) 0, 0⟩ :
          Σ p : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) p × TangentSpace (𝓡 3) p) ∈
          {w ∈ orientedPicture (fun _ : Fin 1 => Knot.unknot 0) | w.1 ∈ standardBall} :=
        ⟨mem_orientedPicture_iff.2 ⟨0, 0, 1, one_pos,
          Bundle.TotalSpace.ext rfl (heq_of_eq (one_smul ℝ _).symm)⟩,
          RelativeSkeinSlab.unknot_mem_standardBall 0⟩
      rw [eq_comm, image_eq_empty] at hk
      exact (hk ▸ hmem : _ ∈ (∅ : Set _)))
  have := hf T
  rw [h, map_zero, if_pos hT] at this
  exact zero_ne_one this

/-- An expression applies only to links that agree outside the ball: the difference of two empty
balls identifies no empty link with a non-empty one. -/
theorem emptyLink_ne_of_nonempty :
    ∀ T T' : RelativeLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) LinkStructure.orientedOnly ∅ ∅
      (fun _ => 0), T.figure = ∅ → T'.figure ≠ ∅ →
      relativeSkeinModule.mk (Manifold.Orientation.euclidean 3) ℚ {[((1 : ℚ), ∅), (-1, ∅)]} T ≠
        relativeSkeinModule.mk (Manifold.Orientation.euclidean 3) ℚ {[((1 : ℚ), ∅), (-1, ∅)]}
          T' := by
  classical
  intro T T' hT hT' h
  obtain ⟨f, hf, -⟩ := exists_lift (inputs := (∅ : Finset (EuclideanSpace ℝ (Fin 3))))
    (outputs := ∅) (σ := LinkStructure.orientedOnly) (ν := fun _ => 0)
    (Manifold.Orientation.euclidean 3) ℚ {[((1 : ℚ), ∅), (-1, ∅)]}
    (fun T => if T.figure = ∅ then (1 : ℚ) else 0)
    (fun T T' ⟨Φ, _, _, _, _, h⟩ => by simp only [← h, image_eq_empty])
    (by
      rintro e (rfl : e = _) φ - T hT hout
      have hfig : (T (0 : Fin 2)).figure = (T (1 : Fin 2)).figure := by
        have h0 : _ = _ := hT (0 : Fin 2)
        have h1 : _ = _ := hT (1 : Fin 2)
        ext w
        by_cases hw : w.1 ∈ φ '' standardBall
        · exact ⟨fun h => ((Set.ext_iff.1 (h0.trans h1.symm) w).1 ⟨h, hw⟩).1,
            fun h => ((Set.ext_iff.1 (h0.trans h1.symm) w).2 ⟨h, hw⟩).1⟩
        · exact ⟨fun h => ((Set.ext_iff.1 (hout (0 : Fin 2) (1 : Fin 2)) w).1 ⟨h, hw⟩).1,
            fun h => ((Set.ext_iff.1 (hout (0 : Fin 2) (1 : Fin 2)) w).2 ⟨h, hw⟩).1⟩
      refine (Fin.sum_univ_two _).trans ?_
      show (1 : ℚ) • _ + (-1 : ℚ) • _ = 0
      rw [hfig, ← add_smul]
      norm_num)
  have h1 := (hf T).symm.trans ((congrArg f h).trans (hf T'))
  rw [if_pos hT, if_neg hT'] at h1
  exact one_ne_zero h1

/-! ### Isotopy -/

/-- In space a translated link has the same class: isotopy identifies different links. -/
theorem translated_link_eq :
    ∀ (a : EuclideanSpace ℝ (Fin 3))
      (T T' : RelativeLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) LinkStructure.orientedOnly ∅ ∅
        fun _ => 0),
      T'.figure = mapFigurePoint (fun p : EuclideanSpace ℝ (Fin 3) => p + a) '' T.figure →
      relativeSkeinModule.mk (Manifold.Orientation.euclidean 3) ℚ ∅ T =
        relativeSkeinModule.mk (Manifold.Orientation.euclidean 3) ℚ ∅ T' := by
  intro a T T' h
  refine mk_eq_of_isotopic _ _ _ ⟨fun t p => p + t • a, ?_, fun p => by simp, fun t => ?_,
    fun t x hx => ?_, ?_⟩
  · exact contMDiff_snd.add (contMDiff_fst.smul contMDiff_const)
  · exact ⟨{ Equiv.addRight (t • a) with
      contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
      contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }, rfl⟩
  · exact absurd hx (by rw [ModelWithCorners.Boundaryless.boundary_eq_empty]; exact id)
  · simp only [one_smul]
    exact h.symm

/-- The standard unknot and its translation are different links with one class. -/
theorem translated_circle :
    RelativeSkeinSpace.circleLink.figure ≠ RelativeSkeinSpace.shiftedLink.figure ∧
      relativeSkeinModule.mk (Manifold.Orientation.euclidean 3) ℚ ∅
          RelativeSkeinSpace.circleLink =
        relativeSkeinModule.mk (Manifold.Orientation.euclidean 3) ℚ ∅
          RelativeSkeinSpace.shiftedLink :=
  ⟨RelativeSkeinSpace.figure_shiftedLink_ne,
    translated_link_eq _ _ _ RelativeSkeinSpace.figure_shiftedLink⟩

/-- In the slab an isotopy keeps the pairs of marked points that the arcs join. -/
theorem isotopic_endpoints :
    ∀ {inputs outputs : Finset RibbonGraphB.SlabSpace}
      (T T' : RelativeLink RibbonGraphB.slabModel RibbonGraphB.SlabSpace LinkStructure.orientedOnly
        inputs outputs fun _ => 0),
      T'.numLoops = 0 → T.Isotopic T' →
        ∀ i, ∃ j, T'.arc j 0 = T.arc i 0 ∧ T'.arc j 1 = T.arc i 1 := by
  intro inputs outputs T T' hT' ⟨Φ, hΦ, _, _, hfix, hfig⟩ i
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hcont : Continuous (Φ 1) :=
    hΦ.continuous.comp (continuous_const.prodMk continuous_id)
  let f : ℝ → RibbonGraphB.SlabSpace := fun u => Φ 1 (T.arc i u)
  have hf : ContinuousOn f (Icc 0 1) :=
    hcont.comp_continuousOn (T.contMDiffOn_arc' i).continuousOn
  have hcover : ∀ u ∈ Icc (0 : ℝ) 1, ∃ j, f u ∈ T'.arc j '' Icc 0 1 := by
    intro u hu
    have hz : (⟨T.arc i u, mfderivWithin 𝓘(ℝ, ℝ) RibbonGraphB.slabModel (T.arc i) (Icc 0 1) u (1 : ℝ),
        0⟩ : Σ x : RibbonGraphB.SlabSpace,
          TangentSpace RibbonGraphB.slabModel x × TangentSpace RibbonGraphB.slabModel x) ∈
        T.figure :=
      mem_figure_iff.2 (Or.inl ⟨i, u, hu, 1, one_pos,
        Bundle.TotalSpace.ext rfl (heq_of_eq (one_smul ℝ _).symm)⟩)
    have hz' := hfig ▸ mem_image_of_mem (mapFigurePoint (Φ 1)) hz
    rcases mem_figure_iff.1 hz' with ⟨j, v, hv, c, -, e⟩ | ⟨j, -⟩
    · exact ⟨j, v, hv, (congrArg (fun w => w.1) e).symm⟩
    · exact (Fin.cast hT' j).elim0
  have hend : ∀ u ∈ ({0, 1} : Set ℝ), f u = T.arc i u := by
    intro u hu
    have hu' : u ∈ Icc (0 : ℝ) 1 := by rcases hu with rfl | rfl <;> simp
    exact hfix 1 _ ((T.arc_mem_boundary_iff' i u hu').2 hu)
  obtain ⟨j, hj⟩ := hcover 0 h0
  let A := Icc (0 : ℝ) 1 ∩ f ⁻¹' (T'.arc j '' Icc 0 1)
  let B := Icc (0 : ℝ) 1 ∩ f ⁻¹' (⋃ k ∈ {k | k ≠ j}, T'.arc k '' Icc 0 1)
  have hcl : ∀ k, IsClosed (T'.arc k '' Icc 0 1) := fun k =>
    (isCompact_Icc.image_of_continuousOn (T'.contMDiffOn_arc' k).continuousOn).isClosed
  have hA : IsClosed A := hf.preimage_isClosed_of_isClosed isClosed_Icc (hcl j)
  have hB : IsClosed B := hf.preimage_isClosed_of_isClosed isClosed_Icc
    ((Set.toFinite _).isClosed_biUnion fun k _ => hcl k)
  have hone : f 1 ∈ T'.arc j '' Icc 0 1 := by
    by_contra hne
    obtain ⟨k, hk⟩ := hcover 1 h1
    have hkj : k ≠ j := fun e => hne (e ▸ hk)
    obtain ⟨u, -, hua, hub⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc A B hA hB
      (fun u hu => by
        obtain ⟨k, hk⟩ := hcover u hu
        by_cases e : k = j
        · exact Or.inl ⟨hu, e ▸ hk⟩
        · exact Or.inr ⟨hu, mem_biUnion e hk⟩)
      ⟨0, h0, h0, hj⟩ ⟨1, h1, h1, mem_biUnion hkj hk⟩
    obtain ⟨x, hx, ex⟩ := hua.2
    obtain ⟨l, hl, y, hy, ey⟩ := mem_iUnion₂.1 hub.2
    exact hl (T'.injective_arc' l j y hy x hx (ey.trans ex.symm)).1
  obtain ⟨a, ha, ea⟩ := hj
  obtain ⟨b, hb, eb⟩ := hone
  rw [hend 0 (Or.inl rfl)] at ea
  rw [hend 1 (Or.inr rfl)] at eb
  have hin : ∀ (S : RelativeLink RibbonGraphB.slabModel RibbonGraphB.SlabSpace
      LinkStructure.orientedOnly inputs outputs fun _ => 0) (k : Fin S.numArcs),
      S.arc k 0 ∈ (inputs : Set RibbonGraphB.SlabSpace) ∧
        S.arc k 1 ∈ (outputs : Set RibbonGraphB.SlabSpace) := fun S k => by
    rw [← (S.range_oriented' rfl).1, ← (S.range_oriented' rfl).2]
    exact ⟨⟨k, rfl⟩, ⟨k, rfl⟩⟩
  have hdisj : ∀ x : RibbonGraphB.SlabSpace, x ∈ (inputs : Set RibbonGraphB.SlabSpace) →
      x ∈ (outputs : Set RibbonGraphB.SlabSpace) → False := by
    intro x hx hy
    rw [← (T.range_oriented' rfl).1] at hx
    rw [← (T.range_oriented' rfl).2] at hy
    obtain ⟨k, rfl⟩ := hx
    obtain ⟨l, hl⟩ := hy
    exact zero_ne_one (T.injective_arc' k l 0 h0 1 h1 hl.symm).2
  have ha' : a = 0 := by
    rcases (T'.arc_mem_boundary_iff' j a ha).1 (ea ▸ (T.arc_mem_boundary_iff' i 0 h0).2
      (Or.inl rfl)) with rfl | rfl
    · rfl
    · exact (hdisj _ (ea ▸ (hin T i).1) (hin T' j).2).elim
  have hb' : b = 1 := by
    rcases (T'.arc_mem_boundary_iff' j b hb).1 (eb ▸ (T.arc_mem_boundary_iff' i 1 h1).2
      (Or.inr rfl)) with rfl | rfl
    · exact (hdisj _ (hin T' j).1 (eb ▸ (hin T i).2)).elim
    · rfl
  subst ha' hb'
  exact ⟨j, ea, eb⟩

/-! ### Two strands in the slab -/

open RelativeSkeinSlab

/-- The two crossings and the smoothing of two strands in the slab satisfy
`v⁻¹ L₊ - v L₋ - z L₀ = 0`. -/
theorem slab_skein :
    ((v⁻¹ : Rˣ) : R) • relativeSkeinModule.mk RibbonGraphB.slabOrientation R
          (homflyptExpressions R v z) positiveBraid +
        (-(v : R)) • relativeSkeinModule.mk RibbonGraphB.slabOrientation R
          (homflyptExpressions R v z) negativeBraid +
        (-z) • relativeSkeinModule.mk RibbonGraphB.slabOrientation R
          (homflyptExpressions R v z) identityBraid = 0 := by
  obtain ⟨φ, hφ, hp, hm, h0, hpm, hp0⟩ := isSkeinTriple_braids
  have h := mk_relation RibbonGraphB.slabOrientation R (homflyptExpressions R v z) (Or.inl rfl) hφ
    ![positiveBraid, negativeBraid, identityBraid]
    (fun k => by fin_cases k <;> assumption)
    (fun k l => by
      have key : ∀ k : Fin 3, CoincideOutside φ positiveBraid
          (![positiveBraid, negativeBraid, identityBraid] k) := fun k => by
        fin_cases k
        · exact rfl
        · exact hpm
        · exact hp0
      exact (key k).symm.trans (key l))
  exact (Fin.sum_univ_three _).symm.trans h

/-- A small circle beside two strands gives `(v⁻¹ - v) L = z (L ⊔ O)`. -/
theorem slab_trivialUnion :
    (((v⁻¹ : Rˣ) : R) - v) • relativeSkeinModule.mk RibbonGraphB.slabOrientation R
          (homflyptExpressions R v z) identityBraid +
        (-z) • relativeSkeinModule.mk RibbonGraphB.slabOrientation R
          (homflyptExpressions R v z) identityBraidWithCircle = 0 := by
  obtain ⟨φ, hφ, h, h', hc⟩ := isTrivialUnion_braid
  have h2 := mk_relation RibbonGraphB.slabOrientation R (homflyptExpressions R v z) (Or.inr rfl) hφ
    ![identityBraid, identityBraidWithCircle]
    (fun k => by fin_cases k <;> assumption)
    (fun k l => by
      have key : ∀ k : Fin 2, CoincideOutside φ identityBraid
          (![identityBraid, identityBraidWithCircle] k) := fun k => by
        fin_cases k
        · exact rfl
        · exact hc
      exact (key k).symm.trans (key l))
  exact (Fin.sum_univ_two _).symm.trans h2

/-- The identity braid has two inputs and two outputs, starts at height `0` and stops at height
`1`. -/
theorem identityBraid_ends :
    bottomPoints.card = 2 ∧ topPoints.card = 2 ∧
      ∀ i : Fin 2, (identityBraid.arc i 0 : ℝ × ℝ × ℝ).2.2 = 0 ∧
        (identityBraid.arc i 1 : ℝ × ℝ × ℝ).2.2 = 1 :=
  ⟨(numArcs_eq_card identityBraid rfl).1.symm, (numArcs_eq_card identityBraid rfl).2.symm,
    fun _ => ⟨congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (coe_strand (left_mem_Icc.2 zero_le_one)),
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (coe_strand (right_mem_Icc.2 zero_le_one))⟩⟩

/-- The relation over the source's ring. -/
theorem slab_relation :
    ∃ x : relativeSkeinModule RibbonGraphB.slabOrientation
        (LaurentPolynomial (LaurentPolynomial ℤ)) LinkStructure.orientedOnly
        (homflyptExpressions (LaurentPolynomial (LaurentPolynomial ℤ)) Homfly.laurentV
          (LaurentPolynomial.T 1)) bottomPoints topPoints (fun _ => 0),
      x = relativeSkeinModule.mk _ _ _ identityBraid ∧
      ((Homfly.laurentV⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
          LaurentPolynomial (LaurentPolynomial ℤ)) •
          relativeSkeinModule.mk RibbonGraphB.slabOrientation _ _ positiveBraid +
        (-(Homfly.laurentV : LaurentPolynomial (LaurentPolynomial ℤ))) •
          relativeSkeinModule.mk RibbonGraphB.slabOrientation _ _ negativeBraid +
        (-(LaurentPolynomial.T 1 : LaurentPolynomial (LaurentPolynomial ℤ))) • x = 0 :=
  ⟨_, rfl, slab_skein _ _ _⟩

/-- The identity braid is not zero in the module of the slab for `v = 2`, `z = 2⁻¹ - 2`. -/
theorem identityBraid_ne_zero :
    relativeSkeinModule.mk RibbonGraphB.slabOrientation ℚ
      (homflyptExpressions ℚ (Units.mk0 2 two_ne_zero)
        (((Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ : ℚˣ) - (Units.mk0 (2 : ℚ) two_ne_zero : ℚ)))
      identityBraid ≠ 0 := by
  intro h
  obtain ⟨ε, hε⟩ := exists_augmentation (inputs := bottomPoints) (outputs := topPoints)
    (ν := fun _ => 0) RibbonGraphB.slabOrientation ℚ (Units.mk0 (2 : ℚ) two_ne_zero)
  have := hε identityBraid
  rw [h, map_zero] at this
  exact zero_ne_one this

end RelativeSkeinSanity

end
