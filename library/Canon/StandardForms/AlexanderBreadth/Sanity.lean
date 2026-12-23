/-
Tests of the surface of Seifert's algorithm and of the Seifert matrices of a surface.
-/
import Canon.Diagram.Witnesses.Standard
import Canon.Knot.LinkGenus
import Canon.Knot.LinkGenus.Sanity
import Canon.Knot.SeifertMatrix.Sanity
import Canon.Knot.SeifertSurface
import Canon.Diagram.Presents.Sanity
import Canon.Lemmas.Checks.SeifertAlexander
import Canon.Lemmas.Diagram.DualState
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Knot.CreasedDisc
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.FurtherNotions.PretzelSurface
import Canon.Lemmas.FurtherNotions.SurfaceMatrices
import Canon.Lemmas.StandardForms.AlexanderBreadth.AlgorithmType
import Canon.Lemmas.StandardForms.AlexanderBreadth.KnotSurface
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Surface.TypeGenus
import Canon.StandardForms.AlexanderBreadth
import Canon.StandardForms.AlexanderBreadth.Witnesses.Kink
import Mathlib.Tactic

/-!
# Tests of the surface of Seifert's algorithm

* Diagrams of knots: from an oriented code the algorithm builds a surface for a knot exactly when
  it is a diagram of the knot.  Whatever it builds from a connected diagram is a connected Seifert
  surface, whose genus is given by the numbers of crossings and of Seifert circles.
* Examples with crossings: surfaces of genus one of the figure-eight knot and of the trefoil, discs
  from the diagram of the unknot with one crossing.  In the last case the window about the
  crossing, its smoothing, the two discs and the half-twisted band are explicit.
* Example without crossings: the flat disc of the round circle.
* Non-examples: the torus with one hole is built neither from the round circle nor from the diagram
  of the unknot with one crossing; the flat annulus is not built from two circles without
  crossings, and from no diagram if its two circles run round in one sense; the empty set is not
  built from the round circle; no surface of the mirror image is built from a diagram of the
  trefoil.
* Position of discs and bands: with a crossing there is material on both sides of the plane, so the
  discs alone are not in position; a window with one diagonal run through downwards is none.
* Such a surface contains its link, is compact, and makes the code a diagram of the link; without
  crossings its pieces are separated as the circles are and lie on one side of the plane.
* Connected Seifert surfaces: agreement with the oriented surfaces of Seifert matrices, examples of
  genus zero and one; the genus is unique, the genus of the link is the least one, and they are
  Seifert surfaces of the link.  They are smooth and induce the directions of their boundary
  circles.
* Seifert matrices of a surface: those of disc, annulus, twisted band, torus with one hole and two
  pretzel surfaces, and the comparison with the Seifert matrices of a link.  Those of one surface
  are congruent, their size is fixed by the genus, and their Alexander polynomial does not depend on
  the surface.
-/

namespace StandardForms.AlexanderBreadth.Sanity

open Diagram Diagram.Example Knot Set
open Diagram.PlaneDiagram (lift square)
open scoped Manifold ContDiff Matrix

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {D : PD} {o : D.Orientation}

/-! ### Connected Seifert surfaces and their matrices -/

/-- The flat disc is a connected Seifert surface of genus zero of the round circle. -/
theorem isConnectedSeifertSurface_planeDisc : IsConnectedSeifertSurface unknot planeDisc 0 :=
  ⟨⟨_, isOrientedSeifertSurface_unknot_planeDisc⟩, planeDisc_isOfType⟩

/-- The flat annulus is one of the link of its oppositely directed boundary circles. -/
theorem isConnectedSeifertSurface_planeAnnulus :
    IsConnectedSeifertSurface annulusLink planeAnnulus 0 :=
  ⟨⟨_, isOrientedSeifertSurface_annulusLink_planeAnnulus⟩,
    Surface.isOfType_cylinder.of_homeomorph annulusHomeomorph.symm⟩

/-- An oriented surface of a link, in the sense of Seifert matrices, is an oriented bounded surface
of it which is of the type of a connected surface with one hole for each component. -/
theorem isOrientedSurface_iff {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} :
    IsSeifertMatrix.IsOrientedSurface L F ν ↔
      (∃ g, Surface.IsOfType F g n 0) ∧ IsOrientedBoundedSurface L F ν :=
  Iff.rfl

/-- A surface of Seifert's algorithm is a connected Seifert surface of genus `g` exactly when it
has this type, its orientation being part of the notion. -/
theorem isConnectedSeifertSurface_iff (h : IsSeifertAlgorithmSurface D o L F) {g : ℕ} :
    IsConnectedSeifertSurface L F g ↔ Surface.IsOfType F g n 0 :=
  ⟨And.right, fun hg => ⟨h.1.imp fun _ hν => isOrientedSurface_iff.2 ⟨⟨g, hg⟩, hν⟩, hg⟩⟩

/-- The genus is that of the surface alone, and it is unique. -/
theorem genus_unique {g g' : ℕ} (h : IsConnectedSeifertSurface L F g)
    (h' : IsConnectedSeifertSurface L F g') : g = g' :=
  h.2.genus_unique h'.2

/-- The annulus is no oriented surface of the link of its two circles run round in one sense: its
orientation would have to be upwards at the outer circle and downwards at the inner one. -/
theorem not_isOrientedBoundedSurface_parallel
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    ¬ IsOrientedBoundedSurface (annulusLink.reorient fun i => i == 1) planeAnnulus ν := by
  rintro ⟨-, -, hν, hnorm, h⟩
  let e : ℝ → EuclideanSpace ℝ (Fin 3) := fun r => !₂[r, 0, 0]
  have he : ∀ r ∈ Icc (1 / 2 : ℝ) 2, e r ∈ planeAnnulus := fun r hr =>
    ⟨rfl, by simp [e]; nlinarith [hr.1], by simp [e]; nlinarith [hr.1, hr.2]⟩
  have hd : ∀ a b : ℝ, HasDerivWithinAt (fun s : ℝ => e (a + b * s)) !₂[b, 0, 0] (Ici 0) 0 :=
    fun a b => ((hasDerivAt_euclidean_iff.2 fun i => by
      have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a
      simp only [mul_one] at h1
      fin_cases i
      exacts [h1, hasDerivAt_const _ _, hasDerivAt_const _ _])).hasDerivWithinAt
  have hperp : ∀ r ∈ Icc (1 / 2 : ℝ) 2, ν (e r) 0 = 0 ∧ ν (e r) 1 = 0 := by
    intro r hr
    constructor
    · rcases le_or_gt r 1 with h1 | h1
      · let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => e (r + min s 1)
        have hγ : HasDerivWithinAt γ !₂[1, 0, 0] (Ici 0) 0 :=
          (hd r 1).congr_of_eventuallyEq (Filter.eventually_of_mem
            (Icc_mem_nhdsGE zero_lt_one) fun s hs => by simp [γ, min_eq_left hs.2]) (by simp [γ])
        simpa [γ, PiLp.inner_apply, Fin.sum_univ_three] using (h γ _ (fun s hs =>
          he _ ⟨by linarith [le_min hs zero_le_one, hr.1], by linarith [min_le_right s 1]⟩) hγ).1
      · let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => e (r + -1 * min s (1 / 2))
        have hγ : HasDerivWithinAt γ !₂[-1, 0, 0] (Ici 0) 0 :=
          (hd r (-1)).congr_of_eventuallyEq (Filter.eventually_of_mem
            (Icc_mem_nhdsGE (by norm_num : (0 : ℝ) < 1 / 2)) fun s hs => by
              simp only [γ, min_eq_left hs.2]) (by simp [γ])
        simpa [γ, PiLp.inner_apply, Fin.sum_univ_three] using (h γ _ (fun s hs =>
          he _ ⟨by linarith [min_le_right s (1 / 2)], by
            linarith [le_min hs (show (0 : ℝ) ≤ 1 / 2 by norm_num), hr.2]⟩) hγ).1
    · let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => !₂[r * Real.cos s, r * Real.sin s, 0]
      have hγ : HasDerivWithinAt γ !₂[0, r, 0] (Ici 0) 0 := by
        refine (hasDerivAt_euclidean_iff.2 fun i => ?_).hasDerivWithinAt
        fin_cases i
        · exact ((Real.hasDerivAt_cos 0).const_mul r).congr_deriv (by simp)
        · exact ((Real.hasDerivAt_sin 0).const_mul r).congr_deriv (by simp)
        · exact hasDerivAt_const _ _
      have hmem : ∀ s, 0 ≤ s → γ s ∈ planeAnnulus := fun s _ => by
        have := Real.sin_sq_add_cos_sq s
        refine ⟨rfl, ?_, ?_⟩ <;> simp [γ, mul_pow] <;>
          nlinarith [hr.1, hr.2, mul_le_mul hr.1 hr.1 (by norm_num) (by linarith [hr.1]),
            mul_le_mul hr.2 hr.2 (by linarith [hr.1]) (by norm_num)]
      simpa [γ, e, PiLp.inner_apply, Fin.sum_univ_three, (show r ≠ 0 by linarith [hr.1])] using
        (h γ _ hmem hγ).1
  have h2 : 0 ≤ ν (e 2) 2 := by
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => e (2 + -1 * min s 1)
    have hγ : HasDerivWithinAt γ !₂[-1, 0, 0] (Ici 0) 0 :=
      (hd 2 (-1)).congr_of_eventuallyEq (Filter.eventually_of_mem
        (Icc_mem_nhdsGE zero_lt_one) fun s hs => by simp [γ, min_eq_left hs.2]) (by simp [γ])
    have hL : deriv (annulusLink.reorient (fun i => i == 1) 0) 0 = !₂[0, 2, 0] :=
      ((hasDerivAt_annulusCurve_zero 0).deriv).trans (by simp)
    have := (h γ _ (fun s hs => he _ ⟨by linarith [min_le_right s 1],
      by linarith [le_min hs zero_le_one]⟩) hγ).2 0 0 (by
        show γ 0 = annulusCurve 0 0
        simp [γ, e, annulusCurve_zero])
    rw [hL] at this
    simpa [γ, Matrix.det_fin_three] using this
  have h12 : ν (e (1 / 2)) 2 ≤ 0 := by
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => e (1 / 2 + min s 1)
    have hγ : HasDerivWithinAt γ !₂[1, 0, 0] (Ici 0) 0 :=
      (hd (1 / 2) 1).congr_of_eventuallyEq (Filter.eventually_of_mem
        (Icc_mem_nhdsGE zero_lt_one) fun s hs => by simp [γ, min_eq_left hs.2]) (by simp [γ])
    have hL : deriv (annulusLink.reorient (fun i => i == 1) 1) 0 = !₂[0, 1 / 2, 0] := by
      have h1 : HasDerivAt (fun t => annulusCurve 1 (-t))
          ((-1 : ℝ) • !₂[-(Real.sin (-0) / 2), -(Real.cos (-0) / 2), 0]) 0 :=
        (hasDerivAt_annulusCurve_one (-0)).scomp (0 : ℝ) (hasDerivAt_neg 0)
      refine h1.deriv.trans ?_
      ext i
      fin_cases i <;> simp
    have := (h γ _ (fun s hs => he _ ⟨by linarith [le_min hs zero_le_one],
      by linarith [min_le_right s 1]⟩) hγ).2 1 0 (by
        show γ 0 = annulusCurve 1 (-0)
        simp [γ, e, annulusCurve_one])
    rw [hL] at this
    simp [γ, Matrix.det_fin_three] at this
    norm_num
    linarith
  have hc : Continuous fun r => ν (e r) 2 :=
    (continuous_apply 2).comp ((PiLp.continuous_ofLp 2 _).comp (hν.continuous.comp
      ((PiLp.continuous_toLp 2 _).comp (by fun_prop))))
  obtain ⟨r, hr, h0⟩ := intermediate_value_Icc (by norm_num) hc.continuousOn ⟨h12, h2⟩
  obtain ⟨ha, hb⟩ := hperp r hr
  have : ν (e r) = 0 := by
    ext i
    fin_cases i
    exacts [ha, hb, h0]
  simpa [this] using hnorm _ (he r hr)

/-- A connected Seifert surface induces the directions of its boundary circles: the flat annulus is
none of the link of its two circles run round in one sense. -/
theorem not_isConnectedSeifertSurface_parallel (g : ℕ) :
    ¬ IsConnectedSeifertSurface (annulusLink.reorient fun i => i == 1) planeAnnulus g :=
  fun h => h.1.elim fun ν hν => not_isOrientedBoundedSurface_parallel ν hν.2

/-- It is smooth: the unit disc with a pyramid on it, a topological disc, is none of the round
circle. -/
theorem not_isConnectedSeifertSurface_creasedDisc (g : ℕ) :
    ¬ IsConnectedSeifertSurface unknot {x : EuclideanSpace ℝ (Fin 3) |
      x 2 = max 0 (1 / 2 - |x 0| - |x 1|) ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} g := by
  rintro ⟨⟨ν, -, h, -⟩, -⟩
  refine not_isSurfaceAt_creasedDisc_apex (h _ ⟨by simp, ?_⟩)
  rw [carrier_unknot]
  simp [planeCircle]

/-- Neither the flat disc with a wrong genus nor the empty set is a connected Seifert surface of
the round circle. -/
theorem not_isConnectedSeifertSurface :
    ¬ IsConnectedSeifertSurface unknot planeDisc 1 ∧
      ∀ g, ¬ IsConnectedSeifertSurface unknot ∅ g :=
  ⟨fun h => absurd (genus_unique isConnectedSeifertSurface_planeDisc h) zero_ne_one,
    fun _ h => h.1.elim fun ν hν => not_isOrientedSeifertSurface_unknot_empty ν hν⟩

/-- The genus of a link is the least genus of its connected Seifert surfaces. -/
theorem genus_eq_sInf :
    L.genus = sInf {g | ∃ F, IsConnectedSeifertSurface L F g} := by
  unfold Link.genus IsConnectedSeifertSurface
  congr 1
  ext g
  exact ⟨fun ⟨F, ν, h, hg⟩ => ⟨F, ⟨ν, h⟩, hg⟩, fun ⟨F, ⟨ν, h⟩, hg⟩ => ⟨F, ν, h, hg⟩⟩

/-- A connected Seifert surface of a link with a component is a Seifert surface of it in the
sense of surfaces without orientation, and it is connected. -/
theorem isSeifertSurface_of_connected {g : ℕ} (hn : 0 < n)
    (h : IsConnectedSeifertSurface L F g) : L.IsSeifertSurface F ∧ IsConnected F := by
  obtain ⟨⟨ν, -, h1, h2, -⟩, hg⟩ := h
  have hc : IsConnected F :=
    isConnected_iff_connectedSpace.2 hg.connectedSpace
  refine ⟨⟨isCompact_iff_compactSpace.2 hg.compactSpace, h1, h2, fun p hp => ⟨g, n, hn, ?_⟩⟩, hc⟩
  rw [hc.isPreconnected.connectedComponentIn hp]
  exact hg

/-- The Seifert matrices of the flat disc are the empty ones. -/
theorem isSeifertMatrixOfSurface_planeDisc_iff {r : ℕ} (V : Matrix (Fin r) (Fin r) ℤ) :
    IsSeifertMatrixOfSurface unknot planeDisc V ↔ r = 0 :=
  ⟨fun ⟨ν, _, h⟩ => (isSeifertMatrixOn_planeDisc_iff ν V).1 h,
    fun h => ⟨_, isOrientedSeifertSurface_unknot_planeDisc,
      (isSeifertMatrixOn_planeDisc_iff _ V).2 h⟩⟩

/-- The zero matrix of size one is a Seifert matrix of the flat annulus and, as the disc and
the annulus are different surfaces, none of the flat disc. -/
theorem isSeifertMatrixOfSurface_planeAnnulus :
    IsSeifertMatrixOfSurface annulusLink planeAnnulus (0 : Matrix (Fin 1) (Fin 1) ℤ) ∧
      ¬ IsSeifertMatrixOfSurface unknot planeDisc (0 : Matrix (Fin 1) (Fin 1) ℤ) :=
  ⟨⟨_, isOrientedSeifertSurface_annulusLink_planeAnnulus,
      (isSeifertMatrixOn_planeAnnulus_iff _).2 ⟨rfl, fun _ _ => rfl⟩⟩,
    fun h => one_ne_zero ((isSeifertMatrixOfSurface_planeDisc_iff _).1 h)⟩

/-- The band with one full twist and the torus with one hole have the matrices `(-1)` and
`(0, 0; -1, 0)`. -/
theorem isSeifertMatrixOfSurface_twistedBand :
    IsSeifertMatrixOfSurface bandLink twistedBand !![-1] ∧
      IsSeifertMatrixOfSurface Knot.unknot handleSurface !![0, 0; -1, 0] :=
  ⟨⟨_, isOrientedSeifertSurface_bandLink_twistedBand, isSeifertMatrixOn_twistedBand⟩,
    _, isOrientedSeifertSurface_unknot_handleSurface, isSeifertMatrixOn_handleSurface⟩

/-- **Pretzel surfaces.**  Two discs joined by bands of `2`, `2`, `-2` and `-2` half twists, or of
`4`, `4` and `-2`: surfaces of genus zero, with the matrices of the circles around the holes. -/
theorem exists_pretzelSurfaces :
    (∃ (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 4) (F : Set (EuclideanSpace ℝ (Fin 3))),
      IsConnectedSeifertSurface L F 0 ∧
        IsSeifertMatrixOfSurface L F !![2, -1, 0; -1, 0, 1; 0, 1, -2]) ∧
      ∃ (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 3) (F : Set (EuclideanSpace ℝ (Fin 3))),
        IsConnectedSeifertSurface L F 0 ∧ IsSeifertMatrixOfSurface L F !![4, -2; -2, 1] :=
  ⟨FurtherNotions.PlanarSurface.exists_pretzelSurface_two_two_neg_two_neg_two,
    FurtherNotions.PlanarSurface.exists_pretzelSurface_four_four_neg_two⟩

/-- **The Seifert matrices of one surface** are the matrices congruent to one of them. -/
theorem isSeifertMatrixOfSurface_iff_congruent {r : ℕ} (hn : n ≠ 0) {V W : Matrix (Fin r) (Fin r) ℤ}
    (hV : IsSeifertMatrixOfSurface L F V) :
    IsSeifertMatrixOfSurface L F W ↔
      ∃ P : Matrix (Fin r) (Fin r) ℤ, IsUnit P.det ∧ W = Pᵀ * V * P :=
  FurtherNotions.isSeifertMatrixOfSurface_iff_congruent hn hV

/-- The band with one full twist has no other matrix than `(-1)`: neither the sign nor the choice of
the generator matters. -/
theorem isSeifertMatrixOfSurface_twistedBand_iff (V : Matrix (Fin 1) (Fin 1) ℤ) :
    IsSeifertMatrixOfSurface bandLink twistedBand V ↔ V = !![-1] := by
  rw [isSeifertMatrixOfSurface_iff_congruent two_ne_zero isSeifertMatrixOfSurface_twistedBand.1]
  refine ⟨?_, fun h => ⟨1, by simp, by simp [h]⟩⟩
  rintro ⟨P, hP, rfl⟩
  rw [Matrix.det_fin_one, Int.isUnit_iff] at hP
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  rcases hP with h | h <;> simp [Matrix.mul_apply, h]

/-- A connected Seifert surface of genus `g` with `m + 1` boundary circles has Seifert matrices, all
of size `2 g + m`. -/
theorem exists_isSeifertMatrixOfSurface {m g : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)} (h : IsConnectedSeifertSurface L F g) :
    (∃ V : Matrix (Fin (2 * g + m)) (Fin (2 * g + m)) ℤ, IsSeifertMatrixOfSurface L F V) ∧
      ∀ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrixOfSurface L F V → r = 2 * g + m :=
  FurtherNotions.exists_isSeifertMatrixOfSurface h

/-- **The Alexander polynomial** `det (V - t Vᵀ)` does not depend on the surface or the basis, up to
powers of `t`. -/
theorem seifertAlexander_eq_T_mul {r s : ℕ} (hn : 0 < n) {F' : Set (EuclideanSpace ℝ (Fin 3))}
    {V : Matrix (Fin r) (Fin r) ℤ} {W : Matrix (Fin s) (Fin s) ℤ}
    (hV : IsSeifertMatrixOfSurface L F V) (hW : IsSeifertMatrixOfSurface L F' W) :
    ∃ k : ℤ, V.seifertAlexander = LaurentPolynomial.T k * W.seifertAlexander :=
  Checks.SeifertAlexander.exists_eq_T_mul hn (hV.elim fun ν h => ⟨F, ν, h⟩)
    (hW.elim fun ν h => ⟨F', ν, h⟩)

/-- The Seifert matrices of a link are those of its surfaces. -/
theorem isSeifertMatrix_iff {r : ℕ} (V : Matrix (Fin r) (Fin r) ℤ) :
    IsSeifertMatrix L V ↔ ∃ F, IsSeifertMatrixOfSurface L F V :=
  ⟨fun ⟨F, ν, h⟩ => ⟨F, ν, h⟩, fun ⟨F, ν, h⟩ => ⟨F, ν, h⟩⟩

/-! ### The surface of Seifert's algorithm -/

/-- A surface of Seifert's algorithm contains its link. -/
theorem carrier_subset (h : IsSeifertAlgorithmSurface D o L F) : L.carrier ⊆ F := by
  obtain ⟨⟨ν, -, hedge, -⟩, -⟩ := h
  exact fun p hp => mem_of_isSurfaceWithEdgeAt (hedge p hp) hp

/-- A surface of Seifert's algorithm is compact. -/
theorem isCompact (h : IsSeifertAlgorithmSurface D o L F) : IsCompact F := by
  obtain ⟨-, Φ, L', P, ⟨-, -, ψ, -, -, hΦ⟩, -, -, ⟨comp, par, hm⟩, ε, φ, w, Δ, β, -, -, -, -,
    hΔ, -, -, -, hβ, hF⟩ := h
  have hfin : P.crossings.Finite := by
    rw [← hm.2.2.2.2.1.image_eq]
    exact finite_univ.image _
  have : Finite P.crossings := hfin.to_subtype
  have hsq : IsCompact square := isCompact_Icc.prod isCompact_Icc
  have h1 : IsCompact (Φ '' F) := by
    rw [hF]
    exact (isCompact_iUnion fun k => isCompact_range (hΔ k).continuous).union
      (isCompact_iUnion fun x => hsq.image_of_continuousOn (hβ x).1)
  have hΦ' : Φ = ψ 1 := hΦ.symm
  rw [hΦ'] at h1
  simpa [image_image] using h1.image (ψ 1).symm.contMDiff.continuous

/-- A surface of Seifert's algorithm from a diagram is one of a link with that diagram: the
isotopy carries the link to one over the plane diagram, so the mirror image does not qualify. -/
theorem isDiagramOf (h : IsSeifertAlgorithmSurface D o L F) : D.IsDiagramOf o L := by
  obtain ⟨-, Φ, L', P, hΦ, hL, hP, hD, -⟩ := h
  refine ⟨P, hD, L', Link.isotopic_of_smoothAmbientIsotopic ?_, hP⟩
  have h := hΦ.comp_right fun p : Fin n × ℝ => L p.1 p.2
  rwa [Function.id_comp,
    show (Φ ∘ fun p : Fin n × ℝ => L p.1 p.2) = fun p => L' p.1 p.2 from
      funext fun p => (hL p.1 p.2).symm] at h

/-- Without crossings all of the discs are on one side of the plane. -/
theorem height_mul_nonneg_of_crossingless {P : PlaneDiagram n} (hP : P.crossings = ∅)
    (h : IsDiscBandPosition D o P L F) : ∀ p ∈ F, ∀ q ∈ F, 0 ≤ p 2 * q 2 := by
  obtain ⟨ε, φ, w, Δ, β, hε, -, -, -, -, -, hΔ, -, -, hF⟩ := h
  have : IsEmpty P.crossings := isEmpty_coe_sort.2 hP
  simp only [iUnion_of_empty, union_empty] at hF
  intro p hp q hq
  obtain ⟨k, z, rfl⟩ := mem_iUnion.1 (hF.le hp)
  obtain ⟨k', z', rfl⟩ := mem_iUnion.1 (hF.le hq)
  have h := mul_nonneg (hΔ k z).1 (hΔ k' z').1
  rcases hε with rfl | rfl <;> linarith

/-- Two crossingless circles give two discs: the surface is not connected, so the flat annulus,
an oriented Seifert surface, is not built from them. -/
theorem not_isPreconnected_of_unlink_two {o : (Example.unlink 2).Orientation}
    (h : IsSeifertAlgorithmSurface (Example.unlink 2) o L F) : ¬ IsPreconnected F := by
  obtain ⟨-, Φ, L', P, ⟨-, -, ψ, -, -, hΦ⟩, -, -, ⟨comp, par, hm⟩, ε, φ, w, Δ, β, -, -, -, -,
    hΔ, hdis, -, -, -, hF⟩ := h
  have hP : P.crossings = ∅ := by
    rw [← hm.2.2.2.2.1.image_eq, univ_eq_empty_iff.2 (inferInstanceAs (IsEmpty (Fin 0))),
      image_empty]
  have : IsEmpty P.crossings := isEmpty_coe_sort.2 hP
  simp only [iUnion_of_empty, union_empty] at hF
  intro hpre
  have hcon : IsPreconnected (Φ '' F) :=
    hpre.image _ ((show Φ = ψ 1 from hΦ.symm) ▸ (ψ 1).contMDiff.continuous.continuousOn)
  rw [hF] at hcon
  set k₀ := (Example.unlink 2).loopCircle ((Example.unlink 2).seifertResolution o) (0 : Fin 2)
  set k₁ := (Example.unlink 2).loopCircle ((Example.unlink 2).seifertResolution o) (1 : Fin 2)
  have hk : ∀ k, k = k₀ ∨ k = k₁ := by
    intro k
    rcases (Example.unlink 2).exists_eq_dartCircle_or_eq_loopCircle _ k with ⟨d, -⟩ | ⟨l, rfl⟩
    · exact d.1.elim0
    · match l with
      | ⟨0, _⟩ => exact Or.inl rfl
      | ⟨1, _⟩ => exact Or.inr rfl
  have hne : k₀ ≠ k₁ := fun h => absurd (PD.loopCircle_injective _ _ h)
    (show (0 : Fin 2) ≠ 1 by decide)
  have z : Metric.closedBall (0 : ℂ) 1 := ⟨0, by simp⟩
  have hc : ∀ k, IsClosed (range (Δ k)) := fun k => (isCompact_range (hΔ k).continuous).isClosed
  obtain ⟨p, -, hp₀, hp₁⟩ := isPreconnected_closed_iff.1 hcon _ _ (hc k₀) (hc k₁)
    (iUnion_subset fun k => by
      rcases hk k with rfl | rfl
      exacts [subset_union_left, subset_union_right])
    ⟨Δ k₀ z, mem_iUnion.2 ⟨k₀, mem_range_self z⟩, mem_range_self z⟩
    ⟨Δ k₁ z, mem_iUnion.2 ⟨k₁, mem_range_self z⟩, mem_range_self z⟩
  exact (hdis hne).le_bot ⟨hp₀, hp₁⟩

/-- The flat annulus is not a surface of Seifert's algorithm for two crossingless circles, though
it is a Seifert surface of the link of its two boundary circles. -/
theorem not_isSeifertAlgorithmSurface_planeAnnulus (o : (Example.unlink 2).Orientation) :
    IsConnectedSeifertSurface annulusLink planeAnnulus 0 ∧
      ¬ IsSeifertAlgorithmSurface (Example.unlink 2) o annulusLink planeAnnulus :=
  ⟨isConnectedSeifertSurface_planeAnnulus, fun h => not_isPreconnected_of_unlink_two h
    (isSeifertSurface_of_connected two_pos isConnectedSeifertSurface_planeAnnulus).2.isPreconnected⟩

/-- The annulus is no surface of Seifert's algorithm, for any diagram, for the link of its two
circles run round in one sense. -/
theorem not_isSeifertAlgorithmSurface_parallel (D : PD) (o : D.Orientation) :
    ¬ IsSeifertAlgorithmSurface D o (annulusLink.reorient fun i => i == 1) planeAnnulus :=
  fun h => h.1.elim not_isOrientedBoundedSurface_parallel

/-- The empty set is not a surface of Seifert's algorithm for the round circle. -/
theorem not_isSeifertAlgorithmSurface_empty (o : (Example.unlink 1).Orientation) :
    ¬ IsSeifertAlgorithmSurface (Example.unlink 1) o Knot.unknot ∅ := fun h =>
  (carrier_subset h (mem_iUnion.2 ⟨0, mem_range_self 0⟩)).elim

/-- Lifting a point by `1 - x² - y²`, at the time `t`. -/
noncomputable def bulge (t : ℝ) : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯
    EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[p 0, p 1, p 2 + t * (1 - p 0 ^ 2 - p 1 ^ 2)]
  invFun p := !₂[p 0, p 1, p 2 - t * (1 - p 0 ^ 2 - p 1 ^ 2)]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  contMDiff_toFun := contMDiff_iff_contDiff.2 <| (contDiff_euclidean (n := ∞)).2 fun i => by
    fin_cases i <;> simp <;> fun_prop
  contMDiff_invFun := contMDiff_iff_contDiff.2 <| (contDiff_euclidean (n := ∞)).2 fun i => by
    fin_cases i <;> simp <;> fun_prop

/-- The bulge in coordinates. -/
theorem bulge_apply (t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    bulge t p = !₂[p 0, p 1, p 2 + t * (1 - p 0 ^ 2 - p 1 ^ 2)] := rfl

/-- **The flat disc is built by Seifert's algorithm** from the diagram of the round circle: pushed
up to a cap it is the one disc of the one Seifert circle, and there is no band. -/
theorem isSeifertAlgorithmSurface_planeDisc (o : (Example.unlink 1).Orientation) :
    IsSeifertAlgorithmSurface (Example.unlink 1) o Knot.unknot planeDisc := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := isOrientedSeifertSurface_unknot_planeDisc
  have hfix : ∀ i t, bulge 1 (Knot.unknot i t) = Knot.unknot i t := fun i t => by
    rw [Subsingleton.elim i 0, (unknot_zero_eq t).1]
    ext j
    fin_cases j <;> simp [bulge_apply]
    linarith [Real.sin_sq_add_cos_sq t]
  have hempty : IsEmpty roundPlane.crossings := isEmpty_coe_sort.2 roundPlane_crossings
  let Δ : (Example.unlink 1).Circle ((Example.unlink 1).seifertResolution o) →
      Metric.closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3) :=
    fun _ z => !₂[(z : ℂ).re, (z : ℂ).im, 1 - ((z : ℂ).re ^ 2 + (z : ℂ).im ^ 2)]
  have hsub : Subsingleton
      ((Example.unlink 1).Circle ((Example.unlink 1).seifertResolution o)) := by
    constructor
    intro a b
    rcases (Example.unlink 1).exists_eq_dartCircle_or_eq_loopCircle _ a with ⟨d, -⟩ | ⟨l, rfl⟩
    · exact d.1.elim0
    rcases (Example.unlink 1).exists_eq_dartCircle_or_eq_loopCircle _ b with ⟨d, -⟩ | ⟨l', rfl⟩
    · exact d.1.elim0
    exact congrArg _ (Subsingleton.elim (α := Fin 1) l l')
  have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  refine ⟨⟨_, h1, h2, h3, h4, h5⟩, bulge 1, Knot.unknot, roundPlane,
    ⟨inferInstance, inferInstance, bulge, ?_, ?_, rfl⟩, fun i t => (hfix i t).symm,
    roundPlane_isProjectionOf_unknot, PD.PresentsSanity.presents_unlink_one_roundPlane o,
    1, isEmptyElim, isEmptyElim, Δ, isEmptyElim, Or.inl rfl, isEmptyElim,
    fun x => isEmptyElim x, fun p hp _ => ?_, fun k => ?_,
    fun a b hab => absurd (Subsingleton.elim a b) hab, fun k z => ?_, ?_, isEmptyElim, ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contMDiff_iff_contDiff.2 <| (contDiff_euclidean (n := ∞)).2 fun i => by
      fin_cases i <;> simp [bulge_apply] <;> fun_prop
  · apply Diffeomorph.ext
    intro p
    ext i
    fin_cases i <;> simp [bulge_apply]
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    rw [Subsingleton.elim i 0, (unknot_zero_eq t).1]
    simp
  · refine (Continuous.isClosedEmbedding ?_ fun a b h => ?_).isEmbedding
    · refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
    · exact Subtype.ext (Complex.ext (congrFun (congrArg WithLp.ofLp h) 0)
        (congrFun (congrArg WithLp.ofLp h) 1))
  · have hz := mem_closedBall_zero_iff.1 z.2
    have := hnorm z
    simp only [Δ, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact ⟨by nlinarith [norm_nonneg (z : ℂ)], ⟨fun h => by nlinarith [norm_nonneg (z : ℂ)],
      fun h => by rw [h] at this; linarith⟩⟩
  · simp only [iUnion_of_empty, sdiff_empty, union_empty]
    ext p
    constructor
    · intro hp
      obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 hp
      refine ⟨!₂[(z : ℂ).re, (z : ℂ).im], mem_iUnion.2 ⟨0, Complex.arg z, ?_⟩, ?_⟩
      · have h0 : (z : ℂ) ≠ 0 := fun h0 => by simp [h0] at hz
        rw [roundPlane_apply]
        ext i
        fin_cases i <;>
          simp [roundCurve, Complex.cos_arg h0, Complex.sin_arg, show ‖(z : ℂ)‖ = 1 from hz]
      · have := hnorm z
        rw [show ‖(z : ℂ)‖ = 1 from hz] at this
        ext i
        fin_cases i <;> simp [Δ, lift]
        linarith
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
      have hn : ‖(⟨Real.cos t, Real.sin t⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, Real.cos_sq_add_sin_sq,
          Real.sqrt_one]
      refine mem_iUnion.2 ⟨(Example.unlink 1).loopCircle _ (0 : Fin 1),
        ⟨_, mem_closedBall_zero_iff.2 hn.le⟩, hn, ?_⟩
      rw [roundPlane_apply]
      ext j
      fin_cases j <;> simp [Δ, lift, roundCurve]
  · simp only [iUnion_of_empty, union_empty]
    ext p
    constructor
    · rintro ⟨q, ⟨hq, hq'⟩, rfl⟩
      have hn : ‖(⟨q 0, q 1⟩ : ℂ)‖ ≤ 1 := by
        nlinarith [hnorm ⟨q 0, q 1⟩, norm_nonneg (⟨q 0, q 1⟩ : ℂ)]
      refine mem_iUnion.2 ⟨(Example.unlink 1).loopCircle _ (0 : Fin 1),
        ⟨_, mem_closedBall_zero_iff.2 hn⟩, ?_⟩
      ext j
      fin_cases j <;> simp [Δ, bulge_apply, hq]
      ring
    · intro hp
      obtain ⟨k, z, rfl⟩ := mem_iUnion.1 hp
      have hz := mem_closedBall_zero_iff.1 z.2
      refine ⟨!₂[(z : ℂ).re, (z : ℂ).im, 0], ⟨by simp, ?_⟩, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have := hnorm z
        nlinarith [norm_nonneg (z : ℂ)]
      · ext j
        fin_cases j <;> simp [Δ, bulge_apply]
        ring

/-- Whatever is built by Seifert's algorithm from the round circle is a disc. -/
theorem nonempty_homeomorph_of_unlink_one {o : (Example.unlink 1).Orientation}
    (h : IsSeifertAlgorithmSurface (Example.unlink 1) o L F) :
    Nonempty (Metric.closedBall (0 : ℂ) 1 ≃ₜ F) := by
  obtain ⟨-, Φ, L', P, ⟨-, -, ψ, -, -, hΦ⟩, -, -, ⟨comp, par, hm⟩, ε, φ, w, Δ, β, -, -, -, -,
    hΔ, -, -, -, -, hF⟩ := h
  have hP : P.crossings = ∅ := by
    rw [← hm.2.2.2.2.1.image_eq, univ_eq_empty_iff.2 (inferInstanceAs (IsEmpty (Fin 0))),
      image_empty]
  have : IsEmpty P.crossings := isEmpty_coe_sort.2 hP
  simp only [iUnion_of_empty, union_empty] at hF
  set k₀ := (Example.unlink 1).loopCircle ((Example.unlink 1).seifertResolution o) (0 : Fin 1)
  have hk : ∀ k, k = k₀ := by
    intro k
    rcases (Example.unlink 1).exists_eq_dartCircle_or_eq_loopCircle _ k with ⟨d, -⟩ | ⟨l, rfl⟩
    · exact d.1.elim0
    · exact congrArg _ (Subsingleton.elim (α := Fin 1) l 0)
  have hr : (⋃ k, range (Δ k)) = range (Δ k₀) :=
    (iUnion_subset fun k => by rw [hk k]).antisymm (subset_iUnion (fun k => range (Δ k)) k₀)
  rw [hr, show Φ = (ψ 1).toHomeomorph from hΦ.symm] at hF
  exact ⟨((hΔ k₀).toHomeomorph.trans (Homeomorph.setCongr hF.symm)).trans
    ((ψ 1).toHomeomorph.image F).symm⟩

/-- The torus with one hole bounded by the round circle is an oriented Seifert surface of it but
is not built by Seifert's algorithm from the round circle. -/
theorem not_isSeifertAlgorithmSurface_handleSurface (o : (Example.unlink 1).Orientation) :
    IsConnectedSeifertSurface Knot.unknot handleSurface 1 ∧
      ¬ IsSeifertAlgorithmSurface (Example.unlink 1) o Knot.unknot handleSurface := by
  refine ⟨⟨⟨_, isOrientedSeifertSurface_unknot_handleSurface⟩, isOfType_handleSurface⟩, fun h => ?_⟩
  obtain ⟨e⟩ := nonempty_homeomorph_of_unlink_one h
  obtain ⟨e'⟩ := nonempty_homeomorph_of_unlink_one (isSeifertAlgorithmSurface_planeDisc o)
  exact absurd ((planeDisc_isOfType.of_homeomorph (e'.symm.trans e)).genus_unique
    isOfType_handleSurface) zero_ne_one

/-! ### Diagrams of knots -/

/-- **Seifert's algorithm produces a surface from every diagram of a knot**, and from no other
oriented code. -/
theorem exists_isSeifertAlgorithmSurface_iff {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} :
    (∃ F, IsSeifertAlgorithmSurface D o K F) ↔ D.IsDiagramOf o K :=
  ⟨fun ⟨_, h⟩ => isDiagramOf h, fun h =>
    let ⟨F, _, hF, _⟩ := exists_isSeifertAlgorithmSurface_of_knot h
    ⟨F, hF⟩⟩

/-- **The genus of the surface.**  A surface of Seifert's algorithm from a connected diagram with
`c` crossings and `s` Seifert circles, of a link of `n` components, is a connected Seifert surface
of the genus `g` with `2 g + n + s = c + 2`, and of no other genus. -/
theorem isConnectedSeifertSurface_iff_count (hn : 0 < n) (hD : D.IsConnected)
    (h : IsSeifertAlgorithmSurface D o L F) {g : ℕ} :
    IsConnectedSeifertSurface L F g ↔
      2 * g + n + D.numSeifertCircles o = D.numCrossings + 2 := by
  obtain ⟨g', hg', hcount⟩ := exists_type_of_isSeifertAlgorithmSurface hn hD h
  refine ⟨fun hg => genus_unique hg hg' ▸ hcount, fun hg => ?_⟩
  obtain rfl : g = g' := by omega
  exact hg'

/-- From a diagram of a knot there are surfaces, and all of them have the same genus. -/
theorem exists_and_isConnectedSeifertSurface {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : D.IsDiagramOf o K) {g : ℕ} (hg : 2 * g + D.numSeifertCircles o = D.numCrossings + 1) :
    (∃ F, IsSeifertAlgorithmSurface D o K F) ∧
      ∀ F, IsSeifertAlgorithmSurface D o K F → IsConnectedSeifertSurface K F g :=
  ⟨exists_isSeifertAlgorithmSurface_iff.2 h, fun F hF =>
    (isConnectedSeifertSurface_iff_count one_pos
      (PD.isConnected_of_numComponents_eq_one _ h.numComponents_eq) hF).2 (by omega)⟩

/-- **The figure-eight knot.**  Its standard diagram has four crossings and three Seifert circles;
the algorithm builds surfaces from it, three discs joined by four half-twisted bands, and they are
Seifert surfaces of genus one. -/
theorem isSeifertAlgorithmSurface_figureEight :
    (∃ F, IsSeifertAlgorithmSurface figureEight figureEightOrientation Knot.figureEight F) ∧
      ∀ F, IsSeifertAlgorithmSurface figureEight figureEightOrientation Knot.figureEight F →
        IsConnectedSeifertSurface Knot.figureEight F 1 :=
  exists_and_isConnectedSeifertSurface PD.PresentsSanity.isDiagramOf_figureEight.1 (by decide)

/-- **The trefoil.**  The diagram of the left-handed trefoil with three crossings gives Seifert
surfaces of genus one of this knot, and none of its mirror image. -/
theorem isSeifertAlgorithmSurface_leftTrefoil :
    ((∃ F, IsSeifertAlgorithmSurface (trefoilCode true) (trefoilCodeOrientation true)
        Knot.leftTrefoil F) ∧
      ∀ F, IsSeifertAlgorithmSurface (trefoilCode true) (trefoilCodeOrientation true)
        Knot.leftTrefoil F → IsConnectedSeifertSurface Knot.leftTrefoil F 1) ∧
      ∀ F, ¬ IsSeifertAlgorithmSurface (trefoilCode true) (trefoilCodeOrientation true)
        Knot.rightTrefoil F :=
  have h := PD.PresentsSanity.isDiagramOf_leftTrefoil
  ⟨exists_and_isConnectedSeifertSurface h (by decide), fun F hF =>
    (PD.PresentsSanity.not_isDiagramOf_leftTrefoil_and_rightTrefoil _ _).1 ⟨h, isDiagramOf hF⟩⟩

/-- **A diagram with a superfluous crossing.**  From the diagram of the unknot with one crossing
the algorithm builds discs: the torus with one hole, another Seifert surface of the unknot, is not
built from it. -/
theorem isSeifertAlgorithmSurface_kink_unknot :
    ((∃ F, IsSeifertAlgorithmSurface (kinkCode true) (kinkCodeOrientation true) Knot.unknot F) ∧
      ∀ F, IsSeifertAlgorithmSurface (kinkCode true) (kinkCodeOrientation true) Knot.unknot F →
        IsConnectedSeifertSurface Knot.unknot F 0) ∧
      ¬ IsSeifertAlgorithmSurface (kinkCode true) (kinkCodeOrientation true) Knot.unknot
        handleSurface := by
  have h := exists_and_isConnectedSeifertSurface (g := 0)
    PD.PresentsSanity.isDiagramOf_kinkCode_unknot (by decide)
  exact ⟨h, fun hF => absurd (genus_unique (h.2 _ hF)
    ⟨⟨_, isOrientedSeifertSurface_unknot_handleSurface⟩, isOfType_handleSurface⟩) zero_ne_one⟩

/-! ### Crossings -/

/-- The square about the crossing of the figure-eight diagram is a window. -/
theorem isWindow_kink : IsWindow kinkPlane 0 SeifertKink.window (fun _ => 1) :=
  ⟨SeifertKink.continuous_window.continuousOn, SeifertKink.window_injOn, SeifertKink.window_zero,
    SeifertKink.range_inter_window,
    ⟨0, 0, fun y => y / 4, fun y => y / 4 + Real.pi, fun a _ b _ h => by linarith,
      fun a _ b _ h => by linarith, (by fun_prop), (by fun_prop),
      fun y _ => SeifertKink.kinkPlane_diagonals y⟩,
    continuousOn_const, rfl, rfl, fun y hy => ⟨abs_lt.2 hy, le_rfl⟩⟩

/-- With a crossing, the discs and bands lie on both sides of the plane. -/
theorem exists_above_and_below {P : PlaneDiagram n} (hne : P.crossings.Nonempty)
    (h : IsDiscBandPosition D o P L F) : ∃ p ∈ F, ∃ q ∈ F, p 2 * q 2 < 0 := by
  obtain ⟨ε, φ, w, Δ, β, hε, -, -, -, -, -, hΔ, hbd, hβ, hF⟩ := h
  obtain ⟨x, hx⟩ := hne
  have hm : lift (φ ⟨x, hx⟩ (w ⟨x, hx⟩ 1, 1)) 0 ∈ ⋃ k, Δ k '' {z | ‖(z : ℂ)‖ = 1} :=
    hbd.ge ⟨_, Or.inr (mem_iUnion.2 ⟨⟨x, hx⟩, Or.inl ⟨1, by norm_num, rfl⟩⟩), rfl⟩
  obtain ⟨k, -⟩ := mem_iUnion.1 hm
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ square := ⟨by norm_num, by norm_num⟩
  obtain ⟨-, hb, hb'⟩ := (hβ ⟨x, hx⟩).2.2.1 _ h0
  let z : Metric.closedBall (0 : ℂ) 1 := ⟨0, by simp⟩
  obtain ⟨hd, hd'⟩ := hΔ k z
  refine ⟨Δ k z, hF.ge (Or.inl (mem_iUnion.2 ⟨k, mem_range_self z⟩)), β ⟨x, hx⟩ (0, 0),
    hF.ge (Or.inr (mem_iUnion.2 ⟨_, mem_image_of_mem _ h0⟩)), ?_⟩
  have hd0 : Δ k z 2 ≠ 0 := fun h => by simpa [z] using hd'.1 h
  have hb0 : β ⟨x, hx⟩ (0, 0) 2 ≠ 0 := fun h => by simpa using hb' h
  rcases hε with rfl | rfl <;> simp only [one_mul, neg_one_mul, neg_nonpos, Left.nonneg_neg_iff]
    at hd hb
  · exact mul_neg_of_pos_of_neg (lt_of_le_of_ne hd hd0.symm) (lt_of_le_of_ne hb hb0)
  · exact mul_neg_of_neg_of_pos (lt_of_le_of_ne hd hd0) (lt_of_le_of_ne hb hb0.symm)

/-- **Two domes and a half-twisted band** are in the position of Seifert's algorithm for the
figure-eight diagram, the code with one positive crossing, and the knot over it. -/
theorem isDiscBandPosition_kink :
    (kinkCode true).Presents (kinkCodeOrientation true) kinkPlane ∧
      kinkPlane.IsProjectionOf SeifertKink.link ∧
      IsDiscBandPosition (kinkCode true) (kinkCodeOrientation true) kinkPlane SeifertKink.link
        SeifertKink.surface := by
  refine ⟨PD.PresentsSanity.presents_kinkCode_true, SeifertKink.isProjectionOf, ?_⟩
  set e := Fintype.equivFinOfCardEq SeifertKink.card_seifertCircles
  have hne : Nonempty kinkPlane.crossings := ⟨⟨0, by rw [kinkPlane_crossings]; rfl⟩⟩
  refine ⟨1, fun _ => SeifertKink.window, fun _ _ => 1, fun k => SeifertKink.dome (e k),
    fun _ => SeifertKink.band, Or.inl rfl,
    fun x => SeifertKink.eq_zero_of_mem_crossings x ▸ isWindow_kink,
    fun x y h => absurd (Subtype.ext ((SeifertKink.eq_zero_of_mem_crossings x).trans
      (SeifertKink.eq_zero_of_mem_crossings y).symm)) h,
    fun p hp hout => SeifertKink.height_eq_zero_of_notMem hp (hout hne.some),
    fun k => SeifertKink.isEmbedding_dome (e k),
    fun k l h => SeifertKink.pairwise_disjoint_dome (e.injective.ne h),
    fun k z => by simpa only [one_mul] using SeifertKink.dome_height (e k) z, ?_,
    fun _ => ⟨SeifertKink.continuous_band.continuousOn, SeifertKink.band_injOn,
      fun p hp => by simpa only [one_mul] using SeifertKink.band_mem hp,
      SeifertKink.band_side_one, SeifertKink.band_side_neg_one, SeifertKink.band_free_edges⟩, ?_⟩
  · rw [e.surjective.iUnion_comp (g := fun j => SeifertKink.dome j '' {z | ‖(z : ℂ)‖ = 1}),
      iUnion_const, iUnion_const, SeifertKink.dome_boundary_eq, smoothingArcs]
  · rw [SeifertKink.surface, SeifertKink.domes, iUnion_const,
      e.surjective.iUnion_comp (g := fun j => range (SeifertKink.dome j))]

/-- **The algorithm step by step**, on the figure-eight curve with one positive crossing.  The
square about the crossing is a window, through which both branches run upwards; the smoothing
replaces them by the two upright sides of the square.  This gives two Seifert circles, and so a
position with two separate discs above the plane and a band below it.  Hence the algorithm builds a
surface for the knot over this diagram. -/
theorem exists_isSeifertAlgorithmSurface_kink :
    IsWindow kinkPlane 0 SeifertKink.window (fun _ => 1) ∧
      smoothingArcs SeifertKink.window (fun _ => 1) =
        SeifertKink.window '' {p | |p.1| = 1 ∧ |p.2| ≤ 1} ∧
      (∃ F, IsDiscBandPosition (kinkCode true) (kinkCodeOrientation true) kinkPlane
          SeifertKink.link F ∧ ¬ IsPreconnected {p ∈ F | 0 < p 2} ∧ ∃ p ∈ F, p 2 < 0) ∧
      ∃ F, IsSeifertAlgorithmSurface (kinkCode true) (kinkCodeOrientation true)
        SeifertKink.link F := by
  refine ⟨isWindow_kink, ?_, ⟨_, isDiscBandPosition_kink.2.2, fun hpre => ?_, ?_⟩,
    exists_isSeifertAlgorithmSurface_iff.2
      (isDiscBandPosition_kink.1.isDiagramOf isDiscBandPosition_kink.2.1)⟩
  · ext q
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      exacts [⟨(1, y), ⟨by simp, abs_le.2 hy⟩, rfl⟩, ⟨(-1, y), ⟨by simp, abs_le.2 hy⟩, rfl⟩]
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      exact ((abs_eq zero_le_one).1 hx).imp (fun h => ⟨y, abs_le.1 hy, by simp_all⟩)
        fun h => ⟨y, abs_le.1 hy, by simp_all⟩
  · let z : Metric.closedBall (0 : ℂ) 1 := ⟨0, by simp⟩
    have hz : ∀ j, SeifertKink.dome j z ∈ {p ∈ SeifertKink.surface | 0 < p 2} := fun j => by
      refine ⟨Or.inl (mem_iUnion.2 ⟨j, mem_range_self z⟩), ?_⟩
      exact lt_of_le_of_ne (SeifertKink.dome_height j z).1 fun e =>
        by simpa [z] using (SeifertKink.dome_height j z).2.1 e.symm
    have hne : ∀ r ∈ {p ∈ SeifertKink.surface | 0 < p 2}, r 0 ≠ 0 := fun r hr h0 => by
      rcases hr.1 with h | ⟨s, hs, rfl⟩
      · obtain ⟨j, w, rfl⟩ := mem_iUnion.1 h
        have h1 : StateKink.sign j * StateKink.dist' w = 0 := h0
        rcases mul_eq_zero.1 h1 with h2 | h2
        · simpa [h2] using StateKink.sign_sq j
        · linarith [StateKink.c_pos, StateKink.c_le_dist' w]
      · linarith [(SeifertKink.band_mem hs).2.1, hr.2]
    have himg := hpre.image (fun r => r 0)
      (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).continuousOn)
    have hd : ∀ j, SeifertKink.dome j z 0 = StateKink.sign j * StateKink.dist' z := fun _ => rfl
    have hpos := StateKink.c_pos.trans_le (StateKink.c_le_dist' z)
    obtain ⟨r, hr, h0⟩ := himg.ordConnected.out (mem_image_of_mem _ (hz 1))
      (mem_image_of_mem _ (hz 0))
      (show (0 : ℝ) ∈ Icc (SeifertKink.dome 1 z 0) (SeifertKink.dome 0 z 0) by
        simp [hd, StateKink.sign, hpos.le])
    exact hne r hr h0
  · obtain ⟨p, hp, q, hq, hpq⟩ := exists_above_and_below
      ⟨0, by rw [kinkPlane_crossings]; rfl⟩ isDiscBandPosition_kink.2.2
    rcases lt_or_ge (p 2) 0 with h | h
    · exact ⟨p, hp, h⟩
    · exact ⟨q, hq, by nlinarith⟩

/-- A band that stops short of the strands is none: the same surface is not in position for the
knot over the same diagram whose over strand rises above the plane. -/
theorem not_isDiscBandPosition_kink_lifted :
    ¬ IsDiscBandPosition (kinkCode true) (kinkCodeOrientation true) kinkPlane StateKink.link
        SeifertKink.surface := by
  intro h
  obtain ⟨ε, φ, w, Δ, β, -, hwin, -, -, -, -, -, -, hβ, hF⟩ := h
  let x : kinkPlane.crossings := ⟨0, by rw [kinkPlane_crossings]; rfl⟩
  have hx : vertProj (StateKink.curve 0) ∈ φ x '' square :=
    ⟨(0, 0), ⟨by norm_num, by norm_num⟩, by
      rw [(hwin x).2.2.1]
      ext i
      fin_cases i <;> simp [x, vertProj, StateKink.curve, StateKink.point]⟩
  have hm : StateKink.curve 0 ∈ SeifertKink.surface := by
    obtain ⟨p, hp, e⟩ := (hβ x).2.2.2.2.2.ge
      (show StateKink.curve 0 ∈ StateKink.link.carrier ∩ vertProj ⁻¹' (φ x '' square) from
        ⟨by rw [StateKink.carrier_link]; exact mem_range_self 0, hx⟩)
    have hsq : p ∈ square :=
      ⟨by rcases hp.1 with h | h <;> rw [h] <;> constructor <;> norm_num, hp.2⟩
    exact hF.ge (Or.inr (mem_iUnion.2 ⟨x, p, hsq, e⟩))
  rcases hm with hm | ⟨p, hp, e⟩
  · obtain ⟨j, z, e⟩ := mem_iUnion.1 hm
    have h0 : StateKink.sign j * StateKink.dist' z = Real.sin 0 :=
      congrFun (congrArg WithLp.ofLp e) 0
    rw [Real.sin_zero, mul_eq_zero] at h0
    rcases h0 with h0 | h0
    · simpa [h0] using StateKink.sign_sq j
    · linarith [StateKink.c_pos, StateKink.c_le_dist' z]
  · have h2 : SeifertKink.band p 2 = StateKink.height (Real.cos 0) :=
      congrFun (congrArg WithLp.ofLp e) 2
    rw [Real.cos_zero] at h2
    linarith [(SeifertKink.band_mem hp).2.1, StateKink.height_pos (show StateKink.C < 1 by
      nlinarith [StateKink.c_pos, StateKink.C_pos, StateKink.c_sq_add_C_sq])]

/-- The two domes without the band are not in position. -/
theorem not_isDiscBandPosition_domes :
    ¬ IsDiscBandPosition (kinkCode true) (kinkCodeOrientation true) kinkPlane SeifertKink.link
        SeifertKink.domes := by
  intro h
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_above_and_below
    ⟨0, by rw [kinkPlane_crossings]; rfl⟩ h
  have key : ∀ r ∈ SeifertKink.domes, 0 ≤ r 2 := fun r hr => by
    obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hr
    have hz := mem_closedBall_zero_iff.1 z.2
    change 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2
    nlinarith [norm_nonneg (z : ℂ)]
  nlinarith [mul_nonneg (key p hp) (key q hq)]

/-- Turned so that one of the branches runs through it downwards, the square about the crossing
is no window. -/
theorem not_isWindow_kink_flipped :
    ¬ IsWindow kinkPlane 0 (fun p => SeifertKink.window (p.2, p.1)) (fun _ => 1) := by
  rintro ⟨_, _, _, _, ⟨_, j, _, τ, _, hτ, _, hτc, h⟩, _⟩
  have hpi := Real.pi_gt_three
  have hs : ∀ y ∈ Icc (1 / 2 : ℝ) 1,
      Real.sin (τ y) = Real.sin (y / 4) ∧ Real.cos (τ y) < 0 := fun y hy => by
    have e := (h y ⟨by linarith [hy.1], hy.2⟩).2
    have e0 : Real.sin (τ y) = Real.sin (y / 4) := congrFun (congrArg WithLp.ofLp e) 0
    have e1 : Real.sin (τ y) * Real.cos (τ y) = Real.sin (-y / 4) * Real.cos (-y / 4) :=
      congrFun (congrArg WithLp.ofLp e) 1
    rw [e0, neg_div, Real.sin_neg, Real.cos_neg] at e1
    have hs := Real.sin_pos_of_pos_of_lt_pi (x := y / 4) (by linarith [hy.1]) (by linarith [hy.2])
    have hc := Real.cos_pos_of_mem_Ioo (x := y / 4) ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact ⟨e0, by nlinarith [mul_pos hs hc]⟩
  have hsub : Icc (1 / 2 : ℝ) 1 ⊆ Icc (-1) 1 := Icc_subset_Icc (by norm_num) le_rfl
  have hl : (1 / 2 : ℝ) ∈ Icc (1 / 2) 1 := ⟨le_rfl, by norm_num⟩
  have hr : (1 : ℝ) ∈ Icc (1 / 2) 1 := ⟨by norm_num, le_rfl⟩
  have hcos : ∀ r ∈ Icc (τ (1 / 2)) (τ 1), Real.cos r < 0 := fun r hr' => by
    obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc (by norm_num) (hτc.mono hsub) hr'
    exact (hs y hy).2
  have hlt : τ (1 / 2) < τ 1 := hτ (hsub hl) (hsub hr) (by norm_num)
  have hanti : StrictAntiOn Real.sin (Icc (τ (1 / 2)) (τ 1)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) Real.continuous_sin.continuousOn fun r hr' => by
      rw [Real.deriv_sin]
      exact hcos r (interior_subset hr')
  have h1 := hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  rw [(hs _ hl).1, (hs _ hr).1] at h1
  linarith [Real.sin_le_sin_of_le_of_le_pi_div_two (x := (1 / 2 : ℝ) / 4) (y := 1 / 4)
    (by linarith) (by linarith) (by norm_num)]

end StandardForms.AlexanderBreadth.Sanity
