/-
Tests for the tangles of a surface with boundary and their isotopy classes.
-/
import Canon.Published2.MarkedTangle
import Canon.Published2.SurfaceTangle
import Canon.Skein.BoundaryTangle.Sanity
import Canon.Skein.StatedAlgebra
import Canon.Lemmas.Skein.UTurnStates

/-!
# Tests for tangles of a surface with boundary

With the two signs as labels the tangles are the stated tangles of the surface, with one label
they are determined by their points.  The ends are vertical, and over one boundary edge they have
distinct heights; over different edges they may have equal heights.

Isotopy is an equivalence relation, and two tangles have the same class exactly when they are
isotopic.  The empty tangle is the only one without points, it is isotopic only to itself, and it
gives the unit of the stated skein algebra.

The example is the U-turn of the half-plane.  It is isotopic to its translates along the boundary,
which are other tangles, and it is determined up to isotopy by its four choices of states.
-/

namespace Published2.SurfaceTangleSanity

open scoped Manifold ContDiff
open Set Skein SurfaceTangle

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {L : Type*}

/-- With the two signs as labels, the tangles of a surface are its stated tangles. -/
theorem surfaceTangle_sign : SurfaceTangle I S ℤˣ = StatedSurfaceTangle I S := rfl

/-- With a single label, the tangles of a surface are the tangles that may end over all of its
boundary. -/
theorem surfaceTangle_unit : SurfaceTangle I S Unit = MarkedTangle I (I.boundary S) := rfl

/-- With a single label, isotopy is the isotopy of tangles that may end over all of the boundary. -/
theorem isIsotopic_unit_iff {T T' : SurfaceTangle I S Unit} :
    IsIsotopic T T' ↔ Published2.MarkedTangle.IsIsotopic T T' :=
  Iff.rfl

/-- A tangle with a single label is determined by its set of points. -/
theorem eq_of_bands_eq {T T' : SurfaceTangle I S Unit} (h : T.1.1 = T'.1.1) : T = T' :=
  StatedTangle.ext_of_fst_eq h

/-- Bands that present a tangle and labels of their ends give a tangle, and every tangle arises
so. -/
theorem exists_isPresentation (T : SurfaceTangle I S L) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) (σ : Fin m → Bool → L),
      IsPresentation I c a ∧ T.1 = (bandSystemSet c a, bandEnds a σ) := by
  obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
  exact ⟨n, m, c, a, σ, h, Prod.ext hB he⟩

/-- The ends over one boundary edge have distinct heights: two points of a tangle over the same
component of the boundary that have the same height are equal. -/
theorem eq_of_snd_eq (T : SurfaceTangle I S L) {p q : S × ℝ} (hp : p ∈ T.1.1) (hq : q ∈ T.1.1)
    (hpb : p.1 ∈ I.boundary S)
    (hc : q.1 ∈ connectedComponentIn (I.boundary S) p.1) (h : p.2 = q.2) : p = q :=
  BoundaryTangleSanity.eq_of_snd_eq T hp hq (TangleStack.mem_boundary_prod_real_iff.2 hpb)
    (TangleStack.mem_boundary_prod_real_iff.2 (connectedComponentIn_subset _ _ hc))
    (connectedComponentIn_eq hc) h

/-- Isotopy of tangles is an equivalence relation. -/
theorem equivalence_isIsotopic : Equivalence (IsIsotopic (I := I) (S := S) (L := L)) :=
  Relation.EqvGen.is_equivalence _

/-- A property of tangles that every smooth isotopy keeps is a property of the isotopy class. -/
theorem iff_of_isIsotopic {P : SurfaceTangle I S L → Prop}
    (hP : ∀ T T', IsotopyStep T T' → (P T ↔ P T')) {T T' : SurfaceTangle I S L}
    (h : IsIsotopic T T') : P T ↔ P T' := by
  induction h with
  | rel _ _ h => exact hP _ _ h
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Two tangles have the same class exactly when they are isotopic. -/
theorem mk_eq_mk_iff {T T' : SurfaceTangle I S L} :
    IsotopyClass.mk T = IsotopyClass.mk T' ↔ IsIsotopic T T' :=
  Quot.eq

/-- A quantity that every smooth isotopy keeps is a function of the isotopy class. -/
theorem lift_mk {X : Type*} (f : SurfaceTangle I S L → X)
    (hf : ∀ T T', IsotopyStep T T' → f T = f T') (T : SurfaceTangle I S L) :
    Quot.lift f hf (IsotopyClass.mk T) = f T := rfl

/-- Every isotopy class is the class of a tangle. -/
theorem surjective_mk : Function.Surjective (IsotopyClass.mk (I := I) (S := S) (L := L)) :=
  Quot.mk_surjective

/-- The empty tangle is the only tangle without points. -/
theorem eq_empty_iff {T : SurfaceTangle I S L} : T = empty I S L ↔ T.1.1 = ∅ :=
  ⟨fun h => h ▸ rfl, StatedTangle.eq_empty_of_fst_eq_empty⟩

/-- The empty tangle is isotopic only to itself. -/
theorem isIsotopic_empty_iff {T : SurfaceTangle I S L} :
    IsIsotopic T (empty I S L) ↔ T = empty I S L := by
  refine ⟨fun h => ?_, fun h => h ▸ equivalence_isIsotopic.refl _⟩
  rw [eq_empty_iff, iff_of_isIsotopic (P := fun T => T.1.1 = ∅)
    (fun _ _ => BoundaryTangleSanity.IsotopicB.bands_eq_empty_iff) h]
  rfl

/-- A tangle placed above or below the empty tangle is isotopic to itself. -/
theorem isIsotopic_stack_empty (T : SurfaceTangle I S L) :
    IsIsotopic (StatedTangle.stack T (empty I S L)) T ∧
      IsIsotopic (StatedTangle.stack (empty I S L) T) T :=
  ⟨.rel _ _ (StatedTangle.stack_empty_isotopic T), .rel _ _ (StatedTangle.empty_stack_isotopic T)⟩

/-- The isotopy classes of stated tangles are those on which the stated skein module is built. -/
theorem isotopyClass_sign :
    IsotopyClass I S ℤˣ = StatedTangle.Class I (I.boundary S) ℤˣ := rfl

variable [FiniteDimensional ℝ E] (o : Manifold.Orientation I S) {R : Type*} [CommRing R] (r : Rˣ)

/-- Isotopic stated tangles have the same class in the stated skein module. -/
theorem statedSkein_mk_eq {T T' : SurfaceTangle I S ℤˣ} (h : IsIsotopic T T') :
    StatedSkein.mk o R r T = StatedSkein.mk o R r T' := by
  have h1 : (Quot.mk _ T : StatedTangle.Class I (I.boundary S) ℤˣ) = Quot.mk _ T' :=
    mk_eq_mk_iff.2 h
  rw [StatedSkein.mk, StatedSkein.mk, h1]

/-- The empty stated tangle gives the unit of the stated skein algebra. -/
theorem statedSkein_mk_empty : StatedSkein.mk o R r (empty I S ℤˣ) = 1 := rfl

end General

section Examples

/-- The vertical band over the arc `t ↦ (t (1 - t), t)` of the half-plane, whose ends have the
heights `2` and `0`, presents a tangle. -/
theorem isPresentation_uTurn :
    IsPresentation (𝓡∂ 2) (S := EuclideanHalfSpace 2) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (arch id) (fun t => 2 + (0 - 2) * t) (1 / 2)) :=
  isTangleParam_uTurn (by norm_num)

/-- The boundary of the half-plane is one edge, so the same band at a constant height presents no
tangle: its two ends have the same heights. -/
theorem not_isPresentation_level_uTurn :
    ¬ IsPresentation (𝓡∂ 2) (S := EuclideanHalfSpace 2) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (arch id) (fun _ => 0) (1 / 2)) := by
  intro h
  have hb (t : ℝ) (ht : t = 0 ∨ t = 1) : arch id t ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
    (arch_mem_boundary_iff id (by rcases ht with rfl | rfl <;> simp)).2 ht
  have hm (t : ℝ) (ht : t = 0 ∨ t = 1) : (arch id t, (0 : ℝ)) ∈
      bandSystemSet (fun i : Fin 0 => i.elim0)
        (fun _ : Fin 1 => verticalBand (arch id) (fun _ => 0) (1 / 2)) :=
    Or.inr (mem_iUnion.2 ⟨0, (t, 0), ⟨by rcases ht with rfl | rfl <;> simp, by simp⟩, by simp⟩)
  have h1 := h.2.2.2 _ (hm 0 (.inl rfl)) _ (hm 1 (.inr rfl))
    (TangleStack.mem_boundary_prod_real_iff.2 (hb 0 (.inl rfl)))
    (TangleStack.mem_boundary_prod_real_iff.2 (hb 1 (.inr rfl)))
    (by rw [isPreconnected_boundary_halfPlane.connectedComponentIn (hb 0 (.inl rfl)),
      isPreconnected_boundary_halfPlane.connectedComponentIn (hb 1 (.inr rfl))]) rfl
  exact zero_ne_one (injective_arch_id (congrArg Prod.fst h1))

/-- Ends over different boundary edges may have the same height: a level band across the strip
`[0, 1] × ℝ` presents a tangle. -/
theorem exists_isPresentation_level :
    ∃ a : Fin 1 → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ,
      IsPresentation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (fun i : Fin 0 => i.elim0) a ∧
        (a 0 (0, 0)).2 = (a 0 (1, 0)).2 :=
  ⟨_, isTangleParam_stripPath (h₀ := 0) (h₁ := 0) one_pos _, by simp⟩

/-- No tangle of the half-plane sweeps out

* the flat rectangle over `x ≤ 1`, `|y| ≤ 1` at the height `0`, which meets the boundary in a
  horizontal segment;
* the half of a vertical annulus, which is framed upwards at its one end and downwards at the other;
* the bands over two arcs that cross at one height;
* a rectangle with a cusp. -/
theorem bandSystemSet_ne {n m : ℕ} {c : Fin n → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
    {a : Fin m → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ} (h : IsPresentation (𝓡∂ 2) c a) :
    bandSystemSet c a ≠ {q | q.1.val 0 ≤ 1 ∧ |q.1.val 1| ≤ 1 ∧ q.2 = 0} ∧
      bandSystemSet c a ≠
        {q | q.1.val 1 = 0 ∧ 1 ≤ q.1.val 0 ^ 2 + q.2 ^ 2 ∧ q.1.val 0 ^ 2 + q.2 ^ 2 ≤ 4} ∧
      bandSystemSet c a ≠ {q | ∃ t ∈ Icc (0 : ℝ) 1, q.1.val 0 = t * (1 - t) ∧
        ((q.1.val 1 = t ∧ |q.2 - (2 - 2 * t)| ≤ 1 / 2) ∨
          (q.1.val 1 = t + 1 / 2 ∧ |q.2 - (4 - 14 * t)| ≤ 1 / 2))} ∧
      bandSystemSet c a ≠ {q | ∃ u ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ∃ s ∈ Icc (-1 : ℝ) 1,
        q.1.val 0 = (1 / 4 - u ^ 2) * (2 + s) ∧ q.1.val 1 = u ^ 3 ∧ q.2 = s + 16 * u ^ 3} := by
  obtain ⟨T, hT⟩ : ∃ T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2),
      T.1.1 = bandSystemSet c a :=
    ⟨⟨(bandSystemSet c a, bandEnds a fun _ _ => 1), n, m, c, a, fun _ _ => 1, h, rfl, rfl⟩, rfl⟩
  rw [← hT]
  exact ⟨fun e => BoundaryTangleSanity.not_exists_bands_eq_flat ⟨T, e⟩,
    fun e => BoundaryTangleSanity.not_exists_bands_eq_halfAnnulus ⟨T, e⟩,
    fun e => BoundaryTangleSanity.not_exists_bands_eq_crossing_uTurns ⟨T, e⟩,
    fun e => BoundaryTangleSanity.not_exists_bands_eq_cuspedUTurn ⟨T, e⟩⟩

/-- The vertical band over the unit circle of the plane presents a tangle without end points. -/
theorem exists_isPresentation_cylinder :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → ℂ × ℝ) (a : Fin m → ℝ × ℝ → ℂ × ℝ),
      IsPresentation 𝓘(ℝ, ℂ) c a ∧
        bandSystemSet c a = Metric.sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
  let ⟨T, hT, _⟩ := BoundaryTangleSanity.exists_statedSurfaceTangle_cylinder
  let ⟨n, m, c, a, _, h, e⟩ := exists_isPresentation T
  ⟨n, m, c, a, h, (congrArg Prod.fst e).symm.trans hT⟩

/-- The strip `[0, 1] × ℝ` has a stated tangle with two different end points at the same height. -/
theorem exists_boundary_points_same_height :
    ∃ T : SurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) ℤˣ,
      ∃ p ∈ T.1.1, ∃ q ∈ T.1.1,
        p ∈ (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) × ℝ) ∧
        q ∈ (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) × ℝ) ∧
        p.2 = q.2 ∧ p ≠ q :=
  BoundaryTangleSanity.exists_boundary_points_same_height

/-- Some stated tangles of the half-plane have the same points and different states. -/
theorem exists_ne_of_bands_eq :
    ∃ T T' : SurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2) ℤˣ, T.1.1 = T'.1.1 ∧ T ≠ T' := by
  refine ⟨uTurnTangle 2 0 (by norm_num) 1 1, uTurnTangle 2 0 (by norm_num) (-1) (-1), ?_,
    fun h => ?_⟩
  · rw [uTurnTangle_bands, uTurnTangle_bands]
  · have h1 := HalfPlaneBoundary.bpt_zero_mem_uTurnTangle_ends (h₀ := 2) (h₁ := 0) (by norm_num)
      (1 : ℤˣ) 1
    rw [h, uTurnTangle_ends] at h1
    rcases h1.2 with ⟨e, -⟩ | ⟨e, -⟩ <;> exact absurd e (by decide)

/-- The U-turn is isotopic to its translate by `d` along the boundary line, whose ends lie over
other boundary points. -/
theorem exists_isotopyStep_slide (d : ℝ) :
    ∃ T T' : SurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2) ℤˣ, IsotopyStep T T' ∧
      Prod.fst '' T.1.1 = arch id '' Icc 0 1 ∧
      Prod.fst '' T'.1.1 = arch (fun t => t + d) '' Icc 0 1 := by
  obtain ⟨T', h, hT, -⟩ := BoundaryTangleSanity.exists_isotopic_uTurn_slide d 1 1
  refine ⟨_, T', h, ?_, ?_⟩
  · rw [uTurnTangle_bands]
    ext x
    constructor
    · rintro ⟨q, ⟨t, ht, h0, h1, -⟩, rfl⟩
      exact ⟨t, ht, ((eq_arch_iff id ht _).2 ⟨h0, h1⟩).symm⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨h0, h1⟩ := (eq_arch_iff id ht _).1 rfl
      exact ⟨(_, 2 + (0 - 2) * t), ⟨t, ht, h0, h1, by simp⟩, rfl⟩
  · rw [hT]
    ext x
    constructor
    · rintro ⟨q, ⟨t, ht, h0, h1, -⟩, rfl⟩
      exact ⟨t, ht, ((eq_arch_iff _ ht _).2 ⟨h0, h1⟩).symm⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨h0, h1⟩ := (eq_arch_iff (fun t => t + d) ht _).1 rfl
      exact ⟨(_, 2 + (0 - 2) * t), ⟨t, ht, h0, h1, by simp⟩, rfl⟩

/-- A state that occurs on an end of a stated tangle occurs on an end of every isotopic one. -/
theorem ends_nonempty_iff {T T' : SurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2) ℤˣ}
    (h : IsIsotopic T T') (l : ℤˣ) : (T.1.2 l).Nonempty ↔ (T'.1.2 l).Nonempty :=
  iff_of_isIsotopic (P := fun T => (T.1.2 l).Nonempty)
    (fun _ _ h => BoundaryTangleSanity.IsotopicB.ends_nonempty_iff h l) h

/-- The boundary of the half-plane is one edge, so an isotopy keeps the order of the heights of two
ends with different states. -/
theorem hasEndAbove_iff {T T' : SurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2) ℤˣ}
    (h : IsIsotopic T T') : T.HasEndAbove 1 (-1) ↔ T'.HasEndAbove 1 (-1) :=
  iff_of_isIsotopic (P := fun T => T.HasEndAbove 1 (-1))
    (fun _ _ h => StatedTangle.IsotopicB.hasEndAbove_iff isPreconnected_boundary_halfPlane
      (by decide) h) h

/-- The U-turns with the state `ε₀` at the higher end and the state `ε₁` at the lower end are
isotopic only when their states agree: they have four different classes. -/
theorem isIsotopic_uTurn_iff (hh : 1 < |(2 : ℝ) - 0|) (ε₀ ε₁ δ₀ δ₁ : ℤˣ) :
    IsIsotopic (I := 𝓡∂ 2) (uTurnTangle 2 0 hh ε₀ ε₁) (uTurnTangle 2 0 hh δ₀ δ₁) ↔
      ε₀ = δ₀ ∧ ε₁ = δ₁ := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]; exact equivalence_isIsotopic.refl _⟩
  have key : ∀ ε ε' l : ℤˣ, ((uTurnTangle 2 0 hh ε ε').1.2 l).Nonempty ↔
      ε = l ∨ ε' = l := fun ε ε' l => by
    constructor
    · rintro ⟨p, hp⟩
      rw [uTurnTangle_ends] at hp
      exact hp.2.imp (fun h => h.1) fun h => h.1
    · rintro (rfl | rfl)
      · exact ⟨_, HalfPlaneBoundary.bpt_zero_mem_uTurnTangle_ends hh _ _⟩
      · exact ⟨_, HalfPlaneBoundary.bpt_one_mem_uTurnTangle_ends hh _ _⟩
  have top : ∀ ε ε' : ℤˣ, (uTurnTangle 2 0 hh ε ε').HasEndAbove 1 (-1) ↔ ε = 1 := by
    intro ε ε'
    constructor
    · rintro ⟨p, hp, hall⟩
      by_contra hε
      obtain rfl : ε = -1 := (Int.units_eq_one_or ε).resolve_left hε
      have h2 := hall _ (HalfPlaneBoundary.bpt_zero_mem_uTurnTangle_ends hh _ _)
      rw [uTurnTangle_ends] at hp
      rcases hp.2 with ⟨e, -⟩ | ⟨-, -, hp2⟩
      · exact hε e
      · rw [sub_zero, abs_le] at hp2
        linarith [hp2.2]
    · rintro rfl
      refine ⟨_, HalfPlaneBoundary.bpt_zero_mem_uTurnTangle_ends hh _ _,
        fun p hp => ?_⟩
      rw [uTurnTangle_ends] at hp
      rcases hp.2 with ⟨e, -⟩ | ⟨-, -, hp2⟩
      · exact absurd e (by decide)
      · rw [sub_zero, abs_le] at hp2
        show p.2 < 2
        linarith [hp2.2]
  have h1 := hasEndAbove_iff h
  have h2 := ends_nonempty_iff h 1
  have h3 := ends_nonempty_iff h (-1)
  rw [top, top] at h1
  rw [key, key] at h2 h3
  revert h1 h2 h3
  generalize ε₀ = a, ε₁ = b, δ₀ = c, δ₁ = d
  revert a b c d
  decide

/-- The U-turns with the state `+` at both ends and with the state `-` at both ends have different
isotopy classes. -/
theorem mk_uTurn_ne (hh : 1 < |(2 : ℝ) - 0|) :
    IsotopyClass.mk (I := 𝓡∂ 2) (uTurnTangle 2 0 hh (1 : ℤˣ) 1) ≠
      IsotopyClass.mk (I := 𝓡∂ 2) (uTurnTangle 2 0 hh (-1 : ℤˣ) (-1)) := fun h =>
  absurd ((isIsotopic_uTurn_iff hh 1 1 (-1) (-1)).1 (mk_eq_mk_iff.1 h)) (by decide)

end Examples

end Published2.SurfaceTangleSanity
