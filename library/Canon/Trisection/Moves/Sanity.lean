/-
Tests for the moves on trisection diagrams.
-/
import Canon.Lemmas.HandleCalculus.DiagramModels.OppositeSides
import Canon.Lemmas.HandleCalculus.DiagramModels.ParallelDiagram
import Canon.Lemmas.HandleCalculus.DiagramModels.SlideMove
import Canon.Lemmas.HandleCalculus.DiagramModels.StabilisingMove
import Canon.Lemmas.HandleCalculus.DiagramMoveLaws
import Canon.Lemmas.HandleCalculus.DiagramMoves
import Canon.Lemmas.HandleCalculus.StabilisationCrossings
import Canon.Lemmas.Trisection.TorusMirror
import Canon.Trisection.Moves
import Canon.Trisection.Witnesses.TorusStabilisation
import Canon.Lemmas.ComplementaryLemmas.TrisectionMoves.HeegaardMoves
import Canon.Lemmas.Checks.Trisection.MoveConventions
import Canon.Trisection.Witnesses.SlideRegion

/-!
# Tests for the trisection moves

* Laws: being diffeomorphic is an equivalence, being isotopic is reflexive, symmetric
  and transitive, colourwise ambient isotopies give isotopies, and isotopic diagrams have the same
  surface; diffeomorphisms and isotopies keep the genus; stabilisation is insensitive to
  diffeomorphisms; a handle slide is undone by a handle slide.
* The usual notions: handle slides and isotopies are those of the curves of Heegaard diagrams.
* Examples: a diagram is diffeomorphic and isotopic to the same curves run from other base
  points, though for the torus no diffeomorphism carries each curve to its namesake point by
  point; moving a geodesic of the torus diagram in parallel is an isotopy.
* Non-examples: the torus diagram is not diffeomorphic to its mirror image and not isotopic to
  the same torus with the colours cycled; no diagram is a slide or a move of itself; the diagram
  of genus zero is diffeomorphic and not isotopic to its mirror image; no move leads from a
  diagram of genus at most one to itself, so diffeomorphisms and isotopies are no moves; a diagram
  of genus zero or one admits no handle slide and is no stabilisation or stabilising diagram;
  no stabilisation of the torus diagram is one of its mirror image; three parallel curves at each
  of three holes are no stabilising diagram, nor are curves that cross like those of one and lie
  on both sides of a hole.
* Real examples: the stabilising diagram on the standard surface of genus three, which is a
  stabilisation of the diagram of genus zero; a handle slide between diagrams of genus two, which
  changes the slid system, in each of the three colours; all three moves occur.
* Values: a handle slide changes exactly one colour and keeps the genus and the surface; the curve
  that it takes away, the new one and one that stays bound a region, so they cut the surface; a
  stabilisation adds three to the genus and two to the common points of any two colours; the curve
  of colour `b` of a block of a stabilising diagram meets that of colour `b + 1` in exactly one
  point, and curves of parallel pairs or of two blocks do not meet.
-/

namespace Trisection.MovesSanity

open Set Metric
open scoped Manifold ContDiff

open HandleCalculus.DiagramMoves

variable {T T' T'' : Diagram}

/-- Example. Every diagram is diffeomorphic and isotopic to itself. -/
theorem isDiffeomorphic_isIsotopic_self (T : Diagram) : IsDiffeomorphic T T ∧ IsIsotopic T T :=
  ⟨isDiffeomorphic_refl T, isIsotopic_refl T⟩

/-- Law. Being diffeomorphic is symmetric. -/
theorem isDiffeomorphic_symm (h : IsDiffeomorphic T T') : IsDiffeomorphic T' T := by
  obtain ⟨φ, hφ, hc⟩ := h
  exact ⟨φ.symm, hφ.diffeomorph_symm, fun c => by
    rw [← hc c, ← image_comp]
    simp⟩

/-- Law. Being diffeomorphic is transitive. -/
theorem isDiffeomorphic_trans (h : IsDiffeomorphic T T') (h' : IsDiffeomorphic T' T'') :
    IsDiffeomorphic T T'' := by
  obtain ⟨φ, hφ, hc⟩ := h
  obtain ⟨ψ, hψ, hd⟩ := h'
  exact ⟨φ.trans ψ, hφ.diffeomorph_trans hψ, fun c => by
    rw [Diffeomorph.coe_trans, image_comp, hc c, hd c]⟩

/-- Law. Being isotopic is symmetric, and isotopic diagrams, as those that differ by a handle
slide, have the same oriented surface. -/
theorem same_surface :
    (IsIsotopic T T' → IsIsotopic T' T ∧ T'.surface = T.surface) ∧
      (IsHandleSlide T T' → T'.surface = T.surface) :=
  ⟨fun h => ⟨isIsotopic_symm h, h.1⟩, fun h => h.1⟩

/-- Example. The same curves run from other base points form a diffeomorphic and isotopic
diagram; for the torus no diffeomorphism carries each curve to its namesake point by point. -/
theorem exists_isDiffeomorphic_not_pointwise :
    ∃ T' : Diagram, IsDiffeomorphic TorusDiagram.diagram T' ∧
      IsIsotopic TorusDiagram.diagram T' ∧ ∃ h : T'.genus = TorusDiagram.diagram.genus,
        ¬ ∃ φ : TorusDiagram.diagram.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier,
          ∀ c i, φ ∘ TorusDiagram.diagram.curve c i = T'.curve c (Fin.cast h.symm i) := by
  refine ⟨shifted TorusDiagram.diagram ![1, 0, 0],
    (isDiffeomorphic_isIsotopic_shifted _ _).1, (isDiffeomorphic_isIsotopic_shifted _ _).2, rfl,
    fun ⟨φ, hφ⟩ => ?_⟩
  have e : TorusDiagram.curves 0 0 1 = TorusDiagram.curves 1 0 1 :=
    (TorusCurves.curves_eq_iff TorusCurves.Shear.id Real.pi (0 : Fin 1) 0 1 1).1.2 ⟨rfl, rfl⟩
  have h0 : φ (TorusDiagram.curves 0 0 1) =
      TorusDiagram.curves 0 0 (1 * Circle.exp 1) := congrFun (hφ 0 (0 : Fin 1)) 1
  have h1 : φ (TorusDiagram.curves 1 0 1) =
      TorusDiagram.curves 1 0 (1 * Circle.exp 0) := congrFun (hφ 1 (0 : Fin 1)) 1
  rw [e, h1] at h0
  simp only [one_mul, Circle.exp_zero] at h0
  have h2 := ((TorusCurves.curves_eq_iff TorusCurves.Shear.id Real.pi (0 : Fin 1) 0
    (Circle.exp 1) 1).1.1 h0.symm).1
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h2
  have hm1 : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
  rcases le_or_gt m 0 with h | h
  · have : (m : ℝ) ≤ 0 := by exact_mod_cast h
    nlinarith [Real.pi_pos]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h
    nlinarith [Real.pi_pos]

/-- Example. Moving the third geodesic of the torus diagram in parallel is an isotopy, to a
diagram with another third curve. -/
theorem isIsotopic_parallel :
    IsIsotopic TorusDiagram.diagram movedTorus ∧
      ∀ h : movedTorus.surface = TorusDiagram.diagram.surface,
        movedTorus.systemOn h 2 ≠ TorusDiagram.diagram.system 2 := by
  refine ⟨isIsotopic_movedTorus, fun h e => ?_⟩
  have key {S : Manifold.OrientedManifold.{0} (𝓡 2)} {g : ℕ} {k : Fin 3 → ℕ}
      {γ γ' : Fin 3 → Fin g → Circle → S.carrier} (hγ : AreDiagramCurves g k γ)
      (hγ' : AreDiagramCurves g k γ') (c : Fin 3)
      (h : (Diagram.ofCurves S hγ').surface = (Diagram.ofCurves S hγ).surface)
      (e : (Diagram.ofCurves S hγ').systemOn h c = (Diagram.ofCurves S hγ).system c) :
      ⋃ i, range (γ' c i) = ⋃ i, range (γ c i) := e
  have hm : TorusCurves.curves TorusCurves.Shear.id (Real.pi / 2) 2 0 (Circle.exp 0) ∈
      ⋃ i, range (TorusDiagram.curves 2 i) :=
    key TorusDiagram.areDiagramCurves_curves areDiagramCurves_movedTorus 2 h e ▸
      mem_iUnion.2 ⟨0, mem_range_self _⟩
  obtain ⟨i, u, hu⟩ := mem_iUnion.1 hm
  obtain ⟨t, rfl⟩ := Circle.exp_surjective u
  simp only [TorusDiagram.curves, TorusCurves.curves_exp] at hu
  obtain ⟨m, hm0⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1 hu 0
  obtain ⟨n, hn0⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1 hu 1
  simp [TorusCurves.path, TorusCurves.angles, TorusCurves.Shear.id] at hm0 hn0
  have hpi := Real.pi_ne_zero
  field_simp at hm0 hn0
  have h4 : (4 : ℝ) * ((n : ℝ) - m) = -1 := mul_left_cancel₀ hpi (by linarith)
  have : (4 : ℤ) * (n - m) = -1 := by exact_mod_cast h4
  omega

/-- Non-example. The torus diagram is not diffeomorphic to the same curves on the torus with the
opposite orientation. -/
theorem not_isDiffeomorphic_mirror :
    ¬ IsDiffeomorphic TorusDiagram.diagram TorusDiagram.mirror :=
  TorusDiagram.not_isDiffeomorphic_mirror

/-- Non-example. The diagram of genus zero is diffeomorphic to its mirror image and not isotopic
to it: an isotopy stays on one oriented surface. -/
theorem not_isIsotopic_mirror :
    IsDiffeomorphic SphereDiagram.diagram sphereMirror ∧
      ¬ IsIsotopic SphereDiagram.diagram sphereMirror :=
  isDiffeomorphic_sphereMirror

/-- Value. Diffeomorphisms, isotopies and handle slides keep the genus, a stabilisation adds
three. -/
theorem genus_eq :
    (IsDiffeomorphic T T' → T.genus = T'.genus) ∧ (IsIsotopic T T' → T.genus = T'.genus) ∧
      (IsHandleSlide T T' → T.genus = T'.genus ∧ 2 ≤ T.genus) ∧
      (IsStabilisation T T' → T'.genus = T.genus + 3) := by
  refine ⟨fun h => genus_eq_of_isDiffeomorphic h, fun h => genus_eq_of_isIsotopic h,
    fun h => ⟨genus_eq_of_isHandleSlide h, ?_⟩, fun h => genus_eq_of_isStabilisation h⟩
  obtain ⟨-, c, i, j, P, hij, -⟩ := h
  have := Fin.val_ne_of_ne hij
  omega

/-- Non-example. A diagram of genus at most one admits no handle slide and none of genus less
than three is a stabilisation; in particular the torus diagram is none of the special diagrams. -/
theorem not_isHandleSlide_torus :
    (¬ IsHandleSlide TorusDiagram.diagram T) ∧ (¬ IsStabilisation T TorusDiagram.diagram) ∧
      ¬ IsStandardStabilising TorusDiagram.diagram :=
  ⟨fun h => absurd (genus_eq.2.2.1 h).2 (show ¬ 2 ≤ 1 by norm_num),
    fun h => absurd (genus_eq_of_isStabilisation h) (show ¬ 1 = T.genus + 3 by omega),
    fun h => absurd h.1 (show ¬ 1 = 3 by norm_num)⟩

/-- Non-example. No move leads from the torus diagram to a diagram of genus one or zero, so not to
itself or to a diffeomorphic or isotopic diagram. -/
theorem not_isMove_torus (h : T.genus ≤ 1) :
    ¬ IsMove TorusDiagram.diagram T ∧ ¬ IsMove T TorusDiagram.diagram := by
  have hT : TorusDiagram.diagram.genus = 1 := rfl
  constructor
  · rintro (h' | h' | h')
    · exact not_isHandleSlide_torus.1 h'
    · have := genus_eq.2.2.2 h'
      omega
    · exact (not_isHandleSlide_torus (T := T)).2.1 h'
  · rintro (h' | h' | h')
    · have := genus_eq.2.2.1 h'
      omega
    · exact (not_isHandleSlide_torus (T := T)).2.1 h'
    · have := genus_eq.2.2.2 h'
      omega

/-- Law. The three moves are handle slides, stabilisations and, as these read backwards,
destabilisations. -/
theorem isMove_of :
    (IsHandleSlide T T' → IsMove T T') ∧ (IsStabilisation T T' → IsMove T T' ∧ IsMove T' T) :=
  ⟨.inl, fun h => ⟨.inr (.inl h), .inr (.inr h)⟩⟩

/-- Value. In a stabilising diagram the curve of colour `b` of the block `b` meets the curve of
colour `b + 1` of that block in exactly one point. -/
theorem existsUnique_meet (h : IsStandardStabilising T) :
    T.genus = 3 ∧ ∃ e : Fin 3 → (Fin 3 ≃ Fin T.genus), ∀ b,
      ∃! x, x ∈ range (T.curve b (e b b)) ∩ range (T.curve (b + 1) (e (b + 1) b)) := by
  obtain ⟨hg, e, -, hA⟩ := h
  refine ⟨hg, e, fun b => ?_⟩
  obtain ⟨A, -, hinj, h0, -, hb, -⟩ := hA b
  have hmem : ∀ u : Circle, ((u, 0) : Circle × ℝ) ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 :=
    fun u => ⟨trivial, ⟨le_rfl, zero_le_one⟩⟩
  refine ⟨A (1, 0), ⟨?_, h0 ▸ mem_range_self (1 : Circle)⟩, ?_⟩
  · exact (hb.symm.subset (mem_image_of_mem A (show ((1 : Circle), (0 : ℝ)) ∈
      ({1} : Set Circle) ×ˢ Icc (0 : ℝ) 1 from ⟨rfl, ⟨le_rfl, zero_le_one⟩⟩))).2
  · rintro x ⟨hx, hx'⟩
    obtain ⟨u, rfl⟩ := h0.symm.subset hx'
    obtain ⟨⟨v, s⟩, ⟨rfl : v = 1, hs⟩, hv⟩ := hb.subset ⟨mem_image_of_mem A (hmem u), hx⟩
    have := hinj (mk_mem_prod (mem_univ _) hs) (hmem u) hv
    rw [← this] at hv
    simp only [Prod.mk.injEq] at this
    rw [← this.1]

/-- Real example. Three holes, each with two parallel chords, give a standard stabilising diagram
on the standard surface of genus three, with parameters `(3; 1, 1, 1)`. -/
theorem isStandardStabilising_stabilisingDiagram :
    IsStandardStabilising HandleCalculus.DiagramModels.stabilisingDiagram :=
  HandleCalculus.DiagramModels.isStandardStabilising_stabilisingDiagram

/-- Real example. Standard stabilising diagrams exist. -/
theorem exists_isStandardStabilising : ∃ T : Diagram, IsStandardStabilising T :=
  ⟨_, isStandardStabilising_stabilisingDiagram⟩

/-- Real example. The stabilising diagram is a stabilisation of the diagram of the sphere, so a
move leads from the latter to it and a destabilisation back; the parameters go from `(0; 0, 0, 0)`
to `(3; 1, 1, 1)`. -/
theorem isStabilisation_sphere :
    IsStabilisation SphereDiagram.diagram HandleCalculus.DiagramModels.stabilisingDiagram ∧
      IsMove SphereDiagram.diagram HandleCalculus.DiagramModels.stabilisingDiagram ∧
      IsMove HandleCalculus.DiagramModels.stabilisingDiagram SphereDiagram.diagram ∧
      ∀ c, HandleCalculus.DiagramModels.stabilisingDiagram.k c = SphereDiagram.diagram.k c + 1 :=
  have h := HandleCalculus.DiagramModels.isStabilisation_stabilisingDiagram
  ⟨h, (isMove_of.2 h).1, (isMove_of.2 h).2, fun _ => rfl⟩

/-- Real example. Stabilisations exist. -/
theorem exists_isStabilisation : ∃ T T' : Diagram, IsStabilisation T T' :=
  ⟨_, _, isStabilisation_sphere.1⟩

/-- Real example. Of the diagram of genus two with three parallel systems of circles around the
two legs of a pair of pants, the band sum of the circles of the first colour is a handle slide,
and that colour's system changes. -/
theorem isHandleSlide_pants :
    IsHandleSlide HandleCalculus.DiagramModels.slideDiagram
        HandleCalculus.DiagramModels.slidDiagram ∧
      IsMove HandleCalculus.DiagramModels.slideDiagram HandleCalculus.DiagramModels.slidDiagram ∧
      ∃ x, x ∈ HandleCalculus.DiagramModels.slidDiagram.system 0 ∧
        x ∉ HandleCalculus.DiagramModels.slideDiagram.system 0 := by
  refine ⟨HandleCalculus.DiagramModels.isHandleSlide_slidDiagram,
    isMove_of.1 HandleCalculus.DiagramModels.isHandleSlide_slidDiagram,
    HandleCalculus.DiagramModels.pantsSheet 3, mem_iUnion.2 ⟨(0 : Fin 2), ⟨1, ?_⟩⟩, fun h => ?_⟩
  · show HandleCalculus.DiagramModels.slidCurve 0 0 1 = _
    simp [HandleCalculus.DiagramModels.slidCurve]
  · obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
    have hn : ‖(1 / 4 : ℂ) * (u : ℂ)‖ = 1 / 4 := by simp [Circle.norm_coe]
    have key : ∀ i : Fin 2, ((i : ℕ) : ℂ) + (1 / 4 + ((0 : Fin 3) : ℕ) / 100 : ℝ) * (u : ℂ) ∈
        Manifold3.discWithHoles 2 ∧
        ‖((i : ℕ) : ℂ) + (1 / 4 + ((0 : Fin 3) : ℕ) / 100 : ℝ) * (u : ℂ)‖ ≤ 5 / 4 := by
      intro i
      have e1 : ((1 / 4 + ((0 : Fin 3) : ℕ) / 100 : ℝ) : ℂ) = 1 / 4 := by norm_num
      rw [e1]
      generalize (1 / 4 : ℂ) * (u : ℂ) = w at hn ⊢
      have h1 := norm_add_le ((i : ℕ) : ℂ) w
      have hi : ‖((i : ℕ) : ℂ)‖ ≤ 1 := by fin_cases i <;> simp
      have hb : ‖((i : ℕ) : ℂ) + w‖ ≤ 5 / 4 := by linarith
      refine ⟨⟨le_trans hb (by norm_num), fun k hk => ?_⟩, hb⟩
      rcases eq_or_ne (i : ℕ) k with rfl | hne
      · simp [hn]
      · have h2 : (1 : ℝ) ≤ ‖((i : ℕ) : ℂ) - (k : ℂ)‖ := by
          fin_cases i <;> interval_cases k <;> first | exact absurd rfl hne | norm_num
        have h3 := norm_sub_norm_le (((i : ℕ) : ℂ) - (k : ℂ)) (-w)
        rw [norm_neg, sub_neg_eq_add, sub_add_eq_add_sub] at h3
        linarith
    have e := HandleCalculus.DiagramModels.injOn_pantsSheet (key i).1
      ⟨by norm_num, fun k hk => by interval_cases k <;> norm_num⟩ hu
    have := (key i).2
    rw [e] at this
    norm_num at this

/-- Law. Renumbering the colours cyclically keeps handle slides. -/
theorem isHandleSlide_cycled (h : IsHandleSlide T T') : IsHandleSlide (cycled T) (cycled T') := by
  obtain ⟨h, c, i, j, P, hij, hc, hP⟩ := h
  obtain ⟨d, rfl⟩ : ∃ d : Fin 3, d + 1 = c := ⟨c - 1, sub_add_cancel _ _⟩
  exact ⟨h, d, i, j, P, hij, fun c' hd => hc (c' + 1) fun e => hd (add_right_cancel e), hP⟩

/-- Real example. Handle slides occur in each of the three colours. -/
theorem exists_isHandleSlide_colour :
    ∀ c : Fin 3, ∃ (T T' : Diagram) (h : T'.surface = T.surface),
      IsHandleSlide T T' ∧ T'.systemOn h c ≠ T.system c := by
  have key {c : Fin 3} : (∃ (T T' : Diagram) (h : T'.surface = T.surface),
      IsHandleSlide T T' ∧ T'.systemOn h (c + 1) ≠ T.system (c + 1)) →
        ∃ (T T' : Diagram) (h : T'.surface = T.surface),
          IsHandleSlide T T' ∧ T'.systemOn h c ≠ T.system c :=
    fun ⟨T, T', h, hs, hne⟩ => ⟨cycled T, cycled T', h, isHandleSlide_cycled hs, hne⟩
  have h0 : ∃ (T T' : Diagram) (h : T'.surface = T.surface),
      IsHandleSlide T T' ∧ T'.systemOn h 0 ≠ T.system 0 := by
    obtain ⟨h, -, x, hx, hx'⟩ := isHandleSlide_pants
    exact ⟨HandleCalculus.DiagramModels.slideDiagram, HandleCalculus.DiagramModels.slidDiagram,
      rfl, h, fun e => hx' ((Set.ext_iff.1 e x).1 hx)⟩
  intro c
  fin_cases c
  exacts [h0, key (key h0), key h0]

/-- Non-example. No diagram on the torus whose system of colour `c` is that of colour `c + 1` of
the torus diagram is isotopic to it: a meridian cannot be moved onto a parallel, however smooth
each single curve of a family is. -/
theorem not_isIsotopic_cycled :
    ∀ (T' : Diagram) (h : T'.surface = TorusDiagram.diagram.surface),
      (∀ c, T'.systemOn h c = TorusDiagram.diagram.system (c + 1)) →
        ¬ IsIsotopic TorusDiagram.diagram T' := fun _ _ hc ⟨_, F, hs, he, hd, h0, h1⟩ =>
  not_isIsotopic_cycledTorus.2 ⟨rfl, F, hs, he, hd, h0, fun c => (h1 c).trans (hc c)⟩

/-- Example for the non-example above: there is such a diagram, the torus with the colours
cycled. -/
theorem exists_cycled :
    ∃ (T' : Diagram) (h : T'.surface = TorusDiagram.diagram.surface),
      ∀ c, T'.systemOn h c = TorusDiagram.diagram.system (c + 1) :=
  ⟨cycledTorus, rfl, fun _ => rfl⟩

/-- Law. Isotopy is transitive. -/
theorem isIsotopic_transitive (h : IsIsotopic T T') (h' : IsIsotopic T' T'') :
    IsIsotopic T T'' :=
  isIsotopic_trans h h'

/-- Law, the usual notion. Ambient isotopies of the surface, one for each colour, give an isotopy
of diagrams. -/
theorem isIsotopic_of_ambient_isotopies (h : T'.surface = T.surface)
    (Φ : Fin 3 → ℝ → (T.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ T.surface.carrier))
    (hΦ : ∀ c, ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × T.surface.carrier => Φ c p.1 p.2)
    (h0 : ∀ c x, Φ c 0 x = x) (h1 : ∀ c, Φ c 1 '' T.system c = T'.systemOn h c) :
    IsIsotopic T T' :=
  isIsotopic_of_ambient h Φ hΦ h0 h1

/-- Value. A handle slide changes the system of exactly one colour. -/
theorem slide_changes_one (h : IsHandleSlide T T') :
    ∃ (hs : T'.surface = T.surface) (c : Fin 3),
      ∀ c', T'.systemOn hs c' = T.system c' ↔ c' ≠ c :=
  systemOn_eq_iff_of_isHandleSlide h

/-- Value. The curve that a handle slide takes away, the one that it puts in its place and a curve
of that colour that stays are together the boundary of a region of the surface. -/
theorem exists_region_of_isHandleSlide (h : IsHandleSlide T T') :
    ∃ (hs : T'.surface = T.surface) (c : Fin 3) (j : Fin T.genus) (Q : Set T.surface.carrier),
      range (T.curve c j) ⊆ T'.systemOn hs c ∧
      frontier Q = symmDiff (T.system c) (T'.systemOn hs c) ∪ range (T.curve c j) ∧
      IsConnected (interior Q) ∧ closure (interior Q) = Q :=
  Trisection.exists_region_of_isHandleSlide h

/-- Non-example. To put another curve in the place of one of a colour is no handle slide unless the
old and the new curve cut the surface together with a curve of that colour that stays. -/
theorem not_isHandleSlide_of_isPreconnected (hs : T'.surface = T.surface)
    (h : ∀ c j, range (T.curve c j) ⊆ T'.systemOn hs c →
      IsPreconnected (symmDiff (T.system c) (T'.systemOn hs c) ∪ range (T.curve c j))ᶜ) :
    ¬ IsHandleSlide T T' := fun h' =>
  let ⟨_, c, j, hj, hn⟩ := not_isPreconnected_of_isHandleSlide h'
  hn (h c j hj)

/-- Non-example. In no genus is a diagram a handle slide, or a move, of itself. -/
theorem not_isMove_refl (T : Diagram) : ¬ IsHandleSlide T T ∧ ¬ IsMove T T :=
  ⟨not_isHandleSlide_self T, not_isMove_self T⟩

/-- Law. Being a stabilisation is unchanged by diffeomorphisms of either diagram. -/
theorem isStabilisation_of_isDiffeomorphic {T₁ T₁' : Diagram} (h : IsStabilisation T T')
    (hT : IsDiffeomorphic T T₁) (hT' : IsDiffeomorphic T' T₁') : IsStabilisation T₁ T₁' :=
  isStabilisation_congr h hT hT'

/-- Non-example. A stabilisation of the torus diagram is none of its mirror image: the three curves
of the torus are still the only ones of three colours that meet pairwise, and the signs of their
crossings tell the two orientations apart. -/
theorem not_isStabilisation_mirror (h : IsStabilisation TorusDiagram.diagram T') :
    ¬ IsStabilisation TorusDiagram.mirror T' :=
  TorusDiagram.not_isStabilisation_mirror h

/-- Value. In a stabilising diagram curves of two blocks do not meet, the two parallel curves of
a block do not meet, and the third meets each of them in one point. -/
theorem meet_of_isStandardStabilising (h : IsStandardStabilising T) :
    ∃ e : Fin 3 → (Fin 3 ≃ Fin T.genus),
      (∀ b b' c c', b ≠ b' →
        Disjoint (range (T.curve c (e c b))) (range (T.curve c' (e c' b')))) ∧
      ∀ b, Disjoint (range (T.curve (b + 1) (e (b + 1) b)))
          (range (T.curve (b + 2) (e (b + 2) b))) ∧
        ∀ d, d ≠ b → ∃! x, x ∈ range (T.curve b (e b b)) ∩ range (T.curve d (e d b)) :=
  blocks_meet h

/-- Value. Two colours of a stabilising diagram have two common points, and a stabilisation has these
beside the common points of the two colours of the old diagram: the sum is taken away from the
curves, so none of them gains or loses a crossing. -/
theorem encard_inter_system {c d : Fin 3} (hcd : c ≠ d) :
    (IsStandardStabilising T → (T.system c ∩ T.system d).encard = 2) ∧
      (IsStabilisation T T' →
        (T'.system c ∩ T'.system d).encard = (T.system c ∩ T.system d).encard + 2) :=
  ⟨fun h => encard_inter_of_isStandardStabilising h hcd,
    fun h => encard_inter_of_isStabilisation h hcd⟩

/-- Non-example. Three parallel curves at each of three holes form a diagram of genus three with
the blocks and the annuli, but no curve crosses an annulus: it is no stabilising diagram. -/
theorem not_isStandardStabilising_parallel :
    ¬ IsStandardStabilising HandleCalculus.DiagramModels.parallelBlockDiagram := by
  rintro ⟨-, e, -, hA⟩
  obtain ⟨A, -, -, h0, -, harc, -⟩ := hA 0
  have hx := harc.symm.subset ⟨(1, 0), ⟨rfl, le_rfl, zero_le_one⟩, rfl⟩
  exact disjoint_left.1 (HandleCalculus.DiagramModels.disjoint_parallelBlockCurve
    (.inl (by decide : (0 : Fin 3) ≠ 0 + 1))) hx.2 (h0.subset ⟨1, rfl⟩)

open HandleCalculus.DiagramModels in
/-- Non-example. A diagram of genus three whose curves cross like those of the stabilising diagram,
but where the two that do not meet at the middle hole lie on opposite sides of it, so that they
bound no annulus away from the other holes. -/
theorem not_isStandardStabilising_opposite : ¬ IsStandardStabilising oppositeDiagram := by
  rintro ⟨-, (e : Fin 3 → Fin 3 ≃ Fin 3), -, hA⟩
  have he : ∀ b : Fin 3, e b b = b ∧ e (b + 1) b = b ∧ e (b + 2) b = b := fun b => by
    obtain ⟨A, -, -, h0, h1, harc, -⟩ := hA b
    have hx := harc.symm.subset ⟨(1, 0), ⟨rfl, le_rfl, zero_le_one⟩, rfl⟩
    have hy := harc.symm.subset ⟨(1, 1), ⟨rfl, zero_le_one, le_rfl⟩, rfl⟩
    obtain ⟨h, h'⟩ := eq_of_not_disjoint_oppositeCurve (c := b) (c' := b + 1) (i := e b b)
      (j := e (b + 1) b) (by omega) (not_disjoint_iff.2 ⟨_, hx.2, h0.subset ⟨1, rfl⟩⟩)
    obtain ⟨k, k'⟩ := eq_of_not_disjoint_oppositeCurve (c := b) (c' := b + 2) (i := e b b)
      (j := e (b + 2) b) (by omega) (not_disjoint_iff.2 ⟨_, hy.2, h1.subset ⟨1, rfl⟩⟩)
    have hb : b = e b b := by
      rcases h' with h' | h'
      · exact h'
      · rcases k' with k' | k'
        · exact k'
        · exact absurd (h'.trans k'.symm) (by omega)
    exact ⟨hb.symm, h.symm.trans hb.symm, k.symm.trans hb.symm⟩
  obtain ⟨e1, e2, e0⟩ := he 1
  have hc : ∀ c, e c 1 = 1 := fun c => by fin_cases c <;> assumption
  obtain ⟨A, hA, hi, h0, h1, -, hd⟩ := hA 1
  obtain ⟨b, c, hb, h⟩ := not_disjoint_oppositeBand hA hi
    (h0.trans (congrArg (fun i => range (oppositeCurve 2 i)) e2))
    (h1.trans (congrArg (fun i => range (oppositeCurve 0 i)) e0))
  obtain ⟨b, rfl⟩ := (e c).surjective b
  exact h (hd b c fun h' => hb (h' ▸ hc c))

/-- Law. A handle slide is undone by a handle slide, and every move by a move. -/
theorem isHandleSlide_isMove_symm :
    (IsHandleSlide T T' → IsHandleSlide T' T) ∧ (IsMove T T' → IsMove T' T) := by
  refine ⟨ComplementaryLemmas.TrisectionMoves.isHandleSlide_symm, ?_⟩
  rintro (h | h | h)
  exacts [.inl (ComplementaryLemmas.TrisectionMoves.isHandleSlide_symm h), .inr (.inr h), .inr (.inl h)]

section Heegaard

variable {R : Type*} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R]

/-- The usual notion. On a surface with complex charts a handle slide of a trisection diagram is a
handleslide of Heegaard diagrams for the curves of one colour, the other colours being unchanged. -/
theorem isHandleSlide_iff_isSmoothHandleslide (h : T'.surface = T.surface)
    (e : T.surface.carrier ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ R) :
    IsHandleSlide T T' ↔ ∃ c, (∀ c', c' ≠ c → T'.systemOn h c' = T.system c') ∧
      FloerAnalysis.IsSmoothHandleslide ∅ (fun l => e ∘ T.curve c l)
        fun l => e ∘ (h ▸ T'.curve c l : Circle → T.surface.carrier) :=
  ComplementaryLemmas.TrisectionMoves.isHandleSlide_iff h e

/-- The usual notion. On a surface with complex charts an isotopy of trisection diagrams is an
isotopy of Heegaard diagrams for the curves of every colour. -/
theorem isIsotopic_iff_isSmoothCircleIsotopy (h : T'.surface = T.surface)
    (e : T.surface.carrier ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ R) :
    IsIsotopic T T' ↔
      ∀ c, FloerAnalysis.IsSmoothCircleIsotopy ∅ (fun l => e ∘ T.curve c l)
        fun l => e ∘ (h ▸ T'.curve c l : Circle → T.surface.carrier) :=
  ComplementaryLemmas.TrisectionMoves.isIsotopic_iff h e

end Heegaard

/-- Value. A diffeomorphism of diagrams carries the curves of every colour to those of the same
colour one by one. -/
theorem isDiffeomorphic_iff_curves : IsDiffeomorphic T T' ↔
    ∃ φ : T.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier,
      T.surface.orientation.Preserves T'.surface.orientation φ ∧
        ∀ c, ∃ e : Fin T.genus ≃ Fin T'.genus,
          ∀ i, φ '' range (T.curve c i) = range (T'.curve c (e i)) :=
  Checks.Trisection.isDiffeomorphic_iff

/-- Value. The two discs along which a stabilisation is glued have the same orientation: the chart
of one preserves the orientation of the plane where that of the other does. -/
theorem exists_discs_of_isStabilisation (h : IsStabilisation T T') :
    ∃ (T₀ : Diagram) (e : ℂ → T.surface.carrier) (e₀ : ℂ → T₀.surface.carrier),
      IsStandardStabilising T₀ ∧ Topology.IsOpenEmbedding e ∧ Topology.IsOpenEmbedding e₀ ∧
        (∀ c, Disjoint (e '' closedBall 0 2) (T.system c)) ∧
        (∀ c, Disjoint (e₀ '' closedBall 0 2) (T₀.system c)) ∧
        ∀ (w : _root_.Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ))) (z : ℂ),
          1 / 2 < ‖z‖ → ‖z‖ < 2 →
            ((Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w).PreservesAt T.surface.orientation e z ↔
              (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w).PreservesAt T₀.surface.orientation e₀
                z⁻¹) := by
  obtain ⟨T₀, e, e₀, f, f₀, hT₀, he, he', he₀, he₀', hd, hd₀, hf, hf₀, ho, ho₀, -, -, -, hg, -⟩ := h
  refine ⟨T₀, e, e₀, hT₀, he, he₀, hd, hd₀, fun w z hz hz' => ?_⟩
  have hz0 : 0 < ‖z‖ := by linarith
  have hx : e z ∉ e '' closedBall 0 (1 / 2) := fun hx => by
    have := mem_closedBall_zero_iff.1 (he.injective.mem_set_image.1 hx)
    linarith
  have hy : e₀ z⁻¹ ∉ e₀ '' closedBall 0 (1 / 2) := fun hy => by
    have := mem_closedBall_zero_iff.1 (he₀.injective.mem_set_image.1 hy)
    rw [norm_inv, inv_le_comm₀ hz0 (by norm_num)] at this
    linarith
  exact Checks.Trisection.preservesAt_disc_iff he' he₀' (norm_pos_iff.1 hz0) (hf ⟨_, hx⟩)
    (hf₀ ⟨_, hy⟩) (ho _ hx) (ho₀ _ hy)
    (((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).eventually_mem ⟨hz, hz'⟩ |>.mono
        fun y h => hg y h.1 h.2) w

end Trisection.MovesSanity
