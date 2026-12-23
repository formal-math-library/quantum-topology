/-
Tests of cusp triangulations and of the first homology of the cusp tori.
-/
import Canon.ThreeDIndex.CuspTriangulation
import Canon.ThreeDIndex.NormalMulticurve
import Canon.Lemmas.Supplements.CuspTriangulation.MixedCusps
import Canon.Lemmas.ThreeDIndex.ConedFigureEight
import Canon.Lemmas.ThreeDIndex.BasicEdges
import Canon.Lemmas.ThreeDIndex.Examples
import Canon.Lemmas.ThreeDIndex.PeripheralBasis
import Canon.Lemmas.ThreeDIndex.Relabelling
import Canon.Lemmas.ThreeDIndex.TwoTriangleCusp

/-!
# Tests: cusp triangulations

* The figure-eight triangulation has one cusp, whose triangulation has eight triangles and four
  vertices of valence six, the two ends of each edge being different vertices; its cusp is a torus.
  The oriented double has four spherical cusps, a Klein bottle fails the orientation, and two
  cusps of Euler characteristics `2` and `-2` fail though their sum is zero.  A torus next to a
  sphere, a cusp of genus two and a torus link at a vertex that is kept fail as well.
* A gluing has torus cusps after some renumbering exactly when its tetrahedra can be oriented
  coherently and its cusps have Euler characteristic zero.  With torus cusps there are as many
  edges as tetrahedra, the edge equations have rank `N - r` and the homology of the cusps is
  `ℤ × ℤ` for each.
* The boundary has triangles at ideal vertices only: with the cusp coned off, every cycle is zero.
* The flux of an anticlockwise arc leaves the triangle where the arc does; the circles at the
  vertices are cycles for oriented gluings, not for a Klein bottle, and have one relation on each
  cusp; the homology of the figure-eight cusp is `ℤ × ℤ`, detected by two periods.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra.CuspTriangulationSanity

open IdealExamples IndexExamples Supplements

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-! ### Cusps and vertices -/

/-- Vertices that are glued lie at one cusp, also read backwards through the gluing. -/
theorem cuspAt_glue (f : T.Face) (a : Fin 4) (ha : a ≠ (T.side (f, false)).2) :
    T.cuspAt (T.side (f, true)).1 (T.perm f a) = T.cuspAt (T.side (f, false)).1 a :=
  (Quot.sound (a := ((T.side (f, false)).1, a)) ⟨f, rfl, ha, rfl⟩).symm

theorem card_cusp_examples :
    Fintype.card figureEight.Cusp = 1 ∧ Fintype.card orientedDouble.Cusp = 4 ∧
      Fintype.card unbalanced.Cusp = 2 :=
  ⟨by rw [Fintype.card_congr figureEightCuspEquiv]; rfl,
    by rw [Fintype.card_congr doubleCuspEquiv]; rfl,
    by rw [Fintype.card_congr unbalancedCuspEquiv]; rfl⟩

/-- A gluing does not identify the vertices opposite to its two sides: `twoTriangleCusp` has two
torus cusps, one of which has two triangles only. -/
theorem card_cusp_twoTriangleCusp : Fintype.card twoTriangleCusp.Cusp = 2 := by
  have e : twoTriangleCusp.Cusp ≃ Fin 2 :=
    quotEquiv (fun x => if x.1 ≠ 2 ∧ x.2 = 0 then 0 else 1)
      (by unfold GluedTetrahedra.VertexStep; decide +kernel) ![((0 : Fin 3), 0), ((0 : Fin 3), 1)]
      (fun x => (![![0, 0, 2, 2], ![1, 2, 1, 1], ![3, 1, 2, 2]] : Fin 3 → Fin 4 → ℕ) x.1 x.2)
      (by unfold GluedTetrahedra.VertexStep; decide +kernel) (by decide)
  rw [Fintype.card_congr e]
  rfl

/-- In the oriented double the cusps at the four vertices of a tetrahedron are different, and the
other tetrahedron has the same ones. -/
theorem cuspAt_orientedDouble (a b : Fin 4) :
    (orientedDouble.cuspAt false a = orientedDouble.cuspAt false b ↔ a = b) ∧
      orientedDouble.cuspAt true (Equiv.swap 0 1 a) = orientedDouble.cuspAt false a := by
  refine ⟨⟨fun h => congrArg doubleCuspEquiv h, fun h => h ▸ rfl⟩, doubleCuspEquiv.injective ?_⟩
  show doubleCusp (true, Equiv.swap 0 1 a) = a
  simp [doubleCusp]

theorem card_cuspVertex_examples :
    Fintype.card figureEight.CuspVertex = 4 ∧
      Fintype.card figureEight.CuspVertex = 2 * Fintype.card figureEight.Edge ∧
        Fintype.card orientedDouble.CuspVertex = 12 := by
  have h : Fintype.card figureEight.CuspVertex = 4 := by
    rw [Fintype.card_congr figureEightVertexEquiv]; rfl
  have he : Fintype.card figureEight.Edge = 2 := by
    classical
    have hu : (univ : Finset figureEight.Edge) =
        {figureEight.edge false ⟨{0, 1}, rfl⟩, figureEight.edge false ⟨{0, 2}, rfl⟩} := by
      ext e; rcases edge_cases e with rfl | rfl <;> simp
    rw [← Finset.card_univ, hu, Finset.card_pair]
    exact fun e => absurd ((edge_figureEight_eq_iff _ _ _ _).1 e) (by decide)
  exact ⟨h, by rw [h, he], by rw [Fintype.card_congr doubleVertexEquiv]; decide⟩

/-- The two ends of an edge are different vertices, and six corners meet at each. -/
theorem figureEight_vertices :
    (∀ x : figureEight.Corner,
      figureEight.vertexAt x ≠ figureEight.vertexAt ⟨(x.1.1, x.1.2.2, x.1.2.1), x.2.symm⟩) ∧
    (∀ v, Nat.card {x : figureEight.Corner // figureEight.vertexAt x = v} = 6) := by
  have hne : ∀ x : figureEight.Corner,
      vertexNumber x.1 ≠ vertexNumber (x.1.1, x.1.2.2, x.1.2.1) := by decide +kernel
  refine ⟨fun x h => hne x (congrArg figureEightVertexEquiv h), fun v => ?_⟩
  · rw [Nat.card_congr (Equiv.subtypeEquivRight (p := fun x : figureEight.Corner =>
        figureEight.vertexAt x = v) (q := fun x : figureEight.Corner =>
        vertexNumber x.1 = figureEightVertexEquiv v)
      fun x => figureEightVertexEquiv.injective.eq_iff.symm),
      Nat.card_eq_fintype_card]
    generalize figureEightVertexEquiv v = i
    revert i
    decide +kernel

/-- A vertex of the cusp triangulation of the oriented double lies on the cusp at the first entry
of its corner, not at the second. -/
theorem cusp_vertexAt_orientedDouble (a c : Fin 4) (h : a ≠ c) :
    CuspVertex.cusp orientedDouble (orientedDouble.vertexAt ⟨(false, a, c), h⟩) =
        orientedDouble.cuspAt false a ∧
      CuspVertex.cusp orientedDouble (orientedDouble.vertexAt ⟨(false, a, c), h⟩) ≠
        orientedDouble.cuspAt false c :=
  ⟨rfl, fun e => h ((cuspAt_orientedDouble a c).1.1 e)⟩

/-! ### Torus cusps -/

theorem isTorusCusped_figureEight : figureEight.IsTorusCusped :=
  ⟨⟨fun _ _ => trivial, by decide⟩, (forall_two_mul_card_iff figureEightVertexEquiv
    figureEightCuspEquiv (fun _ => 0) (by decide +kernel)).2 (by decide +kernel)⟩

theorem isTorusCusped_twistedDouble : twistedDouble.IsTorusCusped :=
  ⟨⟨fun _ _ => trivial, by decide⟩, (forall_two_mul_card_iff twistedDoubleVertexEquiv
    twistedDoubleCuspEquiv (fun _ => 0) (by decide +kernel)).2 (by decide +kernel)⟩

theorem not_isTorusCusped_orientedDouble :
    orientedDouble.IsOrientedIdeal ∧ ¬orientedDouble.IsTorusCusped := by
  refine ⟨⟨fun _ _ => trivial, by decide⟩, fun h => ?_⟩
  have := (forall_two_mul_card_iff doubleVertexEquiv doubleCuspEquiv (fun x => x.1.1)
    (by decide +kernel)).1 h.2 0
  revert this
  decide +kernel

/-- One Klein bottle: the gluing does not respect orientations. -/
theorem not_isTorusCusped_nonorientable : ¬nonorientable.IsTorusCusped :=
  fun h => absurd h.1.2 (by decide)

open scoped Classical in
/-- Its only defect is the orientation: it has half as many vertices as triangles. -/
theorem card_nonorientable (h : nonorientable.Cusp) :
    2 * #{v : nonorientable.CuspVertex | CuspVertex.cusp nonorientable v = h} =
      #{x : nonorientable.Tet × Fin 4 | nonorientable.cuspAt x.1 x.2 = h} :=
  (forall_two_mul_card_iff nonorientableVertexEquiv nonorientableCuspEquiv (fun _ => 0)
    (by decide +kernel)).2 (by decide +kernel) h

/-- The doubled tetrahedron reverses orientations. -/
theorem not_isTorusCusped_doubled : ¬doubled.IsTorusCusped := fun h =>
  absurd h.1.2 (by decide)

/-- Two cusps of Euler characteristics `2` and `-2`: the sums over all cusps agree, the cusps are
not tori. -/
theorem not_isTorusCusped_unbalanced :
    unbalanced.IsOrientedIdeal ∧
      2 * Fintype.card unbalanced.CuspVertex = Fintype.card (Fin 3 × Fin 4) ∧
        ¬unbalanced.IsTorusCusped := by
  refine ⟨⟨fun _ _ => trivial, by decide⟩,
    by rw [Fintype.card_congr unbalancedVertexEquiv]; rfl, fun h => ?_⟩
  have := (forall_two_mul_card_iff unbalancedVertexEquiv unbalancedCuspEquiv ![0, 0, 0, 0, 1, 1]
    (by decide +kernel)).1 h.2 0
  revert this
  decide +kernel

open scoped Classical in
/-- All cusps must be tori: of the two cusps of this oriented ideal gluing one has Euler
characteristic zero and the other is a sphere. -/
theorem not_isTorusCusped_torusAndSphere :
    torusAndSphere.IsOrientedIdeal ∧
      (∃ h : torusAndSphere.Cusp, 2 * #{v : torusAndSphere.CuspVertex |
          CuspVertex.cusp torusAndSphere v = h} =
        #{x : torusAndSphere.Tet × Fin 4 | torusAndSphere.cuspAt x.1 x.2 = h}) ∧
      ¬torusAndSphere.IsTorusCusped :=
  Supplements.not_isTorusCusped_torusAndSphere

open scoped Classical in
/-- A cusp of genus two is not a torus: its triangulation has fewer vertices than half its
triangles. -/
theorem not_isTorusCusped_genusTwoCusp :
    genusTwoCusp.IsOrientedIdeal ∧
      (∀ h : genusTwoCusp.Cusp, 2 * #{v : genusTwoCusp.CuspVertex |
          CuspVertex.cusp genusTwoCusp v = h} <
        #{x : genusTwoCusp.Tet × Fin 4 | genusTwoCusp.cuspAt x.1 x.2 = h}) ∧
      ¬genusTwoCusp.IsTorusCusped :=
  Supplements.not_isTorusCusped_genusTwoCusp

open scoped Classical in
/-- The vertices must be ideal: in the figure-eight gluing with its vertex kept, the gluings respect
the orientations and the link of the vertex is a torus. -/
theorem not_isTorusCusped_conedFigureEight :
    (∀ f, Perm.sign (conedFigureEight.perm f) = -1) ∧
      (∀ h : conedFigureEight.Cusp, 2 * #{v : conedFigureEight.CuspVertex |
          CuspVertex.cusp conedFigureEight v = h} =
        #{x : conedFigureEight.Tet × Fin 4 | conedFigureEight.cuspAt x.1 x.2 = h}) ∧
      ¬conedFigureEight.IsTorusCusped :=
  Supplements.not_isTorusCusped_conedFigureEight

open scoped Classical in
/-- Torus counts do not depend on the numbering. -/
theorem torusCounts_relabel_iff (e : Perm T.Tet) (σ : T.Tet → Perm (Fin 4)) :
    (∀ h : (T.relabel e σ).Cusp,
      2 * #{v : (T.relabel e σ).CuspVertex | CuspVertex.cusp (T.relabel e σ) v = h} =
        #{x : T.Tet × Fin 4 | (T.relabel e σ).cuspAt x.1 x.2 = h}) ↔
      ∀ h : T.Cusp, 2 * #{v : T.CuspVertex | CuspVertex.cusp T v = h} =
        #{x : T.Tet × Fin 4 | T.cuspAt x.1 x.2 = h} := by
  refine ((T.relabelCusp e σ).forall_congr fun {h} => ?_).symm
  have hv : #{v : T.CuspVertex | CuspVertex.cusp T v = h} =
      #{v : (T.relabel e σ).CuspVertex |
        CuspVertex.cusp (T.relabel e σ) v = T.relabelCusp e σ h} :=
    Finset.card_equiv (T.relabelCuspVertex e σ) fun v => by simp [cusp_relabelCuspVertex]
  have hx : #{x : T.Tet × Fin 4 | T.cuspAt x.1 x.2 = h} =
      #{x : T.Tet × Fin 4 | (T.relabel e σ).cuspAt x.1 x.2 = T.relabelCusp e σ h} :=
    Finset.card_equiv (T.relabelVertex e σ) fun x => by
      simp only [mem_filter, mem_univ, true_and]
      exact ((T.relabelCusp e σ).injective.eq_iff (a := T.cuspAt x.1 x.2) (b := h)).symm
  rw [hv, hx]

open scoped Classical in
/-- The source's notion, free of numberings: an ideal gluing has torus cusps after renumbering
the vertices of its tetrahedra exactly when the tetrahedra can be given orientations `ε` that
every gluing reverses and every cusp has Euler characteristic zero. -/
theorem exists_relabel_isTorusCusped_iff :
    (∃ σ : T.Tet → Perm (Fin 4), (T.relabel 1 σ).IsTorusCusped) ↔
      (∀ t a, T.ideal t a) ∧
        (∃ ε : T.Tet → ℤˣ, ∀ f,
          Perm.sign (T.perm f) = -(ε (T.side (f, false)).1 * ε (T.side (f, true)).1)) ∧
        ∀ h : T.Cusp, 2 * #{v : T.CuspVertex | CuspVertex.cusp T v = h} =
          #{x : T.Tet × Fin 4 | T.cuspAt x.1 x.2 = h} := by
  constructor
  · rintro ⟨σ, ⟨hi, hp⟩, hc⟩
    refine ⟨fun t a => ?_, ⟨fun t => Perm.sign (σ t), fun f => ?_⟩,
      (torusCounts_relabel_iff 1 σ).1 hc⟩
    · simpa [Equiv.Perm.one_apply, show (Equiv.symm (1 : Perm T.Tet)) = 1 from rfl] using hi t (σ t a)
    · have h := hp f
      change Perm.sign (σ _ * T.perm f * (σ _)⁻¹) = -1 at h
      rw [Perm.sign_mul, Perm.sign_mul, Perm.sign_inv] at h
      rcases Int.units_eq_one_or (Perm.sign (σ (T.side (f, false)).1)) with h₀ | h₀ <;>
        rcases Int.units_eq_one_or (Perm.sign (σ (T.side (f, true)).1)) with h₁ | h₁ <;>
          simp_all
  · rintro ⟨hi, ⟨ε, hε⟩, hc⟩
    refine ⟨fun t => if ε t = 1 then 1 else swap 0 1, ⟨fun t a => hi _ _, fun f => ?_⟩,
      (torusCounts_relabel_iff 1 _).2 hc⟩
    have hs : ∀ t, Perm.sign (if ε t = 1 then 1 else swap (0 : Fin 4) 1) = ε t := fun t => by
      rcases Int.units_eq_one_or (ε t) with h | h <;> simp [h]
    show Perm.sign ((if ε _ = 1 then 1 else swap (0 : Fin 4) 1) * T.perm f *
      (if ε _ = 1 then 1 else swap (0 : Fin 4) 1)⁻¹) = -1
    rw [Perm.sign_mul, Perm.sign_mul, Perm.sign_inv, hs, hs, hε]
    rcases Int.units_eq_one_or (ε (T.side (f, false)).1) with h₀ | h₀ <;>
      rcases Int.units_eq_one_or (ε (T.side (f, true)).1) with h₁ | h₁ <;> simp [h₀, h₁]

/-- The figure-eight triangulation with one tetrahedron numbered against the orientation fails as
it stands, and a renumbering restores its torus cusp. -/
theorem isTorusCusped_renumbered_figureEight :
    let T := figureEight.relabel 1 fun t => if t then swap 0 1 else 1
    ¬T.IsTorusCusped ∧ ∃ σ : T.Tet → Perm (Fin 4), (T.relabel 1 σ).IsTorusCusped := by
  refine ⟨fun h => absurd h.1.2 (by decide +kernel), exists_relabel_isTorusCusped_iff.2
    ⟨fun _ _ => trivial, ⟨fun t => if t then -1 else 1, by decide +kernel⟩,
      (torusCounts_relabel_iff _ _).2 isTorusCusped_figureEight.2⟩⟩

/-- With torus cusps an ideal triangulation has as many edges as tetrahedra. -/
theorem card_edge_of_isTorusCusped (hT : T.IsTorusCusped) :
    Fintype.card T.Edge = Fintype.card T.Tet :=
  hT.card_edge_eq_card_tet

/-- The rank of Neumann and Zagier: with torus cusps the edge equations span a lattice of rank
`N - r`, for `N` tetrahedra and `r` cusps. -/
theorem finrank_edgeEquations_of_isTorusCusped (hT : T.IsTorusCusped) (Q : T.Tet → Fin 3) :
    Module.finrank ℤ (Submodule.span ℤ (Set.range (T.edgeEquationRow Q))) + Fintype.card T.Cusp =
      Fintype.card T.Tet := by
  obtain ⟨B, hcard, hind, hspan⟩ := hT.exists_isBasicEdges Q
  have : Submodule.span ℤ (Set.range (T.edgeEquationRow Q)) =
      Submodule.span ℤ (Set.range fun e : {e // e ∈ B} => T.edgeEquationRow Q e.1) :=
    le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 hspan))
      (Submodule.span_mono (Set.range_subset_iff.2 fun e => ⟨e.1, rfl⟩))
  rw [this, finrank_span_eq_card hind, Fintype.card_coe]
  exact hcard

/-- With torus cusps the first homology of the boundary is `ℤ × ℤ` for each cusp. -/
theorem peripheralHomology_of_isTorusCusped (hT : T.IsTorusCusped) :
    Nonempty ((T.Cusp → ℤ × ℤ) ≃+ T.PeripheralHomology) := by
  obtain ⟨μ, lam, -, hb⟩ := hT.exists_isPeripheralBasis
  refine ⟨AddEquiv.ofBijective (AddMonoidHom.mk'
    (fun c : T.Cusp → ℤ × ℤ =>
      ∑ h, ((c h).1 • (μ h).homologyClass + (c h).2 • (lam h).homologyClass)) fun c c' => ?_) hb⟩
  simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, ← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  rw [add_zsmul, add_zsmul]
  abel

/-! ### Cycles and boundaries -/

/-- An anticlockwise arc around the corner `π 1` at `π 0`, for an even ordering `π`, leaves the
triangle through the side opposite to `π 3` and enters it through the side opposite to `π 2`. -/
theorem sideFlux_corner (π : Equiv.Perm (Fin 4)) (hπ : Equiv.Perm.sign π = 1) :
    let w : Bool → Fin 4 → Fin 4 → ℤ :=
      fun _ a c => if a = π 0 ∧ c = π 1 then 1 else 0
    figureEight.sideFlux w false (π 0) (π 3) = 1 ∧ figureEight.sideFlux w false (π 0) (π 2) = -1 ∧
      figureEight.sideFlux w false (π 0) (π 1) = 0 := by
  revert π
  unfold sideFlux
  decide +kernel

/-- The circles at the vertices are cycles. -/
theorem peripheralBoundaries_le (hT : T.IsOrientedIdeal) :
    T.peripheralBoundaries ≤ T.peripheralCycles := by
  rintro _ ⟨u, rfl⟩
  refine ⟨fun t a => ?_, sum_sideFlux _, fun f a ha => ?_, fun t a _ hn => absurd (hT.1 t a) hn⟩
  · refine Finset.sum_eq_zero fun π hπ => ?_
    simp only [mem_filter, mem_univ, true_and] at hπ
    exact absurd (π.injective (hπ.2.1.trans hπ.2.2.symm)) (by decide)
  obtain ⟨π, hπ, rfl, hb⟩ := exists_even_ordering a _ ha
  have h' : Perm.sign (T.perm f * π * Equiv.swap 2 3) = 1 := by
    rw [Perm.sign_mul, Perm.sign_mul, hπ, hT.2 f, Perm.sign_swap (by decide)]
    rfl
  have h0 : (T.perm f * π * Equiv.swap 2 3 : Perm (Fin 4)) 0 = T.perm f (π 0) := by
    simp [Perm.mul_apply, show (Equiv.swap (2 : Fin 4) 3) 0 = 0 by decide]
  have h1 : (T.perm f * π * Equiv.swap 2 3 : Perm (Fin 4)) 1 = (T.side (f, true)).2 := by
    simp [Perm.mul_apply, show (Equiv.swap (2 : Fin 4) 3) 1 = 1 by decide, hb, T.perm_apex]
  have step : ∀ c, c ≠ (T.side (f, false)).2 → π 0 ≠ c →
      T.vertexWeight u (T.side (f, false)).1 (π 0) c =
        T.vertexWeight u (T.side (f, true)).1 (T.perm f (π 0)) (T.perm f c) := by
    intro c hc hne
    rw [vertexWeight, vertexWeight, dif_pos hne, dif_pos ((T.perm f).injective.ne hne)]
    exact congrArg u (Quot.sound ⟨f, rfl, ha, hc, rfl⟩)
  show T.sideFlux _ _ _ _ = -T.sideFlux _ _ _ _
  rw [← h0, ← h1, ← hb, sideFlux_eq _ _ _ h', sideFlux_eq _ _ _ hπ, h0, neg_sub,
    step (π 2) (hb ▸ π.injective.ne (by decide)) (π.injective.ne (by decide)),
    step (π 3) (hb ▸ π.injective.ne (by decide)) (π.injective.ne (by decide))]
  simp [Perm.mul_apply]

/-- The orientation is needed: for the gluing with a Klein bottle as its cusp, the circle at a
vertex read from the numberings is not a cycle. -/
theorem not_peripheralBoundaries_le_nonorientable :
    ¬nonorientable.IsOrientedIdeal ∧
      ¬nonorientable.peripheralBoundaries ≤ nonorientable.peripheralCycles := by
  refine ⟨fun h => absurd h.2 (by decide), fun h => ?_⟩
  have hu := h ⟨fun v => if nonorientableVertexEquiv v = 0 then 1 else 0, rfl⟩
  have e : nonorientable.vertexWeight (fun v => if nonorientableVertexEquiv v = 0 then 1 else 0) =
      fun t a c => if a ≠ c ∧ nonorientableVertexNumber (t, a, c) = 0 then 1 else 0 := by
    funext t a c
    by_cases h : a = c
    · simp [vertexWeight, h]
    · simp only [vertexWeight, dif_pos h]
      rw [show nonorientableVertexEquiv (nonorientable.vertexAt ⟨(t, a, c), h⟩) =
        nonorientableVertexNumber (t, a, c) from rfl]
      simp [h]
  dsimp only at hu
  rw [e] at hu
  exact absurd hu.2.2.1 (by unfold sideFlux; decide +kernel)

/-- The meridian's flux is a cycle. -/
theorem meridian_mem_peripheralCycles :
    figureEight.sideFlux meridianWeight ∈ figureEight.peripheralCycles :=
  meridianFlux_mem.1

/-- With the cusp coned off there is no boundary, so no flux: the meridian's flux is no cycle of
the coned triangulation, and the only cycle is zero. -/
theorem mem_peripheralCycles_conedFigureEight (φ : Bool → Fin 4 → Fin 4 → ℤ) :
    φ ∈ conedFigureEight.peripheralCycles ↔ φ = 0 :=
  ⟨fun h => funext fun t => funext fun a => funext fun b => h.2.2.2 t a b not_false,
    fun h => h ▸ zero_mem _⟩

/-- Fluxes that fail one of the conditions on cycles. -/
theorem not_mem_peripheralCycles :
    (fun t a b => if (t, a, b) = (false, 0, 1) then (1 : ℤ) else 0) ∉
        figureEight.peripheralCycles ∧
      (fun t a b => if (t, a, b) = (false, 0, 1) then (1 : ℤ) else
        if (t, a, b) = (true, 1, 2) then -1 else 0) ∉ figureEight.peripheralCycles ∧
      (fun t a b => if (t, a, b) = (false, 0, 1) then (1 : ℤ) else
        if (t, a, b) = (false, 0, 2) then -1 else 0) ∉ figureEight.peripheralCycles ∧
      (fun t a b => if (t, a, b) = (false, 0, 1) ∨ (t, a, b) = (true, 1, 1) then (-1 : ℤ) else
        if (t, a, b) = (false, 0, 0) ∨ (t, a, b) = (true, 1, 2) then 1 else 0) ∉
          figureEight.peripheralCycles :=
  ⟨fun h => absurd (h.2.1 false 0) (by decide), fun h => absurd (h.2.1 false 0) (by decide),
    fun h => absurd (h.2.2.1 (1 : Fin 4) 0 (by decide)) (by decide),
    fun h => absurd (h.1 false 0) (by decide)⟩

/-- The meridian and the longitude are cycles, of periods `(1, 0)` and `(0, 1)`. -/
theorem periods_basis :
    figureEight.sideFlux meridianWeight ∈ figureEight.peripheralCycles ∧
      figureEight.sideFlux longitudeWeight ∈ figureEight.peripheralCycles ∧
        periods (figureEight.sideFlux meridianWeight) = (1, 0) ∧
          periods (figureEight.sideFlux longitudeWeight) = (0, 1) :=
  ⟨meridianFlux_mem.1, meridianFlux_mem.2, by decide +kernel, by decide +kernel⟩

/-- The circle at one vertex is a boundary, the meridian and the longitude are not. -/
theorem figureEight_boundaries :
    figureEight.sideFlux (fun t a c => if a ≠ c ∧ vertexNumber (t, a, c) = 0 then 1 else 0) ∈
        figureEight.peripheralBoundaries ∧
      figureEight.sideFlux meridianWeight ∉ figureEight.peripheralBoundaries ∧
      figureEight.sideFlux longitudeWeight ∉ figureEight.peripheralBoundaries := by
  refine ⟨⟨fun v => if figureEightVertexEquiv v = 0 then 1 else 0, ?_⟩, fun h => ?_, fun h => ?_⟩
  · refine congrArg figureEight.sideFlux (funext fun t => funext fun a => funext fun c => ?_)
    by_cases h : a = c
    · simp [vertexWeight, h]
    · simp only [vertexWeight, dif_pos h]
      rw [show figureEightVertexEquiv (figureEight.vertexAt ⟨(t, a, c), h⟩) =
        vertexNumber (t, a, c) from rfl]
      simp [h]
  · have := (mem_peripheralBoundaries_iff _ meridianFlux_mem.1).1 h
    rw [periods_basis.2.2.1] at this
    exact absurd this (by decide)
  · have := (mem_peripheralBoundaries_iff _ meridianFlux_mem.2).1 h
    rw [periods_basis.2.2.2] at this
    exact absurd this (by decide)

/-- A cycle on the figure-eight cusp is a boundary exactly when its crossings with two closed
transversals cancel. -/
theorem mem_peripheralBoundaries_figureEight (φ : Bool → Fin 4 → Fin 4 → ℤ)
    (hφ : φ ∈ figureEight.peripheralCycles) :
    φ ∈ figureEight.peripheralBoundaries ↔ periods φ = 0 :=
  mem_peripheralBoundaries_iff φ hφ

/-- A combination of vertex circles has no flux exactly when its coefficients agree along each
cusp. -/
theorem sideFlux_vertexWeight_eq_zero_iff (u : T.CuspVertex → ℤ) :
    T.sideFlux (T.vertexWeight u) = 0 ↔
      ∀ v w, CuspVertex.cusp T v = CuspVertex.cusp T w → u v = u w := by
  constructor
  · intro h v w hvw
    refine rel_of_forall_side (h := CuspVertex.cusp T w) (fun v => u v.1) (fun t π hπ _ => ?_)
      ⟨v, hvw⟩ ⟨w, rfl⟩
    have h' : T.sideFlux (T.vertexWeight u) t (π 0) (π 1) = 0 := by rw [h]; rfl
    rw [sideFlux_eq _ t π hπ, vertexWeight, dif_pos (π.injective.ne (by decide : (0 : Fin 4) ≠ 2)),
      vertexWeight, dif_pos (π.injective.ne (by decide : (0 : Fin 4) ≠ 3))] at h'
    exact sub_eq_zero.1 h'
  · intro h
    funext t a b
    refine sum_eq_zero fun π hπ => ?_
    obtain ⟨-, -, rfl, -⟩ := mem_filter.1 hπ
    rw [vertexWeight, dif_pos (π.injective.ne (by decide : (0 : Fin 4) ≠ 2)), vertexWeight,
      dif_pos (π.injective.ne (by decide : (0 : Fin 4) ≠ 3))]
    exact sub_eq_zero.2 (h _ _ rfl)

/-- The boundaries have rank `V - r`, for `V` vertices on `r` cusps. -/
theorem finrank_peripheralBoundaries :
    Module.finrank ℤ T.peripheralBoundaries + Fintype.card T.Cusp =
      Fintype.card T.CuspVertex := by
  let f : (T.CuspVertex → ℤ) →+ T.peripheralBoundaries := AddMonoidHom.mk'
    (fun u => ⟨T.sideFlux (T.vertexWeight u), u, rfl⟩) fun u v => Subtype.ext <| by
      funext t a b
      simp only [AddSubgroup.coe_add, sideFlux, vertexWeight, Pi.add_apply, ← sum_add_distrib]
      exact sum_congr rfl fun π _ => by split_ifs <;> ring
  have hf : Function.Surjective f.toIntLinearMap := by
    rintro ⟨_, u, rfl⟩
    exact ⟨u, rfl⟩
  have hker : ∀ u, u ∈ LinearMap.ker f.toIntLinearMap ↔
      ∀ v w, CuspVertex.cusp T v = CuspVertex.cusp T w → u v = u w := fun u =>
    Subtype.ext_iff.trans (sideFlux_vertexWeight_eq_zero_iff u)
  have hs : Function.Surjective (CuspVertex.cusp T) := by
    rintro ⟨t, a⟩
    exact ⟨T.vertexAt ⟨(t, a, a + 1), (by decide : ∀ a : Fin 4, a ≠ a + 1) a⟩, rfl⟩
  have e : LinearMap.ker f.toIntLinearMap ≃ₗ[ℤ] (T.Cusp → ℤ) :=
    { toFun := fun u h => u.1 (Function.surjInv hs h)
      invFun := fun c => ⟨fun v => c (CuspVertex.cusp T v), (hker _).2 fun v w h => by rw [h]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun u => Subtype.ext (funext fun v =>
        (hker u.1).1 u.2 _ _ (Function.surjInv_eq hs _))
      right_inv := fun c => funext fun h => congrArg c (Function.surjInv_eq hs h) }
  have := (LinearMap.ker f.toIntLinearMap).finrank_quotient_add_finrank
  rwa [(f.toIntLinearMap.quotKerEquivOfSurjective hf).finrank_eq, e.finrank_eq, Module.finrank_pi,
    Module.finrank_pi] at this

/-- The periods of a cycle, as a homomorphism. -/
def periodsHom : figureEight.peripheralCycles →+ ℤ × ℤ where
  toFun φ := periods φ.1
  map_zero' := by simp [periods]
  map_add' φ ψ := by simp [periods]; constructor <;> ring

/-- The homology of the figure-eight cusp is `ℤ × ℤ`. -/
theorem peripheralHomology_figureEight : Nonempty (figureEight.PeripheralHomology ≃+ ℤ × ℤ) := by
  have hker : figureEight.peripheralBoundaries.addSubgroupOf figureEight.peripheralCycles =
      periodsHom.ker := by
    ext φ
    exact (mem_peripheralBoundaries_iff φ.1 φ.2)
  have hsurj : Function.Surjective periodsHom := fun p => by
    refine ⟨p.1 • ⟨_, periods_basis.1⟩ + p.2 • ⟨_, periods_basis.2.1⟩, ?_⟩
    rw [map_add, map_zsmul, map_zsmul]
    show p.1 • periods (figureEight.sideFlux meridianWeight) +
      p.2 • periods (figureEight.sideFlux longitudeWeight) = p
    simp [periods_basis.2.2.1, periods_basis.2.2.2]
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective periodsHom hsurj)⟩

/-- The cusps of the oriented double are spheres, so their first homology is trivial. -/
theorem subsingleton_peripheralHomology_orientedDouble :
    Subsingleton orientedDouble.PeripheralHomology := by
  suffices H : ∀ x : orientedDouble.PeripheralHomology, x = 0 from
    ⟨fun x y => (H x).trans (H y).symm⟩
  intro x
  obtain ⟨⟨φ, h₁, h₂, h₃, -⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 ?_)
  let g : Fin 4 → Fin 4 → ℤ :=
    ![![0, 0, -φ false 0 3, φ false 0 2], ![0, 0, φ false 1 3, -φ false 1 2],
      ![-φ false 2 1, φ false 2 0, 0, 0], ![φ false 3 1, -φ false 3 0, 0, 0]]
  refine ⟨fun v => g (doubleVertexEquiv v).1.1 (doubleVertexEquiv v).1.2,
    funext fun t => funext fun a => funext fun b => ?_⟩
  -- the other two vertices, in even order
  let C : Fin 4 → Fin 4 → Fin 4 :=
    ![![0, 2, 3, 1], ![3, 0, 0, 2], ![1, 3, 0, 0], ![2, 0, 1, 0]]
  let D : Fin 4 → Fin 4 → Fin 4 :=
    ![![0, 3, 1, 2], ![2, 0, 3, 0], ![3, 0, 0, 1], ![1, 2, 0, 0]]
  rcases eq_or_ne a b with rfl | hab
  · show orientedDouble.sideFlux _ t a a = φ t a a
    rw [h₁, sideFlux, Finset.filter_false_of_mem, Finset.sum_empty]
    rintro π - ⟨-, h0, h1⟩
    exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  have hπ : ∃ π : Equiv.Perm (Fin 4), ({ρ : Equiv.Perm (Fin 4) |
      Equiv.Perm.sign ρ = 1 ∧ ρ 0 = a ∧ ρ 1 = b} : Finset _) = {π} ∧
        π 2 = C a b ∧ π 3 = D a b ∧ a ≠ C a b ∧ a ≠ D a b := by
    revert a b
    decide +kernel
  obtain ⟨π, hπ, hc, hd, hne⟩ := hπ
  show orientedDouble.sideFlux _ t a b = φ t a b
  rw [sideFlux, hπ, Finset.sum_singleton, hc, hd]
  simp only [vertexWeight, dif_pos hne.1, dif_pos hne.2]
  show g (doubleCusp (t, a)) (doubleCusp (t, C a b)) -
    g (doubleCusp (t, a)) (doubleCusp (t, D a b)) = φ t a b
  have hs₀ : ∀ a, φ false a 0 + φ false a 1 + φ false a 2 + φ false a 3 = 0 := fun a =>
    (Fin.sum_univ_four _).symm.trans (h₂ false a)
  have hg : ∀ a b, a ≠ b → φ true (Equiv.swap 0 1 a) (Equiv.swap 0 1 b) = -φ false a b :=
    fun a b h => by
      have hf : ∀ f : Fin 4, orientedDouble.side (f, true) = (true, Equiv.swap 0 1 f) ∧
          orientedDouble.side (f, false) = (false, f) ∧ orientedDouble.perm f = Equiv.swap 0 1 := by
        decide +kernel
      obtain ⟨h₄, h₅, h₆⟩ := hf b
      have := h₃ b a (by rw [h₅]; exact h)
      rwa [h₄, h₅, h₆] at this
  have key : ∀ a b, a ≠ b → g a (C a b) - g a (D a b) = φ false a b := by
    intro a b h
    fin_cases a <;> fin_cases b <;> try contradiction
    all_goals
      have := hs₀ 0; have := hs₀ 1; have := hs₀ 2; have := hs₀ 3
      have := h₁ false 0; have := h₁ false 1; have := h₁ false 2; have := h₁ false 3
      simp only [g, C, D, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
  cases t
  · exact key a b hab
  · have hCD : ∀ a b, a ≠ b → C (Equiv.swap 0 1 a) (Equiv.swap 0 1 b) = Equiv.swap 0 1 (D a b) ∧
        D (Equiv.swap 0 1 a) (Equiv.swap 0 1 b) = Equiv.swap 0 1 (C a b) := by decide +kernel
    have hσ := (Equiv.swap (0 : Fin 4) 1).injective.ne hab
    have h := hg _ _ hσ
    have k := key _ _ hσ
    rw [(hCD a b hab).1, (hCD a b hab).2] at k
    simp only [Equiv.swap_apply_self] at h
    show g (Equiv.swap 0 1 a) (Equiv.swap 0 1 (C a b)) -
      g (Equiv.swap 0 1 a) (Equiv.swap 0 1 (D a b)) = φ true a b
    omega

end TuraevViro.GluedTetrahedra.CuspTriangulationSanity

end
