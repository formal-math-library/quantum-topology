/-
The link of an H-triangulation in the second derived complex.
-/
import Canon.SpineCalculus.HMoves.Proofs.Derived.Complex
import Canon.Lemmas.SpineCalculus.Derived.LinkCurves

/-!
# The link as a subcomplex of the second derived complex

Each edge of the link of an H-triangulation becomes four edges of the second derived complex.
They cover the link, and there are two of them at each vertex of the complex on the link.  So an
H-triangulation gives a simplicial complex with a map onto the manifold, linear on each simplex
into an old tetrahedron, in which the link is a union of edges.

These are auxiliary results for the connectivity of H-triangulations by moves.

## Main results

* `SpineCalculus.exists_derivedLink`: the edges of the link.
* `SpineCalculus.exists_triangulatedPair`: the simplicial pair of an H-triangulation.
-/

noncomputable section

open Set TuraevViro QuantumHyperbolic TetrahedralGluing Canon.BarycentricChamber
open scoped unitInterval

namespace SpineCalculus

/-- The point a quarter of the way along the interval. -/
def quarterPoint : I := ⟨1 / 4, by norm_num, by norm_num⟩

/-- The middle of the interval. -/
def halfPoint : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The sorted coordinates are positive up to a centre of positive weight. -/
theorem ofCentred_pos {y : Fin 4 → ℝ} (hy : ∀ j, 0 ≤ y j) {m k : Fin 4} (hm : 0 < y m)
    (hk : k ≤ m) : 0 < ofCentred y k := by
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 2
  have h3 := hy 3
  fin_cases m <;> fin_cases k <;> simp [ofCentred] at hm hk ⊢ <;> linarith

/-- A flag whose first labels stay among the first two begins with them. -/
theorem first_two_cases : ∀ (ρ : Equiv.Perm (Fin 4)) (i : Fin 4), (∀ j ≤ i, ρ j ≤ 1) →
    i = 0 ∧ (ρ 0 = 0 ∨ ρ 0 = 1) ∨ i = 1 ∧ (ρ 0 = 0 ∧ ρ 1 = 1 ∨ ρ 0 = 1 ∧ ρ 1 = 0) := by
  decide +kernel

/-- An order of four labels with two given first ones. -/
theorem exists_perm_first : ∀ a b : Fin 4, a ≠ b → ∃ π : Equiv.Perm (Fin 4), π 0 = a ∧ π 1 = b := by
  decide +kernel

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (hI : ∀ t a, ¬ T.ideal t a)

/-- The first vertex of a flag at the first two labels: the start of the curve along the edge or
its middle. -/
theorem derivedPoint_zero (x : FlagTwo T.Tet) :
    (x.2 0 = 0 → derivedPoint hI ⟨x, stdSimplex.vertex 0⟩ =
        edgePath T hI x.1.1 (x.1.2 0) (x.1.2 1) 0) ∧
      (x.2 0 = 1 → derivedPoint hI ⟨x, stdSimplex.vertex 0⟩ =
        edgePath T hI x.1.1 (x.1.2 0) (x.1.2 1) halfPoint) := by
  obtain ⟨⟨t, π⟩, ρ⟩ := x
  dsimp only
  constructor <;> intro h <;>
  · refine congrArg (point T hI t) (Subtype.ext (funext fun v => ?_))
    obtain ⟨k, rfl⟩ := π.surjective v
    show ofCentred (fun u => ofCentred (Pi.single 0 1) (ρ.symm u)) (π.symm (π k)) = _
    have hw : ∀ u, ofCentred (Pi.single 0 1) (ρ.symm u) = if u = ρ 0 then (1 : ℝ) else 0 := by
      intro u
      obtain ⟨l, rfl⟩ := ρ.surjective u
      rw [Equiv.symm_apply_apply]
      fin_cases l <;> simp [ofCentred]
    simp only [hw, h, Equiv.symm_apply_apply]
    fin_cases k <;> simp [ofCentred, halfPoint, π.injective.eq_iff] <;> norm_num

/-- The second vertex of a flag at the first two labels: the quarter of the curve along the
edge. -/
theorem derivedPoint_one (x : FlagTwo T.Tet)
    (h : x.2 0 = 0 ∧ x.2 1 = 1 ∨ x.2 0 = 1 ∧ x.2 1 = 0) :
    derivedPoint hI ⟨x, stdSimplex.vertex 1⟩ =
      edgePath T hI x.1.1 (x.1.2 0) (x.1.2 1) quarterPoint := by
  obtain ⟨⟨t, π⟩, ρ⟩ := x
  dsimp only at h ⊢
  refine congrArg (point T hI t) (Subtype.ext (funext fun v => ?_))
  obtain ⟨k, rfl⟩ := π.surjective v
  show ofCentred (fun u => ofCentred (Pi.single 1 1) (ρ.symm u)) (π.symm (π k)) = _
  have hw : ∀ u, ofCentred (Pi.single 1 1) (ρ.symm u) =
      if u = ρ 0 ∨ u = ρ 1 then (1 / 2 : ℝ) else 0 := by
    intro u
    obtain ⟨l, rfl⟩ := ρ.surjective u
    rw [Equiv.symm_apply_apply]
    fin_cases l <;> simp [ofCentred]
  simp only [hw, Equiv.symm_apply_apply]
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp only [h0, h1] <;>
    fin_cases k <;> simp [ofCentred, quarterPoint, π.injective.eq_iff] <;> norm_num

/-- A vertex of a flag that is inside the curve along some edge is its middle or a quarter. -/
theorem exists_flag_of_derivedPoint_eq {x : FlagTwo T.Tet} {i : Fin 4} {t : T.Tet} {a b : Fin 4}
    (hab : a ≠ b) {r : I} (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    (h : derivedPoint hI ⟨x, stdSimplex.vertex i⟩ = edgePath T hI t a b r) :
    T.edge t ⟨{a, b}, Finset.card_pair hab⟩ =
        T.edge x.1.1 ⟨{x.1.2 0, x.1.2 1}, Finset.card_pair (x.1.2.injective.ne (by decide))⟩ ∧
      (derivedPoint hI ⟨x, stdSimplex.vertex i⟩ =
          edgePath T hI x.1.1 (x.1.2 0) (x.1.2 1) halfPoint ∨
        derivedPoint hI ⟨x, stdSimplex.vertex i⟩ =
          edgePath T hI x.1.1 (x.1.2 0) (x.1.2 1) quarterPoint) := by
  classical
  have hw0 : ∀ u, 0 ≤ ofCentred (Pi.single i 1) (x.2.symm u) := fun u =>
    (isSorted_iff.1 (isSorted_ofCentred (single_mem_stdSimplex ℝ i))).1.1 _
  have hall : ∀ j ≤ i, x.2 j ≤ 1 := by
    intro j hj
    by_contra hlt
    have hpos : 0 < ofCentred (Pi.single i 1) (x.2.symm (x.2 j)) := by
      rw [Equiv.symm_apply_apply]
      exact ofCentred_pos (fun u => by by_cases e : u = i <;> simp [e]) (m := i) (by simp) hj
    have hp : ∀ k, k ≤ (2 : Fin 4) →
        ((flagPoint (flagPoint (⟨x, stdSimplex.vertex i⟩ :
          Σ _ : FlagTwo T.Tet, stdSimplex ℝ (Fin 4)))).2 : Fin 4 → ℝ) (x.1.2 k) ≠ 0 := by
      intro k hk
      show ofCentred (fun u => ofCentred (Pi.single i 1) (x.2.symm u))
        (x.1.2.symm (x.1.2 k)) ≠ 0
      rw [Equiv.symm_apply_apply]
      exact (ofCentred_pos hw0 hpos (by omega)).ne'
    have hk := insideEdge_eq_of_eq (p := ⟨t, segmentPoint hI t a b r⟩)
      (q := ⟨x.1.1, ⟨((flagPoint (flagPoint (⟨x, stdSimplex.vertex i⟩ :
          Σ _ : FlagTwo T.Tet, stdSimplex ℝ (Fin 4)))).2 : Fin 4 → ℝ),
        (flagPoint (flagPoint (⟨x, stdSimplex.vertex i⟩ :
          Σ _ : FlagTwo T.Tet, stdSimplex ℝ (Fin 4)))).2.2,
        fun c hc => absurd hc (hI _ c)⟩⟩) h.symm
    rw [insideEdge_segmentPoint hI t hab, if_neg (not_or.2 ⟨hr0, hr1⟩), insideEdge, dif_neg] at hk
    · simp at hk
    · intro hc2
      have hsub : ({x.1.2 0, x.1.2 1, x.1.2 2} : Finset (Fin 4)) ⊆ Finset.univ.filter fun c =>
          ((flagPoint (flagPoint (⟨x, stdSimplex.vertex i⟩ :
            Σ _ : FlagTwo T.Tet, stdSimplex ℝ (Fin 4)))).2 : Fin 4 → ℝ) c ≠ 0 := by
        intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rcases hc with rfl | rfl | rfl <;> exact hp _ (by decide)
      have := Finset.card_le_card hsub
      rw [hc2, Finset.card_insert_of_notMem (by simp [x.1.2.injective.eq_iff]),
        Finset.card_pair (x.1.2.injective.ne (by decide))] at this
      omega
  rcases first_two_cases x.2 i hall with ⟨rfl, h0 | h1⟩ | ⟨rfl, hx⟩
  · exfalso
    rw [(derivedPoint_zero hI x).1 h0] at h
    exact (edge_eq_of_edgePath_eq hI hab (x.1.2.injective.ne (by decide)) hr0 hr1 h.symm).2.1 rfl
  · have hh := (derivedPoint_zero hI x).2 h1
    rw [hh] at h
    exact ⟨(edge_eq_of_edgePath_eq hI hab (x.1.2.injective.ne (by decide)) hr0 hr1 h.symm).1,
      Or.inl hh⟩
  · have hh := derivedPoint_one hI x hx
    rw [hh] at h
    exact ⟨(edge_eq_of_edgePath_eq hI hab (x.1.2.injective.ne (by decide)) hr0 hr1 h.symm).1,
      Or.inr hh⟩

variable [DecidableEq (derivedGluing T).Vertices]

variable (T) in
/-- The point of a vertex of a flag of flags in the second derived complex. -/
def flagVertex (x : FlagTwo T.Tet) (i : Fin 4) : (derivedGluing T).Vertices → ℝ :=
  SpineModels.corner ((derivedGluing T).cornerVertex (x, i))

/-- The weights of the unit weight at a vertex of a flag are its point. -/
theorem vertexWeights_vertex (x : FlagTwo T.Tet) (i : Fin 4) :
    (subdivision (pairedGluing T)).vertexWeights ⟨x, stdSimplex.vertex i⟩ = flagVertex T x i := by
  funext v
  rw [vertexWeights, Finset.sum_eq_single i
    (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
  simp [flagVertex, SpineModels.corner, Pi.single_apply, eq_comm]

variable {L : Set M} (H : HTriangulation M L) [DecidableEq (derivedGluing H.tri).Vertices]
  [Fintype (derivedGluing H.tri).Vertices]

open Classical in
/-- The link of an H-triangulation is a union of edges of the second derived complex, two at each
of its vertices on the link, when that complex is mapped with the derived points for values. -/
theorem exists_derivedLink {f : ((derivedGluing H.tri).Vertices → ℝ) → M}
    (hfb : InjOn f (derivedComplex H.tri).space)
    (hf : ∀ p, f ((subdivision (pairedGluing H.tri)).vertexWeights p) =
      derivedPoint H.quasiRegular.1 p) :
    ∃ P : Finset (Finset ((derivedGluing H.tri).Vertices → ℝ)),
      (∀ e ∈ P, e ∈ (derivedComplex H.tri).faces ∧ e.card = 2) ∧
      (∀ v, {v} ∈ (derivedComplex H.tri).faces → f v ∈ L → (P.filter (v ∈ ·)).card = 2) ∧
      f '' (⋃ e ∈ P, convexHull ℝ (e : Set ((derivedGluing H.tri).Vertices → ℝ))) = L := by
  have hI := H.quasiRegular.1
  have hL : ∀ g, (subdivision (pairedGluing H.tri)).vertexMap g = 1 := fun _ => rfl
  have hfv : ∀ x i,
      f (flagVertex H.tri x i) = derivedPoint H.quasiRegular.1 ⟨x, stdSimplex.vertex i⟩ :=
    fun x i => by rw [← vertexWeights_vertex, hf]
  have hinj : ∀ x i y j, f (flagVertex H.tri x i) = f (flagVertex H.tri y j) →
      flagVertex H.tri x i = flagVertex H.tri y j := fun x i y j h =>
    hfb (by
      rw [derivedComplex, ← range_vertexWeights _ hL, ← vertexWeights_vertex]
      exact mem_range_self _) (by
      rw [derivedComplex, ← range_vertexWeights _ hL, ← vertexWeights_vertex]
      exact mem_range_self _) h
  let curve : FlagTwo H.tri.Tet → I → M := fun x r =>
    edgePath H.tri H.quasiRegular.1 x.1.1 (x.1.2 0) (x.1.2 1) r
  let good : FlagTwo H.tri.Tet → Prop := fun x =>
    IsLinkCurve H (curve x) ∧ (x.2 0 = 0 ∧ x.2 1 = 1 ∨ x.2 0 = 1 ∧ x.2 1 = 0)
  let start : FlagTwo H.tri.Tet → I := fun x => if x.2 0 = 0 then 0 else halfPoint
  let piece : FlagTwo H.tri.Tet → Finset ((derivedGluing H.tri).Vertices → ℝ) := fun x =>
    {flagVertex H.tri x 0, flagVertex H.tri x 1}
  have hqh : quarterPoint ≠ halfPoint := fun e => by
    simpa [quarterPoint, halfPoint] using congrArg Subtype.val e
  have hq0 : quarterPoint ≠ 0 := fun e => by simpa [quarterPoint] using congrArg Subtype.val e
  have hq1 : quarterPoint ≠ 1 := fun e => by
    have := congrArg Subtype.val e
    norm_num [quarterPoint] at this
  have hh0 : halfPoint ≠ 0 := fun e => by simpa [halfPoint] using congrArg Subtype.val e
  have hh1 : halfPoint ≠ 1 := fun e => by
    have := congrArg Subtype.val e
    norm_num [halfPoint] at this
  have hsymm_half : unitInterval.symm halfPoint = halfPoint :=
    Subtype.ext (by norm_num [unitInterval.coe_symm_eq, halfPoint])
  have hsymm_quarter : unitInterval.symm quarterPoint ≠ quarterPoint := fun e => by
    have := congrArg Subtype.val e
    norm_num [unitInterval.coe_symm_eq, quarterPoint] at this
  have hsymm_half' : unitInterval.symm halfPoint ≠ quarterPoint := hsymm_half.symm ▸ hqh.symm
  have hval : ∀ x, good x → f (flagVertex H.tri x 0) = curve x (start x) ∧
      f (flagVertex H.tri x 1) = curve x quarterPoint := by
    intro x hx
    refine ⟨?_, (hfv x 1).trans (derivedPoint_one _ x hx.2)⟩
    rw [hfv]
    rcases hx.2 with ⟨h0, -⟩ | ⟨h0, -⟩
    · simp only [start, h0, if_pos]
      exact (derivedPoint_zero _ x).1 h0
    · simp only [start, h0, show (1 : Fin 4) ≠ 0 from by decide, if_false]
      exact (derivedPoint_zero _ x).2 h0
  have hstart : ∀ x, start x = 0 ∨ start x = halfPoint := fun x => by
    by_cases h : x.2 0 = 0 <;> simp [start, h]
  have hexists : ∀ γ, IsLinkCurve H γ → ∀ r, r = 0 ∨ r = halfPoint →
      ∃ x, good x ∧ curve x = γ ∧ start x = r := by
    rintro γ hγ r hr
    obtain ⟨t, ⟨s, hs2⟩, -, a, b, hs, rfl⟩ := id hγ
    dsimp only at hs
    subst hs
    obtain ⟨π, rfl, rfl⟩ := exists_perm_first a b fun e => by simp [e] at hs2
    rcases hr with rfl | rfl
    · exact ⟨((t, π), 1), ⟨hγ, by simp⟩, rfl, by simp [start]⟩
    · exact ⟨((t, π), Equiv.swap 0 1), ⟨hγ, by simp⟩, rfl, by simp [start]⟩
  have hmem : ∀ x, good x → ∀ y j, flagVertex H.tri y j ∈ piece x ↔
      f (flagVertex H.tri y j) = curve x (start x) ∨
        f (flagVertex H.tri y j) = curve x quarterPoint := by
    intro x hx y j
    simp only [piece, Finset.mem_insert, Finset.mem_singleton]
    refine or_congr ⟨fun h => h ▸ (hval x hx).1, fun h => ?_⟩
      ⟨fun h => h ▸ (hval x hx).2, fun h => ?_⟩
    · exact hinj _ _ _ _ (h.trans (hval x hx).1.symm)
    · exact hinj _ _ _ _ (h.trans (hval x hx).2.symm)
  have huniq : ∀ x y, good x → good y → curve x = curve y → start x = start y →
      piece x = piece y := by
    intro x y hx hy hc hs
    ext v
    constructor <;> intro hv <;>
    · have hv' := hv
      simp only [piece, Finset.mem_insert, Finset.mem_singleton] at hv'
      rcases hv' with rfl | rfl
      all_goals
        first
          | exact (hmem y hy _ _).2 (by rw [← hc, ← hs]; exact (hmem x hx _ _).1 hv)
          | exact (hmem x hx _ _).2 (by rw [hc, hs]; exact (hmem y hy _ _).1 hv)
  have hne : ∀ x, good x → flagVertex H.tri x 0 ≠ flagVertex H.tri x 1 := by
    intro x hx e
    have := hx.1.injective ((hval x hx).1.symm.trans ((congrArg f e).trans (hval x hx).2))
    rcases hstart x with h | h <;> rw [h] at this
    exacts [hq0 this.symm, hqh this.symm]
  refine ⟨(Finset.univ.filter good).image piece, fun e he => ?_, fun v hv hvL => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
    have hx' := (Finset.mem_filter.1 hx).2
    refine ⟨?_, Finset.card_pair (hne x hx')⟩
    show piece x ∈ (derivedComplex H.tri).faces
    rw [show piece x = ({(derivedGluing H.tri).cornerVertex (x, 0),
      (derivedGluing H.tri).cornerVertex (x, 1)} :
        Finset (derivedGluing H.tri).Vertices).image SpineModels.corner by
      simp [piece, flagVertex]]
    refine SpineModels.image_corner_mem_faces_iff.2 ⟨Finset.insert_nonempty _ _, x, ?_⟩
    simp [facet, Finset.insert_subset_iff]
  · obtain ⟨y, j, rfl⟩ : ∃ y j, v = flagVertex H.tri y j := by
      obtain ⟨a, ⟨hne', y, hy⟩, ha⟩ := SpineModels.mem_faces_realise_iff.1 hv
      obtain ⟨w, hw⟩ := hne'
      have hwv : SpineModels.corner w = v :=
        Finset.mem_singleton.1 (ha ▸ Finset.mem_image_of_mem _ hw)
      have hw' := hy hw
      rw [facet] at hw'
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hw'
      obtain ⟨j, rfl⟩ := hw'
      exact ⟨y, j, hwv.symm⟩
    -- the pieces at the vertex are the two given ones
    suffices key : ∃ x₁ x₂, good x₁ ∧ good x₂ ∧ piece x₁ ≠ piece x₂ ∧
        flagVertex H.tri y j ∈ piece x₁ ∧ flagVertex H.tri y j ∈ piece x₂ ∧
        ∀ x, good x → flagVertex H.tri y j ∈ piece x → piece x = piece x₁ ∨ piece x = piece x₂ by
      obtain ⟨x₁, x₂, h1, h2, h12, hm1, hm2, hall⟩ := key
      refine Finset.card_eq_two.2 ⟨piece x₁, piece x₂, h12, ?_⟩
      ext e
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hxe⟩
        exact hall x hx hxe
      · rintro (rfl | rfl)
        exacts [⟨⟨x₁, h1, rfl⟩, hm1⟩, ⟨⟨x₂, h2, rfl⟩, hm2⟩]
    obtain ⟨γ, hγ, r, hr⟩ := exists_isLinkCurve_of_mem H hvL
    by_cases hend : r = 0 ∨ r = 1
    · obtain ⟨γ₀, hγ₀, h0⟩ : ∃ γ₀, IsLinkCurve H γ₀ ∧ γ₀ 0 = f (flagVertex H.tri y j) := by
        rcases hend with rfl | rfl
        · exact ⟨γ, hγ, hr⟩
        · exact ⟨_, hγ.symm, by rw [Function.comp_apply, unitInterval.symm_zero]; exact hr⟩
      obtain ⟨t, ⟨s, hs2⟩, -, a, b, hs, rfl⟩ := id hγ₀
      have hcorner : f (flagVertex H.tri y j) = corner H.tri H.quasiRegular.1 t a :=
        h0.symm.trans (edgePath H.tri H.quasiRegular.1 t a b).source
      obtain ⟨γ₁, γ₂, hne12, hset⟩ := Set.ncard_eq_two.1 (IsLinkCurve.ncard_start (H := H) t a)
      have hγ₁ : IsLinkCurve H γ₁ ∧ γ₁ 0 = corner H.tri H.quasiRegular.1 t a :=
        hset.symm.subset (by simp)
      have hγ₂ : IsLinkCurve H γ₂ ∧ γ₂ 0 = corner H.tri H.quasiRegular.1 t a :=
        hset.symm.subset (by simp)
      obtain ⟨x₁, hx₁, hc₁, hs₁⟩ := hexists γ₁ hγ₁.1 0 (Or.inl rfl)
      obtain ⟨x₂, hx₂, hc₂, hs₂⟩ := hexists γ₂ hγ₂.1 0 (Or.inl rfl)
      refine ⟨x₁, x₂, hx₁, hx₂, fun e => ?_, (hmem x₁ hx₁ y j).2 (Or.inl ?_),
        (hmem x₂ hx₂ y j).2 (Or.inl ?_), fun x hx hxv => ?_⟩
      · have hv2 : flagVertex H.tri x₂ 1 ∈ piece x₁ := e ▸ by simp [piece]
        rcases (hmem x₁ hx₁ x₂ 1).1 hv2 with h | h <;> rw [(hval x₂ hx₂).2, hc₁, hc₂] at h
        · rw [hs₁, hγ₁.2, ← hγ₂.2] at h
          exact hq0 (hγ₂.1.injective h)
        · rcases hγ₁.1.eq_or_eq_symm hγ₂.1 hq0 hq1 h.symm with rfl | rfl
          · exact hne12 rfl
          · exact hsymm_quarter (hγ₁.1.injective h)
      · rw [hc₁, hs₁, hγ₁.2, hcorner]
      · rw [hc₂, hs₂, hγ₂.2, hcorner]
      · rcases (hmem x hx y j).1 hxv with h | h
        · rcases hstart x with hs0 | hs0
          · rw [hs0] at h
            rcases hset.subset (show curve x ∈ _ from ⟨hx.1, h.symm.trans hcorner⟩) with hc | hc
            · exact Or.inl (huniq x x₁ hx hx₁ (hc.trans hc₁.symm) (hs0.trans hs₁.symm))
            · exact Or.inr (huniq x x₂ hx hx₂ (hc.trans hc₂.symm) (hs0.trans hs₂.symm))
          · rw [hs0] at h
            rcases hx.1.eq_zero_or_one (h.symm.trans hcorner) with e | e
            exacts [absurd e hh0, absurd e hh1]
        · rcases hx.1.eq_zero_or_one (h.symm.trans hcorner) with e | e
          exacts [absurd e hq0, absurd e hq1]
    · obtain ⟨hr0, hr1⟩ := not_or.1 hend
      obtain ⟨t, ⟨s, hs2⟩, hlink, a, b, hs, rfl⟩ := id hγ
      dsimp only at hs
      subst hs
      have hab : a ≠ b := fun e => by simp [e] at hs2
      obtain ⟨hedge, hpos⟩ := exists_flag_of_derivedPoint_eq H.quasiRegular.1 (x := y) (i := j)
        hab hr0 hr1 ((hfv y j).symm.trans hr.symm)
      rw [← hfv] at hpos
      have hc : IsLinkCurve H (curve y) :=
        ⟨y.1.1, _, hedge ▸ hlink, _, _, rfl, rfl⟩
      rcases hpos with hp | hp
      · obtain ⟨x₁, hx₁, hc₁, hs₁⟩ := hexists _ hc halfPoint (Or.inr rfl)
        obtain ⟨x₂, hx₂, hc₂, hs₂⟩ := hexists _ hc.symm halfPoint (Or.inr rfl)
        refine ⟨x₁, x₂, hx₁, hx₂, fun e => ?_, (hmem x₁ hx₁ y j).2 (Or.inl ?_),
          (hmem x₂ hx₂ y j).2 (Or.inl ?_), fun x hx hxv => ?_⟩
        · have hv2 : flagVertex H.tri x₂ 1 ∈ piece x₁ := e ▸ by simp [piece]
          rcases (hmem x₁ hx₁ x₂ 1).1 hv2 with h | h <;>
            simp only [(hval x₂ hx₂).2, hc₁, hc₂, hs₁, Function.comp_apply] at h
          · exact hqh (unitInterval.symm_inj.1 ((hc.injective h).trans hsymm_half.symm))
          · exact hsymm_quarter (hc.injective h)
        · rw [hc₁, hs₁]
          exact hp
        · rw [hc₂, hs₂, Function.comp_apply, hsymm_half]
          exact hp
        · rcases (hmem x hx y j).1 hxv with h | h <;>
            rcases hc.eq_or_eq_symm hx.1 hh0 hh1 (hp.symm.trans h) with e | e
          all_goals replace h := hp.symm.trans h
          all_goals simp only [e, Function.comp_apply] at h
          all_goals replace h := hc.injective h
          · refine Or.inl (huniq x x₁ hx hx₁ (e.trans hc₁.symm) ?_)
            rcases hstart x with hs0 | hs0 <;> rw [hs0] at h
            exacts [absurd h hh0, hs0.trans hs₁.symm]
          · refine Or.inr (huniq x x₂ hx hx₂ (e.trans hc₂.symm) ?_)
            rcases hstart x with hs0 | hs0 <;> rw [hs0] at h
            · rw [unitInterval.symm_zero] at h
              exact absurd h hh1
            · exact hs0.trans hs₂.symm
          · exact absurd h hqh.symm
          · exact absurd (unitInterval.symm_inj.1 (hsymm_half.trans h)) hqh.symm
      · obtain ⟨x₁, hx₁, hc₁, hs₁⟩ := hexists _ hc 0 (Or.inl rfl)
        obtain ⟨x₂, hx₂, hc₂, hs₂⟩ := hexists _ hc halfPoint (Or.inr rfl)
        refine ⟨x₁, x₂, hx₁, hx₂, fun e => ?_, (hmem x₁ hx₁ y j).2 (Or.inr ?_),
          (hmem x₂ hx₂ y j).2 (Or.inr ?_), fun x hx hxv => ?_⟩
        · have hv2 : flagVertex H.tri x₂ 0 ∈ piece x₁ := e ▸ by simp [piece]
          rcases (hmem x₁ hx₁ x₂ 0).1 hv2 with h | h <;>
            simp only [(hval x₂ hx₂).1, hc₁, hc₂, hs₁, hs₂] at h
          · exact hh0 (hc.injective h)
          · exact hqh (hc.injective h).symm
        · rw [hc₁]
          exact hp
        · rw [hc₂]
          exact hp
        · rcases (hmem x hx y j).1 hxv with h | h <;>
            rcases hc.eq_or_eq_symm hx.1 hq0 hq1 (hp.symm.trans h) with e | e
          all_goals replace h := hp.symm.trans h
          all_goals simp only [e, Function.comp_apply] at h
          all_goals replace h := hc.injective h
          · rcases hstart x with hs0 | hs0 <;> rw [hs0] at h
            exacts [absurd h hq0, absurd h hqh]
          · rcases hstart x with hs0 | hs0 <;> rw [hs0] at h
            · rw [unitInterval.symm_zero] at h
              exact absurd h hq1
            · exact absurd (h.trans hsymm_half) hqh
          · rcases hstart x with hs0 | hs0
            exacts [Or.inl (huniq x x₁ hx hx₁ (e.trans hc₁.symm) (hs0.trans hs₁.symm)),
              Or.inr (huniq x x₂ hx hx₂ (e.trans hc₂.symm) (hs0.trans hs₂.symm))]
          · exact absurd h.symm hsymm_quarter
  · have hseg : ∀ x, good x → ∀ u : I, ∃ r : I,
        (r : ℝ) = (1 - (u : ℝ)) * (start x : ℝ) + (u : ℝ) * (quarterPoint : ℝ) ∧
          f ((1 - (u : ℝ)) • flagVertex H.tri x 0 + (u : ℝ) • flagVertex H.tri x 1) =
            curve x r := by
      intro x hx u
      refine ⟨⟨_, convex_Icc (0 : ℝ) 1 (start x).2 quarterPoint.2 (sub_nonneg.2 u.2.2) u.2.1
        (by ring)⟩, rfl, ?_⟩
      have hsub : ∀ i, flagVertex H.tri x i ∈ convexHull ℝ
          (SpineModels.corner '' ((derivedGluing H.tri).facet x : Set _)) := fun i =>
        subset_convexHull ℝ _ ⟨(derivedGluing H.tri).cornerVertex (x, i), by simp [facet], rfl⟩
      have hcoord : ∀ i (q : I), f (flagVertex H.tri x i) = curve x q →
          flagLinear H.tri x (flagVertex H.tri x i) =
            (segmentPoint H.quasiRegular.1 x.1.1 (x.1.2 0) (x.1.2 1) q : Fin 4 → ℝ) := by
        intro i q hq
        obtain ⟨hm, he⟩ := apply_derivedMap_of_mem_facet H.quasiRegular.1 hf x (hsub i)
        exact congrArg Subtype.val (H.quasiRegular.2 x.1.1
          (a₁ := ⟨_, hm, fun c hc => absurd hc (H.quasiRegular.1 _ c)⟩) (he.symm.trans hq))
      obtain ⟨hm, he⟩ := apply_derivedMap_of_mem_facet H.quasiRegular.1 hf x
        (convex_convexHull ℝ _ (hsub 0) (hsub 1) (sub_nonneg.2 u.2.2) u.2.1 (by ring))
      rw [he]
      refine congrArg (point H.tri H.quasiRegular.1 x.1.1) (Subtype.ext (funext fun c => ?_))
      show flagLinear H.tri x ((1 - (u : ℝ)) • flagVertex H.tri x 0 +
        (u : ℝ) • flagVertex H.tri x 1) c = _
      rw [map_add, map_smul, map_smul, hcoord 0 _ (hval x hx).1, hcoord 1 _ (hval x hx).2]
      simp only [segmentPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    refine subset_antisymm ?_ fun p hp => ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
      have hx' := (Finset.mem_filter.1 hx).2
      rw [Finset.coe_pair, convexHull_pair, segment_eq_image] at hze
      obtain ⟨u, hu, rfl⟩ := hze
      obtain ⟨r, -, hr⟩ := hseg x hx' ⟨u, hu⟩
      exact hr ▸ hx'.1.mem r
    · obtain ⟨γ₀, hγ₀, r₀, rfl⟩ := exists_isLinkCurve_of_mem H hp
      obtain ⟨γ, r, hγ, hrle, hγr⟩ : ∃ γ : I → M, ∃ r : I, IsLinkCurve H γ ∧ (r : ℝ) ≤ 1 / 2 ∧
          γ r = γ₀ r₀ := by
        by_cases hle : (r₀ : ℝ) ≤ 1 / 2
        · exact ⟨γ₀, r₀, hγ₀, hle, rfl⟩
        · refine ⟨_, unitInterval.symm r₀, hγ₀.symm, ?_, ?_⟩
          · rw [unitInterval.coe_symm_eq]
            linarith [not_le.1 hle]
          · rw [Function.comp_apply, unitInterval.symm_symm]
      have hr0' : (0 : ℝ) ≤ r := r.2.1
      obtain ⟨x, u, hx, hc, hu⟩ : ∃ x, ∃ u : I, good x ∧ curve x = γ ∧
          (1 - (u : ℝ)) * (start x : ℝ) + (u : ℝ) * (quarterPoint : ℝ) = r := by
        by_cases hq : (r : ℝ) ≤ 1 / 4
        · obtain ⟨x, hx, hc, hs⟩ := hexists γ hγ 0 (Or.inl rfl)
          refine ⟨x, ⟨4 * r, by linarith, by linarith⟩, hx, hc, ?_⟩
          rw [hs]
          simp [quarterPoint]
          ring
        · obtain ⟨x, hx, hc, hs⟩ := hexists γ hγ halfPoint (Or.inr rfl)
          refine ⟨x, ⟨2 - 4 * r, by linarith, by linarith [not_le.1 hq]⟩, hx, hc, ?_⟩
          rw [hs]
          simp only [halfPoint, quarterPoint]
          ring
      obtain ⟨r', hr', hfr⟩ := hseg x hx u
      refine ⟨(1 - (u : ℝ)) • flagVertex H.tri x 0 + (u : ℝ) • flagVertex H.tri x 1,
        mem_biUnion (Finset.mem_image_of_mem piece
        (Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩)) ?_, ?_⟩
      · rw [Finset.coe_pair, convexHull_pair]
        exact ⟨_, _, sub_nonneg.2 u.2.2, u.2.1, by ring, rfl⟩
      · rw [hfr, hc, ← hγr]
        exact congrArg γ (Subtype.ext (hr'.trans hu))

omit [DecidableEq (derivedGluing H.tri).Vertices] [Fintype (derivedGluing H.tri).Vertices] in
open Classical in
/-- An H-triangulation of a Hausdorff space gives a finite simplicial complex in a space of weights
with a continuous bijection onto the space, in which the link is a union of edges, two at each
vertex on it, and on each simplex the map is a linear map into an old tetrahedron followed by the
map of that tetrahedron. -/
theorem exists_triangulatedPair [T2Space M] [Nonempty M] :
    ∃ (V : Type) (_ : Fintype V) (K : Geometry.SimplicialComplex ℝ (V → ℝ)) (f : (V → ℝ) → M)
      (P : Finset (Finset (V → ℝ))),
      K.faces.Finite ∧ BijOn f K.space univ ∧ ContinuousOn f K.space ∧
      (∀ e ∈ P, e ∈ K.faces ∧ e.card = 2) ∧
      (∀ v, {v} ∈ K.faces → f v ∈ L → (P.filter (v ∈ ·)).card = 2) ∧
      f '' (⋃ e ∈ P, convexHull ℝ (e : Set (V → ℝ))) = L ∧
      ∀ s ∈ K.faces, ∃ (t : H.tri.Tet) (A : (V → ℝ) →ₗ[ℝ] Fin 4 → ℝ),
        ∀ z ∈ convexHull ℝ (s : Set (V → ℝ)), ∃ h : A z ∈ stdSimplex ℝ (Fin 4),
          f z = point H.tri H.quasiRegular.1 t ⟨A z, h⟩ := by
  let : Fintype (derivedGluing H.tri).Vertices := Fintype.ofFinite _
  obtain ⟨f, hc, hb, hf⟩ := exists_derivedMap (T := H.tri) H.quasiRegular.1
  obtain ⟨P, hP, h2, hL⟩ := exists_derivedLink H hb.injOn hf
  refine ⟨_, inferInstance, derivedComplex H.tri, f, P, SpineModels.finite_faces_realise _, hb, hc,
    hP, h2, hL, fun s hs => ?_⟩
  obtain ⟨a, ⟨-, x, hx⟩, rfl⟩ := SpineModels.mem_faces_realise_iff.1 hs
  refine ⟨x.1.1, flagLinear H.tri x, fun z hz =>
    apply_derivedMap_of_mem_facet H.quasiRegular.1 hf x (convexHull_mono ?_ hz)⟩
  rw [Finset.coe_image]
  exact image_mono (Finset.coe_subset.2 hx)

end SpineCalculus
