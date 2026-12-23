import Canon.Skein.Stated.Splitting
import Canon.Lemmas.Skein.Stated.GluedStrands
import Canon.Lemmas.Skein.Stated.SquareEdgeReverse
import Canon.Lemmas.Skein.Stated.SumOrientedCharts
import Canon.Models.CornerBlowUpMirror

namespace SimpleArcSanity

open CombinatorialTriangulation (triangleEdge)

noncomputable section

open Set unitInterval ArcMarkedSurface ArcMarkedSurface.TwoStrands

/-- Example. The single vertical strand of the square is an arc from the bottom side to the top
side, whatever its height profile and its framing. -/
theorem oneStrand_isArc (tilt twist : Bool) : (oneStrand tilt twist).IsArc false true :=
  ⟨inferInstanceAs (IsEmpty Empty), (Nat.card_unique : Nat.card Unit = 1), fun _ =>
    ⟨⟨mid, (oneStrand_start tilt twist).symm⟩,
      ⟨mid, (oneStrand_finish tilt twist).symm⟩⟩⟩

/-- Non-example. The direction matters: the strand ends on the top side, so it is not an arc from
the top side to the bottom side, nor from the bottom side to itself. -/
theorem oneStrand_not_isArc (tilt twist : Bool) (b : Bool) :
    ¬(oneStrand tilt twist).IsArc b false := by
  rintro ⟨-, -, h⟩
  obtain ⟨t, ht⟩ := (h ()).2
  have h1 : square.edge false t = square.edge true mid := ht.trans (oneStrand_finish tilt twist)
  have h2 : (-1 : ℝ) = 1 := congrArg (fun q : Sq => (q.2 : ℝ)) h1
  norm_num at h2

/-- Non-example. A tangle with two arcs is not an arc, between any two edges. -/
theorem twoStrands_not_isArc (a b : Bool) : ¬twoStrands.IsArc a b := by
  rintro ⟨-, h, -⟩
  have h2 : Nat.card Bool = 1 := h
  simp at h2

/-- Example. The untilted strand with vertical framing is a simple arc: it lies at the constant
height `0` over the segment `x = 0`. -/
theorem oneStrand_isSimpleArc : (oneStrand false false).IsSimpleArc false true :=
  ⟨oneStrand_isArc false false, soloCore, ⟨0, by norm_num, by norm_num⟩, soloCore_injective,
    fun _ _ t => ⟨oneStrand_core false _ t, Subtype.ext (oneStrand_height false false t)⟩⟩

/-- Non-example. The tilted strand is an arc but not a simple arc: its height is `-1 / 8` at the
start and `1 / 8` at the end, so it lies in no single level. -/
theorem tilted_not_isSimpleArc :
    (oneStrand true false).IsArc false true ∧
      ¬(oneStrand true false).IsSimpleArc false true := by
  refine ⟨oneStrand_isArc true false, ?_⟩
  rintro ⟨-, γ, z, -, h⟩
  have h0 : (((oneStrand true false).arc () (mid, 0, mid)).2 : ℝ) = z :=
    congrArg (fun q : Icc (-1 : ℝ) 1 => (q : ℝ)) (h () 0 0).2
  have h1 : (((oneStrand true false).arc () (mid, 1, mid)).2 : ℝ) = z :=
    congrArg (fun q : Icc (-1 : ℝ) 1 => (q : ℝ)) (h () 0 1).2
  rw [oneStrand_height] at h0 h1
  norm_num at h0 h1
  linarith

/-- Non-example. The strand whose band turns in the middle is an arc but not a simple arc: the
framing is not vertical, the band points over the midpoint of the core have abscissas
`-1 / 32` and `1 / 32`. -/
theorem twisted_not_isSimpleArc :
    (oneStrand false true).IsArc false true ∧
      ¬(oneStrand false true).IsSimpleArc false true := by
  refine ⟨oneStrand_isArc false true, ?_⟩
  rintro ⟨-, γ, z, -, h⟩
  have h0 : (((oneStrand false true).arc () (FramedLink.band 0, mid, mid)).1.1 : ℝ) =
      ((oneStrand false true).arc () (FramedLink.band 1, mid, mid)).1.1 :=
    congrArg (fun q : Sq => (q.1 : ℝ)) ((h () 0 mid).1.trans (h () 1 mid).1.symm)
  have hb0 : ((FramedLink.band 0 : I) : ℝ) = 1 / 4 := by
    change (1 + 2 * ((0 : I) : ℝ)) / 4 = 1 / 4
    norm_num
  have hb1 : ((FramedLink.band 1 : I) : ℝ) = 3 / 4 := by
    change (1 + 2 * ((1 : I) : ℝ)) / 4 = 3 / 4
    norm_num
  rw [oneStrand_band_fst, oneStrand_band_fst, hb0, hb1] at h0
  norm_num [mid] at h0

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {S : ArcMarkedSurface 𝓝 F}

/-- A simple arc from `a` to `b` is an arc from `a` to `b`. -/
theorem isArc_of_isSimpleArc (α : S.Tangle) (a b : S.Edge) (h : α.IsSimpleArc a b) :
    α.IsArc a b :=
  h.1

/-- The edges joined by an arc are determined by the arc: the boundary edges are disjoint. -/
theorem isArc_edges_unique (α : S.Tangle) (a b a' b' : S.Edge) (h : α.IsArc a b)
    (h' : α.IsArc a' b') : a = a' ∧ b = b' := by
  have hk : Nonempty α.κ := (Nat.card_pos_iff.1 (by rw [h.2.1]; norm_num)).1
  obtain ⟨k⟩ := hk
  obtain ⟨⟨t, ht⟩, ⟨u, hu⟩⟩ := h.2.2 k
  obtain ⟨⟨t', ht'⟩, ⟨u', hu'⟩⟩ := h'.2.2 k
  exact ⟨congrArg Prod.fst (S.injective (a₁ := (a, t)) (a₂ := (a', t')) (ht.trans ht'.symm)),
    congrArg Prod.fst (S.injective (a₁ := (b, u)) (a₂ := (b', u')) (hu.trans hu'.symm))⟩

/-- A simple arc has vertical framing: every point of the band lies over the core. -/
theorem isSimpleArc_vertical (α : S.Tangle) (a b : S.Edge) (h : α.IsSimpleArc a b) (k : α.κ)
    (s s' t : I) :
    (α.arc k (FramedLink.band s, t, ⟨1 / 2, by norm_num, by norm_num⟩)).1 =
      (α.arc k (FramedLink.band s', t, ⟨1 / 2, by norm_num, by norm_num⟩)).1 := by
  obtain ⟨-, γ, z, -, hγ⟩ := h
  exact (hγ k s t).1.trans (hγ k s' t).1.symm

end

end SimpleArcSanity

namespace CutStateSanity

open Set unitInterval ArcMarkedSurface ArcMarkedSurface.TwoStrands GluedBigons

noncomputable section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {S : ArcMarkedSurface 𝓝 F}

/-- With nothing to glue, a stated tangle is its own cut and its state is the only one that it
receives. -/
theorem isCutState_empty_iff (p : Empty → S.Edge × S.Edge) (L : S.StatedTangle)
    (s : L.κ → Bool → ℤˣ) :
    L.toTangle.IsCutState p (ContinuousMap.id F) L s ↔ s = L.state := by
  constructor
  · intro h
    funext k e
    obtain ⟨a, e', b, hab, hv⟩ := h.1 k e fun i => i.elim
    have hp := L.injective (a₁ := (a, _)) (a₂ := (k, _)) hab
    obtain rfl : a = k := congrArg Prod.fst hp
    have he : (cond e' 1 0 : I) = cond e 1 0 := congrArg (fun q => q.2.2.1) hp
    obtain rfl : e' = e := by
      cases e' <;> cases e <;> first | rfl | exact absurd he (by simp)
    exact hv.symm
  · rintro rfl
    refine ⟨fun k e _ => ⟨k, e, ⟨1 / 2, by norm_num, by norm_num⟩, ?_, rfl⟩, fun i => i.elim⟩
    have hb : FramedLink.band (⟨1 / 2, by norm_num, by norm_num⟩ : I) =
        (⟨1 / 2, by norm_num, by norm_num⟩ : I) := by
      apply Subtype.ext
      change (1 + 2 * (1 / 2 : ℝ)) / 4 = 1 / 2
      norm_num
    rw [hb]; rfl

/-- The vertical strand of two glued bigons, with the state `i` at its lower and `j` at its upper
end, is cut along the seam into two strands. The states that these receive are `i` and `j` at the
old ends and one state `k` at the two new ends, for each `k`. -/
theorem isCutState_cutStrand_iff (i j : ℤˣ) (s : (cutStrand false).κ → Bool → ℤˣ) :
    (cutStrand false).IsCutState seam proj (statedStrand false i j) s ↔
      ∃ k, cutState i j k = s := by
  constructor
  · intro h
    have hs : ∀ k : Bool, s k k = cond k j i := fun k => by
      refine (hasState_statedStrand false i j _ k).1 (proj_old false k ▸ h.1 k k fun _ hk => ?_)
      rcases hk with hk | hk
      · obtain ⟨h1, h2⟩ := eq_of_mem_range (k := false) (e := true) hk
        exact absurd (h1.symm.trans h2) nofun
      · obtain ⟨h1, h2⟩ := eq_of_mem_range (k := true) (e := false) hk
        exact absurd (h1.symm.trans h2) nofun
    refine ⟨s (false : Bool) true, funext fun (k : Bool) => funext fun e => ?_⟩
    cases k <;> cases e
    · exact (hs false).symm
    · rfl
    · exact h.2 () false true true false (mem_range false false true) (mem_range false true false)
        proj_new
    · exact (hs true).symm
  · rintro ⟨k, rfl⟩
    refine ⟨fun (a : Bool) e hoff => ?_, fun _ (a : Bool) e (a' : Bool) e' ha ha' _ => ?_⟩
    · cases a <;> cases e
      · exact (proj_old false false).symm ▸ (hasState_statedStrand false i j i false).2 rfl
      · exact absurd (Or.inl (mem_range false false true)) (hoff ())
      · exact absurd (Or.inr (mem_range false true false)) (hoff ())
      · exact (proj_old false true).symm ▸ (hasState_statedStrand false i j j true).2 rfl
    · obtain ⟨rfl, rfl⟩ := eq_of_mem_range (k := false) (e := true) ha
      obtain ⟨rfl, rfl⟩ := eq_of_mem_range (k := true) (e := false) ha'
      rfl

/-- Value. The state sum over the cut strand has two terms. -/
theorem ncard_isCutState_cutStrand (i j : ℤˣ) :
    {s | (cutStrand false).IsCutState seam proj (statedStrand false i j) s}.ncard = 2 := by
  rw [show {s | (cutStrand false).IsCutState seam proj (statedStrand false i j) s} =
      range (cutState i j) from Set.ext fun s => isCutState_cutStrand_iff i j s,
    ← image_univ, ncard_image_of_injective _ (cutState_injective i j), ncard_univ,
    Nat.card_eq_fintype_card]
  rfl

/-- Non-example. Two rising strands do not meet at the seam, where one is at the height `1 / 8` and
the other at `-1 / 8`: only the old ends have a state prescribed, and the two others are free. -/
theorem isCutState_tilted_iff (i j : ℤˣ) (s : (cutStrand true).κ → Bool → ℤˣ) :
    (cutStrand true).IsCutState seam proj (statedStrand true i j) s ↔
      s (false : Bool) false = i ∧ s (true : Bool) true = j := by
  constructor
  · intro h
    have hs : ∀ k : Bool, s k k = cond k j i := fun k => by
      refine (hasState_statedStrand true i j _ k).1 (proj_old true k ▸ h.1 k k fun _ hk => ?_)
      rcases hk with hk | hk
      · obtain ⟨h1, h2⟩ := eq_of_mem_range (k := false) (e := true) hk
        exact absurd (h1.symm.trans h2) nofun
      · obtain ⟨h1, h2⟩ := eq_of_mem_range (k := true) (e := false) hk
        exact absurd (h1.symm.trans h2) nofun
    exact ⟨hs false, hs true⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun (a : Bool) e hoff => ?_, fun _ (a : Bool) e (a' : Bool) e' ha ha' h => ?_⟩
    · cases a <;> cases e
      · exact (proj_old true false).symm ▸ (hasState_statedStrand true _ _ _ false).2 rfl
      · exact absurd (Or.inl (mem_range true false true)) (hoff ())
      · exact absurd (Or.inr (mem_range true true false)) (hoff ())
      · exact (proj_old true true).symm ▸ (hasState_statedStrand true _ _ _ true).2 rfl
    · obtain ⟨rfl, rfl⟩ := eq_of_mem_range (k := false) (e := true) ha
      obtain ⟨rfl, rfl⟩ := eq_of_mem_range (k := true) (e := false) ha'
      exact absurd h proj_new_ne

end

end CutStateSanity

namespace SideMiddleThirdSanity

open CombinatorialTriangulation (triangleEdge)

open Set unitInterval

/-- Value. At time `t` the sub-edge of the edge from the vertex `i` to the vertex `i + 1` has
barycentric coordinate `(2 - t) / 3` at the vertex `i`. -/
theorem sideMiddleThird_apply_self (i : Fin 3) (t : I) :
    (CombinatorialTriangulation.sideMiddleThird i t).1 i = (2 - (t : ℝ)) / 3 := by
  change ((1 - (1 + (t : ℝ)) / 3) • (Pi.single i 1 : Fin 3 → ℝ) +
    ((1 + (t : ℝ)) / 3) • (Pi.single (i + 1) 1 : Fin 3 → ℝ)) i = _
  fin_cases i <;> simp <;> ring

/-- Value. Its coordinate at the vertex `i + 1` is `(1 + t) / 3`. -/
theorem sideMiddleThird_apply_succ (i : Fin 3) (t : I) :
    (CombinatorialTriangulation.sideMiddleThird i t).1 (i + 1) = (1 + (t : ℝ)) / 3 := by
  change ((1 - (1 + (t : ℝ)) / 3) • (Pi.single i 1 : Fin 3 → ℝ) +
    ((1 + (t : ℝ)) / 3) • (Pi.single (i + 1) 1 : Fin 3 → ℝ)) (i + 1) = _
  fin_cases i <;> simp

/-- Value. Its coordinate at the third vertex vanishes: the sub-edge lies on the edge `i`. -/
theorem sideMiddleThird_apply_other (i : Fin 3) (t : I) :
    (CombinatorialTriangulation.sideMiddleThird i t).1 (i + 2) = 0 := by
  change ((1 - (1 + (t : ℝ)) / 3) • (Pi.single i 1 : Fin 3 → ℝ) +
    ((1 + (t : ℝ)) / 3) • (Pi.single (i + 1) 1 : Fin 3 → ℝ)) (i + 2) = _
  fin_cases i <;> simp

/-- Value. The sub-edge of the edge `0` starts at the point `(2 / 3, 1 / 3, 0)`, one third of the
way along the edge. -/
theorem sideMiddleThird_zero_start : (CombinatorialTriangulation.sideMiddleThird 0 0).1 = ![2 / 3, 1 / 3, 0] := by
  funext j
  have h0 := sideMiddleThird_apply_self 0 0
  have h1 := sideMiddleThird_apply_succ 0 0
  have h2 := sideMiddleThird_apply_other 0 0
  fin_cases j
  · simpa using h0
  · simpa using h1
  · simpa using h2

/-- Value. It ends at the point `(1 / 3, 2 / 3, 0)`, two thirds of the way along the edge. -/
theorem sideMiddleThird_zero_finish : (CombinatorialTriangulation.sideMiddleThird 0 1).1 = ![1 / 3, 2 / 3, 0] := by
  funext j
  have h0 := sideMiddleThird_apply_self 0 1
  have h1 := sideMiddleThird_apply_succ 0 1
  have h2 := sideMiddleThird_apply_other 0 1
  fin_cases j
  · simpa using h0.trans (by norm_num)
  · simpa using h1.trans (by norm_num)
  · simpa using h2

/-- The sub-edge is the middle third of the edge: it is the edge at the times `(1 + t) / 3`, so
it lies on the edge. -/
theorem sideMiddleThird_mem_range (i : Fin 3) (t : I) :
    CombinatorialTriangulation.sideMiddleThird i t ∈ range (triangleEdge i) :=
  ⟨_, rfl⟩

/-- The sub-edge is an embedded arc. -/
theorem sideMiddleThird_injective (i : Fin 3) : Function.Injective (CombinatorialTriangulation.sideMiddleThird i) := by
  intro s t h
  have hs := sideMiddleThird_apply_succ i s
  have ht := sideMiddleThird_apply_succ i t
  rw [h] at hs
  exact Subtype.ext (by linarith)

/-- Non-example. The sub-edge stays away from the vertices of the triangle: no point of it is a
vertex. -/
theorem sideMiddleThird_ne_vertex (i j : Fin 3) (t : I) :
    (CombinatorialTriangulation.sideMiddleThird i t).1 ≠ Pi.single j 1 := by
  intro h
  have h0 := sideMiddleThird_apply_self i t
  have h1 := sideMiddleThird_apply_succ i t
  rw [h] at h0 h1
  have ht0 := t.2.1
  have ht1 := t.2.2
  by_cases hj : i = j
  · subst hj
    rw [Pi.single_eq_same] at h0
    linarith
  · rw [Pi.single_eq_of_ne hj] at h0
    linarith

/-- The sub-edges of two different edges are disjoint: the edges meet in a vertex only. -/
theorem sideMiddleThird_ne (i j : Fin 3) (hij : i ≠ j) (s t : I) :
    CombinatorialTriangulation.sideMiddleThird i s ≠ CombinatorialTriangulation.sideMiddleThird j t := by
  intro h
  have hs0 := sideMiddleThird_apply_self i s
  have hs1 := sideMiddleThird_apply_succ i s
  have ht2 := sideMiddleThird_apply_other j t
  rw [h] at hs0 hs1
  have hs := s.2.1
  have hs' := s.2.2
  have hj : j + 2 = i ∨ j + 2 = i + 1 := by
    fin_cases i <;> fin_cases j <;> simp_all
  rcases hj with hj | hj
  · rw [hj] at ht2
    linarith
  · rw [hj] at ht2
    linarith

end SideMiddleThirdSanity

namespace GluingSanity

open Set unitInterval ArcMarkedSurface
open scoped Manifold

noncomputable section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {𝓝' : ModelWithCorners ℝ E' H'} {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F']
  {S : ArcMarkedSurface 𝓝 F} [FiniteDimensional ℝ E]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)] {o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)}
  {S' : ArcMarkedSurface 𝓝' F'} [FiniteDimensional ℝ E']
  [IsManifold 𝓝' ((⊤ : ℕ∞) : WithTop ℕ∞) F'] [SecondCountableTopology F']
  [Fact (Module.finrank ℝ E' = 2)]
  {o' : ManifoldOrientation (𝓝'.prod (𝓡∂ 1)) (F' × Icc (-1 : ℝ) 1)}
  {R : Type*} [CommRing R] {ω : Rˣ} {ι : Type*}

/-- With nothing to glue, a surface is its own gluing. -/
theorem isGluing_id (S : ArcMarkedSurface 𝓝 F) :
    S.IsGluing (fun i : Empty => i.elim) S o o (.id F) := by
  refine ⟨nofun, .id, fun x y => ⟨fun h => ?_, fun h => ?_⟩,
    fun β hβ _ => ⟨β, hβ, ?_⟩, Equiv.subtypeUnivEquiv nofun, fun _ _ => rfl⟩
  · obtain rfl : x = y := h
    exact .refl _
  · induction h with
    | rel _ _ h => exact h.choose.elim
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · exact SkeinCube.mem_isotopicBalls_self (SkeinCube.isTameBall_of_mem_orientedCharts o hβ)

/-- Non-example. An edge cannot be glued to itself: its reversal would fold it, and the result
would have no pair of edges to come from. -/
theorem not_isGluing_self (π : C(F, F')) (a : S.Edge) :
    ¬S.IsGluing (fun _ : Unit => (a, a)) S' o o' π := fun h =>
  absurd (h.1 (a₁ := Sum.inl ()) (a₂ := Sum.inr ()) rfl) (by simp)

/-- A gluing sends an edge, point by point, onto the reverse of the edge that it is glued to. -/
theorem isGluing_apply_edge (p : ι → S.Edge × S.Edge) (π : C(F, F'))
    (h : S.IsGluing p S' o o' π) (i : ι) (t : I) :
    π (S.edge (p i).1 t) = π (S.edge (p i).2 (σ t)) :=
  (h.2.2.1 _ _).2 (.rel _ _ ⟨i, t, rfl, rfl⟩)

/-- A gluing map exists only for a gluing: the projection is onto and glues each pair. -/
theorem gluingMap_projection (p : ι → S.Edge × S.Edge) (π : C(F, F'))
    (g : Kauffman.GluingMap S o R ω S' o' p π) :
    Function.Surjective π ∧ ∀ i t, π (S.edge (p i).1 t) = π (S.edge (p i).2 (σ t)) :=
  ⟨g.isGluing.2.1.surjective, isGluing_apply_edge p π g.isGluing⟩

/-- The triangle of a fusion is glued onto two disjoint edges. -/
theorem fusionMap_edges_disjoint (a b : S.Edge) (q : C(F ⊕ stdSimplex ℝ (Fin 3), F'))
    (f : Kauffman.FusionMap S o R ω S' o' a b q) (s t : I) : S.edge a s ≠ S.edge b t := fun h =>
  f.ne (congrArg Prod.fst (S.injective (a₁ := (a, s)) (a₂ := (b, t)) h))

/-- The first state sits at the starts of the arcs and the second one at their finishes. -/
theorem arcClass_eq_of (α : S.Tangle) (i j : ℤˣ) (v : α.κ → Bool → ℤˣ)
    (h0 : ∀ k, v k false = i) (h1 : ∀ k, v k true = j) :
    Kauffman.StatedSkeinAlgebra.arcClass S o R ω α i j =
      Kauffman.StatedSkeinAlgebra.of S o R ω ⟨α, v⟩ := by
  refine congrArg (Kauffman.StatedSkeinAlgebra.of S o R ω)
    (congrArg (ArcMarkedSurface.StatedTangle.mk α) ?_)
  funext k e
  cases e
  exacts [(h0 k).symm, (h1 k).symm]

end

end GluingSanity

namespace GluedBigonsSanity

open Set unitInterval ArcMarkedSurface GluedBigons ThickenedOrientation
open ArcMarkedSurface.TwoStrands (mid)
open scoped TensorProduct

noncomputable section

attribute [local instance] SquareEdgeChart.fact_finrank SquareEdgeChart.fact_finrank_thick

/-- Example. Two bigons, one put on top of the other, are glued to a bigon. -/
theorem isGluing_bigons : (bigon.sum bigon).IsGluing seam bigon
    (squareOrientation.sum squareOrientation) squareOrientation proj := by
  refine ⟨?_, isQuotientMap_proj, fun x y => ⟨fun h => ?_, fun h => ?_⟩, fun β hβ _ => ?_,
    keptEdges, edge_keptEdges⟩
  · rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> first | rfl | exact nomatch h
  · obtain v | v := x <;> obtain w | w := y
    · rw [injective_half false h]
      exact .refl _
    · obtain ⟨t, rfl, rfl⟩ := (proj_inl_eq_inr_iff v w).1 h
      exact .rel _ _ ⟨(), t, rfl, rfl⟩
    · obtain ⟨t, rfl, rfl⟩ := (proj_inl_eq_inr_iff w v).1 h.symm
      exact .symm _ _ (.rel _ _ ⟨(), t, rfl, rfl⟩)
    · rw [injective_half true h]
      exact .refl _
  · induction h with
    | rel _ _ h =>
      obtain ⟨-, t, rfl, rfl⟩ := h
      exact proj_side t
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · rcases ManifoldOrientation.exists_of_mem_orientedCharts_sum hβ with
      ⟨_, h, rfl⟩ | ⟨_, h, rfl⟩
    · exact ⟨_, half_comp_mem false h, SkeinCube.mem_isotopicBalls_self
        (SkeinCube.isTameBall_of_mem_orientedCharts _ (half_comp_mem false h))⟩
    · exact ⟨_, half_comp_mem true h, SkeinCube.mem_isotopicBalls_self
        (SkeinCube.isTameBall_of_mem_orientedCharts _ (half_comp_mem true h))⟩

/-- Non-example. An edge that runs along the boundary is not glued to one that runs against it: the
second bigon would have to be turned over, and then its orientation is lost. -/
theorem not_isGluing_turned : ¬(bigon.sum turned).IsGluing
    (fun _ : Unit => (Sum.inl true, Sum.inr false)) bigon (squareOrientation.sum squareOrientation)
      squareOrientation (proj.comp ⟨Sum.map id SquareEdgeChart.mirror,
        continuous_id.sumMap SquareEdgeChart.mirror.continuous⟩) := by
  intro h
  let β : C(SkeinCube, ThickenedSquare) := SquareEdgeChart.chart.comp SkeinCube.halfBall
  have hβ : β ∈ SkeinCube.orientedCharts squareOrientation := SquareEdgeChart.chart_halfBall_mem
  obtain ⟨β', hβ', hi⟩ := h.2.2.2.1 _
    (ManifoldOrientation.inr_comp_mem_orientedCharts_sum squareOrientation hβ) fun z hz => by
      obtain ⟨_, ⟨t, ht⟩ | ⟨t, ht⟩⟩ := mem_iUnion.1 hz
      · exact nomatch ht
      · exact notMem_range_side hβ z false ⟨σ t, Sum.inr_injective ht⟩
  refine CornerBlowUp.noMirrorJoin_square _
    (half_comp_mem true (SquareOrientedChart.mirror_comp_reflect_mem hβ)) β' hβ'
      (SphereDiscSizing.isotopicBalls_symm ?_)
  convert hi using 1
  exact ContinuousMap.ext fun p => by
    simp only [ContinuousMap.comp_apply, SphereDiscSizing.reflect_reflect]
    rfl

/-- Non-example. The mirror image of the square without edges glues nothing and reverses the
orientation, so it is no gluing. -/
theorem not_isGluing_mirror : ¬(bigon.forget univ).IsGluing (fun i : Empty => i.elim)
    (bigon.forget univ) squareOrientation squareOrientation SquareEdgeChart.mirror := by
  intro h
  let β : C(SkeinCube, ThickenedSquare) := SquareEdgeChart.chart.comp SkeinCube.halfBall
  have hβ : β ∈ SkeinCube.orientedCharts squareOrientation := SquareEdgeChart.chart_halfBall_mem
  obtain ⟨β', hβ', hi⟩ := h.2.2.2.1 β hβ fun z hz => by simp at hz
  refine CornerBlowUp.noMirrorJoin_square _ (SquareOrientedChart.mirror_comp_reflect_mem hβ) β' hβ'
    (SphereDiscSizing.isotopicBalls_symm ?_)
  convert hi using 1
  exact ContinuousMap.ext fun p => by
    simp only [ContinuousMap.comp_apply, SphereDiscSizing.reflect_reflect]

/-- Non-example. The inclusion of a bigon in two bigons, all without edges, glues nothing and keeps
the orientation, but it is not onto. -/
theorem not_isGluing_inl : ¬(bigon.forget univ).IsGluing (fun i : Empty => i.elim)
    ((bigon.sum bigon).forget univ) squareOrientation (squareOrientation.sum squareOrientation)
      ⟨Sum.inl, continuous_inl⟩ := fun h => by
  obtain ⟨_, h⟩ := h.2.1.surjective (Sum.inr (side false 0))
  exact nomatch h

/-- The two strands are matched at the seam. -/
theorem isMatchedCut_cutStrand : (cutStrand false).IsMatchedCut seam proj := by
  have h : ∀ k e, (cutStrand false).ends ∩
      Prod.fst ⁻¹' range ((bigon.sum bigon).edge (placeEdge k e)) =
        {(cutStrand false).arc k (mid, cond e 1 0, mid)} := fun k e => by
    ext x
    constructor
    · rintro ⟨⟨k', e', rfl⟩, hx⟩
      obtain ⟨rfl, rfl⟩ := eq_of_mem_range hx
      rfl
    · rintro rfl
      exact ⟨⟨k, e, rfl⟩, mem_range false k e⟩
  intro _
  exact (congrArg _ (h false true)).trans (((image_singleton).trans
    (congrArg _ proj_new)).trans ((congrArg _ (h true false)).trans image_singleton).symm)

/-- Non-example. The two rising strands do not match: they meet the seam at different heights. -/
theorem not_isMatchedCut_tilted : ¬(cutStrand true).IsMatchedCut seam proj := by
  intro h
  obtain ⟨_, ⟨⟨k, e, rfl⟩, hx⟩, h⟩ := (h ()).subset
    ⟨_, ⟨⟨false, true, rfl⟩, mem_range true false true⟩, rfl⟩
  obtain ⟨rfl, rfl⟩ := eq_of_mem_range (k := true) (e := false) hx
  exact proj_new_ne h.symm

/-- The vertical strand is a simple arc of the bigon, from its lower to its upper edge. -/
theorem isSimpleArc_strand : bigon.IsBigon ∧ (strand false).IsSimpleArc false true := by
  refine ⟨isBigon_bigon, ⟨inferInstanceAs (IsEmpty Empty), (Nat.card_unique : Nat.card Unit = 1),
    fun _ => ⟨⟨mid, (solo_end_eq false false mid).symm⟩,
      ⟨mid, (solo_end_eq false true mid).symm⟩⟩⟩, TwoStrands.soloCore, ⟨0, by norm_num, by norm_num⟩,
    TwoStrands.soloCore_injective, fun _ _ t => ⟨TwoStrands.oneStrand_core false _ t,
      Subtype.ext (TwoStrands.oneStrand_height false false t)⟩⟩

/-- Non-example. There is no gluing map along the mirror image of the square. -/
theorem isEmpty_gluingMap_mirror (R : Type*) [CommRing R] (ω : Rˣ) :
    IsEmpty (Kauffman.GluingMap (bigon.forget univ) squareOrientation R ω (bigon.forget univ)
      squareOrientation (fun i : Empty => i.elim) SquareEdgeChart.mirror) :=
  ⟨fun g => not_isGluing_mirror g.isGluing⟩

variable {R : Type*} [CommRing R] {ω : Rˣ}

/-- Value. A gluing map of the two bigons sends the generator `α^{ij}` of the glued bigon to the
sum of two classes: the two strands with `i` and `j` at the old ends and one state at both new
ends. -/
theorem gluingMap_arcClass (g : Kauffman.GluingMap (bigon.sum bigon)
    (squareOrientation.sum squareOrientation) R ω bigon squareOrientation seam proj) (i j : ℤˣ) :
    g.toLinearMap
        (Kauffman.StatedSkeinAlgebra.arcClass bigon squareOrientation R ω (strand false) i j) =
      ∑ k : ℤˣ, Kauffman.StatedSkeinAlgebra.of (bigon.sum bigon) _ R ω
        ⟨cutStrand false, cutState i j k⟩ := by
  classical
  refine (g.map_of (statedStrand false i j) (cutStrand false) image_cutStrand
    isMatchedCut_cutStrand).trans ?_
  refine (Finset.sum_bij (fun k _ => cutState i j k) (fun k _ => ?_)
    (fun _ _ _ _ h => cutState_injective i j h) (fun s hs => ?_) fun _ _ => rfl).symm
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (CutStateSanity.isCutState_cutStrand_iff i j _).2 ⟨k, rfl⟩⟩
  · rw [Finset.mem_filter] at hs
    obtain ⟨k, hk⟩ := (CutStateSanity.isCutState_cutStrand_iff i j s).1 hs.2
    exact ⟨k, Finset.mem_univ _, hk⟩

/-- Value. Splitting the glued bigon into the two bigons is the coproduct: the generator `α^{ij}`
goes to the sum of `α^{ik} ⊗ α^{kj}` over the two states `k`. -/
theorem splitGluing_arcClass (d : Kauffman.SplitGluing R ω bigon squareOrientation bigon bigon
    squareOrientation squareOrientation true false proj) (i j : ℤˣ) :
    d.split (d.gluing.toLinearMap
        (Kauffman.StatedSkeinAlgebra.arcClass bigon squareOrientation R ω (strand false) i j)) =
      ∑ k : ℤˣ,
        Kauffman.StatedSkeinAlgebra.arcClass bigon squareOrientation R ω (strand false) i k ⊗ₜ
          Kauffman.StatedSkeinAlgebra.arcClass bigon squareOrientation R ω (strand false) k j := by
  rw [gluingMap_arcClass d.gluing, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine d.split_of (statedStrand false i k) (statedStrand false k j)
    ⟨cutStrand false, cutState i j k⟩ ?_ fun z v => ?_
  · ext x
    constructor
    · rintro (⟨a, -⟩ | ⟨(_ | _), s, t, rfl⟩)
      · exact a.elim
      · exact Or.inl ⟨_, Or.inr ⟨(), s, t, rfl⟩, rfl⟩
      · exact Or.inr ⟨_, Or.inr ⟨(), s, t, rfl⟩, rfl⟩
    · rintro (⟨_, (⟨a, -⟩ | ⟨-, s, t, rfl⟩), rfl⟩ | ⟨_, (⟨a, -⟩ | ⟨-, s, t, rfl⟩), rfl⟩)
      · exact a.elim
      · exact Or.inr ⟨false, s, t, rfl⟩
      · exact a.elim
      · exact Or.inr ⟨true, s, t, rfl⟩
  · constructor
    · rintro ⟨(_ | _), e, s, rfl, rfl⟩
      · exact Or.inl ⟨_, rfl, (), e, s, rfl, rfl⟩
      · exact Or.inr ⟨_, rfl, (), e, s, rfl, rfl⟩
    · rintro (⟨_, rfl, -, e, s, rfl, rfl⟩ | ⟨_, rfl, -, e, s, rfl, rfl⟩)
      · exact ⟨false, e, s, rfl, rfl⟩
      · exact ⟨true, e, s, rfl, rfl⟩

end

end GluedBigonsSanity
