import Canon.RibbonGraph.Surface.Traced
import Canon.Lemmas.RibbonGraph.Surface.Traced
import Canon.Lemmas.RibbonGraph.Surface.PlaneMaps
import Canon.Lemmas.RibbonGraph.Surface.SkeinWeight
import Canon.Lemmas.RibbonGraph.Surface.IsotopicEmbeddings

/-!
# Tests for the ribbon tangle traced out by an isotopy

* The time: it is `0` at the height `0` and `1` at the height `1`, it stays in `[0, 1]`, it is
  `0` exactly up to the height `1 / 3` and `1` exactly from the height `2 / 3` on, it does not
  decrease, and it is smooth.
* The strands: the strand traced on `p` starts at `(σ 0 p, 0)`, ends at `(σ 1 p, 1)` and is at
  the height `s` at the parameter `s`; it is vertical near its two ends and passes over `σ t p`
  for every time `t ∈ [0, 1]`; the framing at the two ends is the image of the framing of `p`
  under the differentials of `σ 0` and `σ 1`; the strands depend only on the family at the
  times in `[0, 1]`.
* The value: the traced tangle is the morphism of the diagram of the traced strands, and of every
  diagram with these strands; the diagram has one ribbon for each point, along the traced strand,
  with the traced framing and the colour and the direction of the point, and no coupon.
* The isotopy that stands still traces the vertical ribbons, and its tangle is the identity.
* The plane: the translations `q ↦ q + t • a` form a smooth isotopy; on the point at `p` its
  strand is over `p + t • a` at the height `s` of time `t`, so it is over `p` at the bottom,
  over `p + a` at the top, and not over `p` at the top unless `a = 0`.
* The open square: the retractions `(x, y) ↦ (x, (1 - t / 2) * y)` in its second coordinate
  form a smooth isotopy from the identity to an embedding onto the lower half; the strand
  traced on `(x, y)` ends over `(x, y / 2)`.
  The retractions `(x, y) ↦ (x, (1 - t / 2) * y + t / 2)` towards its upper side do the same
  with the upper half; the strand traced on `(x, y)` ends over `(x, (1 + y) / 2)`.
* Naturality: for an isotopy of orientation-preserving embeddings the traced tangles commute with
  the images of every diagram under the two ends of the isotopy.
* With coefficients in graded lines over the field with two elements the tangle traced out by
  a smooth isotopy is not zero.
-/

namespace RibbonGraphB

namespace SkeinCat

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Manifold

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [T2Space M] {U : Opens M}
  (σ : ℝ → M → M) (hU : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, σ t p ∈ U)
  (hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (σ t) U)
  (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U,
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ t) p))
  (m : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C)

/-! ### The time -/

/-- The time of the traced tangle is `0` at the height `0` and `1` at the height `1`, it stays
in `[0, 1]`, it is `0` exactly up to the height `1 / 3` and `1` exactly from the height `2 / 3`
on, it does not decrease, and it is a smooth function of the height. -/
theorem traced.time_values :
    traced.time 0 = 0 ∧ traced.time 1 = 1 ∧ (∀ s, traced.time s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s, traced.time s = 0 ↔ s ≤ 1 / 3) ∧ (∀ s, traced.time s = 1 ↔ 2 / 3 ≤ s) ∧
      Monotone traced.time ∧ ContDiff ℝ ∞ traced.time :=
  ⟨traced.time_zero, traced.time_one, traced.time_mem_Icc, fun _ => traced.time_eq_zero_iff,
    fun _ => traced.time_eq_one_iff, traced.monotone_time, traced.contDiff_time⟩

/-! ### The strands -/

omit [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [T2Space M] in
/-- The strand traced on the point `p` starts at the point `σ 0 p` at the height `0`, ends at
the point `σ 1 p` at the height `1`, and is at the height `s` at the parameter `s`. -/
theorem traced.strand_ends (p : M) :
    traced.strand σ p 0 = (σ 0 p, 0) ∧ traced.strand σ p 1 = (σ 1 p, 1) ∧
      ∀ s, (traced.strand σ p s).2 = s := by
  refine ⟨?_, ?_, fun _ => rfl⟩
  · unfold traced.strand
    rw [traced.time_zero]
  · unfold traced.strand
    rw [traced.time_one]

omit [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [T2Space M] in
/-- Near its two ends the traced strand is vertical: up to the height `1 / 3` it is over
`σ 0 p`, and from the height `2 / 3` on it is over `σ 1 p`. Between its ends it passes over the
position `σ t p` of the point at every time `t ∈ [0, 1]`. -/
theorem traced.strand_vertical_and_passes (p : M) :
    (∀ s ≤ 1 / 3, traced.strand σ p s = (σ 0 p, s)) ∧
      (∀ s, 2 / 3 ≤ s → traced.strand σ p s = (σ 1 p, s)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, traced.strand σ p s = (σ t p, s) := by
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun t ht => ?_⟩
  · unfold traced.strand
    rw [traced.time_of_le hs]
  · unfold traced.strand
    rw [traced.time_of_ge hs]
  · have hsub := intermediate_value_Icc (zero_le_one' ℝ)
      traced.contDiff_time.continuous.continuousOn
    rw [traced.time_zero, traced.time_one] at hsub
    obtain ⟨s, hs, rfl⟩ := hsub ht
    exact ⟨s, hs, rfl⟩

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [T2Space M] in
/-- At its two ends the traced strand over the point framed by `ξ` is framed by the images of
`ξ` under the tangent maps of `σ 0` and `σ 1`, with no component along the line. -/
theorem traced.framing_ends (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) :
    traced.framing σ ξ 0 =
        (((tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ 0) ξ).snd : ℝ × ℝ).1,
          ((tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ 0) ξ).snd : ℝ × ℝ).2, 0) ∧
      traced.framing σ ξ 1 =
        (((tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ 1) ξ).snd : ℝ × ℝ).1,
          ((tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ 1) ξ).snd : ℝ × ℝ).2, 0) := by
  refine ⟨?_, ?_⟩
  · unfold traced.framing
    rw [traced.time_zero]
    rfl
  · unfold traced.framing
    rw [traced.time_one]
    rfl

omit [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Preadditive C]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [T2Space M] in
/-- The traced strands depend only on the family at the times in `[0, 1]`. -/
theorem traced.figure_eq_of_eqOn {σ' : ℝ → M → M} (h : ∀ t ∈ Icc (0 : ℝ) 1, σ t = σ' t) :
    traced.figure σ m = traced.figure σ' m :=
  traced.figure_congr m h

/-! ### The value -/

omit [T2Space M] in
/-- The traced tangle is the morphism of a diagram whose figure is the figure of the traced
strands. -/
theorem exists_figure_eq_and_traced_eq
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℝ × M => σ z.1 z.2)) :
    ∃ T : SurfaceDiagram U
        (m.map (σ 0) U (hU 0 (left_mem_Icc.2 zero_le_one))
          (hinj 0 (left_mem_Icc.2 zero_le_one)) (hd 0 (left_mem_Icc.2 zero_le_one)))
        (m.map (σ 1) U (hU 1 (right_mem_Icc.2 zero_le_one))
          (hinj 1 (right_mem_Icc.2 zero_le_one)) (hd 1 (right_mem_Icc.2 zero_le_one))),
      T.figure = traced.figure σ m ∧ traced k θ σ hσ hU hinj hd m = homMk k θ T :=
  ⟨SurfaceDiagram.trace σ hσ hU hinj hd m, SurfaceDiagram.figure_trace σ hσ hU hinj hd m, rfl⟩

/-- The traced tangle is the morphism of every diagram with the traced strands: which of these
diagrams is taken does not matter. -/
theorem traced_eq_homMk_of_figure_eq
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℝ × M => σ z.1 z.2))
    (T : SurfaceDiagram U
      (m.map (σ 0) U (hU 0 (left_mem_Icc.2 zero_le_one))
        (hinj 0 (left_mem_Icc.2 zero_le_one)) (hd 0 (left_mem_Icc.2 zero_le_one)))
      (m.map (σ 1) U (hU 1 (right_mem_Icc.2 zero_le_one))
        (hinj 1 (right_mem_Icc.2 zero_le_one)) (hd 1 (right_mem_Icc.2 zero_le_one))))
    (h : T.figure = traced.figure σ m) : traced k θ σ hσ hU hinj hd m = homMk k θ T :=
  traced_eq_homMk_of_figure k θ σ hU hinj hd m hσ T h

omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] [T2Space M] in
/-- The diagram of the traced tangle has one ribbon for each point of `m` and no coupon. -/
theorem trace_card
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℝ × M => σ z.1 z.2)) :
    (SurfaceDiagram.trace σ hσ hU hinj hd m).graph.ribbons = Nat.card m.pts ∧
      (SurfaceDiagram.trace σ hσ hU hinj hd m).graph.coupons = 0 :=
  ⟨rfl, rfl⟩

omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] [T2Space M] in
/-- The ribbon of the diagram `RibbonGraphB.SurfaceDiagram.trace` over a point of `m` runs along
the strand traced on the point, with the traced framing, the colour of the point and its
direction. -/
theorem traced.strand_eq_strand_trace
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℝ × M => σ z.1 z.2))
    (r : Fin (Nat.card m.pts)) :
    (SurfaceDiagram.trace σ hσ hU hinj hd m).strand r = traced.strand σ (m.enum r).1.1.proj ∧
      (SurfaceDiagram.trace σ hσ hU hinj hd m).framing r = traced.framing σ (m.enum r).1.1 ∧
      (SurfaceDiagram.trace σ hσ hU hinj hd m).colouring.ribbon r = (m.enum r).1.2.1 ∧
      (SurfaceDiagram.trace σ hσ hU hinj hd m).graph.dir r = (m.enum r).1.2.2 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### The isotopy that stands still -/

omit [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Preadditive C]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [T2Space M] in
/-- The strands traced by the family that stands still at a map `f` are the vertical ribbons
over the image of the boundary under `f`. -/
theorem traced.figure_const_eq_cylinder (f : M → M) (hV : ∀ p ∈ U, f p ∈ U) (hf : InjOn f U)
    (hdf : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p)) :
    traced.figure (fun _ => f) m = (m.map f U hV hf hdf).cylinder :=
  traced.figure_const m f hV hf hdf

/-- The tangle traced out by the isotopy that stands still at a map `f` is the identity of the
image of the object under `f`. -/
theorem traced_const_eq_id (f : M → M)
    (hfs : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f) (hV : ∀ p ∈ U, f p ∈ U) (hf : InjOn f U)
    (hdf : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p)) :
    traced k θ (fun _ => f) (hfs.comp contMDiff_snd) (fun _ _ => hV) (fun _ _ => hf)
        (fun _ _ => hdf) m =
      𝟙 (obj k θ (m.map f U hV hf hdf)) :=
  traced_const k θ m f hfs hV hf hdf

/-! ### The plane -/

/-- The translations `q ↦ q + t • a` of the plane form a smooth isotopy of the plane, from the
identity to the translation by `a`: they trace a ribbon diagram on every boundary, and the
traced tangle is its morphism. -/
theorem traced_translation_exists (a : ℝ × ℝ)
    (n : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C) :
    ∃ T, T.figure = traced.figure (fun (t : ℝ) (q : ℝ × ℝ) => q + t • a) n ∧
      traced k θ (fun (t : ℝ) (q : ℝ × ℝ) => q + t • a)
        ((contMDiff_plane_family_iff (σ := fun (t : ℝ) (q : ℝ × ℝ) => q + t • a)).2
          (contDiff_snd.add (contDiff_fst.smul contDiff_const)))
        (fun _ _ _ _ => Opens.mem_top _)
        (fun t _ => (add_left_injective (t • a)).injOn)
        (fun t _ q _ => injective_of_det_pos (det_mfderiv_add_const_plane_pos (t • a) q)) n =
        homMk k θ T :=
  exists_figure_eq_and_traced_eq k θ (fun (t : ℝ) (q : ℝ × ℝ) => q + t • a) _ _ _ n
    ((contMDiff_plane_family_iff (σ := fun (t : ℝ) (q : ℝ × ℝ) => q + t • a)).2
      (contDiff_snd.add (contDiff_fst.smul contDiff_const)))

omit [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Preadditive C] in
/-- The strand traced by the translations `q ↦ q + t • a` on the point at `p`: its point at the
height `s` of time `t` lies over `p + t • a`, the heights are in `[0, 1]`, and the colour is
the colour of the point. -/
theorem traced.figure_translation_single (a p v : ℝ × ℝ) (hv : v ≠ 0) (X : C) (ε : Bool)
    (z : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)
    (hz : z ∈ (traced.figure (fun (t : ℝ) (q : ℝ × ℝ) => q + t • a)
      (SurfaceBoundary.single (⊤ : Opens (ℝ × ℝ))
        (⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (Opens.mem_top _) hv X ε)).1) :
    z.1.1 = p + traced.time z.1.2 • a ∧ z.1.2 ∈ Icc (0 : ℝ) 1 ∧ z.2.2.2 = X := by
  obtain ⟨b, hb, s, hs, x, hx, y, hy, w, rfl⟩ := hz
  obtain rfl : b = _ := hb
  exact ⟨rfl, hs, rfl⟩

omit [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Preadditive C] in
/-- The strand traced by the translations `q ↦ q + t • a` with `a ≠ 0` on the point at `p` is
not the vertical strand: it has no point over `p` at the height `1`. -/
theorem traced.figure_translation_top (a p v : ℝ × ℝ) (hv : v ≠ 0) (X : C) (ε : Bool)
    (ha : a ≠ 0) (τ ν : ℝ × ℝ × ℝ) (Y : C) :
    ((p, (1 : ℝ)), τ, ν, Y) ∉ (traced.figure (fun (t : ℝ) (q : ℝ × ℝ) => q + t • a)
      (SurfaceBoundary.single (⊤ : Opens (ℝ × ℝ))
        (⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (Opens.mem_top _) hv X ε)).1 := by
  intro hz
  have h : p = p + traced.time 1 • a :=
    (traced.figure_translation_single a p v hv X ε _ hz).1
  rw [traced.time_one, one_smul] at h
  exact ha (left_eq_add.1 h)

/-! ### The open square -/

/-- The retractions `(x, y) ↦ (x, (1 - t / 2) * y)` of the open square `(0, 1) × (0, 1)` in
its second coordinate form a smooth isotopy from the identity to an embedding of the square
onto its lower half: they trace a ribbon diagram on every boundary over the square, the traced
tangle is its morphism, and the strand traced on `(x, y)` ends over `(x, y / 2)`. -/
theorem traced_retraction_exists (n : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C) :
    (∃ T, T.figure = traced.figure (fun (t : ℝ) (q : ℝ × ℝ) => (q.1, (1 - t / 2) * q.2)) n ∧
      traced k θ (fun (t : ℝ) (q : ℝ × ℝ) => (q.1, (1 - t / 2) * q.2)) contMDiff_retraction
        (fun _ ht _ hq => retraction_mem_openSquare ht hq)
        (fun _ ht => (injective_retraction ht).injOn)
        (fun _ ht q _ => injective_mfderiv_retraction ht q) n = homMk k θ T) ∧
      ∀ q : ℝ × ℝ, traced.strand (fun (t : ℝ) (q : ℝ × ℝ) => (q.1, (1 - t / 2) * q.2)) q 1 =
        ((q.1, q.2 / 2), 1) := by
  refine ⟨exists_figure_eq_and_traced_eq k θ
    (fun (t : ℝ) (q : ℝ × ℝ) => (q.1, (1 - t / 2) * q.2)) _ _ _ n contMDiff_retraction,
    fun q => ?_⟩
  unfold traced.strand
  rw [traced.time_one]
  norm_num
  ring

/-- The retractions `(x, y) ↦ (x, (1 - t / 2) * y + t / 2)` of the open square towards its
upper side form a smooth isotopy from the identity to an embedding of the square onto its upper
half: they trace a ribbon diagram on every boundary over the square, the traced tangle is its
morphism, and the strand traced on `(x, y)` ends over `(x, (1 + y) / 2)`. -/
theorem traced_upper_retraction_exists
    (n : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C) :
    (∃ T, T.figure =
        traced.figure (fun (t : ℝ) (q : ℝ × ℝ) => (q.1, (1 - t / 2) * q.2 + t / 2)) n ∧
      traced k θ (fun (t : ℝ) (q : ℝ × ℝ) => (q.1, (1 - t / 2) * q.2 + t / 2))
        contMDiff_upperRetraction
        (fun _ ht _ hq => upperRetraction_mem_openSquare ht hq)
        (fun _ ht => (injective_upperRetraction ht).injOn)
        (fun _ ht q _ => injective_mfderiv_upperRetraction ht q) n = homMk k θ T) ∧
      ∀ q : ℝ × ℝ,
        traced.strand (fun (t : ℝ) (q : ℝ × ℝ) => (q.1, (1 - t / 2) * q.2 + t / 2)) q 1 =
          ((q.1, (1 + q.2) / 2), 1) := by
  refine ⟨exists_figure_eq_and_traced_eq k θ
    (fun (t : ℝ) (q : ℝ × ℝ) => (q.1, (1 - t / 2) * q.2 + t / 2)) _ _ _ n
    contMDiff_upperRetraction, fun q => ?_⟩
  unfold traced.strand
  rw [traced.time_one]
  norm_num
  ring

/-! ### Naturality -/

omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] [T2Space M] in
/-- For an isotopy of orientation-preserving embeddings the figure of the traced strands is the
image of the vertical ribbons under the map that moves each level to its time. -/
theorem figure_trace_eq_figure_mapLevel (hf : IsEmbeddingIsotopy σ U U) :
    (SurfaceDiagram.trace σ hf.contMDiff hf.mapsTo hf.injOn
        (fun t ht p hp => injective_of_det_pos (hf.det_pos t ht p hp)) m).figure =
      ((SurfaceDiagram.verticals m).mapLevel hf isLevelChange_time).figure := by
  have e : ∀ (r : Fin (Nat.card m.pts)) (s : ℝ),
      spaceMapCLM (levelMap σ traced.time id) ((m.enum r).1.1.proj, s)
          (((m.enum r).1.1.snd : ℝ × ℝ).1, ((m.enum r).1.1.snd : ℝ × ℝ).2, 0) =
        traced.framing σ (m.enum r).1.1 s := fun r s =>
    (spaceMapCLM_levelMap_horizontal hf.contMDiff traced.contDiff_time contDiff_id _ _ _).trans rfl
  simp only [SurfaceDiagram.figure, SurfaceDiagram.trace, SurfaceDiagram.mapLevel,
    SurfaceDiagram.mapAcross, SurfaceDiagram.verticals, e]
  exact Prod.ext rfl (congrArg range (funext fun c => c.elim0))

/-- The traced tangles are natural: for a diagram `T` from `A` to `B`, the image of `T` under
`σ 0` followed by the tangle traced on `B` is the tangle traced on `A` followed by the image of
`T` under `σ 1`. -/
theorem traced_natural (hf : IsEmbeddingIsotopy σ U U)
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (T : SurfaceDiagram U A B) :
    homMk k θ (T.map (σ 0) U (hf.contMDiff_apply 0) (hf.mapsTo 0 (left_mem_Icc.2 zero_le_one))
        (hf.injOn 0 (left_mem_Icc.2 zero_le_one)) (hf.det_pos 0 (left_mem_Icc.2 zero_le_one))) ≫
      traced k θ σ hf.contMDiff hf.mapsTo hf.injOn
        (fun t ht p hp => injective_of_det_pos (hf.det_pos t ht p hp)) B =
    traced k θ σ hf.contMDiff hf.mapsTo hf.injOn
        (fun t ht p hp => injective_of_det_pos (hf.det_pos t ht p hp)) A ≫
      homMk k θ (T.map (σ 1) U (hf.contMDiff_apply 1) (hf.mapsTo 1 (right_mem_Icc.2 zero_le_one))
        (hf.injOn 1 (right_mem_Icc.2 zero_le_one))
        (hf.det_pos 1 (right_mem_Icc.2 zero_le_one))) := by
  have e : ∀ X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C,
      traced k θ σ hf.contMDiff hf.mapsTo hf.injOn
        (fun t ht p hp => injective_of_det_pos (hf.det_pos t ht p hp)) X =
      (trackIso k θ hf X).hom :=
    fun X => homMk_eq_of_figure_eq k θ (figure_trace_eq_figure_mapLevel σ X hf).symm
  rw [e A, e B]
  exact homMk_map_comp_track k θ hf T

/-! ### Coefficients in graded lines -/

section Lines

open CategoryTheory.SphericalStructureSanity

variable {G : Type} [CommGroup G] (ϑ : 𝟭 (Ln (ZMod 2) G) ≅ 𝟭 (Ln (ZMod 2) G))

omit [T2Space M] in
/-- With coefficients in the lines graded by a commutative group, over the field with two
elements, the tangle traced out by a smooth isotopy is not the zero morphism. -/
theorem traced_ne_zero_of_lines (n : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U (Ln (ZMod 2) G))
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℝ × M => σ z.1 z.2)) :
    traced (ZMod 2) ϑ σ hσ hU hinj hd n ≠ 0 :=
  homMk_ne_zero_of_weight ϑ _ (SurfaceDiagram.weight_eq_one_of_coupons _ rfl)

end Lines

end SkeinCat

end RibbonGraphB
