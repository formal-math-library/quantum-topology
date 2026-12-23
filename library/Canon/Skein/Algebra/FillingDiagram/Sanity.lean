import Canon.Skein.Algebra.FillingDiagram
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section

open Set Function unitInterval Topology SurfaceFramedLink Kauffman
open scoped Manifold ContDiff

local notation "𝕀" => Ioo (-1 : ℝ) 1

namespace FillingDiagramSanity

/-- The unknot in `ℂ × (-1,1)`, vertically framed, its core the unit circle. -/
def unitKnot : FramedLink (ℂ × 𝕀) where
  ι := Unit
  toFun _ := ⟨fun p => ((1 / 2 + (p.2.2 : ℝ)) • (p.1 : ℂ),
      ⟨(p.2.1 : ℝ) / 2, by linarith [p.2.1.2.1], by linarith [p.2.1.2.2]⟩),
    (by fun_prop : Continuous fun p : Circle × I × I => (1 / 2 + (p.2.2 : ℝ)) • (p.1 : ℂ)).prodMk
      (Continuous.subtype_mk (by fun_prop) _)⟩
  injective := by
    rintro ⟨⟨⟩, θ, s, u⟩ ⟨⟨⟩, θ', s', u'⟩ h
    simp only [ContinuousMap.coe_mk, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h2' : (s : ℝ) / 2 = s' / 2 := congrArg Subtype.val h2
    have hu0 := u.2.1
    have hu0' := u'.2.1
    have hn := congrArg norm h1
    rw [norm_smul, norm_smul, Circle.norm_coe, Circle.norm_coe, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (by linarith)] at hn
    obtain rfl : u = u' := Subtype.ext (by linarith)
    obtain rfl : s = s' := Subtype.ext (by linarith)
    obtain rfl : θ = θ' := Circle.ext (smul_right_injective ℂ (ne_of_gt (by linarith)) h1)
    rfl

/-- The unknot in `ℂ × (-1,0)`, vertically framed, its core the unit circle about `1`. -/
def lowerKnot : FramedLink (ℂ × 𝕀) where
  ι := Unit
  toFun _ := ⟨fun p => (1 + (1 / 2 + (p.2.2 : ℝ)) • (p.1 : ℂ),
      ⟨-(p.2.1 : ℝ) / 2, by linarith [p.2.1.2.2], by linarith [p.2.1.2.1]⟩),
    (by fun_prop :
      Continuous fun p : Circle × I × I => 1 + (1 / 2 + (p.2.2 : ℝ)) • (p.1 : ℂ)).prodMk
      (Continuous.subtype_mk (by fun_prop) _)⟩
  injective := by
    rintro ⟨⟨⟩, θ, s, u⟩ ⟨⟨⟩, θ', s', u'⟩ h
    simp only [ContinuousMap.coe_mk, Prod.mk.injEq, add_right_inj] at h
    obtain ⟨h1, h2⟩ := h
    have h2' : -(s : ℝ) / 2 = -s' / 2 := congrArg Subtype.val h2
    have hu0 := u.2.1
    have hu0' := u'.2.1
    have hn := congrArg norm h1
    rw [norm_smul, norm_smul, Circle.norm_coe, Circle.norm_coe, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (by linarith)] at hn
    obtain rfl : u = u' := Subtype.ext (by linarith)
    obtain rfl : s = s' := Subtype.ext (by linarith)
    obtain rfl : θ = θ' := Circle.ext (smul_right_injective ℂ (ne_of_gt (by linarith)) h1)
    rfl

/-- `m` horizontal circles `Circle × {2k + ½}` in the cylinder `Circle × ℝ`, vertically framed. -/
def levelLink (m : ℕ) : FramedLink ((Circle × ℝ) × 𝕀) where
  ι := Fin m
  toFun k := ⟨fun p => ((p.1, 2 * ((k : ℕ) : ℝ) + (p.2.2 : ℝ)),
      ⟨(p.2.1 : ℝ) / 2, by linarith [p.2.1.2.1], by linarith [p.2.1.2.2]⟩),
    (continuous_fst.prodMk (by fun_prop)).prodMk (Continuous.subtype_mk (by fun_prop) _)⟩
  injective := by
    rintro ⟨k, θ, s, u⟩ ⟨k', θ', s', u'⟩ h
    simp only [ContinuousMap.coe_mk, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, h2⟩, h3⟩ := h
    have h3' : (s : ℝ) / 2 = s' / 2 := congrArg Subtype.val h3
    have := u.2.1; have := u.2.2; have := u'.2.1; have := u'.2.2
    obtain rfl : k = k' := by
      refine Fin.ext (le_antisymm (Nat.le_of_not_lt fun hlt => ?_) (Nat.le_of_not_lt fun hlt => ?_))
      · have : ((k' : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast hlt
        linarith
      · have : ((k : ℕ) : ℝ) + 1 ≤ (k' : ℕ) := by exact_mod_cast hlt
        linarith
    obtain rfl : u = u' := Subtype.ext (by linarith)
    obtain rfl : s = s' := Subtype.ext (by linarith)
    rfl

theorem ribbon_empty {M : Type*} [TopologicalSpace M] : (FramedLink.empty M).ribbon = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨k, _⟩ => Empty.elim k

theorem core_unitKnot (k : unitKnot.ι) (θ : Circle) : core unitKnot k θ = θ := by
  show (1 / 2 + (1 / 2 : ℝ)) • (θ : ℂ) = θ
  norm_num

theorem core_levelLink (k : Fin 1) (θ : Circle) : core (levelLink 1) k θ = (θ, 1 / 2) := by
  rw [Subsingleton.elim k 0]
  show ((θ, 2 * (((0 : Fin 1) : ℕ) : ℝ) + 1 / 2) : Circle × ℝ) = (θ, 1 / 2)
  norm_num

theorem isTrivialCurve_unitKnot (k : unitKnot.ι) : Surface.BoundsDisk (range (core unitKnot k)) := by
  refine ⟨Subtype.val, IsEmbedding.subtypeVal, ?_⟩
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨(w : ℂ), mem_sphere_zero_iff_norm.2 hw⟩, core_unitKnot k _⟩
  · rintro ⟨θ, rfl⟩
    exact ⟨⟨θ, mem_closedBall_zero_iff.2 (Circle.norm_coe θ).le⟩, Circle.norm_coe θ,
      (core_unitKnot k θ).symm⟩

variable {F : Type*} [TopologicalSpace F]

/-- The diagram of the empty link is empty. -/
theorem diagram_empty : diagram (FramedLink.empty (F × 𝕀)) = ∅ :=
  eq_empty_of_forall_notMem fun _ hx => by obtain ⟨k, -⟩ := mem_iUnion.1 hx; exact Empty.elim k

theorem crossings_empty_left (K : FramedLink (F × 𝕀)) :
    crossings (FramedLink.empty (F × 𝕀)) K = ∅ := by
  rw [crossings, diagram_empty, empty_inter]

theorem isResolution_of_crossings_eq_empty {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {IF : ModelWithCorners ℝ E H} [ChartedSpace H F]
    [IsManifold IF ∞ F] [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (F × 𝕀))
    {S S' L : FramedLink (F × 𝕀)} (hc : crossings S S' = ∅) (hL : L.ribbon = S.ribbon ∪ S'.ribbon)
    (s : crossings S S' → Option Smoothing) : IsResolution o S S' s L := by
  have : IsEmpty (crossings S S') := ⟨fun x => by simpa [hc] using x.2⟩
  exact ⟨isEmptyElim, fun i => isEmptyElim i, by rw [hL], fun x => isEmptyElim x⟩

/-- The diagram of the unit-circle unknot is the unit circle (the core, not an edge of the band). -/
theorem diagram_unitKnot : diagram unitKnot = Metric.sphere (0 : ℂ) 1 := by
  ext z
  simp only [diagram, mem_iUnion, mem_range, core_unitKnot, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨-, θ, rfl⟩
    exact Circle.norm_coe θ
  · intro hz
    exact ⟨(), ⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩

/-- The coordinate axes of `ℝ²` cross transversally. -/
theorem isTopologicallyTransverse_axes :
    IsTopologicallyTransverse (range fun t : ℝ => (t, (0 : ℝ)))
      (range fun t : ℝ => ((0 : ℝ), t)) := by
  rintro x ⟨⟨t, rfl⟩, ⟨t', h⟩⟩
  obtain ⟨rfl, -⟩ := Prod.mk.inj h
  exact ⟨Homeomorph.refl _, (Homeomorph.refl _).isOpenEmbedding, rfl, by simp, by simp⟩

/-- A line is not transverse to itself. -/
theorem not_isTopologicallyTransverse_self :
    ¬IsTopologicallyTransverse (range fun t : ℝ => (t, (0 : ℝ)))
      (range fun t : ℝ => (t, (0 : ℝ))) := by
  intro h
  obtain ⟨e, he, -, h1, h2⟩ := h 0 ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
  have hm : e (1, 0) ∈ e '' range (fun t : ℝ => ((0 : ℝ), t)) := by
    rw [← h2, h1]; exact ⟨(1, 0), ⟨1, rfl⟩, rfl⟩
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hm
  have h01 := (Prod.mk.inj (he.injective ht)).1
  norm_num at h01

/-- A set disjoint from `Z` is its own transverse representative (the identity isotopy). -/
theorem isTransverseRepresentative_self_of_disjoint {X Z : Set F} (h : Disjoint X Z) :
    IsTransverseRepresentative X Z X := by
  refine ⟨⟨fun _ => Homeomorph.refl F, continuous_snd, rfl, ⟨∅, isCompact_empty, fun _ _ _ => rfl⟩,
    by simp⟩, fun x hx => ?_⟩
  exact (h.ne_of_mem hx.1 hx.2 rfl).elim

/-- No nonempty set represents `∅`: an isotopy carries `∅` to `∅`. -/
theorem not_isTransverseRepresentative_empty {X' Z : Set F} (h : X'.Nonempty) :
    ¬IsTransverseRepresentative (∅ : Set F) Z X' := by
  rintro ⟨⟨H, -, -, -, hH⟩, -⟩
  rw [image_empty] at hH
  exact h.ne_empty hH.symm

/-- The state of `∅ * K` on its (no) crossings is `K`. -/
theorem isResolution_empty_mul {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {IF : ModelWithCorners ℝ E H} [ChartedSpace H F]
    [IsManifold IF ∞ F] [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (F × 𝕀)) (K : FramedLink (F × 𝕀))
    (s : crossings (FramedLink.empty (F × 𝕀)) K → Smoothing) :
    IsResolution o (FramedLink.empty _) K (some ∘ s) K :=
  isResolution_of_crossings_eq_empty o (crossings_empty_left K)
    (by rw [ribbon_empty, empty_union]) _

/-- `∅ * K` does not resolve to the empty link when `K` is nonempty. -/
theorem not_isResolution_empty_mul_empty {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {IF : ModelWithCorners ℝ E H} [ChartedSpace H F]
    [IsManifold IF ∞ F] [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (F × 𝕀)) (K : FramedLink (F × 𝕀))
    (hK : K.ribbon.Nonempty) (s : crossings (FramedLink.empty (F × 𝕀)) K → Option Smoothing) :
    ¬IsResolution o (FramedLink.empty _) K s (FramedLink.empty _) := by
  rintro ⟨β, -, h, -⟩
  have : IsEmpty (crossings (FramedLink.empty (F × 𝕀)) K) :=
    ⟨fun x => by simpa [crossings_empty_left] using x.2⟩
  rw [iUnion_of_empty, sdiff_empty, sdiff_empty, ribbon_empty, empty_union] at h
  exact hK.ne_empty h.symm

/-- At a smoothed crossing `x` of `S * S'` a resolution `L` has no double point over `x`. -/
theorem isResolution_eq_of_core_eq {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {IF : ModelWithCorners ℝ E H} [ChartedSpace H F]
    [IsManifold IF ∞ F] [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    {o : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (F × 𝕀)} {S S' L : FramedLink (F × 𝕀)}
    {s : crossings S S' → Option Smoothing} (h : IsResolution o S S' s L) (x : crossings S S')
    (hx : s x ≠ none) {k l : L.ι} {θ φ : Circle} (hk : core L k θ = x.1)
    (hl : core L l φ = x.1) : k = l ∧ θ = φ := by
  obtain ⟨β, -, -, hβ⟩ := h
  obtain ⟨-, hc, -, -, hinj, -⟩ := hβ x
  have hmem : x.1 ∈ Prod.fst '' range (β x) := ((hc.symm ▸ mem_singleton x.1 :
    x.1 ∈ crossings S S' ∩ Prod.fst '' range (β x))).2
  have := hinj hx (show uncurry (core L) (k, θ) ∈ _ from hk ▸ hmem)
    (show uncurry (core L) (l, φ) ∈ _ from hl ▸ hmem)
    (show uncurry (core L) (k, θ) = uncurry (core L) (l, φ) from hk.trans hl.symm)
  exact Prod.ext_iff.1 this

/-- A smoothed crossing changes the link: `S ∪ S'` itself is no resolution smoothing a crossing. -/
theorem not_isResolution_of_ribbon_eq {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {IF : ModelWithCorners ℝ E H} [ChartedSpace H F]
    [IsManifold IF ∞ F] [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (F × 𝕀)) {S S' L : FramedLink (F × 𝕀)}
    {s : crossings S S' → Option Smoothing} (x : crossings S S') {m : Smoothing}
    (hx : s x = some m) (hL : L.ribbon = S.ribbon ∪ S'.ribbon) : ¬IsResolution o S S' s L := by
  rintro ⟨β, -, -, hβ⟩
  obtain ⟨-, -, h1, h2, -⟩ := hβ x
  rw [hL, h1, hx] at h2
  let p : SkeinCube := ⟨(0, 0, 1 / 2), ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩⟩
  have hp : p ∈ crossingRibbon := Or.inl ⟨by norm_num [p], by norm_num [p]⟩
  rw [h2] at hp
  cases m <;> simp [Smoothing.ribbon, aSmoothingRibbon, bSmoothingRibbon, p] at hp

/-- `unitKnot * lowerKnot` has a crossing at `e^{iπ/3} = 1/2 + i√3/2`. -/
theorem mem_crossings_unitKnot_lowerKnot :
    (⟨1 / 2, √3 / 2⟩ : ℂ) ∈ crossings unitKnot lowerKnot := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : ∀ a : ℝ, a ^ 2 = 1 / 4 → ‖(⟨a, √3 / 2⟩ : ℂ)‖ = 1 := fun a ha => by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]; nlinarith
  refine ⟨mem_iUnion.2 ⟨(), ⟨⟨_, mem_sphere_zero_iff_norm.2 (hn (1 / 2) (by norm_num))⟩, ?_⟩⟩,
    mem_iUnion.2 ⟨(), ⟨⟨_, mem_sphere_zero_iff_norm.2 (hn (-1 / 2) (by norm_num))⟩, ?_⟩⟩⟩
  · show (1 / 2 + (1 / 2 : ℝ)) • _ = _
    norm_num
  · show 1 + (1 / 2 + (1 / 2 : ℝ)) • _ = _
    apply Complex.ext <;> simp <;> norm_num

/-- The empty diagram is primitive. -/
theorem isPrimitive_empty : IsPrimitive (FramedLink.empty (F × 𝕀)) :=
  ⟨⟨fun k => Empty.elim k, fun p _ _ => Empty.elim p.1, fun k => Empty.elim k⟩,
    fun k => Empty.elim k⟩

/-- Two parallel circles on the cylinder cobound an annulus: not primitive. -/
theorem not_isPrimitive_levelLink : ¬IsPrimitive (levelLink 2) := by
  rintro ⟨-, h⟩
  let e : C(Circle × I, Circle × ℝ) := ⟨fun p => (p.1, 1 / 2 + 2 * (p.2 : ℝ)), by fun_prop⟩
  have he : Injective e := by
    rintro ⟨θ, t⟩ ⟨θ', t'⟩ h'
    simp only [e, ContinuousMap.coe_mk, Prod.mk.injEq] at h'
    obtain ⟨rfl, h'⟩ := h'
    obtain rfl : t = t' := Subtype.ext (by linarith)
    rfl
  refine h (0 : Fin 2) (1 : Fin 2) (show (0 : Fin 2) ≠ 1 by decide)
    ⟨e, (e.continuous.isClosedEmbedding he).isEmbedding, ?_, ?_⟩ <;>
  · congr 1
    funext θ
    simp only [e, ContinuousMap.coe_mk, core, levelLink]
    norm_num

theorem not_isCompact_of_isOpen {s : Set ℂ} (ho : IsOpen s) (hne : s.Nonempty) (hu : s ≠ univ) :
    ¬IsCompact s :=
  fun hc => hu (IsClopen.eq_univ ⟨hc.isClosed, ho⟩ hne)

/-- The empty diagram fills no surface: `F̄` is compact, an open disc or pair of pants is not. -/
theorem not_fills_empty (g : ℕ) (V : Finset (ClosedSurface g)) :
    ¬FiniteTypeSurface.Fills (FramedLink.empty (FiniteTypeSurface g V × 𝕀)) := by
  rintro ⟨-, h⟩
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  let x : ClosedSurface g := Quotient.mk _ ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hP : Subtype.val '' diagram (FramedLink.empty (FiniteTypeSurface g V × 𝕀)) = ∅ := by
    rw [diagram_empty, image_empty]
  have hW : IsCompact (connectedComponentIn
      (Subtype.val '' diagram (FramedLink.empty (FiniteTypeSurface g V × 𝕀)))ᶜ x) := by
    rw [hP, compl_empty, connectedComponentIn_univ]
    exact isClosed_connectedComponent.isCompact
  have := isCompact_iff_compactSpace.1 hW
  rcases h x (by rw [hP]; exact notMem_empty x) _ rfl with ⟨⟨e⟩, -⟩ | ⟨⟨e⟩, -⟩
  · refine not_isCompact_of_isOpen Metric.isOpen_ball ⟨0, Metric.mem_ball_self one_pos⟩ ?_
      (isCompact_iff_compactSpace.2 e.compactSpace)
    intro hu
    have h2 : (2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := hu ▸ mem_univ _
    rw [Metric.mem_ball, dist_zero_right] at h2
    norm_num at h2
  · refine not_isCompact_of_isOpen (Set.toFinite _).isClosed.isOpen_compl ⟨2, by norm_num⟩ ?_
      (isCompact_iff_compactSpace.2 e.compactSpace)
    intro hu
    have h0 : (0 : ℂ) ∈ ({0, 1}ᶜ : Set ℂ) := hu ▸ mem_univ _
    exact h0 (mem_insert 0 _)

/-- On a closed surface a filling diagram cuts out only pairs of pants (no punctured discs). -/
theorem fills_closed_pants {g : ℕ} (L : FramedLink (FiniteTypeSurface g ∅ × 𝕀))
    (h : FiniteTypeSurface.Fills L) (x : ClosedSurface g) (hx : x ∉ Subtype.val '' diagram L) :
    Nonempty (connectedComponentIn (Subtype.val '' diagram L)ᶜ x ≃ₜ ({0, 1}ᶜ : Set ℂ)) := by
  rcases h.2 x hx _ rfl with ⟨-, h1⟩ | ⟨h2, -⟩
  · simp at h1
  · exact h2

/-- The dual graph of the empty diagram on `ℂ` has the single vertex `ℂ`. -/
theorem dualGraph_empty_vertexSet : (dualGraph (FramedLink.empty (ℂ × 𝕀))).vertexSet = {univ} := by
  ext W
  constructor
  · rintro ⟨x, -, rfl⟩
    rw [diagram_empty, compl_empty, connectedComponentIn_univ,
      PreconnectedSpace.connectedComponent_eq_univ]
    rfl
  · rintro rfl
    refine ⟨0, by rw [diagram_empty]; exact notMem_empty 0, ?_⟩
    rw [diagram_empty, compl_empty, connectedComponentIn_univ,
      PreconnectedSpace.connectedComponent_eq_univ]

/-- Cutting the cylinder along one horizontal circle: its edge joins the two distinct halves. -/
theorem dualGraph_levelLink_isLink :
    (dualGraph (levelLink 1)).IsLink (0 : Fin 1) (univ ×ˢ Ioi (1 / 2)) (univ ×ˢ Iio (1 / 2)) := by
  have hPc : (diagram (levelLink 1))ᶜ = univ ×ˢ Ioi (1 / 2 : ℝ) ∪ univ ×ˢ Iio (1 / 2) := by
    ext ⟨θ, y⟩
    simp only [mem_compl_iff, mem_union, mem_prod, mem_univ, true_and, mem_Ioi, mem_Iio]
    constructor
    · intro h
      rcases lt_trichotomy (1 / 2 : ℝ) y with h' | rfl | h'
      · exact Or.inl h'
      · exact (h (by unfold diagram; exact mem_iUnion.2 ⟨(0 : Fin 1), θ, core_levelLink 0 θ⟩)).elim
      · exact Or.inr h'
    · rintro h hm
      unfold diagram at hm
      obtain ⟨k, θ', hk⟩ := mem_iUnion.1 hm
      rw [core_levelLink k θ'] at hk
      have : (1 / 2 : ℝ) = y := (Prod.mk.inj hk).2
      rcases h with h | h <;> linarith
  have hdisj : Disjoint (univ ×ˢ Ioi (1 / 2 : ℝ) : Set (Circle × ℝ)) (univ ×ˢ Iio (1 / 2)) :=
    Set.disjoint_left.2 fun p h1 h2 => lt_asymm (mem_Ioi.1 h1.2) (mem_Iio.1 h2.2)
  have key : ∀ U D : Set (Circle × ℝ), IsOpen U → IsOpen D → Disjoint U D → IsPreconnected U →
      (diagram (levelLink 1))ᶜ = U ∪ D → ∀ x ∈ U,
        connectedComponentIn (diagram (levelLink 1))ᶜ x = U := by
    intro U D hU hD hUD hc h x hx
    refine Subset.antisymm ?_
      (hc.subset_connectedComponentIn hx (by rw [h]; exact subset_union_left))
    rcases (isPreconnected_connectedComponentIn (x := x)
      (F := (diagram (levelLink 1))ᶜ)).subset_or_subset hU hD hUD
      (by rw [← h]; exact connectedComponentIn_subset _ _) with h' | h'
    · exact h'
    · exact (hUD.ne_of_mem hx (h' (mem_connectedComponentIn (by rw [h]; exact Or.inl hx))) rfl).elim
  have hU := key _ _ (isOpen_univ.prod isOpen_Ioi) (isOpen_univ.prod isOpen_Iio) hdisj
    (isPreconnected_univ.prod isPreconnected_Ioi) hPc
  have hD := key _ _ (isOpen_univ.prod isOpen_Iio) (isOpen_univ.prod isOpen_Ioi) hdisj.symm
    (isPreconnected_univ.prod isPreconnected_Iio) (hPc.trans (union_comm _ _))
  have hmem : ∀ y : ℝ, y ≠ 1 / 2 → ((1 : Circle), y) ∉ diagram (levelLink 1) := by
    intro y hy hm
    have : ((1 : Circle), y) ∈ (diagram (levelLink 1))ᶜ → False := fun h => h hm
    rw [hPc] at this
    rcases lt_or_gt_of_ne hy with h | h
    · exact this (Or.inr ⟨mem_univ _, h⟩)
    · exact this (Or.inl ⟨mem_univ _, h⟩)
  simp only [dualGraph]
  ext W
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, -⟩
    have hx' : x ∈ univ ×ˢ Ioi (1 / 2 : ℝ) ∪ univ ×ˢ Iio (1 / 2) := hPc ▸ hx
    rcases hx' with hx' | hx'
    · exact Or.inl (hU x hx')
    · exact Or.inr (hD x hx')
  · have hc : ((1 : Circle), (1 / 2 : ℝ)) ∈ range (core (levelLink 1) (0 : Fin 1)) :=
      ⟨1, core_levelLink 0 1⟩
    rintro (rfl | rfl)
    · refine ⟨⟨((1 : Circle), 1), hmem 1 (by norm_num), (hU _ ⟨mem_univ _, by norm_num⟩).symm⟩,
        _, ?_, hc⟩
      rw [closure_prod_eq, closure_univ, closure_Ioi]
      exact ⟨mem_univ _, mem_Ici.2 le_rfl⟩
    · refine ⟨⟨((1 : Circle), 0), hmem 0 (by norm_num), (hD _ ⟨mem_univ _, by norm_num⟩).symm⟩,
        _, ?_, hc⟩
      rw [closure_prod_eq, closure_univ, closure_Iio]
      exact ⟨mem_univ _, mem_Iic.2 le_rfl⟩

/-- The one-edge tree on `{false, true}` rooted at `false`. -/
def bananaTree : (Graph.banana false true (univ : Set Unit)).RootedSpanningTree where
  root := false
  parent _ := false
  parentEdge _ := ()
  root_valence := ⟨(), by ext e; simp, by simp⟩
  isLink v _ hne := by cases v <;> simp_all
  reaches _ _ := ⟨1, rfl⟩

/-- The leaf of the one-edge tree is the non-root end. -/
theorem bananaTree_leaves : bananaTree.leaves = {true} := by
  ext v
  cases v <;> simp [Graph.RootedSpanningTree.leaves, bananaTree]

/-- A vertex whose only edge is a loop is no root: the bouquet has no maximal rooted tree. -/
theorem isEmpty_rootedSpanningTree_bouquet :
    IsEmpty (Graph.bouquet () (univ : Set Unit)).RootedSpanningTree := by
  refine ⟨fun T => ?_⟩
  obtain ⟨e, -, hl⟩ := T.root_valence
  exact hl (by simp)

/-- The triangle: the edge `e` joins the vertices `e` and `e + 1`. -/
def triangle : Graph (Fin 3) (Fin 3) where
  vertexSet := univ
  IsLink e x y := s(x, y) = s(e, e + 1)
  isLink_symm _ _ := ⟨fun _ _ h => Sym2.eq_swap.trans h⟩
  eq_or_eq_of_isLink_of_isLink := by decide
  left_mem_of_isLink _ _ _ _ := mem_univ _

/-- Two edges end at every vertex of the triangle, so none can be the root. -/
theorem isEmpty_rootedSpanningTree_triangle : IsEmpty triangle.RootedSpanningTree := by
  refine ⟨fun T => ?_⟩
  obtain ⟨e, he, -⟩ := T.root_valence
  have h1 : T.root ∈ {e' | triangle.Inc e' T.root} := ⟨T.root + 1, rfl⟩
  have h2 : T.root - 1 ∈ {e' | triangle.Inc e' T.root} :=
    ⟨T.root - 1, show s(_, _) = s(_, T.root - 1 + 1) by rw [sub_add_cancel]; exact Sym2.eq_swap⟩
  rw [he, mem_singleton_iff] at h1 h2
  have h3 := h1.trans h2.symm
  revert h3
  generalize T.root = r
  revert r
  decide

/-- The edge `[0, ∞]` of the resolvent tree joins `[0, ∞]` to its parent `[0]` (not to `[∞]`). -/
theorem resolventTree_isLink :
    (resolventTree 2).IsLink [.zero, .infty] [.zero, .infty] [.zero] :=
  ⟨List.cons_ne_nil _ _, by simp, rfl⟩

/-- The leaf `[s (c 0), …, s (c (n-1))]` of the resolvent tree is the state `s`. -/
theorem isResolvent_ofFn_iff {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {IF : ModelWithCorners ℝ E H} [ChartedSpace H F]
    [IsManifold IF ∞ F] [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (F × 𝕀)) {S S' : FramedLink (F × 𝕀)} {n : ℕ}
    (c : Fin n ≃ crossings S S') (s : crossings S S' → Smoothing) (L : FramedLink (F × 𝕀)) :
    IsResolvent o S S' c (List.ofFn (s ∘ c)) L ↔ IsResolution o S S' (some ∘ s) L := by
  unfold IsResolvent
  congr! 1
  funext x
  simp

/-- Every state descends from the resolvent smoothing only the first crossing as it does. -/
theorem isDescendant_head {S S' : FramedLink (F × 𝕀)} {m : ℕ} (c : Fin (m + 1) ≃ crossings S S')
    (s : crossings S S' → Smoothing) : IsDescendant c s [s (c 0)] := by
  show [s (c 0)] <+: List.ofFn (s ∘ c)
  rw [List.ofFn_succ]
  exact List.prefix_append [_] _

/-- `ℂ` has real dimension `2` (the standing dimension binder of a surface). -/
instance fillingDiagramSanity_fact_finrank_real_complex : Fact (Module.finrank ℝ ℂ = 2) :=
  ⟨Complex.finrank_real_complex⟩

theorem card_isTrivialCurve_unitKnot :
    Nat.card {k : unitKnot.ι // Surface.BoundsDisk (range (core unitKnot k))} = 1 :=
  Nat.card_eq_one_iff_exists.2 ⟨⟨(), isTrivialCurve_unitKnot ()⟩, fun ⟨(), _⟩ => rfl⟩

/-- `K * ∅ = (-A² - A⁻²) [∅]` for the trivial unknot `K`: its one trivial curve is deleted. -/
theorem isProductExpansion_unitKnot (o : ManifoldOrientation (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × 𝕀))
    (R : Type*) [CommRing R] (A : Rˣ) : IsProductExpansion o R A unitKnot (FramedLink.empty _)
      ((-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • Finsupp.single (Quot.mk _ (FramedLink.empty _)) 1) := by
  have hc : crossings unitKnot (FramedLink.empty (ℂ × 𝕀)) = ∅ := by
    rw [crossings, diagram_empty, inter_empty]
  have : IsEmpty (crossings unitKnot (FramedLink.empty (ℂ × 𝕀))) :=
    ⟨fun x => by simpa [hc] using x.2⟩
  have h0 (f : crossings unitKnot (FramedLink.empty (ℂ × 𝕀)) → Smoothing) (b : Smoothing) :
      Nat.card {c // f c = b} = 0 := @Nat.card_of_isEmpty _ ⟨fun c => isEmptyElim c.1⟩
  refine ⟨?_, by rw [ribbon_empty]; exact fun _ h => absurd h (notMem_empty _),
    by rw [hc]; exact finite_empty, fun _ => unitKnot, fun _ => FramedLink.empty _,
    fun s => ⟨isResolution_of_crossings_eq_empty o hc (by rw [ribbon_empty, union_empty]) _, ?_⟩,
    ?_⟩
  · rintro p ⟨k, θ, u, rfl⟩
    show (0 : ℝ) < (1 + 2 * (u : ℝ)) / 4 / 2
    have := u.2.1
    linarith
  · rw [ribbon_empty]
    exact (eq_empty_of_forall_notMem fun p hp => by
      obtain ⟨k, θ, u, hk, _⟩ := hp; exact hk (isTrivialCurve_unitKnot k)).symm
  · simp only [finsum_unique, card_isTrivialCurve_unitKnot, h0]
    simp

/-- `∅ * ∅ = [∅]`: one state, no trivial curves, coefficient `1`. -/
theorem isProductExpansion_empty {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {IF : ModelWithCorners ℝ E H} [ChartedSpace H F]
    [IsManifold IF ∞ F] [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (F × 𝕀)) (R : Type*) [CommRing R]
    (A : Rˣ) : IsProductExpansion o R A (FramedLink.empty _) (FramedLink.empty _)
      (Finsupp.single (Quot.mk _ (FramedLink.empty (F × 𝕀))) 1) := by
  have hc := crossings_empty_left (FramedLink.empty (F × 𝕀))
  have : IsEmpty (crossings (FramedLink.empty (F × 𝕀)) (FramedLink.empty (F × 𝕀))) :=
    ⟨fun x => by simpa [hc] using x.2⟩
  have h0 (f : crossings (FramedLink.empty (F × 𝕀)) (FramedLink.empty (F × 𝕀)) → Smoothing)
      (b : Smoothing) : Nat.card {c // f c = b} = 0 :=
    @Nat.card_of_isEmpty _ ⟨fun c => isEmptyElim c.1⟩
  have ht : Nat.card {k : (FramedLink.empty (F × 𝕀)).ι //
      Surface.BoundsDisk (range (core (FramedLink.empty (F × 𝕀)) k))} = 0 :=
    @Nat.card_of_isEmpty _ ⟨fun k => Empty.elim k.1⟩
  refine ⟨by rw [ribbon_empty]; exact fun _ h => absurd h (notMem_empty _),
    by rw [ribbon_empty]; exact fun _ h => absurd h (notMem_empty _),
    by rw [hc]; exact finite_empty, fun _ => FramedLink.empty _, fun _ => FramedLink.empty _,
    fun s => ⟨isResolution_of_crossings_eq_empty o hc (by rw [ribbon_empty, union_empty]) _, ?_⟩,
    ?_⟩
  · rw [ribbon_empty]
    exact (eq_empty_of_forall_notMem fun p hp => by obtain ⟨k, _⟩ := hp; exact Empty.elim k).symm
  · simp only [finsum_unique, ht, h0]
    simp

/-- The ends of the edges of the dual graph of the `Σ_{1,2}` filling diagram. -/
def pantsEnds (e : Fin 4) : Fin 4 × Fin 4 :=
  if e = 0 then (0, 1) else if e = 3 then (2, 3) else (1, 2)

/-- The dual graph of a filling diagram of the twice-punctured torus: two monovalent vertices
`0, 3` (punctured discs) and two trivalent vertices `1, 2` (pants) joined by the two edges `1, 2`.
Catalogue: qt-con-dual-1-complex-of-a-filling-diagram. -/
def pantsDual : Graph (Fin 4) (Fin 4) where
  vertexSet := univ
  IsLink e x y := (x, y) = pantsEnds e ∨ (y, x) = pantsEnds e
  isLink_symm _ _ := ⟨fun _ _ h => h.symm⟩
  eq_or_eq_of_isLink_of_isLink e x y v w h h' := by
    rcases h with h | h <;> rcases h' with h' | h' <;> rw [← h', Prod.mk.injEq] at h
    · exact Or.inl h.1
    · exact Or.inr h.1
    · exact Or.inr h.2
    · exact Or.inl h.2
  left_mem_of_isLink _ _ _ _ := mem_univ _

@[simp] theorem pantsDual_isLink (e x y : Fin 4) :
    pantsDual.IsLink e x y ↔ (x, y) = pantsEnds e ∨ (y, x) = pantsEnds e := Iff.rfl

/-- The next vertex toward the root `0` along the path `3 → 2 → 1 → 0`. -/
def pantsParent (v : Fin 4) : Fin 4 := if v = 3 then 2 else if v = 2 then 1 else 0

/-- The tree edge from `v` toward the root: `c₂` from `3`, `a` from `2`, `c₁` from `1`. -/
def pantsParentEdge (v : Fin 4) : Fin 4 := if v = 3 then 3 else if v = 2 then 1 else 0

theorem pantsParent_isLink : ∀ v : Fin 4, v ≠ 0 →
    ((v, pantsParent v) = pantsEnds (pantsParentEdge v) ∨
      (pantsParent v, v) = pantsEnds (pantsParentEdge v)) ∧ pantsParent v ≠ v := by
  decide

theorem pantsParent_iterate : ∀ v : Fin 4, pantsParent^[3] v = 0 := by decide

theorem pantsDual_inc_zero :
    ∀ e : Fin 4, (∃ y, (0, y) = pantsEnds e ∨ (y, 0) = pantsEnds e) ↔ e = 0 := by
  decide

/-- The maximal tree of the dual graph `pantsDual` of the `Σ_{1,2}` filling diagram, rooted at
the monovalent vertex `0` (a once-punctured disc) and oriented toward it: the path `3 → 2 → 1 → 0`
on the tree edges `c₂, a, c₁`; the edge `a'` is left out. AF p. 18-19 and Figure 7.
Catalogue: qt-con-maximal-rooted-tree-of-the-dual-complex. -/
def pantsTree : pantsDual.RootedSpanningTree where
  root := 0
  parent := pantsParent
  parentEdge := pantsParentEdge
  root_valence := ⟨0, Set.ext fun e => by
    rw [mem_singleton_iff]
    exact pantsDual_inc_zero e,
    fun h => absurd (show (0, 0) = pantsEnds 0 ∨ (0, 0) = pantsEnds 0 from h) (by decide)⟩
  isLink v _ hv := pantsParent_isLink v hv
  reaches v _ := ⟨3, pantsParent_iterate v⟩

/-- The tree's only leaf is the other punctured disc `3`: the tree is the path `3 → 2 → 1 → 0`. -/
theorem pantsTree_leaves : pantsTree.leaves = {3} := by
  ext v
  rw [mem_singleton_iff]
  show (v ∈ (univ : Set (Fin 4)) ∧ v ≠ 0 ∧
    ∀ w ∈ (univ : Set (Fin 4)), w ≠ 0 → pantsParent w ≠ v) ↔ v = 3
  simp only [mem_univ, true_and, true_implies]
  revert v
  decide

/-- The edge `a' = 2` of the dual graph is no tree edge: the tree is a proper subgraph. -/
theorem pantsTree_parentEdge_ne_two : ∀ v, pantsTree.parentEdge v ≠ 2 := by decide

/-- `a'` is nevertheless an edge of the dual graph, joining the two pants `1` and `2`. -/
theorem pantsDual_isLink_two : pantsDual.IsLink 2 1 2 := Or.inl (by decide)

/-- Agreement: `Submodule.span Rᵐᵒᵖ X` is the right ideal `XR` generated by `X ⊆ R`,
the smallest additive subgroup of `R` containing `X` and closed under right multiplication.
Catalogue: qt-not-right-ideal-generated-by-a-set. -/
theorem rightIdeal_span_agreement {R : Type*} [Ring R] (X : Set R) (x : R) :
    x ∈ Submodule.span Rᵐᵒᵖ X ↔
      ∀ H : AddSubgroup R, X ⊆ H → (∀ a ∈ H, ∀ r : R, a * r ∈ H) → x ∈ H := by
  constructor
  · intro hx H hXH hH
    let J : Submodule Rᵐᵒᵖ R :=
      { H.toAddSubmonoid with
        smul_mem' := fun r {a} ha => by
          rw [← MulOpposite.op_unop r, op_smul_eq_mul]
          exact hH a ha _ }
    exact (Submodule.span_le (p := J)).2 hXH hx
  · intro h
    refine h (Submodule.span Rᵐᵒᵖ X).toAddSubgroup Submodule.subset_span fun a ha r => ?_
    rw [← op_smul_eq_mul]
    exact Submodule.smul_mem _ _ ha

/-- `Submodule.span Rᵐᵒᵖ X` consists of the finite sums `∑ xᵢ * rᵢ` with `xᵢ ∈ X`, `rᵢ ∈ R`:
the elements of the right ideal `XR`. Catalogue: qt-not-right-ideal-generated-by-a-set. -/
theorem rightIdeal_span_sum_agreement {R : Type*} [Ring R] (X : Set R) (x : R) :
    x ∈ Submodule.span Rᵐᵒᵖ X ↔
      ∃ (n : ℕ) (g : Fin n → X) (r : Fin n → R), ∑ i, (g i : R) * r i = x := by
  rw [Submodule.mem_span_set']
  constructor
  · rintro ⟨n, f, g, rfl⟩
    exact ⟨n, g, fun i => (f i).unop, rfl⟩
  · rintro ⟨n, g, r, rfl⟩
    exact ⟨n, fun i => MulOpposite.op (r i), g, rfl⟩

/-- Agreement: for `U ⊆ ℤ^r`, `AddSubgroup.closure U` is the `ℤ`-span `Ū` of `U`, the
set of finite integer combinations `∑ cᵢ • uᵢ` with `uᵢ ∈ U`.
Catalogue: qt-not-z-span-notation-for-a-subset-of-z-r. -/
theorem zSpan_closure_agreement {r : ℕ} (U : Set (Fin r → ℤ)) (x : Fin r → ℤ) :
    x ∈ AddSubgroup.closure U ↔
      ∃ (n : ℕ) (c : Fin n → ℤ) (u : Fin n → U), ∑ i, c i • (u i : Fin r → ℤ) = x := by
  rw [← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup]
  exact Submodule.mem_span_set'

namespace Clasp

instance fact2 : Fact (Module.finrank ℝ (ℝ × ℝ) = 2) := ⟨by simp⟩

abbrev M : Type := (ℝ × ℝ) × Ioo (-1 : ℝ) 1

abbrev IM : ModelWithCorners ℝ ((ℝ × ℝ) × ℝ) (ModelProd (ℝ × ℝ) ℝ) := (𝓘(ℝ, ℝ × ℝ)).prod 𝓘(ℝ, ℝ)

theorem extChart_eq (x y : M) : extChartAt IM x = extChartAt IM y := by
  rw [extChartAt_prod, extChartAt_prod]
  rfl

theorem extChart_apply (x y : M) : extChartAt IM x y = (y.1, (y.2 : ℝ)) := by
  rw [extChartAt_prod]
  rfl

/-- The derivative of the charts: `(x, y, z) ↦ ((x, y), z / 2)`. -/
def eLin : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ((ℝ × ℝ) × ℝ) where
  toFun p := ((p.1, p.2.1), p.2.2 / 2)
  invFun q := (q.1.1, q.1.2, 2 * q.2)
  map_add' p q := by ext <;> simp [add_div]
  map_smul' c p := by ext <;> simp [mul_div_assoc]
  left_inv p := by ext <;> simp; ring
  right_inv q := by ext <;> simp

/-- The orientation of the model space carried by `eLin` from the standard ball. -/
def wOr : Orientation ℝ ((ℝ × ℝ) × ℝ) (Fin (Module.finrank ℝ ((ℝ × ℝ) × ℝ))) :=
  Orientation.reindex ℝ ((ℝ × ℝ) × ℝ) (finCongr (Fact.out : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = 3)).symm
    (Orientation.map (Fin 3) eLin Canon.Skein.StandardBall.orientation)

/-- The orientation of the thickened plane. -/
def oM : ManifoldOrientation IM M := ManifoldOrientation.ofSingleChart extChart_eq wOr

theorem clamp_mem (z : ℝ) : max (-(9 / 10 : ℝ)) (min (9 / 10) z) ∈ Ioo (-1 : ℝ) 1 := by
  constructor
  · exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  · exact max_lt (by norm_num) (lt_of_le_of_lt (min_le_left _ _) (by norm_num))

/-- The chart `(x, y, z) ↦ ((x₀ + x, y), z / 2)` on all of `ℝ³` (the height clamped far from the cube). -/
def chartT (x₀ : ℝ) (p : ℝ × ℝ × ℝ) : M :=
  ((x₀ + p.1, p.2.1), ⟨max (-(9 / 10 : ℝ)) (min (9 / 10) (p.2.2 / 2)), clamp_mem _⟩)

theorem cube_bds (p : SkeinCube) : (-1 ≤ p.1.1 ∧ p.1.1 ≤ 1) ∧ (-1 ≤ p.1.2.1 ∧ p.1.2.1 ≤ 1) ∧
    (-1 ≤ p.1.2.2 ∧ p.1.2.2 ≤ 1) := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := p.2
  exact ⟨⟨h1, h4⟩, ⟨h2, h5⟩, ⟨h3, h6⟩⟩

/-- The cube chart `(x, y, z) ↦ ((x₀ + x, y), z / 2)`. -/
def chartβ (x₀ : ℝ) : C(SkeinCube, M) :=
  ⟨fun p => ((x₀ + p.1.1, p.1.2.1), ⟨p.1.2.2 / 2, by
    have := cube_bds p
    constructor <;> linarith [this.2.2.1, this.2.2.2]⟩), by fun_prop⟩

/-- The translated, vertically halved cube is an oriented cube chart of `M`. -/
theorem chart_mem (x₀ : ℝ) : chartβ x₀ ∈ SkeinCube.orientedCharts oM := by
  have hU : ∀ p : ℝ × ℝ × ℝ, p.2.2 ∈ Ioo (-(9 / 5) : ℝ) (9 / 5) →
      max (-(9 / 10 : ℝ)) (min (9 / 10) (p.2.2 / 2)) = p.2.2 / 2 := by
    intro p hp
    rw [min_eq_right (by linarith [hp.2]), max_eq_right (by linarith [hp.1])]
  have hopen : IsOpen {p : ℝ × ℝ × ℝ | p.2.2 ∈ Ioo (-(9 / 5) : ℝ) (9 / 5)} :=
    isOpen_Ioo.preimage (by fun_prop)
  refine ⟨inferInstance, {p : ℝ × ℝ × ℝ | p.2.2 ∈ Ioo (-(9 / 5) : ℝ) (9 / 5)}, chartT x₀, hopen, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    have h := q.2.2.2
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · rw [contMDiffOn_iff_target]
    refine ⟨?_, fun y => ?_⟩
    · apply Continuous.continuousOn
      unfold chartT
      fun_prop
    · rw [contMDiffOn_iff_contDiffOn]
      have : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => ((x₀ + p.1, p.2.1), p.2.2 / 2))
          ({p : ℝ × ℝ × ℝ | p.2.2 ∈ Ioo (-(9 / 5) : ℝ) (9 / 5)} ∩
            chartT x₀ ⁻¹' (extChartAt IM y).source) := by
        apply ContDiff.contDiffOn
        fun_prop
      refine this.congr ?_
      intro p hp
      simp only [Function.comp_apply, extChart_apply, chartT]
      rw [hU p hp.1]
  · intro p hp q hq h
    simp only [chartT, Prod.mk.injEq, Subtype.mk.injEq] at h
    rw [hU p hp, hU q hq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine Prod.ext (by linarith) (Prod.ext h2 (by linarith))
  · intro p hp
    refine ⟨eLin.toContinuousLinearEquiv, ?_, ?_⟩
    · have h1 : (fun y => extChartAt IM (chartT x₀ p) (chartT x₀ y)) =ᶠ[𝓝 p]
          fun y => ((x₀, 0), (0:ℝ)) + eLin.toContinuousLinearEquiv y := by
        filter_upwards [hopen.mem_nhds hp] with y hy
        simp only [extChart_apply, chartT]
        rw [hU y hy]
        ext <;> simp [eLin]
      rw [h1.fderiv_eq]
      rw [fderiv_const_add]
      exact (ContinuousLinearMap.fderiv _).symm
    · show Orientation.map (Fin 3) eLin _ = _
      simp only [oM, ManifoldOrientation.ofSingleChart, wOr]
      rw [← Orientation.reindex_symm]
      exact (Equiv.apply_symm_apply _ _).symm
  · intro q
    simp only [chartβ, chartT, ContinuousMap.comp_apply, ContinuousMap.coe_mk, SkeinCube.ofStandardBall]
    have h := q.2.2.2
    have h2 := hU ((q.1 : ℝ), (q.2.1 : ℝ), (q.2.2 : ℝ)) ⟨by linarith [h.1], by linarith [h.2]⟩
    exact Prod.ext rfl (Subtype.ext h2.symm)

def cm (θ : Circle) : ℝ := max |(θ : ℂ).re| |(θ : ℂ).im|
def cx (θ : Circle) : ℝ := (θ : ℂ).re / cm θ
def cy (θ : Circle) : ℝ := (θ : ℂ).im / cm θ

theorem circ_sq (θ : Circle) : (θ : ℂ).re ^ 2 + (θ : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe θ
  rw [Complex.normSq_apply] at h
  nlinarith [h]

theorem cm_pos (θ : Circle) : 0 < cm θ := by
  have h := circ_sq θ
  unfold cm
  by_contra hc
  have h1 : |(θ : ℂ).re| ≤ 0 := le_trans (le_max_left _ _) (not_lt.1 hc)
  have h2 : |(θ : ℂ).im| ≤ 0 := le_trans (le_max_right _ _) (not_lt.1 hc)
  have h3 : (θ : ℂ).re = 0 := abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _))
  have h4 : (θ : ℂ).im = 0 := abs_eq_zero.1 (le_antisymm h2 (abs_nonneg _))
  rw [h3, h4] at h
  norm_num at h

theorem continuous_cm : Continuous cm := by
  unfold cm
  fun_prop

theorem continuous_cx : Continuous cx := by
  unfold cx
  exact (Complex.continuous_re.comp continuous_subtype_val).div continuous_cm fun θ => (cm_pos θ).ne'

theorem continuous_cy : Continuous cy := by
  unfold cy
  exact (Complex.continuous_im.comp continuous_subtype_val).div continuous_cm fun θ => (cm_pos θ).ne'

theorem cxy_max (θ : Circle) : max |cx θ| |cy θ| = 1 := by
  unfold cx cy
  rw [abs_div, abs_div, abs_of_pos (cm_pos θ), max_div_div_right (cm_pos θ).le]
  exact div_self (cm_pos θ).ne'

theorem cxy_inj {θ θ' : Circle} (h1 : cx θ = cx θ') (h2 : cy θ = cy θ') : θ = θ' := by
  have hm := cm_pos θ
  have hm' := cm_pos θ'
  unfold cx at h1
  unfold cy at h2
  rw [div_eq_div_iff hm.ne' hm'.ne'] at h1 h2
  have e := circ_sq θ
  have e' := circ_sq θ'
  have h3 : cm θ' ^ 2 = cm θ ^ 2 := by
    have : (cm θ') ^ 2 * ((θ : ℂ).re ^ 2 + (θ : ℂ).im ^ 2) =
        (cm θ) ^ 2 * ((θ' : ℂ).re ^ 2 + (θ' : ℂ).im ^ 2) := by
      linear_combination ((θ : ℂ).re * cm θ' + (θ' : ℂ).re * cm θ) * h1 +
        ((θ : ℂ).im * cm θ' + (θ' : ℂ).im * cm θ) * h2
    rw [e, e'] at this
    linarith
  have h4 : cm θ' = cm θ := by
    nlinarith [h3, hm, hm']
  rw [h4] at h1 h2
  apply Circle.ext
  apply Complex.ext
  · exact mul_right_cancel₀ hm.ne' h1
  · exact mul_right_cancel₀ hm.ne' h2

theorem cxy_surj {u v : ℝ} (h : max |u| |v| = 1) : ∃ θ : Circle, cx θ = u ∧ cy θ = v := by
  have hn : 0 < u ^ 2 + v ^ 2 := by
    rcases max_cases |u| |v| with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1] at h
      have : u ^ 2 = 1 := by rw [← sq_abs, h]; norm_num
      nlinarith [sq_nonneg v]
    · rw [h1] at h
      have : v ^ 2 = 1 := by rw [← sq_abs, h]; norm_num
      nlinarith [sq_nonneg u]
  obtain ⟨n, hn_def⟩ : ∃ n, n = Real.sqrt (u ^ 2 + v ^ 2) := ⟨_, rfl⟩
  have hs : 0 < n := hn_def ▸ Real.sqrt_pos.2 hn
  have hnn : n ^ 2 = u ^ 2 + v ^ 2 := hn_def ▸ Real.sq_sqrt hn.le
  have hz : (⟨u / n, v / n⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
    apply mem_sphere_zero_iff_norm.2
    rw [Complex.norm_def, Complex.normSq_apply]
    have : u / n * (u / n) + v / n * (v / n) = 1 := by
      field_simp
      nlinarith [hnn]
    show Real.sqrt (u / n * (u / n) + v / n * (v / n)) = 1
    rw [this, Real.sqrt_one]
  have hmax : max |u / n| |v / n| = 1 / n := by
    rw [abs_div, abs_div, abs_of_pos hs, max_div_div_right hs.le, h]
  refine ⟨⟨_, hz⟩, ?_, ?_⟩
  · show u / n / max |u / n| |v / n| = u
    rw [hmax]
    field_simp
  · show v / n / max |u / n| |v / n| = v
    rw [hmax]
    field_simp

def aF (X : ℝ) : ℝ := max 0 (min 1 ((5 / 2 - |X|) / 2))
def tent (t : ℝ) : ℝ := max 0 ((1 - |t|) / 2)
def hF (X : ℝ) : ℝ := tent (X + 3 / 2) - tent (X - 3 / 2)
def psi (Y : ℝ) : ℝ := max 0 (min 1 (Y + 2))
def shY (X Y : ℝ) : ℝ := Y + min (aF X) (psi Y)
def shZ (X Y : ℝ) : ℝ := max (-(psi Y)) (min (psi Y) (hF X)) / 2

theorem aF_nonneg (X : ℝ) : 0 ≤ aF X := le_max_left _ _

theorem aF_le_one (X : ℝ) : aF X ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem aF_neg (X : ℝ) : aF (-X) = aF X := by unfold aF; rw [abs_neg]

theorem aF_eq_zero {X : ℝ} (h : 5 / 2 ≤ |X|) : aF X = 0 := by
  unfold aF
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

theorem aF_eq_one {X : ℝ} (h : |X| ≤ 1 / 2) : aF X = 1 := by
  unfold aF
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

theorem aF_mid {X : ℝ} (h1 : 1 / 2 ≤ |X|) (h2 : |X| ≤ 5 / 2) : aF X = (5 / 2 - |X|) / 2 := by
  unfold aF
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

theorem tent_nonneg (t : ℝ) : 0 ≤ tent t := le_max_left _ _

theorem tent_le (t : ℝ) : tent t ≤ 1 / 2 := max_le (by norm_num) (by linarith [abs_nonneg t])

theorem tent_neg (t : ℝ) : tent (-t) = tent t := by unfold tent; rw [abs_neg]

theorem tent_eq_zero {t : ℝ} (h : 1 ≤ |t|) : tent t = 0 := by
  unfold tent
  rw [max_eq_left (by linarith)]

theorem tent_eq {t : ℝ} (h : |t| ≤ 1) : tent t = (1 - |t|) / 2 := by
  unfold tent
  rw [max_eq_right (by linarith)]

theorem hF_neg (X : ℝ) : hF (-X) = -hF X := by
  unfold hF
  rw [show -X + 3 / 2 = -(X - 3 / 2) by ring, show -X - 3 / 2 = -(X + 3 / 2) by ring, tent_neg, tent_neg]
  ring

theorem hF_abs_le (X : ℝ) : |hF X| ≤ 1 / 2 := by
  unfold hF
  rw [abs_le]
  constructor <;> linarith [tent_nonneg (X + 3 / 2), tent_nonneg (X - 3 / 2), tent_le (X + 3 / 2), tent_le (X - 3 / 2)]

theorem hF_eq_zero {X : ℝ} (h : 5 / 2 ≤ |X|) : hF X = 0 := by
  unfold hF
  rw [tent_eq_zero, tent_eq_zero, sub_zero]
  · rcases le_abs.1 h with h | h
    · rw [le_abs]; left; linarith
    · rw [le_abs]; right; linarith
  · rcases le_abs.1 h with h | h
    · rw [le_abs]; left; linarith
    · rw [le_abs]; right; linarith

theorem hF_eq_zero' {X : ℝ} (h : |X| ≤ 1 / 2) : hF X = 0 := by
  unfold hF
  rw [tent_eq_zero, tent_eq_zero, sub_zero]
  · rw [le_abs]; right; linarith [(abs_le.1 h).2]
  · rw [le_abs]; left; linarith [(abs_le.1 h).1]

theorem hF_left {X : ℝ} (h : X ≤ -1 / 2) : hF X = tent (X + 3 / 2) := by
  unfold hF
  rw [tent_eq_zero (t := X - 3 / 2), sub_zero]
  rw [le_abs]; right; linarith

theorem hF_right {X : ℝ} (h : 1 / 2 ≤ X) : hF X = -tent (X - 3 / 2) := by
  unfold hF
  rw [tent_eq_zero (t := X + 3 / 2), zero_sub]
  rw [le_abs]; left; linarith

theorem psi_nonneg (Y : ℝ) : 0 ≤ psi Y := le_max_left _ _

theorem psi_le_one (Y : ℝ) : psi Y ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem psi_eq_one {Y : ℝ} (h : -1 ≤ Y) : psi Y = 1 := by
  unfold psi
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

theorem psi_eq_zero {Y : ℝ} (h : Y ≤ -2) : psi Y = 0 := by
  unfold psi
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

theorem psi_mono {Y Y' : ℝ} (h : Y ≤ Y') : psi Y ≤ psi Y' := by
  unfold psi
  exact max_le_max le_rfl (min_le_min le_rfl (by linarith))

theorem shY_strictMono (X : ℝ) {Y Y' : ℝ} (h : Y < Y') : shY X Y < shY X Y' := by
  unfold shY
  have := min_le_min (le_refl (aF X)) (psi_mono h.le)
  linarith

theorem shY_inj {X Y Y' : ℝ} (h : shY X Y = shY X Y') : Y = Y' := by
  rcases lt_trichotomy Y Y' with h1 | h1 | h1
  · exact absurd h (shY_strictMono X h1).ne
  · exact h1
  · exact absurd h (shY_strictMono X h1).ne'

theorem shZ_abs_le (X Y : ℝ) : |shZ X Y| ≤ 1 / 2 := by
  unfold shZ
  have h1 := psi_nonneg Y
  have h2 := psi_le_one Y
  rw [abs_le]
  constructor
  · have := le_max_left (-(psi Y)) (min (psi Y) (hF X))
    linarith
  · have : max (-(psi Y)) (min (psi Y) (hF X)) ≤ psi Y := max_le (by linarith) (min_le_left _ _)
    linarith

theorem sh_top {X Y : ℝ} (h : -1 ≤ Y) : shY X Y = Y + aF X ∧ shZ X Y = hF X / 2 := by
  unfold shY shZ
  rw [psi_eq_one h]
  have h1 := aF_le_one X
  have h2 := abs_le.1 (hF_abs_le X)
  rw [min_eq_left h1, min_eq_right (by linarith [h2.2]), max_eq_right (by linarith [h2.1])]
  exact ⟨rfl, rfl⟩

theorem sh_rest {X Y : ℝ} (h1 : 23 / 8 ≤ max |X| |Y + 7 / 2|) (h : Y < -5 / 8) :
    shY X Y = Y ∧ shZ X Y = 0 := by
  unfold shY shZ
  rcases le_max_iff.1 h1 with h2 | h2
  · rw [aF_eq_zero (by linarith), hF_eq_zero (by linarith)]
    have h3 := psi_nonneg Y
    rw [min_eq_left h3, min_eq_right h3, max_eq_right (by linarith)]
    constructor <;> norm_num
  · have h3 : Y ≤ -2 := by
      rcases le_abs.1 h2 with h4 | h4 <;> linarith
    rw [psi_eq_zero h3, min_eq_right (aF_nonneg X)]
    have h4 : max (-(0:ℝ)) (min 0 (hF X)) = 0 := by
      rw [neg_zero]
      exact max_eq_left (min_le_left _ _)
    rw [h4]
    constructor <;> norm_num

def Ptop (X Y Z : ℝ) : Prop := |X| ≤ 25 / 8 ∧ |Y + 1 / 2| ≤ 1 / 8 ∧ Z = 0
def Atop (X Y Z : ℝ) : Prop := |X| ≤ 25 / 8 ∧ |Y - aF X + 1 / 2| ≤ 1 / 8 ∧ Z = hF X / 2
def Arest (X Y Z : ℝ) : Prop :=
  23 / 8 ≤ max |X| |Y + 7 / 2| ∧ max |X| |Y + 7 / 2| ≤ 25 / 8 ∧ Y < -5 / 8 ∧ Z = 0
def inS (X Y Z : ℝ) : Prop := Atop X Y Z ∨ Arest X Y Z
def inP (X Y Z : ℝ) : Prop := Ptop X Y Z ∨ Arest X Y Z

theorem ribS_iff (X Y Z : ℝ) :
    (∃ Y0, 23 / 8 ≤ max |X| |Y0 + 7 / 2| ∧ max |X| |Y0 + 7 / 2| ≤ 25 / 8 ∧ Y = shY X Y0 ∧
      Z = shZ X Y0) ↔ inS X Y Z := by
  constructor
  · rintro ⟨Y0, h1, h2, hY, hZ⟩
    by_cases hc : -5 / 8 ≤ Y0
    · left
      obtain ⟨e1, e2⟩ := sh_top (X := X) (Y := Y0) (by linarith)
      have h3 := (max_le_iff.1 h2).1
      have h4 := abs_le.1 (max_le_iff.1 h2).2
      refine ⟨h3, ?_, by rw [hZ, e2]⟩
      rw [hY, e1, abs_le]
      constructor <;> linarith [h4.2]
    · right
      obtain ⟨e1, e2⟩ := sh_rest h1 (not_le.1 hc)
      exact ⟨by rw [hY, e1]; exact h1, by rw [hY, e1]; exact h2, by rw [hY, e1]; exact not_le.1 hc,
        by rw [hZ, e2]⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩)
    · have h5 := abs_le.1 h2
      obtain ⟨e1, e2⟩ := sh_top (X := X) (Y := Y - aF X) (by linarith [h5.1])
      refine ⟨Y - aF X, ?_, ?_, by rw [e1]; ring, by rw [e2, h3]⟩
      · rw [le_max_iff]; right; rw [le_abs]; left; linarith [h5.1]
      · rw [max_le_iff]; refine ⟨h1, ?_⟩; rw [abs_le]; constructor <;> linarith [h5.1, h5.2]
    · obtain ⟨e1, e2⟩ := sh_rest h1 h3
      exact ⟨Y, h1, h2, e1.symm, by rw [e2, h4]⟩

theorem ribP_iff (X Y Z : ℝ) :
    (23 / 8 ≤ max |X| |Y + 7 / 2| ∧ max |X| |Y + 7 / 2| ≤ 25 / 8 ∧ Z = 0) ↔ inP X Y Z := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hc : -5 / 8 ≤ Y
    · left
      have h4 := abs_le.1 (max_le_iff.1 h2).2
      refine ⟨(max_le_iff.1 h2).1, ?_, h3⟩
      rw [abs_le]; constructor <;> linarith [h4.2]
    · right
      exact ⟨h1, h2, not_le.1 hc, h3⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩)
    · have h5 := abs_le.1 h2
      refine ⟨?_, ?_, h3⟩
      · rw [le_max_iff]; right; rw [le_abs]; left; linarith [h5.1]
      · rw [max_le_iff]; refine ⟨h1, ?_⟩; rw [abs_le]; constructor <;> linarith [h5.1, h5.2]
    · exact ⟨h1, h2, h4⟩

/-- no point of the rest of the ribbon lies over the strip `|Y| ≤ 1`, `|X| ≤ 5/2`. -/
theorem not_Arest {X Y Z : ℝ} (hX : |X| ≤ 5 / 2) (hY : -1 ≤ Y) : ¬ Arest X Y Z := by
  rintro ⟨h1, -, h3, -⟩
  rcases le_max_iff.1 h1 with h | h
  · linarith
  · rcases le_abs.1 h with h | h <;> linarith

theorem ch1_aF {x : ℝ} (hx : |x| ≤ 1) : aF (-3 / 2 + x) = (1 + x) / 2 := by
  have h := abs_le.1 hx
  have e : |-3 / 2 + x| = 3 / 2 - x := by
    rw [abs_of_nonpos (by linarith [h.2])]; ring
  rw [aF_mid (by rw [e]; linarith [h.2]) (by rw [e]; linarith [h.1]), e]
  ring

theorem ch1_hF {x : ℝ} (hx : |x| ≤ 1) : hF (-3 / 2 + x) = (1 - |x|) / 2 := by
  have h := abs_le.1 hx
  rw [hF_left (by linarith [h.2]), show -3 / 2 + x + 3 / 2 = x by ring, tent_eq hx]

theorem ch1_S {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    inS (-3 / 2 + x) y (z / 2) ↔ |y - x / 2| ≤ 1 / 8 ∧ z = (1 - |x|) / 2 := by
  have h := abs_le.1 hx
  have hX : |-3 / 2 + x| ≤ 5 / 2 := by rw [abs_le]; constructor <;> linarith [h.1, h.2]
  unfold inS Atop
  rw [ch1_aF hx, ch1_hF hx, show y - (1 + x) / 2 + 1 / 2 = y - x / 2 by ring]
  constructor
  · rintro (⟨-, h2, h3⟩ | h1)
    · exact ⟨h2, by linarith⟩
    · exact absurd h1 (not_Arest hX (abs_le.1 hy).1)
  · rintro ⟨h2, h3⟩
    exact Or.inl ⟨by linarith, h2, by rw [h3]⟩

theorem ch1_S' {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    inS (-(-3 / 2 + x)) (-y) (z / 2) ↔ |y + x / 2| ≤ 1 / 8 ∧ z = -((1 - |x|) / 2) := by
  have h := abs_le.1 hx
  have hX : |-(-3 / 2 + x)| ≤ 5 / 2 := by rw [abs_le]; constructor <;> linarith [h.1, h.2]
  unfold inS Atop
  rw [aF_neg, hF_neg, ch1_aF hx, ch1_hF hx, show -y - (1 + x) / 2 + 1 / 2 = -(y + x / 2) by ring,
    abs_neg (y + x / 2)]
  constructor
  · rintro (⟨-, h2, h3⟩ | h1)
    · exact ⟨h2, by linarith⟩
    · exact absurd h1 (not_Arest hX (by linarith [(abs_le.1 hy).2]))
  · rintro ⟨h2, h3⟩
    exact Or.inl ⟨by linarith, h2, by rw [h3]⟩

theorem ch1_P {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    inP (-3 / 2 + x) y (z / 2) ↔ |y + 1 / 2| ≤ 1 / 8 ∧ z = 0 := by
  have h := abs_le.1 hx
  have hX : |-3 / 2 + x| ≤ 5 / 2 := by rw [abs_le]; constructor <;> linarith [h.1, h.2]
  unfold inP Ptop
  constructor
  · rintro (⟨-, h2, h3⟩ | h1)
    · exact ⟨h2, by linarith⟩
    · exact absurd h1 (not_Arest hX (abs_le.1 hy).1)
  · rintro ⟨h2, h3⟩
    exact Or.inl ⟨by linarith, h2, by rw [h3]; norm_num⟩

theorem ch1_P' {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    inP (-(-3 / 2 + x)) (-y) (z / 2) ↔ |y - 1 / 2| ≤ 1 / 8 ∧ z = 0 := by
  have h := abs_le.1 hx
  have hX : |-(-3 / 2 + x)| ≤ 5 / 2 := by rw [abs_le]; constructor <;> linarith [h.1, h.2]
  unfold inP Ptop
  rw [show -y + 1 / 2 = -(y - 1 / 2) by ring, abs_neg (y - 1 / 2)]
  constructor
  · rintro (⟨-, h2, h3⟩ | h1)
    · exact ⟨h2, by linarith⟩
    · exact absurd h1 (not_Arest hX (by linarith [(abs_le.1 hy).2]))
  · rintro ⟨h2, h3⟩
    exact Or.inl ⟨by linarith, h2, by rw [h3]; norm_num⟩

theorem ch2_S {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    inS (3 / 2 + x) y (z / 2) ↔ |y + x / 2| ≤ 1 / 8 ∧ z = -((1 - |x|) / 2) := by
  have h := ch1_S' (x := -x) (y := -y) (z := z) (by rwa [abs_neg]) (by rwa [abs_neg])
  rw [show -(-3 / 2 + -x) = 3 / 2 + x by ring, neg_neg, show -y + -x / 2 = -(y + x / 2) by ring, abs_neg,
    abs_neg] at h
  exact h

theorem ch2_S' {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    inS (-(3 / 2 + x)) (-y) (z / 2) ↔ |y - x / 2| ≤ 1 / 8 ∧ z = (1 - |x|) / 2 := by
  have h := ch1_S (x := -x) (y := -y) (z := z) (by rwa [abs_neg]) (by rwa [abs_neg])
  rw [show -3 / 2 + -x = -(3 / 2 + x) by ring, show -y - -x / 2 = -(y - x / 2) by ring, abs_neg,
    abs_neg] at h
  exact h

theorem ch2_P {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    inP (3 / 2 + x) y (z / 2) ↔ |y + 1 / 2| ≤ 1 / 8 ∧ z = 0 := by
  have h := ch1_P' (x := -x) (y := -y) (z := z) (by rwa [abs_neg]) (by rwa [abs_neg])
  rw [show -(-3 / 2 + -x) = 3 / 2 + x by ring, neg_neg, show -y - 1 / 2 = -(y + 1 / 2) by ring, abs_neg] at h
  exact h

theorem ch2_P' {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    inP (-(3 / 2 + x)) (-y) (z / 2) ↔ |y - 1 / 2| ≤ 1 / 8 ∧ z = 0 := by
  have h := ch1_P (x := -x) (y := -y) (z := z) (by rwa [abs_neg]) (by rwa [abs_neg])
  rw [show -3 / 2 + -x = -(3 / 2 + x) by ring, show -y + 1 / 2 = -(y - 1 / 2) by ring, abs_neg] at h
  exact h

def inBox1 (X Y Z : ℝ) : Prop := |X + 3 / 2| ≤ 1 ∧ |Y| ≤ 1 ∧ |Z| ≤ 1 / 2
def inBox2 (X Y Z : ℝ) : Prop := |X - 3 / 2| ≤ 1 ∧ |Y| ≤ 1 ∧ |Z| ≤ 1 / 2

theorem Ptop_bds {X Y Z : ℝ} (h : Ptop X Y Z) : |Y| ≤ 1 ∧ |Z| ≤ 1 / 2 := by
  obtain ⟨-, h2, h3⟩ := h
  have h4 := abs_le.1 h2
  refine ⟨abs_le.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩, ?_⟩
  rw [h3]; norm_num

theorem Atop_bds {X Y Z : ℝ} (h : Atop X Y Z) : |Y| ≤ 1 ∧ |Z| ≤ 1 / 2 := by
  obtain ⟨-, h2, h3⟩ := h
  have h4 := abs_le.1 h2
  have h5 := aF_nonneg X
  have h6 := aF_le_one X
  have h7 := abs_le.1 (hF_abs_le X)
  refine ⟨abs_le.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩, ?_⟩
  rw [h3, abs_le]; constructor <;> linarith [h7.1, h7.2]

theorem top_swap {X Y Z : ℝ} (h1 : ¬ inBox1 X Y Z) (h2 : ¬ inBox2 X Y Z) :
    (Ptop X Y Z ∨ Ptop (-X) (-Y) Z) ↔ (Atop X Y Z ∨ Atop (-X) (-Y) Z) := by
  by_cases hA : 5 / 2 ≤ |X|
  · have e1 : Atop X Y Z ↔ Ptop X Y Z := by
      unfold Atop Ptop
      rw [aF_eq_zero hA, hF_eq_zero hA, sub_zero, zero_div]
    have e2 : Atop (-X) (-Y) Z ↔ Ptop (-X) (-Y) Z := by
      unfold Atop Ptop
      rw [aF_eq_zero (by rwa [abs_neg]), hF_eq_zero (by rwa [abs_neg]), sub_zero, zero_div]
    rw [e1, e2]
  · by_cases hB : |X| ≤ 1 / 2
    · have e1 : Atop X Y Z ↔ Ptop (-X) (-Y) Z := by
        unfold Atop Ptop
        rw [aF_eq_one hB, hF_eq_zero' hB, zero_div, abs_neg X,
          show -Y + 1 / 2 = -(Y - 1 + 1 / 2) by ring, abs_neg (Y - 1 + 1 / 2)]
      have e2 : Atop (-X) (-Y) Z ↔ Ptop X Y Z := by
        unfold Atop Ptop
        rw [aF_eq_one (by rwa [abs_neg]), hF_eq_zero' (by rwa [abs_neg]), zero_div, abs_neg X,
          show -Y - 1 + 1 / 2 = -(Y + 1 / 2) by ring, abs_neg (Y + 1 / 2)]
      rw [e1, e2, or_comm]
    · have hX1 := not_le.1 hA
      have hX2 := not_le.1 hB
      have key : ¬ (|Y| ≤ 1 ∧ |Z| ≤ 1 / 2) := by
        rintro ⟨hY, hZ⟩
        rcases le_total 0 X with h0 | h0
        · rw [abs_of_nonneg h0] at hX1 hX2
          exact h2 ⟨abs_le.2 ⟨by linarith, by linarith⟩, hY, hZ⟩
        · rw [abs_of_nonpos h0] at hX1 hX2
          exact h1 ⟨abs_le.2 ⟨by linarith, by linarith⟩, hY, hZ⟩
      constructor
      · rintro (h | h)
        · exact absurd (Ptop_bds h) key
        · have := Ptop_bds h
          rw [abs_neg] at this
          exact absurd this key
      · rintro (h | h)
        · exact absurd (Atop_bds h) key
        · have := Atop_bds h
          rw [abs_neg] at this
          exact absurd this key

theorem outside_iff {X Y Z : ℝ} (h1 : ¬ inBox1 X Y Z) (h2 : ¬ inBox2 X Y Z) :
    (inP X Y Z ∨ inP (-X) (-Y) Z) ↔ (inS X Y Z ∨ inS (-X) (-Y) Z) := by
  have key := top_swap h1 h2
  unfold inP inS
  tauto

def DgS (X Y : ℝ) : Prop := ∃ Y0, max |X| |Y0 + 7 / 2| = 3 ∧ Y = shY X Y0

theorem DgS_cases {X Y : ℝ} (h : DgS X Y) :
    Y = -1 / 2 + aF X ∨ (|X| = 3 ∧ Y ≤ -1 / 2) ∨ Y = -13 / 2 := by
  obtain ⟨Y0, hm, hY⟩ := h
  have hle : |Y0 + 7 / 2| ≤ 3 := hm ▸ le_max_right _ _
  have h3 := abs_le.1 hle
  by_cases hc : -5 / 8 ≤ Y0
  · obtain ⟨e1, -⟩ := sh_top (X := X) (Y := Y0) (by linarith)
    rcases max_cases |X| |Y0 + 7 / 2| with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e] at hm
      right; left
      refine ⟨hm, ?_⟩
      rw [hY, e1, aF_eq_zero (by rw [hm]; norm_num)]
      linarith [h3.2]
    · rw [e] at hm
      left
      rw [abs_of_nonneg (by linarith)] at hm
      rw [hY, e1]
      linarith
  · have hc' := not_le.1 hc
    obtain ⟨e1, -⟩ := sh_rest (X := X) (Y := Y0) (by rw [hm]; norm_num) hc'
    rcases max_cases |X| |Y0 + 7 / 2| with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e] at hm
      right; left
      exact ⟨hm, by rw [hY, e1]; linarith⟩
    · rw [e] at hm
      right; right
      rcases abs_eq (by norm_num : (0:ℝ) ≤ 3) |>.1 hm with h4 | h4
      · linarith
      · rw [hY, e1]; linarith

theorem aF_half {X : ℝ} (h : aF X = 1 / 2) : X = -3 / 2 ∨ X = 3 / 2 := by
  by_cases hA : 5 / 2 ≤ |X|
  · rw [aF_eq_zero hA] at h; norm_num at h
  · by_cases hB : |X| ≤ 1 / 2
    · rw [aF_eq_one hB] at h; norm_num at h
    · rw [aF_mid (not_le.1 hB).le (not_le.1 hA).le] at h
      have h5 : |X| = 3 / 2 := by linarith
      rcases abs_eq (by norm_num : (0:ℝ) ≤ 3 / 2) |>.1 h5 with h4 | h4
      · right; exact h4
      · left; rw [h4]; norm_num

theorem DgS_c2 : DgS (3 / 2) 0 := by
  refine ⟨-1 / 2, ?_, ?_⟩
  · norm_num [abs_of_pos]
  · obtain ⟨e1, -⟩ := sh_top (X := 3 / 2) (Y := -1 / 2) (by norm_num)
    rw [e1, aF_mid (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])]
    norm_num [abs_of_pos]

theorem DgS_c1 : DgS (-3 / 2) 0 := by
  refine ⟨-1 / 2, ?_, ?_⟩
  · norm_num [abs_of_pos, abs_of_neg]
  · obtain ⟨e1, -⟩ := sh_top (X := -3 / 2) (Y := -1 / 2) (by norm_num)
    rw [e1, show (-3 / 2 : ℝ) = -(3 / 2) by norm_num, aF_neg,
      aF_mid (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])]
    norm_num [abs_of_pos]

theorem DgS_cross {X Y : ℝ} (h1 : DgS X Y) (h2 : DgS (-X) (-Y)) :
    (X = -3 / 2 ∧ Y = 0) ∨ (X = 3 / 2 ∧ Y = 0) := by
  have c1 := DgS_cases h1
  have c2 := DgS_cases h2
  rw [aF_neg, abs_neg] at c2
  have ha0 := aF_nonneg X
  have ha1 := aF_le_one X
  rcases c1 with c1 | ⟨c1, c1'⟩ | c1 <;> rcases c2 with c2 | ⟨c2, c2'⟩ | c2
  · have h5 : aF X = 1 / 2 := by linarith
    have h6 : Y = 0 := by linarith
    rcases aF_half h5 with h7 | h7
    · exact Or.inl ⟨h7, h6⟩
    · exact Or.inr ⟨h7, h6⟩
  · rw [aF_eq_zero (by rw [c2]; norm_num)] at c1
    linarith
  · linarith
  · rw [aF_eq_zero (by rw [c1]; norm_num)] at c2
    linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

def rad (s : ℝ) : ℝ := 11 / 4 + s / 2
def PX (θ : Circle) (s : ℝ) : ℝ := rad s * cx θ
def PY (θ : Circle) (s : ℝ) : ℝ := -7 / 2 + rad s * cy θ
def zth (u : ℝ) : ℝ := (u - 1 / 2) / 4

theorem rad_pos (s : unitInterval) : 0 < rad s := by
  unfold rad; linarith [s.2.1]

theorem rad_scale {θ : Circle} {r : ℝ} (hr : 0 < r) : max |r * cx θ| |r * cy θ| = r := by
  rw [abs_mul, abs_mul, abs_of_pos hr, ← mul_max_of_nonneg _ _ hr.le, cxy_max, mul_one]

theorem rad_cxy_inj {θ θ' : Circle} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h1 : r * cx θ = r' * cx θ') (h2 : r * cy θ = r' * cy θ') : r = r' ∧ θ = θ' := by
  have e : r = r' := by
    rw [← rad_scale (θ := θ) hr, ← rad_scale (θ := θ') hr', h1, h2]
  subst e
  exact ⟨rfl, cxy_inj (mul_left_cancel₀ hr.ne' h1) (mul_left_cancel₀ hr.ne' h2)⟩

theorem zth_mem (u : unitInterval) : zth u ∈ Ioo (-1 : ℝ) 1 := by
  unfold zth
  constructor <;> linarith [u.2.1, u.2.2]

theorem Sz_mem (X Y : ℝ) (u : unitInterval) : shZ X Y + zth u ∈ Ioo (-1 : ℝ) 1 := by
  have h := abs_le.1 (shZ_abs_le X Y)
  unfold zth
  constructor <;> linarith [u.2.1, u.2.2, h.1, h.2]

attribute [fun_prop] continuous_cx continuous_cy

/-- The flat square annulus, thickened vertically. -/
def Pmap : C(Circle × unitInterval × unitInterval, M) :=
  ⟨fun x => ((PX x.1 x.2.1, PY x.1 x.2.1), ⟨zth x.2.2, zth_mem x.2.2⟩), by
    unfold PX PY rad zth
    fun_prop⟩

/-- The square annulus with its upper side pushed up by `aF` and lifted by `hF / 2`. -/
def Smap : C(Circle × unitInterval × unitInterval, M) :=
  ⟨fun x => ((PX x.1 x.2.1, shY (PX x.1 x.2.1) (PY x.1 x.2.1)),
    ⟨shZ (PX x.1 x.2.1) (PY x.1 x.2.1) + zth x.2.2, Sz_mem _ _ x.2.2⟩), by
    unfold shY shZ aF hF tent psi PX PY rad zth
    fun_prop⟩

theorem P_inj_aux {θ θ' : Circle} {s s' : unitInterval} (h1 : PX θ s = PX θ' s')
    (h2 : PY θ s = PY θ' s') : θ = θ' ∧ s = s' := by
  unfold PX at h1
  unfold PY at h2
  obtain ⟨e1, e2⟩ := rad_cxy_inj (rad_pos s) (rad_pos s') h1 (by linarith)
  refine ⟨e2, Subtype.ext ?_⟩
  unfold rad at e1
  linarith

theorem zth_inj {u u' : unitInterval} (h : zth u = zth u') : u = u' := by
  unfold zth at h
  exact Subtype.ext (by linarith)

theorem Pmap_inj : Function.Injective Pmap := by
  rintro ⟨θ, s, u⟩ ⟨θ', s', u'⟩ h
  have h1 : PX θ s = PX θ' s' := congrArg (fun q : M => q.1.1) h
  have h2 : PY θ s = PY θ' s' := congrArg (fun q : M => q.1.2) h
  have h3 : zth u = zth u' := congrArg (fun q : M => (q.2 : ℝ)) h
  obtain ⟨e1, e2⟩ := P_inj_aux h1 h2
  rw [e1, e2, zth_inj h3]

theorem Smap_inj : Function.Injective Smap := by
  rintro ⟨θ, s, u⟩ ⟨θ', s', u'⟩ h
  have h1 : PX θ s = PX θ' s' := congrArg (fun q : M => q.1.1) h
  have h2 : shY (PX θ s) (PY θ s) = shY (PX θ' s') (PY θ' s') := congrArg (fun q : M => q.1.2) h
  have h3 : shZ (PX θ s) (PY θ s) + zth u = shZ (PX θ' s') (PY θ' s') + zth u' :=
    congrArg (fun q : M => (q.2 : ℝ)) h
  rw [← h1] at h2 h3
  have h4 := shY_inj h2
  rw [← h4] at h3
  obtain ⟨e1, e2⟩ := P_inj_aux h1 h4
  rw [e1, e2, zth_inj (add_left_cancel h3)]

/-- the point reflection of the surface, on the thickening. -/
def sig : M ≃ₜ M := (Homeomorph.neg (ℝ × ℝ)).prodCongr (Homeomorph.refl _)

theorem sig_apply (q : M) : sig q = (-q.1, q.2) := rfl

theorem sig_sig (q : M) : sig (sig q) = q := by
  rw [sig_apply, sig_apply]; simp

theorem PY_le (θ : Circle) (s : unitInterval) : PY θ s ≤ -1 / 4 := by
  unfold PY
  have h1 : cy θ ≤ 1 := le_trans (le_abs_self _) ((cxy_max θ) ▸ le_max_right _ _)
  have h2 := rad_pos s
  have h3 : rad s ≤ 13 / 4 := by unfold rad; linarith [s.2.2]
  nlinarith [mul_le_mul_of_nonneg_left h1 h2.le]

/-- The link `S`. -/
def linkS : FramedLink M where
  ι := Unit
  toFun := fun _ => Smap
  injective := fun _ _ h => Prod.ext (Subsingleton.elim _ _) (Smap_inj h)

/-- The link `S'`, the point reflection of `S`. -/
def linkS' : FramedLink M := linkS.map sig

/-- The link `L`: the flat square annulus and its point reflection. -/
def linkL : FramedLink M where
  ι := Bool
  toFun := fun b => cond b Pmap ((sig : C(M, M)).comp Pmap)
  injective := by
    rintro ⟨b, x⟩ ⟨b', y⟩ h
    cases b <;> cases b'
    · exact Prod.ext rfl (Pmap_inj (sig.injective h))
    · exfalso
      have h2 : -(PY x.1 x.2.1) = PY y.1 y.2.1 := congrArg (fun q : M => q.1.2) h
      linarith [PY_le x.1 x.2.1, PY_le y.1 y.2.1]
    · exfalso
      have h2 : PY x.1 x.2.1 = -(PY y.1 y.2.1) := congrArg (fun q : M => q.1.2) h
      linarith [PY_le x.1 x.2.1, PY_le y.1 y.2.1]
    · exact Prod.ext rfl (Pmap_inj h)

theorem band_coe (s : unitInterval) : ((FramedLink.band s : unitInterval) : ℝ) = (1 + 2 * (s : ℝ)) / 4 := rfl

theorem annulus_iff (X Y0 : ℝ) :
    (∃ (θ : Circle) (s : unitInterval), PX θ (FramedLink.band s) = X ∧
      PY θ (FramedLink.band s) = Y0) ↔
      (23 / 8 ≤ max |X| |Y0 + 7 / 2| ∧ max |X| |Y0 + 7 / 2| ≤ 25 / 8) := by
  constructor
  · rintro ⟨θ, s, rfl, rfl⟩
    unfold PX PY
    rw [show -7 / 2 + rad (FramedLink.band s) * cy θ + 7 / 2 = rad (FramedLink.band s) * cy θ by ring,
      rad_scale (rad_pos _)]
    unfold rad
    rw [band_coe]
    constructor <;> linarith [s.2.1, s.2.2]
  · rintro ⟨h1, h2⟩
    obtain ⟨r, hr⟩ : ∃ r, r = max |X| |Y0 + 7 / 2| := ⟨_, rfl⟩
    rw [← hr] at h1 h2
    have hr0 : 0 < r := by linarith
    have hmax : max |X / r| |(Y0 + 7 / 2) / r| = 1 := by
      rw [abs_div, abs_div, abs_of_pos hr0, max_div_div_right hr0.le, ← hr, div_self hr0.ne']
    obtain ⟨θ, e1, e2⟩ := cxy_surj hmax
    refine ⟨θ, ⟨4 * (r - 23 / 8), by linarith, by linarith⟩, ?_, ?_⟩
    · unfold PX rad
      rw [band_coe, e1]
      field_simp
      ring
    · unfold PY rad
      rw [band_coe, e2]
      field_simp
      ring

theorem core_iff (X Y0 : ℝ) :
    (∃ θ : Circle, PX θ (1 / 2) = X ∧ PY θ (1 / 2) = Y0) ↔ max |X| |Y0 + 7 / 2| = 3 := by
  have hrad : rad (1 / 2) = 3 := by unfold rad; norm_num
  constructor
  · rintro ⟨θ, rfl, rfl⟩
    unfold PX PY
    rw [show -7 / 2 + rad (1 / 2) * cy θ + 7 / 2 = rad (1 / 2) * cy θ by ring,
      rad_scale (by rw [hrad]; norm_num), hrad]
  · intro h
    have hmax : max |X / 3| |(Y0 + 7 / 2) / 3| = 1 := by
      rw [abs_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3), max_div_div_right (by norm_num), h]
      norm_num
    obtain ⟨θ, e1, e2⟩ := cxy_surj hmax
    refine ⟨θ, ?_, ?_⟩
    · unfold PX
      rw [hrad, e1]; ring
    · unfold PY
      rw [hrad, e2]; ring

theorem zth_half : zth (1 / 2) = 0 := by unfold zth; norm_num

theorem mem_ribbon_S (q : M) : q ∈ linkS.ribbon ↔ inS q.1.1 q.1.2 q.2 := by
  rw [← ribS_iff]
  constructor
  · rintro ⟨k, θ, s, rfl⟩
    refine ⟨PY θ (FramedLink.band s), ?_, ?_, rfl, ?_⟩
    · exact ((annulus_iff _ _).1 ⟨θ, s, rfl, rfl⟩).1
    · exact ((annulus_iff _ _).1 ⟨θ, s, rfl, rfl⟩).2
    · show shZ (PX θ (FramedLink.band s)) (PY θ (FramedLink.band s)) + zth (1 / 2) = _
      rw [zth_half, add_zero]
      rfl
  · rintro ⟨Y0, h1, h2, h3, h4⟩
    obtain ⟨θ, s, e1, e2⟩ := (annulus_iff _ _).2 ⟨h1, h2⟩
    refine ⟨(), θ, s, ?_⟩
    refine Prod.ext (Prod.ext e1 ?_) (Subtype.ext ?_)
    · show shY (PX θ (FramedLink.band s)) (PY θ (FramedLink.band s)) = _
      rw [e1, e2, h3]
    · show shZ (PX θ (FramedLink.band s)) (PY θ (FramedLink.band s)) + zth (1 / 2) = _
      rw [e1, e2, h4, zth_half, add_zero]

theorem mem_ribbon_P (q : M) :
    (∃ (θ : Circle) (s : unitInterval), Pmap (θ, FramedLink.band s, ⟨1 / 2, by norm_num, by norm_num⟩) = q) ↔
      inP q.1.1 q.1.2 q.2 := by
  rw [← ribP_iff]
  constructor
  · rintro ⟨θ, s, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · exact ((annulus_iff _ _).1 ⟨θ, s, rfl, rfl⟩).1
    · exact ((annulus_iff _ _).1 ⟨θ, s, rfl, rfl⟩).2
    · exact zth_half
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨θ, s, e1, e2⟩ := (annulus_iff _ _).2 ⟨h1, h2⟩
    refine ⟨θ, s, ?_⟩
    refine Prod.ext (Prod.ext e1 e2) (Subtype.ext ?_)
    show zth (1 / 2) = _
    rw [zth_half, h3]

theorem ribbon_map {N : Type} [TopologicalSpace N] (e : M ≃ₜ N) (L : FramedLink M) (q : N) :
    q ∈ (L.map e).ribbon ↔ e.symm q ∈ L.ribbon := by
  constructor
  · rintro ⟨k, θ, s, rfl⟩
    exact ⟨k, θ, s, (e.symm_apply_apply _).symm⟩
  · rintro ⟨k, θ, s, h⟩
    exact ⟨k, θ, s, by rw [← e.apply_symm_apply q, ← h]; rfl⟩

theorem sig_symm (q : M) : sig.symm q = sig q := by
  apply sig.injective
  rw [sig.apply_symm_apply, sig_sig]

theorem mem_ribbon_S' (q : M) : q ∈ linkS'.ribbon ↔ inS (-q.1.1) (-q.1.2) q.2 := by
  unfold linkS'
  rw [ribbon_map, sig_symm, mem_ribbon_S]
  rfl

theorem mem_ribbon_L (q : M) :
    q ∈ linkL.ribbon ↔ (inP q.1.1 q.1.2 q.2 ∨ inP (-q.1.1) (-q.1.2) q.2) := by
  constructor
  · rintro ⟨k, θ, s, h⟩
    cases k
    · right
      have h' : Pmap (θ, FramedLink.band s, ⟨1 / 2, by norm_num, by norm_num⟩) = sig q := by
        rw [← h]; exact (sig_sig _).symm
      exact (mem_ribbon_P (sig q)).1 ⟨θ, s, h'⟩
    · left
      exact (mem_ribbon_P q).1 ⟨θ, s, h⟩
  · rintro (h | h)
    · obtain ⟨θ, s, h'⟩ := (mem_ribbon_P q).2 h
      exact ⟨true, θ, s, h'⟩
    · obtain ⟨θ, s, h'⟩ := (mem_ribbon_P (sig q)).2 h
      refine ⟨false, θ, s, ?_⟩
      show sig (Pmap _) = q
      rw [h', sig_sig]

theorem mem_diagram_S (p : ℝ × ℝ) : p ∈ SurfaceFramedLink.diagram linkS ↔ DgS p.1 p.2 := by
  unfold SurfaceFramedLink.diagram
  rw [mem_iUnion]
  constructor
  · rintro ⟨k, θ, rfl⟩
    exact ⟨PY θ (1 / 2), (core_iff _ _).1 ⟨θ, rfl, rfl⟩, rfl⟩
  · rintro ⟨Y0, h1, h2⟩
    obtain ⟨θ, e1, e2⟩ := (core_iff _ _).2 h1
    refine ⟨(), θ, ?_⟩
    refine Prod.ext e1 ?_
    show shY (PX θ (1 / 2)) (PY θ (1 / 2)) = _
    rw [e1, e2, h2]

theorem mem_diagram_S' (p : ℝ × ℝ) :
    p ∈ SurfaceFramedLink.diagram linkS' ↔ DgS (-p.1) (-p.2) := by
  rw [← show (-p).1 = -p.1 from rfl, ← show (-p).2 = -p.2 from rfl, ← mem_diagram_S]
  unfold SurfaceFramedLink.diagram
  rw [mem_iUnion, mem_iUnion]
  constructor
  · rintro ⟨k, θ, rfl⟩
    exact ⟨k, θ, (neg_neg _).symm⟩
  · rintro ⟨k, θ, h⟩
    refine ⟨k, θ, ?_⟩
    show -(SurfaceFramedLink.core linkS k θ) = p
    rw [h, neg_neg]

theorem mem_crossings (p : ℝ × ℝ) :
    p ∈ SurfaceFramedLink.crossings linkS linkS' ↔ (p = (-3 / 2, 0) ∨ p = (3 / 2, 0)) := by
  unfold SurfaceFramedLink.crossings
  rw [mem_inter_iff, mem_diagram_S, mem_diagram_S']
  constructor
  · rintro ⟨h1, h2⟩
    rcases DgS_cross h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl (Prod.ext e1 e2)
    · exact Or.inr (Prod.ext e1 e2)
  · rintro (rfl | rfl)
    · refine ⟨DgS_c1, ?_⟩
      show DgS (-(-3 / 2)) (-0)
      rw [show (-(-3 / 2) : ℝ) = 3 / 2 by norm_num, neg_zero]
      exact DgS_c2
    · refine ⟨DgS_c2, ?_⟩
      show DgS (-(3 / 2)) (-0)
      rw [show (-(3 / 2) : ℝ) = -3 / 2 by norm_num, neg_zero]
      exact DgS_c1

theorem chartβ_apply (x₀ : ℝ) (p : SkeinCube) :
    ((chartβ x₀ p).1.1 = x₀ + p.1.1 ∧ (chartβ x₀ p).1.2 = p.1.2.1) ∧
      ((chartβ x₀ p).2 : ℝ) = p.1.2.2 / 2 := ⟨⟨rfl, rfl⟩, rfl⟩

theorem mem_range_chart (x₀ : ℝ) (q : M) :
    q ∈ range (chartβ x₀) ↔ |q.1.1 - x₀| ≤ 1 ∧ |q.1.2| ≤ 1 ∧ |(q.2 : ℝ)| ≤ 1 / 2 := by
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨h1, h2, h3⟩ := cube_bds p
    refine ⟨?_, ?_, ?_⟩
    · rw [(chartβ_apply x₀ p).1.1, abs_le]; constructor <;> linarith [h1.1, h1.2]
    · rw [(chartβ_apply x₀ p).1.2, abs_le]; exact h2
    · rw [(chartβ_apply x₀ p).2, abs_le]; constructor <;> linarith [h3.1, h3.2]
  · rintro ⟨h1, h2, h3⟩
    have h1' := abs_le.1 h1
    have h2' := abs_le.1 h2
    have h3' := abs_le.1 h3
    refine ⟨⟨(q.1.1 - x₀, q.1.2, 2 * (q.2 : ℝ)), ⟨⟨h1'.1, h2'.1, ?_⟩, ⟨h1'.2, h2'.2, ?_⟩⟩⟩, ?_⟩
    · show (-1 : ℝ) ≤ 2 * (q.2 : ℝ)
      linarith [h3'.1]
    · show 2 * (q.2 : ℝ) ≤ 1
      linarith [h3'.2]
    · refine Prod.ext (Prod.ext ?_ rfl) (Subtype.ext ?_)
      · show x₀ + (q.1.1 - x₀) = q.1.1
        ring
      · show 2 * (q.2 : ℝ) / 2 = q.2
        ring

theorem mem_range_chart1 (q : M) : q ∈ range (chartβ (-3 / 2)) ↔ inBox1 q.1.1 q.1.2 q.2 := by
  rw [mem_range_chart, show q.1.1 - -3 / 2 = q.1.1 + 3 / 2 by ring]
  rfl

theorem mem_range_chart2 (q : M) : q ∈ range (chartβ (3 / 2)) ↔ inBox2 q.1.1 q.1.2 q.2 := by
  rw [mem_range_chart]
  rfl

theorem cube_abs (p : SkeinCube) : |p.1.1| ≤ 1 ∧ |p.1.2.1| ≤ 1 ∧ |p.1.2.2| ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := cube_bds p
  exact ⟨abs_le.2 h1, abs_le.2 h2, abs_le.2 h3⟩

theorem chart1_pre_SS' :
    chartβ (-3 / 2) ⁻¹' (linkS.ribbon ∪ linkS'.ribbon) = Kauffman.crossingRibbon := by
  ext p
  obtain ⟨hx, hy, -⟩ := cube_abs p
  rw [mem_preimage, mem_union, mem_ribbon_S, mem_ribbon_S']
  exact or_congr (ch1_S hx hy) (ch1_S' hx hy)

theorem chart2_pre_SS' :
    chartβ (3 / 2) ⁻¹' (linkS.ribbon ∪ linkS'.ribbon) = Kauffman.crossingRibbon := by
  ext p
  obtain ⟨hx, hy, -⟩ := cube_abs p
  rw [mem_preimage, mem_union, mem_ribbon_S, mem_ribbon_S', or_comm]
  exact or_congr (ch2_S' hx hy) (ch2_S hx hy)

theorem chart1_pre_L : chartβ (-3 / 2) ⁻¹' linkL.ribbon = Kauffman.bSmoothingRibbon := by
  ext p
  obtain ⟨hx, hy, -⟩ := cube_abs p
  rw [mem_preimage, mem_ribbon_L]
  have h1 := ch1_P (z := p.1.2.2) hx hy
  have h2 := ch1_P' (z := p.1.2.2) hx hy
  show (inP (-3 / 2 + p.1.1) p.1.2.1 (p.1.2.2 / 2) ∨ inP (-(-3 / 2 + p.1.1)) (-p.1.2.1) (p.1.2.2 / 2)) ↔
    (p.1.2.2 = 0 ∧ (|p.1.2.1 - 1 / 2| ≤ 1 / 8 ∨ |p.1.2.1 + 1 / 2| ≤ 1 / 8))
  rw [h1, h2]
  tauto

theorem chart2_pre_L : chartβ (3 / 2) ⁻¹' linkL.ribbon = Kauffman.bSmoothingRibbon := by
  ext p
  obtain ⟨hx, hy, -⟩ := cube_abs p
  rw [mem_preimage, mem_ribbon_L]
  have h1 := ch2_P (z := p.1.2.2) hx hy
  have h2 := ch2_P' (z := p.1.2.2) hx hy
  show (inP (3 / 2 + p.1.1) p.1.2.1 (p.1.2.2 / 2) ∨ inP (-(3 / 2 + p.1.1)) (-p.1.2.1) (p.1.2.2 / 2)) ↔
    (p.1.2.2 = 0 ∧ (|p.1.2.1 - 1 / 2| ≤ 1 / 8 ∨ |p.1.2.1 + 1 / 2| ≤ 1 / 8))
  rw [h1, h2]
  tauto

theorem outside_eq :
    linkL.ribbon \ (range (chartβ (-3 / 2)) ∪ range (chartβ (3 / 2))) =
      (linkS.ribbon ∪ linkS'.ribbon) \ (range (chartβ (-3 / 2)) ∪ range (chartβ (3 / 2))) := by
  ext q
  rw [mem_sdiff, mem_sdiff, mem_union, mem_union, mem_ribbon_L, mem_ribbon_S, mem_ribbon_S',
    mem_range_chart1, mem_range_chart2]
  constructor
  · rintro ⟨h, hn⟩
    rw [not_or] at hn
    exact ⟨(outside_iff hn.1 hn.2).1 h, not_or.2 hn⟩
  · rintro ⟨h, hn⟩
    rw [not_or] at hn
    exact ⟨(outside_iff hn.1 hn.2).2 h, not_or.2 hn⟩

theorem chart_iso (x₀ : ℝ) : ∃ β' ∈ SkeinCube.orientedCharts oM, chartβ x₀ ∈ isotopicBalls M β' :=
  ⟨chartβ x₀, chart_mem x₀,
    SkeinCube.mem_isotopicBalls_self (SkeinCube.isTameBall_of_mem_orientedCharts oM (chart_mem x₀))⟩

theorem proj1 {a : ℝ × ℝ} (h : a ∈ Prod.fst '' range (chartβ (-3 / 2))) : a.1 ≤ -1 / 2 := by
  obtain ⟨q, hq, rfl⟩ := h
  have h1 := abs_le.1 ((mem_range_chart1 q).1 hq).1
  linarith [h1.2]

theorem proj2 {a : ℝ × ℝ} (h : a ∈ Prod.fst '' range (chartβ (3 / 2))) : 1 / 2 ≤ a.1 := by
  obtain ⟨q, hq, rfl⟩ := h
  have h1 := abs_le.1 ((mem_range_chart2 q).1 hq).1
  linarith [h1.1]

theorem zero_mem_Ioo : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem cross1 : SurfaceFramedLink.crossings linkS linkS' ∩ Prod.fst '' range (chartβ (-3 / 2)) =
    {((-3 / 2 : ℝ), (0 : ℝ))} := by
  ext a
  rw [mem_inter_iff, mem_crossings, mem_singleton_iff]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact h1
    · have := proj1 h2
      rw [h1] at this
      norm_num at this
  · rintro rfl
    refine ⟨Or.inl rfl, (((-3 / 2 : ℝ), (0 : ℝ)), ⟨0, zero_mem_Ioo⟩), ?_, rfl⟩
    rw [mem_range_chart1]
    norm_num [inBox1]

theorem cross2 : SurfaceFramedLink.crossings linkS linkS' ∩ Prod.fst '' range (chartβ (3 / 2)) =
    {((3 / 2 : ℝ), (0 : ℝ))} := by
  ext a
  rw [mem_inter_iff, mem_crossings, mem_singleton_iff]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · have := proj2 h2
      rw [h1] at this
      norm_num at this
    · exact h1
  · rintro rfl
    refine ⟨Or.inr rfl, (((3 / 2 : ℝ), (0 : ℝ)), ⟨0, zero_mem_Ioo⟩), ?_, rfl⟩
    rw [mem_range_chart2]
    norm_num [inBox2]

theorem half_mem_I : (1 / 2 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩

theorem core_inj : Function.Injective (Function.uncurry (SurfaceFramedLink.core linkL)) := by
  rintro ⟨b, θ⟩ ⟨b', θ'⟩ h
  cases b <;> cases b'
  · have h' : (Pmap (θ, ⟨1 / 2, half_mem_I⟩, ⟨1 / 2, half_mem_I⟩)).1 =
        (Pmap (θ', ⟨1 / 2, half_mem_I⟩, ⟨1 / 2, half_mem_I⟩)).1 := neg_injective h
    have h1 : PX θ (⟨1 / 2, half_mem_I⟩ : unitInterval) = PX θ' (⟨1 / 2, half_mem_I⟩ : unitInterval) :=
      congrArg Prod.fst h'
    have h2 : PY θ (⟨1 / 2, half_mem_I⟩ : unitInterval) = PY θ' (⟨1 / 2, half_mem_I⟩ : unitInterval) :=
      congrArg Prod.snd h'
    rw [(P_inj_aux h1 h2).1]
  · exfalso
    have h2 : -(PY θ (⟨1 / 2, half_mem_I⟩ : unitInterval)) = PY θ' (⟨1 / 2, half_mem_I⟩ : unitInterval) :=
      congrArg Prod.snd h
    linarith [PY_le θ ⟨1 / 2, half_mem_I⟩, PY_le θ' ⟨1 / 2, half_mem_I⟩]
  · exfalso
    have h2 : PY θ (⟨1 / 2, half_mem_I⟩ : unitInterval) = -(PY θ' (⟨1 / 2, half_mem_I⟩ : unitInterval)) :=
      congrArg Prod.snd h
    linarith [PY_le θ ⟨1 / 2, half_mem_I⟩, PY_le θ' ⟨1 / 2, half_mem_I⟩]
  · have h1 : PX θ (⟨1 / 2, half_mem_I⟩ : unitInterval) = PX θ' (⟨1 / 2, half_mem_I⟩ : unitInterval) :=
      congrArg Prod.fst h
    have h2 : PY θ (⟨1 / 2, half_mem_I⟩ : unitInterval) = PY θ' (⟨1 / 2, half_mem_I⟩ : unitInterval) :=
      congrArg Prod.snd h
    rw [(P_inj_aux h1 h2).1]

theorem delta_ok (x₀ : ℝ) : ∃ δ : ℝ × ℝ → ℝ × ℝ,
    Topology.IsEmbedding ((Icc (-1 : ℝ × ℝ) 1).domRestrict δ) ∧
      ∀ p q : SkeinCube, (chartβ x₀ p).1 = δ (p.1.1, p.1.2.1) ∧
        (p.1.1 = q.1.1 → p.1.2.1 = q.1.2.1 → p.1.2.2 < q.1.2.2 → (chartβ x₀ p).2 < (chartβ x₀ q).2) := by
  refine ⟨(Homeomorph.addLeft x₀).prodCongr (Homeomorph.refl ℝ), ?_, fun p q => ⟨rfl, fun _ _ h => ?_⟩⟩
  · exact ((Homeomorph.addLeft x₀).prodCongr (Homeomorph.refl ℝ)).isEmbedding.comp
      Topology.IsEmbedding.subtypeVal
  · show p.1.2.2 / 2 < q.1.2.2 / 2
    linarith

theorem height_ok (x₀ : ℝ) (p q : SkeinCube) (hp : p.1 = (0, 0, 1 / 2)) (hq : q.1 = (0, 0, -(1 / 2))) :
    (chartβ x₀ q).2 < (chartβ x₀ p).2 := by
  show q.1.2.2 / 2 < p.1.2.2 / 2
  rw [hp, hq]
  norm_num

/-- The chart at a crossing. -/
def βsel (x : SurfaceFramedLink.crossings linkS linkS') : C(SkeinCube, M) :=
  if x.1.1 < 0 then chartβ (-3 / 2) else chartβ (3 / 2)

theorem βsel_1 (x : SurfaceFramedLink.crossings linkS linkS') (h : x.1 = (-3 / 2, 0)) :
    βsel x = chartβ (-3 / 2) := by
  unfold βsel
  rw [if_pos (by rw [h]; norm_num)]

theorem βsel_2 (x : SurfaceFramedLink.crossings linkS linkS') (h : x.1 = (3 / 2, 0)) :
    βsel x = chartβ (3 / 2) := by
  unfold βsel
  rw [if_neg (by rw [h]; norm_num)]

theorem crossings_cases (x : SurfaceFramedLink.crossings linkS linkS') :
    x.1 = (-3 / 2, 0) ∨ x.1 = (3 / 2, 0) := (mem_crossings x.1).1 x.2

theorem iUnion_βsel :
    ⋃ x, range (βsel x) = range (chartβ (-3 / 2)) ∪ range (chartβ (3 / 2)) := by
  apply Subset.antisymm
  · apply iUnion_subset
    intro x
    rcases crossings_cases x with h | h
    · rw [βsel_1 x h]; exact subset_union_left
    · rw [βsel_2 x h]; exact subset_union_right
  · apply union_subset
    · intro q hq
      refine mem_iUnion.2 ⟨⟨(-3 / 2, 0), (mem_crossings _).2 (Or.inl rfl)⟩, ?_⟩
      rw [βsel_1 _ rfl]; exact hq
    · intro q hq
      refine mem_iUnion.2 ⟨⟨(3 / 2, 0), (mem_crossings _).2 (Or.inr rfl)⟩, ?_⟩
      rw [βsel_2 _ rfl]; exact hq

theorem resolution :
    Kauffman.IsResolution oM linkS linkS' (fun _ => some Kauffman.Smoothing.infty) linkL := by
  refine ⟨βsel, ?_, ?_, ?_⟩
  · intro x y hxy
    have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    show Disjoint (Prod.fst '' range (βsel x)) (Prod.fst '' range (βsel y))
    rcases crossings_cases x with h | h <;> rcases crossings_cases y with h' | h'
    · exact absurd (h.trans h'.symm) hne
    · rw [βsel_1 x h, βsel_2 y h']
      exact disjoint_left.2 fun a ha ha' => by linarith [proj1 ha, proj2 ha']
    · rw [βsel_2 x h, βsel_1 y h']
      exact disjoint_left.2 fun a ha ha' => by linarith [proj2 ha, proj1 ha']
    · exact absurd (h.trans h'.symm) hne
  · rw [iUnion_βsel]
    exact outside_eq
  · intro x
    rcases crossings_cases x with h | h
    · rw [βsel_1 x h]
      obtain ⟨δ, hδ, hδ2⟩ := delta_ok (-3 / 2)
      refine ⟨chart_iso _, ?_, chart1_pre_SS', chart1_pre_L, fun _ => core_inj.injOn, ?_, height_ok _⟩
      · rw [h]; exact cross1
      · exact ⟨δ, hδ, ⟨chartβ (-3 / 2), chart_iso _, hδ2⟩, fun p _ => (hδ2 p p).1⟩
    · rw [βsel_2 x h]
      obtain ⟨δ, hδ, hδ2⟩ := delta_ok (3 / 2)
      refine ⟨chart_iso _, ?_, chart2_pre_SS', chart2_pre_L, fun _ => core_inj.injOn, ?_, height_ok _⟩
      · rw [h]; exact cross2
      · exact ⟨δ, hδ, ⟨chartβ (3 / 2), chart_iso _, hδ2⟩, fun p _ => (hδ2 p p).1⟩

/-- The clasp: over the crossing `(-3/2, 0)` the ribbon of `linkS` has a point (height `1/4`)
strictly above a point of the ribbon of `linkS'` (height `-1/4`), and over the crossing
`(3/2, 0)` a point (height `-1/4`) strictly below a point of the ribbon of `linkS'` (height
`1/4`). -/
theorem clasp :
    ∃ x y : ℝ × ℝ,
      (∃ p ∈ linkS.ribbon, ∃ q ∈ linkS'.ribbon, p.1 = x ∧ q.1 = x ∧ (q.2 : ℝ) < (p.2 : ℝ)) ∧
      (∃ p ∈ linkS.ribbon, ∃ q ∈ linkS'.ribbon, p.1 = y ∧ q.1 = y ∧ (p.2 : ℝ) < (q.2 : ℝ)) := by
  have hup : (1 / 2 : ℝ) / 2 ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hdn : -(1 / 2 : ℝ) / 2 ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0 : |(0 : ℝ)| ≤ 1 := by norm_num
  have a1 : inS (-3 / 2 + 0) 0 ((1 / 2 : ℝ) / 2) :=
    (ch1_S h0 h0).2 ⟨by norm_num, by norm_num⟩
  have a2 : inS (-(-3 / 2 + 0)) (-0) (-(1 / 2 : ℝ) / 2) :=
    (ch1_S' h0 h0).2 ⟨by norm_num, by norm_num⟩
  have b1 : inS (3 / 2 + 0) 0 (-(1 / 2 : ℝ) / 2) :=
    (ch2_S h0 h0).2 ⟨by norm_num, by norm_num⟩
  have b2 : inS (-(3 / 2 + 0)) (-0) ((1 / 2 : ℝ) / 2) :=
    (ch2_S' h0 h0).2 ⟨by norm_num, by norm_num⟩
  refine ⟨(-3 / 2 + 0, 0), (3 / 2 + 0, 0), ?_, ?_⟩
  · refine ⟨((-3 / 2 + 0, 0), ⟨(1 / 2 : ℝ) / 2, hup⟩), (mem_ribbon_S _).2 a1,
      ((-3 / 2 + 0, 0), ⟨-(1 / 2 : ℝ) / 2, hdn⟩), (mem_ribbon_S' _).2 a2, rfl, rfl, ?_⟩
    show -(1 / 2 : ℝ) / 2 < (1 / 2 : ℝ) / 2
    norm_num
  · refine ⟨((3 / 2 + 0, 0), ⟨-(1 / 2 : ℝ) / 2, hdn⟩), (mem_ribbon_S _).2 b1,
      ((3 / 2 + 0, 0), ⟨(1 / 2 : ℝ) / 2, hup⟩), (mem_ribbon_S' _).2 b2, rfl, rfl, ?_⟩
    show -(1 / 2 : ℝ) / 2 < (1 / 2 : ℝ) / 2
    norm_num

/-- The pair is not stacked, in the letters of the regime record: neither
`(∀ p ∈ S.ribbon, 0 < p.2) ∧ (∀ p ∈ S'.ribbon, p.2 < 0)` nor the same with the two links
exchanged holds. A consequence of `clasp`. -/
theorem not_stacked :
    ¬ ((∀ p ∈ linkS.ribbon, 0 < (p.2 : ℝ)) ∧ (∀ p ∈ linkS'.ribbon, (p.2 : ℝ) < 0)) ∧
      ¬ ((∀ p ∈ linkS'.ribbon, 0 < (p.2 : ℝ)) ∧ (∀ p ∈ linkS.ribbon, (p.2 : ℝ) < 0)) := by
  obtain ⟨_, _, ⟨p, hp, q, hq, _, _, hlt⟩, ⟨p', hp', q', hq', _, _, hlt'⟩⟩ := clasp
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := h.1 p' hp'
    have h2 := h.2 q' hq'
    linarith
  · have h1 := h.1 q hq
    have h2 := h.2 p hp
    linarith

end Clasp

/-- Outside the regime of the record above: a named example. Over the plane there are two
framed links `S`, `S'`, a state that smooths a crossing and a link `L` with
`Kauffman.IsResolution o S S' s L`, although the pair is not a stacked one. The clasp: over one
point of the surface a point of `S.ribbon` lies strictly above a point of `S'.ribbon`, and over
another point strictly below. Its consequence in the letters of the record: the two clauses
that `IsProductExpansion` asks hold in neither order of `S`, `S'`; this is derived from the
clasp (it also holds for the flat parts of the two ribbons alone, which shows nothing). The row
settles nothing about the width of `IsResolution`, which stays as declared. -/
theorem exists_isResolution_clasp :
    ∃ (F : Type) (_ : TopologicalSpace F) (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (H : Type) (_ : TopologicalSpace H) (IF : ModelWithCorners ℝ E H)
      (_ : ChartedSpace H F) (_ : IsManifold IF ∞ F) (_ : SecondCountableTopology F)
      (_ : Fact (Module.finrank ℝ E = 2))
      (o : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (F × Ioo (-1 : ℝ) 1))
      (S S' : FramedLink (F × Ioo (-1 : ℝ) 1))
      (s : SurfaceFramedLink.crossings S S' → Option Kauffman.Smoothing)
      (L : FramedLink (F × Ioo (-1 : ℝ) 1)) (x : F),
      x ∈ SurfaceFramedLink.crossings S S' ∧ (∃ hx : x ∈ SurfaceFramedLink.crossings S S', s ⟨x, hx⟩ ≠ none) ∧
      Kauffman.IsResolution o S S' s L ∧
      (∃ x y : F,
        (∃ p ∈ S.ribbon, ∃ q ∈ S'.ribbon, p.1 = x ∧ q.1 = x ∧ (q.2 : ℝ) < (p.2 : ℝ)) ∧
        (∃ p ∈ S.ribbon, ∃ q ∈ S'.ribbon, p.1 = y ∧ q.1 = y ∧ (p.2 : ℝ) < (q.2 : ℝ))) ∧
      ¬ ((∀ p ∈ S.ribbon, 0 < (p.2 : ℝ)) ∧ (∀ p ∈ S'.ribbon, (p.2 : ℝ) < 0)) ∧
      ¬ ((∀ p ∈ S'.ribbon, 0 < (p.2 : ℝ)) ∧ (∀ p ∈ S.ribbon, (p.2 : ℝ) < 0)) :=
  ⟨ℝ × ℝ, inferInstance, ℝ × ℝ, inferInstance, inferInstance, inferInstance, ℝ × ℝ, inferInstance,
    𝓘(ℝ, ℝ × ℝ), inferInstance, inferInstance, inferInstance, Clasp.fact2, Clasp.oM, Clasp.linkS, Clasp.linkS',
    fun _ => some Kauffman.Smoothing.infty, Clasp.linkL, (-3 / 2, 0),
    (Clasp.mem_crossings _).2 (Or.inl rfl), ⟨(Clasp.mem_crossings _).2 (Or.inl rfl), Option.some_ne_none _⟩,
    Clasp.resolution, Clasp.clasp, Clasp.not_stacked⟩

end FillingDiagramSanity
