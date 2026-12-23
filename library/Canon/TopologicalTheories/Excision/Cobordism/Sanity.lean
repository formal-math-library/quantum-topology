/-
Tests for the maps of twisted instanton homology induced by cobordisms.
-/
import Mathlib.Tactic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Homology.HomologicalComplex
import Canon.TopologicalTheories.Excision.Cobordism
import Canon.TopologicalTheories.Excision.TwistedComplex.Sanity
import Canon.Lemmas.TopologicalTheories.Excision.ClosedCobordism
import Canon.Lemmas.TopologicalTheories.Excision.ClosedDeterminantLine
import Canon.Lemmas.TopologicalTheories.Excision.DoubledFraming
import Canon.Lemmas.TopologicalTheories.Excision.FourTorusCobordism
import Canon.Lemmas.TopologicalTheories.Excision.FourTorusIndex
import Canon.Lemmas.InstantonFloer.Admissible.ZeroSpace
import Canon.Lemmas.InstantonFloer.RelSignCocycle
import Canon.TopologicalTheories.Excision.CylindricalEnd.Sanity
import Canon.Lemmas.InstantonFloer.Webs.CylinderModel
import Canon.Lemmas.TopologicalTheories.Excision.EndsFormUnique
import Canon.Lemmas.TopologicalTheories.Excision.EndFlow
import Canon.Lemmas.TopologicalTheories.Excision.LineModel
import Canon.Lemmas.TopologicalTheories.Excision.LineRough
import Canon.Lemmas.TopologicalTheories.Excision.LineWeights
import Canon.Lemmas.TopologicalTheories.Excision.RoughForm
import Canon.Lemmas.TopologicalTheories.Excision.StandardOrientation
import Canon.Lemmas.TopologicalTheories.Excision.UniqueSign
import Canon.Lemmas.TopologicalTheories.Excision.WeightedEnds
import Canon.Lemmas.InstantonFloer.Webs.FlatModel
import Canon.Lemmas.InstantonFloer.Webs.FlatCylinder
import Canon.Lemmas.InstantonFloer.TransportCompose
import Canon.Lemmas.GaugeAnalysis.ComplexFramingSign.Cobordism
import Canon.Lemmas.GaugeAnalysis.CritFinite.GradientCovariance
import Canon.Lemmas.GaugeAnalysis.ExcisionEndTerms
import Canon.Lemmas.GaugeAnalysis.ExcisionInducedMap
import Canon.Lemmas.GaugeAnalysis.ExcisionTwistedCobordism
import Canon.Lemmas.GaugeAnalysis.ExcisionCylinderDatum
import Canon.Lemmas.GaugeAnalysis.ExcisionMapClauses
import Canon.Lemmas.GaugeAnalysis.ExcisionProductValues
import Canon.Lemmas.GaugeAnalysis.ExcisionSignReversal
import Canon.Lemmas.GaugeAnalysis.ExcisionSingularTorus
import Canon.Lemmas.GaugeAnalysis.SphereMarking
import Canon.Lemmas.GaugeAnalysis.ExcisionTurningField
import Canon.Lemmas.GaugeAnalysis.ExcisionTwistedGroup
import Canon.Lemmas.GaugeAnalysis.ExcisionWeights
import Canon.Lemmas.GaugeAnalysis.ExcisionComplexLinear
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceSlices
import Canon.Lemmas.StatementNotions.ConicalBifold.SmoothChart
import Canon.Lemmas.Supplements.Excision.Parity
import Canon.Lemmas.Supplements.Excision.SingularSurface
import Canon.Lemmas.Supplements.Excision.TorusSurfaces
import Canon.Lemmas.GaugeAnalysis.TwistedTorusLoop

/-!
# Tests for the map of a cobordism

On an end the switch of the sign homotopy is one long before the time it runs through and zero
long after it.  The cobordism with no points from the manifold with no points to itself has one
instanton, of index zero, regular and of sign one and not minus one, and so its map is the
identity of the chain group `ℤ` and is not zero on homology.  The flat four-torus is a cobordism
without ends: there the product connection is an instanton and the wave `sin (2π x₀) J dx₁` is
none, the linearised operator is the divergence and the self-dual part of the exterior derivative,
and it commutes with the complex structure.
An instanton on a closed cobordism has at most one sign, and a sign only if it is regular.  The
homotopy to the complex linear part of the linearised operator gives the orientations and signs that
the standard homotopy to `∂̄ + ∂̄*` gives.
With the two-torus dual to `w₂` it has a regular instanton of index zero that is counted with
the sign one and no other.  With twelve constants in its kernel and twelve missing from its
values, it has index zero at the product connection and is not onto, so the torus is not good.
The line times the circle times the sphere is a cobordism with two ends for equal groups, and
none when the groups of the ends differ; its map is the identity.  Reversing the orientation of
either end turns the sign of an instanton round.  On the ends the frames of a connection with limits
there do not turn with time, and all derivatives of its form are bounded.  A variation that does not
depend on the time far out on an end has a positive weight at the first end and a negative one at
the second.  The surface dual to `w₂` may cross the singular surface and have its boundary there; a
surface without one of its points, the singular surface itself and a three-torus are none.
-/

noncomputable section

namespace FarTopology.Excision.CobordismSanity

open scoped Manifold ContDiff Topology
open Set
open InstantonWeb InstantonWeb.EmptyModel
open FarTopology.Excision.EmptyLink (emptyLink)
open SingularInstanton (Border relSign TransportSign IsLinearOn)
open FarTopology.Excision.TwistedComplexSanity

/-- A four-manifold with cobordism data from `a` to `b`, in one piece so that tests can be read
whole. -/
structure Between {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
    {φ' : AddSubgroup (signClasses L'.Y)} (a : TwistedFloerData L φ)
    (b : TwistedFloerData L' φ') where
  /-- The manifold. -/
  {W : Type}
  [topology : TopologicalSpace W]
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [separated : T2Space W]
  [smooth : IsManifold (𝓡 4) ∞ W]
  /-- The first end. -/
  {left : ℝ × L.Y → W}
  /-- The second end. -/
  {right : ℝ × L'.Y → W}
  /-- The singular surface. -/
  {S₄ : Set W}
  /-- The surface dual to `w₂`. -/
  {w₄ : Set W}
  /-- The group of classes. -/
  {φ₄ : AddSubgroup (signClasses W)}
  /-- The data. -/
  X : CobordismData a b left right S₄ w₄ φ₄

/-- A connection on a four-manifold with cobordism data, and a connection on each end. -/
structure Case where
  {L L' : TwistedLink}
  {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)}
  /-- The data of the first end. -/
  {a : TwistedFloerData L φ}
  /-- The data of the second end. -/
  {b : TwistedFloerData L' φ'}
  /-- The manifold. -/
  {W : Type}
  [topology : TopologicalSpace W]
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [separated : T2Space W]
  [smooth : IsManifold (𝓡 4) ∞ W]
  /-- The first end. -/
  {left : ℝ × L.Y → W}
  /-- The second end. -/
  {right : ℝ × L'.Y → W}
  /-- The singular surface. -/
  {S₄ : Set W}
  /-- The surface dual to `w₂`. -/
  {w₄ : Set W}
  /-- The group of classes. -/
  {φ₄ : AddSubgroup (signClasses W)}
  /-- The data. -/
  X : CobordismData a b left right S₄ w₄ φ₄
  /-- The connection on the first end. -/
  α : MarkedConnection a.atlas univ L.curve
  /-- That on the second. -/
  β : MarkedConnection b.atlas univ L'.curve
  /-- The connection on the four-manifold. -/
  c : MarkedConnection X.atlas univ w₄

attribute [local instance] Between.topology Between.charted Between.separated Between.smooth
  Case.topology Case.charted Case.separated Case.smooth

/-! ### The switch and the restriction of classes -/

section Ends

variable {W : Type} {L L' : TwistedLink} {left : ℝ × L.Y → W} {right : ℝ × L'.Y → W}

/-- Far out on an end the time is the coordinate of the line. -/
theorem endTime_of_far {T : Set ℝ} (h : InjOn left (T ×ˢ univ)) {t : ℝ} (ht : t ∈ T)
    (h2 : 2 ≤ |t|) (y : L.Y) : endTime left T (left (t, y)) = t := by
  have hm : left (t, y) ∈ left '' (T ×ˢ univ) := mem_image_of_mem _ (mk_mem_prod ht trivial)
  rw [endTime, dif_pos hm, h hm.choose_spec.1 (mk_mem_prod ht trivial) hm.choose_spec.2]
  show t * _ = t
  rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- Off the end the time is zero. -/
theorem endTime_of_notMem {T : Set ℝ} {m : W} (h : m ∉ left '' (T ×ˢ univ)) :
    endTime left T m = 0 :=
  dif_neg h

/-- On the early end the switch is one before the time `T (2 r - 1) - 1`. -/
theorem switch_eq_one (hl : InjOn left (Iio (-1) ×ˢ univ))
    (hd : Disjoint (left '' (Iio (-1) ×ˢ univ)) (right '' (Ioi 1 ×ˢ univ))) {T r t : ℝ}
    (ht : t ≤ -2) (h : t ≤ T * (2 * r - 1) - 1) (y : L.Y) :
    CobordismData.switch (left := left) (right := right) T r (left (t, y)) = 1 := by
  have h0 := endTime_of_notMem (left := right)
    (disjoint_left.1 hd ⟨(t, y), ⟨mem_Iio.2 (by linarith), trivial⟩, rfl⟩)
  rw [CobordismData.switch,
    endTime_of_far hl (mem_Iio.2 (by linarith)) (by rw [abs_of_neg (by linarith)]; linarith), h0]
  exact Real.smoothTransition.one_of_one_le (by nlinarith)

/-- On the early end it is zero after the time `T (2 r - 1)`. -/
theorem switch_eq_zero (hl : InjOn left (Iio (-1) ×ˢ univ))
    (hd : Disjoint (left '' (Iio (-1) ×ˢ univ)) (right '' (Ioi 1 ×ˢ univ))) {T r t : ℝ}
    (ht : t ≤ -2) (h : T * (2 * r - 1) ≤ t) (y : L.Y) :
    CobordismData.switch (left := left) (right := right) T r (left (t, y)) = 0 := by
  have h0 := endTime_of_notMem (left := right)
    (disjoint_left.1 hd ⟨(t, y), ⟨mem_Iio.2 (by linarith), trivial⟩, rfl⟩)
  rw [CobordismData.switch,
    endTime_of_far hl (mem_Iio.2 (by linarith)) (by rw [abs_of_neg (by linarith)]; linarith), h0]
  exact Real.smoothTransition.zero_of_nonpos (by nlinarith)

/-- On the late end too the switch is one before the time `T (2 r - 1) - 1` and zero after
`T (2 r - 1)`. -/
theorem switch_late (hr : InjOn right (Ioi 1 ×ˢ univ))
    (hd : Disjoint (left '' (Iio (-1) ×ˢ univ)) (right '' (Ioi 1 ×ˢ univ))) {T r t : ℝ}
    (ht : 2 ≤ t) (y : L'.Y) :
    (t ≤ T * (2 * r - 1) - 1 →
        CobordismData.switch (left := left) (right := right) T r (right (t, y)) = 1) ∧
      (T * (2 * r - 1) ≤ t →
        CobordismData.switch (left := left) (right := right) T r (right (t, y)) = 0) := by
  have h0 := endTime_of_notMem (left := left)
    (disjoint_right.1 hd ⟨(t, y), ⟨mem_Ioi.2 (by linarith), trivial⟩, rfl⟩)
  rw [CobordismData.switch, h0,
    endTime_of_far hr (mem_Ioi.2 (by linarith)) (by rw [abs_of_pos (by linarith)]; linarith)]
  exact ⟨fun h => Real.smoothTransition.one_of_one_le (by nlinarith),
    fun h => Real.smoothTransition.zero_of_nonpos (by nlinarith)⟩

/-- Carrying a border is the transport of borders when the spaces are those of one operator. -/
theorem carryBorder_eq_transport {U T : Type} (e : T → T) (e' : U → U) (b : Border U T) :
    carryBorder e e' b = b.transport e e' := by
  obtain ⟨m, n, ψ, Q, P⟩ := b
  rfl

/-- Along a constant map every class restricts to zero. -/
theorem isRestriction_const [TopologicalSpace W] {M : Type} [TopologicalSpace M] (p : W)
    (s : signClasses W) (h : s.1 p (Path.refl p) = 0) (s₀ : signClasses M)
    (hr : CobordismData.IsRestriction (fun _ : M => p) s s₀) (x : M) (γ : Path x x) :
    s₀.1 x γ = 0 :=
  (hr x γ (Path.refl p) fun _ => rfl).symm.trans h

end Ends

/-! ### The homotopy of operators -/

section Operators

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData L φ}
  {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W} {right : ℝ × L'.Y → W} {S₄ w₄ : Set W}
  {φ₄ : AddSubgroup (signClasses W)} (X : CobordismData a b left right S₄ w₄ φ₄)

/-- The surface dual to `w₂` contains no open set off the singular surface. -/
theorem interior_surface (_X : CobordismData a b left right S₄ w₄ φ₄) :
    interior (w₄ \ S₄) = ∅ := by
  refine eq_empty_of_forall_notMem fun m hm => ?_
  obtain ⟨φ, -, hφ, h⟩ := _X.isSurface.2.1 m (interior_subset hm)
  have h1 : (interior ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).ker : Set (Coord 4))).Nonempty := by
    refine ⟨φ m, mem_interior.2 ⟨φ '' (φ.source ∩ interior (w₄ \ S₄)), ?_,
      φ.isOpen_image_source_inter isOpen_interior, mem_image_of_mem _ ⟨hφ, hm⟩⟩⟩
    rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
    exact ((h z hz).1 (interior_subset hz').1).1
  have h2 := Submodule.eq_top_of_nonempty_interior' _ h1
  have h3 : EuclideanSpace.single (2 : Fin 4) (1 : ℝ) ∈
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).ker := h2 ▸ trivial
  simp at h3

/-- Where the local groups have order at most two, some chart is smooth at a given singular point:
the surface is the branch locus of a square. -/
theorem exists_smooth_chart (h : ∀ i, (X.atlas.axes i).card ≤ 2) {p : W} (hp : p ∈ S₄) :
    ∃ i, ∃ x ∈ X.atlas.domain i, X.atlas.chart i x = p ∧
      ContMDiffAt 𝓘(ℝ, Coord 4) (𝓡 4) ∞ (X.atlas.chart i) x :=
  StatementNotions.ConicalBifold.exists_contMDiffAt_chart (X.isConical p hp) hp h

end Operators

section Connections

variable (C : Case) (u : FrameOneForm C.X.atlas)

/-- A cobordism between manifolds without points is a closed 4-manifold. -/
theorem compactSpace_of_isEmpty [IsEmpty C.L.Y] [IsEmpty C.L'.Y] : CompactSpace C.W := by
  refine ⟨?_⟩
  have h := C.X.isEndPair.2.1
  have hl : C.left '' (Iio (-2) ×ˢ univ) = ∅ :=
    eq_empty_of_forall_notMem fun _ ⟨q, _, _⟩ => isEmptyElim q.2
  have hr : C.right '' (Ioi 2 ×ˢ univ) = ∅ :=
    eq_empty_of_forall_notMem fun _ ⟨q, _, _⟩ => isEmptyElim q.2
  rwa [hl, hr, empty_union, compl_empty] at h

/-- Where the switch is zero the operator is the linearised one, with its 2-forms doubled. -/
theorem deformed_zero : C.X.deformed C.α C.β C.c (fun _ => 0) u =
    CobordismData.deformed.doubled (C.X.linearised C.α C.β C.c u) := by
  refine Prod.ext ?_ ?_
  · funext i z
    simp [CobordismData.deformed]
    exact zero_smul ℝ (A := End3) _
  · funext i z μ ν
    simp [CobordismData.deformed]
    exact zero_smul ℝ (A := End3) _

/-- Where it is one the operator is half the sum of that one and its conjugate by the almost complex
structure. -/
theorem deformed_one :
    (2 : ℝ) • C.X.deformed C.α C.β C.c (fun _ => 1) u =
      CobordismData.deformed.doubled (C.X.linearised C.α C.β C.c u) -
        C.X.complexField.valueI (CobordismData.deformed.doubled
          (C.X.linearised C.α C.β C.c (C.X.complexField.oneFormI u))) := by
  refine Prod.ext ?_ ?_
  · funext i z
    simp [CobordismData.deformed, smul_sub, smul_smul]
    norm_num
  · funext i z μ ν
    simp [CobordismData.deformed, smul_sub, smul_smul]
    norm_num

/-- The linearised operator sees nothing outside the domains of the charts. -/
theorem linearised_of_notMem {i : C.X.atlas.Index} {z : Coord 4} (h : z ∉ C.X.atlas.domain i) :
    valueAt (C.X.linearised C.α C.β C.c u) i z = 0 := by
  have h0 : ∀ b,
      valueAt (CobordismData.linearised.operator C.X.metric C.c.form
        (C.X.perturb C.α C.β C.c) b) i z = 0 := fun b => by
    simp only [valueAt, CobordismData.linearised.operator, if_neg h]
    rfl
  by_cases hu : C.c.bundle.IsOneForm u
  · rw [CobordismData.linearised, extendForms_of_isOneForm hu, h0]
  · rw [CobordismData.linearised, extendForms, if_neg hu]
    split_ifs with hv
    · obtain ⟨φ, -, -, hl⟩ := hv.choose_spec.1
      exact tendsto_nhds_unique (hl i z) (by simp only [h0, tendsto_const_nhds])
    · rfl

/-- An instanton has one index: any two framings of the linearised operator give the same. -/
theorem hasIndex_unique {d d' : ℤ} (h : C.X.HasIndex C.α C.β C.c d)
    (h' : C.X.HasIndex C.α C.β C.c d') : d = d' := by
  obtain ⟨ε, ⟨⟨⟨U0, hU, hD⟩, T0, hT⟩, f, rfl, hf⟩, -, g, rfl, hg⟩ := (h.and h').exists
  rw [← hU, ← hT] at hf hg
  have := hf.index_eq hD hg
  omega

/-- At a regular connection the index is the dimension of the kernel, so it is at least zero. -/
theorem nonneg_of_hasIndex_of_isRegular {d : ℤ} (h : C.X.HasIndex C.α C.β C.c d)
    (hr : C.X.IsRegular C.α C.β C.c) : 0 ≤ d := by
  obtain ⟨ε, ⟨⟨⟨U0, hU, hD⟩, T0, hT⟩, f, rfl, hf⟩, -, g, hm, hg⟩ := (h.and hr).exists
  rw [← hU, ← hT] at hf hg
  have := hf.index_eq hD hg
  omega

/-- Good data have no instanton of negative index between critical points. -/
theorem not_hasIndex_neg {d₀ : ℤ} (hX : C.X.IsGood d₀)
    (hα : C.α.form ∈ criticalForms C.a.metric C.a.perturbation C.α.spin)
    (hβ : C.β.form ∈ criticalForms C.b.metric C.b.perturbation C.β.spin)
    (hc : C.X.IsInstanton C.α C.β C.c) {d : ℤ} (hd : d < 0) (hd' : d ≤ d₀) :
    ¬ C.X.HasIndex C.α C.β C.c d := fun h =>
  absurd (nonneg_of_hasIndex_of_isRegular C h (hX C.α C.β C.c hα hβ hc d hd' h)) (not_le.2 hd)

/-- A regular connection whose linearised operator kills a variation that is not zero has positive
index: the index counts the kernel less the cokernel, and not the other way round. -/
theorem pos_of_hasIndex_of_kernel {d : ℤ} (h : C.X.HasIndex C.α C.β C.c d)
    (hr : C.X.IsRegular C.α C.β C.c) {v : FrameOneForm C.X.atlas}
    (hv : ∀ᶠ ε in 𝓝[>] (0 : ℝ), v ∈ C.X.variations C.c ε) (hv0 : v ≠ 0)
    (hker : C.X.linearised C.α C.β C.c v = 0) : 0 < d := by
  obtain ⟨ε, ⟨⟨⟨⟨U0, hU, hD⟩, V0, hV⟩, f', rfl, hf'⟩, -, f, hm, hf⟩, hv⟩ :=
    ((h.and hr).and hv).exists
  have e : (f'.n : ℤ) - f'.m = f.n - f.m := by
    rw [← hU, ← hV] at hf hf'
    have := hf.index_eq hD hf'
    omega
  rcases Nat.eq_zero_or_pos f.n with hn | hn
  · obtain ⟨-, -, hadd, hsmul, hsol⟩ := hf
    have : IsEmpty (Fin f.m) := by rw [hm]; infer_instance
    have : IsEmpty (Fin f.n) := by rw [hn]; infer_instance
    have h0 : C.X.linearised C.α C.β C.c 0 = 0 := (IsLinearMap.mk' _ hD).map_zero
    have hz : (0 : FrameOneForm C.X.atlas) ∈ C.X.variations C.c ε := hU ▸ U0.zero_mem
    refine absurd (congrArg Prod.fst ((hsol 0 (hV ▸ V0.zero_mem) 0).unique
      (y₁ := (v, 0)) (y₂ := (0, 0)) ⟨hv, ?_⟩ ⟨hz, ?_⟩)) hv0
    · exact Prod.ext (by simp [SingularInstanton.Border.extend, hker]) (Subsingleton.elim _ _)
    · exact Prod.ext (by simp [SingularInstanton.Border.extend, h0]) (Subsingleton.elim _ _)
  · omega

end Connections

section Sign

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'}

/-- All complex framings, followed by the placed framing of the finish, orient the operator at the
end of the homotopy in one way. -/
def OneOrientation (C : Between a b) (e : MarkedConnection C.X.atlas univ C.w₄)
    (p : a.OrientedPoint) (q : b.OrientedPoint) (ε : ℝ) : Prop :=
  ∀ f g : SingularInstanton.Border (FrameOneForm C.X.atlas)
      (FrameZeroForm C.X.atlas × FrameTwoForm C.X.atlas),
    f.IsComplexFraming (C.X.deformed p.connection q.connection e fun _ => 1)
        C.X.complexField.oneFormI C.X.complexField.valueI (C.X.variations e ε) (C.X.values e ε)
        (oneFormEvals C.X.atlas) →
    g.IsComplexFraming (C.X.deformed p.connection q.connection e fun _ => 1)
        C.X.complexField.oneFormI C.X.complexField.valueI (C.X.variations e ε) (C.X.values e ε)
        (oneFormEvals C.X.atlas) →
    ∀ᶠ T in Filter.atTop, SingularInstanton.relSign
      (C.X.deformed p.connection q.connection e
        (CobordismData.switch (left := C.left) (right := C.right) T 1))
      (C.X.variations e ε) (C.X.values e ε) (oneFormEvals C.X.atlas)
      (f.append (C.X.placeLate e T q.framing)) (g.append (C.X.placeLate e T q.framing)) = 1

/-- The sign of an instanton depends on no stretch and, where all complex framings followed by the
placed framing of the finish give one orientation, on no complex framing: it is then unique. -/
theorem isInstantonSign_unique (C : Between a b) (e : MarkedConnection C.X.atlas univ C.w₄)
    (p : a.OrientedPoint) (q : b.OrientedPoint)
    (horient : ∀ᶠ ε in 𝓝[>] (0 : ℝ), OneOrientation C e p q ε)
    {σ τ : ℤ} (hσ : C.X.IsInstantonSign e p q σ) (hτ : C.X.IsInstantonSign e p q τ) : σ = τ := by
  obtain ⟨ε, h0, ⟨f, hf, hT⟩, g, hg, hT'⟩ := (horient.and (hσ.and hτ)).exists
  obtain ⟨T, one, key, key'⟩ := ((h0 f g hf hg).and (hT.and hT')).exists
  refine SingularInstanton.TransportSign.eq_sign ?_ key'
  obtain ⟨hl, N, r, k, h0, h1, hm, hk, hc, hsign⟩ := key
  obtain ⟨⟨U0, hU, -⟩, V0, hV⟩ := hl 1 ⟨zero_le_one, le_rfl⟩
  rw [← hU, ← hV] at one hk hsign hl ⊢
  have hlast : (k (Fin.last N)).IsFraming _ U0 V0 (oneFormEvals C.X.atlas) :=
    hk (Fin.last N) 1 ⟨h1 ▸ hm.monotone (Fin.le_last _), by simp [h1]⟩
  obtain ⟨hf', hg', hfg⟩ :=
    SingularInstanton.isFraming_of_relSign_ne_zero (one.trans_ne one_ne_zero)
  have hD := (hl 1 ⟨zero_le_one, le_rfl⟩).isLinearMap
  refine ⟨hl, N, r, k, h0, h1, hm, hk, by rwa [← hU, ← hV] at hc, ?_⟩
  rw [← SingularInstanton.relSign_mul hD hlast hf' hg' (hlast.index_eq hD hf') hfg, one, mul_one]
  exact hsign

/-- On homology the class of a cycle goes to the class of its image. -/
theorem inducedMap_mk (C : Between a b)
    (h : a.differential.ker ≤ b.differential.ker.comap C.X.chainMap ∧
      a.differential.range ≤ b.differential.range.comap C.X.chainMap) (z : a.differential.ker) :
    C.X.inducedMap.hom (QuotientAddGroup.mk z) =
      QuotientAddGroup.mk (⟨C.X.chainMap z, h.1 z.2⟩ : b.differential.ker) := by
  rw [show C.X.inducedMap = _ from dif_pos h]
  rfl

end Sign

/-! ### The cobordism with no points -/

/-- The 4-manifold with no points. -/
abbrev NoPoints₄ : Type := ↥(⊥ : TopologicalSpace.Opens (Coord 4))

/-- It has none. -/
theorem no_point₄ (p : NoPoints₄) : False := p.2.elim

/-- Its bifold structure. -/
abbrev atlas₄ : BifoldAtlas 4 (𝓡 4) NoPoints₄ ∅ := emptyAtlas 4 (𝓡 4) NoPoints₄ no_point₄

/-- Its metric. -/
def metric₄ : BifoldMetric atlas₄ := ⟨nofun, nofun, nofun, nofun⟩

/-- The half cylinders on the manifold with no points. -/
def ends (q : ℝ × NoPoints) : NoPoints₄ := (no_point q.2).elim

/-- A cylindrical end with no points. -/
def voidEnd (T : Set ℝ) (hT : ∃ r, T = Iio r ∨ T = Ioi r) :
    CylindricalEnd metric₄ baseMetric ends T where
  index := nofun
  index_injective := fun i => i.elim
  isHalfLine := hT
  injOn := fun q _ => (no_point q.2).elim
  axes_index := nofun
  domain_index := nofun
  chart_index := nofun
  gram_index := nofun

/-- No perturbation on an end. -/
def voidTerm : EndTerm baseAtlas (∅ : Set NoPoints) where
  cutoff := fun s => Real.smoothTransition (2 * s - 1)
  bump := 0
  auxiliary := []
  contDiff := ⟨Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const), contDiff_const⟩
  cutoff_near := ⟨1 / 2, by norm_num, fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)⟩
  bump_near _ _ := rfl
  far _ hs := ⟨Real.smoothTransition.one_of_one_le (by linarith), rfl⟩

/-- The zero class is the restriction of every class to a space with no points. -/
theorem isRestriction_void (f : NoPoints → NoPoints₄) (s : signClasses NoPoints₄)
    (s₀ : signClasses NoPoints) : CobordismData.IsRestriction f s s₀ :=
  fun x => (no_point x).elim

/-- The cobordism with no points between the data without points. -/
abbrev voidCobordism : CobordismData (voidTwisted (⊥ : AddSubgroup (signClasses NoPoints)))
    (voidTwisted (⊥ : AddSubgroup (signClasses NoPoints))) ends ends (∅ : Set NoPoints₄) ∅
    (⊥ : AddSubgroup (signClasses NoPoints₄)) where
  atlas := atlas₄
  isConical := nofun
  isOriented := nofun
  isConvex := nofun
  metric := metric₄
  leftEnd := voidEnd _ ⟨_, .inl rfl⟩
  rightEnd := voidEnd _ ⟨_, .inr rfl⟩
  isEndPair :=
    haveI : IsEmpty NoPoints₄ := ⟨no_point₄⟩
    ⟨disjoint_left.2 fun m _ => (no_point₄ m).elim, (Set.toFinite _).isCompact,
      fun _ _ => (Set.toFinite _).isClosed, fun _ _ => (Set.toFinite _).isClosed⟩
  isSurface := ⟨isClosed_empty, fun _ h => h.1.elim, fun _ h => h.1.elim⟩
  meetsInCurves := ⟨fun _ _ y => (no_point y).elim, fun _ _ y => (no_point y).elim⟩
  classes_left s _ := ⟨0, zero_mem _, isRestriction_void _ s 0⟩
  surjective_left s₀ _ := ⟨0, zero_mem _, isRestriction_void _ 0 s₀⟩
  classes_right s _ := ⟨0, zero_mem _, isRestriction_void _ s 0⟩
  surjective_right s₀ _ := ⟨0, zero_mem _, isRestriction_void _ 0 s₀⟩
  leftTerm := voidTerm
  rightTerm := voidTerm
  isInvariant_left _ _ _ _ := by simp [voidTerm, Perturbation.eval]
  isInvariant_right _ _ _ _ := by simp [voidTerm, Perturbation.eval]
  complexField := ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  hasField_left i := i.elim
  hasField_right i := i.elim

/-- There is one 1-form on the 4-manifold with no points. -/
theorem oneForm_eq (u v : FrameOneForm atlas₄) : u = v := funext nofun

/-- And one value of the operators. -/
theorem value_eq (u v : FrameZeroForm atlas₄ × FrameTwoForm atlas₄) : u = v :=
  Prod.ext (funext nofun) (funext nofun)

/-- The one marked connection. -/
def voidInstanton : MarkedConnection atlas₄ univ ∅ := marked 4 (𝓡 4) NoPoints₄ no_point₄

variable (p q : (voidTwisted (⊥ : AddSubgroup (signClasses NoPoints))).OrientedPoint)
  (c : MarkedConnection atlas₄ univ (∅ : Set NoPoints₄)) (ε : ℝ)

/-- Every marked connection on it tends to every critical point. -/
theorem isAsymptotic_void {T : Set ℝ} (hT : ∃ r, T = Iio r ∨ T = Ioi r) (T' : Set ℝ)
    (α : MarkedConnection baseAtlas univ (∅ : Set NoPoints)) :
    (voidEnd T hT).IsAsymptotic c α T' :=
  ⟨fun i => i.elim, fun x => x.1.elim, fun x => x.1.elim, ⟨1, one_pos, fun i => i.elim⟩⟩

/-- The one connection is an instanton between any two critical points. -/
theorem isInstanton_void : voidCobordism.IsInstanton p.connection q.connection c :=
  ⟨isAsymptotic_void c _ _ _, isAsymptotic_void c _ _ _, fun i => i.elim⟩

/-- All variations are admitted. -/
theorem variations_eq : voidCobordism.variations c ε =
    ((⊤ : Submodule ℝ (FrameOneForm atlas₄)) : Set (FrameOneForm atlas₄)) :=
  eq_univ_of_forall fun _ =>
    mem_weightedForms ⟨nofun, nofun, nofun, nofun⟩ ⟨∅, isCompact_empty, nofun⟩

/-- All values are admitted. -/
theorem values_eq : voidCobordism.values c ε =
    ((⊤ : Submodule ℝ (FrameZeroForm atlas₄ × FrameTwoForm atlas₄)) :
      Set (FrameZeroForm atlas₄ × FrameTwoForm atlas₄)) :=
  eq_univ_of_forall fun _ => mem_weightedValues _ _ _ ⟨nofun, nofun, nofun, nofun⟩
    ⟨nofun, nofun, nofun, nofun, nofun⟩ nofun ⟨∅, isCompact_empty, nofun⟩

/-- No point evaluation exists. -/
theorem oneFormEvals_eq : oneFormEvals atlas₄ = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim

/-- Every map of the forms is a linear operator. -/
theorem isLinearOn_void (D : FrameOneForm atlas₄ → FrameZeroForm atlas₄ × FrameTwoForm atlas₄) :
    IsLinearOn D (voidCobordism.variations c ε) (voidCobordism.values c ε) :=
  ⟨⟨⊤, (variations_eq c ε).symm, ⟨fun _ _ => value_eq _ _, fun _ _ => value_eq _ _⟩⟩, ⊤,
    (values_eq c ε).symm⟩

/-- Its framings are the borders without equations and without unknowns. -/
theorem isFraming_void_iff {D : FrameOneForm atlas₄ → FrameZeroForm atlas₄ × FrameTwoForm atlas₄}
    {b : Border (FrameOneForm atlas₄) (FrameZeroForm atlas₄ × FrameTwoForm atlas₄)} :
    b.IsFraming D (voidCobordism.variations c ε) (voidCobordism.values c ε) (oneFormEvals atlas₄) ↔
      b.m = 0 ∧ b.n = 0 := by
  have : Subsingleton (FrameOneForm atlas₄) := ⟨oneForm_eq⟩
  have : Subsingleton (FrameZeroForm atlas₄ × FrameTwoForm atlas₄) := ⟨value_eq⟩
  rw [variations_eq, values_eq, oneFormEvals_eq]
  have key (f : Border (FrameOneForm atlas₄) (FrameZeroForm atlas₄ × FrameTwoForm atlas₄))
      (h : f.m = 0 ∧ f.n = 0) : f.IsFraming D ((⊤ : Submodule ℝ (FrameOneForm atlas₄)) : Set _)
        ((⊤ : Submodule ℝ (FrameZeroForm atlas₄ × FrameTwoForm atlas₄)) : Set _) ∅ := by
    obtain ⟨m, n, ψ, Q, M⟩ := f
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := h
    exact SingularInstanton.isFraming_iff_of_subsingleton.2
      ⟨fun i => i.elim0, fun _ => Subsingleton.elim _ _, isUnit_of_subsingleton M⟩
  refine ⟨fun h => ?_, key b⟩
  have hn : b.n = 0 := by
    by_contra hn
    exact h.2.1 ⟨0, Nat.pos_of_ne_zero hn⟩
  have hi := h.index_eq (U0 := ⊤) ⟨fun _ _ => value_eq _ _, fun _ _ => value_eq _ _⟩
    (key ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ ⟨rfl, rfl⟩)
  exact ⟨by change b.n + 0 = 0 + b.m at hi; omega, hn⟩

/-- It has index zero and no other index. -/
theorem hasIndex_void_iff (α β : MarkedConnection baseAtlas univ (∅ : Set NoPoints)) (d : ℤ) :
    voidCobordism.HasIndex α β c d ↔ d = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨ε, -, f, hd, hf⟩ := h.exists
    obtain ⟨h1, h2⟩ := (isFraming_void_iff c ε).1 hf
    rw [h1, h2] at hd
    simpa using hd.symm
  · rintro rfl
    exact .of_forall fun ε => ⟨isLinearOn_void c ε _, ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩, rfl,
      (isFraming_void_iff c ε).2 ⟨rfl, rfl⟩⟩

/-- It is regular. -/
theorem isRegular_void (α β : MarkedConnection baseAtlas univ (∅ : Set NoPoints)) :
    voidCobordism.IsRegular α β c :=
  .of_forall fun ε => ⟨isLinearOn_void c ε _, ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩, rfl,
    (isFraming_void_iff c ε).2 ⟨rfl, rfl⟩⟩

/-- The data are good up to every dimension. -/
theorem isGood_void (d : ℤ) : voidCobordism.IsGood d :=
  fun α β c _ _ _ _ _ _ => isRegular_void c α β

/-- A transport from the framing of the start to one of the finish has the sign one and no
other. -/
theorem transportSign_void_iff (T : ℝ) {σ : ℤ}
    {D : ℝ → FrameOneForm atlas₄ → FrameZeroForm atlas₄ × FrameTwoForm atlas₄}
    {f : Border (FrameOneForm atlas₄) (FrameZeroForm atlas₄ × FrameTwoForm atlas₄)}
    (hf : f.m = 0 ∧ f.n = 0) :
    TransportSign D (voidCobordism.variations c ε) (voidCobordism.values c ε) (oneFormEvals atlas₄)
      (voidCobordism.placeEarly c T p.framing) (f.append (voidCobordism.placeLate c T q.framing))
      σ ↔ σ = 1 := by
  have : Subsingleton (FrameOneForm atlas₄) := ⟨oneForm_eq⟩
  have : Subsingleton (FrameZeroForm atlas₄ × FrameTwoForm atlas₄) := ⟨value_eq⟩
  obtain ⟨h1, h2⟩ := size_eq_zero p.isFraming
  obtain ⟨h3, h4⟩ := size_eq_zero q.isFraming
  have hs : (voidCobordism.placeEarly c T p.framing).m = 0 ∧
      (voidCobordism.placeEarly c T p.framing).n = 0 := ⟨h2, h1⟩
  have ht : (f.append (voidCobordism.placeLate c T q.framing)).m = 0 ∧
      (f.append (voidCobordism.placeLate c T q.framing)).n = 0 :=
    ⟨(congrArg₂ (· + ·) hf.1 h4 : f.m + q.framing.m = 0),
      (congrArg₂ (· + ·) hf.2 h3 : f.n + q.framing.n = 0)⟩
  have key (g : Border (FrameOneForm atlas₄) (FrameZeroForm atlas₄ × FrameTwoForm atlas₄))
      (h : g.m = 0 ∧ g.n = 0) : relSign (D 0) (voidCobordism.variations c ε)
        (voidCobordism.values c ε) (oneFormEvals atlas₄) g
        (voidCobordism.placeEarly c T p.framing) = 1 := by
    have h5 := (isFraming_void_iff c ε (D := D 0)).2 hs
    have h6 := (isFraming_void_iff c ε (D := D 0)).2 h
    rw [variations_eq, values_eq] at h5 h6 ⊢
    obtain ⟨m, n, ψ, Q, M⟩ := g
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := h
    obtain ⟨_, h7⟩ := SingularInstanton.relSign_eq_sign_det h5 hs.1 hs.2 h6
    exact h7.trans (by simp)
  have h8 := key _ hs
  have h9 := key _ ht
  rw [variations_eq, values_eq] at h8 h9 ⊢
  exact (SingularInstanton.transportSign_iff_of_subsingleton hs.1 one_ne_zero h8 h9).trans
    (by rw [mul_one])

/-- The instanton has the sign one. -/
theorem isInstantonSign_void : voidCobordism.IsInstantonSign c p q 1 :=
  .of_forall fun ε => ⟨_, ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0, rfl, fun _ _ i => i.elim0,
    (isFraming_void_iff c ε).2 ⟨rfl, rfl⟩⟩,
    .of_forall fun T => (transportSign_void_iff p q c ε T ⟨rfl, rfl⟩).2 rfl⟩

/-- It has no other sign. -/
theorem sign_of_isInstantonSign {σ : ℤ} (h : voidCobordism.IsInstantonSign c p q σ) : σ = 1 := by
  obtain ⟨ε, f, ⟨k, l, ψ, Q, M, rfl, -, hf⟩, hT⟩ := h.exists
  obtain ⟨T, h⟩ := hT.exists
  exact (transportSign_void_iff p q c ε T ((isFraming_void_iff c ε).1 hf)).1 h

/-- A class of the group carries any marked connection on it to any other. -/
theorem isTwistedIso_void₄ (c c' : MarkedConnection atlas₄ univ (∅ : Set NoPoints₄))
    (τ : FrameZeroForm atlas₄) : IsTwistedIso (⊥ : AddSubgroup (signClasses NoPoints₄)) c c' τ :=
  ⟨⟨nofun, nofun, nofun⟩, nofun, 0, zero_mem _, fun _ _ _ => ⟨fun _ _ _ _ => rfl, fun _ =>
    ⟨fun _ _ _ _ => 1, fun p _ => p.1.elim, fun p _ => p.1.elim, fun p _ => p.1.elim⟩⟩⟩

/-- The only configuration is the class of all marked connections. -/
theorem eq_univ_of_isCounted {O : Set (MarkedConnection atlas₄ univ (∅ : Set NoPoints₄))} {σ : ℤ}
    (h : voidCobordism.IsCounted p O q σ) : O = univ := by
  obtain ⟨c, -, -, rfl, -⟩ := h
  exact eq_univ_of_forall fun c' =>
    ⟨isAsymptotic_void c' _ _ _, nofun, isTwistedIso_void₄ c c' _⟩

/-- Its sign is one. -/
theorem sign_of_isCounted {O : Set (MarkedConnection atlas₄ univ (∅ : Set NoPoints₄))} {σ : ℤ}
    (h : voidCobordism.IsCounted p O q σ) : σ = 1 := by
  obtain ⟨c, -, -, -, h⟩ := h
  exact sign_of_isInstantonSign p q c h

/-- All oriented points without points give one element. -/
theorem point_eq :
    SignedQuotient.point (TwistedFloerData.SamePoint (a := voidTwisted ⊥)) q =
      SignedQuotient.point _ (voidPoint ⊥) :=
  (SignedQuotient.point_eq_zsmul ((samePoint_void q (voidPoint ⊥) 1).2 rfl) isUnit_one).trans
    (one_zsmul _)

/-- A count with one configuration gives its signed end. -/
theorem countValue_single {α β X : Type*} {R : β → β → ℤ → Prop} {N : α → X → β → ℤ → Prop}
    {p : α} {x₀ : X} {v₀ : SignedQuotient R} {q₀ : β} {σ₀ : ℤ} (h₀ : N p x₀ q₀ σ₀)
    (hu : IsUnit σ₀) (hx : ∀ x q σ, N p x q σ → x = x₀)
    (hv : ∀ q σ, N p x₀ q σ → σ • SignedQuotient.point R q = v₀) : countValue R N p = v₀ := by
  have h : ∃! v, ∃ q σ, N p x₀ q σ ∧ IsUnit σ ∧ v = σ • SignedQuotient.point R q :=
    ⟨v₀, ⟨q₀, σ₀, h₀, hu, (hv q₀ σ₀ h₀).symm⟩,
      fun v ⟨q, σ, hN, _, e⟩ => e.trans (hv q σ hN)⟩
  rw [countValue, finsum_eq_single _ x₀ fun x hne => dif_neg fun ⟨_, ⟨q, σ, hN, _⟩, _⟩ =>
    hne (hx x q σ hN), dif_pos h]
  obtain ⟨q, σ, hN, -, e⟩ := h.choose_spec.1
  exact e.trans (hv q σ hN)

/-- The one connection is counted from every point to every point. -/
theorem isCounted_void : voidCobordism.IsCounted p univ q 1 := by
  refine ⟨voidInstanton, isInstanton_void p q _, (hasIndex_void_iff _ _ _ 0).2 rfl, ?_,
    isInstantonSign_void p q _⟩
  exact (eq_univ_of_forall (s := {c' : MarkedConnection atlas₄ univ (∅ : Set NoPoints₄) |
      voidCobordism.leftEnd.IsAsymptotic c' p.connection (Iic (-2)) ∧
        ∃ τ, IsTwistedIso (⊥ : AddSubgroup (signClasses NoPoints₄)) voidInstanton c' τ})
    fun c' => ⟨isAsymptotic_void c' _ _ _, fun i => i.elim,
      isTwistedIso_void₄ voidInstanton c' _⟩).symm

/-- The count is the one point. -/
theorem countValue_void : countValue TwistedFloerData.SamePoint voidCobordism.IsCounted p =
    SignedQuotient.point _ (voidPoint ⊥) :=
  countValue_single (isCounted_void p (voidPoint ⊥)) isUnit_one
    (fun _ q _ h => eq_univ_of_isCounted p q h) fun q σ h => by
      rw [sign_of_isCounted p q h, one_zsmul, point_eq]

/-- The map of the cobordism with no points is the identity of the chain group. -/
theorem chainMap_void :
    voidCobordism.chainMap (SignedQuotient.point _ p) = SignedQuotient.point _ (voidPoint ⊥) := by
  rw [CobordismData.chainMap, countHom_point (fun p q ε h _ => ?_), countValue_void]
  rw [countValue_void, countValue_void, (samePoint_void p q ε).1 h, one_zsmul]

/-- On the homology of the cobordism with no points the class of the point goes to itself. -/
theorem inducedMap_void_point
    (hp : SignedQuotient.point _ (voidPoint ⊥) ∈
      (voidTwisted (⊥ : AddSubgroup (signClasses NoPoints))).differential.ker) :
    voidCobordism.inducedMap.hom (QuotientAddGroup.mk ⟨_, hp⟩) = QuotientAddGroup.mk ⟨_, hp⟩ := by
  rw [GaugeAnalysis.Excision.inducedMap_apply (X := voidCobordism)
    ⟨fun z _ => by simp [differential_void'], fun z hz => by
      obtain ⟨y, rfl⟩ := hz
      simp [differential_void']⟩]
  exact congrArg _ (Subtype.ext (chainMap_void _))

/-! ### Closed flat cobordisms -/

/-- The product of the manifold with no points with the line induces the identity of its group,
as every product does; that group is `ℤ`. -/
theorem inducedMap_void_identity :
    voidCobordism.inducedMap = CategoryTheory.CategoryStruct.id
        (voidTwisted (⊥ : AddSubgroup (signClasses NoPoints))).homology ∧
      Nonempty ((voidTwisted (⊥ : AddSubgroup (signClasses NoPoints))).homology ≃+ ℤ) := by
  refine ⟨(GaugeAnalysis.Excision.inducedMap_eq_id (X := voidCobordism) ?_).2, homology_void⟩
  refine QuotientAddGroup.addMonoidHom_ext _ (Finsupp.addHom_ext fun p n => ?_)
  show voidCobordism.chainMap _ = QuotientAddGroup.mk' _ (Finsupp.single p n)
  rw [show QuotientAddGroup.mk' _ (Finsupp.single p n) = _ from single_eq_zsmul p n,
    map_zsmul, chainMap_void p, point_eq p]

/-- So that map is not zero. -/
theorem inducedMap_void_ne_zero : voidCobordism.inducedMap ≠ 0 := by
  intro h
  obtain ⟨e⟩ := inducedMap_void_identity.2
  have h1 := DFunLike.congr_fun
    (congrArg AddCommGrpCat.Hom.hom (inducedMap_void_identity.1.symm.trans h)) (e.symm 1)
  exact one_ne_zero ((e.apply_symm_apply 1).symm.trans ((congrArg e h1).trans (map_zero e)))

/-! ### Closed flat cobordisms -/

section Closed

open InstantonWeb.FlatModel FlatChart

variable
  (X : CobordismData (FourTorus.emptyData (⊥ : AddSubgroup (signClasses NoPoints)))
    (FourTorus.emptyData (⊥ : AddSubgroup (signClasses NoPoints))) FourTorus.noEnd FourTorus.noEnd
    (∅ : Set FourTorus.Torus) ∅ (⊥ : AddSubgroup (signClasses FourTorus.Torus)))
  (α β : MarkedConnection baseAtlas univ (∅ : Set NoPoints)) (c : MarkedConnection X.atlas univ ∅)

/-- With the standard complex structure the deformed operator agrees there with the linearised one,
its 2-form doubled, whatever the switch: the symbol of that operator is complex linear. -/
theorem deformed_flat {i : X.atlas.Index} {z : Coord 4} (hz : z ∈ X.atlas.domain i)
    (hg : ∀ y, X.metric.gram i y = 1) (hc : c.form i z = 0)
    (hJ : ∀ y, X.complexField.toFun i y = flatJ) (s : FourTorus.Torus → ℝ)
    {u : FrameOneForm X.atlas} (hu : c.bundle.IsOneForm u) :
    (X.deformed α β c s u).1 i z = (X.linearised α β c u).1 i z ∧
      (X.deformed α β c s u).2 i z 0 1 = (2 : ℝ) • (X.linearised α β c u).2 i z 0 1 :=
  haveI : IsEmpty EmptyLink.emptyLink.Y := ⟨no_point⟩
  ClosedCobordism.deformed_flat X α β c hz hg hc hJ s hu

end Closed

/-! ### The sign on closed cobordisms -/

/-- Adding a border with no unknowns and no equations changes nothing. -/
theorem append_empty {U T : Type} (f e : Border U T) (hm : e.m = 0) (hn : e.n = 0) :
    f.append e = f := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  obtain ⟨m', n', ψ', Q', M'⟩ := e
  change m' = 0 at hm
  change n' = 0 at hn
  subst hm hn
  refine congrArg (fun x => (⟨m, n, x⟩ : Border U T)) (Prod.ext (funext fun j => ?_)
    (Prod.ext (funext fun u => funext fun i => ?_) (funext fun i => funext fun j => ?_)))
  · exact Fin.append_left ψ ψ' j
  · exact Fin.append_left (Q u) (Q' u) i
  · exact (Fin.addCases_left (motive := fun _ => ℝ) (left := fun i₁ => Fin.addCases (M i₁) 0 j)
        (right := fun i₂ => Fin.addCases 0 (M' i₂) j) i).trans
      (Fin.addCases_left (motive := fun _ => ℝ) j)

section ClosedSign

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'}
  [IsEmpty L.Y] [IsEmpty L'.Y]

/-- Without ends the switch is one at the end of its run and zero at the start, once the stretch
is at least one. -/
theorem switch_closed {W : Type} {left : ℝ × L.Y → W} {right : ℝ × L'.Y → W} {T : ℝ}
    (hT : 1 ≤ T) :
    CobordismData.switch (left := left) (right := right) T 1 = (fun _ => 1) ∧
      CobordismData.switch (left := left) (right := right) T 0 = fun _ => 0 := by
  have h0 : ∀ m, endTime left (Iio (-1)) m = 0 ∧ endTime right (Ioi 1) m = 0 := fun m =>
    ⟨endTime_of_notMem fun ⟨q, _⟩ => isEmptyElim q.2,
      endTime_of_notMem fun ⟨q, _⟩ => isEmptyElim q.2⟩
  refine ⟨funext fun m => ?_, funext fun m => ?_⟩ <;>
    simp only [CobordismData.switch, (h0 m).1, (h0 m).2]
  · exact Real.smoothTransition.one_of_one_le (by linarith)
  · exact Real.smoothTransition.zero_of_nonpos (by linarith)

variable (C : Between a b) (e : MarkedConnection C.X.atlas univ C.w₄) (p : a.OrientedPoint)
  (q : b.OrientedPoint)

/-- On a closed cobordism the sign does not depend on the complex framing: all complex framings
of the complex linear operator give one orientation, so an instanton has at most one sign. -/
theorem isInstantonSign_unique_closed
    (hmap : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      MapsTo (C.X.linearised p.connection q.connection e) (C.X.variations e ε) (C.X.values e ε))
    (hm : q.framing.m = 0) (hn : q.framing.n = 0) {σ τ : ℤ}
    (hσ : C.X.IsInstantonSign e p q σ) (hτ : C.X.IsInstantonSign e p q τ) : σ = τ := by
  have h0 : ∀ (T : ℝ) (f : Border (FrameOneForm C.X.atlas)
      (FrameZeroForm C.X.atlas × FrameTwoForm C.X.atlas)),
      f.append (C.X.placeLate e T q.framing) = f := by
    intro T f
    generalize q.framing = b at hm hn
    obtain ⟨m, n, ψ, Q, M⟩ := b
    exact append_empty f _ hm hn
  refine GaugeAnalysis.ComplexCobordism.isInstantonSign_unique_of_gluing C.X e p q
    (hmap.mono fun ε hε => ⟨ClosedCobordism.isLinearOn C.X _ _ e ε, hε, fun f g _ _ => ?_⟩) hσ hτ
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
  rw [h0, h0, (switch_closed hT).1]

/-- On a closed cobordism an instanton with a sign is regular, its operator at the start of the
homotopy being the linearised one, and so none with a kernel or a cokernel has a sign. -/
theorem isRegular_of_isInstantonSign
    (hm : p.framing.m = 0) {σ : ℤ} (hσ : IsUnit σ) (h : C.X.IsInstantonSign e p q σ) :
    C.X.IsRegular p.connection q.connection e := by
  refine h.mono fun ε ⟨f, _, hT⟩ => ?_
  obtain ⟨T, ⟨hl, N, r, g, -, -, -, -, -, he⟩, h1⟩ := (hT.and (Filter.eventually_ge_atTop 1)).exists
  have hD : C.X.deformed p.connection q.connection e
      (CobordismData.switch (left := C.left) (right := C.right) T 0) =
        fun u => CobordismData.deformed.doubled (C.X.linearised p.connection q.connection e u) := by
    rw [(switch_closed h1).2]
    exact funext fun u => deformed_zero ⟨C.X, _, _, e⟩ u
  have hl0 := hl 0 ⟨le_rfl, zero_le_one⟩
  simp only [hD] at hl0 he
  have hf : (C.X.placeEarly e T p.framing).IsFraming (fun u => CobordismData.deformed.doubled
      (C.X.linearised p.connection q.connection e u)) (C.X.variations e ε) (C.X.values e ε)
      (oneFormEvals C.X.atlas) := by
    obtain ⟨⟨U0, hU, -⟩, V0, hV⟩ := hl0
    rw [← hU, ← hV] at he ⊢
    exact (SingularInstanton.isFraming_of_relSign_ne_zero fun h0 => by
      rw [h0, zero_mul, zero_mul] at he
      exact hσ.ne_zero he.symm).1
  obtain ⟨f', hm', -, hf'⟩ := isFraming_of_doubled hf
  refine ⟨ClosedCobordism.isLinearOn C.X _ _ e ε, f', hm'.trans ?_, hf'⟩
  generalize p.framing = b at hm
  obtain ⟨m, n, ψ, Q, M⟩ := b
  exact hm

end ClosedSign

/-- The flat four-torus is a cobordism with points: the product connection is an instanton and
the wave is none. -/
theorem torus_example (α β : MarkedConnection baseAtlas univ (∅ : Set NoPoints)) :
    FourTorus.torusCobordism.IsInstanton α β (FourTorus.waveConnection 1 0) ∧
      ¬ FourTorus.torusCobordism.IsInstanton α β (FourTorus.waveConnection 1 1) :=
  ⟨FourTorus.isInstanton_product α β, FourTorus.not_isInstanton_wave α β⟩

/-- The whole four-torus is not a surface dual to `w₂`. -/
theorem isEmpty_torus_univ :
    IsEmpty (CobordismData (FourTorus.emptyData (⊥ : AddSubgroup (signClasses NoPoints)))
      (FourTorus.emptyData (⊥ : AddSubgroup (signClasses NoPoints))) FourTorus.noEnd
      FourTorus.noEnd (∅ : Set FourTorus.Torus) univ
      (⊥ : AddSubgroup (signClasses FourTorus.Torus))) :=
  ⟨fun X => by simpa using interior_surface X⟩

open GaugeAnalysis.Excision.SingularTorus in
/-- The four-torus with the cone angle `π` about a complex two-torus is a cobordism with a singular
surface. -/
theorem singularTorus_example :
    Nonempty (CobordismData (FourTorus.emptyData (⊥ : AddSubgroup (signClasses NoPoints)))
      (FourTorus.emptyData (⊥ : AddSubgroup (signClasses NoPoints))) FourTorus.noEnd
      FourTorus.noEnd singularTorus ∅ (⊥ : AddSubgroup (signClasses FourTorus.Torus))) ∧
      singularTorus.Nonempty :=
  nonempty_singularCobordism

/-- At the product connection on the torus the index is zero, and it is no other number. -/
theorem hasIndex_torus (α β : MarkedConnection baseAtlas univ (∅ : Set NoPoints)) (d : ℤ) :
    FourTorus.torusCobordism.HasIndex α β (FourTorus.waveConnection 1 0) d ↔ d = 0 :=
  ⟨fun h => hasIndex_unique ⟨_, _, _, _⟩ h (FourTorus.hasIndex_product α β),
    fun h => h ▸ FourTorus.hasIndex_product α β⟩

/-- On the torus there are variations and values that are not smooth: the spaces are complete. -/
theorem exists_rough_torus (ε : ℝ) :
    (∃ u ∈ FourTorus.torusCobordism.variations (FourTorus.waveConnection 1 0) ε,
      ¬ FourTorus.torusBundle.IsOneForm u) ∧
    ∃ v ∈ FourTorus.torusCobordism.values (FourTorus.waveConnection 1 0) ε,
      ¬ FourTorus.torusBundle.IsZeroForm v.1 :=
  FourTorus.exists_rough ε

/-- On the torus the variations have five derivatives in square mean and the values four: this is
the order of the sum of the functions `2^(-a k) cos (2π 2^k t)`. -/
theorem orders_torus (ε : ℝ) {a : ℕ} (ha : 0 < a) :
    (FourTorus.formOf (FourTorus.firstComponent (lacunary a)) ∈
        weightedForms (FourTorus.emptyEnd (Iio (-1)) ⟨-1, .inl rfl⟩)
          (FourTorus.emptyEnd (Ioi 1) ⟨1, .inr rfl⟩) FourTorus.torusBundle ε ↔ 5 < a) ∧
      (FourTorus.valueOf (FourTorus.firstComponent (lacunary a)) ∈
        weightedValues (FourTorus.emptyEnd (Iio (-1)) ⟨-1, .inl rfl⟩)
          (FourTorus.emptyEnd (Ioi 1) ⟨1, .inr rfl⟩) FourTorus.torusBundle ε ↔ 4 < a) :=
  FourTorus.lacunary_mem_iff ε ha

/-- The product connection on the torus is not regular: constants are not values of the
operator. -/
theorem not_isRegular_torus (α β : MarkedConnection baseAtlas univ (∅ : Set NoPoints)) :
    ¬ FourTorus.torusCobordism.IsRegular α β (FourTorus.waveConnection 1 0) :=
  FourTorus.not_isRegular_product α β

/-- The torus as a cobordism is not good, its product connection being an instanton of index zero
that is not regular. -/
theorem not_isGood_torus : ¬ FourTorus.torusCobordism.IsGood 1 :=
  FourTorus.not_isGood_torus

/-- A framing over the manifold with no points is empty. -/
theorem size_framing (p : (voidTwisted (⊥ : AddSubgroup (signClasses NoPoints))).OrientedPoint) :
    p.framing.m = 0 ∧ p.framing.n = 0 :=
  ⟨(size_eq_zero p.isFraming).2, (size_eq_zero p.isFraming).1⟩

/-- On the torus, whose operator acts on forms that are not zero, the product connection has at
most one sign, and, having kernel and cokernel, neither the sign one nor minus one. -/
theorem isInstantonSign_torus
    (p q : (voidTwisted (⊥ : AddSubgroup (signClasses NoPoints))).OrientedPoint) :
    (∀ σ τ, FourTorus.torusCobordism.IsInstantonSign (FourTorus.waveConnection 1 0) p q σ →
      FourTorus.torusCobordism.IsInstantonSign (FourTorus.waveConnection 1 0) p q τ → σ = τ) ∧
    ∀ σ, IsUnit σ →
      ¬ FourTorus.torusCobordism.IsInstantonSign (FourTorus.waveConnection 1 0) p q σ := by
  have : IsEmpty EmptyLink.emptyLink.Y := ⟨no_point⟩
  exact ⟨fun σ τ hσ hτ => isInstantonSign_unique_closed ⟨_⟩ _ p q
      (.of_forall (FourTorus.mapsTo_product p.connection q.connection)) (size_framing q).1
      (size_framing q).2 hσ hτ,
    fun σ hu h => FourTorus.not_isRegular_product p.connection q.connection
      (isRegular_of_isInstantonSign ⟨_⟩ _ p q (size_framing p).1 hu h)⟩

open GaugeAnalysis.Excision.TwistedTorus in
/-- The four-torus with the two-torus dual to `w₂` is a cobordism with points on which the product
connection of the twisted bundle is a regular instanton of index zero and no other, counted with
the sign one; it has no other sign. -/
theorem twistedTorus_counted (p q : baseTwisted.OrientedPoint) :
    twistedCobordism.IsInstanton p.connection q.connection twistedConnection ∧
      twistedCobordism.IsRegular p.connection q.connection twistedConnection ∧
      (∀ d, twistedCobordism.HasIndex p.connection q.connection twistedConnection d ↔ d = 0) ∧
      (∃ O, twistedCobordism.IsCounted p O q 1) ∧
      ∀ σ, twistedCobordism.IsInstantonSign twistedConnection p q σ ↔ σ = 1 := by
  have : IsEmpty EmptyLink.emptyLink.Y := ⟨no_point⟩
  refine ⟨isInstanton_twisted _ _, isRegular_twisted _ _,
    fun d => ⟨eq_zero_of_hasIndex_twisted _ _, fun h => h ▸ hasIndex_twisted _ _⟩,
    exists_isCounted_twisted p q,
    fun σ => ⟨fun h => ?_, fun h => h ▸ isInstantonSign_twisted p q⟩⟩
  exact isInstantonSign_unique_closed ⟨twistedCobordism⟩ twistedConnection p q
    (.of_forall (mapsTo_twisted p.connection q.connection)) (framing_level q).1 (framing_level q).2
    h (isInstantonSign_twisted p q)

/-- Where the almost complex structure turns, the end of the sign homotopy is not the operator it
starts from: constants are in the kernel of the operator and not of its complex linear part. -/
theorem deformed_turning_structure
    (α β : InstantonWeb.MarkedConnection baseAtlas univ (∅ : Set NoPoints)) :
    GaugeAnalysis.Excision.turningCobordism.deformed α β (FourTorus.waveConnection 1 0) (fun _ => 1)
        GaugeAnalysis.Excision.constantForm ≠
      GaugeAnalysis.Excision.turningCobordism.deformed α β (FourTorus.waveConnection 1 0) (fun _ => 0)
        GaugeAnalysis.Excision.constantForm :=
  GaugeAnalysis.Excision.deformed_turning_ne α β

open GaugeAnalysis.Excision.TwistedTorus GaugeAnalysis.Excision.TwistedGroup in
/-- With all classes in the group of the torus one counted point holds the instanton and a
connection that is isomorphic to it only with a change of classes: the count is modulo the group
of the cobordism and not modulo the maps of determinant one. -/
theorem twistedTorus_counted_pair (p q : baseTwisted.OrientedPoint) :
    (∃ O, fullCobordism.IsCounted p O q 1 ∧ twistedConnection ∈ O ∧ flippedConnection ∈ O) ∧
      ¬ ∃ τ, IsTwistedIso (⊥ : AddSubgroup (signClasses FourTorus.Torus)) twistedConnection
        flippedConnection τ :=
  ⟨exists_isCounted_pair p q, fun ⟨_, h⟩ => flippedConnection_not_isIso _
    (isIso_of_isTwistedIso_bot h)⟩

/-- A rotation about the second axis. -/
def secondGenerator : End3 := FlatModel.ofMatrix !![0, 0, 1; 0, 0, 0; -1, 0, 0]

open Classical in
/-- The constant form `K dx₀` of that rotation `K` on the torus. -/
def secondForm : FrameOneForm FourTorus.torusAtlas :=
  fun i z μ => if z ∈ FourTorus.torusAtlas.domain i then if μ = 0 then secondGenerator else 0 else 0

/-- It is a smooth 1-form. -/
theorem isOneForm_secondForm : FourTorus.torusBundle.IsOneForm secondForm := by
  have e : secondForm = FourTorus.formOf fun μ _ => if μ = 0 then ![0, 1, 0] else 0 := by
    funext i z μ
    by_cases hz : z ∈ FourTorus.torusAtlas.domain i <;> by_cases hμ : μ = 0 <;>
      simp [secondForm, FourTorus.formOf, hz, hμ, FourTorus.ofTriple_apply, secondGenerator,
        InstantonFloer.Admissible.TorusModel.so3_zero]
    simp [InstantonFloer.Admissible.TorusModel.so3]
  rw [e]
  exact FourTorus.isOneForm_formOf fun μ => ⟨fun _ _ => rfl, contDiff_const⟩

/-- At the wave, where it is `J dx₁`, the linearisation on `K dx₀` is in the plane `01` half the
bracket of `K` and `J`, the self-dual part: the operator is the one at the connection, with its
bracket. -/
theorem linearised_wave_bracket (α β : MarkedConnection baseAtlas univ (∅ : Set NoPoints)) :
    (FourTorus.torusCobordism.linearised α β (FourTorus.waveConnection 1 1) secondForm).2
        (timeCons (1 / 4) 0) (timeCons (1 / 4) 0) 0 1 =
      (2 : ℝ)⁻¹ • FlatModel.ofMatrix !![0, 1, 0; -1, 0, 0; 0, 0, 0] := by
  have : IsEmpty EmptyLink.emptyLink.Y := ⟨no_point⟩
  let z : Coord 4 := timeCons (1 / 4) 0
  have hm : z ∈ FourTorus.torusAtlas.domain z := Metric.mem_ball_self (by norm_num)
  have hs : Real.sin (2 * Real.pi * z 0) = 1 := by
    show Real.sin (2 * Real.pi * (1 / 4)) = 1
    rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hu : ∀ ν, (fun y => secondForm z y ν) =ᶠ[𝓝 z]
      fun _ => if ν = 0 then secondGenerator else 0 :=
    fun ν => by
      filter_upwards [(FourTorus.torusAtlas.isOpen_domain z).mem_nhds hm] with y hy
      exact if_pos hy
  have hp : ∀ μ ν, pderiv μ (fun y => secondForm z y ν) z = 0 := fun μ ν => by
    rw [pderiv, (hu ν).fderiv_eq]
    simp
  have ha : ∀ μ ν, covCurl (FourTorus.waveConnection 1 1).form secondForm z z ν μ =
      -covCurl (FourTorus.waveConnection 1 1).form secondForm z z μ ν := fun μ ν => by
    simp only [covCurl]
    abel
  have hl : (FourTorus.torusCobordism.linearised α β (FourTorus.waveConnection 1 1) secondForm).2
      z z 0 1 = selfDual FourTorus.torusMetric
        (covCurl (FourTorus.waveConnection 1 1).form secondForm) z z 0 1 := by
    rw [ClosedCobordism.linearised_eq FourTorus.torusCobordism α β (FourTorus.waveConnection 1 1)
      (.of_isOneForm isOneForm_secondForm)]
    exact (if_pos hm).trans (by simp)
  refine hl.trans
      ((FlatChart.selfDual_flat (g := FourTorus.torusMetric) (i := z) (z := z) rfl _ ha).1.trans ?_)
  simp [covCurl, hp, fun ν => (hu ν).eq_of_nhds, FourTorus.waveConnection, FourTorus.waveForm, hm,
    hs, secondGenerator, FlatModel.generator, FlatModel.ofMatrix, ← map_mul, ← map_sub]
  rw [← smul_neg, ← map_neg]
  refine congrArg (fun m => (2 : ℝ)⁻¹ • Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) m) ?_
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- At the product connection of the torus the operator is `d⁺` and the adjoint of `d` on the whole
Sobolev space: the function is the divergence, and on `dx₀ ∧ dx₁` stands half the sum of the
components `01` and `23` of `du`. -/
theorem linearised_torus_flat (α β : MarkedConnection baseAtlas univ (∅ : Set NoPoints)) {ε : ℝ}
    {u : FrameOneForm FourTorus.torusAtlas}
    (hu : u ∈ FourTorus.torusCobordism.variations (FourTorus.waveConnection 1 0) ε) {z : Coord 4}
    (hz : z ∈ FourTorus.torusAtlas.domain z) :
    (FourTorus.torusCobordism.linearised α β (FourTorus.waveConnection 1 0) u).1 z z =
        ∑ μ, pderiv μ (fun y => u z y μ) z ∧
      (FourTorus.torusCobordism.linearised α β (FourTorus.waveConnection 1 0) u).2 z z 0 1 =
        (2 : ℝ)⁻¹ • (pderiv 0 (fun y => u z y 1) z - pderiv 1 (fun y => u z y 0) z +
          (pderiv 2 (fun y => u z y 3) z - pderiv 3 (fun y => u z y 2) z)) := by
  have : IsEmpty EmptyLink.emptyLink.Y := ⟨no_point⟩
  exact ClosedCobordism.linearised_flat FourTorus.torusCobordism α β
    (FourTorus.waveConnection 1 0) hz (fun _ => rfl)
    (congrFun (congrFun (FourTorus.waveForm_zero 1) z) z)
    (isC1_of_mem_weightedForms hu)

/-- There the homotopy to the complex linear part is constant: the deformed operator is the
linearised one with its 2-form doubled at every switch. -/
theorem deformed_torus_flat (α β : MarkedConnection baseAtlas univ (∅ : Set NoPoints))
    (s : FourTorus.Torus → ℝ) {u : FrameOneForm FourTorus.torusAtlas}
    (hu : FourTorus.torusBundle.IsOneForm u) {z : Coord 4}
    (hz : z ∈ FourTorus.torusAtlas.domain z) :
    (FourTorus.torusCobordism.deformed α β (FourTorus.waveConnection 1 0) s u).1 z z =
        (FourTorus.torusCobordism.linearised α β (FourTorus.waveConnection 1 0) u).1 z z ∧
      (FourTorus.torusCobordism.deformed α β (FourTorus.waveConnection 1 0) s u).2 z z 0 1 =
        (2 : ℝ) •
          (FourTorus.torusCobordism.linearised α β (FourTorus.waveConnection 1 0) u).2 z z 0 1 := by
  have : IsEmpty EmptyLink.emptyLink.Y := ⟨no_point⟩
  exact deformed_flat FourTorus.torusCobordism α β (FourTorus.waveConnection 1 0) hz
    (fun _ => rfl) (congrFun (congrFun (FourTorus.waveForm_zero 1) z) z) (fun _ => rfl) s hu

/-! ### Instantons and the linearised equation on the flat line -/

section Line

open InstantonWeb.FlatModel InstantonWeb.FlatCylinder

/-- The step from the product connection to `J dx` is a solution for the term that cancels the
self-dual part of its curvature.  Without a term it is none, and with that term it does not solve
the equation from the product connection back to the product connection. -/
theorem solves_step :
    CobordismData.IsInstanton.Solves LineModel.earlyEnd LineModel.lateEnd (spaceMarked 0)
        (spaceMarked 1) LineModel.stepConnection
        (fun i z μ ν => -selfDual LineModel.lineMetric (curvature LineModel.stepForm) i z μ ν) ∧
      ¬ CobordismData.IsInstanton.Solves LineModel.earlyEnd LineModel.lateEnd (spaceMarked 0)
        (spaceMarked 1) LineModel.stepConnection (fun _ _ _ _ => 0) ∧
      ¬ CobordismData.IsInstanton.Solves LineModel.earlyEnd LineModel.lateEnd (spaceMarked 0)
        (spaceMarked 0) LineModel.stepConnection
        (fun i z μ ν => -selfDual LineModel.lineMetric (curvature LineModel.stepForm) i z μ ν) := by
  refine ⟨⟨LineModel.isAsymptotic_step.1, LineModel.isAsymptotic_step.2,
    fun i z _ μ ν => add_neg_cancel _⟩, fun h => ?_, fun h => LineModel.not_isAsymptotic_step h.2.1⟩
  obtain ⟨t, ht⟩ := LineModel.exists_deriv_step
  have h1 := h.2.2 (0 : Fin 3) (timeCons t 0) trivial 0 1
  rw [show LineModel.stepConnection.form = LineModel.stepForm from rfl,
    LineModel.selfDual_curvature_step] at h1
  rw [add_zero] at h1
  rcases (smul_eq_zero (R := ℝ) (M := End3)).1 h1 with h2 | h2
  · simp [timeCons, ht] at h2
  · exact LineModel.generator_ne_zero h2

/-- An instanton is asymptotic at both ends: the step, which starts at the product connection and
tends to `J dx`, is none from `J dx` to `J dx`, whatever equation it solves. -/
theorem solves_asks_start :
    ¬ CobordismData.IsInstanton.Solves LineModel.earlyEnd LineModel.lateEnd (spaceMarked 1)
      (spaceMarked 1) LineModel.stepConnection
      (fun i z μ ν => -selfDual LineModel.lineMetric (curvature LineModel.stepForm) i z μ ν) :=
  GaugeAnalysis.Excision.not_solves_step_fromOne.2

/-- The step lies between the product connection and `J dx`, to which it tends at the two ends, and
neither from the one to itself nor from the other to itself. -/
theorem isBetween_step :
    Supplements.IsBetween LineModel.earlyEnd LineModel.lateEnd (spaceMarked 0) (spaceMarked 1)
        LineModel.stepConnection ∧
      ¬ Supplements.IsBetween LineModel.earlyEnd LineModel.lateEnd (spaceMarked 0) (spaceMarked 0)
        LineModel.stepConnection ∧
      ¬ Supplements.IsBetween LineModel.earlyEnd LineModel.lateEnd (spaceMarked 1) (spaceMarked 1)
        LineModel.stepConnection :=
  ⟨LineModel.isAsymptotic_step, fun h => LineModel.not_isAsymptotic_step h.2, fun h =>
    GaugeAnalysis.Excision.not_solves_step_fromOne.2 ⟨h.1, h.2, fun _ _ _ _ _ => add_neg_cancel _⟩⟩

/-- A term quadratic in the connection is differentiated at the connection: at the constant form
`J dx₂` along itself the term `B₂²` contributes its derivative `2 J²`. -/
theorem linearised_operator_quadratic (z : Coord 4) :
    (CobordismData.linearised.operator LineModel.lineMetric
        (fun _ _ μ => if μ = 2 then generator else 0)
        (fun B i y μ ν => if μ = 0 ∧ ν = 1 then B i y 2 * B i y 2 else 0)
        (fun _ _ μ => if μ = 2 then generator else 0)).2 (0 : Fin 3) z 0 1 =
      (2 : ℝ) • (generator * generator) :=
  GaugeAnalysis.Excision.linearised_operator_square z

/-- Placed framings are zero up to a length one inside the end, and the time of an end is zero where
it meets the compact part. -/
theorem placed_vanish_at_compact_part (T : ℝ) (v : PairPaths (FlatModel.smoothAtlas 3)) :
    CobordismData.placeEarly.moved T v (-2) = 0 ∧ CobordismData.placeLate.moved T v 2 = 0 ∧
      Filter.Tendsto (fun t : ℝ => endTime (id : ℝ × Unit → ℝ × Unit) (Iio (-1)) (t, ()))
        (nhdsWithin (-1) (Iio (-1))) (nhds 0) :=
  ⟨((GaugeAnalysis.Excision.placed_boundary T v).1 le_rfl).1,
    ((GaugeAnalysis.Excision.placed_boundary T v).2 le_rfl).1,
    GaugeAnalysis.Excision.tendsto_endTime_boundary⟩

/-- Only a linear operator has an index: a bijection of the line that is not linear has not the
index zero. -/
theorem not_hasIndex_nonlinear :
    ¬ CobordismData.HasIndex.Framed (fun x : ℝ => x ^ 3) univ univ ∅ 0 :=
  GaugeAnalysis.Excision.not_framed_cube.2

/-- A second half cylinder that runs into a point of the manifold is no end either. -/
theorem not_isEndPair_right_runs_in :
    ¬ CobordismData.IsEndPair GaugeAnalysis.Excision.tailsLine
      (fun q : ℝ × Unit => Real.exp (1 - q.1)) :=
  GaugeAnalysis.Excision.not_isEndPair_rightPunctured.2.2.2

/-- On a constant form the linearisation at the product connection of a term that copies the
component `2` of the form into the plane `01` is that component. -/
theorem linearised_operator_term (z : Coord 4) :
    (CobordismData.linearised.operator LineModel.lineMetric (fun _ _ _ => 0)
        (fun B i y μ ν => if μ = 0 ∧ ν = 1 then B i y 2 else 0)
        (fun _ _ μ => if μ = 2 then generator else 0)).2 (0 : Fin 3) z 0 1 = generator := by
  let u : FrameOneForm LineModel.lineAtlas := fun _ _ μ => if μ = 2 then generator else 0
  let B : FrameOneForm LineModel.lineAtlas := fun _ _ _ => 0
  let i : LineModel.lineAtlas.Index := (0 : Fin 3)
  have hc : ∀ a b, covCurl B u i z a b = 0 := fun a b => by simp [covCurl, pderiv, u, B]
  have hs : selfDual LineModel.lineMetric (covCurl B u) i z 0 1 = 0 :=
    (FarTopology.Excision.FlatChart.selfDual_flat (i := i) (z := z) rfl _
      fun a b => by rw [hc, hc, neg_zero]).1.trans (by simp [hc, smul_zero_end])
  have hf : ∀ s : ℝ, (B + s • u) i z 2 = s • generator := fun s => by
    show (0 : End3) + s • (if (2 : Fin 4) = 2 then generator else 0) = _
    rw [if_pos rfl, zero_add]
  have hd : deriv (fun s : ℝ => (B + s • u) i z 2) 0 = generator := by
    rw [funext hf]
    exact ((hasDerivAt_id (0 : ℝ)).smul_const generator).deriv.trans (one_smul ℝ generator)
  have hz : z ∈ LineModel.lineAtlas.domain i := trivial
  show (CobordismData.linearised.operator LineModel.lineMetric B
    (fun B i y μ ν => if μ = 0 ∧ ν = 1 then B i y 2 else 0) u).2 i z 0 1 = _
  simp only [CobordismData.linearised.operator, if_pos hz, and_self, if_true]
  rw [hs, hd, zero_add]

/-- On an end of the flat line the standard structure takes the direction of time to the first
coordinate field of space, with that sign. -/
theorem hasField_line :
    CylindricalEnd.HasField LineModel.earlyEnd LineModel.lineField LineModel.spaceField := by
  intro i t _ x _
  refine ⟨rfl, fun k => ?_⟩
  fin_cases k <;>
    simp [LineModel.lineField, FarTopology.Excision.FlatChart.flatJ, LineModel.spaceField]

/-- The projection of the plane onto a line has one framed index, one: it has one unknown more
than equations, which needs one equation. -/
theorem framed_fst :
    CobordismData.HasIndex.Framed (Prod.fst : ℝ × ℝ → ℝ) univ univ {Prod.snd} 1 := by
  refine ⟨⟨⟨⊤, Submodule.top_coe, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩, ⊤, Submodule.top_coe⟩,
    ⟨0, 1, Fin.elim0, fun u _ => u.2, 0⟩, rfl, fun j => j.elim0, fun _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun f _ y => ⟨((f, y 0), Fin.elim0), ⟨trivial, ?_⟩, ?_⟩⟩
  · refine Prod.ext (by simp [Border.extend]) (funext fun k => ?_)
    fin_cases k
    simp [Border.extend, Border.Q, Border.M, Border.m]
  · rintro x ⟨-, hx⟩
    have h1 := congrArg Prod.fst hx
    have h2 := congrFun (congrArg Prod.snd hx) 0
    simp [Border.extend, Border.Q, Border.M, Border.m, Border.ψ] at h1 h2
    exact Prod.ext (Prod.ext h1 h2) (funext fun k => k.elim0)

/-- The inclusion of a line into the plane has the framed index minus one: it has one equation more
than unknowns, which needs one unknown. -/
theorem framed_inl :
    CobordismData.HasIndex.Framed (fun x : ℝ => (x, (0 : ℝ))) univ univ ∅ (-1) := by
  refine ⟨⟨⟨⊤, Submodule.top_coe, ⟨fun _ _ => by simp, fun _ _ => by simp⟩⟩, ⊤,
    Submodule.top_coe⟩, ⟨1, 0, fun _ => (0, 1), fun _ => Fin.elim0, 0⟩, rfl, fun _ => trivial,
    fun i => i.elim0, fun _ _ _ _ => funext fun i => i.elim0,
    fun _ _ _ => funext fun i => i.elim0, fun f _ y =>
      ⟨(f.1, fun _ => f.2), ⟨trivial, ?_⟩, ?_⟩⟩
  · refine Prod.ext ?_ (funext fun k => k.elim0)
    show (f.1, (0 : ℝ)) + ∑ _ : Fin 1, f.2 • ((0 : ℝ), (1 : ℝ)) = f
    simp
  · rintro ⟨x, r⟩ ⟨-, hx⟩
    have h1 : (x, (0 : ℝ)) + ∑ k : Fin 1, r k • ((0 : ℝ), (1 : ℝ)) = f := congrArg Prod.fst hx
    simp only [Finset.univ_unique, Finset.sum_singleton, Prod.smul_mk, smul_eq_mul, mul_zero,
      mul_one, Prod.mk_add_mk, add_zero, zero_add] at h1
    refine Prod.ext (show x = f.1 from congrArg Prod.fst h1) (funext fun k => ?_)
    rw [Subsingleton.elim k default]
    exact congrArg Prod.snd h1

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
/-- A path placed on an end is met there shifted, at `-T` on the first and at `T` on the second,
and reading it back gives the path. -/
theorem placed_shift (v : PairPaths (FlatModel.smoothAtlas 3)) {T : ℝ} (hT : 3 ≤ T) :
    CobordismData.placeEarly.moved T v (-T) = v 0 ∧ CobordismData.placeLate.moved T v T = v 0 ∧
      CobordismData.placeEarly.back T (CobordismData.placeEarly.moved T v) 0 = v 0 ∧
      CobordismData.placeLate.back T (CobordismData.placeLate.moved T v) 0 = v 0 := by
  have h2 : Real.smoothTransition (T - 2) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [CobordismData.placeEarly.moved, CobordismData.placeLate.moved,
      CobordismData.placeEarly.back, CobordismData.placeLate.back, translate, neg_neg, h2]

/-- On each end the distance from the compact part is zero at the times `-2` and `2`, a length one
inside the end, and at least one from the time at which only the perturbation of the end is left. -/
theorem perturb_distances :
    CobordismData.perturb.earlyDistance (-2) = 0 ∧ CobordismData.perturb.lateDistance 2 = 0 ∧
      (∀ t ≤ (-3 : ℝ), 1 ≤ CobordismData.perturb.earlyDistance t) ∧
      ∀ t ≥ (3 : ℝ), 1 ≤ CobordismData.perturb.lateDistance t := by
  refine ⟨by norm_num [CobordismData.perturb.earlyDistance],
    by norm_num [CobordismData.perturb.lateDistance], fun t ht => ?_, fun t ht => ?_⟩ <;>
    simp only [CobordismData.perturb.earlyDistance, CobordismData.perturb.lateDistance] <;>
    linarith

set_option synthInstance.maxHeartbeats 100000 in
/-- So far out on each end the perturbation of the slice is the whole perturbation of the end,
read at the slice of that time. -/
theorem term_far (η : EndTerm (FlatModel.smoothAtlas 3) (∅ : Set (Coord 3)))
    (π : Perturbation (FlatModel.smoothAtlas 3) univ (∅ : Set (Coord 3)))
    {P : BifoldBundle (FlatModel.smoothAtlas 3)} (L : SpinLift P (univ \ (∅ ∪ ∅)))
    (B : FrameOneForm (FlatModel.smoothAtlas 3)) {t : ℝ} (ht : t ≤ -3) :
    η.term FlatModel.flatMetric π L (CobordismData.perturb.earlyDistance t) B =
        π.gradient FlatModel.flatMetric L B ∧
      η.term FlatModel.flatMetric π L (CobordismData.perturb.lateDistance (-t)) B =
        π.gradient FlatModel.flatMetric L B := by
  obtain ⟨h1, h2⟩ := η.far _ (perturb_distances.2.2.1 t ht)
  obtain ⟨h3, h4⟩ := η.far _ (perturb_distances.2.2.2 (-t) (by linarith))
  refine ⟨?_, ?_⟩
  · funext i x μ
    simp [EndTerm.term, h1, h2, FlatModel.zero_smul_end]
  · funext i x μ
    simp [EndTerm.term, h3, h4, FlatModel.zero_smul_end]

/-- A chain map carries the class of a cycle to that of its image, not to the default. -/
theorem inducedMap_of_isChainMap {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
    {φ' : AddSubgroup (signClasses L'.Y)} {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'}
    (C : Between a b) (h : CobordismData.IsChainMap C.X.chainMap) (z : a.differential.ker) :
    ∃ hz : b.differential (C.X.chainMap z) = 0,
      C.X.inducedMap.hom (QuotientAddGroup.mk z) =
        QuotientAddGroup.mk (⟨C.X.chainMap z, hz⟩ : b.differential.ker) :=
  ⟨_, GaugeAnalysis.Excision.inducedMap_apply (GaugeAnalysis.Excision.le_comap_of_isChainMap h) z⟩

/-- Cobordisms there and back whose composite on chains is homotopic to the identity induce maps
that compose to the identity. -/
theorem inducedMap_comp_eq_id {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
    {φ' : AddSubgroup (signClasses L'.Y)} {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'}
    (C : Between a b) (D : Between b a) (hX : CobordismData.IsChainMap C.X.chainMap)
    (hZ : CobordismData.IsChainMap D.X.chainMap)
    (H : a.Chain →+ a.Chain)
    (h : ∀ z, D.X.chainMap (C.X.chainMap z) - z = a.differential (H z) + H (a.differential z)) :
    CategoryTheory.CategoryStruct.comp C.X.inducedMap D.X.inducedMap =
      CategoryTheory.CategoryStruct.id a.homology := by
  refine AddCommGrpCat.ext fun y => ?_
  induction y using QuotientAddGroup.induction_on with
  | H z =>
    obtain ⟨hb, e⟩ := inducedMap_of_isChainMap C hX z
    obtain ⟨ha, e'⟩ := inducedMap_of_isChainMap D hZ ⟨C.X.chainMap z, hb⟩
    show D.X.inducedMap.hom (C.X.inducedMap.hom (QuotientAddGroup.mk z)) = QuotientAddGroup.mk z
    rw [e, e']
    refine (QuotientAddGroup.eq_iff_sub_mem).2 (AddSubgroup.mem_addSubgroupOf.2 ⟨H z, ?_⟩)
    have hz : a.differential z = 0 := z.2
    have := h z
    rw [hz, map_zero, add_zero] at this
    exact this.symm

/-- The count of a cobordism respects the relations of the oriented points. -/
def CountRespects {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
    {φ' : AddSubgroup (signClasses L'.Y)} {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'}
    (C : Between a b) : Prop :=
  ∀ p p' ε, TwistedFloerData.SamePoint p p' ε → IsUnit ε →
    countValue TwistedFloerData.SamePoint C.X.IsCounted p =
      ε • countValue TwistedFloerData.SamePoint C.X.IsCounted p'

/-- The point `O` is the only one counted from `p`, and all its readings say `σ` times `q`. -/
def CountsOnly {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
    {φ' : AddSubgroup (signClasses L'.Y)} {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'}
    (C : Between a b) (p : a.OrientedPoint) (O : Set (MarkedConnection C.X.atlas univ C.w₄))
    (q : b.OrientedPoint) (σ : ℤ) : Prop :=
  C.X.IsCounted p O q σ ∧ IsUnit σ ∧ (∀ O' q' σ', C.X.IsCounted p O' q' σ' → O' = O) ∧
    ∀ q' σ', C.X.IsCounted p O q' σ' →
      σ' • SignedQuotient.point TwistedFloerData.SamePoint q' =
        σ • SignedQuotient.point TwistedFloerData.SamePoint q

/-- A point from which one instanton of index zero is counted goes to its far end with its sign,
where the count respects the relations of the oriented points. -/
theorem chainMap_point_of_unique {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
    {φ' : AddSubgroup (signClasses L'.Y)} {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'}
    (C : Between a b) (p : a.OrientedPoint) (q : b.OrientedPoint) {O σ}
    (hrel : CountRespects C) (h : CountsOnly C p O q σ) :
    C.X.chainMap (SignedQuotient.point _ p) = σ • SignedQuotient.point _ q := by
  rw [CobordismData.chainMap, countHom_point hrel p]
  exact countValue_single h.1 h.2.1 h.2.2.1 h.2.2.2

section Functorial

variable {L L' L'' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {φ'' : AddSubgroup (signClasses L''.Y)}
  {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'} {c : TwistedFloerData L'' φ''}

/-- Cobordisms whose chain map is the composite of two chain maps induce the composite, in the
order of the arrows. -/
theorem inducedMap_composite (C : Between a b) (D : Between b c) (E : Between a c)
    (hX : CobordismData.IsChainMap C.X.chainMap) (hX' : CobordismData.IsChainMap D.X.chainMap)
    (h : E.X.chainMap = D.X.chainMap.comp C.X.chainMap) :
    E.X.inducedMap = CategoryTheory.CategoryStruct.comp C.X.inducedMap D.X.inducedMap :=
  (GaugeAnalysis.Excision.inducedMap_eq_comp hX hX' h).2

/-- With no instanton counted with a sign one or minus one the maps are zero. -/
theorem chainMap_of_none (C : Between a b) (h : ∀ p O q σ, C.X.IsCounted p O q σ → ¬ IsUnit σ) :
    C.X.chainMap = 0 ∧ C.X.inducedMap = 0 :=
  GaugeAnalysis.Excision.chainMap_eq_zero h

end Functorial

section Frames

section End

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  {S₄ w₄ : Set W} {A : BifoldAtlas 4 (𝓡 4) W S₄} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S w : Set M} {A₃ : BifoldAtlas 3 (𝓡 3) M S}
  {g : BifoldMetric A} {g₃ : BifoldMetric A₃} {collar : ℝ × M → W} {T T' : Set ℝ}
  {e : CylindricalEnd g g₃ collar T} {c : MarkedConnection A univ w₄}
  {α : MarkedConnection A₃ univ w}

/-- At the times in `T'` the changes between the frames of the charts of an end are those of the
bundle of `α`. -/
def HasStillFrames (e : CylindricalEnd g g₃ collar T) (c : MarkedConnection A univ w₄)
    (α : MarkedConnection A₃ univ w) (T' : Set ℝ) : Prop :=
  ∀ i j x y, A₃.IsRegularPoint i x → A₃.IsRegularPoint j y → A₃.chart i x = A₃.chart j y →
    ∀ t ∈ T', c.bundle.transition (e.index i) (e.index j) (timeCons t x) (timeCons t y) =
      α.bundle.transition i j x y

/-- At the times in `T'` all derivatives of the form of `c` are bounded over each compact part of a
chart of the slice. -/
def HasBoundedForm (e : CylindricalEnd g g₃ collar T) (c : MarkedConnection A univ w₄)
    (T' : Set ℝ) : Prop :=
  ∀ i C, IsCompact C → C ⊆ A₃.domain i → ∀ (k : ℕ) (μ : Fin 4), ∃ K : ℝ, ∀ t ∈ T', ∀ x ∈ C,
    ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => c.form (e.index i) (timeCons p.1 p.2) μ) (t, x)‖ ≤ K

/-- On a part of an end where a connection is asymptotic to `α`, all derivatives of its form are
bounded. -/
theorem hasBoundedForm_of_isAsymptotic (h : e.IsAsymptotic c α T') (hT : T' ⊆ T) :
    HasBoundedForm e c T' := by
  intro i C hC hCi k μ
  obtain ⟨δ, hδ, h⟩ := h.2.2.2
  obtain ⟨b, hb⟩ := h i C hC hCi k
  have hexp (t : ℝ) : b * Real.exp (-δ * |t|) ≤ |b| := by
    refine (mul_le_mul_of_nonneg_right (le_abs_self b) (Real.exp_pos _).le).trans ?_
    refine mul_le_of_le_one_right (abs_nonneg b) (Real.exp_le_one_iff.2 ?_)
    nlinarith [abs_nonneg t]
  cases μ using Fin.cases with
  | zero =>
    refine ⟨|b|, fun t ht x hx => ?_⟩
    have h1 := (hb t ht x hx).1.trans (hexp t)
    simpa [CylindricalEnd.oneFormPath] using h1
  | succ ν =>
    have ha : ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => α.form i p.2 ν) (univ ×ˢ A₃.domain i) :=
      (α.isConnection.1 i ν).comp contDiff_snd.contDiffOn fun _ hp => hp.2
    have hd {t : ℝ} {x : Coord 3} (hx : x ∈ C) :
        ContDiffAt ℝ k (fun p : ℝ × Coord 3 => α.form i p.2 ν) (t, x) :=
      (ha.contDiffAt ((isOpen_univ.prod (A₃.isOpen_domain i)).mem_nhds ⟨trivial, hCi hx⟩)).of_le
        (mod_cast le_top)
    obtain ⟨K, hK⟩ := hC.exists_bound_of_continuousOn
      (f := fun x => iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => α.form i p.2 ν) (0, x))
      fun x hx => (((hd hx).continuousAt_iteratedFDeriv le_rfl).comp
        (by fun_prop : ContinuousAt (fun x : Coord 3 => ((0 : ℝ), x)) x)).continuousWithinAt
    refine ⟨|b| + K, fun t ht x hx => ?_⟩
    have h1 := ((hb t ht x hx).2 ν).trans (hexp t)
    have h2 := hK x hx
    have h3 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun p : ℝ × Coord 3 => α.form i p.2 ν) k
      (t, 0) (0, x)
    simp only [Prod.mk_add_mk, zero_add, add_zero, Prod.snd_add] at h3
    rw [h3] at h2
    have hf : ContDiffAt ℝ k
        (fun p : ℝ × Coord 3 => c.form (e.index i) (timeCons p.1 p.2) ν.succ) (t, x) := by
      exact (((c.isConnection.1 (e.index i) ν.succ).comp
        GaugeAnalysis.ExcisionWeights.contDiff_timeCons.contDiffOn
        (GaugeAnalysis.ExcisionWeights.mapsTo_timeCons e i)).contDiffAt
          (((GaugeAnalysis.Excision.isOpen_halfLine e).prod (A₃.isOpen_domain i)).mem_nhds
            ⟨hT ht, hCi hx⟩)).of_le (mod_cast le_top)
    have h4 := fun_iteratedFDeriv_add_apply (hf.sub (hd hx)) (hd hx)
    simp only [sub_add_cancel] at h4
    rw [h4]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)

end End

variable (C : Case)

/-- The connection tends to the connections of the two ends. -/
def HasLimits : Prop :=
  C.X.leftEnd.IsAsymptotic C.c C.α (Iic (-2)) ∧ C.X.rightEnd.IsAsymptotic C.c C.β (Ici 2)

/-- Where a connection has limits at the ends, the frames of the charts do not turn with time there:
the changes between them are those of the limits. -/
theorem hasStillFrames_of_hasLimits (h : HasLimits C) :
    HasStillFrames C.X.leftEnd C.c C.α (Iio (-1)) ∧ HasStillFrames C.X.rightEnd C.c C.β (Ioi 1) :=
  ⟨h.1.1, h.2.1⟩

/-- In these frames its form is bounded with all derivatives over the half cylinders on the compact
parts of the charts.  So the derivatives with the connection and those in the coordinates give the
same Sobolev spaces. -/
theorem hasBoundedForm_of_hasLimits (h : HasLimits C) :
    HasBoundedForm C.X.leftEnd C.c (Iic (-2)) ∧ HasBoundedForm C.X.rightEnd C.c (Ici 2) :=
  ⟨hasBoundedForm_of_isAsymptotic h.1 (Iic_subset_Iio.2 (by norm_num)),
    hasBoundedForm_of_isAsymptotic h.2 (Ici_subset_Ioi.2 (by norm_num))⟩

/-- Every instanton has limits. -/
theorem hasLimits_of_isInstanton (h : C.X.IsInstanton C.α C.β C.c) : HasLimits C :=
  ⟨h.1, h.2.1⟩

end Frames

section Weights

variable (C : Case) {ε : ℝ}

/-- The variations and the values are linear spaces. -/
theorem spaces_linear (ε : ℝ) :
    (∃ E : Submodule ℝ (FrameOneForm C.X.atlas), (E : Set _) = C.X.variations C.c ε) ∧
      ∃ F : Submodule ℝ (FrameZeroForm C.X.atlas × FrameTwoForm C.X.atlas),
        (F : Set _) = C.X.values C.c ε :=
  ⟨exists_submodule_weightedForms _ _ _ _, exists_submodule_weightedValues _ _ _ _⟩

/-- All smooth 1-forms with compact support are variations, whatever the weight. -/
theorem mem_variations {u : FrameOneForm C.X.atlas} (hu : C.c.bundle.IsOneForm u)
    (hs : IsCompactlySupported u) : u ∈ C.X.variations C.c ε :=
  mem_weightedForms hu hs

/-- A variation is the limit, with the first derivatives and uniformly on compact parts, of smooth
1-forms, and the almost complex structure keeps the variations. -/
theorem isC1_of_mem_variations {u : FrameOneForm C.X.atlas} (hu : u ∈ C.X.variations C.c ε) :
    IsC1 C.c.bundle u ∧ C.X.complexField.oneFormI u ∈ C.X.variations C.c ε :=
  ⟨isC1_of_mem_weightedForms hu, GaugeAnalysis.ComplexCobordism.oneFormI_mem_variations C.X C.c hu⟩

/-- The 2-form of a value is antisymmetric and self-dual. -/
theorem selfDual_of_mem_values {v : FrameZeroForm C.X.atlas × FrameTwoForm C.X.atlas}
    (hv : v ∈ C.X.values C.c ε) {i : C.X.atlas.Index} {z : Coord 4} (hz : z ∈ C.X.atlas.domain i)
    (μ ν : Fin 4) :
    v.2 i z ν μ = -v.2 i z μ ν ∧ selfDual C.X.metric v.2 i z μ ν = v.2 i z μ ν :=
  have h := spec_of_mem_weightedValues hv
  ⟨h.2.1 i z μ ν, h.2.2 i z hz μ ν⟩

/-- A smooth 1-form that grows slower than every exponential at the first end and decays
exponentially at the second is a variation for every small positive weight: there is one weight
`exp (ε t)` on the whole cobordism. -/
theorem variations_weighted {v : FrameOneForm C.X.atlas} (hv : C.c.bundle.IsOneForm v)
    (h : HasSubexponentialGrowth (Iic (-2)) (C.X.leftEnd.oneFormPath v))
    (h' : IsExpSmall (Ici 2) (C.X.rightEnd.oneFormPath v)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), v ∈ C.X.variations C.c ε :=
  GaugeAnalysis.ExcisionWeights.eventually_mem_variations C.X C.c hv h h'

/-- In the chart of `i` on the first end `u` is `w` at all times up to `r`, and `w` is not zero. -/
def IsStillEarly {F : Type*} [Zero F] (u : C.X.atlas.Index → Coord 4 → F) (r : ℝ)
    (w : Coord 3 → F) (i : C.a.atlas.Index) : Prop :=
  (∀ t ≤ r, ∀ y ∈ C.a.atlas.domain i, u (C.X.leftEnd.index i) (timeCons t y) = w y) ∧
    ∃ y ∈ C.a.atlas.domain i, w y ≠ 0

/-- In the chart of `i` on the second end it is so at all times from `r` on. -/
def IsStillLate {F : Type*} [Zero F] (u : C.X.atlas.Index → Coord 4 → F) (r : ℝ)
    (w : Coord 3 → F) (i : C.b.atlas.Index) : Prop :=
  (∀ t ≥ r, ∀ y ∈ C.b.atlas.domain i, u (C.X.rightEnd.index i) (timeCons t y) = w y) ∧
    ∃ y ∈ C.b.atlas.domain i, w y ≠ 0

/-- A variation that far out on an end does not depend on the time, and is not zero there, has a
positive weight if this is the first end and a negative one if it is the second. -/
theorem weight_of_still_variation {u : FrameOneForm C.X.atlas} (hu : u ∈ C.X.variations C.c ε)
    {r : ℝ} {w : Coord 3 → Fin 4 → End3} :
    (∀ i, IsStillEarly C u r w i → 0 < ε) ∧ ∀ i, IsStillLate C u r w i → ε < 0 :=
  have h := C.X.weight_of_mem_variations C.c hu
  ⟨fun i hi => h.1 i hi.1 hi.2, fun i hi => h.2 i hi.1 hi.2⟩

/-- So it is with the values. -/
theorem weight_of_still_value {v : FrameZeroForm C.X.atlas × FrameTwoForm C.X.atlas}
    (hv : v ∈ C.X.values C.c ε) {r : ℝ} {w : Coord 3 → End3 × (Fin 4 → Fin 4 → End3)} :
    (∀ i, IsStillEarly C (valueAt v) r w i → 0 < ε) ∧
      ∀ i, IsStillLate C (valueAt v) r w i → ε < 0 :=
  have h := C.X.weight_of_mem_values C.c hv
  ⟨fun i hi => h.1 i hi.1 hi.2, fun i hi => h.2 i hi.1 hi.2⟩

/-- A pair of a section and a self-dual 2-form on the cobordism, before anything is asked at the
ends. -/
def IsSelfDualPair (v : FrameZeroForm C.X.atlas × FrameTwoForm C.X.atlas) : Prop :=
  C.c.bundle.IsZeroForm v.1 ∧ C.c.bundle.IsTwoForm v.2 ∧
    ∀ i, ∀ z ∈ C.X.atlas.domain i, ∀ μ ν, selfDual C.X.metric v.2 i z μ ν = v.2 i z μ ν

/-- So it is with the values, for the smooth pairs of a section and a self-dual 2-form. -/
theorem values_weighted {v : FrameZeroForm C.X.atlas × FrameTwoForm C.X.atlas}
    (hv : IsSelfDualPair C v)
    (h : HasSubexponentialGrowth (Iic (-2)) (C.X.leftEnd.valuePath v))
    (h' : IsExpSmall (Ici 2) (C.X.rightEnd.valuePath v)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), v ∈ C.X.values C.c ε :=
  GaugeAnalysis.ExcisionWeights.eventually_mem_values C.X C.c hv.1 hv.2.1 hv.2.2 h h'

/-- The derivative of the perturbation at the form of the connection along `u`. -/
def perturbDerivative (u : FrameOneForm C.X.atlas) (i : C.X.atlas.Index) (z : Coord 4)
    (μ ν : Fin 4) : End3 :=
  deriv (fun s : ℝ => C.X.perturb C.α C.β C.c (C.c.form + s • u) i z μ ν) 0

/-- On a smooth variation the 2-form part of the linearised operator is the linearisation of
`F⁺ + V`. -/
theorem linearised_smooth {u : FrameOneForm C.X.atlas} (hu : C.c.bundle.IsOneForm u)
    {i : C.X.atlas.Index} {z : Coord 4} (hz : z ∈ C.X.atlas.domain i) (μ ν : Fin 4) :
    (C.X.linearised C.α C.β C.c u).2 i z μ ν =
      selfDual C.X.metric (covCurl C.c.form u) i z μ ν + perturbDerivative C u i z μ ν :=
  GaugeAnalysis.ExcisionEndTerms.linearised_snd C.X C.α C.β C.c hu hz μ ν

/-- The perturbation, extended from paths without functions, has no function: it is a self-dual
2-form alone. -/
theorem perturbation_no_function (P : BifoldBundle C.X.atlas) (V : ℝ → FrameOneForm C.a.atlas)
    (V' : ℝ → FrameOneForm C.b.atlas) :
    (endsForm C.X.leftEnd C.X.rightEnd P (fun t => (0, V t)) fun t => (0, V' t)).1 = 0 :=
  GaugeAnalysis.ExcisionEndTerms.endsForm_fst_eq_zero C.X.leftEnd C.X.rightEnd P V V'

/-- The form of the connection on the first end has no time part in the chart of `i`. -/
def IsTemporalEarly (i : C.a.atlas.Index) : Prop :=
  ∀ z ∈ C.X.atlas.domain (C.X.leftEnd.index i), C.c.form (C.X.leftEnd.index i) z 0 = 0

/-- The same on the second end. -/
def IsTemporalLate (i : C.b.atlas.Index) : Prop :=
  ∀ z ∈ C.X.atlas.domain (C.X.rightEnd.index i), C.c.form (C.X.rightEnd.index i) z 0 = 0

/-- The perturbed downward flow equation of the first end at the time `t`. -/
def FlowsEarly (i : C.a.atlas.Index) (t : ℝ) (x : Coord 3) (μ : Fin 3) : Prop :=
  deriv (fun s => C.X.leftEnd.slice C.c.form s i x μ) t +
    starTwo C.a.metric (curvature (C.X.leftEnd.slice C.c.form t)) i x μ +
      C.X.leftTerm.term C.a.metric C.a.perturbation C.α.spin (-t - 2)
        (C.X.leftEnd.slice C.c.form t) i x μ = 0

/-- That of the second end. -/
def FlowsLate (i : C.b.atlas.Index) (t : ℝ) (x : Coord 3) (μ : Fin 3) : Prop :=
  deriv (fun s => C.X.rightEnd.slice C.c.form s i x μ) t +
    starTwo C.b.metric (curvature (C.X.rightEnd.slice C.c.form t)) i x μ +
      C.X.rightTerm.term C.b.metric C.b.perturbation C.β.spin (t - 2)
        (C.X.rightEnd.slice C.c.form t) i x μ = 0

/-- In temporal gauge an instanton is a downward flow line on the first end, of the whole
perturbation term at its own slices, read at the distance from the compact part. -/
theorem flow_ends (h : C.X.IsInstanton C.α C.β C.c)
    (hp : EndFlow.HasEndsPerturbation C.X C.α C.β C.c C.c.form) :
    ∀ i, IsTemporalEarly C i → ∀ t < (-1 : ℝ), ∀ x ∈ C.a.atlas.domain i, ∀ μ,
      FlowsEarly C i t x μ :=
  fun _ hg _ ht _ hx μ => EndFlow.flow_leftEnd C.X C.α C.β C.c h hp hg ht hx μ

/-- So it is on the second. -/
theorem flow_ends_late (h : C.X.IsInstanton C.α C.β C.c)
    (hp : EndFlow.HasEndsPerturbation C.X C.α C.β C.c C.c.form) :
    ∀ i, IsTemporalLate C i → ∀ t > (1 : ℝ), ∀ x ∈ C.b.atlas.domain i, ∀ μ,
      FlowsLate C i t x μ :=
  fun _ hg _ ht _ hx μ => EndFlow.flow_rightEnd C.X C.α C.β C.c h hp hg ht hx μ

/-- `d/dt` plus the gauge fixed Hessian at the slice, applied to the slices of `u`, plus the
derivative of the perturbation along `u`. -/
def earlyOperator (u : FrameOneForm C.X.atlas) (i : C.a.atlas.Index) (t : ℝ) (x : Coord 3)
    (μ : Fin 3) : End3 :=
  deriv (fun s => C.X.leftEnd.slice u s i x μ) t +
      starTwo C.a.metric (covCurl (C.X.leftEnd.slice C.c.form t) (C.X.leftEnd.slice u t)) i x μ -
        covDeriv (C.X.leftEnd.slice C.c.form t) (C.X.leftEnd.oneFormPath u t).1 i x μ +
      (2 : ℝ) • deriv (fun s : ℝ =>
        C.X.perturb C.α C.β C.c (C.c.form + s • u) (C.X.leftEnd.index i) (timeCons t x) 0 μ.succ) 0

/-- The point `(t, x)` is in the chart of `i` on the first end, and the connection has no time part
there. -/
def IsTemporalAt (i : C.a.atlas.Index) (t : ℝ) (x : Coord 3) : Prop :=
  x ∈ C.a.atlas.domain i ∧ C.c.form (C.X.leftEnd.index i) (timeCons t x) 0 = 0

/-- On the early end in temporal gauge the linearised operator with its 2-form doubled is `d/dt`
plus the gauge fixed Hessian, plus the derivative of the perturbation at the connection along the
variation: this is the scale in which the sign homotopy takes it. -/
theorem linearised_leftEnd {i : C.a.atlas.Index} {t : ℝ} (ht : t < -1) {x : Coord 3}
    {u : FrameOneForm C.X.atlas} (hu : C.c.bundle.IsOneForm u) (h : IsTemporalAt C i t x)
    (μ : Fin 3) :
    (C.X.leftEnd.valuePath
        (CobordismData.deformed.doubled (C.X.linearised C.α C.β C.c u)) t).2 i x μ =
      earlyOperator C u i t x μ :=
  (EndFlow.linearised_end C.X C.α C.β C.c C.X.leftEnd isOpen_Iio ht h.1 hu h.2 μ).2

/-- A framing with one function `r` of the time zero. -/
def readsZero {L : TwistedLink} {φ : AddSubgroup (signClasses L.Y)} {a : TwistedFloerData L φ}
    (r : FramePair a.atlas → ℝ) : Border (PairPaths a.atlas) (PairPaths a.atlas) :=
  ⟨0, 1, Fin.elim0, fun v _ => r (v 0), 0⟩

set_option synthInstance.maxHeartbeats 100000 in
/-- A function of a framing, placed early, reads a form at the time `-T` of the first end. -/
theorem placed_reads {T : ℝ} (hT : 3 ≤ T) (u : FrameOneForm C.X.atlas)
    (r : FramePair C.a.atlas → ℝ) :
    (C.X.placeEarly C.c T (readsZero r)).Q u = fun _ => r (C.X.leftEnd.oneFormPath u (-T)) := by
  have h : Real.smoothTransition (T - 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  refine funext fun _ => ?_
  show r (CobordismData.placeEarly.back T (C.X.leftEnd.oneFormPath u) 0) = _
  simp [CobordismData.placeEarly.back, translate, h]

set_option synthInstance.maxHeartbeats 100000 in
/-- Placed late it reads the form at the time `T` of the second end. -/
theorem placed_reads_late {T : ℝ} (hT : 3 ≤ T) (u : FrameOneForm C.X.atlas)
    (r : FramePair C.b.atlas → ℝ) :
    (C.X.placeLate C.c T (readsZero r)).Q u = fun _ => r (C.X.rightEnd.oneFormPath u T) := by
  have h : Real.smoothTransition (T - 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  refine funext fun _ => ?_
  show r (CobordismData.placeLate.back T (C.X.rightEnd.oneFormPath u) 0) = _
  simp [CobordismData.placeLate.back, translate, h]

/-- A framing with one equation, the path `v`. -/
def equationPath {L : TwistedLink} {φ : AddSubgroup (signClasses L.Y)} {a : TwistedFloerData L φ}
    (v : PairPaths a.atlas) : Border (PairPaths a.atlas) (PairPaths a.atlas) :=
  ⟨1, 0, fun _ => v, fun _ k => k.elim0, 0⟩

/-- The moved path extends by zero from the first end. -/
def ExtendsEarly (T : ℝ) (v : PairPaths C.a.atlas) : Prop :=
  ∃ w, IsEndsForm C.X.leftEnd C.X.rightEnd C.c.bundle (CobordismData.placeEarly.moved T v) 0 w

/-- The moved path extends by zero from the second end. -/
def ExtendsLate (T : ℝ) (v : PairPaths C.b.atlas) : Prop :=
  ∃ w, IsEndsForm C.X.leftEnd C.X.rightEnd C.c.bundle 0 (CobordismData.placeLate.moved T v) w

/-- The value of the placed equation on the first end. -/
def earlyValue (T : ℝ) (v : PairPaths C.a.atlas) : ℝ → FramePair C.a.atlas :=
  C.X.leftEnd.valuePath ((C.X.placeEarly C.c T (equationPath v)).ψ (0 : Fin 1))

/-- That on the second. -/
def lateValueAt (T : ℝ) (v : PairPaths C.b.atlas) : ℝ → FramePair C.b.atlas :=
  C.X.rightEnd.valuePath ((C.X.placeLate C.c T (equationPath v)).ψ (0 : Fin 1))

set_option synthInstance.maxHeartbeats 100000 in
/-- An equation of a framing, placed early, is a value that reads as the path about the time `0`
at the time `-T` of the first end. -/
theorem placed_values_early {T : ℝ} (hT : 3 ≤ T) (v : PairPaths C.a.atlas)
    (hv : ExtendsEarly C T v) {i : C.a.atlas.Index} {x : Coord 3} (hx : x ∈ C.a.atlas.domain i) :
    (earlyValue C T v (-T)).1 i x = (v 0).1 i x ∧
      (earlyValue C T v (-T)).2 i x = (v 0).2 i x := by
  obtain ⟨w, hw⟩ := hv
  have h : Real.smoothTransition (T - 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have h' : CobordismData.placeEarly.moved T v (-T) = v 0 := by
    simp [CobordismData.placeEarly.moved, h]
  show (C.X.leftEnd.valuePath (endsForm C.X.leftEnd C.X.rightEnd C.c.bundle
    (CobordismData.placeEarly.moved T v) 0) (-T)).1 i x = _ ∧
    (C.X.leftEnd.valuePath (endsForm C.X.leftEnd C.X.rightEnd C.c.bundle
    (CobordismData.placeEarly.moved T v) 0) (-T)).2 i x = _
  rw [EndsFormUnique.endsForm_eq C.X.isEndPair.1 hw, ← h']
  exact hw.2.2.2.2.1 i (-T) (by linarith) x hx

set_option synthInstance.maxHeartbeats 100000 in
/-- Placed late it reads so at the time `T` of the second end. -/
theorem placed_values_late {T : ℝ} (hT : 3 ≤ T) (v : PairPaths C.b.atlas)
    (hv : ExtendsLate C T v) {i : C.b.atlas.Index} {x : Coord 3} (hx : x ∈ C.b.atlas.domain i) :
    (lateValueAt C T v T).1 i x = (v 0).1 i x ∧
      (lateValueAt C T v T).2 i x = (v 0).2 i x := by
  obtain ⟨w, hw⟩ := hv
  have h : Real.smoothTransition (T - 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have h' : CobordismData.placeLate.moved T v T = v 0 := by
    simp [CobordismData.placeLate.moved, h]
  show (C.X.rightEnd.valuePath (endsForm C.X.leftEnd C.X.rightEnd C.c.bundle 0
    (CobordismData.placeLate.moved T v)) T).1 i x = _ ∧
    (C.X.rightEnd.valuePath (endsForm C.X.leftEnd C.X.rightEnd C.c.bundle 0
    (CobordismData.placeLate.moved T v)) T).2 i x = _
  rw [EndsFormUnique.endsForm_eq C.X.isEndPair.1 hw, ← h']
  exact hw.2.2.2.2.2 i T (by linarith) x hx

/-- At the point `(t, x)` of the first end the perturbation at `B` is half the term of that end at
the slice of `B`. -/
def ReadsAt (B : FrameOneForm C.X.atlas) (i : C.a.atlas.Index) (t : ℝ) (x : Coord 3) : Prop :=
  ∀ μ : Fin 3, C.X.perturb C.α C.β C.c B (C.X.leftEnd.index i) (timeCons t x) 0 μ.succ =
    (2 : ℝ)⁻¹ • C.X.leftTerm.term C.a.metric C.a.perturbation C.α.spin (-t - 2)
      (C.X.leftEnd.slice B t) i x μ

/-- The perturbation at a form is read at that form and not at the connection. -/
theorem perturb_reads_argument (hα : C.X.leftEnd.IsAsymptotic C.c C.α (Iic (-2)))
    (hβ : C.X.rightEnd.IsAsymptotic C.c C.β (Ici 2)) {B : FrameOneForm C.X.atlas}
    (hp : EndFlow.HasEndsPerturbation C.X C.α C.β C.c B) {i : C.a.atlas.Index}
    {t : ℝ} (ht : t < -1) {x : Coord 3} (hx : x ∈ C.a.atlas.domain i) : ReadsAt C B i t x :=
  GaugeAnalysis.Excision.perturb_leftEnd C.X C.α C.β C.c hα hβ hp ht hx

/-- At the point `(t, x)` of the second end it is half the term of that end at the slice of `B`. -/
def ReadsLateAt (B : FrameOneForm C.X.atlas) (i : C.b.atlas.Index) (t : ℝ) (x : Coord 3) : Prop :=
  ∀ μ : Fin 3, C.X.perturb C.α C.β C.c B (C.X.rightEnd.index i) (timeCons t x) 0 μ.succ =
    (2 : ℝ)⁻¹ • C.X.rightTerm.term C.b.metric C.b.perturbation C.β.spin (t - 2)
      (C.X.rightEnd.slice B t) i x μ

/-- On the second end too the perturbation at a form is read at that form. -/
theorem perturb_reads_argument_late (hα : C.X.leftEnd.IsAsymptotic C.c C.α (Iic (-2)))
    (hβ : C.X.rightEnd.IsAsymptotic C.c C.β (Ici 2)) {B : FrameOneForm C.X.atlas}
    (hp : EndFlow.HasEndsPerturbation C.X C.α C.β C.c B) {i : C.b.atlas.Index}
    {t : ℝ} (ht : 1 < t) {x : Coord 3} (hx : x ∈ C.b.atlas.domain i) : ReadsLateAt C B i t x :=
  EndFlow.perturb_rightEnd C.X C.α C.β C.c hα hβ hp ht hx

end Weights

/-- The terms of an end are the same at two limits of one connection. -/
theorem term_limits {W M : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] {S₄ w₄ : Set W} {A : BifoldAtlas 4 (𝓡 4) W S₄} {S w : Set M}
    {A₃ : BifoldAtlas 3 (𝓡 3) M S} {g : BifoldMetric A} {g₃ : BifoldMetric A₃} {collar : ℝ × M → W}
    {T T' : Set ℝ} (e : CylindricalEnd g g₃ collar T) {c : MarkedConnection A univ w₄}
    {α α' : MarkedConnection A₃ univ w} (h : e.IsAsymptotic c α T') (h' : e.IsAsymptotic c α' T')
    (η : EndTerm A₃ w) (π : Perturbation A₃ univ w) {B : FrameOneForm A}
    (hB : c.bundle.IsConnection B) {s t : ℝ} (hs : t ∈ T ∨ s ≤ 0) :
    η.term g₃ π α.spin s (e.slice B t) = η.term g₃ π α'.spin s (e.slice B t) := by
  obtain ht | hs := hs
  · have h1 : α.bundle.IsBundleIso α'.bundle fun _ _ => 1 :=
      ⟨fun _ => contDiffOn_const, fun _ _ _ =>
        (GaugeAnalysis.BifoldConnection.isBundleIso_refl α.bundle).2.1 _ _ ‹_›,
        fun i j x y hx hy hxy => by
          rw [mul_one, one_mul, ← h.1 i j x y hx hy hxy t ht, h'.1 i j x y hx hy hxy t ht]⟩
    have h2 (π : Perturbation A₃ univ w) :
        π.gradient g₃ α'.spin (e.slice B t) = π.gradient g₃ α.spin (e.slice B t) := by
      refine (GaugeAnalysis.gradient_eq_conjForm π g₃ h1
        (GaugeAnalysis.BifoldConnection.carries_refl (e.slice B t))
        (e.isPiece.isConnection_slicePart h.1 ht hB).2
        (e.isPiece.isConnection_slicePart h'.1 ht hB).2 (e.isPiece.isCompatible_slice ht h'.1
          ⟨h.2.1, h.2.2.1⟩ ⟨h'.2.1, h'.2.2.1⟩
          (GaugeAnalysis.BifoldConnection.isCompatible_refl c.spin))).trans ?_
      funext i x μ
      simp [GaugeAnalysis.conjForm]
    simp only [EndTerm.term, h2]
  · obtain ⟨δ, hδ, h1⟩ := η.cutoff_near
    funext i x μ
    simp [EndTerm.term, h1 s (hs.trans hδ.le), η.bump_near s hs, FlatModel.zero_smul_end]

/-- The linearised operator at a connection is the same for all its limits at the two ends. -/
theorem linearised_limits {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
    {φ' : AddSubgroup (signClasses L'.Y)} {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'}
    (C : Between a b) {e : MarkedConnection C.X.atlas univ C.w₄}
    {α α' : MarkedConnection a.atlas univ L.curve} {β β' : MarkedConnection b.atlas univ L'.curve}
    (h : C.X.leftEnd.IsAsymptotic e α (Iic (-2))) (h' : C.X.leftEnd.IsAsymptotic e α' (Iic (-2)))
    (k : C.X.rightEnd.IsAsymptotic e β (Ici 2)) (k' : C.X.rightEnd.IsAsymptotic e β' (Ici 2)) :
    C.X.linearised α β e = C.X.linearised α' β' e := by
  have h1 {B : FrameOneForm C.X.atlas} (hB : e.bundle.IsConnection B) :
      C.X.perturb α β e B = C.X.perturb α' β' e B := by
    unfold CobordismData.perturb
    rw [if_pos ⟨h, k⟩, if_pos ⟨h', k'⟩]
    congr 1 <;> funext t
    · exact term_limits _ h h' _ _ hB ((lt_or_ge t (-1)).imp_right fun ht => by
        rw [CobordismData.perturb.earlyDistance]; linarith)
    · exact term_limits _ k k' _ _ hB ((lt_or_ge 1 t).imp_right fun ht => by
        rw [CobordismData.perturb.lateDistance]; linarith)
  have h2 {u : FrameOneForm C.X.atlas} (hu : e.bundle.IsOneForm u) :
      CobordismData.linearised.operator C.X.metric e.form (C.X.perturb α β e) u =
        CobordismData.linearised.operator C.X.metric e.form (C.X.perturb α' β' e) u := by
    unfold CobordismData.linearised.operator
    simp only [h1 (GaugeAnalysis.isConnection_add e.isConnection (GaugeAnalysis.isOneForm_smul _ hu))]
  have h3 : IsLimitImage e.bundle (CobordismData.linearised.operator C.X.metric e.form
      (C.X.perturb α β e)) = IsLimitImage e.bundle (CobordismData.linearised.operator C.X.metric
        e.form (C.X.perturb α' β' e)) := by
    funext u v
    exact propext (exists_congr fun ψ => and_congr_right fun hψ => by simp only [h2 (hψ _)])
  funext u
  unfold CobordismData.linearised extendForms
  rw [h3]
  split_ifs with hu
  exacts [h2 hu, rfl, rfl]

/-- Along the identity of the circle the winding class restricts to itself and not to zero. -/
theorem isRestriction_circle : ∀ s₀ : signClasses Circle,
    s₀ = (⟨fun _ γ => (CircleModel.winding γ : ZMod 2), CircleModel.winding_parity⟩ :
      signClasses Circle) →
      CobordismData.IsRestriction (id : Circle → Circle) s₀ s₀ ∧
        ¬ CobordismData.IsRestriction (id : Circle → Circle) s₀ 0 := by
  rintro _ rfl
  refine ⟨fun x γ δ h => congrArg _ (Path.ext (funext h)), fun h => ?_⟩
  exact one_ne_zero ((CircleModel.winding_onceAround).symm.trans
    (h 1 CircleModel.onceAround CircleModel.onceAround fun _ => rfl))

end Line

end FarTopology.Excision.CobordismSanity

namespace FarTopology.Excision.CobordismSanity

open scoped Manifold ContDiff Topology
open Set Filter


/-! ### The conditions on a pair of ends -/

section HalfCylinders

/-- The line as the first half cylinder before the time `1/2`, folded to a point after it. -/
def foldedLine (q : ℝ × Unit) : ℝ := if q.1 < 0 then q.1 else 1

/-- The half lines before `-1` and after `1` are ends of the line; what the maps do at the other
times plays no role. -/
theorem isEndPair_halfLines : CobordismData.IsEndPair foldedLine (fun q : ℝ × Unit => q.1) := by
  have hl : ∀ T : Set ℝ, T ⊆ Iio 0 → foldedLine '' (T ×ˢ univ) = T := fun T hT => by
    ext r
    refine ⟨fun ⟨q, ⟨hq, _⟩, e⟩ => ?_, fun hr => ⟨(r, ()), ⟨hr, trivial⟩, if_pos (hT hr)⟩⟩
    rwa [← e, foldedLine, if_pos (show q.1 < 0 from hT hq)]
  have hr : ∀ T : Set ℝ, (fun q : ℝ × Unit => q.1) '' (T ×ˢ univ) = T := fun T => by
    ext r
    exact ⟨fun ⟨q, ⟨hq, _⟩, e⟩ => e ▸ hq, fun h => ⟨(r, ()), ⟨h, trivial⟩, rfl⟩⟩
  refine ⟨?_, ?_, fun c hc => ?_, fun c hc => ?_⟩
  · rw [hl _ (Iio_subset_Iio (by norm_num)), hr]
    exact disjoint_left.2 fun x (h : x < -1) (h' : 1 < x) => by linarith
  · rw [hl _ (Iio_subset_Iio (by norm_num)), hr, compl_union, compl_Iio, compl_Ioi,
      Ici_inter_Iic]
    exact isCompact_Icc
  · rw [hl _ (Iic_subset_Iio.2 (by linarith))]
    exact isClosed_Iic
  · rw [hr]
    exact isClosed_Ici

/-- A half cylinder that runs into a point of the manifold is no end. -/
theorem not_isEndPair_punctured :
    ¬ CobordismData.IsEndPair (fun q : ℝ × Unit => -Real.exp q.1)
      (fun q : ℝ × Unit => Real.exp q.1) := by
  rintro ⟨-, -, hc, -⟩
  have h := hc (-2) (by norm_num)
  have h0 : (0 : ℝ) ∈ (fun q : ℝ × Unit => -Real.exp q.1) '' (Iic (-2) ×ˢ univ) := by
    refine h.mem_of_tendsto (f := fun t : ℝ => -Real.exp t) (b := atBot)
      (by simpa using Real.tendsto_exp_atBot.neg) ?_
    filter_upwards [eventually_le_atBot (-2 : ℝ)] with t ht
    exact ⟨(t, ()), ⟨ht, trivial⟩, rfl⟩
  obtain ⟨q, -, e⟩ := h0
  exact (Real.exp_pos q.1).ne' (neg_eq_zero.1 e)

/-- The times before `-1` and after `1`, as a line with a gap. -/
def gapLine (q : ℝ × Unit) : {r : ℝ // 1 < |r|} :=
  if h : 1 < |q.1| then ⟨q.1, h⟩ else ⟨2, by norm_num⟩

/-- Two open half lines side by side are no pair of ends, although they leave nothing out: they run
into the gap between them. -/
theorem not_isEndPair_gap :
    gapLine '' (Iio (-1) ×ˢ univ) ∪ gapLine '' (Ioi 1 ×ˢ univ) = univ ∧
      ¬ CobordismData.IsEndPair gapLine gapLine := by
  have hv : ∀ r (h : 1 < |r|), gapLine (r, ()) = ⟨r, h⟩ := fun r h => dif_pos h
  refine ⟨eq_univ_of_forall fun ⟨r, h⟩ => ?_, fun ⟨_, hc, _⟩ => ?_⟩
  · rcases lt_abs.1 h with h' | h'
    · exact .inr ⟨(r, ()), ⟨h', trivial⟩, hv r h⟩
    · exact .inl ⟨(r, ()), ⟨show r < -1 by linarith, trivial⟩, hv r h⟩
  · have h1 : (1 : ℝ) ∈ Subtype.val ''
        (gapLine '' (Iio (-2) ×ˢ univ) ∪ gapLine '' (Ioi 2 ×ˢ univ))ᶜ := by
      refine (hc.image continuous_subtype_val).isClosed.mem_of_tendsto
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] 1) (𝓝 (1 : ℝ))) ?_
      filter_upwards [Ioo_mem_nhdsGT one_lt_two] with r hr
      refine ⟨⟨r, lt_abs.2 (.inl hr.1)⟩, ?_, rfl⟩
      rintro (⟨⟨t, _⟩, ⟨ht, -⟩, e⟩ | ⟨⟨t, _⟩, ⟨ht, -⟩, e⟩)
      · have ht := mem_Iio.1 ht
        have e' : t = r := congrArg Subtype.val
          ((hv t (lt_abs.2 (.inr (by linarith)))).symm.trans e)
        linarith [hr.1]
      · have ht := mem_Ioi.1 ht
        have e' : t = r := congrArg Subtype.val
          ((hv t (lt_abs.2 (.inl (by linarith)))).symm.trans e)
        linarith [hr.2]
    obtain ⟨⟨r, h⟩, -, rfl⟩ := h1
    simp at h

/-- The line folded in two by the sign of the time is two half lines on each side. -/
def doubledLine (q : ℝ × Bool) : ℝ := if q.2 then q.1 else -q.1

/-- Two half cylinders onto the same parts are no pair of ends, although their far parts are
closed and what they leave out is compact. -/
theorem not_isEndPair_overlap : ¬ CobordismData.IsEndPair doubledLine doubledLine := fun h =>
  Set.disjoint_left.1 h.1
    (show (2 : ℝ) ∈ doubledLine '' (Iio (-1) ×ˢ univ) from
      ⟨(-2, false), ⟨mem_Iio.2 (by norm_num), trivial⟩, neg_neg (2 : ℝ)⟩)
    ⟨(2, true), ⟨mem_Ioi.2 (by norm_num), trivial⟩, rfl⟩

end HalfCylinders

/-! ### The curves on the ends -/

/-- Two lines, the first marked before the time `-1` and the second after the time `1`. -/
def markedLines (r : ℝ) : Set (ℝ × Bool) := Iio r ×ˢ {true} ∪ Ioi 1 ×ˢ {false}

/-- They meet the two ends in the first and in the second point; what they do between the ends
plays no role. -/
theorem meetsInCurves_markedLines :
    CobordismData.MeetsInCurves id id (markedLines (-1)) {true} {false} := by
  refine ⟨fun t ht y => ?_, fun t ht y => ?_⟩ <;>
    cases y <;> simp [markedLines] <;> linarith

/-- One stray point on either end spoils the intersection. -/
theorem not_meetsInCurves_stray :
    ¬ CobordismData.MeetsInCurves id id (insert (-3, false) (markedLines (-1))) {true} {false} ∧
      ¬ CobordismData.MeetsInCurves id id (insert (3, true) (markedLines (-1))) {true} {false} :=
  ⟨fun h => absurd ((h.1 (-3) (by norm_num) false).1 (Or.inl rfl)) Bool.false_ne_true,
    fun h => absurd ((h.2 3 (by norm_num) true).1 (Or.inl rfl)) Bool.false_ne_true.symm⟩

/-- A line that leaves the first end short of its boundary does not meet it in a point, and the
curves are read each on its own end. -/
theorem not_meetsInCurves :
    ¬ CobordismData.MeetsInCurves id id (markedLines (-5 / 4)) {true} {false} ∧
      ¬ CobordismData.MeetsInCurves id id (markedLines (-1)) {false} {true} := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := h.1 (-9 / 8) (by norm_num) true
    norm_num [markedLines] at h'
  · have h' := h.2 2 (by norm_num) true
    norm_num [markedLines] at h'

/-! ### Terms and weights on the ends of flat space -/

section Flat

open InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel
open CylindricalEndSanity (lineAtlas lineMetric lift_eq timeCons_spacePart lineCollar earlyEnd
  lateEnd lineBundle standardJ earlyFactor earlyFactor_eq_zero star_smul_generator diagonal_zero
  earlyPair isEndsForm_earlyPair disjoint_ends)

/-- A factor on the line that is `1` beyond the times `-3` and `3` and `0` between `-2` and `2`. -/
def farFactor (t : ℝ) : ℝ := earlyFactor t + earlyFactor (-t)

/-- The term of a flow equation along the first axis of a slice. -/
def axisTerm (t : ℝ) : FrameOneForm (smoothAtlas 3) :=
  fun _ _ μ => if μ = 0 then farFactor t • generator else 0

open Classical in
/-- Half of it as a self-dual form in the two ends. -/
def farPair : FrameZeroForm lineAtlas × FrameTwoForm lineAtlas :=
  (0, fun i z μ ν => if z ∈ lineAtlas.domain i then
    (standardJ ν μ * ((2 : ℝ)⁻¹ * farFactor (z 0))) • generator else 0)

theorem farFactor_eq_zero {t : ℝ} (h : -2 ≤ t) (h' : t ≤ 2) : farFactor t = 0 := by
  rw [farFactor, earlyFactor_eq_zero h, earlyFactor_eq_zero (by linarith), add_zero]

theorem farFactor_one {t : ℝ} (h : t = -3 ∨ t = 3) : farFactor t = 1 := by
  have h1 : earlyFactor (-3) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  rcases h with rfl | rfl <;>
    simp [farFactor, h1, earlyFactor_eq_zero (show (-2 : ℝ) ≤ 3 by norm_num)]

set_option maxHeartbeats 800000 in
/-- It is such a pair. -/
theorem isEndsForm_farPair : IsEndsForm earlyEnd lateEnd lineBundle
    (fun t => (0, (2 : ℝ)⁻¹ • axisTerm t)) (fun t => (0, (2 : ℝ)⁻¹ • axisTerm t)) farPair := by
  have hf : ContDiff ℝ ∞ fun z : Coord 4 => (2 : ℝ)⁻¹ * farFactor (z 0) :=
    contDiff_const.mul ((Real.smoothTransition.contDiff.comp (by fun_prop)).add
      (Real.smoothTransition.contDiff.comp (by fun_prop)))
  refine ⟨⟨fun i => contDiffOn_const, fun i x _ => rfl, fun i x => ?_, ?_⟩,
    ⟨fun i μ ν => ?_, fun i x hx => ?_, fun i x μ ν => ?_, fun i x μ ν => ?_, ?_⟩,
    fun i z hz μ ν => ?_, fun i z hz h₁ h₂ => ?_, fun i t ht x _ => ?_, fun i t ht x _ => ?_⟩
  · exact star_zero_end.trans neg_zero.symm
  · intro i j U ψ _ r _ _
    simp [farPair]
  · exact (((contDiff_const.mul hf).smul contDiff_const).contDiffOn).congr
      fun x hx => if_pos hx
  · exact funext fun μ => funext fun ν => if_neg hx
  · dsimp [farPair]
    split_ifs
    exacts [star_smul_generator _, by rw [star_zero_end, neg_zero]]
  · dsimp [farPair]
    split_ifs
    · rw [show standardJ μ ν = -standardJ ν μ by fin_cases μ <;> fin_cases ν <;> simp [standardJ],
        neg_mul]
      exact neg_smul (R := ℝ) (M := End3) _ _
    · simp
  · intro i j U ψ hl r hr _ μ ν
    simp [farPair, lineBundle, (lift_eq hl hr).1, (lift_eq hl hr).2, hl.2.1 hr,
      show r ∈ lineAtlas.domain j from (lift_eq hl hr).2 ▸ hl.2.2.1 hr, Matrix.one_apply,
      zero_smul_end]
  · simp only [selfDual, farPair, if_pos hz, lineMetric, Matrix.det_one, Real.sqrt_one, mul_one,
      det_arrangement, Matrix.one_apply, ite_mul, one_mul, zero_mul, ite_smul, zero_smul_end,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    fin_cases μ <;> fin_cases ν <;>
      simp [Fin.sum_univ_four, arrangementSign, standardJ, zero_smul_end, smul_zero_end] <;>
      module
  · have hl : -2 ≤ z 0 := by
      refine le_of_not_gt fun hlt => h₁ ⟨(z 0, spacePart z), ⟨?_, trivial⟩, timeCons_spacePart z⟩
      exact show z 0 < -1 by linarith
    have hr : z 0 ≤ 2 := by
      refine le_of_not_gt fun hlt => h₂ ⟨(z 0, spacePart z), ⟨?_, trivial⟩, timeCons_spacePart z⟩
      exact show 1 < z 0 by linarith
    simp [farPair, farFactor_eq_zero hl hr, zero_smul_end]
    rfl
  · have hm : timeCons t x ∈ lineAtlas.domain (1 : Fin 3) := show t < -1 from ht
    have e₀ : (timeCons t x) 0 = t := rfl
    refine ⟨rfl, funext fun μ => (if_pos hm).trans ?_⟩
    rw [e₀]
    fin_cases μ <;> simp [axisTerm, standardJ, smul_smul, zero_smul_end, smul_zero_end]
  · have hm : timeCons t x ∈ lineAtlas.domain (2 : Fin 3) := show 1 < t from ht
    have e₀ : (timeCons t x) 0 = t := rfl
    refine ⟨rfl, funext fun μ => (if_pos hm).trans ?_⟩
    rw [e₀]
    fin_cases μ <;> simp [axisTerm, standardJ, smul_smul, zero_smul_end, smul_zero_end]

/-- On both ends the self-dual form is half the term: with the self-dual half of the curvature of
a path of connections this gives the flow equation. -/
theorem endsPerturbation_half :
    CobordismData.endsPerturbation earlyEnd lateEnd lineBundle axisTerm axisTerm (0 : Fin 3)
        (timeCons (-3) 0) 0 1 = (2 : ℝ)⁻¹ • generator ∧
      CobordismData.endsPerturbation earlyEnd lateEnd lineBundle axisTerm axisTerm (0 : Fin 3)
        (timeCons 3 0) 0 1 = (2 : ℝ)⁻¹ • generator := by
  rw [show CobordismData.endsPerturbation earlyEnd lateEnd lineBundle axisTerm axisTerm =
      farPair.2 by
    rw [CobordismData.endsPerturbation, EndsFormUnique.endsForm_eq disjoint_ends isEndsForm_farPair]]
  refine ⟨?_, ?_⟩ <;>
    simp [farPair, lineAtlas, timeCons, standardJ, farFactor_one]

end Flat

/-! ### The Sobolev spaces over flat space -/

section FlatSpaces

open InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel
open LineModel (lineAtlas lineMetric earlyEnd lateEnd lineBundle timeForm timeValue timePart)

/-- A bump on flat 4-space. -/
def planeFactor (z : Coord 4) : ℝ := Real.smoothTransition (20 - ‖z‖ ^ 2)

open Classical in
/-- A smooth two-form with compact support in the first coordinate plane alone. -/
def planeValue : FrameZeroForm lineAtlas × FrameTwoForm lineAtlas :=
  (0, fun i z μ ν => if z ∈ lineAtlas.domain i then
    (((if μ = 0 ∧ ν = 1 then (1 : ℝ) else 0) - (if μ = 1 ∧ ν = 0 then 1 else 0)) *
      planeFactor z) • generator else 0)

/-- It is not self-dual, and so no value, whatever the weight. -/
theorem planeValue_notMem (ε : ℝ) : planeValue ∉ weightedValues earlyEnd lateEnd lineBundle ε := by
  intro h
  have hm : timeCons (-3) 0 ∈ lineAtlas.domain (1 : Fin 3) := show (-3 : ℝ) < -1 by norm_num
  have h' := (spec_of_mem_weightedValues h).2.2 (1 : Fin 3) (timeCons (-3) 0) hm 2 3
  simp only [selfDual, planeValue, if_pos hm, lineMetric, Matrix.det_one, Real.sqrt_one, mul_one,
    det_arrangement, Matrix.one_apply, ite_mul, one_mul, zero_mul, ite_smul, zero_smul_end,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h'
  have e : planeFactor (timeCons (-3) 0) = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp only [timeCons, PiLp.toLp_apply, Fin.cons_zero]
    norm_num
  simp [Fin.sum_univ_four, arrangementSign, e, zero_smul_end, smul_smul] at h'
  exact FourTorus.generator_ne_zero (by linear_combination (norm := module) (2 : ℝ) • h')

/-- The component along `dt`, an operator of order zero, keeps its formula on a form that is not
smooth but a limit of smooth forms with their first derivatives. -/
theorem extendForms_lacunary :
    extendForms lineBundle timePart (timeForm (lacunary 8)) = timePart (timeForm (lacunary 8)) ∧
      ¬ lineBundle.IsOneForm (timeForm (lacunary 8)) :=
  ⟨LineModel.extendForms_timePart, fun h =>
    not_contDiff_lacunary (LineModel.contDiff_of_isOneForm h)⟩

variable {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {ε : ℝ}

include hf

/-- A 1-form that is constant far out on the first end and zero elsewhere lies in the space with the
weight `ε` exactly when `ε` is positive. -/
theorem timeForm_early (h0 : ∀ t ≥ -2, f t = 0) (h1 : ∀ t ≤ -3, f t = 1) :
    timeForm f ∈ weightedForms earlyEnd lateEnd lineBundle ε ↔ 0 < ε :=
  LineModel.timeForm_mem_iff_early hf h0 h1

/-- One that is constant far out on the second end lies in it exactly when `ε` is negative. -/
theorem timeForm_late (h0 : ∀ t ≤ 2, f t = 0) (h1 : ∀ t ≥ 3, f t = 1) :
    timeForm f ∈ weightedForms earlyEnd lateEnd lineBundle ε ↔ ε < 0 :=
  LineModel.timeForm_mem_iff_late hf h0 h1

/-- So it is with the sections that are constant far out on the first end. -/
theorem timeValue_early (h0 : ∀ t ≥ -2, f t = 0) (h1 : ∀ t ≤ -3, f t = 1) :
    timeValue f ∈ weightedValues earlyEnd lateEnd lineBundle ε ↔ 0 < ε :=
  LineModel.timeValue_mem_iff_early hf h0 h1

/-- And with those that are constant far out on the second. -/
theorem timeValue_late (h0 : ∀ t ≤ 2, f t = 0) (h1 : ∀ t ≥ 3, f t = 1) :
    timeValue f ∈ weightedValues earlyEnd lateEnd lineBundle ε ↔ ε < 0 :=
  LineModel.timeValue_mem_iff_late hf h0 h1

end FlatSpaces

/-! ### Cobordisms with two ends that have points -/

section Cylinder

attribute [local instance] Between.topology Between.charted Between.separated Between.smooth

open GaugeAnalysis.ExcisionCylinderDatum
open GaugeAnalysis.ExcisionDataExample (circleField negField)

/-- Data of cobordism on the cylinder between the sphere data of the groups `φ` and `φ'`, both
with the field of the circle, with the group `φ₄`. -/
abbrev CylinderWith {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
    [T2Space W] [IsManifold (𝓡 4) ∞ W] (e : ℝ × SphereCircle.Y → W) (S₄ w₄ : Set W)
    (φ φ' : AddSubgroup (signClasses SphereCircle.Y)) (φ₄ : AddSubgroup (signClasses W)) : Type 1 :=
  CobordismData (sphereData φ circleField) (sphereData φ' circleField) e e S₄ w₄ φ₄

/-- The group of a cylinder that comes from all classes of its slice. -/
abbrev fromAll {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
    (e : (ℝ × SphereCircle.Y) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓡 4⟯ W) : AddSubgroup (signClasses W) :=
  (⊤ : AddSubgroup (signClasses SphereCircle.Y)).map (cylinderClasses e)

/-- Data on the cylinder have at neither end the opposite field. -/
def NoOppositeField {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
    [T2Space W] [IsManifold (𝓡 4) ∞ W] (e : ℝ × SphereCircle.Y → W) (S₄ w₄ : Set W) : Prop :=
  ∀ X : CylinderWith e S₄ w₄ ⊥ ⊥ ⊥,
    ¬ X.leftEnd.HasField X.complexField (negField circleField) ∧
      ¬ X.rightEnd.HasField X.complexField (negField circleField)

/-- The line times the circle times the sphere is a cobordism from the data to themselves.  With
the group zero on one end and all classes on the other it is none, whether its own group is zero,
which does not restrict onto all classes, or comes from all classes, which does not restrict into
zero; and at neither end has its almost complex structure the opposite field. -/
theorem sphereCylinder_ends :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) W)
      (_ : T2Space W) (_ : IsManifold (𝓡 4) ∞ W)
      (e : (ℝ × SphereCircle.Y) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓡 4⟯ W) (S₄ w₄ : Set W),
      (∀ φ, Nonempty (CylinderWith e S₄ w₄ φ φ (φ.map (cylinderClasses e)))) ∧
        IsEmpty (CylinderWith e S₄ w₄ ⊤ ⊥ ⊥) ∧ IsEmpty (CylinderWith e S₄ w₄ ⊥ ⊤ ⊥) ∧
        IsEmpty (CylinderWith e S₄ w₄ ⊥ ⊤ (fromAll e)) ∧
        IsEmpty (CylinderWith e S₄ w₄ ⊤ ⊥ (fromAll e)) ∧ NoOppositeField e S₄ w₄ :=
  exists_sphereCylinder

/-- The same cylinder is good, and its map is the identity, on chains and on homology, as for
every product. -/
theorem sphereCylinder_identity (φ : AddSubgroup (signClasses SphereCircle.Y)) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) W)
      (_ : T2Space W) (_ : IsManifold (𝓡 4) ∞ W) (_ : Nonempty W)
      (e : ℝ × SphereCircle.Y → W) (S₄ w₄ : Set W) (ψ : AddSubgroup (signClasses W))
      (X : CobordismData (sphereData φ circleField) (sphereData φ circleField) e e S₄ w₄ ψ),
      X.IsGood 1 ∧ X.chainMap = AddMonoidHom.id _ ∧ CobordismData.IsChainMap X.chainMap ∧
        X.inducedMap = CategoryTheory.CategoryStruct.id (sphereData φ circleField).homology :=
  GaugeAnalysis.Excision.exists_sphereCylinder_identity φ

open GaugeAnalysis.TwistedTorus TorusValue in
/-- The additional perturbation of an end descends to the quotient by the group of that end.  The
line times the twisted three-torus is a cobordism for the dual of a torus, and on neither end is its
additional perturbation the mean holonomy round the loops across this torus: that tells apart two
flat connections which are one point of the quotient. -/
theorem torusCylinder_auxiliary :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) W)
      (_ : T2Space W) (_ : IsManifold (𝓡 4) ∞ W) (e : ℝ × twistedTorusLink.Y → W) (S₄ w₄ : Set W)
      (ψ : AddSubgroup (signClasses W)),
      Nonempty (CobordismData torusData torusData e e S₄ w₄ ψ) ∧
        ∀ X : CobordismData torusData torusData e e S₄ w₄ ψ,
          X.leftTerm.auxiliary ≠ circleLoops ∧ X.rightTerm.auxiliary ≠ circleLoops := by
  obtain ⟨W, hW, hT, hC, hM, ⟨e⟩⟩ := exists_diffeomorph_euclidean
    (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (Homeomorph.refl _) (fun _ => rfl)
    (m := 4) (by simp) (ℝ × twistedTorusLink.Y)
  exact ⟨W, hW, hC, hT, hM, e, _, _, _,
    ⟨cylinderDatum torusData nofun (fun _ => convex_ball _ _) e⟩, fun X =>
      ⟨fun h => not_isInvariant_circleLoops (h ▸ X.isInvariant_left),
        fun h => not_isInvariant_circleLoops (h ▸ X.isInvariant_right)⟩⟩

/-- The domain of a chart is contractible, so that every bundle is trivial over it. -/
theorem contractibleSpace_domain {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
    {φ' : AddSubgroup (signClasses L'.Y)} {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
    {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W}
    {right : ℝ × L'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
    (X : CobordismData a b left right S₄ w₄ φ₄) (i : X.atlas.Index)
    (h : (X.atlas.domain i).Nonempty) : ContractibleSpace (X.atlas.domain i) :=
  (X.isConvex i).contractibleSpace h

/-- Reversing an equation that orients the start of an instanton turns its sign round, so the sign
is no constant. -/
theorem isInstantonSign_reversed {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
    {φ' : AddSubgroup (signClasses L'.Y)} {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'}
    (C : Between a b) {e : InstantonWeb.MarkedConnection C.X.atlas univ C.w₄}
    {p p' : a.OrientedPoint} {q : b.OrientedPoint} {σ : ℤ}
    (h : C.X.IsInstantonSign e p q σ) :
    ∀ i, p'.point = p.point → p'.framing = p.framing.negRow i →
      C.X.IsInstantonSign e p' q (-σ) :=
  fun i hp hf => GaugeAnalysis.Excision.isInstantonSign_negRow_left hp i hf h

/-- So does reversing one that orients the finish. -/
theorem isInstantonSign_reversed_right {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
    {φ' : AddSubgroup (signClasses L'.Y)} {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'}
    (C : Between a b) {e : InstantonWeb.MarkedConnection C.X.atlas univ C.w₄}
    {p : a.OrientedPoint} {q q' : b.OrientedPoint} {σ : ℤ}
    (h : C.X.IsInstantonSign e p q σ) :
    ∀ i, q'.point = q.point → q'.framing = q.framing.negRow i →
      C.X.IsInstantonSign e p q' (-σ) :=
  fun i hq hf => GaugeAnalysis.Excision.isInstantonSign_negRow_right hq i hf h

/-- A cobordism whose group is zero has a group that is zero at the first end: a class there that
is not zero would be the restriction of none. -/
theorem cylinder_not_onto {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
    {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
    {φ' : AddSubgroup (signClasses L'.Y)} {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'}
    {left : ℝ × L.Y → W} {right : ℝ × L'.Y → W} {S₄ w₄ : Set W}
    (hc : Continuous fun y => left (-2, y)) {s₀ : signClasses L.Y} (h : s₀ ∈ φ) (h0 : s₀ ≠ 0) :
    IsEmpty (CobordismData a b left right S₄ w₄ ⊥) :=
  isEmpty_of_surjective_left hc h h0

/-- A cobordism from data with the zero group has only classes that are zero on the loops of the
first end: a class that is not would restrict out of the group. -/
theorem cylinder_not_into {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
    {L L' : TwistedLink} {φ' : AddSubgroup (signClasses L'.Y)} {a : TwistedFloerData L ⊥}
    {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W} {right : ℝ × L'.Y → W} {S₄ w₄ : Set W}
    {φ₄ : AddSubgroup (signClasses W)} (hc : Continuous fun y => left (-2, y)) {s : signClasses W}
    (h : s ∈ φ₄) {x : L.Y} {γ : Path x x} (hγ : s.1 (left (-2, x)) (γ.map hc) ≠ 0) :
    IsEmpty (CobordismData a b left right S₄ w₄ φ₄) :=
  isEmpty_of_classes_left hc h hγ

/-- The almost complex structure has on the second end the field of the data there and no
other. -/
theorem cylinder_field_right {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
    {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
    {φ' : AddSubgroup (signClasses L'.Y)} {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'}
    {left : ℝ × L.Y → W} {right : ℝ × L'.Y → W} {S₄ w₄ : Set W}
    {φ₄ : AddSubgroup (signClasses W)} (X : CobordismData a b left right S₄ w₄ φ₄)
    {ξ : OrbifoldField b.metric} (h : X.rightEnd.HasField X.complexField ξ)
    {i : b.atlas.Index} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ b.atlas.domain i) :
    ξ.toFun i x = b.field.toFun i x :=
  field_eq_of_hasField_right X h hx

/-- The ends of this cylinder have marked connections, none of them critical: the conditions on
their critical connections are about connections that exist. -/
theorem sphereCylinder_connection (φ : AddSubgroup (signClasses SphereCircle.Y)) :
    (∃ c : InstantonWeb.MarkedConnection (sphereData φ circleField).atlas univ
        SphereCircle.sphereLink.curve,
      c.form ∉ InstantonWeb.criticalForms (sphereData φ circleField).metric
        (sphereData φ circleField).perturbation c.spin) ∧
      IsEmpty (sphereData φ circleField).CriticalPoint :=
  ⟨⟨GaugeAnalysis.SphereMarking.markedConnection, SphereCircle.not_mem_criticalSet _⟩,
    ⟨fun c => SphereCircle.not_mem_criticalSet c.1 c.2⟩⟩

end Cylinder

end FarTopology.Excision.CobordismSanity

namespace FarTopology.Excision.CobordismSanity

open scoped Manifold ContDiff Topology
open Set Filter
open InstantonWeb InstantonWeb.EmptyModel
open SingularInstanton (Border relSign IsLinearOn)

/-! ### The complex end of the homotopy, and goodness -/

section Orientation

attribute [local instance] Between.topology Between.charted Between.separated Between.smooth
  Case.topology Case.charted Case.separated Case.smooth

section Complex

variable (C : Case)

/-- The perturbation has a derivative at the form of the connection along `u`. -/
def PerturbsSmoothly (u : FrameOneForm C.X.atlas) : Prop :=
  ∀ i, ∀ z ∈ C.X.atlas.domain i, ∀ μ ν,
    DifferentiableAt ℝ (fun s : ℝ => C.X.perturb C.α C.β C.c (C.c.form + s • u) i z μ ν) 0

/-- At the end of the homotopy the operator commutes with the two complex structures on the smooth
1-forms along which the perturbation has derivatives: it is complex linear. -/
theorem deformed_one_complexLinear {u : FrameOneForm C.X.atlas} (hu : C.c.bundle.IsOneForm u)
    (h : PerturbsSmoothly C (C.X.complexField.oneFormI u)) :
    C.X.deformed C.α C.β C.c (fun _ => 1) (C.X.complexField.oneFormI u) =
      C.X.complexField.valueI (C.X.deformed C.α C.β C.c (fun _ => 1) u) :=
  GaugeAnalysis.Excision.deformed_one_oneFormI C.X C.α C.β C.c hu h

/-- In data that are 1-good an instanton of index one between critical points is regular. -/
theorem isRegular_of_index_one (hX : C.X.IsGood 1)
    (hα : C.α.form ∈ criticalForms C.a.metric C.a.perturbation C.α.spin)
    (hβ : C.β.form ∈ criticalForms C.b.metric C.b.perturbation C.β.spin)
    (hc : C.X.IsInstanton C.α C.β C.c) (h : C.X.HasIndex C.α C.β C.c 1) :
    C.X.IsRegular C.α C.β C.c :=
  hX C.α C.β C.c hα hβ hc 1 le_rfl h

end Complex

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'}
  (C : Between a b)

/-- Gluing on the placed framing of the finish does not change the relative orientation of two
framings. -/
def GluingKeeps (e : MarkedConnection C.X.atlas univ C.w₄) (p : a.OrientedPoint)
    (q : b.OrientedPoint) (ε : ℝ) : Prop :=
  ∀ f g : Border (FrameOneForm C.X.atlas) (FrameZeroForm C.X.atlas × FrameTwoForm C.X.atlas),
    ∀ᶠ T in atTop,
      relSign (C.X.deformed p.connection q.connection e
          (CobordismData.switch (left := C.left) (right := C.right) T 1))
        (C.X.variations e ε) (C.X.values e ε) (oneFormEvals C.X.atlas)
        (f.append (C.X.placeLate e T q.framing)) (g.append (C.X.placeLate e T q.framing)) =
      relSign (C.X.deformed p.connection q.connection e fun _ => 1)
        (C.X.variations e ε) (C.X.values e ε) (oneFormEvals C.X.atlas) f g

/-- So with ends too the orientation at the finish needs no choice: the agreement of all complex
framings is proved from complex linearity, and only gluing has to keep it. -/
theorem oneOrientation_of_gluing {e : MarkedConnection C.X.atlas univ C.w₄} (p : a.OrientedPoint)
    (q : b.OrientedPoint) {ε : ℝ}
    (hlin : IsLinearOn (C.X.linearised p.connection q.connection e) (C.X.variations e ε)
      (C.X.values e ε))
    (hmap : MapsTo (C.X.linearised p.connection q.connection e) (C.X.variations e ε)
      (C.X.values e ε)) (hglue : GluingKeeps C e p q ε) :
    OneOrientation C e p q ε :=
  fun f g hf hg => (hglue f g).mono fun _ hT => hT.trans
    (GaugeAnalysis.ComplexCobordism.relSign_complexFramings_eq_one C.X _ _ e hlin hmap hf hg)

/-- Every instanton of the data has index two. -/
def AllIndexTwo : Prop :=
  ∀ α β e, C.X.IsInstanton α β e → C.X.HasIndex α β e 2

/-- Data whose instantons all have index two are 1-good, whether these are regular or not: nothing
is asked above the given dimension. -/
theorem isGood_of_index_two (h : AllIndexTwo C) : C.X.IsGood 1 := fun α β e _ _ hc d hd hi => by
  have := hasIndex_unique ⟨C.X, α, β, e⟩ hi (h α β e hc)
  omega

/-! ### The standard homotopy to `∂̄ + ∂̄*` -/

open Supplements.DeterminantLine (IsInducedBy Line) in
open FarFloer.Taubes (IsCarriedToComplex) in
/-- **One orientation over a closed bifold.**  The determinant line of the linearised operator has
exactly one orientation that is given by the framings which the homotopy carries to complex ones,
and by those which the standard homotopy to `∂̄ + ∂̄*` carries to complex ones. -/
theorem orientation_closed (C : Case) [IsEmpty C.L.Y] [IsEmpty C.L'.Y] [Nonempty C.W] {ε : ℝ}
    {U : Submodule ℝ (FrameOneForm C.X.atlas)}
    {V : Submodule ℝ (FrameZeroForm C.X.atlas × FrameTwoForm C.X.atlas)}
    (hU : (U : Set (FrameOneForm C.X.atlas)) = C.X.variations C.c ε)
    (hV : (V : Set (FrameZeroForm C.X.atlas × FrameTwoForm C.X.atlas)) = C.X.values C.c ε)
    (hD : IsLinearMap ℝ fun u : U => C.X.deformed C.α C.β C.c (fun _ => 0) u) :
    ∃! o : Module.Ray ℝ (Line hD V),
      ∀ h : Border (FrameOneForm C.X.atlas) (FrameZeroForm C.X.atlas × FrameTwoForm C.X.atlas),
      h.IsFraming (C.X.deformed C.α C.β C.c fun _ => 0) U V (oneFormEvals C.X.atlas) →
      (IsInducedBy h o ↔ IsCarriedToComplex (fun t => C.X.deformed C.α C.β C.c fun _ => t)
        C.X.complexField.oneFormI C.X.complexField.valueI U V (oneFormEvals C.X.atlas) h) ∧
      (IsInducedBy h o ↔ IsCarriedToComplex (fun t => C.X.standardHomotopy C.α C.β C.c fun _ => t)
        C.X.complexField.oneFormI C.X.complexField.valueI U V (oneFormEvals C.X.atlas) h) :=
  C.X.existsUnique_orientation_of_isEmpty hU hV hD

section Ends

variable {C} [Nonempty L.Y] [Nonempty L'.Y] {e : MarkedConnection C.X.atlas univ C.w₄}
  {p : a.OrientedPoint} {q : b.OrientedPoint}
  {f₁ : Border (PairPaths a.atlas) (PairPaths a.atlas)} (hf₁ : a.Matches f₁ p)
  {f₀ : Border (PairPaths b.atlas) (PairPaths b.atlas)} (hf₀ : b.Matches f₀ q)
include hf₁ hf₀

/-- **One orientation over a cobordism.**  Between oriented critical points each framing of the
linearised operator has one sign by the homotopy, and the same by the standard homotopy. -/
theorem orientation_ends
    (h : Supplements.IsBetween C.X.leftEnd C.X.rightEnd p.connection q.connection e) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ g : Border (FrameOneForm C.X.atlas) (FrameZeroForm C.X.atlas × FrameTwoForm C.X.atlas),
        g.IsFraming (fun u => CobordismData.deformed.doubled
            (C.X.linearised p.connection q.connection e u))
          (C.X.variations e ε) (C.X.values e ε) (oneFormEvals C.X.atlas) →
        ∃ s : ℤˣ, ∀ σ : ℤ,
          (C.X.HasCarriedSign (C.X.deformed p.connection q.connection e) e ε g
            p.framing q.framing σ ↔ σ = s) ∧
          (C.X.HasCarriedSign (C.X.standardHomotopy p.connection q.connection e) e ε g f₁ f₀ σ ↔
            σ = s) :=
  CobordismData.eventually_exists_hasCarriedSign_iff h hf₁ hf₀

/-- So a regular instanton of index zero has one sign, and the same by the standard homotopy. -/
theorem instantonSign_ends (h : C.X.IsInstanton p.connection q.connection e)
    (h0 : C.X.HasIndex p.connection q.connection e 0)
    (hreg : C.X.IsRegular p.connection q.connection e) :
    ∃ s : ℤˣ, ∀ σ : ℤ, (C.X.IsInstantonSign e p q σ ↔ σ = s) ∧
      (C.X.IsStandardSign p.connection q.connection e f₁ f₀ σ ↔ σ = s) := by
  obtain ⟨s, hs⟩ := CobordismData.exists_isInstantonSign_iff h h0 hreg
  exact ⟨s, fun σ => ⟨hs σ, (CobordismData.isInstantonSign_iff_isStandardSign ⟨h.1, h.2.1⟩ hf₁ hf₀
    h0 hreg).symm.trans (hs σ)⟩⟩

end Ends

end Orientation

section Turning

open GaugeAnalysis.Excision in
/-- The linearised operator itself is not complex linear where the almost complex structure
turns, so passing to the complex linear part is a change. -/
theorem linearised_turning_noncomplex (α β : MarkedConnection baseAtlas univ (∅ : Set NoPoints)) :
    CobordismData.deformed.doubled (turningCobordism.linearised α β (FourTorus.waveConnection 1 0)
        (turningCobordism.complexField.oneFormI constantForm)) ≠
      turningCobordism.complexField.valueI (CobordismData.deformed.doubled
        (turningCobordism.linearised α β (FourTorus.waveConnection 1 0) constantForm)) :=
  linearised_turning_not_complexLinear α β

end Turning

end FarTopology.Excision.CobordismSanity

namespace Supplements.ExcisionCobordism

open scoped Manifold ContDiff Topology
open Set Filter
open InstantonWeb InstantonWeb.EmptyModel
open FarTopology.Excision FarTopology.Excision.FourTorus
open Supplements.TorusSurfaces
open GaugeAnalysis.Excision.SingularTorus (singularTorus nonempty_singularCobordism)
open GaugeAnalysis.Excision.TwistedTorus (dualTorus)
open _root_.Manifold.FlatTorus (proj proj_eq_proj_iff continuous_proj)

section ChainMaps

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'}

/-! ### Chain maps -/

/-- The part of degree `i` of `ℤ × ℤ`, with the first coordinate even and the second odd. -/
def coordinatePart (i : ZMod 2) : AddSubgroup (ℤ × ℤ) where
  carrier := {z | (i = 0 → z.2 = 0) ∧ (i = 1 → z.1 = 0)}
  add_mem' {x y} hx hy := ⟨fun h => by simp [hx.1 h, hy.1 h], fun h => by simp [hx.2 h, hy.2 h]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  neg_mem' {x} hx := ⟨fun h => by simp [hx.1 h], fun h => by simp [hx.2 h]⟩

/-- The differential `(x, y) ↦ (0, 2 x)` of `ℤ × ℤ`. -/
def doubling : ℤ × ℤ →+ ℤ × ℤ :=
  (AddMonoidHom.inr ℤ ℤ).comp ((2 • AddMonoidHom.id ℤ).comp (AddMonoidHom.fst ℤ ℤ))

/-- The projection `(x, y) ↦ (x, 0)` of `ℤ × ℤ`. -/
def evenProjection : ℤ × ℤ →+ ℤ × ℤ :=
  (AddMonoidHom.inl ℤ ℤ).comp (AddMonoidHom.fst ℤ ℤ)

/-- On `ℤ × ℤ` with the differential `(x, y) ↦ (0, 2 x)` the identity is a chain map.  The
differential, which commutes with itself, is none, as it changes the degrees; and the projection to
the even part, which keeps them, is none, as it does not commute with the differential. -/
theorem isGradedMap_doubling :
    IsGradedMap coordinatePart coordinatePart doubling doubling (AddMonoidHom.id _) ∧
      ¬ IsGradedMap coordinatePart coordinatePart doubling doubling doubling ∧
      (∀ i, ∀ z ∈ coordinatePart i, evenProjection z ∈ coordinatePart i) ∧
      ¬ IsGradedMap coordinatePart coordinatePart doubling doubling evenProjection := by
  refine ⟨⟨rfl, fun _ _ h => h⟩, fun h => ?_, fun i z hz => ⟨fun _ => rfl, hz.2⟩, fun h => ?_⟩
  · have := (h.2 0 (1, 0) ⟨fun _ => rfl, by decide⟩).1 rfl
    simp [doubling] at this
  · have := DFunLike.congr_fun h.1 (1, 0)
    simp [doubling, evenProjection] at this

section Graded

open scoped DirectSum

/-- The differential of a complex `C` of abelian groups, graded modulo two, on the direct sum of its
groups. -/
def totalDifferential (C : HomologicalComplex AddCommGrpCat (ComplexShape.down (ZMod 2))) :
    (⨁ i, C.X i) →+ ⨁ i, C.X i :=
  DirectSum.toAddMonoid fun i => (DirectSum.of (fun i => C.X i) (i - 1)).comp (C.d i (i - 1)).hom

/-- **The notion is that of Mathlib** for complexes that are graded modulo two: a homomorphism of
the total groups is a chain map just when it is the sum of a morphism of complexes. -/
theorem isGradedMap_total_iff (C C' : HomologicalComplex AddCommGrpCat (ComplexShape.down (ZMod 2)))
    (g : (⨁ i, C.X i) →+ ⨁ i, C'.X i) :
    IsGradedMap (fun i => (DirectSum.of (fun i => C.X i) i).range)
        (fun i => (DirectSum.of (fun i => C'.X i) i).range) (totalDifferential C)
        (totalDifferential C') g ↔
      ∃ F : C ⟶ C', g = DirectSum.map fun i => (F.f i).hom := by
  have hd (C : HomologicalComplex AddCommGrpCat (ComplexShape.down (ZMod 2))) (i : ZMod 2)
      (x : C.X i) : totalDifferential C (DirectSum.of (fun i => C.X i) i x) =
        DirectSum.of (fun i => C.X i) (i - 1) ((C.d i (i - 1)).hom x) := by
    simp [totalDifferential]
  constructor
  · rintro ⟨h, hg⟩
    have hf (i : ZMod 2) (x : C.X i) : g (DirectSum.of (fun i => C.X i) i x) =
        DirectSum.of (fun i => C'.X i) i (g (DirectSum.of (fun i => C.X i) i x) i) := by
      obtain ⟨y, hy⟩ := hg i _ ⟨x, rfl⟩
      rw [← hy, DirectSum.of_eq_same]
    let f (i : ZMod 2) : C.X i →+ C'.X i :=
      { toFun := fun x => g (DirectSum.of (fun i => C.X i) i x) i
        map_zero' := by simp
        map_add' := fun x y => by simp }
    refine ⟨{ f := fun i => AddCommGrpCat.ofHom (f i), comm' := fun i j hij => ?_ },
      DirectSum.addHom_ext fun i x => (hf i x).trans (by simp [f])⟩
    obtain rfl : j = i - 1 := eq_sub_of_add_eq hij
    ext x
    refine (DirectSum.of_injective (β := fun i => C'.X i) (i - 1) ?_)
    have := DFunLike.congr_fun h (DirectSum.of (fun i => C.X i) i x)
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hd, hf, hf i x, hd] at this
    exact this.symm
  · rintro ⟨F, rfl⟩
    refine ⟨DirectSum.addHom_ext fun i x => ?_, ?_⟩
    · have := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (F.comm i (i - 1))) x
      simp only [AddMonoidHom.comp_apply, hd, DirectSum.map_of]
      exact congrArg _ this.symm
    · rintro i _ ⟨x, rfl⟩
      exact ⟨(F.f i).hom x, by simp⟩

end Graded

/-! ### The grading of the complexes -/

/-- The projection to the terms of the degree `i` respects the relations of the chain group. -/
theorem signedRelations_le_ker (a : TwistedFloerData L φ) (i : ZMod 2) :
    signedRelations (TwistedFloerData.SamePoint (a := a)) ≤
      (Finsupp.liftAddHom fun p : a.OrientedPoint => zmultiplesHom a.Chain <|
        if (p.framing.n : ZMod 2) - p.framing.m = i then SignedQuotient.point _ p else 0).ker := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro z ⟨p, q, ε, ⟨τ, hτ, hε⟩, hu, rfl⟩
  have e : ((p.framing.transport (conjugateBy τ) (conjugateBy fun i r => star (τ i r))).n : ℤ) -
      (p.framing.transport (conjugateBy τ) (conjugateBy fun i r => star (τ i r))).m =
        q.framing.n - q.framing.m :=
    index_eq_of_relSign_ne_zero (hε ▸ hu.ne_zero)
  change (p.framing.n : ℤ) - p.framing.m = _ at e
  have e' := congrArg (Int.cast (R := ZMod 2)) e
  push_cast at e'
  have hpq := SignedQuotient.point_eq_zsmul (R := TwistedFloerData.SamePoint (a := a))
    ⟨τ, hτ, hε⟩ hu
  simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, Finsupp.liftAddHom_apply_single,
    zmultiplesHom_apply, one_zsmul, e']
  split_ifs
  · rw [hpq, sub_self]
  · simp

/-- The sum of the terms of the degree `i` of a chain. -/
def partOf (a : TwistedFloerData L φ) (i : ZMod 2) : a.Chain →+ a.Chain :=
  QuotientAddGroup.lift _ _ (signedRelations_le_ker a i)

/-- On the critical points it keeps those of this degree. -/
theorem partOf_point (i : ZMod 2) (p : a.OrientedPoint) :
    partOf a i (SignedQuotient.point _ p) =
      if (p.framing.n : ZMod 2) - p.framing.m = i then SignedQuotient.point _ p else 0 := by
  rw [partOf, SignedQuotient.point, QuotientAddGroup.lift_mk, Finsupp.liftAddHom_apply_single,
    zmultiplesHom_apply, one_zsmul, SignedQuotient.point]

/-- A chain of the degree `i` is its part of this degree. -/
theorem partOf_eq {i : ZMod 2} {x : a.Chain} (hx : x ∈ parityPart a i) : partOf a i x = x := by
  suffices h : parityPart a i ≤ (partOf a i).eqLocus (AddMonoidHom.id _) from h hx
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨p, hp, rfl⟩
  exact (partOf_point i p).trans (if_pos hp)

/-- And it has no part of another degree. -/
theorem partOf_eq_zero {i j : ZMod 2} (hij : i ≠ j) {x : a.Chain} (hx : x ∈ parityPart a i) :
    partOf a j x = 0 := by
  suffices h : parityPart a i ≤ (partOf a j).ker from h hx
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨p, rfl, rfl⟩
  exact (partOf_point j p).trans (if_neg hij)

/-- The chain group is the direct sum of its parts of even and of odd degree. -/
theorem isCompl_parityPart : IsCompl (parityPart a 0) (parityPart a 1) := by
  refine ⟨AddSubgroup.disjoint_def.2 fun {x} h0 h1 => ?_, codisjoint_iff_le_sup.2 fun x _ => ?_⟩
  · rw [← partOf_eq h0, partOf_eq_zero (by decide) h1]
  · clear * -
    induction x using QuotientAddGroup.induction_on with | _ x
    induction x using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | single p c =>
      have e : (QuotientAddGroup.mk (Finsupp.single p c) : a.Chain) =
          c • SignedQuotient.point _ p := by
        rw [SignedQuotient.point, ← QuotientAddGroup.mk_zsmul, Finsupp.smul_single, smul_eq_mul,
          mul_one]
      rw [e]
      refine zsmul_mem ?_ c
      rcases (show ∀ i : ZMod 2, i = 0 ∨ i = 1 by decide)
        ((p.framing.n : ZMod 2) - p.framing.m) with h | h
      · exact AddSubgroup.mem_sup_left (AddSubgroup.subset_closure (mem_image_of_mem _ h))
      · exact AddSubgroup.mem_sup_right (AddSubgroup.subset_closure (mem_image_of_mem _ h))

/-- The differential changes the degree. -/
theorem differential_mem_parityPart {i : ZMod 2} {x : a.Chain} (hx : x ∈ parityPart a i) :
    a.differential x ∈ parityPart a (i + 1) :=
  countHom_mem_closure (fun p O q σ hp h hσ => by
    rw [mem_ofPred_eq, ← parity_eq_of_isIncidence h hσ.ne_zero, hp]) hx

/-- The map of a cobordism keeps the degree: it is a chain map as soon as it commutes with the
differentials. -/
theorem isChainMap_chainMap_iff {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
    {left : ℝ × L.Y → W} {right : ℝ × L'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
    (X : CobordismData a b left right S₄ w₄ φ₄) :
    CobordismData.IsChainMap X.chainMap ↔
      ∀ z, X.chainMap (a.differential z) = b.differential (X.chainMap z) :=
  ⟨fun h z => DFunLike.congr_fun h.1 z, fun h => ⟨AddMonoidHom.ext h, fun _ _ hx =>
    countHom_mem_closure (fun p O q σ hp h hσ => by
      rw [mem_ofPred_eq, ← parity_eq_of_isCounted h hσ.ne_zero, hp]) hx⟩⟩

/-- The identity is a chain map, composites of chain maps are, and the differential is one only if
it is zero. -/
theorem isChainMap_comp {L'' : TwistedLink} {φ'' : AddSubgroup (signClasses L''.Y)}
    {c : TwistedFloerData L'' φ''} {f : a.Chain →+ b.Chain} {g : b.Chain →+ c.Chain}
    (hf : CobordismData.IsChainMap f) (hg : CobordismData.IsChainMap g) :
    CobordismData.IsChainMap (g.comp f) ∧ CobordismData.IsChainMap (AddMonoidHom.id a.Chain) ∧
      (CobordismData.IsChainMap a.differential ↔ a.differential = 0) := by
  refine ⟨⟨?_, fun i x hx => hg.2 i _ (hf.2 i x hx)⟩, ⟨rfl, fun _ _ h => h⟩, fun h => ?_,
    fun h => ?_⟩
  · rw [AddMonoidHom.comp_assoc, hf.1, ← AddMonoidHom.comp_assoc, hg.1, AddMonoidHom.comp_assoc]
  · have key : ∀ i : ZMod 2, ∀ x ∈ parityPart a i, a.differential x = 0 := fun i x hx => by
      rw [← partOf_eq (h.2 i x hx), partOf_eq_zero (add_ne_left.2 one_ne_zero)
        (differential_mem_parityPart hx)]
    refine AddMonoidHom.ext fun x => ?_
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1
      (isCompl_parityPart.codisjoint.eq_top.symm ▸ AddSubgroup.mem_top x :
        x ∈ parityPart a 0 ⊔ parityPart a 1)
    rw [map_add, key 0 y hy, key 1 z hz, add_zero, AddMonoidHom.zero_apply]
  · rw [h]
    exact ⟨by rw [AddMonoidHom.zero_comp, AddMonoidHom.comp_zero],
      fun i x _ => zero_mem (parityPart a i)⟩

/-- The map of the cobordism with no points is a chain map. -/
theorem isChainMap_void :
    CobordismData.IsChainMap FarTopology.Excision.CobordismSanity.voidCobordism.chainMap :=
  (isChainMap_chainMap_iff _).2 fun z => by
    simp only [FarTopology.Excision.TwistedComplexSanity.differential_void', AddMonoidHom.zero_apply,
      map_zero]

end ChainMaps

/-! ### The surface dual to `w₂` -/

/-- Near each of its points the surface lies where two coordinates are zero. -/
theorem exists_coords {W : Type} [TopologicalSpace W] [ChartedSpace (Coord 4) W] {S₄ w₄ : Set W}
    (h : IsSurfaceLocus S₄ w₄) {x : W} (hx : x ∈ w₄) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ W, x ∈ φ.source ∧ ∃ s : Fin 4 ≃ Fin 4,
      ∀ y ∈ φ.source ∩ w₄, φ y (s 0) = 0 ∧ φ y (s 1) = 0 := by
  by_cases hS : x ∈ S₄
  · obtain ⟨φ, hφ, hx', -, h | h⟩ := h.2.2 x ⟨hx, hS⟩
    · refine ⟨φ, hφ, hx', (Equiv.swap 0 1).trans (Equiv.swap 0 3), fun y hy => ?_⟩
      have := (h y hy.1).1 hy.2
      exact ⟨this.1, this.2.1⟩
    · exact ⟨φ, hφ, hx', Equiv.refl _, fun y hy => (h y hy.1).1 hy.2⟩
  · obtain ⟨φ, hφ, hx', h⟩ := h.2.1 x ⟨hx, hS⟩
    exact ⟨φ, hφ, hx', (Equiv.swap 0 2).trans (Equiv.swap 1 3), fun y hy => (h y hy.1).1 hy.2⟩

section Data

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W}
  {right : ℝ × L'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  (X : CobordismData a b left right S₄ w₄ φ₄)
include X

/-- The singular set is a smooth surface. -/
theorem exists_sliceChart {p : W} (hp : p ∈ S₄) :
    ∃ c ∈ IsManifold.maximalAtlas (𝓡 4) ∞ W, p ∈ c.source ∧
      ∀ m ∈ c.source, m ∈ S₄ ↔ c m 2 = 0 ∧ c m 3 = 0 :=
  Supplements.Excision.exists_sliceChart X.complexField hp (X.isConical p hp)

/-- The set dual to `w₂` contains no open piece of a smooth hypersurface: it is no thicker than a
surface. -/
theorem not_hypersurface_subset {c : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 4))}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 4) ∞ W) {U : Set W} (hU : IsOpen U) {k : Fin 4} {x : W}
    (hx : x ∈ U ∩ c.source) (h0 : c x k = 0) : ¬ ∀ y ∈ U ∩ c.source, c y k = 0 → y ∈ w₄ :=
  fun hw => by
  obtain ⟨ψ, hψ, hxψ, s, hs⟩ := exists_coords X.isSurface (hw x hx h0)
  obtain ⟨D, hD, hker⟩ := exists_derivative hc hψ hx.2 hxψ
  -- a direction of the hypersurface in which the other two coordinates do not change
  let T : Coord 4 →ₗ[ℝ] Fin 3 → ℝ :=
    { toFun := fun v => ![v k, D v (s 2), D v (s 3)]
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := T) (by simp))
  have hT : v k = 0 ∧ D v (s 2) = 0 ∧ D v (s 3) = 0 := by
    have := LinearMap.mem_ker.1 hv
    exact ⟨congrFun this 0, congrFun this 1, congrFun this 2⟩
  have hγ : Tendsto (fun t : ℝ => c x + t • v) (𝓝 0) (𝓝 (c x)) := by
    have : Continuous fun t : ℝ => c x + t • v := by fun_prop
    simpa using this.tendsto 0
  have hn : c.target ∩ c.symm ⁻¹' (U ∩ ψ.source) ∈ 𝓝 (c x) :=
    inter_mem (c.open_target.mem_nhds (c.map_source hx.2))
      ((c.continuousAt_symm (c.map_source hx.2)).preimage_mem_nhds
        (by rw [c.left_inv hx.2]; exact (hU.inter ψ.open_source).mem_nhds ⟨hx.1, hxψ⟩))
  have hz : ∀ i : Fin 4, (∀ y ∈ ψ.source ∩ w₄, ψ y i = 0) → D v i = 0 := fun i hi => by
    have h1 : HasDerivAt (fun t : ℝ => (ψ ∘ c.symm) (c x + t • v) i) (D v i) 0 := by
      have h2 : HasFDerivAt (ψ ∘ c.symm) D (c x + (0 : ℝ) • v) := by simpa using hD
      have h3 := h2.comp_hasDerivAt (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (c x))
      rw [one_smul] at h3
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
    refine (h1.congr_of_eventuallyEq (f₁ := fun _ => (0 : ℝ)) ?_).unique (hasDerivAt_const _ _)
    filter_upwards [hγ.eventually hn] with t ht
    refine (hi _ ⟨ht.2.2, hw _ ⟨ht.2.1, c.map_target ht.1⟩ ?_⟩).symm
    rw [c.right_inv ht.1]
    simp [h0, hT.1]
  refine hv0 (hker v ?_)
  ext i
  obtain ⟨j, rfl⟩ := s.surjective i
  fin_cases j
  exacts [hz _ fun y hy => (hs y hy).1, hz _ fun y hy => (hs y hy).2, hT.2.1, hT.2.2]

/-- No open part of the singular surface lies in the surface dual to `w₂`: the two meet in curves
and points. -/
theorem not_singular_subset {U : Set W} (hU : IsOpen U) (hS : (U ∩ S₄).Nonempty) :
    ¬ U ∩ S₄ ⊆ w₄ := fun hs => by
  obtain ⟨x, hx⟩ := hS
  obtain ⟨c, -, hc, h, h'⟩ := X.isSurface.2.2 x ⟨hs hx, hx.2⟩
  obtain ⟨y, ⟨hy, hy'⟩, hne, hl⟩ := exists_shift c hc (hU.mem_nhds hx.1) 1
  have hy₄ : y ∈ w₄ := hs ⟨hy, (h y hy').2 (by
    rw [hl 2 (by decide), hl 3 (by decide)]; exact (h x hc).1 hx.2)⟩
  have h1 : ∀ z ∈ c.source, z ∈ w₄ → c z 1 = 0 := fun z hz hz' => by
    rcases h' with h' | h'
    exacts [((h' z hz).1 hz').1, ((h' z hz).1 hz').2]
  exact hne ((h1 y hy' hy₄).trans (h1 x hc (hs hx)).symm)

/-- On a cobordism without ends the surface dual to `w₂` is compact. -/
theorem isCompact_surface [IsEmpty L.Y] [IsEmpty L'.Y] : IsCompact w₄ := by
  have h := X.isEndPair.2.1
  rw [eq_empty_of_forall_notMem (s := left '' (Iio (-2) ×ˢ univ)) fun _ ⟨q, _, _⟩ =>
      isEmptyElim q.2, eq_empty_of_forall_notMem (s := right '' (Ioi 2 ×ˢ univ))
      fun _ ⟨q, _, _⟩ => isEmptyElim q.2, empty_union, compl_empty] at h
  exact h.of_isClosed_subset X.isSurface.1 (subset_univ _)

end Data

/-! ### Surfaces on the four-torus -/

/-- The data on the four-torus with the singular surface `S` and the surface `w` dual to `w₂`. -/
abbrev TorusData (S w : Set Torus) : Type _ :=
  CobordismData (emptyData (⊥ : AddSubgroup (signClasses NoPoints)))
    (emptyData (⊥ : AddSubgroup (signClasses NoPoints))) noEnd noEnd S w
    (⊥ : AddSubgroup (signClasses Torus))

/-- Data on the torus stay data with another surface dual to `w₂`. -/
def withSurface {S w w' : Set Torus} (X : TorusData S w) (h : IsSurfaceLocus S w') :
    TorusData S w' :=
  { X with
    isSurface := h
    meetsInCurves := ⟨fun _ _ y => (no_point y).elim, fun _ _ y => (no_point y).elim⟩ }

/-- A surface dual to `w₂` may cross the singular surface: so does a two-torus in the four-torus. -/
theorem nonempty_crossing : Nonempty (TorusData singularTorus dualTorus) :=
  let ⟨⟨X⟩, _⟩ := nonempty_singularCobordism
  ⟨withSurface X ⟨Supplements.Excision.isSurface_dualTorus.1, fun _ hm =>
    let ⟨c, hc, hm, _, h⟩ := exists_planeChart hm.1 univ_mem
    ⟨c, hc, hm, h⟩, fun _ hm =>
      let ⟨c, hc, hm, hS, h⟩ := exists_crossingChart hm.1 hm.2
      ⟨c, hc, hm, hS, .inr h⟩⟩⟩

/-- A surface dual to `w₂` may have its boundary on the singular surface: so does the upper half of
a sphere that stands on a two-torus in the four-torus. -/
theorem nonempty_dome : Nonempty (TorusData singularTorus (proj '' dome)) :=
  let ⟨⟨X⟩, _⟩ := nonempty_singularCobordism
  ⟨withSurface X ⟨(isCompact_dome.image continuous_proj).isClosed,
    fun _ hm => exists_domeChart hm.1 hm.2, fun _ hm =>
      let ⟨c, hc, hm, hS, h⟩ := exists_rimChart hm.1 hm.2
      ⟨c, hc, hm, hS, .inl h⟩⟩⟩

/-- The singular surface is not dual to `w₂`. -/
theorem isEmpty_singularTorus : IsEmpty (TorusData singularTorus singularTorus) :=
  ⟨fun X => not_singular_subset X isOpen_univ
    ⟨proj 0, trivial, proj_mem_singular.2 ⟨⟨0, by simp⟩, 0, by simp⟩⟩ inter_subset_right⟩

/-- A two-torus without one of its points is not dual to `w₂`. -/
theorem isEmpty_punctured : IsEmpty (TorusData ∅ (dualTorus \ {proj 0})) := by
  refine ⟨fun X => ?_⟩
  have hc := X.isSurface.1
  let γ : ℝ → Coord 4 := fun t => t • EuclideanSpace.single 2 (1 : ℝ)
  have hγ : Tendsto (fun t => proj (γ t)) (𝓝[≠] 0) (𝓝 (proj 0)) := by
    have h : Continuous fun t => proj (γ t) := continuous_proj.comp (by fun_prop)
    simpa [γ] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine (hc.mem_of_tendsto hγ ?_).2 rfl
  have h1 : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| < 1 := nhdsWithin_le_nhds
    ((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const one_pos)
  filter_upwards [h1, self_mem_nhdsWithin] with t ht ht0
  refine ⟨proj_mem_dual.2 ⟨⟨0, by simp [γ]⟩, 0, by simp [γ]⟩, fun e => ht0 ?_⟩
  obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 (mem_singleton_iff.1 e) 2
  have hn' : -t = n := by simpa [γ] using hn
  have h2 : |(n : ℝ)| < 1 := by rwa [← hn', abs_neg]
  rw [(Int.abs_lt_one_iff (a := n)).1 (by exact_mod_cast h2), Int.cast_zero, neg_eq_zero] at hn'
  exact hn'

/-- A three-torus is not dual to `w₂`. -/
theorem isEmpty_threeTorus : IsEmpty (TorusData ∅ (proj '' {x : Coord 4 | x 3 = 0})) := by
  refine ⟨fun X => ?_⟩
  obtain ⟨c, hc, h0, h⟩ := exists_flatChart (z := 0) univ_mem (Equiv.refl _)
  have e0 : c (proj 0) 3 = 0 := by
    obtain ⟨y, ⟨-, hy⟩, e, e'⟩ := h _ h0
    obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 e 3
    rw [e']
    exact (isInt_iff ⟨0, by simp⟩ hy).1 ⟨-n, by
      simp only [PiLp.zero_apply, zero_sub] at hn
      simp [← hn]⟩
  refine not_hypersurface_subset X hc isOpen_univ (k := 3) ⟨trivial, h0⟩ e0 fun m hm hm3 => ?_
  obtain ⟨y, -, rfl, e⟩ := h m hm.2
  exact ⟨y, by simpa [e] using hm3, rfl⟩

end Supplements.ExcisionCobordism

end
