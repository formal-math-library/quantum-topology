import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SphereWedgeTopology
import Canon.Other.Proofs.Lemmas.Topology.SphereLoopClasses
import Mathlib.Topology.Connected.PathConnected

/-!
# Loops in a sphere times a space, collapsed

For a space `B`, the product of `B` with the collapsed cube, with `B` times the base point
collapsed. A closed part of the cube with a map of it to `B` and a map of it to `ℝᴺ` that is
outside the ball on its frontier gives a loop in that space, and homotopies of such maps give
homotopies of loops.
-/

noncomputable section

open Set Metric unitInterval Topology.Homotopy
open scoped Topology

namespace Canon

namespace CubeLoop

open LinkHomology

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X] {N m : ℕ}

/-- `π` presents `X` as `B` times the collapsed cube with `B` times the base point collapsed to
`x₀`. -/
structure IsBaseCollapse (π : C(B × SphereWedge N Unit, X)) (x₀ : X) : Prop where
  isQuotientMap : Topology.IsQuotientMap π
  apply_base : ∀ b, π (b, SphereWedge.base) = x₀
  eq_of_eq : ∀ a c, π a = π c → a.2 = c.2 ∧ (a.2 ≠ SphereWedge.base → a.1 = c.1)

namespace IsBaseCollapse

variable {π : C(B × SphereWedge N Unit, X)} {x₀ : X} (hπ : IsBaseCollapse π x₀)
include hπ

theorem factorsThrough_snd :
    Function.FactorsThrough (ContinuousMap.snd : C(B × SphereWedge N Unit, SphereWedge N Unit)) π :=
  fun a c h => (hπ.eq_of_eq a c h).1

/-- The point of the collapsed cube of a point of the space. -/
def sphereCoord : C(X, SphereWedge N Unit) :=
  hπ.isQuotientMap.lift ContinuousMap.snd hπ.factorsThrough_snd

theorem sphereCoord_apply (a : B × SphereWedge N Unit) : hπ.sphereCoord (π a) = a.2 :=
  ContinuousMap.congr_fun (hπ.isQuotientMap.lift_comp _ hπ.factorsThrough_snd) a

theorem exists_eq (x : X) : ∃ b, π (b, hπ.sphereCoord x) = x := by
  obtain ⟨⟨b, w⟩, rfl⟩ := hπ.isQuotientMap.surjective x
  exact ⟨b, by rw [hπ.sphereCoord_apply]⟩

/-- The point of `B` of a point of the space, meaningful away from the base point. -/
def baseCoord (x : X) : B := (hπ.exists_eq x).choose

theorem apply_coord (x : X) : π (hπ.baseCoord x, hπ.sphereCoord x) = x :=
  (hπ.exists_eq x).choose_spec

theorem baseCoord_apply (a : B × SphereWedge N Unit) (ha : a.2 ≠ SphereWedge.base) :
    hπ.baseCoord (π a) = a.1 := by
  have e := hπ.eq_of_eq _ _ (hπ.apply_coord (π a))
  exact e.2 (e.1 ▸ ha)

/-- The base point lies over the base point of the collapsed cube. -/
theorem sphereCoord_base : hπ.sphereCoord x₀ = SphereWedge.base := by
  obtain ⟨b, -⟩ := hπ.exists_eq x₀
  exact (congrArg hπ.sphereCoord (hπ.apply_base b).symm).trans (hπ.sphereCoord_apply _)

theorem isOpen_sphereCoord_ne : IsOpen {x | hπ.sphereCoord x ≠ SphereWedge.base} := by
  have : T2Space (SphereWedge N Unit) := SphereWedge.t2Space
  exact isOpen_compl_singleton.preimage hπ.sphereCoord.continuous

theorem continuousOn_baseCoord :
    ContinuousOn hπ.baseCoord {x | hπ.sphereCoord x ≠ SphereWedge.base} := by
  let U := {x | hπ.sphereCoord x ≠ SphereWedge.base}
  rw [continuousOn_iff_continuous_domRestrict]
  refine (hπ.isQuotientMap.restrictPreimage_isOpen hπ.isOpen_sphereCoord_ne).continuous_iff.2
    ((continuous_fst.comp continuous_subtype_val).congr fun a => ?_)
  refine (hπ.baseCoord_apply a.1 fun h => ?_).symm
  exact a.2 ((hπ.sphereCoord_apply a.1).trans h)

/-- A loop of the collapsed cube over a point of `B`. -/
def fibreLoop (b : B) (g : Ω^ (Fin m) (SphereWedge N Unit) SphereWedge.base) :
    Ω^ (Fin m) X x₀ :=
  ⟨⟨fun y => π (b, g y), π.continuous.comp (continuous_const.prodMk g.1.continuous)⟩,
    fun y hy => (congrArg (fun w => π (b, w)) (g.2 y hy)).trans (hπ.apply_base b)⟩

theorem fibreLoop_apply (b : B) (g : Ω^ (Fin m) (SphereWedge N Unit) SphereWedge.base)
    (y : Fin m → I) : hπ.fibreLoop b g y = π (b, g y) :=
  rfl

/-- Loops over two joined points of `B` are homotopic. -/
theorem fibreLoop_homotopic {b b' : B} (γ : Path b b')
    (g : Ω^ (Fin m) (SphereWedge N Unit) SphereWedge.base) :
    GenLoop.Homotopic (hπ.fibreLoop b g) (hπ.fibreLoop b' g) := by
  refine ⟨⟨⟨⟨fun p => π (γ p.1, g p.2), π.continuous.comp
    ((γ.continuous.comp continuous_fst).prodMk (g.1.continuous.comp continuous_snd))⟩,
    fun y => ?_, fun y => ?_⟩, fun t y hy => ?_⟩⟩
  · show π (γ 0, g y) = π (b, g y)
    rw [γ.source]
  · show π (γ 1, g y) = π (b', g y)
    rw [γ.target]
  · show π (γ t, g y) = π (b, g y)
    rw [show g y = SphereWedge.base from g.2 y hy, hπ.apply_base, hπ.apply_base]

end IsBaseCollapse

/-- A closed part of the cube, a map of it to `B`, and a map to `ℝᴺ` outside the ball on its
frontier. -/
structure BaseCut (B : Type) [TopologicalSpace B] (m N : ℕ) where
  /-- The closed set. -/
  support : Set (Fin m → ℝ)
  isClosed_support : IsClosed support
  subset_cube : support ⊆ Icc 0 1
  /-- The map to `B`. -/
  base : (Fin m → ℝ) → B
  continuousOn_base : ContinuousOn base support
  /-- The map to `ℝᴺ`. -/
  map : C(Fin m → ℝ, Fin N → ℝ)
  le_norm : ∀ y ∈ frontier support, 1 / 2 ≤ ‖map y‖

namespace BaseCut

variable {π : C(B × SphereWedge N Unit, X)} {x₀ : X} (hπ : IsBaseCollapse π x₀)

open scoped Classical in
/-- The loop of the data. -/
def loop (d : BaseCut B m N) : Ω^ (Fin m) X x₀ :=
  ⟨⟨fun y => if cubeCoe m y ∈ d.support
      then π (d.base (cubeCoe m y), collapseOutside N (d.map (cubeCoe m y))) else x₀, by
    refine continuous_if (fun y hy => ?_) (π.continuous.comp_continuousOn ?_) continuousOn_const
    · rw [collapseOutside_eq_base
        (d.le_norm _ ((cubeCoe m).continuous.frontier_preimage_subset d.support hy)),
        hπ.apply_base]
    · have hs : closure {y | cubeCoe m y ∈ d.support} ⊆ {y | cubeCoe m y ∈ d.support} :=
        (d.isClosed_support.preimage (cubeCoe m).continuous).closure_eq.subset
      exact (d.continuousOn_base.comp (cubeCoe m).continuous.continuousOn hs).prodMk
        (((collapseOutside N).continuous.comp
          (d.map.continuous.comp (cubeCoe m).continuous)).continuousOn)⟩,
    fun y hy => by
      show (if _ then _ else _) = x₀
      split_ifs with h
      · rw [collapseOutside_eq_base (d.le_norm _ (mem_frontier_of_boundary d.subset_cube hy h)),
          hπ.apply_base]
      · rfl⟩

open scoped Classical in
theorem loop_apply (d : BaseCut B m N) (y : Fin m → I) :
    d.loop hπ y = if cubeCoe m y ∈ d.support
      then π (d.base (cubeCoe m y), collapseOutside N (d.map (cubeCoe m y))) else x₀ :=
  rfl

/-- The loop is at the base point where the map is out of the ball. -/
theorem loop_eq_base (d : BaseCut B m N) {y : Fin m → I}
    (h : cubeCoe m y ∈ d.support → 1 / 2 ≤ ‖d.map (cubeCoe m y)‖) : d.loop hπ y = x₀ := by
  rw [loop_apply]
  split_ifs with hy
  · rw [collapseOutside_eq_base (h hy), hπ.apply_base]
  · rfl

/-- Homotopies of the two maps on one support give homotopic loops. -/
theorem homotopic_of_family (d d' : BaseCut B m N) (hs : d'.support = d.support)
    (β : I × (Fin m → ℝ) → B) (hβ : ContinuousOn β (univ ×ˢ d.support))
    (Φ : I × (Fin m → ℝ) → Fin N → ℝ) (hΦ : Continuous Φ)
    (hβ₀ : ∀ y ∈ d.support, β (0, y) = d.base y) (hβ₁ : ∀ y ∈ d.support, β (1, y) = d'.base y)
    (hΦ₀ : ∀ y ∈ d.support, Φ (0, y) = d.map y) (hΦ₁ : ∀ y ∈ d.support, Φ (1, y) = d'.map y)
    (hb : ∀ t, ∀ y ∈ frontier d.support, 1 / 2 ≤ ‖Φ (t, y)‖) :
    GenLoop.Homotopic (d.loop hπ) (d'.loop hπ) := by
  classical
  let c : I × (Fin m → I) → I × (Fin m → ℝ) := fun p => (p.1, cubeCoe m p.2)
  have hc : Continuous c := continuous_fst.prodMk ((cubeCoe m).continuous.comp continuous_snd)
  refine ⟨⟨⟨⟨fun p => if cubeCoe m p.2 ∈ d.support
      then π (β (c p), collapseOutside N (Φ (c p))) else x₀, ?_⟩,
    fun y => ?_, fun y => ?_⟩, fun t y hy => ?_⟩⟩
  · refine continuous_if (fun p hp => ?_) (π.continuous.comp_continuousOn ?_) continuousOn_const
    · have hf : cubeCoe m p.2 ∈ frontier d.support :=
        ((cubeCoe m).continuous.comp continuous_snd).frontier_preimage_subset d.support hp
      rw [collapseOutside_eq_base (hb (c p).1 (c p).2 hf), hπ.apply_base]
    · have hK : closure {p : I × (Fin m → I) | cubeCoe m p.2 ∈ d.support} ⊆
          {p | cubeCoe m p.2 ∈ d.support} :=
        (d.isClosed_support.preimage
          ((cubeCoe m).continuous.comp continuous_snd)).closure_eq.subset
      exact (hβ.comp hc.continuousOn fun p hp => ⟨mem_univ _, hK hp⟩).prodMk
        (((collapseOutside N).continuous.comp (hΦ.comp hc)).continuousOn)
  · show (if _ then _ else _) = d.loop hπ y
    rw [loop_apply]
    split_ifs with h
    · rw [hβ₀ _ h, hΦ₀ _ h]
    · rfl
  · show (if _ then _ else _) = d'.loop hπ y
    rw [loop_apply, hs]
    split_ifs with h
    · rw [hβ₁ _ h, hΦ₁ _ h]
    · rfl
  · show (if _ then _ else _) = d.loop hπ y
    rw [show d.loop hπ y = x₀ from (d.loop hπ).2 y hy]
    split_ifs with h
    · rw [collapseOutside_eq_base (hb _ _ (mem_frontier_of_boundary d.subset_cube hy h)),
        hπ.apply_base]
    · rfl

/-- The data with the map multiplied by a factor at least one. -/
def scale (d : BaseCut B m N) {s : ℝ} (hs : 1 ≤ s) : BaseCut B m N where
  support := d.support
  isClosed_support := d.isClosed_support
  subset_cube := d.subset_cube
  base := d.base
  continuousOn_base := d.continuousOn_base
  map := s • d.map
  le_norm y hy := (d.le_norm y hy).trans (by
    rw [ContinuousMap.smul_apply, norm_smul, Real.norm_of_nonneg (zero_le_one.trans hs)]
    exact le_mul_of_one_le_left (norm_nonneg _) hs)

/-- Larger multiples give homotopic loops. -/
theorem homotopic_scale (d : BaseCut B m N) {s : ℝ} (hs : 1 ≤ s) :
    GenLoop.Homotopic (d.loop hπ) ((d.scale hs).loop hπ) :=
  homotopic_of_family hπ d (d.scale hs) rfl (fun p => d.base p.2)
    (d.continuousOn_base.comp continuous_snd.continuousOn fun _ hp => hp.2)
    (fun p => ((1 - (p.1 : ℝ)) + p.1 * s) • d.map p.2) (by fun_prop)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun y _ => by simp) (fun y _ => by simp [scale])
    fun t y hy => (d.le_norm y hy).trans (by
      have h1 : (1 : ℝ) ≤ (1 - (t : ℝ)) + t * s := by
        nlinarith [mul_nonneg t.2.1 (sub_nonneg.2 hs)]
      rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans h1)]
      exact le_mul_of_one_le_left (norm_nonneg _) h1)

/-- With a constant map to `B` the loop lies over a point. -/
theorem exists_fibreLoop_eq (d : BaseCut B N N) (b : B) (hd : ∀ y ∈ d.support, d.base y = b) :
    ∃ g : Ω^ (Fin N) (SphereWedge N Unit) SphereWedge.base, d.loop hπ = hπ.fibreLoop b g := by
  classical
  refine ⟨(⟨d.support, d.isClosed_support, d.subset_cube, d.map, d.le_norm⟩ : CutData N).loop,
    GenLoop.ext _ _ fun y => ?_⟩
  rw [loop_apply, IsBaseCollapse.fibreLoop_apply, CutData.loop_apply]
  show _ = π (b, if cubeCoe N y ∈ d.support then collapseOutside N (d.map (cubeCoe N y))
    else SphereWedge.base)
  split_ifs with h
  · rw [hd _ h]
  · rw [hπ.apply_base]

end BaseCut

end CubeLoop

end Canon

end
