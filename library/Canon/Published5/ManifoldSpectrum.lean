import Canon.AlgebraicTopology.StableHomotopy.Spectrum
import Canon.Published5.ManifoldStabilisation
import Canon.Published5.SubmanifoldTranslation
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The spectrum of the spaces of closed manifolds

The spaces `Ψ_E(ℝ^N)` of closed manifolds with a tangential structure, compact or not, form a
spectrum, whose structure maps scan along a new axis. A manifold `M` in `ℝ^N` gives the loop of the
manifolds `M × {c}` in `ℝ^(N+1)`. It begins and ends at the empty manifold, since `M × {c}` leaves
each compact set as `c` tends to infinity.

## Main definitions

* `Published5.collapse f`: the collapse onto an open subset.
* `Published5.ManifoldSpace.translate a M`: the translate `M + a`, the empty manifold for `a = ∞`.
* `Published5.loopCoordinate`: the interval `[0, 1]` as the line with its ends at infinity.
* `Published5.manifoldSpectrum F E d`: the spectrum of the spaces `Ψ_E(ℝ^N)`.
-/

open Bundle Filter HigherBord Set Function Topology
open scoped unitInterval

noncomputable section

namespace Published5

section Collapse

variable {P Q : Type*}

/-- The collapse onto an open subset, for an open embedding `f : P → Q`: the map from `Q` to the
one-point compactification of `P` that undoes `f` and sends all other points to `∞`. -/
def collapse (f : P → Q) : Q → OnePoint P :=
  extend f OnePoint.some fun _ => .infty

/-- The collapse undoes the embedding. -/
@[simp]
theorem collapse_apply {f : P → Q} (hf : Injective f) (p : P) : collapse f (f p) = p :=
  hf.extend_apply _ _ p

/-- The collapse sends the points outside the image to `∞`. -/
theorem collapse_of_notMem {f : P → Q} {q : Q} (hq : q ∉ range f) : collapse f q = .infty :=
  extend_apply' _ _ q hq

/-- The collapse onto an open subset of a Hausdorff space is continuous. -/
theorem continuous_collapse [TopologicalSpace P] [TopologicalSpace Q] [T2Space Q] {f : P → Q}
    (hf : IsOpenEmbedding f) : Continuous (collapse f) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hq : q ∈ range f
  · obtain ⟨p, rfl⟩ := hq
    rw [← hf.continuousAt_iff]
    exact (OnePoint.continuous_coe.continuousAt (x := p)).congr
      (.of_forall fun p => (collapse_apply hf.injective p).symm)
  · rw [ContinuousAt, collapse_of_notMem hq, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro s ⟨-, hs⟩
    have hfs : (f '' s)ᶜ ∈ 𝓝 q :=
      (hs.image hf.continuous).isClosed.isOpen_compl.mem_nhds fun ⟨p, _, hp⟩ => hq ⟨p, hp⟩
    filter_upwards [hfs] with r hr
    by_cases h : r ∈ range f
    · obtain ⟨p, rfl⟩ := h
      rw [collapse_apply hf.injective]
      exact .inl ⟨p, fun hp => hr ⟨p, hp, rfl⟩, rfl⟩
    · exact .inr (collapse_of_notMem h)

end Collapse

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d : ℕ}

namespace ManifoldSpace

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The translate `M + v` of a structured manifold by a vector `v`, with the structure moved along;
the translate by `∞` is the empty manifold. -/
def translate : OnePoint V → ManifoldSpace F E d V → ManifoldSpace F E d V
  | .infty, _ => empty
  | .some v, M =>
    { manifold := shift v M.manifold
      toFun := fun q => M.toFun ⟨(q.1.1 - v, q.1.2), q.2.1,
        (tangentSpace_shift M.manifold.2.2.2 q.2.1).le q.2.2⟩
      continuous_toFun := M.continuous_toFun.comp (((continuous_fst.sub continuous_const).prodMk
        continuous_snd).comp continuous_subtype_val |>.subtype_mk _)
      exists_linearEquiv := fun x => by
        obtain ⟨b, L, hL⟩ := M.exists_linearEquiv ⟨x - v, x.2⟩
        let T := LinearEquiv.ofEq _ _ (tangentSpace_shift M.manifold.2.2.2 (v := v) x.2)
        exact ⟨b, T.trans L, fun u => hL (T u)⟩ }

/-- The vector of a point of the one-point compactification, zero for `∞`. -/
def finitePart (a : OnePoint V) : V :=
  a.elim 0 id

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Away from `∞` the vector depends continuously on the point. -/
theorem continuousAt_finitePart {a : OnePoint V} (ha : a ≠ .infty) :
    ContinuousAt (finitePart : OnePoint V → V) a := by
  obtain ⟨v, rfl⟩ := OnePoint.ne_infty_iff_exists.1 ha
  exact OnePoint.continuousAt_coe.2 continuousAt_id

/-- The manifold of the translate by a finite vector. -/
theorem forget_translate {a : OnePoint V} (ha : a ≠ .infty) (M : ManifoldSpace F E d V) :
    (translate a M).forget = shift (finitePart a) M.manifold := by
  obtain ⟨v, rfl⟩ := OnePoint.ne_infty_iff_exists.1 ha
  rfl

/-- A translate with a tangent vector is the one by a finite vector. -/
theorem mem_tangentVectors_of_translate {a : OnePoint V} {M : ManifoldSpace F E d V} {q : V × V}
    (hq : q ∈ tangentVectors (translate a M).manifold.1) :
    a ≠ .infty ∧ ∃ h : (q.1 - finitePart a, q.2) ∈ tangentVectors M.manifold.1,
      (translate a M).toFun ⟨q, hq⟩ = M.toFun ⟨_, h⟩ := by
  cases a with
  | infty => exact hq.1.elim
  | coe v =>
    exact ⟨OnePoint.coe_ne_infty v, ⟨hq.1, (tangentSpace_shift M.manifold.2.2.2 hq.1).le hq.2⟩, rfl⟩

/-- The translates of a continuous family of structured manifolds by a continuous family of vectors
form a continuous family when, near each parameter at which the vector is `∞`, the translates
leave every compact set. -/
theorem continuous_translate {P : Type*} [TopologicalSpace P] {v : P → OnePoint V}
    {m : P → ManifoldSpace F E d V} (hv : Continuous v) (hm : Continuous m)
    (h : ∀ p, v p = .infty → ∀ K : Set V, IsCompact K →
      ∀ᶠ q in 𝓝 p, Disjoint (translate (v q) (m q)).manifold.1 K) :
    Continuous fun p => translate (v p) (m p) := by
  obtain ⟨hm1, hm2⟩ := continuous_iff.1 hm
  have hw : ∀ p, v p ≠ .infty → ContinuousAt (fun q => finitePart (v q)) p := fun p hp =>
    (continuousAt_finitePart hp).comp hv.continuousAt
  refine continuous_iff.2 ⟨continuous_iff_continuousAt.2 fun p => ?_, ?_⟩
  · by_cases hp : v p = .infty
    · refine tendsto_of_forall_disjoint (M := (translate (v p) (m p)).manifold) ?_ (h p hp)
      rw [hp]
      rfl
    · have hev : ∀ᶠ q in 𝓝 p, v q ≠ .infty := hv.continuousAt.eventually_ne hp
      have hc := (continuous_shift (V := V) (d := d)).continuousAt.comp
        ((hw p hp).prodMk hm1.continuousAt)
      exact hc.congr (hev.mono fun q hq => (forget_translate hq (m q)).symm)
  · have hq := fun q : {q : P × (V × V) // q.2 ∈ tangentVectors
      (translate (v q.1) (m q.1)).manifold.1} => mem_tangentVectors_of_translate q.2
    have hφ : Continuous fun q : {q : P × (V × V) // q.2 ∈ tangentVectors
        (translate (v q.1) (m q.1)).manifold.1} =>
          (⟨(q.1.1, (q.1.2.1 - finitePart (v q.1.1), q.1.2.2)), (hq q).2.choose⟩ :
            {q : P × (V × V) // q.2 ∈ tangentVectors (m q.1).manifold.1}) := by
      refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun q => ?_) _
      have h1 := (continuous_fst.comp continuous_subtype_val).continuousAt (x := q)
      have h2 := (continuous_snd.comp continuous_subtype_val).continuousAt (x := q)
      exact h1.prodMk ((h2.fst.sub (ContinuousAt.comp (hw _ (hq q).1) h1)).prodMk h2.snd)
    exact (hm2.comp hφ).congr fun q => (hq q).2.choose_spec.symm

omit [FiniteDimensional ℝ V] in
/-- A structured manifold without points is the empty manifold. -/
theorem eq_empty {M : ManifoldSpace F E d V} (h : M.manifold.1 = ∅) : M = empty :=
  ext h fun _ _ hq => hq.1.elim

end ManifoldSpace

/-- The interval `[0, 1]` as the line with its ends at infinity: the point `sigmoid c` of `(0, 1)`
stands for the number `c`, and the points `0` and `1` for `∞`. -/
def loopCoordinate : C(I, OnePoint ℝ) :=
  ⟨collapse unitInterval.sigmoid, continuous_collapse
    ⟨isEmbedding_sigmoid, by rw [unitInterval.range_sigmoid]; exact isOpen_Ioo⟩⟩

/-- The logistic function is inverse to the coordinate. -/
theorem loopCoordinate_sigmoid (c : ℝ) : loopCoordinate (unitInterval.sigmoid c) = c :=
  collapse_apply unitInterval.sigmoid_strictMono.injective c

/-- The beginning of the interval is at infinity. -/
theorem loopCoordinate_zero : loopCoordinate 0 = .infty :=
  collapse_of_notMem (by simp [unitInterval.range_sigmoid])

/-- The end of the interval is at infinity. -/
theorem loopCoordinate_one : loopCoordinate 1 = .infty :=
  collapse_of_notMem (by simp [unitInterval.range_sigmoid])

/-- A point of the line as a vector of `ℝ^(N+1)` along the last axis. -/
def lastAxis (N : ℕ) : OnePoint ℝ → OnePoint (EuclideanSpace ℝ (Fin (N + 1))) :=
  OnePoint.map (EuclideanSpace.single (Fin.last N))

/-- Only the point at infinity goes to infinity. -/
theorem eq_infty_of_lastAxis {N : ℕ} {a : OnePoint ℝ} (h : lastAxis N a = .infty) : a = .infty := by
  cases a with
  | infty => rfl
  | coe c => exact (OnePoint.coe_ne_infty _ h).elim

/-- The last axis is a closed subset, so that the map extends continuously to infinity. -/
theorem continuous_lastAxis (N : ℕ) : Continuous (lastAxis N) := by
  have h : Isometry (EuclideanSpace.single (𝕜 := ℝ) (Fin.last N)) :=
    Isometry.of_dist_eq fun a b => PiLp.dist_single_same 2 (fun _ => ℝ) _ a b
  refine OnePoint.continuous_map h.continuous ?_
  rw [coclosedCompact_eq_cocompact, coclosedCompact_eq_cocompact]
  exact h.isClosedEmbedding.tendsto_cocompact

/-- The manifolds `M × {c}` leave each compact set, uniformly in `M`, as `c` goes to infinity. -/
theorem eventually_disjoint_translate_stabilise (F : Type) (E : X → Type) [∀ x, AddCommMonoid (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] (d : ℕ) {N : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin (N + 1)))} (hK : IsCompact K) :
    ∀ᶠ a in 𝓝 (.infty : OnePoint ℝ), ∀ M : ManifoldSpace F E d (EuclideanSpace ℝ (Fin N)),
      Disjoint ((stabilise F E d N M).translate (lastAxis N a)).manifold.1 K := by
  have hC : IsCompact ((fun y : EuclideanSpace ℝ (Fin (N + 1)) => y (Fin.last N)) '' K) :=
    hK.image (EuclideanSpace.proj (Fin.last N)).continuous
  filter_upwards [(OnePoint.isOpen_compl_image_coe.2 ⟨hC.isClosed, hC⟩).mem_nhds
    (mem_compl OnePoint.infty_notMem_image_coe)] with a ha M
  refine Set.disjoint_left.2 fun y hy hyK => ?_
  cases a with
  | infty => exact hy
  | coe c =>
    obtain ⟨x, -, hx⟩ := hy
    have h : addLast N x (Fin.last N) = y (Fin.last N) - c := by
      rw [hx]
      simp
    rw [addLast_last, eq_comm, sub_eq_zero] at h
    exact ha ⟨c, ⟨y, hyK, h⟩, rfl⟩

variable (F E d)

/-- The map `[0, 1] × Ψ_E(ℝ^N) → Ψ_E(ℝ^(N+1))` that sends `(sigmoid c, M)` to `M × {c}`, and
`(0, M)` and `(1, M)` to the empty manifold. -/
def suspendManifold (N : ℕ) : C(I × ManifoldSpace F E d (EuclideanSpace ℝ (Fin N)),
    ManifoldSpace F E d (EuclideanSpace ℝ (Fin (N + 1)))) :=
  ⟨fun p => (stabilise F E d N p.2).translate (lastAxis N (loopCoordinate p.1)),
    ManifoldSpace.continuous_translate
      ((continuous_lastAxis N).comp (loopCoordinate.continuous.comp continuous_fst))
      ((stabilise F E d N).continuous.comp continuous_snd) fun p hp K hK => by
        have h := eventually_disjoint_translate_stabilise F E d hK
        rw [← eq_infty_of_lastAxis hp] at h
        exact ((loopCoordinate.continuous.comp continuous_fst).continuousAt.eventually h).mono
          fun q hq => hq q.2⟩

/-- The **spectrum of the spaces of closed manifolds** with an `E`-structure. Its `N`-th space is
`Ψ_E(ℝ^N)`, whose manifolds have no boundary and are closed as subsets, compact or not, with the
empty manifold as base point. The structure map `S¹ ∧ Ψ_E(ℝ^N) → Ψ_E(ℝ^(N+1))` scans along the new,
last axis: it sends a number `c` and a manifold `M` to `M × {c}`, with the structure of `M`, and `∞`
and `M` to the empty manifold.

See more: S. Galatius and O. Randal-Williams, Monoids of moduli spaces of manifolds, the scanning maps
See more: S. Galatius, Stable homology of automorphism groups of free groups, the spectrum of graphs
See more: schommer-pries-invertible-tft p.29
Convention: the scanning maps of the first source, here of all closed manifolds, are the structure maps of a spectrum, as in the second source for graphs; the loop coordinate t in (0, 1) stands for the c with sigmoid c = t, and the manifold moves up the new axis as t grows, in the third source down. -/
def manifoldSpectrum : SequentialSpectrum.{0} where
  space N := ManifoldSpace F E d (EuclideanSpace ℝ (Fin N))
  base _ := .empty
  structMap := suspendManifold F E d
  structMap_zero N M := by
    change ManifoldSpace.translate (lastAxis N (loopCoordinate 0)) _ = _
    rw [loopCoordinate_zero]
    rfl
  structMap_one N M := by
    change ManifoldSpace.translate (lastAxis N (loopCoordinate 1)) _ = _
    rw [loopCoordinate_one]
    rfl
  structMap_base N t := by
    refine ManifoldSpace.eq_empty ?_
    change (ManifoldSpace.translate (lastAxis N (loopCoordinate t))
      (stabilise F E d N .empty)).manifold.1 = ∅
    cases loopCoordinate t with
    | infty => rfl
    | coe c => exact eq_empty_of_forall_notMem fun x ⟨_, hx, _⟩ => hx

end Published5
