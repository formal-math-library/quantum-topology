import Canon.Skein.Algebra.Filtration
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Order.CompletePartialOrder
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Data.Int.Star
import Canon.Models.Given_fb98a9a5

open Set unitInterval CurveDiagram Kauffman
open scoped ContDiff
open scoped Manifold

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

namespace SkeinFiltration.Sanity

/-- Every loop in `ℂ` is nullhomotopic. -/
theorem nullhomotopic_plane (γ : C(Circle, ℂ)) : γ.Nullhomotopic := by
  have : ContractibleSpace (univ : Set ℂ) := convex_univ.contractibleSpace univ_nonempty
  have : ContractibleSpace ℂ := (Homeomorph.Set.univ ℂ).symm.contractibleSpace
  simpa using (id_nullhomotopic ℂ).comp_left γ

/-- The empty pants decomposition of the plane: no curves (`ι = Empty`), maximal because every
loop in `ℂ` is nullhomotopic. -/
def planePantsDecomposition : PantsDecomposition 𝓘(ℝ, ℂ) ℂ where
  ι := Empty
  toFun := Empty.elim
  injective := fun p _ _ ↦ p.1.elim
  mem_interior := fun k ↦ k.elim
  not_nullhomotopic := fun k ↦ k.elim
  not_boundaryParallel := fun k ↦ k.elim
  not_peripheral := fun k ↦ k.elim
  not_isotopic := fun k ↦ k.elim
  maximal := fun L hL _ _ ↦ by
    have : IsEmpty L.ι := ⟨fun k ↦ (hL k).1 (nullhomotopic_plane _)⟩
    simp

/-- The plane has a pants decomposition: the empty family (it is maximal, no loop being
essential). -/
theorem exists_pantsDecomposition_plane :
    ∃ P : PantsDecomposition 𝓘(ℝ, ℂ) ℂ, IsEmpty P.ι :=
  ⟨planePantsDecomposition, ⟨fun k ↦ Empty.elim k⟩⟩

/-- Every pants decomposition of the plane is empty. -/
theorem isEmpty_of_pantsDecomposition_plane (P : PantsDecomposition 𝓘(ℝ, ℂ) ℂ) : IsEmpty P.ι :=
  ⟨fun k ↦ P.not_nullhomotopic k (nullhomotopic_plane _)⟩

/-- The punctured plane `ℂ ∖ {0}`, an open annulus. -/
abbrev puncturedPlane : TopologicalSpace.Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The radial collar `(w, t) ↦ w / (1 - t)` of the unit circle in `ℂ ∖ {0}`. -/
noncomputable def collar : C(Circle × Ico (0 : ℝ) 1, puncturedPlane) where
  toFun p := ⟨(p.1 : ℂ) / ((1 - p.2 : ℝ) : ℂ), mem_compl_singleton_iff.2 <|
    div_ne_zero (Circle.coe_ne_zero _) (Complex.ofReal_ne_zero.2 (sub_pos.2 p.2.2.2).ne')⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun p ↦ ?_) _
    exact Complex.ofReal_ne_zero.2 (sub_pos.2 p.2.2.2).ne'

/-- The collar is a closed embedding: `x ↦ (x / ‖x‖, max 0 (1 - 1 / ‖x‖))` is a continuous left
inverse. -/
theorem isClosedEmbedding_collar : Topology.IsClosedEmbedding collar := by
  have hx : ∀ x : puncturedPlane, 0 < ‖(x : ℂ)‖ := fun x ↦ norm_pos_iff.2 x.2
  let g : puncturedPlane → Circle × Ico (0 : ℝ) 1 := fun x ↦
    (⟨(x : ℂ) / ‖(x : ℂ)‖, mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (hx x).ne'])⟩,
      ⟨max 0 (1 - 1 / ‖(x : ℂ)‖), le_max_left _ _,
        max_lt one_pos (sub_lt_self _ (one_div_pos.2 (hx x)))⟩)
  have hg : Continuous g := by
    have hn : Continuous fun x : puncturedPlane ↦ ‖(x : ℂ)‖ := by fun_prop
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact Continuous.div (by fun_prop) (Complex.continuous_ofReal.comp hn)
        fun x ↦ Complex.ofReal_ne_zero.2 (hx x).ne'
    · exact continuous_const.max (continuous_const.sub
        (continuous_const.div hn fun x ↦ (hx x).ne'))
  refine Function.LeftInverse.isClosedEmbedding (f := g) (fun p ↦ ?_) hg collar.continuous
  have h1 : 0 < 1 - (p.2 : ℝ) := sub_pos.2 p.2.2.2
  have h1' : ((1 - p.2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1.ne'
  have hn : ‖((collar p : ℂ))‖ = 1 / (1 - p.2) := by
    rw [show (collar p : ℂ) = (p.1 : ℂ) / ((1 - p.2 : ℝ) : ℂ) from rfl, norm_div,
      Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg h1.le]
  ext
  · simp only [g, hn]
    rw [show (collar p : ℂ) = (p.1 : ℂ) / ((1 - p.2 : ℝ) : ℂ) from rfl, Complex.ofReal_div,
      Complex.ofReal_one, div_div, mul_one_div_cancel h1', div_one]
  · simp [g, hn, p.2.2.1]

/-- No pants decomposition of `ℂ ∖ {0}` has a curve tracing the unit circle: the radial collar
`(w, t) ↦ w / (1 - t)` is a closed embedding of `S¹ × [0, 1)` ending on it, so the unit circle
bounds a once-punctured disc. -/
theorem range_ne_unitCircle_of_pantsDecomposition_puncturedPlane
    (P : PantsDecomposition 𝓘(ℝ, ℂ) puncturedPlane) (k : P.ι) :
    range (P.toFun k) ≠ {x : puncturedPlane | ‖(x : ℂ)‖ = 1} := by
  intro hk
  have hf : ∀ θ, ‖(P.toFun k θ : ℂ)‖ = 1 := fun θ ↦ hk.subset (mem_range_self θ)
  let f' : C(Circle, Circle) :=
    ⟨fun θ ↦ ⟨P.toFun k θ, mem_sphere_zero_iff_norm.2 (hf θ)⟩,
      Continuous.subtype_mk (by fun_prop) _⟩
  have hinj : Function.Injective f' := fun θ θ' h ↦ by
    have := P.injective (a₁ := (k, θ)) (a₂ := (k, θ')) (Subtype.ext
      (congrArg (fun z : Circle ↦ (z : ℂ)) h))
    exact congrArg Prod.snd this
  have hsurj : Function.Surjective f' := fun w ↦ by
    obtain ⟨θ, hθ⟩ := hk.symm.subset
      (show ‖((⟨w, mem_compl_singleton_iff.2 (Circle.coe_ne_zero w)⟩ : puncturedPlane) : ℂ)‖ = 1
        from Circle.norm_coe w)
    exact ⟨θ, Circle.ext (show (P.toFun k θ : ℂ) = w from congrArg Subtype.val hθ)⟩
  let e := (f'.continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨hinj, hsurj⟩)).prodCongr (Homeomorph.refl (Ico (0 : ℝ) 1))
  refine P.not_peripheral k ⟨collar.comp ⟨e, e.continuous⟩,
    isClosedEmbedding_collar.comp e.isClosedEmbedding, fun θ ↦ Subtype.ext ?_⟩
  simp [collar, e]
  rfl

/-- A point `c + r u`, `‖u‖ = 1`, lies in the model pants when the three distances allow. -/
theorem mem_pants_of (c u : ℂ) (r : ℝ) (hr : 0 ≤ r) (hu : ‖u‖ = 1) (h0 : ‖c‖ + r ≤ 4)
    (h1 : 1 ≤ ‖c + 2‖ - r ∨ 1 ≤ r - ‖c + 2‖) (h2 : 1 ≤ ‖c - 2‖ - r ∨ 1 ≤ r - ‖c - 2‖) :
    c + r * u ∈ DehnThurston.pants := by
  have hru : ‖(r : ℂ) * u‖ = r := by
    rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]
  have key : ∀ d : ℂ, ‖d‖ - r ≤ ‖d + r * u‖ ∧ r - ‖d‖ ≤ ‖d + r * u‖ := fun d ↦ by
    have a1 := norm_sub_norm_le d (-(r * u))
    have a2 := norm_sub_norm_le ((r : ℂ) * u) (-d)
    rw [norm_neg, sub_neg_eq_add, hru] at a1 a2
    rw [add_comm] at a2
    exact ⟨a1, a2⟩
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    linarith [norm_add_le c (r * u)]
  · rintro (h | h) <;> rw [Metric.mem_ball, dist_eq_norm] at h
    · rw [show c + r * u - -2 = (c + 2) + r * u by ring] at h
      rcases h1 with h1 | h1 <;> linarith [key (c + 2)]
    · rw [show c + r * u - 2 = (c - 2) + r * u by ring] at h
      rcases h2 with h2 | h2 <;> linarith [key (c - 2)]

/-- The boundary circle `∂_k P` lies in the model pants. -/
theorem pantsCircle_mem_pants (k : Fin 3) (θ : ℝ) :
    DehnThurston.pantsCircle k (![4, 1, 1] k) θ ∈ DehnThurston.pants := by
  unfold DehnThurston.pantsCircle
  refine mem_pants_of _ _ _ ?_ (Complex.norm_exp_ofReal_mul_I _) ?_ ?_ ?_ <;>
    fin_cases k <;> norm_num

/-- The foot of `Y` on `∂_k P` lies on `Y`. -/
theorem pantsCircle_zero_mem_pantsY (k : Fin 3) :
    DehnThurston.pantsCircle k (![4, 1, 1] k) 0 ∈ DehnThurston.pantsY :=
  ⟨pantsCircle_mem_pants k 0, mem_iUnion.2 ⟨k, right_mem_segment ℝ _ _⟩⟩

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {B : Finset F} (P : ParametrizedPantsDecomposition 𝓝 F B)

open ParametrizedPantsDecomposition

/-- For a boundary annulus (`i < d`) of a surface with pants, `A_i ∩ ∂F = γ_{i,-}`. -/
theorem annularNbhd_inter_boundary [Nonempty P.Pants] {i : Fin (P.d + P.s)}
    (hi : (i : ℕ) < P.d) :
    P.annularNbhd i ∩ 𝓝.boundary F = range (P.boundaryCurve i false) := by
  rw [annularNbhd, P.inter_boundary i]
  ext x
  simp [boundaryCurve, hi, not_isEmpty_of_nonempty]

/-- On a surface with pants, every side `γ_{i,+}` is off `∂F`. -/
theorem boundaryCurve_true_notMem_boundary [Nonempty P.Pants] {i : Fin (P.d + P.s)}
    (z : Circle) : P.boundaryCurve i true z ∉ 𝓝.boundary F := by
  intro h
  have hmem : P.boundaryCurve i true z ∈ P.annulus i '' univ ×ˢ Icc (-1) 1 ∩ 𝓝.boundary F :=
    ⟨⟨(z, 1), ⟨mem_univ _, by norm_num⟩, by simp [boundaryCurve]⟩, h⟩
  rw [P.inter_boundary i] at hmem
  obtain ⟨⟨w, v⟩, ⟨-, hv⟩, hwz⟩ := hmem
  obtain rfl : v = -1 := hv.elim (fun h ↦ h.1) fun h ↦ (not_isEmpty_of_nonempty _ h.2).elim
  have := @(P.isEmbedding_annulus i).injective ⟨(w, -1), ⟨mem_univ _, by norm_num⟩⟩
    ⟨(z, 1), ⟨mem_univ _, by norm_num⟩⟩ (by simpa [boundaryCurve] using hwz)
  have h2 := congrArg (fun x ↦ (x.1.2 : ℝ)) this
  norm_num at h2

/-- On a marked boundary curve, the `∂F`-end `γ_{i,-}(1)` of the base interval is in it and in
`B`. -/
theorem boundaryCurve_one_mem_baseInterval_inter (i : Fin (P.d + P.s))
    (hB : (range (P.boundaryCurve i false) ∩ (B : Set F)).Nonempty) :
    P.boundaryCurve i false 1 ∈ P.baseInterval i ∩ B := by
  refine ⟨⟨(1, -1), ⟨rfl, by norm_num⟩, by simp [boundaryCurve]⟩, ?_⟩
  obtain ⟨x, ⟨z, rfl⟩, hx⟩ := hB
  simpa [boundaryCurve] using
    P.base_mem i (-1) (Or.inl rfl) ⟨_, ⟨(z, -1), ⟨mem_univ _, rfl⟩, by simp [boundaryCurve]⟩, hx⟩

/-- The pants piece `P_p` contains each of its legs `γ_{leg p k}`. -/
theorem boundaryCurve_leg_mem_pantsPiece (p : P.Pants) (k : Fin 3) (θ : ℝ) :
    P.boundaryCurve (P.leg p k).1 (P.leg p k).2 (Circle.exp θ) ∈ P.pantsPiece p := by
  refine ⟨DehnThurston.pantsCircle k (![4, 1, 1] k)
    (if (k = 0 ↔ (P.leg p k).2 = true) then θ else -θ), pantsCircle_mem_pants _ _, ?_⟩
  rw [P.chart_boundary, boundaryCurve]
  by_cases hc : (k = 0 ↔ (P.leg p k).2 = true)
  · rw [if_pos hc, if_pos hc]
  · rw [if_neg hc, if_neg hc, neg_neg]

/-- The spine of `P_p` passes through the basepoint `γ_{leg p k}(1)` of each leg. -/
theorem boundaryCurve_leg_one_mem_spine (p : P.Pants) (k : Fin 3) :
    P.boundaryCurve (P.leg p k).1 (P.leg p k).2 1 ∈ P.spine p :=
  ⟨_, pantsCircle_zero_mem_pantsY k, by rw [P.chart_boundary]; simp [boundaryCurve]⟩

/-- `T(0, 1)` is the core circle `S¹ × {0}`. -/
theorem annulusDiagram_zero_one : DehnThurston.annulusDiagram 0 1 = univ ×ˢ {0} := by
  rw [DehnThurston.annulusDiagram, if_pos rfl]
  ext ⟨z, h⟩
  simp only [mem_iUnion, mem_prod, mem_univ, true_and, mem_singleton_iff]
  constructor
  · rintro ⟨k, rfl⟩
    have hk : (k : ℕ) = 0 := by have := k.2; simp at this; omega
    norm_num [hk]
  · rintro rfl
    exact ⟨⟨0, by decide⟩, by norm_num⟩

/-- Agreement of `DehnThurston.annulusDiagram` with the source's `T(n, t)` on its defining
property, the intersection number `|t|` with the base interval `{*} × [-1, 1]`, `* = 1`: the one
arc of `T(1, 0)` misses it, and the one arc of `T(1, 1)` meets it exactly once, at height `0`.
Catalogue: qt-def-dehn-twist-coordinates-in-an-annulus. -/
theorem annulusDiagram_inter_baseInterval_one :
    DehnThurston.annulusDiagram 1 0 ∩ {1} ×ˢ Icc (-1) 1 = ∅ ∧
      DehnThurston.annulusDiagram 1 1 ∩ {1} ×ˢ Icc (-1) 1 = {((1 : Circle), (0 : ℝ))} := by
  have key : ∀ (t : ℤ) (x : ℝ), x ∈ Icc (-1 : ℝ) 1 →
      (Circle.exp (2 * Real.pi * (((0 : ℕ) : ℝ) + 1 / 2 + (t : ℝ) * (x + 1) / 2) / ((1 : ℕ) : ℝ))
        = 1 ↔ ∃ m : ℤ, 1 / 2 + (t : ℝ) * (x + 1) / 2 = m) := fun t x _ ↦ by
    rw [Circle.exp_eq_one]
    refine exists_congr fun m ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · refine mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) ?_
      push_cast at h ⊢
      linarith
    · push_cast; rw [← h]; ring
  refine ⟨?_, ?_⟩
  · ext ⟨z, h⟩
    simp only [mem_inter_iff, mem_prod, mem_singleton_iff, mem_empty_iff_false, iff_false,
      not_and]
    intro hm hz hh
    subst hz
    rw [DehnThurston.annulusDiagram, if_neg one_ne_zero] at hm
    obtain ⟨k, x, hx, hxe⟩ := mem_iUnion.1 hm
    obtain rfl := Subsingleton.elim k 0
    obtain ⟨m, hm⟩ := (key 0 x hx).1 (congrArg Prod.fst hxe)
    push_cast at hm
    have h1 : (0 : ℝ) < m := by linarith
    have h2 : (m : ℝ) < 1 := by linarith
    have : (0 : ℤ) < m := by exact_mod_cast h1
    have : m < 1 := by exact_mod_cast h2
    omega
  · ext ⟨z, h⟩
    simp only [mem_inter_iff, mem_prod, mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hm, rfl, hh⟩
      rw [DehnThurston.annulusDiagram, if_neg one_ne_zero] at hm
      obtain ⟨k, x, hx, hxe⟩ := mem_iUnion.1 hm
      obtain rfl := Subsingleton.elim k 0
      obtain ⟨m, hm⟩ := (key 1 x hx).1 (congrArg Prod.fst hxe)
      have hxh : x = h := congrArg Prod.snd hxe
      subst hxh
      push_cast at hm
      have h1 : (0 : ℝ) < m := by linarith [hx.1]
      have h2 : (m : ℝ) < 2 := by linarith [hx.2]
      have : (0 : ℤ) < m := by exact_mod_cast h1
      have : m < 2 := by exact_mod_cast h2
      have hm1 : m = 1 := by omega
      subst hm1
      push_cast at hm
      exact ⟨rfl, by linarith⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨?_, rfl, by norm_num⟩
      rw [DehnThurston.annulusDiagram, if_neg one_ne_zero]
      refine mem_iUnion.2 ⟨0, 0, ⟨by norm_num, by norm_num⟩, Prod.ext ?_ rfl⟩
      exact (key 1 0 ⟨by norm_num, by norm_num⟩).2 ⟨1, by norm_num⟩

/-- Every pants arc contains its first collar end, so it is nonempty. -/
theorem pantsArc_nonempty (n : Fin 3 → ℕ) (k₁ : Fin 3) (m₁ : ℕ) (l : List ℂ) (k₂ : Fin 3)
    (m₂ : ℕ) : (DehnThurston.pantsArc n k₁ m₁ l k₂ m₂).Nonempty :=
  ⟨_, Or.inl (Or.inl (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)))⟩

/-- A union of pants arcs over a nonempty index `Fin N` is nonempty. -/
theorem iUnion_pantsArc_nonempty {N : ℕ} (hN : 0 < N) (n : Fin 3 → ℕ) (k₁ : Fin 3)
    (m₁ : Fin N → ℕ) (l : Fin N → List ℂ) (k₂ : Fin 3) (m₂ : Fin N → ℕ) :
    (⋃ j : Fin N, DehnThurston.pantsArc n k₁ (m₁ j) (l j) k₂ (m₂ j)).Nonempty :=
  (pantsArc_nonempty n k₁ (m₁ ⟨0, hN⟩) (l ⟨0, hN⟩) k₂ (m₂ ⟨0, hN⟩)).mono
    (subset_iUnion_of_subset ⟨0, hN⟩ subset_rfl)

/-- Agreement of `DehnThurston.pantsDiagram` with the source's `T(n₀, n₁, n₂)`: the canonical
diagram is defined (a nonempty diagram) exactly for the triples the source admits, `n₀ + n₁ + n₂`
even, other than `T(0, 0, 0) = ∅`; in each of the cases (a) (triangle inequalities) and (b) it
carries at least one arc.
Catalogue: qt-def-dehn-thurston-canonical-arcs-in-a-pair-of-pants. -/
theorem pantsDiagram_nonempty_iff (n : Fin 3 → ℕ) :
    (DehnThurston.pantsDiagram n).Nonempty ↔ Even (n 0 + n 1 + n 2) ∧ n ≠ 0 := by
  constructor
  · intro h
    refine ⟨Nat.not_odd_iff_even.1 fun ho ↦ ?_, fun h0 ↦ ?_⟩
    · rw [DehnThurston.pantsDiagram, if_pos ho] at h
      exact h.ne_empty rfl
    · subst h0
      refine h.ne_empty ?_
      simp only [DehnThurston.pantsDiagram, Pi.zero_apply, add_zero, Nat.not_odd_zero,
        ↓reduceIte, Std.le_refl, and_self, Nat.add_zero, Nat.sub_zero, Nat.reduceDiv, Fin.isValue,
        tsub_self, Nat.zero_div, zero_tsub, CharP.cast_eq_zero, zero_add, div_one,
        iUnion_of_empty, neg_add_rev, union_self]
  · rintro ⟨⟨r, hr⟩, hn⟩
    have hn' : n 0 ≠ 0 ∨ n 1 ≠ 0 ∨ n 2 ≠ 0 := by
      by_contra hc
      simp only [ne_eq, not_or, not_not] at hc
      exact hn (funext fun k ↦ by fin_cases k <;> simp [hc.1, hc.2.1, hc.2.2])
    unfold DehnThurston.pantsDiagram
    split_ifs with ho ha hb hc
    · exact absurd ho (Nat.not_odd_iff_even.2 ⟨r, hr⟩)
    · by_cases h2 : 0 < (n 0 + n 1 - n 2) / 2
      · exact (iUnion_pantsArc_nonempty h2 _ _ _ _ _ _).mono
          (subset_union_left.trans subset_union_left)
      by_cases h0 : 0 < (n 1 + n 2 - n 0) / 2
      · exact (iUnion_pantsArc_nonempty h0 _ _ _ _ _ _).mono
          (subset_union_right.trans subset_union_left)
      · exact (iUnion_pantsArc_nonempty (by omega) _ _ _ _ _ _).mono subset_union_right
    · exact (iUnion_pantsArc_nonempty (by omega) _ _ _ _ _ _).mono
        (subset_union_left.trans subset_union_left)
    · exact (iUnion_pantsArc_nonempty (by omega) _ _ _ _ _ _).mono
        (subset_union_left.trans subset_union_left)
    · exact (iUnion_pantsArc_nonempty (by omega) _ _ _ _ _ _).mono
        (subset_union_left.trans subset_union_left)

end SkeinFiltration.Sanity

namespace Given_fb98a9a5

namespace GivenExample

open scoped Manifold in
def target : Prop :=
  ∃ P : PantsDecomposition ((𝓡 1).prod (𝓡 1)) Pinned.puncturedTorus,
    Nat.card P.ι = 1 ∧
      ∀ k, Set.range (fun θ : Circle => ((P.toFun k θ : Pinned.puncturedTorus) : Circle × Circle)) =
        Set.univ ×ˢ {(1 : Circle)}

end GivenExample

namespace JS

open Complex Metric Set Filter Topology
open scoped Manifold

/-- the pants decomposition -/
noncomputable def thePants : PantsDecomposition ((𝓡 1).prod (𝓡 1)) Pinned.puncturedTorus :=
  { toSurfaceLink := theLink
    not_nullhomotopic := fun _ => γ0_not_nullhomotopic
    not_boundaryParallel := theLink_nbp
    not_peripheral := fun _ => γ0_not_peripheral
    not_isotopic := theLink_ni
    maximal := theLink_max }

end JS

theorem GivenExample.solution : GivenExample.target := by
  refine ⟨JS.thePants, ?_, ?_⟩
  · show Nat.card Unit = 1
    simp
  · intro k
    ext ⟨a, b⟩
    constructor
    · rintro ⟨θ, hθ⟩
      have h : (θ, (1 : Circle)) = (a, b) := hθ
      rw [← h]
      exact ⟨Set.mem_univ _, rfl⟩
    · rintro ⟨-, hb⟩
      have hb' : b = 1 := hb
      exact ⟨a, by rw [hb']; rfl⟩

end Given_fb98a9a5
