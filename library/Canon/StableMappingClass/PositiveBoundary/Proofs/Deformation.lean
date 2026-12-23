import Canon.StableMappingClass.PositiveBoundary.Proofs.RoundDiscs
import Canon.StableMappingClass.PositiveBoundary.Proofs.WindowStages

/-!
# The positive boundary subcategory has the classifying space of the cobordism category

A family of long manifolds with windows over a compact space of parameters, in a space with two
spare directions, is deformed by surgery on round discs at generic centres to a family with
positive windows, staying positive where it was: the weights grow from zero to those of the discs
while the windows shrink to small intervals around the chosen levels.  So positive windows give
the colimit of all windows, and the inclusion of the positive boundary subcategory into the
cobordism category is a weak equivalence on classifying spaces.

## Main results

* `StableMappingClass.PositiveBoundary.exists_deformation`
* `StableMappingClass.PositiveBoundary.isWeakEquivalence_positiveClassifyingMap`: Theorem 6.1 of
  Galatius, Madsen, Tillmann and Weiss.
-/

open CategoryTheory Set Filter Canon.Bordism HigherBord CobordismProgram
  CobordismProgram.Submanifolds CobordismProgram.CutsResolution CobordismProgram.Smoothing
  CobordismProgram.Stages
open Canon (TopologicalSimplex)
open scoped Topology unitInterval

noncomputable section

namespace StableMappingClass.PositiveBoundary

section Deformation

variable {r d : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))} {P : Type} [TopologicalSpace P]

/-- Discs with weights multiplied by a function with values in the unit interval. -/
def DiscFamily.scale {v : P → Member D} {ι : Type} (K : DiscFamily v ι) (c : P → ℝ)
    (hc : Continuous c) (hc' : ∀ s, c s ∈ Icc (0 : ℝ) 1) : DiscFamily v ι where
  __ := K
  weight x s := c s * K.weight x s
  continuous_weight x := hc.mul (K.continuous_weight x)
  weight_mem x s := ⟨mul_nonneg (hc' s).1 (K.weight_mem x s).1,
    mul_le_one₀ (hc' s).2 (K.weight_mem x s).1 (K.weight_mem x s).2⟩
  weight_eq_zero x s hs := by rw [K.weight_eq_zero x s hs, mul_zero]

/-- Each window has a regular level. -/
theorem exists_regularLevel_window {v : P → Set ℝ × Member D}
    (hv : (windowedClass D d).IsMember v) (s : P) :
    ∃ b, (s, b) ∈ {x : P × ℝ | x.2 ∈ (v x.1).1} ∩
      {x : P × ℝ | HasRegularLevel x.2 (v x.1).2} := by
  obtain ⟨b, hb⟩ := hv.2 s
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 (hv.1.2.preimage (Continuous.prodMk_right s)) b hb
  obtain ⟨a, ha, hreg⟩ := exists_isRegularHeight_mem (τ := height r)
    (isProperFamily_of_confined hv.1.1).isSubmanifold s (show b < b + ε by linarith)
  refine ⟨a, hsub ?_, (hasRegularLevel_iff (fun s => (v s).2) s a).2 hreg⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [ha.1, ha.2]

/-- The windows which shrink after half time to intervals around levels allowed on closed sets. -/
def shrunkWindow (v : P → Set ℝ × Member D) {κ : Type*} (w : κ → ℝ) (K : κ → Set P) (δ : ℝ)
    (z : P × I) : Set ℝ :=
  {b | (b ∈ (v z.1).1 ∧ (z.2 : ℝ) < 1 / 2) ∨
    ∃ k, z.1 ∈ interior (K k) ∧ b ∈ Ioo (w k - δ) (w k + δ)}

/-- The shrunk windows vary openly. -/
theorem isOpen_shrunkWindow {v : P → Set ℝ × Member D}
    (hv : IsOpen {x : P × ℝ | x.2 ∈ (v x.1).1}) {κ : Type*} (w : κ → ℝ) (K : κ → Set P) (δ : ℝ) :
    IsOpen {x : (P × I) × ℝ | x.2 ∈ shrunkWindow v w K δ x.1} := by
  refine ((hv.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).inter
    (isOpen_lt ((continuous_subtype_val.comp continuous_snd).comp continuous_fst)
      continuous_const)).union ?_
  refine (congrArg IsOpen ?_).mpr (isOpen_iUnion fun k =>
    (isOpen_interior (s := K k)).preimage (continuous_fst.comp continuous_fst) |>.inter
      ((isOpen_Ioo (a := w k - δ) (b := w k + δ)).preimage continuous_snd))
  ext x
  simp only [mem_iUnion]
  exact Iff.rfl

variable [CompactSpace P] [T2Space P]

/-- **Deforming to positive windows.**  A family with windows whose members lie in the fixed space
of a projection with two spare directions deforms to one with positive windows, staying positive
where it was. -/
theorem exists_deformation (hd : 2 ≤ d) (X : SpareAxes r) {v : P → Set ℝ × Member D}
    (hv : (windowedClass D d).IsMember v)
    (hfix : ∀ s, ∀ e ∈ carrier (v s).2, X.proj e = e) {B : Set P}
    (hB : ∀ s ∈ B, IsPositiveWindow (v s)) :
    ∃ W : P × I → Set ℝ × Member D, (windowedClass D d).IsMember W ∧
      (∀ s, W (s, 0) = v s) ∧ (∀ s, IsPositiveWindow (W (s, 1))) ∧
        ∀ z : P × I, z.1 ∈ B → IsPositiveWindow (W z) := by
  classical
  have hμ : (confinedClass D d 1).IsMember fun s => (v s).2 := hv.1.1
  have hS := isProperFamily_of_confined hμ
  -- levels, anchors, centres and discs
  obtain ⟨κ, _, w, K, ε, hε, hK, hKcov, hKG⟩ :=
    exists_levels (hv.1.2.inter (isOpen_setOf_hasRegularLevel hμ))
      (exists_regularLevel_window hv)
  have hreg : ∀ k, ∀ s ∈ K k, IsRegularHeight (familyGraph fun s => (v s).2) (height r) s (w k) :=
    fun k s hs => (hasRegularLevel_iff (fun s => (v s).2) s (w k)).1
      (hKG k s hs (w k) ⟨by linarith, by linarith⟩).2
  obtain ⟨α, _, lev, C, V, ε', hε', hC, hV, hconn, hpt, hcover⟩ := hS.exists_anchors w K hK hreg
  obtain ⟨ι, _, Z, hZ, hcentre⟩ :=
    hS.exists_centres (one_le_two.trans hd) hK hreg hC hV hpt
  obtain ⟨G, η, H, hη, hH, hround, hbeside, hfull⟩ := exists_discFamily hd hK Z hZ
  set δ := min ε (min ε' η)
  have hδ : 0 < δ := lt_min hε (lt_min hε' hη)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδε' : δ ≤ ε' := (min_le_right _ _).trans (min_le_left _ _)
  have hδη : δ ≤ η := (min_le_right _ _).trans (min_le_right _ _)
  -- weights over the time, and windows
  let c : P × I → ℝ := fun z => max 0 (2 * (z.2 : ℝ) - 1)
  let M := (G.comap ⟨Prod.fst, continuous_fst⟩).scale c (by fun_prop)
    fun z => ⟨le_max_left _ _, max_le zero_le_one (by linarith [z.2.2.2])⟩
  let U : P × I → Set ℝ := shrunkWindow v w K δ
  have hUsub : ∀ z, U z ⊆ (v z.1).1 := by
    rintro z b (hb | ⟨k, hk, hb⟩)
    · exact hb.1
    · exact (hKG k z.1 (interior_subset hk) b ⟨by linarith [hb.1], by linarith [hb.2]⟩).1
  have hzero : ∀ z : P × I, (z.2 : ℝ) ≤ 1 / 2 → M.surgery X z = (v z.1).2 := fun z hz =>
    DiscFamily.surgery_eq_self X (hfix z.1) fun x =>
      mul_eq_zero_of_left (max_eq_left (by linarith)) _
  refine ⟨fun z => (U z, M.surgery X z), ?_⟩
  have hmem : (confinedClass D d 1).IsMember (M.surgery X) :=
    DiscFamily.isMember_confinedClass_surgery X
      ((confinedClass D d 1).comp hμ ⟨Prod.fst, continuous_fst⟩) (fun z => hfix z.1)
      fun x q hq hqc => hH x (q.1, q.2.1) hq hqc
  have hopen : IsOpen {x : (P × I) × ℝ | x.2 ∈ U x.1} := isOpen_shrunkWindow hv.1.2 w K δ
  have hnonempty : ∀ z, (U z).Nonempty := fun z => by
    obtain ⟨k, hk⟩ := hKcov z.1
    exact ⟨w k, Or.inr ⟨k, hk, by linarith, by linarith⟩⟩
  -- positive windows
  have hpos : ∀ z : P × I, 1 / 2 ≤ (z.2 : ℝ) → (z.1 ∈ B ∨ z.2 = 1) →
      IsPositiveWindow (U z, M.surgery X z) := by
    intro z ht hz
    refine ⟨hnonempty z, fun a ha b hb hab => ?_⟩
    obtain ⟨i, hi, hai⟩ := ha.resolve_left fun h => by linarith [h.2]
    obtain ⟨j, hj, hbj⟩ := hb.resolve_left fun h => by linarith [h.2]
    have hside : ∀ {k}, z.1 ∈ interior (K k) → ∀ {e : ℝ}, e ∈ Icc (w k - δ) (w k + δ) →
        ∀ x, z.1 ∈ G.valid x → G.IsBeside x z.1 e := fun {k} hk {e} he x hx =>
      hbeside x k z.1 ⟨hx, interior_subset hk⟩ e ⟨by linarith [he.1], by linarith [he.2]⟩
    refine DiscFamily.reaches_surgery X (hfix z.1)
        (hS.isClosed.preimage (Continuous.prodMk_left z.1))
      (fun x hx => ⟨(hround x z.1 hx).1, (hround x z.1 hx).2, (hround x z.1 hx).3⟩)
      (fun x hx => hside hi ⟨hai.1.le, hai.2.le⟩ x hx)
      (fun x hx => hside hj ⟨hbj.1.le, hbj.2.le⟩ x hx)
      ((isProperFamily_of_confined hmem).isCompact_slab z a b) fun e he => ?_
    rcases hz with hz | hz
    · obtain ⟨y, hy, hby⟩ := (hB z.1 hz).2 a (hUsub z ha) b (hUsub z hb) hab e he.1 he.2
      exact ⟨y, hy, Or.inl hby⟩
    by_cases heb : b ≤ e 0
    · exact ⟨e, mem_connectedComponentIn he, Or.inl heb⟩
    have haε : a ∈ Icc (w i - ε') (w i + ε') := ⟨by linarith [hai.1], by linarith [hai.2]⟩
    obtain ⟨x, rfl, hxC, hex⟩ := hcover i j z.1 ⟨interior_subset hi, interior_subset hj⟩ a haε b
      ⟨by linarith [hbj.1], by linarith [hbj.2]⟩ e ⟨he.1, he.2, (not_le.1 heb).le⟩
    obtain ⟨y, hy, hyV, hyw⟩ := hcentre x z.1 hxC
    obtain ⟨hwt, hpD⟩ := hfull y z.1 hy
    have hap : a ≤ (Z y).point z.1 0 := by
      by_contra hlt
      have h' : w (lev x) < (Z y).point z.1 0 := hyw
      rcases hside hi (e := (Z y).point z.1 0) ⟨by linarith, by linarith [hai.2]⟩ y hpD.2.2.1 with
        h | h <;> exact lt_irrefl _ (h.1 _ hpD)
    refine ⟨(Z y).point z.1, hconn x z.1 hxC a haε e hex _ hyV he ⟨hpD.1, hap⟩,
      Or.inr ⟨y, ?_, hpD⟩⟩
    show c z * G.weight y z.1 = 1
    rw [hwt, mul_one]
    simp [c, hz]
    norm_num
  refine ⟨⟨⟨hmem, hopen⟩, hnonempty⟩, fun s => Prod.ext ?_ (hzero (s, 0) (by norm_num)),
    fun s => hpos (s, 1) (by norm_num) (Or.inr rfl), fun z hz => ?_⟩
  · exact subset_antisymm (hUsub (s, 0)) fun b hb => Or.inl ⟨hb, by norm_num⟩
  rcases le_or_gt (1 / 2) (z.2 : ℝ) with ht | ht
  · exact hpos z ht (Or.inl hz)
  · refine ⟨hnonempty z, fun a ha b hb hab => ?_⟩
    show Reaches (carrier (M.surgery X z)) (height r) a b
    rw [hzero z ht.le]
    exact (hB z.1 hz).2 a (hUsub z ha) b (hUsub z hb) hab

end Deformation

section Stages

/-- Forgetting the last coordinate kills its axis. -/
theorem projSucc_axis_last (N : ℕ) : projSucc N (axis (Fin.last N)) = 0 := by
  ext i
  simp [projSucc]

/-- The first axis and the two last ones as spare axes of members two coordinates below. -/
def stabilisedAxes (q : ℕ) : SpareAxes (q + 1 + 1) :=
  let π : EuclideanSpace ℝ (Fin (q + 1 + 1 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (q + 1 + 1 + 1)) :=
    ((inclSucc (q + 1 + 1)).comp (inclSucc (q + 1))).comp
      ((projSucc (q + 1)).comp (projSucc (q + 1 + 1)))
  { proj := π - (EuclideanSpace.proj (Fin.last (q + 1)).castSucc).smulRight (axis 0)
    rise := axis 0 + axis (Fin.last (q + 1)).castSucc
    side := axis (Fin.last (q + 1 + 1))
    proj_rise := by
      have h0 : ∀ N, (axis 0 : EuclideanSpace ℝ (Fin (N + 1 + 1))) = inclSucc (N + 1) (axis 0) :=
        fun N => by rw [inclSucc_axis, Fin.castSucc_zero]
      have hm : axis (Fin.last (q + 1)).castSucc = inclSucc (q + 1 + 1) (axis (Fin.last (q + 1))) :=
        (inclSucc_axis _).symm
      have e0 : π (axis 0) = axis 0 := by
        simp only [π, h0, ContinuousLinearMap.comp_apply, projSucc_inclSucc]
      have em : π (axis (Fin.last (q + 1)).castSucc) = 0 := by
        simp only [π, hm, ContinuousLinearMap.comp_apply, projSucc_inclSucc, projSucc_axis_last,
          map_zero]
      simp [map_add, e0, em]
    proj_side := by
      simp [π, projSucc_axis_last, (Fin.castSucc_lt_last (Fin.last (q + 1))).ne]
    height_rise := by simp [(Fin.castSucc_ne_zero_iff.2 (Fin.last_pos.ne')).symm]
    height_side := by simp [Fin.last_pos.ne]
    side_ne_zero := by simp }

/-- The projection of the stabilised axes fixes twice stabilised members. -/
theorem stabilisedAxes_proj_inclSucc (q : ℕ) (e : EuclideanSpace ℝ (Fin (q + 1))) :
    (stabilisedAxes q).proj (inclSucc (q + 1 + 1) (inclSucc (q + 1) e)) =
      inclSucc (q + 1 + 1) (inclSucc (q + 1) e) := by
  simp [stabilisedAxes]

end Stages

variable {d : ℕ} {X : Type} [TopologicalSpace X]

/-- **The positive boundary subcategory has the classifying space of the cobordism category**
(Galatius–Madsen–Tillmann–Weiss, Theorem 6.1): for `d ≥ 2` the inclusion gives a weak
equivalence of classifying spaces. -/
theorem isWeakEquivalence_positiveClassifyingMap (θ : C(X, TopCat.infiniteGrassmannian d))
    (hd : 2 ≤ d) : HigherCat.IsWeakEquivalence
      (positiveClassifyingMap (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d) := by
  refine isWeakEquivalence_positiveClassifyingMap_of_deformation θ fun q l v hv hb => ?_
  refine exists_deformation hd (stabilisedAxes q)
    (v := fun s => stabiliseWindow θ (q + 1) (stabiliseWindow θ q (v s)))
    ⟨isMember_windowClass_stabilise (isMember_windowClass_stabilise hv.1), hv.2⟩ (fun s e he => ?_)
    (B := {s | ∃ j, s.1 j = 0})
    fun s hs => isPositiveWindow_stabilise (isPositiveWindow_stabilise (hb s hs))
  simp only [stabiliseWindow, stabilise, carrier_pushMember projSucc_inclSucc] at he
  obtain ⟨_, ⟨x, -, rfl⟩, rfl⟩ := he
  exact stabilisedAxes_proj_inclSucc q x

end StableMappingClass.PositiveBoundary
