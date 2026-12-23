import Canon.Other.Proofs.Lemmas.Skein.QuantumCommutation.CurvePair
import Canon.Other.Proofs.Lemmas.Topology.SegmentValue

/-!
# The smoothings of two curves meeting twice in the fundamental group

For transverse curves `c`, `d` with common points of opposite signs at the parameters `s₀ < s₁` of
`c` and `t₀ < t₁` of `d`, the two smoothing curves in the commutator of `c` and `d` run, up to
conjugation and direction, through the four arcs in the orders `a₁ b₁⁻¹ a₂⁻¹ b₂` and
`a₁ b₂ a₂⁻¹ b₁⁻¹`.
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff

namespace Canon.QuantumCommutation

open Skein Skein.Torus

variable {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] {x₀ : (univ : Set X)}

lemma joined_univ (x y : (univ : Set X)) : Joined x y :=
  haveI : PathConnectedSpace (univ : Set X) :=
    (Homeomorph.Set.univ X).symm.surjective.pathConnectedSpace
      (Homeomorph.Set.univ X).symm.continuous
  PathConnectedSpace.joined x y

lemma runsIn_univ {f : ℝ → X} {s : Set ℝ} (hf : ContinuousOn f s) : RunsIn x₀ f s :=
  ⟨hf, fun _ _ => ⟨trivial, joined_univ _ _⟩⟩

/-- A continuous change of parameter keeps the value of a segment. -/
lemma segmentValue_comp_univ {f : ℝ → X} (hf : Continuous f) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (a b : ℝ) : segmentValue x₀ (f ∘ φ) a b = segmentValue x₀ f (φ a) (φ b) := by
  have hc : BddBelow (φ '' uIcc a b) ∧ BddAbove (φ '' uIcc a b) :=
    ⟨(isCompact_uIcc.image hφ).bddBelow, (isCompact_uIcc.image hφ).bddAbove⟩
  obtain ⟨⟨l, hl⟩, u, hu⟩ := hc
  refine segmentValue_comp (l := l) (u := u) ?_ (runsIn_univ hf.continuousOn) hφ.continuousOn
    fun t ht => ⟨hl ⟨t, ht, rfl⟩, hu ⟨t, ht, rfl⟩⟩
  exact (hl ⟨a, left_mem_uIcc, rfl⟩).trans (hu ⟨a, left_mem_uIcc, rfl⟩)

/-- A translation by a period keeps the value of a segment. -/
lemma segmentValue_periodic {f : ℝ → X} (hf : Continuous f) (hp : Periodic f 1) (a b : ℝ) (k : ℤ) :
    segmentValue x₀ f (a + k) (b + k) = segmentValue x₀ f a b := by
  have e : f ∘ (fun t => t + (k : ℝ)) = f := funext fun t => by
    simpa using hp.int_mul k t
  have h := segmentValue_comp_univ (x₀ := x₀) hf (continuous_add_const (k : ℝ)) a b
  rw [e] at h
  exact h.symm

/-- The segment from `b` to `a` has the inverse of the value of that from `a` to `b`. -/
lemma segmentValue_inv_univ {f : ℝ → X} (hf : Continuous f) (a b : ℝ) :
    segmentValue x₀ f b a = (segmentValue x₀ f a b)⁻¹ :=
  segmentValue_swap (runsIn_univ hf.continuousOn)

/-- The value of the straight segment from `b` to `a` in coordinates given by a map of the
plane. -/
def planeValue (x₀ : (univ : Set X)) (P : ℝ × ℝ → X) (a b : ℝ × ℝ) :
    FundamentalGroup (univ : Set X) x₀ :=
  segmentValue x₀ (fun t => P ((1 - t) • b + t • a)) 1 0

section Plane

variable {P : ℝ × ℝ → X}

/-- Values of straight segments in a convex set on which the map is continuous multiply. -/
lemma planeValue_mul {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) (hP : ContinuousOn P C) {a b c : ℝ × ℝ}
    (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) :
    planeValue x₀ P a b * planeValue x₀ P b c = planeValue x₀ P a c := by
  let g : C(C, (univ : Set X)) :=
    ⟨fun v => ⟨P v, trivial⟩, (hP.comp_continuous continuous_subtype_val fun v => v.2).subtype_mk _⟩
  have hmem : ∀ {p q : ℝ × ℝ}, p ∈ C → q ∈ C → ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • q + t • p ∈ C :=
    fun hp hq t ht => hC hq hp (by linarith [ht.2]) ht.1 (by ring)
  let path : ∀ (p q : C), Path q p := fun p q =>
    ⟨⟨fun t => ⟨(1 - (t : ℝ)) • (q : ℝ × ℝ) + (t : ℝ) • (p : ℝ × ℝ), hmem p.2 q.2 _ t.2⟩,
      by fun_prop⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
  have key : ∀ p q : C, planeValue x₀ P p q =
      throughLoop (joined_univ x₀ (g q)) (joined_univ x₀ (g p)) ((path p q).map g.continuous) := by
    intro p q
    let G : C(ℝ, (univ : Set X)) := g.comp ⟨fun t =>
      ⟨(1 - (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)) • (q : ℝ × ℝ) +
        (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) • (p : ℝ × ℝ), hmem p.2 q.2 _ (Subtype.prop _)⟩,
      by fun_prop⟩
    have hI : uIcc (1 : ℝ) 0 = Icc 0 1 := by rw [uIcc_comm, uIcc_of_le zero_le_one]
    rw [planeValue, segmentValue_eq (runsIn_univ ?_) G (fun _ => joined_univ _ _) ?_,
      continuousSegmentValue]
    · refine throughLoop_congr fun t => congrArg g (Subtype.ext ?_)
      have ht : Path.segment (0 : ℝ) 1 t = (t : ℝ) := by simp [AffineMap.lineMap_apply_module]
      simp only [ContinuousMap.coe_mk, ht, projIcc_of_mem _ t.2]
      rfl
    · rw [hI]
      exact hP.comp (by fun_prop) fun t ht => hmem p.2 q.2 t ht
    · intro t ht
      rw [hI] at ht
      simp [G, g, projIcc_of_mem _ ht]
  have := hC.contractibleSpace ⟨a, ha⟩
  rw [key ⟨a, ha⟩ ⟨b, hb⟩, key ⟨b, hb⟩ ⟨c, hc⟩, key ⟨a, ha⟩ ⟨c, hc⟩, throughLoop_mul,
    ← Path.map_trans]
  exact throughLoop_homotopic _ _ ((SimplyConnectedSpace.paths_homotopic _ _).map g)

lemma planeValue_eq_inv {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) (hP : ContinuousOn P C) {a b : ℝ × ℝ}
    (ha : a ∈ C) (hb : b ∈ C) : planeValue x₀ P b a = (planeValue x₀ P a b)⁻¹ := by
  have h1 : planeValue x₀ P a a = 1 := by
    have h := planeValue_mul (x₀ := x₀) hC hP ha ha ha
    exact mul_eq_left.1 h
  refine eq_inv_of_mul_eq_one_right ?_
  rw [planeValue_mul hC hP ha hb ha, h1]

/-- A straight segment that runs along a curve has the value of that segment of the curve. -/
lemma planeValue_eq_segmentValue {γ : ℝ → X} (hγ : Continuous γ) {a b : ℝ × ℝ} {p q : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, P ((1 - t) • b + t • a) = γ ((1 - t) * q + t * p)) :
    planeValue x₀ P a b = segmentValue x₀ γ p q := by
  have hI : uIcc (1 : ℝ) 0 = Icc 0 1 := by rw [uIcc_comm, uIcc_of_le zero_le_one]
  have hc : Continuous fun t : ℝ => (1 - t) * q + t * p := by fun_prop
  rw [planeValue, segmentValue_congr (f := γ ∘ fun t : ℝ => (1 - t) * q + t * p)
    (runsIn_univ (hγ.comp hc).continuousOn) fun t ht => (h t (hI ▸ ht)).symm,
    segmentValue_comp_univ hγ hc]
  norm_num

end Plane

variable {F : Type*} [TopologicalSpace F] [PathConnectedSpace F] {y₀ : (univ : Set F)}
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
  {o : ManifoldOrientation (𝓡 2) F} {P : ℝ × ℝ → F}

/-- The segments from `π` on the first axis to the middle of the next square. -/
theorem IsPillowMap.isConj_smoothingLine (hP : IsPillowMap o P) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    let V := segmentValue y₀ hP.crossCurve.toFun
    let W := segmentValue y₀ hP.axisCurve.toFun
    IsConj (planeValue y₀ P (5 * π, (ε : ℝ) * (4 * π)) (π, 0))
      (if ε = 1 then V 1 (1 / 2) * (W 1 (1 / 2))⁻¹ * (V (1 / 2) 0)⁻¹ * W (1 / 2) 0
        else (V (1 / 2) 0)⁻¹ * (W 1 (1 / 2))⁻¹ * V 1 (1 / 2) * W (1 / 2) 0) := by
  intro V W
  set e : ℝ := (ε : ℝ) with he
  have hcd := hP.crossCurve.contMDiff_toFun.continuous
  have hcc := hP.axisCurve.contMDiff_toFun.continuous
  have hcont : ∀ {C : Set (ℝ × ℝ)}, C ⊆ pillowDomain → ContinuousOn P C := fun h =>
    hP.smooth.continuousOn.mono h
  -- convex pieces of the plane without the removed points
  have hdia : ∀ (i j : ℤ), ∃ C : Set (ℝ × ℝ), Convex ℝ C ∧ ContinuousOn P C ∧
      ∀ v : ℝ × ℝ, v.1 + v.2 ∈ Icc ((i + j) * (2 * π) - π) ((i + j) * (2 * π) + π) →
        v.1 - v.2 ∈ Icc ((i - j) * (2 * π) - π) ((i - j) * (2 * π) + π) → v ∈ C := by
    intro i j
    refine ⟨(LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ) ⁻¹'
        Icc ((i + j) * (2 * π) - π) ((i + j) * (2 * π) + π) ∩
      (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ) ⁻¹'
        Icc ((i - j) * (2 * π) - π) ((i - j) * (2 * π) + π),
      ((convex_Icc _ _).linear_preimage _).inter ((convex_Icc _ _).linear_preimage _),
      hcont fun v hv => mem_pillowDomain_iff.2 fun m n hmn => ?_, fun v h₁ h₂ => ⟨h₁, h₂⟩⟩
    obtain ⟨h₁, h₂⟩ := hv
    simp only [mem_preimage, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, mem_Icc, hmn.1, hmn.2] at h₁ h₂
    obtain ⟨h₁, h₁'⟩ := h₁
    obtain ⟨h₂, h₂'⟩ := h₂
    have cut : ∀ k : ℤ, -π ≤ (k : ℝ) * (2 * π) → (k : ℝ) * (2 * π) ≤ π → k = 0 := fun k a b => by
      have a' : (-1 : ℝ) < k := by nlinarith [pi_pos]
      have b' : (k : ℝ) < 1 := by nlinarith [pi_pos]
      exact int_eq_zero_of_abs_lt (abs_lt.2 ⟨a', b'⟩)
    have := cut (m + n + 1 - i - j) (by push_cast; linarith) (by push_cast; linarith)
    have := cut (m - n - i + j) (by push_cast; linarith) (by push_cast; linarith)
    omega
  have hgrid : ∀ {C : Set (ℝ × ℝ)}, (∀ v ∈ C, v ∈ grid) → ContinuousOn P C := fun h =>
    hcont fun v hv => grid_subset_pillowDomain (h v hv)
  have hhor : ∀ j : ℤ, Convex ℝ {v : ℝ × ℝ | v.2 = j * (2 * π)} ∧
      ContinuousOn P {v : ℝ × ℝ | v.2 = j * (2 * π)} := fun j =>
    ⟨convex_hyperplane (LinearMap.snd ℝ ℝ ℝ).isLinear _, hgrid fun v hv => .inr (by
      rw [show v.2 = j * (2 * π) from hv, cos_int_mul_two_pi])⟩
  have hver : ∀ i : ℤ, Convex ℝ {v : ℝ × ℝ | v.1 = i * (2 * π)} ∧
      ContinuousOn P {v : ℝ × ℝ | v.1 = i * (2 * π)} := fun i =>
    ⟨convex_hyperplane (LinearMap.fst ℝ ℝ ℝ).isLinear _, hgrid fun v hv => .inl (by
      rw [show v.1 = i * (2 * π) from hv, cos_int_mul_two_pi])⟩
  have hdiag : Convex ℝ {v : ℝ × ℝ | v.1 - e * v.2 = π} ∧
      ContinuousOn P {v : ℝ × ℝ | v.1 - e * v.2 = π} := by
    refine ⟨convex_hyperplane (LinearMap.fst ℝ ℝ ℝ - e • LinearMap.snd ℝ ℝ ℝ).isLinear _,
      hcont fun v hv => mem_pillowDomain_iff.2 fun m n hmn => ?_⟩
    have h : ((2 * m + 1 - ε * (2 * n + 1) : ℤ) : ℝ) * π = ((1 : ℤ) : ℝ) * π := by
      have hv' : v.1 - e * v.2 = π := hv
      rw [hmn.1, hmn.2, he] at hv'
      push_cast
      linear_combination hv'
    have h' := Int.cast_inj.1 (mul_right_cancel₀ pi_ne_zero h)
    rcases hε with rfl | rfl <;> omega
  -- values along the lines
  let h := planeValue y₀ P (π, 0) (0, 0)
  have hrel : ∀ {v w : ℝ × ℝ}, v ∈ grid → w ∈ grid → PillowRel v w → P v = P w := fun hv hw r =>
    (hP.eq_iff _ (grid_subset_pillowDomain hv) _ (grid_subset_pillowDomain hw)).2 r
  have hgh : ∀ x : ℝ, ((x, 0) : ℝ × ℝ) ∈ grid := fun x => .inr cos_zero
  have hgv : ∀ y : ℝ, ((0, y) : ℝ × ℝ) ∈ grid := fun y => .inl cos_zero
  have lerp : ∀ (a b a' b' t : ℝ), (1 - t) • ((b, b') : ℝ × ℝ) + t • ((a, a') : ℝ × ℝ) =
      ((1 - t) * b + t * a, (1 - t) * b' + t * a') := fun a b a' b' t => by simp
  have w₁₀ : planeValue y₀ P (2 * π, 0) (π, 0) = W (1 / 2) 0 * h⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, planeValue_mul (hhor 0).1 (hhor 0).2 (by simp) (by simp) (by simp)]
    refine planeValue_eq_segmentValue hcc fun t _ => ?_
    show _ = hP.axisCurve ((1 - t) * 0 + t * (1 / 2))
    rw [IsPillowMap.axisCurve_apply, lerp]
    congr 1; ext <;> simp <;> ring
  have w₈₇ : planeValue y₀ P (5 * π, e * (4 * π)) (4 * π, e * (4 * π)) = h := by
    refine segmentValue_congr (runsIn_univ ?_) fun t _ => ?_
    · exact ((hhor 0).2.comp (f := fun t : ℝ => (1 - t) • ((0, 0) : ℝ × ℝ) + t • ((π, 0) : ℝ × ℝ))
        (by fun_prop) fun t _ => by simp).mono (subset_univ _)
    · simp only [lerp]
      refine hrel (.inr (by simp)) (.inr ?_) ⟨-1, -ε, .inl ⟨?_, ?_⟩⟩
      · rw [show (1 - t) * (e * (4 * π)) + t * (e * (4 * π)) = ((2 * ε : ℤ) : ℝ) * (2 * π) by
          rw [he]; push_cast; ring, cos_int_mul_two_pi]
      · push_cast; ring
      · rw [he]; push_cast; ring
  have w₅₃ : planeValue y₀ P (4 * π, e * (2 * π)) (2 * π, e * (2 * π)) = (W 1 (1 / 2))⁻¹ := by
    rw [← segmentValue_inv_univ hcc]
    show _ = segmentValue y₀ hP.axisCurve.toFun (1 / 2) 1
    rw [← segmentValue_periodic hcc hP.axisCurve.periodic (1 / 2) 1 (-1)]
    refine planeValue_eq_segmentValue hcc fun t _ => ?_
    show _ = hP.axisCurve ((1 - t) * (1 + ((-1 : ℤ) : ℝ)) + t * (1 / 2 + ((-1 : ℤ) : ℝ)))
    rw [IsPillowMap.axisCurve_apply, lerp]
    refine hrel (.inr ?_) (hgh _) ?_
    · rw [show (1 - t) * (e * (2 * π)) + t * (e * (2 * π)) = (ε : ℝ) * (2 * π) by rw [he]; ring,
        cos_int_mul_two_pi]
    · rcases hε with rfl | rfl
      · exact ⟨0, 0, .inr ⟨by push_cast; ring, by rw [he]; push_cast; ring⟩⟩
      · exact ⟨0, -1, .inr ⟨by push_cast; ring, by rw [he]; push_cast; ring⟩⟩
  have w₃₁ : planeValue y₀ P (2 * π, e * (2 * π)) (2 * π, 0) =
      if ε = 1 then (V (1 / 2) 0)⁻¹ else V 1 (1 / 2) := by
    rcases hε with rfl | rfl
    · rw [if_pos rfl, ← segmentValue_inv_univ hcd]
      refine planeValue_eq_segmentValue hcd fun t _ => ?_
      show _ = hP.crossCurve ((1 - t) * (1 / 2) + t * 0)
      rw [IsPillowMap.crossCurve_apply, lerp]
      refine hrel (.inl (by rw [show (1 - t) * (2 * π) + t * (2 * π) = 2 * π by ring, cos_two_pi]))
        (hgv _) ⟨0, 0, .inr ⟨by push_cast; ring, by rw [he]; push_cast; ring⟩⟩
    · rw [if_neg (by norm_num)]
      refine planeValue_eq_segmentValue hcd fun t _ => ?_
      show _ = hP.crossCurve ((1 - t) * (1 / 2) + t * 1)
      rw [IsPillowMap.crossCurve_apply, lerp]
      refine hrel (.inl (by rw [show (1 - t) * (2 * π) + t * (2 * π) = 2 * π by ring, cos_two_pi]))
        (hgv _) ⟨0, 0, .inr ⟨by push_cast; ring, by rw [he]; push_cast; ring⟩⟩
  have w₇₅ : planeValue y₀ P (4 * π, e * (4 * π)) (4 * π, e * (2 * π)) =
      if ε = 1 then V 1 (1 / 2) else (V (1 / 2) 0)⁻¹ := by
    have hg' : ∀ t : ℝ, cos ((1 - t) * (4 * π) + t * (4 * π)) = 1 := fun t => by
      rw [show (1 - t) * (4 * π) + t * (4 * π) = ((2 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
        cos_int_mul_two_pi]
    rcases hε with rfl | rfl
    · rw [if_pos rfl]
      refine planeValue_eq_segmentValue hcd fun t _ => ?_
      show _ = hP.crossCurve ((1 - t) * (1 / 2) + t * 1)
      rw [IsPillowMap.crossCurve_apply, lerp]
      exact hrel (.inl (hg' t)) (hgv _)
        ⟨1, 0, .inl ⟨by push_cast; ring, by rw [he]; push_cast; ring⟩⟩
    · rw [if_neg (by norm_num), ← segmentValue_inv_univ hcd]
      refine planeValue_eq_segmentValue hcd fun t _ => ?_
      show _ = hP.crossCurve ((1 - t) * (1 / 2) + t * 0)
      rw [IsPillowMap.crossCurve_apply, lerp]
      exact hrel (.inl (hg' t)) (hgv _)
        ⟨1, -1, .inl ⟨by push_cast; ring, by rw [he]; push_cast; ring⟩⟩
  -- the corners
  have hπ := pi_pos
  have corner : ∀ (i j : ℤ) (a b c : ℝ × ℝ),
      (∀ v ∈ ({a, b, c} : Set (ℝ × ℝ)),
        v.1 + v.2 ∈ Icc ((i + j) * (2 * π) - π) ((i + j) * (2 * π) + π) ∧
          v.1 - v.2 ∈ Icc ((i - j) * (2 * π) - π) ((i - j) * (2 * π) + π)) →
      planeValue y₀ P a b * planeValue y₀ P b c = planeValue y₀ P a c := by
    intro i j a b c hv
    obtain ⟨C, hC, hCP, hmem⟩ := hdia i j
    exact planeValue_mul hC hCP (hmem _ (hv a (by simp)).1 (hv a (by simp)).2)
      (hmem _ (hv b (by simp)).1 (hv b (by simp)).2) (hmem _ (hv c (by simp)).1 (hv c (by simp)).2)
  have hmul : planeValue y₀ P (5 * π, e * (4 * π)) (π, 0) =
      h * (planeValue y₀ P (4 * π, e * (4 * π)) (4 * π, e * (2 * π)) *
          planeValue y₀ P (4 * π, e * (2 * π)) (2 * π, e * (2 * π)) *
          planeValue y₀ P (2 * π, e * (2 * π)) (2 * π, 0) * W (1 / 2) 0) * h⁻¹ := by
    obtain ⟨d₁, d₂⟩ := hdiag
    rw [← planeValue_mul d₁ d₂ (a := (5 * π, e * (4 * π))) (b := (4 * π, e * (3 * π)))
        (c := (π, 0)) (by rcases hε with rfl | rfl <;> simp [he] <;> ring)
        (by rcases hε with rfl | rfl <;> simp [he] <;> ring) (by simp),
      ← planeValue_mul d₁ d₂ (a := (4 * π, e * (3 * π))) (b := (3 * π, e * (2 * π)))
        (c := (π, 0)) (by rcases hε with rfl | rfl <;> simp [he] <;> ring)
        (by rcases hε with rfl | rfl <;> simp [he] <;> ring) (by simp),
      ← planeValue_mul d₁ d₂ (a := (3 * π, e * (2 * π))) (b := (2 * π, e * π))
        (c := (π, 0)) (by rcases hε with rfl | rfl <;> simp [he] <;> ring)
        (by rcases hε with rfl | rfl <;> simp [he] <;> ring) (by simp),
      ← corner 2 (2 * ε) (5 * π, e * (4 * π)) (4 * π, e * (4 * π)) (4 * π, e * (3 * π)) ?_,
      ← corner 2 ε (4 * π, e * (3 * π)) (4 * π, e * (2 * π)) (3 * π, e * (2 * π)) ?_,
      ← corner 1 ε (3 * π, e * (2 * π)) (2 * π, e * (2 * π)) (2 * π, e * π) ?_,
      ← corner 1 0 (2 * π, e * π) (2 * π, 0) (π, 0) ?_,
      w₈₇, w₁₀,
      ← planeValue_mul (hver 2).1 (hver 2).2 (a := (4 * π, e * (4 * π))) (b := (4 * π, e * (3 * π)))
        (c := (4 * π, e * (2 * π))) (by simp; ring) (by simp; ring) (by simp; ring),
      ← planeValue_mul (hhor ε).1 (hhor ε).2 (a := (4 * π, e * (2 * π))) (b := (3 * π, e * (2 * π)))
        (c := (2 * π, e * (2 * π))) (by simp [he]) (by simp [he]) (by simp [he]),
      ← planeValue_mul (hver 1).1 (hver 1).2 (a := (2 * π, e * (2 * π))) (b := (2 * π, e * π))
        (c := (2 * π, 0)) (by simp) (by simp) (by simp)]
    · group
    all_goals
      intro v hv
      simp only [mem_insert_iff, mem_singleton_iff] at hv
      rcases hε with rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        simp only [he, mem_Icc] <;> push_cast <;>
        constructor <;> constructor <;> linarith
  refine isConj_iff.2 ⟨h⁻¹, ?_⟩
  rw [hmul, w₇₅, w₅₃, w₃₁]
  rcases hε with rfl | rfl
  · simp only [if_true]
    group
  · simp only [if_neg (show (-1 : ℤ) ≠ 1 by norm_num)]
    group

variable [T2Space F]

/-- The commutator of transverse curves meeting twice with opposite signs, with the two smoothing
curves identified in the fundamental group up to conjugation and direction. -/
theorem exists_commutator_values (o : ManifoldOrientation (𝓡 2) F)
    {c d : SimpleClosedCurve (𝓡 2) F} (ht : c.IsTransverse d) {s₀ s₁ t₀ t₁ : ℝ}
    (hs : s₁ ∈ Ioo s₀ (s₀ + 1)) (htt : t₁ ∈ Ioo t₀ (t₀ + 1))
    (h₀ : c s₀ = d t₀) (h₁ : c s₁ = d t₁) (h : c.range ∩ d.range = {c s₀, c s₁})
    (hsign : c.IsPositiveSide o planeOrientation s₀ (d.velocity t₀) ↔
      ¬c.IsPositiveSide o planeOrientation s₁ (d.velocity t₁)) (y₀ : (univ : Set F)) :
    let a₁ := segmentValue y₀ c.toFun s₁ s₀
    let a₂ := segmentValue y₀ c.toFun (s₀ + 1) s₁
    let b₁ := segmentValue y₀ d.toFun t₁ t₀
    let b₂ := segmentValue y₀ d.toFun (t₀ + 1) t₁
    let w := b₂ * a₂⁻¹ * b₁⁻¹ * a₁
    let w' := b₁⁻¹ * a₂⁻¹ * b₂ * a₁
    ∃ γ δ : SimpleClosedCurve (𝓡 2) F,
      (∀ (R : Type*) [CommRing R] (A : Rˣ),
        SkeinAlgebra.mk o R A c.flatLift * SkeinAlgebra.mk o R A d.flatLift -
            SkeinAlgebra.mk o R A d.flatLift * SkeinAlgebra.mk o R A c.flatLift =
          ((A : R) * A - (↑A⁻¹ : R) * ↑A⁻¹) •
            (SkeinAlgebra.mk o R A γ.flatLift - SkeinAlgebra.mk o R A δ.flatLift)) ∧
      (IsConj (segmentValue y₀ γ.toFun 1 0) w ∧ IsConj (segmentValue y₀ δ.toFun 1 0) w'⁻¹ ∨
        IsConj (segmentValue y₀ γ.toFun 1 0) w' ∧ IsConj (segmentValue y₀ δ.toFun 1 0) w⁻¹) := by
  intro a₁ a₂ b₁ b₂ w w'
  have hne : c s₀ ≠ c s₁ := fun e => by
    obtain ⟨m, hm⟩ := c.injective_mod _ _ e
    have h1 : (0 : ℝ) < m := by linarith [hs.1]
    have h2 : (m : ℝ) < 1 := by linarith [hs.2]
    have : (0 : ℤ) < m := by exact_mod_cast h1
    have : m < 1 := by exact_mod_cast h2
    omega
  obtain ⟨P, hP, u, v, τ, hu, hv, hτ, hup, hvp, hu0, hu1, hv0, hv1, hc, hd⟩ :=
    exists_pillowMap_parameters o ht h₀ h₁ hne h hsign
  have hfract : ∀ {x y : ℝ}, y ∈ Ioo x (x + 1) → x + Int.fract (y - x) = y := fun hy => by
    rw [Int.fract_eq_self.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩]; ring
  rw [hfract hs] at hu1
  rw [hfract htt] at hv1
  refine ⟨hP.curve isPillowPath_risingLine, hP.curve isPillowPath_fallingLine,
    fun R _ A => ?_, ?_⟩
  · have hcls : ∀ {γ δ : SimpleClosedCurve (𝓡 2) F}, γ.range = δ.range →
        SkeinAlgebra.mk o R A γ.flatLift = SkeinAlgebra.mk o R A δ.flatLift := fun h =>
      SkeinAlgebra.mk_eq_of_isIsotopic o R A (SimpleClosedCurve.flatLift_isIsotopic_of_range_eq h)
    have hcr : hP.axisCurve.range = c.range :=
      (congrArg Set.range (funext hc)).trans (c.range_reparam hu)
    have hdr : hP.crossCurve.range = d.range := by
      refine (congrArg Set.range (funext fun t => ?_)).trans
        ((SimpleClosedCurve.range_reparam (d.reparam v hv) (isParameterChange_affine hτ 0)).trans
          (d.range_reparam hv))
      rw [hd]
      show d (v (τ * t)) = d (v (0 + τ * t))
      rw [zero_add]
    have e := hP.axisCurve_mul_crossCurve_sub finrank_euclideanSpace_fin R A
    simpa only [hcls hcr, hcls hdr] using e
  have hcc := c.contMDiff_toFun.continuous
  have hdc := d.contMDiff_toFun.continuous
  have hW : ∀ p q, segmentValue y₀ hP.axisCurve.toFun p q =
      segmentValue y₀ c.toFun (u p) (u q) := fun p q => by
    rw [show hP.axisCurve.toFun = c.toFun ∘ u from funext hc,
      segmentValue_comp_univ hcc hu.contDiff.continuous]
  have hV : ∀ p q, segmentValue y₀ hP.crossCurve.toFun p q =
      segmentValue y₀ d.toFun (v (τ * p)) (v (τ * q)) := fun p q => by
    rw [show hP.crossCurve.toFun = d.toFun ∘ fun t => v (τ * t) from funext hd,
      segmentValue_comp_univ hdc (φ := fun t => v (τ * t))
        (hv.contDiff.continuous.comp (continuous_const.mul continuous_id'))]
  have hu' : u 1 = s₀ + 1 := by rw [← zero_add (1 : ℝ), hup, hu0, zero_add]
  have hv' : v 1 = t₀ + 1 := by rw [← zero_add (1 : ℝ), hvp, hv0, zero_add]
  have hr := hP.isConj_smoothingLine (y₀ := y₀) (ε := 1) (.inl rfl)
  have hf := hP.isConj_smoothingLine (y₀ := y₀) (ε := -1) (.inr rfl)
  simp only [hW, hV, hu0, hu1, hu'] at hr hf
  have hrise : segmentValue y₀ (hP.curve isPillowPath_risingLine).toFun 1 0 =
      planeValue y₀ P (5 * π, ((1 : ℤ) : ℝ) * (4 * π)) (π, 0) := by
    refine congrArg (fun f : ℝ → F => segmentValue y₀ f 1 0) (funext fun t => ?_)
    show P (linePath (π, 0) 1 1 t) = _
    congr 1
    ext <;> simp [linePath]; ring
  have hfall : segmentValue y₀ (hP.curve isPillowPath_fallingLine).toFun 1 0 =
      (planeValue y₀ P (5 * π, ((-1 : ℤ) : ℝ) * (4 * π)) (π, 0))⁻¹ := by
    have hline : Continuous fun t : ℝ => linePath (π, 0) (-1) 1 t := by
      unfold linePath; fun_prop
    have e : segmentValue y₀ (hP.curve isPillowPath_fallingLine).toFun 1 0 =
        segmentValue y₀ (fun t => P ((1 - t) • ((5 * π, ((-1 : ℤ) : ℝ) * (4 * π)) : ℝ × ℝ) +
          t • ((π, 0) : ℝ × ℝ))) 1 0 := by
      refine congrArg (fun f : ℝ → F => segmentValue y₀ f 1 0) (funext fun t => ?_)
      have hrel : PillowRel ((1 - t) • ((5 * π, ((-1 : ℤ) : ℝ) * (4 * π)) : ℝ × ℝ) +
          t • ((π, 0) : ℝ × ℝ)) (linePath (π, 0) (-1) 1 t) :=
        ⟨1, -1, .inl ⟨by simp [linePath]; ring, by simp [linePath]; ring⟩⟩
      refine ((hP.eq_iff _ ?_ _ (isPillowPath_fallingLine.mem t)).2 hrel).symm
      obtain ⟨σ, m, n, hσ, he, -⟩ := hrel.exists_gridSymm
      rw [he]
      exact mapsTo_gridSymm hσ m n (isPillowPath_fallingLine.mem t)
    rw [e]
    set C := {v : ℝ × ℝ | v.1 + v.2 = π}
    refine planeValue_eq_inv (C := C) (convex_hyperplane
        (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).isLinear _)
      (hP.smooth.continuousOn.mono fun w hw => mem_pillowDomain_iff.2 fun m n hmn => ?_)
      (by simp [C]; ring) (by simp [C])
    have h2 : ((2 * m + 2 * n + 2 : ℤ) : ℝ) * π = ((1 : ℤ) : ℝ) * π := by
      have hw' : w.1 + w.2 = π := hw
      rw [hmn.1, hmn.2] at hw'
      push_cast; linear_combination hw'
    have := Int.cast_inj.1 (mul_right_cancel₀ pi_ne_zero h2)
    omega
  have inv : ∀ {x y : FundamentalGroup (univ : Set F) y₀}, IsConj x y → IsConj x⁻¹ y⁻¹ :=
    fun hxy => by
      obtain ⟨z, hz⟩ := isConj_iff.1 hxy
      exact isConj_iff.2 ⟨z, by rw [← hz]; group⟩
  rw [hrise, hfall]
  rcases hτ with rfl | rfl
  · simp only [Int.cast_one, one_mul, hv0, hv1, hv', if_pos, if_neg (show (-1 : ℤ) ≠ 1 by norm_num),
      mul_zero] at hr hf
    exact .inl ⟨by simpa only [Int.cast_one, one_mul] using hr, inv hf⟩
  · have hvneg : ∀ t : ℝ, v (t - 1) = v t - 1 := fun t => by
      rw [eq_sub_iff_add_eq, ← hvp, sub_add_cancel]
    have hd1 : v ((((-1 : ℤ) : ℝ)) * 1) = t₀ + ((-1 : ℤ) : ℝ) := by
      rw [show (((-1 : ℤ) : ℝ)) * 1 = 0 - 1 by push_cast; ring, hvneg, hv0]; push_cast; ring
    have hd2 : v ((((-1 : ℤ) : ℝ)) * (1 / 2)) = t₁ + ((-1 : ℤ) : ℝ) := by
      rw [show (((-1 : ℤ) : ℝ)) * (1 / 2) = 1 / 2 - 1 by push_cast; ring, hvneg, hv1]
      push_cast; ring
    simp only [hd1, hd2, mul_zero, hv0, if_pos, if_neg (show (-1 : ℤ) ≠ 1 by norm_num),
      segmentValue_periodic hdc d.periodic] at hr hf
    have eb₂ : segmentValue y₀ d.toFun (t₁ + ((-1 : ℤ) : ℝ)) t₀ = b₂⁻¹ := by
      rw [← segmentValue_inv_univ hdc, ← segmentValue_periodic hdc d.periodic t₁ (t₀ + 1) (-1)]
      push_cast; ring_nf
    rw [eb₂, segmentValue_inv_univ hdc t₁ t₀, inv_inv] at hr hf
    exact .inr ⟨hr, inv hf⟩

end Canon.QuantumCommutation

end
