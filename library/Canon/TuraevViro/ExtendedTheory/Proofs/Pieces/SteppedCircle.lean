/-
The marked circle cut into equal steps.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Triangulation.EdgePoint
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.CurveIso

/-!
# The circle in equal steps

For `N ≥ 3` the circle is triangulated by the vertices `exp (2π a / N)` and the arcs between
consecutive ones, each parametrised proportionally to the angle.  Marked at `1` it is a marked
circle with one letter, on which the inversion `x ↦ x⁻¹` is a correspondence.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.steppedCircle`: the marked circle.
* `steppedCircleInv`: its correspondence with itself along the inversion.

## Main results

* `steppedCircle_apply`: the parametrisation of the edges.
* `exists_symmetric_markedCircle`: a symmetric marked circle with one letter exists.
-/

open Set Function Relation BordismB DefectTQFT TuraevViro AbstractSimplicialComplex
open scoped Manifold ContDiff Fin.NatCast

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

namespace SteppedCircle

variable (N : ℕ) [NeZero N]

/-- The cycle on `N` vertices. -/
def cycle : AbstractSimplicialComplex (Fin N) where
  faces := {s | s.Nonempty ∧ ∃ a, s ⊆ {a, a + 1}}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ ht hne =>
    ⟨hne, hs.2.elim fun a ha => ⟨a, Finset.Subset.trans ht ha⟩⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, v, by simp⟩

/-- The point at parameter `τ` of the `a`-th step. -/
def onStep (a : Fin N) (τ : ℝ) : Circle :=
  Circle.exp (2 * Real.pi * ((a.val + τ) / N))

theorem natCast_pos : (0 : ℝ) < N :=
  Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))

/-- The steps of natural numbers. -/
theorem onStep_natCast (i : ℕ) (τ : ℝ) :
    onStep N (i : Fin N) τ = Circle.exp (2 * Real.pi * ((i + τ) / N)) := by
  obtain ⟨q, hq⟩ : ∃ q, i % N + N * q = i := ⟨i / N, Nat.mod_add_div i N⟩
  refine Circle.exp_eq_exp.2 ⟨-(q : ℤ), ?_⟩
  have h : ((i % N : ℕ) : ℝ) + (N : ℝ) * q = i := by exact_mod_cast hq
  have hN := (natCast_pos N).ne'
  rw [Fin.val_natCast, ← h]
  push_cast
  field_simp
  ring

/-- A step ends where the next one begins. -/
theorem onStep_succ (a : Fin N) : onStep N (a + 1) 0 = onStep N a 1 := by
  conv_lhs => rw [show a + 1 = ((a.val + 1 : ℕ) : Fin N) by simp]
  rw [onStep_natCast, onStep]
  push_cast
  ring_nf

/-- The steps reflect. -/
theorem onStep_neg (a : Fin N) (τ : ℝ) : onStep N (-(a + 1)) (1 - τ) = (onStep N a τ)⁻¹ := by
  have ha : a.val + 1 ≤ N := a.2
  have h : -(a + 1) = ((N - (a.val + 1) : ℕ) : Fin N) := by
    rw [neg_eq_iff_add_eq_zero]
    have : a + 1 = ((a.val + 1 : ℕ) : Fin N) := by simp
    rw [this, ← Nat.cast_add, Nat.add_sub_cancel' ha, Fin.natCast_self]
  rw [h, onStep_natCast, onStep, ← Circle.exp_neg]
  refine Circle.exp_eq_exp.2 ⟨1, ?_⟩
  have hN := (natCast_pos N).ne'
  rw [Nat.cast_sub ha]
  push_cast
  field_simp
  ring

variable {N} (hN : 3 ≤ N)

include hN in
theorem succ_ne (a : Fin N) : a ≠ a + 1 := by
  intro h
  have h2 := congrArg Fin.val (add_left_cancel (h.symm.trans (add_zero a).symm) : (1 : Fin N) = 0)
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega), Fin.val_zero] at h2
  exact one_ne_zero h2

include hN in
theorem succ_succ_ne (a : Fin N) : a + 1 + 1 ≠ a := by
  intro h
  have h2 : (1 + 1 : Fin N) = 0 := add_left_cancel (a := a) (by rw [← add_assoc, h, add_zero])
  have h3 := congrArg Fin.val h2
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mod_eq_of_lt (by omega),
    Fin.val_zero] at h3
  omega

theorem mem_faces (a : Fin N) : {a, a + 1} ∈ (cycle N).faces :=
  ⟨Finset.insert_nonempty _ _, a, subset_rfl⟩

/-- The point at parameter `τ` of the `a`-th edge. -/
def edgeAt (a : Fin N) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) : (cycle N).stdRealization :=
  ⟨edgePoint a (a + 1) τ,
    closedFace_subset_realization _ (mem_faces a) (edgePoint_mem_closedFace a (a + 1) hτ)⟩

include hN in
/-- Every point lies on one edge, before its end. -/
theorem exists_rep (y : (cycle N).stdRealization) :
    ∃ a τ, τ ∈ Ico (0 : ℝ) 1 ∧ (y : Fin N → ℝ) = edgePoint a (a + 1) τ := by
  obtain ⟨s, ⟨hs, a, ha⟩, hy⟩ := mem_iUnion₂.1 y.2
  obtain ⟨h, h0, h1⟩ := eq_edgePoint_of_mem_closedFace (succ_ne hN a) (closedFace_mono ha hy)
  rcases h1.lt_or_eq with h1 | h1
  · exact ⟨a, _, ⟨h0, h1⟩, h⟩
  · refine ⟨a + 1, 0, ⟨le_rfl, one_pos⟩, ?_⟩
    rw [h, h1]
    simp [edgePoint]

include hN in
/-- Only one edge. -/
theorem rep_unique {a b : Fin N} {τ σ' : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1) (hσ : σ' ∈ Ico (0 : ℝ) 1)
    (h : edgePoint a (a + 1) τ = edgePoint b (b + 1) σ') : a = b ∧ τ = σ' := by
  have key : ∀ {a b : Fin N} {τ σ' : ℝ}, τ < 1 → edgePoint a (a + 1) τ = edgePoint b (b + 1) σ' →
      a = b ∨ a = b + 1 := fun {a b τ σ'} h1 h => by
    by_contra hne
    push Not at hne
    have h2 := congrFun h a
    simp [edgePoint_apply, (succ_ne hN a), hne.1, hne.2] at h2
    linarith
  rcases key hτ.2 h with rfl | rfl
  · refine ⟨rfl, ?_⟩
    have h2 := congrFun h (a + 1)
    rwa [edgePoint_apply_right (succ_ne hN a), edgePoint_apply_right (succ_ne hN a)] at h2
  · rcases key hσ.2 h.symm with h3 | h3
    · exact absurd h3 (succ_ne hN b)
    · exact absurd h3.symm (succ_succ_ne hN b)

/-- The point of the circle of a point of the cycle. -/
def toCircle (y : (cycle N).stdRealization) : Circle :=
  onStep N (exists_rep hN y).choose (exists_rep hN y).choose_spec.choose

theorem toCircle_edgeAt (a : Fin N) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    toCircle hN (edgeAt a τ hτ) = onStep N a τ := by
  obtain ⟨hI, he⟩ := (exists_rep hN (edgeAt a τ hτ)).choose_spec.choose_spec
  rcases hτ.2.lt_or_eq with h1 | h1
  · obtain ⟨ha, hb⟩ := rep_unique hN hI ⟨hτ.1, h1⟩ he.symm
    rw [toCircle, hb, ha]
  · obtain ⟨ha, hb⟩ := rep_unique hN (b := a + 1) hI ⟨le_rfl, one_pos⟩
      (he.symm.trans (by simp [edgeAt, edgePoint, h1]))
    rw [toCircle, hb, ha, h1, onStep_succ]

theorem bijective_toCircle : Bijective (toCircle hN) := by
  have hN' := natCast_pos N
  refine ⟨fun y y' h => ?_, fun z => ?_⟩
  · obtain ⟨hI, he⟩ := (exists_rep hN y).choose_spec.choose_spec
    obtain ⟨hI', he'⟩ := (exists_rep hN y').choose_spec.choose_spec
    set a := (exists_rep hN y).choose
    set b := (exists_rep hN y').choose
    set τ := (exists_rep hN y).choose_spec.choose
    set σ' := (exists_rep hN y').choose_spec.choose
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h : onStep N a τ = onStep N b σ')
    have hm' : (a.val : ℝ) + τ = b.val + σ' + m * N := by
      field_simp at hm
      nlinarith [hm, Real.pi_pos]
    have ha : (a.val : ℝ) + 1 ≤ N := by exact_mod_cast a.2
    have hb : (b.val : ℝ) + 1 ≤ N := by exact_mod_cast b.2
    have ha0 : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg _
    have hb0 : (0 : ℝ) ≤ (b.val : ℝ) := Nat.cast_nonneg _
    have hm0 : m = 0 := by
      have h1 : (m : ℝ) < 1 := by nlinarith [hI.1, hI.2, hI'.1, hI'.2]
      have h2 : (-1 : ℝ) < m := by nlinarith [hI.1, hI.2, hI'.1, hI'.2]
      have h1' : m < 1 := by exact_mod_cast h1
      have h2' : -1 < m := by exact_mod_cast h2
      omega
    rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm'
    have hab : a = b := by
      refine Fin.ext ?_
      have h1 : (a.val : ℝ) < b.val + 1 := by linarith [hI.1, hI'.2]
      have h2 : (b.val : ℝ) < a.val + 1 := by linarith [hI'.1, hI.2]
      have h1' : a.val < b.val + 1 := by exact_mod_cast h1
      have h2' : b.val < a.val + 1 := by exact_mod_cast h2
      omega
    have hτσ : τ = σ' := by rw [hab] at hm'; linarith
    exact Subtype.ext (he.trans
      ((congrArg₂ (fun a τ => edgePoint a (a + 1) τ) hab hτσ).trans he'.symm))
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    set x := (N : ℝ) * Int.fract (θ / (2 * Real.pi))
    have hx0 : 0 ≤ x := mul_nonneg hN'.le (Int.fract_nonneg _)
    have hx1 : x < N := mul_lt_of_lt_one_right hN' (Int.fract_lt_one _)
    have ha : ⌊x⌋₊ < N := (Nat.floor_lt hx0).2 hx1
    have hτ : x - ⌊x⌋₊ ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [Nat.floor_le hx0], by linarith [Nat.lt_floor_add_one x]⟩
    refine ⟨edgeAt ⟨_, ha⟩ _ hτ, ?_⟩
    rw [toCircle_edgeAt, onStep]
    refine Circle.exp_eq_exp.2 ⟨-⌊θ / (2 * Real.pi)⌋, ?_⟩
    simp only [x]
    rw [show Int.fract (θ / (2 * Real.pi)) = θ / (2 * Real.pi) - ⌊θ / (2 * Real.pi)⌋ from rfl]
    field_simp
    push_cast
    ring

theorem continuous_toCircle : Continuous (toCircle hN) := by
  let f : Fin N → Set (cycle N).stdRealization :=
    fun a => Subtype.val ⁻¹' closedFace ({a, a + 1} : Finset (Fin N))
  refine (locallyFinite_of_finite f).continuous ?_
    (fun a => (isClosed_closedFace _).preimage continuous_subtype_val) fun a => ?_
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨a, τ, hτ, h⟩ := exists_rep hN y
    refine mem_iUnion.2 ⟨a, ?_⟩
    show (y : Fin N → ℝ) ∈ closedFace _
    rw [h]
    exact edgePoint_mem_closedFace a (a + 1) (Ico_subset_Icc_self hτ)
  · have hg : Continuous fun y : (cycle N).stdRealization =>
        onStep N a ((y : Fin N → ℝ) (a + 1)) := by
      unfold onStep
      have hc : Continuous fun y : (cycle N).stdRealization => (y : Fin N → ℝ) (a + 1) :=
        (continuous_apply _).comp continuous_subtype_val
      exact Circle.exp.continuous.comp
        (((continuous_const.add hc).div_const _).const_mul _)
    refine hg.continuousOn.congr fun y hy => ?_
    obtain ⟨h, hI⟩ := eq_edgePoint_of_mem_closedFace (succ_ne hN a) hy
    exact (congrArg (toCircle hN) (Subtype.ext h : y = edgeAt a _ hI)).trans
      (toCircle_edgeAt hN a hI)

/-- The cycle is the circle. -/
def homeomorph : (cycle N).stdRealization ≃ₜ Circle :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (bijective_toCircle hN))
    (continuous_toCircle hN)

theorem homeomorph_edgeAt (a : Fin N) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    homeomorph hN (edgeAt a τ hτ) = onStep N a τ :=
  toCircle_edgeAt hN a hτ

/-- The triangulation of the circle. -/
abbrev triangulation : TriangulationB circle.carrier :=
  TriangulationB.ofHomeomorph (cycle N) (homeomorph hN)

omit [NeZero N] in
theorem contMDiff_onStep (a : Fin N) : ContMDiff 𝓘(ℝ) (𝓡 1) 1 (onStep N a) :=
  contMDiff_circleExp.comp (ContDiff.contMDiff
    (by fun_prop : ContDiff ℝ 1 fun t : ℝ => 2 * Real.pi * (((a.val : ℝ) + t) / N)))

/-- The steps are regular. -/
theorem injective_mfderiv_onStep (a : Fin N) (t : ℝ) :
    Injective (mfderiv 𝓘(ℝ) (𝓡 1) (onStep N a) t) := by
  let A : ℝ → ℝ := fun t => 2 * Real.pi * (((a.val : ℝ) + t) / N)
  let c : ℝ := 2 * Real.pi * (1 / (N : ℝ))
  have hA : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) A t (ContinuousLinearMap.toSpanSingleton ℝ c) :=
    ((((hasDerivAt_id t).const_add (a.val : ℝ)).div_const (N : ℝ)).const_mul
      (2 * Real.pi)).hasFDerivAt.hasMFDerivAt
  have hE := Manifold.isLocalDiffeomorph_circleExp (n := 1) (A t)
  show Injective (mfderiv 𝓘(ℝ) (𝓡 1) (Circle.exp ∘ A) t)
  rw [mfderiv_comp t (hE.mdifferentiableAt one_ne_zero) hA.mdifferentiableAt, hA.mfderiv,
    ← hE.mfderivToContinuousLinearEquiv_coe one_ne_zero]
  intro (x : ℝ) (y : ℝ) he
  have h2 := (hE.mfderivToContinuousLinearEquiv one_ne_zero).injective he
  have hN := natCast_pos N
  exact mul_right_cancel₀ (b := c) (by positivity) (h2 : x * c = y * c)

include hN in
/-- Along an edge the parametrisation is regular. -/
theorem eq_zero_of_deriv (a : Fin N) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (L : TangentSpace 𝓘(ℝ, Fin N → ℝ) (edgePoint a (a + 1) τ) →L[ℝ]
      TangentSpace (𝓡 1) (onStep N a (edgePoint a (a + 1) τ (a + 1))))
    (hL : HasMFDerivWithinAt 𝓘(ℝ, Fin N → ℝ) (𝓡 1) (fun w => onStep N a (w (a + 1)))
      (closedFace ({a, a + 1} : Finset _)) (edgePoint a (a + 1) τ) L)
    (v : Fin N → ℝ) (hv : ∀ i, i ∉ ({a, a + 1} : Finset (Fin N)) → v i = 0)
    (hsum : ∑ i, v i = 0) (hLv : L v = 0) : v = 0 := by
  have hva : v a = -v (a + 1) := by
    rw [Fintype.sum_eq_add a (a + 1) (succ_ne hN a) fun w hw => hv w (by simpa using hw)] at hsum
    linarith
  let d : Fin N → ℝ := Pi.single (a + 1) 1 - Pi.single a 1
  have hvd : v = v (a + 1) • d := funext fun w => by
    by_cases hwa : w = a
    · subst hwa; simp [d, succ_ne hN w, hva]
    by_cases hwb : w = a + 1
    · subst hwb; simp [d, (succ_ne hN a).symm]
    simp [d, hwa, hwb, hv w (by simp [hwa, hwb])]
  rcases eq_or_ne (v (a + 1)) 0 with h0 | h0
  · rw [hvd, h0, zero_smul]
  have hcd : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ, Fin N → ℝ) (edgePoint a (a + 1)) (Icc 0 1) τ
      (ContinuousLinearMap.toSpanSingleton ℝ d) :=
    (hasDerivAt_edgePoint a (a + 1) τ).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
  have hcomp := hL.comp τ hcd fun t ht => edgePoint_mem_closedFace a (a + 1) ht
  have hgc : ((fun w : Fin N → ℝ => onStep N a (w (a + 1))) ∘ edgePoint a (a + 1)) = onStep N a :=
    funext fun t => congrArg (onStep N a) (edgePoint_apply_right (succ_ne hN a) t)
  rw [hgc] at hcomp
  have heq := (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
    (uniqueDiffOn_Icc zero_lt_one τ hτ)).eq hcomp
    (((contMDiff_onStep a).mdifferentiableAt one_ne_zero).hasMFDerivAt.hasMFDerivWithinAt)
  have hLd : L d = mfderiv 𝓘(ℝ) (𝓡 1) (onStep N a) τ (1 : ℝ) := by
    refine Eq.trans ?_ (congrArg (fun M : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) => M 1) heq)
    show L d = L ((1 : ℝ) • d)
    rw [one_smul]
  have h2 : v (a + 1) • L d = 0 :=
    (map_smul L (v (a + 1)) d).symm.trans ((congrArg L hvd).symm.trans hLv)
  exact absurd (injective_mfderiv_onStep a τ
    ((hLd.symm.trans ((smul_eq_zero.1 h2).resolve_left h0)).trans (map_zero _).symm))
      (one_ne_zero (α := ℝ))

include hN in
/-- The parametrisations of the simplices are of class `C¹` and regular. -/
theorem exists_chart (s : Finset (Fin N)) (hs : s ∈ (cycle N).faces) :
    ∃ g : (Fin N → ℝ) → Circle,
      (∀ y : (cycle N).stdRealization, (y : Fin N → ℝ) ∈ closedFace s → g y = homeomorph hN y) ∧
      ContMDiffOn 𝓘(ℝ, Fin N → ℝ) (𝓡 1) 1 g (closedFace s) ∧
      ∀ y ∈ closedFace s, ∀ L, HasMFDerivWithinAt 𝓘(ℝ, Fin N → ℝ) (𝓡 1) g (closedFace s) y L →
        ∀ v : Fin N → ℝ, (∀ i, i ∉ s → v i = 0) → ∑ i, v i = 0 → L v = 0 → v = 0 := by
  obtain ⟨hne, a, ha⟩ := hs
  have hproj : ContMDiff 𝓘(ℝ, Fin N → ℝ) 𝓘(ℝ) 1 fun w : Fin N → ℝ => w (a + 1) :=
    (contDiff_apply ℝ ℝ (a + 1)).contMDiff
  refine ⟨fun w => onStep N a (w (a + 1)), fun y hy => ?_,
    ((contMDiff_onStep a).comp hproj).contMDiffOn, ?_⟩
  · obtain ⟨h, hI⟩ := eq_edgePoint_of_mem_closedFace (succ_ne hN a) (closedFace_mono ha hy)
    exact ((congrArg (homeomorph hN) (Subtype.ext h : y = edgeAt a _ hI)).trans
      (homeomorph_edgeAt hN a hI)).symm
  · intro y hy L hL v hv hsum hLv
    by_cases hcard : s = {a, a + 1}
    · subst hcard
      obtain ⟨hy', hI⟩ := eq_edgePoint_of_mem_closedFace (succ_ne hN a) hy
      obtain ⟨τ, hτ, rfl⟩ : ∃ τ, τ ∈ Icc (0 : ℝ) 1 ∧ y = edgePoint a (a + 1) τ := ⟨_, hI, hy'⟩
      exact eq_zero_of_deriv hN a hτ L hL v hv hsum hLv
    · -- a single vertex has no direction
      have h : a ∉ s ∨ a + 1 ∉ s := by
        by_contra h
        push Not at h
        exact hcard (ha.antisymm (Finset.insert_subset h.1 (Finset.singleton_subset_iff.2 h.2)))
      have hvs : ∀ w, w ∉ ({a, a + 1} : Finset (Fin N)) → v w = 0 :=
        fun w hw => hv w fun h => hw (ha h)
      have hsum' := hsum
      rw [Fintype.sum_eq_add a (a + 1) (succ_ne hN a) fun w hw => hvs w (by simpa using hw)]
        at hsum'
      funext w
      by_cases hwa : w = a
      · subst hwa
        rcases h with h | h
        · exact hv w h
        · rwa [hv _ h, add_zero] at hsum'
      by_cases hwb : w = a + 1
      · subst hwb
        rcases h with h | h
        · rwa [hv _ h, zero_add] at hsum'
        · exact hv _ h
      exact hvs w (by simp [hwa, hwb])

theorem isOfClass_triangulation : (triangulation hN).IsOfClass (𝓡 1) 1 :=
  ⟨le_rfl, exists_chart hN⟩

theorem simplex_zero : (triangulation hN).simplex {(0 : Fin N)} = {(1 : Circle)} := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hp : homeomorph hN (edgeAt 0 0 h0) = 1 := by
    rw [homeomorph_edgeAt, onStep]
    simp
  ext z
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    have hy' : (y : Fin N → ℝ) = Pi.single (0 : Fin N) 1 := funext fun w => by
      have h := hy.1.2
      rw [Fintype.sum_eq_single (0 : Fin N) fun i hi => hy.2 i (by simpa using hi)] at h
      by_cases hw : w = 0
      · subst hw; simpa using h
      · rw [hy.2 w (by simpa using hw), Pi.single_eq_of_ne hw]
    exact (congrArg (homeomorph hN) (Subtype.ext (hy'.trans (by simp [edgeAt, edgePoint])) :
      y = edgeAt 0 0 h0)).trans hp
  · rintro rfl
    refine ⟨edgeAt 0 0 h0, ?_, hp⟩
    show edgePoint (0 : Fin N) (0 + 1) 0 ∈ closedFace {(0 : Fin N)}
    rw [show edgePoint (0 : Fin N) (0 + 1) 0 = Pi.single (0 : Fin N) 1 by simp [edgePoint]]
    exact single_mem_closedFace (Finset.mem_singleton_self _)

theorem reflTransGen (u x : Fin N) :
    ReflTransGen (fun a b => {a, b} ∈ (cycle N).faces) u x := by
  have h0 : ∀ i : ℕ, ReflTransGen (fun a b => {a, b} ∈ (cycle N).faces) u (u + (i : Fin N)) := by
    intro i
    induction i with
    | zero => rw [Nat.cast_zero, add_zero]
    | succ i ih =>
      refine ih.tail ?_
      rw [Nat.cast_succ, ← add_assoc]
      exact mem_faces _
  simpa using h0 (x - u).val

/-- Inversion maps the steps to the steps. -/
def negIso : EndIso (triangulation hN) (triangulation hN) (Inv.inv : Circle → Circle) where
  e := Equiv.neg (Fin N)
  mem_iff s := by
    classical
    have key : ∀ t ∈ (cycle N).faces, t.image (Equiv.neg (Fin N)) ∈ (cycle N).faces := by
      rintro t ⟨hne, a, ha⟩
      refine ⟨hne.image _, -(a + 1), (Finset.image_subset_image ha).trans ?_⟩
      rw [Finset.image_insert, Finset.image_singleton, Finset.pair_comm]
      simp
    refine ⟨fun h => ?_, key s⟩
    have h2 := key _ h
    rwa [Finset.image_image, show (Equiv.neg (Fin N) ∘ Equiv.neg (Fin N) : Fin N → Fin N) = id
      from funext fun v => by simp, Finset.image_id] at h2
  apply y y' h := by
    obtain ⟨a, τ, hτ, he⟩ := exists_rep hN y
    have hI : τ ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hτ
    have hI' : 1 - τ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hI.2], by linarith [hI.1]⟩
    have hy' : (y' : Fin N → ℝ) = edgePoint (-(a + 1)) (-(a + 1) + 1) (1 - τ) := by
      funext w
      have hw := h (-w)
      simp only [Equiv.neg_apply, neg_neg] at hw
      refine hw.trans ?_
      rw [show -(a + 1) + 1 = -a by simp, edgePoint_one_sub, he, edgePoint_apply, edgePoint_apply]
      simp [Pi.single_apply, neg_eq_iff_eq_neg]
    show homeomorph hN y' = (homeomorph hN y)⁻¹
    rw [(Subtype.ext hy' : y' = edgeAt (-(a + 1)) _ hI'), homeomorph_edgeAt,
      (Subtype.ext he : y = edgeAt a τ hI), homeomorph_edgeAt, onStep_neg]

end SteppedCircle

open SteppedCircle

/-- **The circle in `N` equal steps**, marked at `1`. -/
def steppedCircle (N : ℕ) [NeZero N] (hN : 3 ≤ N) : MarkedCurve circle where
  triangulation := SteppedCircle.triangulation hN
  isOfClass := isOfClass_triangulation hN
  Letter := PUnit
  point _ := (1 : Circle)
  mark _ := (0 : Fin N)
  simplex_mark _ := simplex_zero hN
  letter _ := ⟨⟩
  letter_mark _ := rfl
  letter_eq _ _ _ := rfl
  connected u x _ := SteppedCircle.reflTransGen u x

variable {N : ℕ} [NeZero N] (hN : 3 ≤ N)

instance : Unique (steppedCircle N hN).Letter := inferInstanceAs (Unique PUnit)

theorem steppedCircle_point (j : (steppedCircle N hN).Letter) :
    (steppedCircle N hN).point j = (1 : Circle) :=
  rfl

/-- **The edges of the stepped circle.** -/
theorem steppedCircle_apply (a : Fin N) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hy) :
    (steppedCircle N hN).triangulation.toHomeomorph
        ⟨Pi.single a (1 - s) + Pi.single (a + 1) s, hy⟩ =
      Circle.exp (2 * Real.pi * ((a.val + s) / N)) := by
  refine (congrArg (homeomorph hN) (Subtype.ext ?_ : _ = edgeAt a s hs)).trans
    (homeomorph_edgeAt hN a hs)
  show Pi.single a (1 - s) + Pi.single (a + 1) s = edgePoint a (a + 1) s
  simp [edgePoint, ← Pi.single_smul']

/-- The faces of the stepped circle. -/
theorem mem_steppedCircle_faces {s : Finset (Fin N)} :
    s ∈ (steppedCircle N hN).triangulation.faces ↔ s.Nonempty ∧ ∃ a, s ⊆ {a, a + 1} :=
  Iff.rfl

/-- **The stepped circle is symmetric**: inversion carries it to itself. -/
def steppedCircleInv :
    MarkedCurve.Correspondence (steppedCircle N hN) (steppedCircle N hN)
      (Inv.inv : Circle → Circle) where
  ends := negIso hN
  letters := Equiv.refl _
  letter_eq _ := rfl
  mark_eq _ := by
    show (0 : Fin N) = -0
    rw [neg_zero]

/-- **A symmetric marked circle with one letter at `1`.** -/
theorem exists_symmetric_markedCircle :
    ∃ A₀ : MarkedCurve circle, Nonempty (Unique A₀.Letter) ∧ (∀ j, A₀.point j = (1 : Circle)) ∧
      Nonempty (MarkedCurve.Correspondence A₀ A₀ (Inv.inv : Circle → Circle)) :=
  ⟨steppedCircle 3 le_rfl, ⟨inferInstance⟩, fun _ => rfl, ⟨steppedCircleInv le_rfl⟩⟩

end ShortProofs.TuraevViroExtended.Pieces

end
