import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Homotopy.Lifting

/-!
# Real lifts of circle-valued maps over strips and cells

A map to the circle with a real lift on a set `S` has one on every finite union of strips, each with
two preconnected sides in `S`, in which neighbouring strips share segments from one side to the
other in either order. In particular strips may close up with a twist: the mean of the lifts from
the two sides is a lift up to a sign. A lift then extends over closed cells which meet the set in
preconnected sets and each other only inside it.

## Main results

* `Canon.exists_circleLift_iUnion_strips`
* `Canon.exists_circleLift_union_cells`
-/

open Set Real Function

noncomputable section

namespace Canon

variable {X ι : Type*} [TopologicalSpace X] [Finite ι] {g : X → Circle}

/-- Two lifts on a preconnected set that agree at one point agree on the set. -/
theorem eqOn_of_circleExp_eq {J : Set X} (hJ : IsPreconnected J) {θ θ' : X → ℝ}
    (hθ : ContinuousOn θ J) (hθ' : ContinuousOn θ' J)
    (h : ∀ x ∈ J, Circle.exp (θ x) = Circle.exp (θ' x)) {y : X} (hy : y ∈ J) (hyy : θ y = θ' y) :
    J.EqOn θ θ' :=
  Circle.isCoveringMap_exp.eqOn_of_comp_eqOn hJ hθ hθ' h hy hyy

/-- A lift on a set can be moved by a constant to agree with a given lift on a preconnected part. -/
theorem exists_circleLift_eqOn {P A : Set X} (hAP : A ⊆ P) (hA : IsPreconnected A)
    {L θ : X → ℝ} (hL : ContinuousOn L P) (hLg : ∀ x ∈ P, Circle.exp (L x) = g x)
    (hθ : ContinuousOn θ A) (hθg : ∀ x ∈ A, Circle.exp (θ x) = g x) :
    ∃ L' : X → ℝ, ContinuousOn L' P ∧ (∀ x ∈ P, Circle.exp (L' x) = g x) ∧ A.EqOn L' θ := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨L, hL, hLg, eqOn_empty _ _⟩
  have hexp : Circle.exp (θ a - L a) = 1 := by
    rw [Circle.exp_sub, hθg a ha, hLg a (hAP ha), div_self']
  have hg : ∀ x ∈ P, Circle.exp (L x + (θ a - L a)) = g x := fun x hx => by
    rw [Circle.exp_add, hexp, mul_one, hLg x hx]
  refine ⟨fun x => L x + (θ a - L a), hL.add continuousOn_const, hg, ?_⟩
  exact eqOn_of_circleExp_eq hA ((hL.mono hAP).add continuousOn_const) hθ
    (fun x hx => (hg x (hAP hx)).trans (hθg x hx).symm) ha (add_sub_cancel (L a) (θ a))

/-- A continuous function whose exponential is the square of the map gives a lift. -/
theorem exists_circleLift_of_sq {U : Set X} (hg : ContinuousOn g U) {σ : X → ℝ}
    (hσ : ContinuousOn σ U) (hσg : ∀ x ∈ U, Circle.exp (σ x) = g x * g x) :
    ∃ θ : X → ℝ, ContinuousOn θ U ∧ ∀ x ∈ U, Circle.exp (θ x) = g x := by
  classical
  let d : X → Circle := fun x => g x / Circle.exp (σ x / 2)
  have hd : ContinuousOn d U := hg.div' (Circle.exp.continuous.comp_continuousOn (hσ.div_const 2))
  have hd2 : ∀ x ∈ U, d x = 1 ∨ d x = Circle.exp π := fun x hx => by
    have h1 : ((d x : Circle) : ℂ) ^ 2 = 1 := by
      rw [← Circle.coe_pow]
      have : d x ^ 2 = 1 := by
        rw [div_pow, pow_two, pow_two, ← Circle.exp_add, add_halves, hσg x hx, div_self']
      rw [this, Circle.coe_one]
    rcases sq_eq_one_iff.1 h1 with h | h
    · exact .inl (Circle.ext h)
    · exact .inr (Circle.ext (by rw [h, Circle.coe_exp, Complex.exp_pi_mul_I]))
  have hne : (1 : Circle) ≠ Circle.exp π := fun h => by
    have := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num [Circle.coe_exp, Complex.exp_pi_mul_I] at this
  let θ : X → ℝ := fun x => σ x / 2 + if d x = 1 then 0 else π
  refine ⟨θ, ContinuousOn.add (hσ.div_const 2) fun x hx => ?_, fun x hx => ?_⟩
  · -- near `x` the map `d` keeps its value
    rcases hd2 x hx with h | h
    · have : ∀ᶠ y in nhdsWithin x U, d y ≠ Circle.exp π :=
        (hd x hx).eventually_ne (h.symm ▸ hne)
      refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ (by simp [h])
      filter_upwards [this, self_mem_nhdsWithin] with y hy hyU
      simp [(hd2 y hyU).resolve_right hy]
    · have : ∀ᶠ y in nhdsWithin x U, d y ≠ 1 :=
        (hd x hx).eventually_ne (h.symm ▸ hne.symm)
      refine (continuousWithinAt_const (b := π)).congr_of_eventuallyEq ?_ (by simp [h, hne.symm])
      filter_upwards [this] with y hy
      simp [hy]
  · show Circle.exp (σ x / 2 + _) = g x
    rw [Circle.exp_add]
    rcases hd2 x hx with h | h
    · rw [if_pos h, Circle.exp_zero, mul_one]
      exact (div_eq_one.1 h).symm
    · rw [if_neg (h.symm ▸ hne.symm), ← h]
      exact mul_div_cancel _ _

/-- A map with a lift on `S` has a lift on a union of strips between preconnected parts of `S`. -/
theorem exists_circleLift_iUnion_strips {P A B : ι → Set X}
    (hg : ContinuousOn g (⋃ i, P i)) {S : Set X} {θ : X → ℝ} (hθ : ContinuousOn θ S)
    (hθg : ∀ x ∈ S, Circle.exp (θ x) = g x) (hP : ∀ i, IsClosed (P i))
    (hlift : ∀ i, ∃ L : X → ℝ, ContinuousOn L (P i) ∧ ∀ x ∈ P i, Circle.exp (L x) = g x)
    (hA : ∀ i, IsPreconnected (A i)) (hB : ∀ i, IsPreconnected (B i))
    (hAP : ∀ i, A i ⊆ P i ∩ S) (hBP : ∀ i, B i ⊆ P i ∩ S)
    (hmeet : ∀ i j, ∀ x ∈ P i ∩ P j, ∃ J ⊆ P i ∩ P j, IsPreconnected J ∧ x ∈ J ∧
      ((J ∩ (A i ∩ A j)).Nonempty ∧ (J ∩ (B i ∩ B j)).Nonempty ∨
        (J ∩ (A i ∩ B j)).Nonempty ∧ (J ∩ (B i ∩ A j)).Nonempty)) :
    ∃ θ' : X → ℝ, ContinuousOn θ' (⋃ i, P i) ∧
      ∀ x ∈ ⋃ i, P i, Circle.exp (θ' x) = g x := by
  classical
  have hside : ∀ C : ι → Set X, (∀ i, IsPreconnected (C i)) → (∀ i, C i ⊆ P i ∩ S) →
      ∃ M : ι → X → ℝ, ∀ i, ContinuousOn (M i) (P i) ∧
        (∀ x ∈ P i, Circle.exp (M i x) = g x) ∧ (C i).EqOn (M i) θ := fun C hC hCP => by
    choose L hL hLg using hlift
    exact ⟨_, fun i => (exists_circleLift_eqOn (fun x hx => (hCP i hx).1) (hC i) (hL i) (hLg i)
      (hθ.mono fun x hx => (hCP i hx).2) fun x hx => hθg x (hCP i hx).2).choose_spec⟩
  obtain ⟨MA, hMA⟩ := hside A hA hAP
  obtain ⟨MB, hMB⟩ := hside B hB hBP
  -- on a shared segment the lifts from one point of `S` agree
  have hone : ∀ {i j : ι} {J C C' : Set X} {M M' : X → ℝ}, J ⊆ P i ∩ P j → IsPreconnected J →
      ContinuousOn M (P i) → (∀ x ∈ P i, Circle.exp (M x) = g x) → C.EqOn M θ →
      ContinuousOn M' (P j) → (∀ x ∈ P j, Circle.exp (M' x) = g x) → C'.EqOn M' θ →
      (J ∩ (C ∩ C')).Nonempty → J.EqOn M M' := by
    intro i j J C C' M M' hJ hJc hM hMg hC hM' hM'g hC' ⟨y, hyJ, hyC, hyC'⟩
    exact eqOn_of_circleExp_eq hJc (hM.mono fun x hx => (hJ hx).1)
      (hM'.mono fun x hx => (hJ hx).2)
      (fun x hx => (hMg x (hJ hx).1).trans (hM'g x (hJ hx).2).symm) hyJ
      ((hC hyC).trans (hC' hyC').symm)
  have hagree : ∀ i j, ∀ x ∈ P i ∩ P j, MA i x + MB i x = MA j x + MB j x := fun i j x hx => by
    obtain ⟨J, hJ, hJc, hxJ, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hmeet i j x hx
    · rw [hone hJ hJc (hMA i).1 (hMA i).2.1 (hMA i).2.2 (hMA j).1 (hMA j).2.1 (hMA j).2.2 h1 hxJ,
        hone hJ hJc (hMB i).1 (hMB i).2.1 (hMB i).2.2 (hMB j).1 (hMB j).2.1 (hMB j).2.2 h2 hxJ]
    · rw [hone hJ hJc (hMA i).1 (hMA i).2.1 (hMA i).2.2 (hMB j).1 (hMB j).2.1 (hMB j).2.2 h1 hxJ,
        hone hJ hJc (hMB i).1 (hMB i).2.1 (hMB i).2.2 (hMA j).1 (hMA j).2.1 (hMA j).2.2 h2 hxJ,
        add_comm]
  let σ : X → ℝ := fun x => if h : ∃ i, x ∈ P i then MA h.choose x + MB h.choose x else 0
  have hσ : ∀ i, (P i).EqOn σ fun x => MA i x + MB i x := fun i x hx => by
    have h : ∃ i, x ∈ P i := ⟨i, hx⟩
    simp only [σ, dif_pos h]
    exact hagree _ i x ⟨h.choose_spec, hx⟩
  refine exists_circleLift_of_sq (σ := σ) hg ?_ fun x hx => ?_
  · exact (locallyFinite_of_finite P).continuousOn_iUnion hP fun i =>
      ((hMA i).1.add (hMB i).1).congr (hσ i)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [hσ i hi, Circle.exp_add, (hMA i).2.1 x hi, (hMB i).2.1 x hi]

/-- A lift on a closed set extends over closed cells meeting it in preconnected sets. -/
theorem exists_circleLift_union_cells {U : Set X} (hU : IsClosed U) {θ : X → ℝ}
    (hθ : ContinuousOn θ U) (hθg : ∀ x ∈ U, Circle.exp (θ x) = g x) {Q : ι → Set X}
    (hQ : ∀ i, IsClosed (Q i))
    (hlift : ∀ i, ∃ L : X → ℝ, ContinuousOn L (Q i) ∧ ∀ x ∈ Q i, Circle.exp (L x) = g x)
    (htrace : ∀ i, IsPreconnected (Q i ∩ U)) (hmeet : Pairwise fun i j => Q i ∩ Q j ⊆ U) :
    ∃ θ' : X → ℝ, ContinuousOn θ' (U ∪ ⋃ i, Q i) ∧
      (∀ x ∈ U ∪ ⋃ i, Q i, Circle.exp (θ' x) = g x) ∧ U.EqOn θ' θ := by
  classical
  choose L hL hLg using hlift
  choose M hM hMg hMU using fun i => exists_circleLift_eqOn (inter_subset_left (t := U)) (htrace i)
    (hL i) (hLg i) (hθ.mono inter_subset_right) fun x hx => hθg x hx.2
  let θ' : X → ℝ := fun x =>
    if x ∈ U then θ x else if h : ∃ i, x ∈ Q i then M h.choose x else 0
  have hθU : U.EqOn θ' θ := fun x hx => if_pos hx
  have hθQ : ∀ i, (Q i).EqOn θ' (M i) := fun i x hx => by
    by_cases hxU : x ∈ U
    · rw [hθU hxU, hMU i ⟨hx, hxU⟩]
    · have h : ∃ i, x ∈ Q i := ⟨i, hx⟩
      have heq : h.choose = i := by_contra fun hne => hxU (hmeet hne ⟨h.choose_spec, hx⟩)
      simp only [θ', if_neg hxU, dif_pos h, heq]
  refine ⟨θ', (hθ.congr hθU).union_of_isClosed ?_ hU (isClosed_iUnion_of_finite hQ), ?_, hθU⟩
  · exact (locallyFinite_of_finite Q).continuousOn_iUnion hQ fun i => (hM i).congr (hθQ i)
  · rintro x (hx | hx)
    · rw [hθU hx, hθg x hx]
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rw [hθQ i hi, hMg i x hi]

end Canon

end
