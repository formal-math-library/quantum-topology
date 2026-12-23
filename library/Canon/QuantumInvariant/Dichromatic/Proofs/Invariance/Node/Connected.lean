/-
Connected levels along the moves of nodes.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.NodeValue

/-!
# Connected levels along moves

A node with a value has a connected level, the level of a surgery on the sphere, and a move
between regular nodes carries the connectedness of the level backwards.  Only the birth of a pair
of indices one and two changes the level, inside a ball in which the old level is a graph over
space.

## Main results

* `HandleCalculus.HasNodeValue.isConnected_level`
* `HandleCalculus.isConnected_level_of_isMove`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Metric
open scoped Manifold ContDiff Topology
open Canon (SimpleClass SphereThree)

namespace HandleCalculus

universe w v u

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The zero set of `birthFlat` in a ball about zero is connected: it is a graph over space and
shrinks to zero along rays. -/
theorem isPreconnected_birthFlat_eq_zero (R : ℝ) :
    IsPreconnected {q : E4 | Cerf.birthFlat q = 0 ∧ ‖q‖ ≤ R} := by
  refine isPreconnected_of_forall 0 fun q ⟨hq, hR⟩ => ?_
  -- the first coordinate solves a monotone cubic equation
  let f : ℝ → ℝ := fun x => x ^ 3 / 3 + x
  have hmono : StrictMono f := by
    refine strictMono_of_deriv_pos fun x => ?_
    have : HasDerivAt f ((3 * x ^ 2) / 3 + 1) x :=
      (((hasDerivAt_pow 3 x).div_const 3).add (hasDerivAt_id x)).congr_deriv (by simp)
    rw [this.deriv]
    positivity
  have hsurj : Surjective f := by
    refine (by fun_prop : Continuous f).surjective ?_ ?_
    · exact Filter.tendsto_atTop_mono' _ (Filter.eventually_ge_atTop 0 |>.mono fun x hx =>
        (le_add_of_nonneg_left (by positivity) : x ≤ f x)) Filter.tendsto_id
    · exact Filter.tendsto_atBot_mono' _ (Filter.eventually_le_atBot 0 |>.mono fun x hx =>
        (add_le_of_nonpos_left (by nlinarith [sq_nonneg x]) : f x ≤ x)) Filter.tendsto_id
  let F : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective f hmono hsurj
  let g : ℝ → ℝ := fun s => F.symm (s ^ 2 * f (q 0))
  let γ : ℝ → E4 := fun s =>
    WithLp.toLp 2 (fun i : Fin 4 => if i = 0 then g s else s * q i)
  have hF : ∀ y, f (F.symm y) = y := fun y => F.apply_symm_apply y
  have hg : ∀ s ∈ Icc (0 : ℝ) 1, |g s| ≤ |q 0| := fun s hs => by
    have h2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have h0 : (0 : ℝ) ≤ s ^ 2 := sq_nonneg s
    have hA1 := mul_nonneg (sub_nonneg.2 h2) (abs_nonneg (q 0))
    have hA3 := mul_nonneg (sub_nonneg.2 h2) (pow_nonneg (abs_nonneg (q 0)) 3)
    have hB1 := mul_nonneg h0 (abs_nonneg (q 0))
    have hB3 := mul_nonneg h0 (pow_nonneg (abs_nonneg (q 0)) 3)
    rw [abs_le]
    constructor <;> refine hmono.le_iff_le.1 ?_ <;> rw [hF]
    · rcases abs_cases (q 0) with ⟨he, hs0⟩ | ⟨he, hs0⟩ <;> rw [he] at hA1 hA3 hB1 hB3 ⊢ <;>
        simp only [f] <;> nlinarith
    · rcases abs_cases (q 0) with ⟨he, hs0⟩ | ⟨he, hs0⟩ <;> rw [he] at hA1 hA3 hB1 hB3 ⊢ <;>
        simp only [f] <;> nlinarith
  have hcont : Continuous γ := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    by_cases hi : i = 0
    · simp only [hi, if_true]
      exact F.symm.continuous.comp (by fun_prop)
    · simp only [hi, if_false]
      fun_prop
  refine ⟨γ '' Icc (0 : ℝ) 1, ?_, ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩,
    ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩, isPreconnected_Icc.image γ hcont.continuousOn⟩
  · rintro _ ⟨s, hs, rfl⟩
    have h := hF (s ^ 2 * f (q 0))
    refine ⟨?_, ?_⟩
    · simp [Cerf.birthFlat, γ, g, f] at hq h ⊢
      linear_combination h + s ^ 2 * hq
    · refine le_trans ?_ hR
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [Real.norm_eq_abs, sq_abs]
      by_cases hi : i = 0
      · subst hi
        simpa [γ] using sq_le_sq.2 (hg s hs)
      · simp only [γ, hi, if_false]
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hs.1, hs.2])
  · ext i
    by_cases hi : i = 0
    · subst hi
      simpa [γ, g, f] using hmono.injective ((hF 0).trans (by simp [f] : (0 : ℝ) = f 0))
    · simp [γ, hi]
  · ext i
    by_cases hi : i = 0
    · subst hi
      simpa [γ, g] using hmono.injective (hF (f (q 0)))
    · simp [γ, hi]

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [Canon.HasScalarEnd_o k (𝟙_ C)] [Fintype (SimpleClass C)]
  [∀ s : SimpleClass C, Canon.HasScalarEnd_o k s.rep]

/-- A node with a value has a connected level. -/
theorem HasNodeValue.isConnected_level {u : SimpleClass C → k} {c r : k} {N : Cerf.Node M}
    {o : Manifold.Orientation (𝓡 4) M} {z : k} (h : HasNodeValue u c r N o z) :
    IsConnected N.level := by
  obtain ⟨Y, j, T, F, K, e, hj, -, ⟨-, τ, ψ, σ, -, g, -⟩, -⟩ := h
  have := g.connectedSpace
  rw [← hj.2.2.1, ← image_univ]
  exact isConnected_univ.image j hj.1.continuous.continuousOn

omit [IsManifold (𝓡 4) ∞ M] in
/-- A birth of a pair of indices one and two carries connected levels backwards. -/
theorem isConnected_level_of_isBirthOneTwo [T2Space M] {N N' : Cerf.Node M}
    (hN : N.IsRegular) (h : N.IsBirthOneTwo N')
    (hc : IsConnected N'.level) : IsConnected N.level := by
  obtain ⟨e, ψ, a, ha, -, hball, hcut, hout, -⟩ := h
  -- the piece of the old level in the ball
  set B : Set E4 := {q | Cerf.birthFlat q = 0 ∧ ‖q‖ ≤ 128}
  have hB : B ⊆ closedBall 0 128 := fun q hq => mem_closedBall_zero_iff.2 hq.2
  have hsymm : ContinuousOn ψ.symm (closedBall 0 128) := ψ.continuousOn_symm.mono hball
  set Z : Set M := ψ.symm '' B
  have hZ : IsPreconnected Z :=
    (isPreconnected_birthFlat_eq_zero 128).image _ (hsymm.mono hB)
  have hZN : Z ⊆ N.level := by
    rintro _ ⟨q, hq, rfl⟩
    show N.cut _ = 0
    rw [(hcut _ (ψ.map_target (hball (hB hq)))).1, ψ.right_inv (hball (hB hq)), hq.1, mul_zero]
  have h00 : Cerf.birthFlat 0 = 0 := by simp [Cerf.birthFlat]
  have hne : (N.level).Nonempty :=
    ⟨ψ.symm 0, hZN ⟨0, ⟨h00, by simp⟩, rfl⟩⟩
  -- off the ball the two levels agree
  set Q : Set M := ψ.symm '' closedBall 0 46
  have hQ : IsClosed Q :=
    ((isCompact_closedBall (0 : E4) 46).image_of_continuousOn
      (hsymm.mono (closedBall_subset_closedBall (by norm_num)))).isClosed
  have hoff : ∀ x ∉ Q, N'.cut x = N.cut x := fun x hx => by
    by_cases hs : x ∈ ψ.source
    · have hlt : 46 < ‖ψ x‖ := by
        by_contra hle
        exact hx ⟨ψ x, mem_closedBall_zero_iff.2 (not_lt.1 hle), ψ.left_inv hs⟩
      have hcutoff : Cerf.birthCutoff (ψ x) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by nlinarith)
      rw [(hcut x hs).1, (hcut x hs).2]
      simp [Cerf.birthHeight, hcutoff]
    · exact hout x hs
  refine ⟨hne, fun U V hU hV hsub hUne hVne => ?_⟩
  -- disjoint open pieces would divide the new level too
  by_contra hUV
  have hdis : ∀ x ∈ N.level, x ∈ U → x ∉ V := fun x hx hu hv => hUV ⟨x, hx, hu, hv⟩
  have key : ∀ U V : Set M, IsOpen U → IsOpen V → N.level ⊆ U ∪ V →
      (∀ x ∈ N.level, x ∈ U → x ∉ V) → Z ⊆ U → (N.level ∩ V).Nonempty → False := by
    intro U V hU hV hsub hdis hZU hVne
    have hQV : ∀ x ∈ N.level, x ∈ V → x ∉ Q := by
      rintro _ hx hv ⟨q, hq, rfl⟩
      have hqt : q ∈ closedBall (0 : E4) 128 := closedBall_subset_closedBall (by norm_num) hq
      refine hdis _ hx (hZU ⟨q, ⟨?_, mem_closedBall_zero_iff.1 hqt⟩, rfl⟩) hv
      have h0 : N.cut (ψ.symm q) = 0 := hx
      rw [(hcut _ (ψ.map_target (hball hqt))).1, ψ.right_inv (hball hqt)] at h0
      exact (mul_eq_zero.1 h0).resolve_left ha.ne'
    have hA : IsClosed (N.level ∩ Vᶜ) :=
      (isClosed_eq hN.contMDiff_cut.continuous continuous_const).inter hV.isClosed_compl
    have hA' : IsClosed (N.level ∩ Uᶜ) :=
      (isClosed_eq hN.contMDiff_cut.continuous continuous_const).inter hU.isClosed_compl
    -- the open sets dividing the new level
    suffices hs : (N'.level ∩ ((Qᶜ ∩ (N.level ∩ Vᶜ)ᶜ) ∩ (N.level ∩ Uᶜ)ᶜ)).Nonempty by
      obtain ⟨x, hx, hxV, hxV'⟩ := hs
      have hxN : x ∈ N.level := (hoff x hxV.1).symm.trans hx
      rcases hsub hxN with hu | hv
      · exact hxV.2 ⟨hxN, hdis x hxN hu⟩
      · exact hxV' ⟨hxN, fun hu => hdis x hxN hu hv⟩
    refine hc.isPreconnected _ _ (hQ.isOpen_compl.inter hA.isOpen_compl) hA'.isOpen_compl
      ?_ ?_ ?_
    · intro x hx
      by_cases hv : x ∈ N.level ∧ x ∈ V
      · exact .inl ⟨hQV x hv.1 hv.2, fun h' => h'.2 hv.2⟩
      · exact .inr fun h' => hv ⟨h'.1, (hsub h'.1).resolve_left h'.2⟩
    · obtain ⟨x, hx, hv⟩ := hVne
      exact ⟨x, (hoff x (hQV x hx hv)).trans hx, hQV x hx hv, fun h' => h'.2 hv⟩
    · -- the axis meets the sphere of radius 100 in a point of both levels
      obtain ⟨q, hqn, hq⟩ : ∃ q : E4, ‖q‖ = 100 ∧ Cerf.birthFlat q = 0 := by
        refine ⟨WithLp.toLp 2 ![0, Real.sqrt 5000, Real.sqrt 5000, 0], ?_, ?_⟩
        · rw [EuclideanSpace.norm_eq, Real.sqrt_eq_iff_eq_sq (Finset.sum_nonneg fun i _ =>
            sq_nonneg _) (by norm_num)]
          simp [Fin.sum_univ_four]
          norm_num
        · simp [Cerf.birthFlat]
      have hq' : q ∈ closedBall (0 : E4) 128 := mem_closedBall_zero_iff.2 (by linarith)
      have hxQ : ψ.symm q ∉ Q := by
        rintro ⟨q', hq1, e1⟩
        have he := congrArg ψ e1
        rw [ψ.right_inv (hball (closedBall_subset_closedBall (by norm_num) hq1)),
          ψ.right_inv (hball hq')] at he
        have := mem_closedBall_zero_iff.1 hq1
        rw [he] at this
        linarith
      have hxU : ψ.symm q ∈ U := hZU ⟨q, ⟨hq, by linarith⟩, rfl⟩
      have hxN : ψ.symm q ∈ N.level := hZN ⟨q, ⟨hq, by linarith⟩, rfl⟩
      exact ⟨ψ.symm q, (hoff _ hxQ).trans hxN, fun h' => h'.2 hxU⟩
  have hz : ψ.symm 0 ∈ Z := ⟨0, ⟨h00, by simp⟩, rfl⟩
  rcases hsub (hZN hz) with hu | hv
  · refine key U V hU hV hsub hdis (fun x hx => ?_) hVne
    rcases hsub (hZN hx) with h | h
    · exact h
    · exact absurd (hZ U V hU hV (hZN.trans hsub) ⟨_, hz, hu⟩ ⟨x, hx, h⟩)
        fun ⟨y, hy, hy1, hy2⟩ => hdis y (hZN hy) hy1 hy2
  · refine key V U hV hU (union_comm U V ▸ hsub) (fun x hx h1 h2 => hdis x hx h2 h1)
      (fun x hx => ?_) hUne
    rcases hsub (hZN hx) with h | h
    · exact absurd (hZ U V hU hV (hZN.trans hsub) ⟨x, hx, h⟩ ⟨_, hz, hv⟩)
        fun ⟨y, hy, hy1, hy2⟩ => hdis y (hZN hy) hy1 hy2
    · exact h

/-- A move carries connected levels backwards. -/
theorem isConnected_level_of_isMove [T2Space M] {N N' : Cerf.Node M} (h : N.IsMove N')
    (hc : IsConnected N'.level) : IsConnected N.level := by
  obtain ⟨hN, -, ⟨ψ, e, hψ, -, hlevel, -⟩ | h | h | h | h | h⟩ := h
  · obtain ⟨φ, hφ⟩ := Canon.IsIsotopicToIdIn.exists_diffeomorph hψ
    have : N.level = φ.symm '' N'.level := by
      rw [← hlevel, ← hφ, image_image]
      simp
    rw [this]
    exact hc.image _ φ.symm.continuous.continuousOn
  · exact h.2.1 ▸ hc
  · exact h.2.1 ▸ hc
  · exact h.2.1 ▸ hc
  · exact isConnected_level_of_isBirthOneTwo hN h.2 hc
  · exact h.2.1 ▸ hc

end HandleCalculus

end
