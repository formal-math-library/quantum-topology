import Canon.Other.Proofs.Lemmas.Skein.SpinSign.Alignment

/-!
# Naming the same sheets is an equivalence

Off the link two root charts name the same sheets near a point exactly when the ratio of their
roots is continuous there. On the link the lift that carries one choice to the other is one of the
two odd lifts of the linear map between the derivatives. So the relation is symmetric and
transitive, and it does not see a constant change of sign of the choices.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- A root lift of the identity is the identity up to sign. -/
lemma eq_id_or_eq_neg_id {Q : C(Circle, Circle)} (hQ : ∀ b, Q b ^ 2 = b ^ 2) :
    (∀ b, Q b = b) ∨ ∀ b, Q b = -b := by
  exact eq_or_eq_neg_of_forall_sq_eq Q (.id Circle) hQ

/-- If two families of points of the circle have one square and a ratio with a limit whose value
is attained, they differ near the point by a constant sign. -/
lemma eventually_eq_mul_of_sq_eq {X : Type*} [TopologicalSpace X] {x : X} {u v : X → Circle}
    (hsq : ∀ᶠ y in 𝓝 x, u y ^ 2 = v y ^ 2) (h : ContinuousAt (fun y => u y / v y) x) :
    ∀ᶠ y in 𝓝 x, u y = u x / v x * v y := by
  have h1 : (u x / v x) ^ 2 = 1 := by rw [div_pow, hsq.self_of_nhds, div_self']
  have hne : -(u x / v x) ≠ u x / v x := Circle.neg_ne_self _
  filter_upwards [hsq, h.eventually_ne hne.symm] with y hy hy'
  rcases circle_eq_or_eq_neg (show (u y / v y) ^ 2 = (u x / v x) ^ 2 by
    rw [h1, div_pow, hy, div_self']) with e | e
  · rw [← e, div_mul_cancel]
  · exact absurd e hy'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : FramedLink I M} {c c' c'' : RootChart M} {w : M}

/-- At a point the choice of the one chart is the image of that of the other. -/
lemma root_eq_of_tendsto {Q : C(Circle, Circle)}
    (h : Tendsto (fun y => c.root y * (Q (c'.root y))⁻¹) (𝓝 w) (𝓝 1)) :
    c.root w = Q (c'.root w) :=
  mul_inv_eq_one.1 (tendsto_nhds_unique (tendsto_pure_nhds _ w) (h.mono_left (pure_le_nhds w)))

variable [T2Space M]

/-- Off the link two charts name the same sheets exactly when the ratio of their choices is
continuous. -/
theorem IsRootChart.isCompatible_iff_of_notMem (hc' : IsRootChart L c') (hw' : w ∈ c'.domain)
    (hL : w ∉ L.image) :
    IsCompatible L c c' w ↔ ContinuousAt (fun y => c.root y / c'.root y) w := by
  constructor
  · rintro ⟨Q, hQ, -, h⟩
    have hev : ∀ b : Circle, Q (-b) / -b = Q b / b := fun b => by rw [hQ, neg_div_neg_eq]
    have h2 : Tendsto (fun y => Q (c'.root y) / c'.root y) (𝓝 w)
        (𝓝 (Q (c'.root w) / c'.root w)) :=
      tendsto_even_comp (Φ := fun b => Q b / b)
        (Q.continuous.div' continuous_id).continuousAt hev (hc'.tendsto_root_sq hw' hL)
    have h3 := h.mul h2
    rw [one_mul] at h3
    rw [ContinuousAt, root_eq_of_tendsto h]
    refine h3.congr fun y => ?_
    rw [← div_eq_mul_inv, div_mul_div_cancel]
  · intro h
    refine ⟨⟨fun b => c.root w / c'.root w * b, by fun_prop⟩, fun b => mul_neg _ b,
      fun h' => absurd h' hL, ?_⟩
    have h' := h.tendsto.div_const' (c.root w / c'.root w)
    rw [div_self'] at h'
    refine h'.congr fun y => ?_
    show c.root y / c'.root y / (c.root w / c'.root w) =
      c.root y * (c.root w / c'.root w * c'.root y)⁻¹
    simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]

variable (hE : Module.finrank ℝ E = 3)
include hE

/-- At a point of the link the lift between two compatible charts is an odd lift of the linear
map between their derivatives. -/
theorem IsCompatible.exists_lift (hc : IsRootChart L c) (hc' : IsRootChart L c')
    (hw : w ∈ c.domain) (hw' : w ∈ c'.domain) (hL : w ∈ L.image) (h : IsCompatible L c c' w) :
    ∃ (T : ℂ →L[ℝ] ℂ) (Q : C(Circle, Circle)), Function.Injective T ∧
      c.slope I w = T.comp (c'.slope I w) ∧ (∀ b, Q (-b) = -Q b) ∧
      (∀ b : Circle, Q b ^ 2 = direction (T ((b : ℂ) ^ 2))) ∧
      Tendsto (fun y => c.root y * (Q (c'.root y))⁻¹) (𝓝 w) (𝓝 1) := by
  obtain ⟨T, hT, hAB, -⟩ := hc.exists_aligned hE hc' hw hw' hL
  obtain ⟨Q, hQ, hlift, h⟩ := h
  exact ⟨T, Q, hT, hAB, hQ, (hlift hL).sq_eq hAB (hc'.surjective w hw' hL), h⟩

/-- Naming the same sheets is symmetric. -/
theorem IsCompatible.symm (hc : IsRootChart L c) (hc' : IsRootChart L c') (hw : w ∈ c.domain)
    (hw' : w ∈ c'.domain) (h : IsCompatible L c c' w) : IsCompatible L c' c w := by
  by_cases hL : w ∈ L.image
  · obtain ⟨T, Q, -, hAB, hQ, hsq, h⟩ := h.exists_lift hE hc hc' hw hw' hL
    obtain ⟨T', hT', hBA, -⟩ := hc'.exists_aligned hE hc hw' hw hL
    obtain ⟨Q₁, hQ₁, hsq₁⟩ := exists_odd_lift T' hT'
    have hid : ∀ u, T' (T u) = u := fun u => by
      obtain ⟨v, rfl⟩ := hc'.surjective w hw' hL u
      exact ((DFunLike.congr_fun hBA v).trans (congrArg T' (DFunLike.congr_fun hAB v))).symm
    -- choose the sign of the inverse lift
    obtain ⟨Q', hQ', hsq', hinv⟩ : ∃ Q' : C(Circle, Circle), (∀ b, Q' (-b) = -Q' b) ∧
        (∀ b : Circle, Q' b ^ 2 = direction (T' ((b : ℂ) ^ 2))) ∧ ∀ b, Q' (Q b) = b := by
      have hcomp : ∀ b, Q₁.comp Q b ^ 2 = b ^ 2 := fun b => by
        have hne : T ((b : ℂ) ^ 2) ≠ 0 := fun h0 =>
          pow_ne_zero 2 (Circle.coe_ne_zero b) ((hid _).symm.trans (by rw [h0, map_zero]))
        rw [ContinuousMap.comp_apply, hsq₁, ← Circle.coe_pow, hsq, direction_map_direction T' hne,
          hid, ← Circle.coe_pow, direction_coe]
      rcases eq_id_or_eq_neg_id hcomp with e | e
      · exact ⟨Q₁, hQ₁, hsq₁, e⟩
      · refine ⟨⟨fun b => -Q₁ b, by fun_prop⟩, fun b => congrArg Neg.neg (hQ₁ b),
          fun b => (neg_sq _).trans (hsq₁ b), fun b => ?_⟩
        show -Q₁ (Q b) = b
        rw [show Q₁ (Q b) = -b from e b, neg_neg]
    refine ⟨Q', hQ', fun _ => isRootLift_of_comp hBA hsq', ?_⟩
    refine (tendsto_of_forall_continuousAt
      (f := fun p : Circle × Circle => p.2 * (Q' (p.1 * Q p.2))⁻¹) (y₀ := 1)
      (fun b => Continuous.continuousAt (by fun_prop)) (fun b => by simp [hinv]) h c'.root).congr
      fun y => ?_
    simp [mul_assoc]
  · rw [hc'.isCompatible_iff_of_notMem hw' hL] at h
    rw [hc.isCompatible_iff_of_notMem hw hL]
    exact h.inv.congr (Eventually.of_forall fun y => inv_div _ _)

/-- Naming the same sheets is transitive. -/
theorem IsCompatible.trans (hc : IsRootChart L c) (hc' : IsRootChart L c')
    (hc'' : IsRootChart L c'') (hw : w ∈ c.domain) (hw' : w ∈ c'.domain) (hw'' : w ∈ c''.domain)
    (h : IsCompatible L c c' w) (h' : IsCompatible L c' c'' w) : IsCompatible L c c'' w := by
  by_cases hL : w ∈ L.image
  · obtain ⟨T, Q, -, hAB, hQ, hsq, h⟩ := h.exists_lift hE hc hc' hw hw' hL
    obtain ⟨T', Q', hT', hBC, hQ', hsq', h'⟩ := h'.exists_lift hE hc' hc'' hw' hw'' hL
    refine ⟨Q.comp Q', fun b => by simp [hQ, hQ'], fun _ => ?_, ?_⟩
    · refine isRootLift_of_comp (T := T.comp T')
        (by rw [hAB, hBC, ContinuousLinearMap.comp_assoc]) fun b => ?_
      have hne : T' ((b : ℂ) ^ 2) ≠ 0 := fun h0 =>
        pow_ne_zero 2 (Circle.coe_ne_zero b) (hT' (h0.trans (map_zero T').symm))
      rw [ContinuousMap.comp_apply, hsq, ← Circle.coe_pow, hsq', direction_map_direction T hne]
      rfl
    · have h2 := tendsto_of_forall_continuousAt
        (f := fun p : Circle × Circle => Q (p.1 * Q' p.2) * (Q (Q' p.2))⁻¹) (y₀ := 1)
        (fun b => Continuous.continuousAt (by fun_prop)) (fun b => by simp) h' c''.root
      have h3 := h.mul h2
      rw [one_mul] at h3
      refine h3.congr fun y => ?_
      simp [mul_assoc]
  · rw [hc'.isCompatible_iff_of_notMem hw' hL] at h
    rw [hc''.isCompatible_iff_of_notMem hw'' hL] at h' ⊢
    simpa only [Pi.mul_def, div_mul_div_cancel] using h.mul h'

omit hE [T2Space M]

/-- A chart with the same function and, near the point, choices that differ by a constant sign
names the same sheets as the same charts. -/
theorem IsCompatible.of_eventually_eq_mul {d : RootChart M} (h : IsCompatible L c c' w)
    (hfn : d.fn = c.fn) {k : Circle} (hk : k ^ 2 = 1)
    (heq : ∀ᶠ y in 𝓝 w, d.root y = k * c.root y) : IsCompatible L d c' w := by
  obtain ⟨Q, hQ, hlift, h⟩ := h
  refine ⟨⟨fun b => k * Q b, by fun_prop⟩, fun b => by simp [hQ], fun hL v hv b hb => ?_,
    h.congr' ?_⟩
  · show (k * Q b) ^ 2 = direction (d.slope I w v)
    rw [mul_pow, hk, one_mul, hlift hL v hv b hb]
    simp only [RootChart.slope, hfn]
  · filter_upwards [heq] with y hy
    show c.root y * (Q (c'.root y))⁻¹ = d.root y * (k * Q (c'.root y))⁻¹
    rw [hy, mul_inv_rev, mul_comm (Q (c'.root y))⁻¹ k⁻¹, mul_mul_mul_comm, mul_inv_cancel, one_mul]

/-- A chart on a smaller open set with the same function and choices with the same squares is a
root chart. -/
theorem IsRootChart.of_sq_eq (hc : IsRootChart L c) {W : TopologicalSpace.Opens M}
    (hW : W ≤ c.domain) {r : M → Circle} (hr : ∀ y ∈ W, r y ^ 2 = c.root y ^ 2) :
    IsRootChart L ⟨W, c.fn, r⟩ :=
  ⟨hc.contMDiffOn.mono hW, fun z hz => hc.fn_eq_zero_iff z (hW hz),
    fun z hz hzL => hc.surjective z (hW hz) hzL,
    fun z hz hzL => (hr z hz).trans (hc.root_sq z (hW hz) hzL),
    fun p hp hz => (hr _ hz).trans (hc.root_sq_framing p hp (hW hz))⟩

end Canon.Skein
