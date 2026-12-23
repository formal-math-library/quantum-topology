import Canon.Other.Proofs.Lemmas.Skein.SpinSign.CutOut
import Canon.Other.Proofs.Lemmas.Skein.SpinSign.RootCompat
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# A root chart on a simply connected set joins a root atlas

Near each point of its domain the choices of a root chart can be changed to name the sheets of an
atlas, and two such changes differ by a locally constant sign. The signs form a double cover of the
domain, which has a section when the domain is simply connected.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- The point `1` or `-1` of the circle with a given sign. -/
def signPoint (ε : ℤˣ) : Circle := if ε = 1 then 1 else -1

@[simp]
lemma signPoint_one : signPoint 1 = 1 := if_pos rfl

lemma signPoint_sq (ε : ℤˣ) : signPoint ε ^ 2 = 1 := by
  unfold signPoint
  split_ifs <;> simp

lemma signPoint_mul (a b : ℤˣ) : signPoint (a * b) = signPoint a * signPoint b := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp [signPoint]

open Classical in
/-- The sign that carries the second of two opposite or equal points to the first. -/
def ratioSign (u v : Circle) : ℤˣ := if u = v then 1 else -1

lemma signPoint_ratioSign {u v : Circle} (h : u ^ 2 = v ^ 2) :
    signPoint (ratioSign u v) * v = u := by
  unfold ratioSign
  split_ifs with e
  · rw [signPoint_one, one_mul, e]
  · rw [(circle_eq_or_eq_neg h).resolve_left e]
    simp [signPoint]

lemma ratioSign_self (u : Circle) : ratioSign u u = 1 := if_pos rfl

lemma ratioSign_trans {u v w : Circle} (h : u ^ 2 = v ^ 2) (h' : v ^ 2 = w ^ 2) :
    ratioSign u v * ratioSign v w = ratioSign u w := by
  have key : ∀ {a b : ℤˣ}, signPoint a * w = signPoint b * w → a = b := fun {a b} e => by
    have e' := mul_right_cancel e
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl
    · rfl
    · exact absurd e' (by simpa [signPoint] using (Circle.neg_ne_self 1).symm)
    · exact absurd e' (by simpa [signPoint] using Circle.neg_ne_self 1)
    · rfl
  refine key ?_
  rw [signPoint_ratioSign (h.trans h'), signPoint_mul, mul_assoc, signPoint_ratioSign h',
    signPoint_ratioSign h]

/-- A cover of a simply connected space with signs on the overlaps that multiply has signs on its
members that they relate. -/
theorem exists_signs_of_cocycle {X ι : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ x, ∃ i, x ∈ U i) (ε : ι → ι → X → ℤˣ)
    (hε : ∀ i j x, x ∈ U i → x ∈ U j → ∀ᶠ y in 𝓝 x, ε i j y = ε i j x)
    (hself : ∀ i x, x ∈ U i → ε i i x = 1)
    (hmul : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → ε i j x * ε j k x = ε i k x) :
    ∃ (idx : X → ι) (g : X → ℤˣ), (∀ x, x ∈ U (idx x)) ∧
      ∀ i x, x ∈ U i → ∀ᶠ y in 𝓝 x, g y * ε (idx y) i y = g x * ε (idx x) i x := by
  let _ : TopologicalSpace ℤˣ := ⊥
  have : DiscreteTopology ℤˣ := ⟨rfl⟩
  choose idx hidx using hcov
  let Z : FiberBundleCore ι X ℤˣ :=
    { baseSet := U
      isOpen_baseSet := hU
      indexAt := idx
      mem_baseSet_at := hidx
      coordChange := fun i j x g => g * ε i j x
      coordChange_self := fun i x hx g => by rw [hself i x hx, mul_one]
      continuousOn_coordChange := fun i j => by
        rintro ⟨x, g⟩ ⟨⟨hi, hj⟩, -⟩
        refine (continuousAt_const (y := g * ε i j x)).congr ?_ |>.continuousWithinAt
        filter_upwards [continuous_fst.continuousAt.eventually (hε i j x hi hj),
          continuous_snd.continuousAt.eventually
            (show ∀ᶠ g' in 𝓝 g, g' = g by simp [nhds_discrete])] with q h₁ h₂
        rw [h₁, h₂]
      coordChange_comp := fun i j k x hx g => by
        rw [mul_assoc, hmul i j k x hx.1.1 hx.1.2 hx.2] }
  have cov : IsCoveringMap (TotalSpace.proj : Z.TotalSpace → X) := FiberBundle.isCoveringMap
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨s, ⟨-, hs⟩, -⟩ := cov.existsUnique_continuousMap_lifts (ContinuousMap.id X) x₀
    (⟨x₀, (1 : ℤˣ)⟩ : Z.TotalSpace) rfl
  have hproj : ∀ x, (s x).proj = x := fun x => congrFun hs x
  refine ⟨idx, fun x => (s x).snd, hidx, fun i x hx => ?_⟩
  have hsrc : s x ∈ (Z.localTriv i).source := by
    rw [Z.mem_localTriv_source, hproj]
    exact hx
  have hc : ContinuousAt (fun y => ((Z.localTriv i) (s y)).2) x :=
    continuous_snd.continuousAt.comp (((Z.localTriv i).toOpenPartialHomeomorph.continuousAt
      hsrc).comp s.continuous.continuousAt)
  filter_upwards [hc.tendsto.eventually (show ∀ᶠ u in 𝓝 ((Z.localTriv i) (s x)).2,
    u = ((Z.localTriv i) (s x)).2 by simp [nhds_discrete])] with y hy
  have : ∀ z, ((Z.localTriv i) (s z)).2 = (show ℤˣ from (s z).snd) * ε (idx z) i z := fun z => by
    rw [Z.localTriv_apply]
    show (show ℤˣ from (s z).snd) * ε (idx (s z).proj) i (s z).proj = _
    rw [hproj]
  rw [this, this] at hy
  exact hy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {L : FramedLink I M} {c c₁ : RootChart M} (hE : Module.finrank ℝ E = 3)
include hE

/-- Near a point of the domains of two root charts the choices of the first can be changed to
name the sheets of the second. -/
theorem exists_root_near (hc₁ : IsRootChart L c₁) (hc : IsRootChart L c) {z : M}
    (hz₁ : z ∈ c₁.domain) (hz : z ∈ c.domain) :
    ∃ (W : TopologicalSpace.Opens M) (r : M → Circle), z ∈ W ∧ W ≤ c₁.domain ∧ W ≤ c.domain ∧
      (∀ y ∈ W, r y ^ 2 = c₁.root y ^ 2) ∧
      ∀ w ∈ W, IsCompatible L ⟨W, c₁.fn, r⟩ c w := by
  -- a lift at the point
  obtain ⟨Q₀, hQ₀, halign, hlink⟩ : ∃ Q₀ : C(Circle, Circle), (∀ b, Q₀ (-b) = -Q₀ b) ∧
      Tendsto (fun y => c₁.root y ^ 2 / Q₀ (c.root y) ^ 2) (𝓝 z) (𝓝 1) ∧
      (z ∈ L.image → ∃ T : ℂ →L[ℝ] ℂ, Injective T ∧ c₁.slope I z = T.comp (c.slope I z) ∧
        ∀ b : Circle, Q₀ b ^ 2 = direction (T ((b : ℂ) ^ 2))) := by
    by_cases hL : z ∈ L.image
    · obtain ⟨T, hT, hAB, hQ⟩ := hc₁.exists_aligned hE hc hz₁ hz hL
      obtain ⟨Q, hodd, hsq⟩ := exists_odd_lift T hT
      exact ⟨Q, hodd, hQ Q hsq, fun _ => ⟨T, hT, hAB, hsq⟩⟩
    · refine ⟨⟨fun b => c₁.root z / c.root z * b, by fun_prop⟩, fun b => mul_neg _ b, ?_,
        fun h => absurd h hL⟩
      have h := (hc₁.tendsto_root_sq hz₁ hL).div' ((hc.tendsto_root_sq hz hL).const_mul
        ((c₁.root z / c.root z) ^ 2))
      rw [← mul_pow, div_mul_cancel, div_self'] at h
      exact h.congr fun y => (congrArg (fun u => c₁.root y ^ 2 / u) (mul_pow _ _ 2)).symm
  let a : M → Circle := fun y => c₁.root y ^ 2 / Q₀ (c.root y) ^ 2
  let r : M → Circle := fun y => Q₀ (c.root y) * halfTurn (a y : ℂ)
  have hr : ∀ y, r y ^ 2 = c₁.root y ^ 2 := fun y => by
    simp only [r, mul_pow, halfTurn_sq, direction_coe, a, mul_div_cancel]
  -- the neighbourhood
  have hP : ∀ᶠ w in 𝓝 z, w ∈ c₁.domain ∧ w ∈ c.domain ∧ 0 < (a w : ℂ).re ∧
      (w ∈ L.image → ∀ T : ℂ →L[ℝ] ℂ, c₁.slope I w = T.comp (c.slope I w) → ∀ b : Circle,
        0 < ((direction (T ((b : ℂ) ^ 2)) / Q₀ b ^ 2 : Circle) : ℂ).re) := by
    refine (c₁.domain.isOpen.eventually_mem hz₁).and ((c.domain.isOpen.eventually_mem hz).and
      (Eventually.and ?_ ?_))
    · exact ((Complex.continuous_re.comp continuous_subtype_val).tendsto 1).comp halign
        |>.eventually (lt_mem_nhds (show (0 : ℝ) < ((1 : Circle) : ℂ).re by simp))
    · by_cases hL : z ∈ L.image
      · obtain ⟨T₀, hT₀, hAB, hsq⟩ := hlink hL
        filter_upwards [hc₁.eventually_re_pos hE hc hz₁ hz hL hT₀ hAB] with w hw _ T hT b
        obtain ⟨hne, hpos⟩ := hw T hT _ (pow_ne_zero 2 (Circle.coe_ne_zero b))
        have h0 : T₀ ((b : ℂ) ^ 2) ≠ 0 := fun h =>
          pow_ne_zero 2 (Circle.coe_ne_zero b) (hT₀ (h.trans (map_zero T₀).symm))
        rw [hsq, ← direction_div hne h0, coe_direction (div_ne_zero hne h0),
          Complex.div_ofReal_re]
        exact div_pos hpos (norm_pos_iff.2 (div_ne_zero hne h0))
      · filter_upwards [(isClosed_image L).isOpen_compl.eventually_mem hL] with w hw h
        exact absurd h hw
  obtain ⟨W, hWP, hW, hzW⟩ := eventually_nhds_iff.1 hP
  have hchart : IsRootChart L (⟨⟨W, hW⟩, c₁.fn, r⟩ : RootChart M) :=
    hc₁.of_sq_eq (fun w hw => (hWP w hw).1) fun y _ => hr y
  refine ⟨⟨W, hW⟩, r, hzW, fun w hw => (hWP w hw).1, fun w hw => (hWP w hw).2.1, fun y _ => hr y,
    fun w hw => ?_⟩
  obtain ⟨hw₁, hwc, ha, hpos⟩ := hWP w hw
  by_cases hL : w ∈ L.image
  · obtain ⟨T, hT, hAB, halign'⟩ := hc₁.exists_aligned hE hc hw₁ hwc hL
    obtain ⟨Q₁, hQ₁, hsq₁⟩ := exists_odd_lift T hT
    have hq : ∀ b, (((Q₁ b ^ 2 / Q₀ b ^ 2 : Circle) : ℂ)) ∈ Complex.slitPlane := fun b =>
      Complex.mem_slitPlane_iff.2 (Or.inl (hsq₁ b ▸ hpos hL T hAB b))
    let ψ : C(Circle, Circle) := ⟨fun b => Q₀ b / Q₁ b * halfTurn (Q₁ b ^ 2 / Q₀ b ^ 2 : Circle),
      (Q₀.continuous.div' Q₁.continuous).mul (continuous_iff_continuousAt.2 fun b =>
        (continuousAt_halfTurn (hq b)).comp
          (f := fun b => ((Q₁ b ^ 2 / Q₀ b ^ 2 : Circle) : ℂ))
          (continuous_subtype_val.comp
            ((Q₁.continuous.pow 2).div' (Q₀.continuous.pow 2))).continuousAt)⟩
    have hψ : ∀ b, ψ b ^ 2 = 1 := fun b => by
      show (Q₀ b / Q₁ b * halfTurn _) ^ 2 = 1
      rw [mul_pow, halfTurn_sq, direction_coe, div_pow, div_mul_div_cancel, div_self']
    -- choose the sign of the lift
    obtain ⟨Q, hQ, hsq, hone⟩ : ∃ Q : C(Circle, Circle), (∀ b, Q (-b) = -Q b) ∧
        (∀ b : Circle, Q b ^ 2 = direction (T ((b : ℂ) ^ 2))) ∧
        ∀ b, Q₀ b / Q b * halfTurn (Q b ^ 2 / Q₀ b ^ 2 : Circle) = 1 := by
      rcases eq_or_eq_neg_of_forall_sq_eq ψ (.const _ 1)
        (fun b => (hψ b).trans (one_pow 2).symm) with e | e
      · exact ⟨Q₁, hQ₁, hsq₁, e⟩
      · refine ⟨⟨fun b => -Q₁ b, by fun_prop⟩, fun b => congrArg Neg.neg (hQ₁ b),
          fun b => (neg_sq _).trans (hsq₁ b), fun b => ?_⟩
        show Q₀ b / -Q₁ b * halfTurn ((-Q₁ b) ^ 2 / Q₀ b ^ 2 : Circle) = 1
        rw [neg_sq, div_neg, neg_mul, show Q₀ b / Q₁ b * halfTurn _ = -1 from e b, neg_neg]
    refine ⟨Q, hQ, fun _ => isRootLift_of_comp hAB hsq, ?_⟩
    refine (tendsto_of_forall_continuousAt
      (f := fun p : Circle × Circle =>
        Q₀ p.2 / Q p.2 * halfTurn ((p.1 * (Q p.2 ^ 2 / Q₀ p.2 ^ 2) : Circle) : ℂ))
      (y₀ := 1) (fun b => ?_) (fun b => by simpa using hone b) (halign' Q hsq) c.root).congr
      fun y => ?_
    · refine ContinuousAt.mul (Continuous.continuousAt (by fun_prop))
        ((continuousAt_halfTurn ?_).comp
          (f := fun p : Circle × Circle => ((p.1 * (Q p.2 ^ 2 / Q₀ p.2 ^ 2) : Circle) : ℂ))
          (continuous_subtype_val.comp (continuous_fst.mul
            (((Q.continuous.comp continuous_snd).pow 2).div'
              ((Q₀.continuous.comp continuous_snd).pow 2)))).continuousAt)
      simp only [one_mul]
      exact Complex.mem_slitPlane_iff.2 (Or.inl (hsq b ▸ hpos hL T hAB b))
    · show Q₀ (c.root y) / Q (c.root y) * halfTurn _ =
        Q₀ (c.root y) * halfTurn (a y : ℂ) * (Q (c.root y))⁻¹
      rw [div_mul_div_cancel, mul_right_comm, ← div_eq_mul_inv]
  · rw [hc.isCompatible_iff_of_notMem hwc hL]
    have hsq := hc.tendsto_root_sq hwc hL
    have h1 : Tendsto (fun y => Q₀ (c.root y) / c.root y) (𝓝 w)
        (𝓝 (Q₀ (c.root w) / c.root w)) :=
      tendsto_even_comp (Φ := fun b => Q₀ b / b)
        (Q₀.continuous.div' continuous_id).continuousAt
        (fun b => by rw [hQ₀, neg_div_neg_eq]) hsq
    have h2 : Tendsto (fun y => Q₀ (c.root y) ^ 2) (𝓝 w) (𝓝 (Q₀ (c.root w) ^ 2)) :=
      tendsto_even_comp (Φ := fun b => Q₀ b ^ 2) (Q₀.continuous.pow 2).continuousAt
        (fun b => by rw [hQ₀, neg_sq]) hsq
    have h3 : Tendsto (fun y => (a y : ℂ)) (𝓝 w) (𝓝 (a w : ℂ)) :=
      (continuous_subtype_val.tendsto _).comp ((hc₁.tendsto_root_sq hw₁ hL).div' h2)
    have h4 := h1.mul
      ((continuousAt_halfTurn (Complex.mem_slitPlane_iff.2 (Or.inl ha))).tendsto.comp h3)
    show Tendsto (fun y => r y / c.root y) (𝓝 w) (𝓝 (r w / c.root w))
    simpa only [r, mul_div_right_comm, Function.comp_apply] using h4

/-- A root chart on a simply connected open set has choices with which it joins a root atlas. -/
theorem IsRootAtlas.exists_insert_chart {A : Set (RootChart M)} (hA : IsRootAtlas L A)
    (hc₁ : IsRootChart L c₁) [SimplyConnectedSpace c₁.domain]
    [LocallyPathConnectedSpace c₁.domain] :
    ∃ r : M → Circle, (∀ y ∈ c₁.domain, r y ^ 2 = c₁.root y ^ 2) ∧
      IsRootAtlas L (insert ⟨c₁.domain, c₁.fn, r⟩ A) := by
  classical
  let ι := {d : RootChart M // d.domain ≤ c₁.domain ∧ d.fn = c₁.fn ∧
    (∀ y ∈ d.domain, d.root y ^ 2 = c₁.root y ^ 2) ∧
    ∃ c ∈ A, d.domain ≤ c.domain ∧ ∀ y ∈ d.domain, IsCompatible L d c y}
  have hchart : ∀ d : ι, IsRootChart L d.1 := fun ⟨⟨W, f, r⟩, hW, hf, hr, _⟩ => by
    obtain rfl : f = c₁.fn := hf
    exact hc₁.of_sq_eq hW hr
  have hcov : ∀ x : c₁.domain, ∃ d : ι, (x : M) ∈ d.1.domain := fun x => by
    obtain ⟨c, hc, hxc⟩ := hA.exists_mem x
    obtain ⟨W, r, hxW, hW, hWc, hr, hcomp⟩ :=
      exists_root_near hE hc₁ (hA.isRootChart c hc) x.2 hxc
    exact ⟨⟨⟨W, c₁.fn, r⟩, hW, rfl, hr, c, hc, hWc, hcomp⟩, hxW⟩
  -- each chosen chart names the sheets of every chart of the atlas
  have hall : ∀ (d : ι), ∀ c' ∈ A, ∀ w ∈ d.1.domain, w ∈ c'.domain → IsCompatible L d.1 c' w :=
    fun d c' hc' w hw hw' => by
    obtain ⟨c, hc, hdc, hcomp⟩ := d.2.2.2.2
    exact (hcomp w hw).trans hE (hchart d) (hA.isRootChart c hc) (hA.isRootChart c' hc') hw
      (hdc hw) hw' (hA.isCompatible c hc c' hc' w (hdc hw) hw')
  -- two of them differ by a locally constant sign
  have hloc : ∀ (d d' : ι), ∀ w ∈ d.1.domain, w ∈ d'.1.domain →
      ∀ᶠ y in 𝓝 w, ratioSign (d.1.root y) (d'.1.root y) =
        ratioSign (d.1.root w) (d'.1.root w) := by
    intro d d' w hw hw'
    have hsq : ∀ᶠ y in 𝓝 w, d.1.root y ^ 2 = d'.1.root y ^ 2 := by
      filter_upwards [d.1.domain.isOpen.eventually_mem hw,
        d'.1.domain.isOpen.eventually_mem hw'] with y hy hy'
      rw [d.2.2.2.1 y hy, d'.2.2.2.1 y hy']
    obtain ⟨c, hc, hwc⟩ := hA.exists_mem w
    have hdd' : IsCompatible L d.1 d'.1 w := (hall d c hc w hw hwc).trans hE (hchart d)
      (hA.isRootChart c hc) (hchart d') hw hwc hw'
      ((hall d' c hc w hw' hwc).symm hE (hchart d') (hA.isRootChart c hc) hw' hwc)
    have hcont : ContinuousAt (fun y => d.1.root y / d'.1.root y) w := by
      by_cases hL : w ∈ L.image
      · obtain ⟨T, Q, -, hAB, -, hQsq, hlim⟩ :=
          hdd'.exists_lift hE (hchart d) (hchart d') hw hw' hL
        have hslope : d.1.slope I w = d'.1.slope I w := by
          simp only [RootChart.slope, d.2.2.1, d'.2.2.1]
        have hid : ∀ b : Circle, Q b ^ 2 = b ^ 2 := fun b => by
          obtain ⟨v, hv⟩ := (hchart d').surjective w hw' hL ((b : ℂ) ^ 2)
          rw [hQsq, ← hv, show T (d'.1.slope I w v) = d'.1.slope I w v from
            (DFunLike.congr_fun (hAB.symm.trans hslope) v), hv, ← Circle.coe_pow, direction_coe]
        rcases eq_id_or_eq_neg_id hid with e | e
        · have hval : d.1.root w / d'.1.root w = 1 :=
            div_eq_one.2 ((root_eq_of_tendsto hlim).trans (e _))
          rw [ContinuousAt, hval]
          simpa [e, div_eq_mul_inv] using hlim
        · have hval : d.1.root w / d'.1.root w = -1 := by
            rw [(root_eq_of_tendsto hlim).trans (e _), neg_div, div_self']
          rw [ContinuousAt, hval]
          simpa [e, div_eq_mul_inv, Circle.coe_neg] using hlim.neg
      · exact (((hchart d').isCompatible_iff_of_notMem hw' hL).1 hdd')
    have hwsq := hsq.self_of_nhds
    filter_upwards [hsq, eventually_eq_mul_of_sq_eq hsq hcont] with y hy hy'
    unfold ratioSign
    refine if_congr ?_ rfl rfl
    constructor
    · intro e
      rw [e] at hy'
      exact div_eq_one.1 (mul_eq_right.1 hy'.symm)
    · intro e
      rw [hy', e, div_self', one_mul]
  obtain ⟨idx, g, hidx, hg⟩ := exists_signs_of_cocycle
    (X := c₁.domain) (fun d : ι => {x | (x : M) ∈ d.1.domain})
    (fun d => d.1.domain.isOpen.preimage continuous_subtype_val) hcov
    (fun d d' x => ratioSign (d.1.root x) (d'.1.root x))
    (fun d d' x hx hx' =>
      continuous_subtype_val.continuousAt.eventually (hloc d d' x hx hx'))
    (fun d x _ => ratioSign_self _) fun d d' d'' x hx hx' hx'' => ratioSign_trans
      (by rw [d.2.2.2.1 _ hx, d'.2.2.2.1 _ hx']) (by rw [d'.2.2.2.1 _ hx', d''.2.2.2.1 _ hx''])
  let r : M → Circle := fun y =>
    if hy : y ∈ c₁.domain then signPoint (g ⟨y, hy⟩) * (idx ⟨y, hy⟩).1.root y else 1
  have hrsq : ∀ y ∈ c₁.domain, r y ^ 2 = c₁.root y ^ 2 := fun y hy => by
    simp only [r, dif_pos hy, mul_pow, signPoint_sq, one_mul]
    exact (idx ⟨y, hy⟩).2.2.2.1 y (hidx ⟨y, hy⟩)
  set c₂ : RootChart M := ⟨c₁.domain, c₁.fn, r⟩
  have hc₂ : IsRootChart L c₂ := hc₁.of_sq_eq le_rfl hrsq
  have hcomp : ∀ c ∈ A, ∀ z ∈ c₁.domain, z ∈ c.domain → IsCompatible L c₂ c z := by
    intro c hc z hz hzc
    set x : c₁.domain := ⟨z, hz⟩
    set d := idx x
    refine IsCompatible.of_eventually_eq_mul (d := c₂) (hall d c hc z (hidx x) hzc) d.2.2.1.symm
      (signPoint_sq (g x)) ?_
    have h : ∀ᶠ y : c₁.domain in 𝓝 x,
        (y : M) ∈ d.1.domain → r y = signPoint (g x) * d.1.root y := by
      filter_upwards [hg d x (hidx x)] with y hy hyd
      rw [ratioSign_self, mul_one] at hy
      show r y = _
      simp only [r, dif_pos y.2]
      rw [← hy, signPoint_mul, mul_assoc, signPoint_ratioSign]
      rw [(idx y).2.2.2.1 _ (hidx y), d.2.2.2.1 _ hyd]
    rw [nhds_subtype_eq_comap, eventually_comap] at h
    filter_upwards [h, c₁.domain.isOpen.eventually_mem hz,
      d.1.domain.isOpen.eventually_mem (hidx x)] with y hy hy₁ hyd
    exact hy ⟨y, hy₁⟩ rfl hyd
  refine ⟨r, hrsq, ⟨?_, fun z => ?_, ?_⟩⟩
  · rintro c (rfl | hc)
    · exact hc₂
    · exact hA.isRootChart c hc
  · obtain ⟨c, hc, hz⟩ := hA.exists_mem z
    exact ⟨c, mem_insert_of_mem _ hc, hz⟩
  · rintro c (rfl | hc) c' (rfl | hc') z hz hz'
    · exact isCompatible_self _ _ _
    · exact hcomp c' hc' z hz hz'
    · exact (hcomp c hc z hz' hz).symm hE hc₂ (hA.isRootChart c hc) hz' hz
    · exact hA.isCompatible c hc c' hc' z hz hz'

/-- A function that cuts out the link on a simply connected open set gives a chart of a larger
root atlas. -/
theorem IsRootAtlas.exists_insert {A : Set (RootChart M)} (hA : IsRootAtlas L A)
    {B : TopologicalSpace.Opens M} [hsc : SimplyConnectedSpace B]
    [hlc : LocallyPathConnectedSpace B] {F : M → ℂ} (hF : IsCutOut L B F) :
    ∃ r, IsRootAtlas L (insert ⟨B, F, r⟩ A) := by
  classical
  let r₁ : M → Circle := fun z => if h : ∃ p ∈ L.support, p.proj = z
    then halfTurn (differential I 𝓘(ℝ, ℂ) F z h.choose.2) else halfTurn (F z)
  have hc₁ : IsRootChart L ⟨B, F, r₁⟩ := by
    refine hF.isRootChart (fun z _ hzL => ?_) fun p hp _ => ?_
    · have hno : ¬∃ p ∈ L.support, p.proj = z := fun ⟨p, hp, he⟩ => hzL ⟨p, hp, he⟩
      simp only [r₁, dif_neg hno, halfTurn_sq]
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
      have hex : ∃ q ∈ L.support, q.proj = L.curve i t := ⟨_, band_mem_support L i t, rfl⟩
      show r₁ (L.curve i t) ^ 2 = _
      simp only [r₁, dif_pos hex, halfTurn_sq]
      rw [eq_band_of_proj_eq hex.choose_spec.1 hex.choose_spec.2]
      rfl
  have : SimplyConnectedSpace (RootChart.domain ⟨B, F, r₁⟩) := hsc
  have : LocallyPathConnectedSpace (RootChart.domain ⟨B, F, r₁⟩) := hlc
  obtain ⟨r, -, h⟩ := hA.exists_insert_chart hE hc₁
  exact ⟨r, h⟩

end Canon.Skein
