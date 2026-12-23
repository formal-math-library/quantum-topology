import Canon.Other.Proofs.Lemmas.Manifold.Irreducible.Examples
import Canon.Other.Proofs.Lemmas.Manifold.ProductLine
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Dynamics.Flow

/-!
# Level sets of functions that a flow turns

Let a flow act on a space and let a function to the circle turn at the non-zero rate `c` along it.
Then flowing the level set gives a covering of the whole space by the product of the level set
with a line. So the level set is injective on fundamental groups, and a path in it that is
homotopic, relative to its ends, into an invariant set is homotopic in it into that set.

## Main results

* `Canon.FlowLevel.isCoveringMap_flow`
* `Canon.FlowLevel.isPi1Injective`
* `Canon.FlowLevel.exists_path_homotopic`
* `Canon.FlowLevel.exists_openPartialHomeomorph`: two level sets are locally homeomorphic along
  the flow.
* `Canon.FlowLevel.exists_flatChart`: a chart of a level set gives a flat chart of the space.
-/

noncomputable section

open Set Topology unitInterval

namespace Canon

/-- The pullback of a covering map along a continuous map is a covering map. -/
theorem IsCoveringMap.pullback_fst {A B E : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace E] {p : E → A} (hp : IsCoveringMap p) (r : C(B, A)) :
    IsCoveringMap fun y : {y : B × E // r y.1 = p y.2} => y.1.1 := by
  intro b
  obtain ⟨hI, U, hbU, hU, hpU, H, hH⟩ := hp (r b)
  have hsymm : ∀ z : (r ⁻¹' U : Set B) × (p ⁻¹' {r b}),
      r z.1 = p (H.symm (⟨r z.1, z.1.2⟩, z.2)) := fun z => by
    rw [← hH, H.apply_symm_apply]
  have hcont : Continuous fun z : (r ⁻¹' U : Set B) × (p ⁻¹' {r b}) =>
      ((z.1 : B), ((H.symm (⟨r z.1, z.1.2⟩, z.2) : p ⁻¹' U) : E)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (H.symm.continuous.comp
        (((r.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk
          fun z => z.1.2).prodMk continuous_snd)))
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage
    ⟨hI, r ⁻¹' U, hbU, hU.preimage r.continuous,
      (hU.preimage r.continuous).preimage (continuous_fst.comp continuous_subtype_val),
      { toFun := fun y => (⟨y.1.1.1, y.2⟩, (H ⟨y.1.1.2, mem_preimage.2 (y.1.2 ▸ y.2)⟩).2)
        invFun := fun z => ⟨⟨(z.1.1, (H.symm (⟨r z.1.1, z.1.2⟩, z.2)).1), hsymm z⟩, z.1.2⟩
        left_inv := ?_
        right_inv := ?_
        continuous_toFun := by fun_prop
        continuous_invFun := (hcont.subtype_mk hsymm).subtype_mk _ }, fun _ => rfl⟩
  · rintro ⟨⟨⟨x, e⟩, hxe⟩, hx⟩
    refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    show (H.symm (⟨r x, _⟩, (H ⟨e, _⟩).2)).1 = e
    have he : p e ∈ U := hxe ▸ hx
    have : H ⟨e, he⟩ = (⟨r x, hx⟩, (H ⟨e, he⟩).2) :=
      Prod.ext (Subtype.ext ((hH ⟨e, he⟩).trans hxe.symm)) rfl
    rw [← this, H.symm_apply_apply]
  · rintro ⟨x, i⟩
    refine Prod.ext rfl ?_
    simp

namespace FlowLevel

variable {X : Type*} [TopologicalSpace X] (φ : Flow ℝ X) (h : C(X, Circle)) (v : Circle) {c : ℝ}

/-- The product of a level set with the line is the pullback of a covering of the circle. -/
private def toPullback (hφ : ∀ t x, h (φ t x) = Circle.exp (c * t) * h x) :
    (h ⁻¹' {v}) × ℝ ≃ₜ {y : X × ℝ // h y.1 = Circle.exp (c * y.2) * v} where
  toFun y := ⟨(φ y.2 y.1, y.2), by rw [hφ, (y.1.2 : h y.1 = v)]⟩
  invFun y := (⟨φ (-y.1.2) y.1.1, by
    rw [mem_preimage, mem_singleton_iff, hφ, y.2, ← mul_assoc, ← Circle.exp_add]
    simp⟩, y.1.2)
  left_inv y := Prod.ext (Subtype.ext (by simp [← φ.map_add])) rfl
  right_inv y := Subtype.ext (Prod.ext (by simp [← φ.map_add]) rfl)
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ continuous_snd) _
    exact φ.continuous continuous_snd (continuous_subtype_val.comp continuous_fst)
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _)
      (continuous_snd.comp continuous_subtype_val)
    exact φ.continuous (continuous_snd.comp continuous_subtype_val).neg
      (continuous_fst.comp continuous_subtype_val)

variable {φ h v}

/-- Flowing a level set covers the space. -/
theorem isCoveringMap_flow (hc : c ≠ 0) (hφ : ∀ t x, h (φ t x) = Circle.exp (c * t) * h x) :
    IsCoveringMap fun y : (h ⁻¹' {v}) × ℝ => φ y.2 y.1 := by
  have hp : IsCoveringMap fun t : ℝ => Circle.exp (c * t) * v :=
    (Circle.isCoveringMap_exp.comp_homeomorph (Homeomorph.mulLeft₀ c hc)).homeomorph_comp
      (Homeomorph.mulRight v)
  exact (IsCoveringMap.pullback_fst hp h).comp_homeomorph (toPullback φ h v hφ)

/-- A level set is injective on fundamental groups. -/
theorem isPi1Injective (hc : c ≠ 0) (hφ : ∀ t x, h (φ t x) = Circle.exp (c * t) * h x) :
    IsPi1Injective (h ⁻¹' {v}) :=
  IsPi1Injective.of_covering_retraction (isCoveringMap_flow hc hφ)
    ⟨fun x => (x, 0), by fun_prop⟩ (fun x => φ.map_zero_apply x) ⟨Prod.fst, continuous_fst⟩
    fun _ => rfl

/-- A path in a level set that is homotopic, relative to its ends, into an invariant set is
homotopic, relative to its ends, within the level set into that set. -/
theorem exists_path_homotopic (hc : c ≠ 0)
    (hφ : ∀ t x, h (φ t x) = Circle.exp (c * t) * h x) {A : Set X}
    (hA : ∀ t, ∀ x ∈ A, φ t x ∈ A) {a b : h ⁻¹' {v}} (α : Path a b) (β : Path (a : X) b)
    (hβ : ∀ s, β s ∈ A) (hαβ : (α.map continuous_subtype_val).Homotopic β) :
    ∃ γ : Path a b, (∀ s, (γ s : X) ∈ A) ∧ α.Homotopic γ := by
  have cov := isCoveringMap_flow (v := v) hc hφ
  let lift₀ : C(h ⁻¹' {v}, (h ⁻¹' {v}) × ℝ) := ⟨fun x => (x, 0), by fun_prop⟩
  have ha : β 0 = φ (lift₀ a).2 (lift₀ a).1 := by simp [lift₀]
  let Γ := cov.liftPath β.toContinuousMap (lift₀ a) ha
  have hΓ : ∀ s, φ (Γ s).2 (Γ s).1 = β s := congrFun (cov.liftPath_lifts _ _ ha)
  have hα : ∀ s, φ (lift₀ (α s)).2 (lift₀ (α s)).1 = (α.map continuous_subtype_val) s := fun s => by
    simp [lift₀]
  have e : (lift₀.comp α.toContinuousMap) =
      cov.liftPath (α.map continuous_subtype_val).toContinuousMap (lift₀ a) (by simp [lift₀]) :=
    (cov.eq_liftPath_iff' (by simp [lift₀])).2 ⟨funext hα, by simp [lift₀]⟩
  have hend : Γ 1 = lift₀ b := by
    rw [show lift₀ b = (lift₀.comp α.toContinuousMap) 1 by simp [lift₀], e]
    exact cov.liftPath_apply_one_eq_of_homotopicRel hαβ.symm (lift₀ a) ha (by simp [lift₀])
  obtain ⟨H⟩ := cov.homotopicRel_liftPath (e := lift₀ a) hαβ (by simp [lift₀]) ha
  refine ⟨⟨⟨fun s => (Γ s).1, by fun_prop⟩, by simp [Γ, lift₀, cov.liftPath_zero],
    by simp [hend, lift₀]⟩, fun s => ?_, ⟨{
      toFun := fun q => (H q).1
      continuous_toFun := (map_continuous H).fst
      map_zero_left := fun s => ?_
      map_one_left := fun s => congrArg Prod.fst (H.apply_one s)
      prop' := fun q s hs => ?_ }⟩⟩
  · show ((Γ s).1 : X) ∈ A
    have := hA (-(Γ s).2) (β s) (hβ s)
    rwa [← hΓ s, ← φ.map_add, neg_add_cancel, φ.map_zero_apply] at this
  · show (H (0, s)).1 = α s
    rw [H.apply_zero s, ← DFunLike.congr_fun e s]; rfl
  · show (H (q, s)).1 = α s
    rw [H.eq_fst q hs, ← DFunLike.congr_fun e s]; rfl

/-- The time, near `0`, that brings a point to the level `v`. -/
private def shift (h : C(X, Circle)) (v : Circle) (c : ℝ) (y : X) : ℝ :=
  Complex.arg ((v * (h y)⁻¹ : Circle) : ℂ) / c

private theorem apply_shift (hc : c ≠ 0) (hφ : ∀ t x, h (φ t x) = Circle.exp (c * t) * h x)
    (y : X) : h (φ (shift h v c y) y) = v := by
  rw [hφ, shift, mul_div_cancel₀ _ hc, Circle.exp_arg, inv_mul_cancel_right]

private theorem shift_apply (hc : c ≠ 0) (hφ : ∀ t x, h (φ t x) = Circle.exp (c * t) * h x)
    {y : X} (hy : h y = v) {δ : ℝ} (hδ : |c * δ| < Real.pi) : shift h v c (φ δ y) = -δ := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hδ
  rw [shift, hφ, hy, mul_inv_rev, mul_inv_cancel_left, ← Circle.exp_neg,
    Circle.arg_exp (by linarith) (by linarith)]
  field_simp

private theorem isOpen_shift_lt (ε : ℝ) : IsOpen {y : X | ((v * (h y)⁻¹ : Circle) : ℂ) ∈
    Complex.slitPlane ∧ |shift h v c y| < ε} := by
  have hcont : Continuous fun y : X => ((v * (h y)⁻¹ : Circle) : ℂ) := by fun_prop
  refine (ContinuousOn.isOpen_inter_preimage (f := fun y => |shift h v c y|) (fun y hy => ?_)
    (Complex.isOpen_slitPlane.preimage hcont) (isOpen_Iio (a := ε)) :)
  exact ((ContinuousAt.comp (f := fun y : X => ((v * (h y)⁻¹ : Circle) : ℂ))
    (Complex.continuousAt_arg hy) hcont.continuousAt).div_const c).abs.continuousWithinAt

private theorem continuousOn_shift :
    ContinuousOn (shift h v c) {y : X | ((v * (h y)⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane} :=
  fun _y hy => ((ContinuousAt.comp (f := fun y : X => ((v * (h y)⁻¹ : Circle) : ℂ))
    (Complex.continuousAt_arg hy) (by fun_prop : Continuous fun y : X =>
      ((v * (h y)⁻¹ : Circle) : ℂ)).continuousAt).div_const c).continuousWithinAt

/-- Two level sets, of functions that turn at non-zero rates, are locally homeomorphic along the
flow. -/
theorem exists_openPartialHomeomorph {h' : C(X, Circle)} {v' : Circle} {c' : ℝ} (hc : c ≠ 0)
    (hc' : c' ≠ 0) (hφ : ∀ t x, h (φ t x) = Circle.exp (c * t) * h x)
    (hφ' : ∀ t x, h' (φ t x) = Circle.exp (c' * t) * h' x) (x : h ⁻¹' {v}) {t : ℝ}
    (ht : h' (φ t x) = v') :
    ∃ e : OpenPartialHomeomorph (h ⁻¹' {v}) (h' ⁻¹' {v'}),
      x ∈ e.source ∧ (e x : X) = φ t x := by
  set ε := Real.pi / max |c| |c'|
  have hm : 0 < max |c| |c'| := lt_max_of_lt_left (abs_pos.2 hc)
  have hsmall : ∀ δ : ℝ, |δ| < ε → |c * δ| < Real.pi ∧ |c' * δ| < Real.pi := fun δ hδ => by
    rw [lt_div_iff₀ hm] at hδ
    rw [abs_mul, abs_mul]
    constructor <;>
      nlinarith [le_max_left |c| |c'|, le_max_right |c| |c'|, abs_nonneg δ]
  let U : Set (h ⁻¹' {v}) := {y | φ t y.1 ∈
    {z : X | ((v' * (h' z)⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane ∧ |shift h' v' c' z| < ε}}
  let V : Set (h' ⁻¹' {v'}) := {z | φ (-t) z.1 ∈
    {y : X | ((v * (h y)⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane ∧ |shift h v c y| < ε}}
  let f : h ⁻¹' {v} → h' ⁻¹' {v'} := fun y =>
    ⟨φ (shift h' v' c' (φ t y)) (φ t y), apply_shift hc' hφ' _⟩
  let g : h' ⁻¹' {v'} → h ⁻¹' {v} := fun z =>
    ⟨φ (shift h v c (φ (-t) z)) (φ (-t) z), apply_shift hc hφ _⟩
  have hslit : ∀ δ : ℝ, |δ| < Real.pi → ((Circle.exp δ : Circle) : ℂ) ∈ Complex.slitPlane :=
    fun δ hδ => Complex.mem_slitPlane_iff_arg.2 ⟨by
      obtain ⟨h1, h2⟩ := abs_lt.1 hδ
      rw [Circle.arg_exp h1 h2.le]
      exact h2.ne, Circle.coe_ne_zero _⟩
  have hfd : ∀ y, φ (-t) (f y).1 = φ (shift h' v' c' (φ t y)) (y : X) := fun y => by
    show φ (-t) (φ _ (φ t y.1)) = _
    rw [← φ.map_add, ← φ.map_add]; congr 1; ring
  have hgd : ∀ z, φ t (g z).1 = φ (shift h v c (φ (-t) z)) (z : X) := fun z => by
    show φ t (φ _ (φ (-t) z.1)) = _
    rw [← φ.map_add, ← φ.map_add]; congr 1; ring
  refine ⟨{
    toFun := f
    invFun := g
    source := U
    target := V
    map_source' := fun y hy => ?_
    map_target' := fun z hz => ?_
    left_inv' := fun y hy => Subtype.ext ?_
    right_inv' := fun z hz => Subtype.ext ?_
    open_source := (isOpen_shift_lt ε).preimage
      (φ.continuous continuous_const continuous_subtype_val)
    open_target := (isOpen_shift_lt ε).preimage
      (φ.continuous continuous_const continuous_subtype_val)
    continuousOn_toFun := IsInducing.subtypeVal.continuousOn_iff.2 fun y hy => ?_
    continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2 fun z hz => ?_ }, ?_,
    show φ _ (φ t x.1) = _ by simp [shift, ht]⟩
  · have hδ := hsmall _ hy.2
    refine ⟨?_, ?_⟩
    · rw [hfd, hφ, y.2, mul_inv_rev, mul_inv_cancel_left, ← Circle.exp_neg]
      exact hslit _ (by simpa using hδ.1)
    · rw [hfd, shift_apply hc hφ y.2 hδ.1, abs_neg]
      exact hy.2
  · have hδ := hsmall _ hz.2
    refine ⟨?_, ?_⟩
    · rw [hgd, hφ', z.2, mul_inv_rev, mul_inv_cancel_left, ← Circle.exp_neg]
      exact hslit _ (by simpa using hδ.2)
    · rw [hgd, shift_apply hc' hφ' z.2 hδ.2, abs_neg]
      exact hz.2
  · show φ (shift h v c (φ (-t) (f y).1)) (φ (-t) (f y).1) = _
    rw [hfd, shift_apply hc hφ y.2 (hsmall _ hy.2).1, ← φ.map_add, neg_add_cancel,
      φ.map_zero_apply]
  · show φ (shift h' v' c' (φ t (g z).1)) (φ t (g z).1) = _
    rw [hgd, shift_apply hc' hφ' z.2 (hsmall _ hz.2).2, ← φ.map_add, neg_add_cancel,
      φ.map_zero_apply]
  · have h1 : Continuous fun y : h ⁻¹' {v} => φ t (y : X) :=
      φ.continuous continuous_const continuous_subtype_val
    exact φ.cont'.continuousAt.comp_continuousWithinAt
      (((continuousOn_shift.comp h1.continuousOn fun _ hw => hw.1).continuousWithinAt hy).prodMk
        h1.continuousWithinAt)
  · have h1 : Continuous fun z : h' ⁻¹' {v'} => φ (-t) (z : X) :=
      φ.continuous continuous_const continuous_subtype_val
    exact φ.cont'.continuousAt.comp_continuousWithinAt
      (((continuousOn_shift.comp h1.continuousOn fun _ hw => hw.1).continuousWithinAt hz).prodMk
        h1.continuousWithinAt)
  · show _ ∈ Complex.slitPlane ∧ |shift h' v' c' (φ t x.1)| < ε
    rw [shift, ht]
    simp [ε, Real.pi_pos, hm, Complex.one_mem_slitPlane]

/-- A chart of a level set gives a chart of the space in which the level set is a coordinate
hyperplane. -/
theorem exists_flatChart {n : ℕ} [NeZero n] (hc : c ≠ 0)
    (hφ : ∀ t x, h (φ t x) = Circle.exp (c * t) * h x) {x : h ⁻¹' {v}}
    (e : OpenPartialHomeomorph (h ⁻¹' {v}) (EuclideanHalfSpace n)) (hx : x ∈ e.source) :
    ∃ d : OpenPartialHomeomorph X (EuclideanHalfSpace (n + 1)),
      (x : X) ∈ d.source ∧ ∀ y ∈ d.source, h y = v ↔ (d y).1 (Fin.last n) = 0 := by
  obtain ⟨ψ, hψ, hψe⟩ := (isCoveringMap_flow (v := v) hc hφ).isLocalHomeomorph (x, 0)
  let ψ' := ψ.restrOpen (univ ×ˢ {t : ℝ | |c * t| < Real.pi})
    (isOpen_univ.prod (isOpen_lt (by fun_prop) continuous_const))
  have hmem : ((x, 0) : (h ⁻¹' {v}) × ℝ) ∈ ψ'.source := ⟨hψ, mem_univ _, by simp [Real.pi_pos]⟩
  have hval : ∀ z, ψ' z = φ z.2 z.1 := fun z => (congrFun hψe z).symm
  refine ⟨ψ'.symm.trans (prodLineChart e), ⟨?_, ?_⟩, fun y hy => ?_⟩
  · have := ψ'.map_source hmem
    rwa [hval, φ.map_zero_apply] at this
  · have := ψ'.left_inv hmem
    rw [hval, φ.map_zero_apply] at this
    simp [this, hx]
  · obtain ⟨hy1, -⟩ := hy
    set z := ψ'.symm y
    have hz : z ∈ ψ'.source := ψ'.map_target hy1
    have hyz : y = φ z.2 z.1 := by rw [← hval]; exact (ψ'.right_inv hy1).symm
    show _ ↔ (halfSpaceProdLine (e z.1, z.2)).1 (Fin.last n) = 0
    rw [hyz, hφ, z.1.2, mul_eq_right, Circle.exp_eq_one,
      show (halfSpaceProdLine (e z.1, z.2)).1 (Fin.last n) = z.2 by simp [halfSpaceProdLine]]
    refine ⟨fun ⟨m, hm⟩ => ?_, fun h0 => ⟨0, by simp [h0]⟩⟩
    have hlt : |c * z.2| < Real.pi := hz.2.2
    rw [hm, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
    have hm0 : |(m : ℝ)| < 1 := by nlinarith [Real.pi_pos, abs_nonneg (m : ℝ)]
    have : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hm0)
    simpa [this, hc] using hm

end FlowLevel

end Canon

end
