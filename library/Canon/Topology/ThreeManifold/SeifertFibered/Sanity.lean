import Canon.Topology.ThreeManifold.SeifertFibered
import Canon.Lemmas.Manifold3.SeifertFibred.SpaceOfFibres
import Canon.Lemmas.Manifold3.SeifertModel
import Canon.Lemmas.Manifold3.SeifertMultiplicity
import Canon.Lemmas.Manifold3.SeifertTorus
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.SeifertFibred
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Log

namespace SeifertFiberedSanity

open Set Topology Filter

/-- The local model restricted to the meridian disc `ℂ × {1}` is `q`-to-one except at the
centre, where it is one-to-one. -/
theorem localModel_meridian_ncard (p : ℤ) {q : ℕ} (hq : 0 < q) (w : ℂ) :
    {z : ℂ | SeifertFibration.localModel p q (z, 1) = w}.ncard = if w = 0 then 1 else q := by
  have hset : {z : ℂ | SeifertFibration.localModel p q (z, 1) = w} = {z | z ^ q = w} := by
    ext z; simp [SeifertFibration.localModel]
  rw [hset]
  split_ifs with hw
  · subst hw
    have h0 : {z : ℂ | z ^ q = 0} = {0} := by ext z; simp [pow_eq_zero_iff hq.ne']
    rw [h0, Set.ncard_singleton]
  · have hζ := Complex.isPrimitiveRoot_exp q hq.ne'
    have hr : {z : ℂ | z ^ q = w} = ↑(Polynomial.nthRoots q w).toFinset := by
      ext z; simp [Polynomial.mem_nthRoots hq]
    rw [hr, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (hζ.nthRoots_nodup hw),
      hζ.card_nthRoots, if_pos (IsAlgClosed.exists_pow_nat_eq w hq)]

/-- A regular leaf winds `p` times the short way while it winds `q` times the long way: the curve
`v ↦ (z v^p, v^q)` lies in one fibre of the local model. -/
theorem localModel_leaf (p : ℤ) (q : ℕ) (z : ℂ) (v : Circle) :
    SeifertFibration.localModel p q (z * ↑(v ^ p), v ^ q) =
      SeifertFibration.localModel p q (z, 1) := by
  have h : (v ^ p) ^ q * (v ^ q) ^ (-p) = (1 : Circle) := by group
  show (z * ↑(v ^ p)) ^ q * ↑((v ^ q) ^ (-p)) = z ^ q * ↑((1 : Circle) ^ (-p))
  rw [one_zpow, Circle.coe_one, mul_one, mul_pow, mul_assoc, ← Circle.coe_pow, ← Circle.coe_mul, h,
    Circle.coe_one, mul_one]

/-- The fibre of the local model over the centre is the core circle `{0} × S¹`. -/
theorem localModel_fibre_zero (p : ℤ) {q : ℕ} (hq : 0 < q) :
    {x : ℂ × Circle | SeifertFibration.localModel p q x = 0} = {0} ×ˢ univ := by
  ext ⟨z, u⟩
  have hu : (u : ℂ) ^ p ≠ 0 := zpow_ne_zero _ (Circle.coe_ne_zero u)
  simp [SeifertFibration.localModel, hq.ne', hu]

/-- The product `ℂ × S¹ → ℂ` is a Seifert fibration with no singular fibres. -/
theorem exists_seifertFibration_fst :
    ∃ S : SeifertFibration (ℂ × Circle) ℂ, ⇑S.proj = Prod.fst ∧ ∀ b, S.multiplicity b = 1 := by
  refine ⟨{ proj := ContinuousMap.fst
            surjective := fun z => ⟨(z, 1), rfl⟩
            multiplicity := fun _ => 1
            finite_singular := by simp
            exists_localModel := fun b => ⟨univ, isOpen_univ, mem_univ b, 0,
              by rw [Nat.cast_one]; exact isCoprime_one_right,
              ((Homeomorph.setCongr preimage_univ).trans (Homeomorph.Set.univ _)).trans
                ((Homeomorph.subRight b).prodCongr (Homeomorph.refl _)),
              (Homeomorph.Set.univ ℂ).trans (Homeomorph.subRight b), by simp,
              fun x => by simp [SeifertFibration.localModel]; rfl⟩ }, rfl, fun _ => rfl⟩

/-- Every multiplicity of a Seifert fibration is positive. -/
theorem SeifertFibration.multiplicity_pos {M B : Type*} [TopologicalSpace M] [TopologicalSpace B]
    [T2Space M] [T2Space B] (S : SeifertFibration M B) (b : B) : 0 < S.multiplicity b := by
  obtain ⟨U, -, hb, k, -, φ, ψ, h0, hcomm⟩ := S.exists_localModel b
  obtain ⟨m, rfl⟩ := S.surjective b
  refine Nat.pos_of_ne_zero fun hq => ?_
  have h := hcomm ⟨m, hb⟩
  rw [h0, hq, SeifertFibration.localModel, pow_zero, one_mul] at h
  exact Circle.coe_ne_zero _ h.symm

/-- The product `ℂ × S¹ → ℂ`, `(z, u) ↦ z`, as a Seifert fibration with no singular fibre:
multiplicity `1` everywhere, and at `b` the chart `U = ℂ`, `ψ = z ↦ z - b`,
`φ = (z, u) ↦ (z - b, u)` carries the projection to the local model of type `(0, 1)`. -/
noncomputable def productFibration : SeifertFibration (ℂ × Circle) ℂ where
  proj := ContinuousMap.fst
  surjective := fun z => ⟨(z, 1), rfl⟩
  multiplicity := fun _ => 1
  finite_singular := by simp
  exists_localModel := fun b => ⟨univ, isOpen_univ, mem_univ b, 0,
    by rw [Nat.cast_one]; exact isCoprime_one_right,
    ((Homeomorph.setCongr preimage_univ).trans (Homeomorph.Set.univ _)).trans
      ((Homeomorph.subRight b).prodCongr (Homeomorph.refl _)),
    (Homeomorph.Set.univ ℂ).trans (Homeomorph.subRight b), by simp,
    fun x => by simp [SeifertFibration.localModel]; rfl⟩

theorem productFibration_proj : ⇑productFibration.proj = Prod.fst := rfl

theorem productFibration_multiplicity (b : ℂ) : productFibration.multiplicity b = 1 := rfl

namespace Prep

open TopologicalSpace

/-- A branch of `w ↦ w^{1/q}` on the ball `B(b, ‖b‖)`, `b ≠ 0`. -/
noncomputable def rootBranch (q : ℕ) (b w : ℂ) : ℂ :=
  Complex.exp (Complex.log b / q) * Complex.exp (Complex.log (w / b) / q)

/-- The ball `B(c, r)` is homeomorphic to `ℂ`, with `c ↦ 0`. -/
noncomputable def ballHomeomorph (c : ℂ) {r : ℝ} (hr : 0 < r) : Metric.ball c r ≃ₜ ℂ :=
  ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target (E := ℂ) c hr).symm).trans
    (OpenPartialHomeomorph.univBall (E := ℂ) c r).toHomeomorphSourceTarget.symm).trans
    ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source (E := ℂ) c r)).trans
      (Homeomorph.Set.univ ℂ))

theorem rootBranch_ne_zero (q : ℕ) (b w : ℂ) : rootBranch q b w ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

theorem rootBranch_pow (q : ℕ) (hq : q ≠ 0) {b w : ℂ} (hb : b ≠ 0) (hw : w ≠ 0) :
    rootBranch q b w ^ q = w := by
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq
  rw [rootBranch, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    mul_div_cancel₀ _ hq', mul_div_cancel₀ _ hq', Complex.exp_log hb,
    Complex.exp_log (div_ne_zero hw hb), mul_div_cancel₀ _ hb]

theorem ne_zero_of_mem_ball {b w : ℂ} (hw : w ∈ Metric.ball b ‖b‖) : w ≠ 0 := by
  rintro rfl
  rw [Metric.mem_ball, dist_zero_left] at hw
  exact lt_irrefl _ hw

theorem div_mem_slitPlane {b w : ℂ} (hb : b ≠ 0) (hw : w ∈ Metric.ball b ‖b‖) :
    w / b ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  have h1 : ‖w / b - 1‖ < 1 := by
    rw [div_sub_one hb, norm_div, div_lt_one hb', ← dist_eq_norm]
    exact hw
  have h2 := Complex.abs_re_le_norm (w / b - 1)
  rw [Complex.sub_re, Complex.one_re] at h2
  linarith [(abs_le.1 h2).1]

theorem continuousOn_rootBranch (q : ℕ) {b : ℂ} (hb : b ≠ 0) :
    ContinuousOn (rootBranch q b) (Metric.ball b ‖b‖) := by
  intro w hw
  refine ContinuousAt.continuousWithinAt ?_
  refine continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp ?_)
  exact ((continuousAt_id.div_const b).clog (div_mem_slitPlane hb hw)).div_const _

theorem continuous_circle_coe : Continuous ((↑) : Circle → ℂ) := continuous_subtype_val

/-- In a commutative group, from `a p + c q = 1` and `r^q = u^p`, the element `v = r^a u^c`
satisfies `v^p = r` and `v^q = u`. -/
theorem bezout_zpow {G : Type*} [CommGroup G] {r u : G} {a c p q : ℤ} (h : a * p + c * q = 1)
    (hr : r ^ q = u ^ p) : (r ^ a * u ^ c) ^ p = r ∧ (r ^ a * u ^ c) ^ q = u := by
  constructor
  · rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm c p, zpow_mul u p c, ← hr, ← zpow_mul,
      ← zpow_add, mul_comm q c, h, zpow_one]
  · rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm a q, zpow_mul r q a, hr, ← zpow_mul,
      ← zpow_add, mul_comm p a, h, zpow_one]

theorem ballHomeomorph_center (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ballHomeomorph c hr ⟨c, Metric.mem_ball_self hr⟩ = 0 :=
  OpenPartialHomeomorph.univBall_symm_apply_center c r

section LocalModel

variable (p : ℤ) (q : ℕ)

theorem continuous_localModel : Continuous (SeifertFibration.localModel p q) := by
  have h : Continuous fun x : ℂ × Circle => x.2 ^ (-p) :=
    (continuous_snd : Continuous (Prod.snd : ℂ × Circle → Circle)).zpow (-p)
  exact (continuous_fst.pow q).mul (continuous_circle_coe.comp h)

theorem localModel_apply (z : ℂ) (u : Circle) :
    SeifertFibration.localModel p q (z, u) = z ^ q * (u : ℂ) ^ (-p) := by
  rw [SeifertFibration.localModel, Circle.coe_zpow]

theorem localModel_apply' (x : ℂ × Circle) :
    SeifertFibration.localModel p q x = x.1 ^ q * (x.2 : ℂ) ^ (-p) :=
  localModel_apply p q x.1 x.2

theorem norm_localModel (x : ℂ × Circle) : ‖SeifertFibration.localModel p q x‖ = ‖x.1‖ ^ q := by
  rw [SeifertFibration.localModel, norm_mul, norm_pow, Circle.norm_coe, mul_one]

end LocalModel

section Trivialisation

variable (p : ℤ) (q : ℕ) (b : ℂ)

/-- The part of the open solid torus lying over the ball `B(b, ‖b‖)`. -/
abbrev Over : Set (ℂ × Circle) := SeifertFibration.localModel p q ⁻¹' Metric.ball b ‖b‖

variable {p q b}

theorem norm_div_rootBranch (hq : q ≠ 0) (hb : b ≠ 0) (x : Over p q b) :
    ‖(x : ℂ × Circle).1 / rootBranch q b (SeifertFibration.localModel p q x)‖ = 1 := by
  have h1 := rootBranch_pow q hq hb (ne_zero_of_mem_ball x.2)
  have h2 : ‖(x : ℂ × Circle).1‖ = ‖rootBranch q b (SeifertFibration.localModel p q x)‖ := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hq).1 ?_
    rw [← norm_localModel p q (x : ℂ × Circle)]
    conv_rhs => rw [← norm_pow, h1]
  rw [norm_div, h2, div_self (norm_ne_zero_iff.2 (rootBranch_ne_zero q b _))]

/-- The point `z / w^{1/q}` of the circle, for `(z, u)` over `w`. -/
noncomputable def ratio (hq : q ≠ 0) (hb : b ≠ 0) (x : Over p q b) : Circle :=
  ⟨(x : ℂ × Circle).1 / rootBranch q b (SeifertFibration.localModel p q x),
    mem_sphere_zero_iff_norm.2 (norm_div_rootBranch hq hb x)⟩

theorem coe_ratio (hq : q ≠ 0) (hb : b ≠ 0) (x : Over p q b) :
    (ratio hq hb x : ℂ) = (x : ℂ × Circle).1 / rootBranch q b (SeifertFibration.localModel p q x) :=
  rfl

theorem ratio_zpow (hq : q ≠ 0) (hb : b ≠ 0) (x : Over p q b) :
    ratio hq hb x ^ (q : ℤ) = (x : ℂ × Circle).2 ^ p := by
  have hw := ne_zero_of_mem_ball x.2
  have hz : (x : ℂ × Circle).1 ≠ 0 := by
    intro h0
    apply hw
    show SeifertFibration.localModel p q x = 0
    rw [localModel_apply', h0, zero_pow hq, zero_mul]
  apply Circle.coe_injective
  rw [Circle.coe_zpow, Circle.coe_zpow, coe_ratio, zpow_natCast, div_pow,
    rootBranch_pow q hq hb hw, localModel_apply', zpow_neg, ← div_eq_mul_inv,
    div_div_cancel₀ (pow_ne_zero _ hz)]

theorem localModel_section (hq : q ≠ 0) (hb : b ≠ 0) {w : ℂ} (hw : w ≠ 0) (t : Circle) :
    SeifertFibration.localModel p q (rootBranch q b w * ((t ^ p : Circle) : ℂ), t ^ q) = w := by
  have h : ((t ^ p) ^ q * (t ^ q) ^ (-p) : Circle) = 1 := by group
  have h' := congrArg ((↑) : Circle → ℂ) h
  push_cast at h'
  rw [localModel_apply]
  push_cast
  rw [mul_pow, rootBranch_pow q hq hb hw, mul_assoc, h', mul_one]

theorem ratio_section (hq : q ≠ 0) (hb : b ≠ 0) {w : ℂ} (hw : w ∈ Metric.ball b ‖b‖) (t : Circle)
    (hx : ((rootBranch q b w * ((t ^ p : Circle) : ℂ), t ^ q) : ℂ × Circle) ∈ Over p q b) :
    ratio hq hb ⟨_, hx⟩ = t ^ p := by
  apply Circle.coe_injective
  rw [coe_ratio]
  show (rootBranch q b w * ((t ^ p : Circle) : ℂ)) / rootBranch q b
    (SeifertFibration.localModel p q (rootBranch q b w * ((t ^ p : Circle) : ℂ), t ^ q)) = _
  rw [localModel_section hq hb (ne_zero_of_mem_ball hw) t,
    mul_div_cancel_left₀ _ (rootBranch_ne_zero q b w)]

/-- The trivialisation of the local model over the ball `B(b, ‖b‖)`, `b ≠ 0`:
`(z, u) ↦ (w, (z / w^{1/q})^a u^c)` with `w = z^q u^{-p}` and `a p + c q = 1`, with inverse
`(w, t) ↦ (w^{1/q} t^p, t^q)`. -/
noncomputable def trivialisation (hq : q ≠ 0) (hb : b ≠ 0) {a c : ℤ} (h : a * p + c * q = 1) :
    Over p q b ≃ₜ Metric.ball b ‖b‖ × Circle where
  toFun x := (⟨SeifertFibration.localModel p q x, x.2⟩,
    ratio hq hb x ^ a * (x : ℂ × Circle).2 ^ c)
  invFun y := ⟨(rootBranch q b y.1 * ((y.2 ^ p : Circle) : ℂ), y.2 ^ q), by
    show SeifertFibration.localModel p q _ ∈ Metric.ball b ‖b‖
    rw [localModel_section hq hb (ne_zero_of_mem_ball y.1.2)]
    exact y.1.2⟩
  left_inv x := by
    obtain ⟨h1, h2⟩ := bezout_zpow h (ratio_zpow hq hb x)
    rw [zpow_natCast] at h2
    apply Subtype.ext
    refine Prod.ext ?_ h2
    show rootBranch q b _ * ((_ ^ p : Circle) : ℂ) = _
    rw [h1, coe_ratio, mul_div_cancel₀ _ (rootBranch_ne_zero q b _)]
  right_inv y := by
    obtain ⟨⟨w, hw⟩, t⟩ := y
    refine Prod.ext (Subtype.ext (localModel_section hq hb (ne_zero_of_mem_ball hw) t)) ?_
    show ratio hq hb ⟨_, _⟩ ^ a * (t ^ q) ^ c = t
    rw [ratio_section hq hb hw t, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add,
      mul_comm p a, mul_comm (q : ℤ) c, h, zpow_one]
  continuous_toFun := by
    have hw : Continuous fun x : Over p q b => SeifertFibration.localModel p q x :=
      (continuous_localModel p q).comp continuous_subtype_val
    have hz0 : Continuous fun x : Over p q b =>
        rootBranch q b (SeifertFibration.localModel p q x) :=
      (continuousOn_rootBranch q hb).comp_continuous hw fun x => x.2
    have hr : Continuous (ratio hq hb) :=
      Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).div hz0
        fun x => rootBranch_ne_zero q b _) _
    have hu : Continuous fun x : Over p q b => (x : ℂ × Circle).2 :=
      continuous_snd.comp continuous_subtype_val
    exact (hw.subtype_mk _).prodMk ((hr.zpow a).mul (hu.zpow c))
  continuous_invFun := by
    have hz0 : Continuous fun y : Metric.ball b ‖b‖ × Circle => rootBranch q b y.1 :=
      (continuousOn_rootBranch q hb).comp_continuous (continuous_subtype_val.comp continuous_fst)
        fun y => y.1.2
    have ht : Continuous fun y : Metric.ball b ‖b‖ × Circle => y.2 := continuous_snd
    exact Continuous.subtype_mk ((hz0.mul (continuous_circle_coe.comp (ht.zpow p))).prodMk
      (ht.pow q)) _

end Trivialisation

/-- The local model `SeifertFibration.localModel p q` from `ℂ × S¹` onto `ℂ`,
`(z, u) ↦ z^q u^{-p}` with `q ≥ 1` and `p` prime to `q`, as a Seifert fibration: one exceptional
fibre, the core `{0} × S¹`, of multiplicity `q`; over the ball `B(b, ‖b‖)` about any `b ≠ 0` the
fibration is the product, trivialised by `trivialisation`. -/
noncomputable def localModelFibration (p : ℤ) (q : ℕ) (hq : q ≠ 0) (hpq : IsCoprime p (q : ℤ)) :
    SeifertFibration (ℂ × Circle) ℂ where
  proj := ⟨SeifertFibration.localModel p q, continuous_localModel p q⟩
  surjective w := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w (Nat.pos_of_ne_zero hq)
    exact ⟨(z, 1), by simp [SeifertFibration.localModel, hz]⟩
  multiplicity w := if w = 0 then q else 1
  finite_singular := (Set.finite_singleton (0 : ℂ)).subset fun w hw => by
    by_contra h
    exact hw (if_neg h)
  exists_localModel w := by
    by_cases hw : w = 0
    · subst hw
      refine ⟨univ, isOpen_univ, mem_univ 0, p, by rw [if_pos rfl]; exact hpq,
        (Homeomorph.setCongr preimage_univ).trans (Homeomorph.Set.univ _),
        Homeomorph.Set.univ ℂ, rfl, fun x => ?_⟩
      rw [if_pos rfl]
      rfl
    · obtain ⟨a, c, h⟩ := hpq
      have hr : 0 < ‖w‖ := norm_pos_iff.2 hw
      refine ⟨Metric.ball w ‖w‖, Metric.isOpen_ball, Metric.mem_ball_self hr, 0,
        by rw [if_neg hw, Nat.cast_one]; exact isCoprime_one_right,
        (trivialisation hq hw h).trans ((ballHomeomorph w hr).prodCongr (Homeomorph.refl _)),
        ballHomeomorph w hr, ballHomeomorph_center w hr, fun x => ?_⟩
      rw [if_neg hw, SeifertFibration.localModel]
      simp only [pow_one, neg_zero, zpow_zero, Circle.coe_one, mul_one]
      rfl

end Prep

open Prep in
/-- The Seifert fibration of type `(1, 2)`: the open solid torus `ℂ × S¹ → ℂ`, `(z, u) ↦ z² u⁻¹`,
with one exceptional fibre of multiplicity `2` (the core circle), whose neighbouring regular fibres
wind once the short way and twice the long way. This is the local model of the source at
`(p, q) = (1, 2)`. At `0` the chart is the identity, the space being the local model itself; off
`0` the chart is `Prep.trivialisation`. -/
noncomputable def exceptionalFibration_prepWitness : SeifertFibration (ℂ × Circle) ℂ :=
  Prep.localModelFibration 1 2 two_ne_zero isCoprime_one_left

/-- The multiplicities of the fibration of type `(1, 2)`: `2` at `0` and `1` elsewhere. -/
theorem exceptionalFibration_prepWitness_multiplicity (w : ℂ) :
    exceptionalFibration_prepWitness.multiplicity w = if w = 0 then 2 else 1 := rfl

/-- The projection of the meridian disc `ℂ × {1}` of the fibration of type `(1, 2)` is two-to-one
except at the centre, where it is one-to-one, while that of the product `productFibration` is
one-to-one everywhere. -/
theorem exceptionalFibration_prepWitness_meridian (w : ℂ) :
    {z : ℂ | exceptionalFibration_prepWitness.proj (z, 1) = w}.ncard = (if w = 0 then 1 else 2) ∧
      {z : ℂ | productFibration.proj (z, 1) = w}.ncard = 1 := by
  refine ⟨localModel_meridian_ncard 1 two_pos w, ?_⟩
  have h : {z : ℂ | productFibration.proj (z, 1) = w} = {w} := by
    ext z
    exact Iff.rfl
  rw [h, Set.ncard_singleton]

/-- The Seifert fibration of type `(2, 5)`: the open solid torus `ℂ × S¹ → ℂ`,
`(z, u) ↦ z⁵ u⁻²`, with one exceptional fibre of multiplicity `5` (the core circle), whose
neighbouring regular fibres wind twice the short way and five times the long way; `2` is prime to
`5` by `(-2) · 2 + 1 · 5 = 1`. This is the local model of the source at `(p, q) = (2, 5)`. At `0`
the chart is the identity, the space being the local model itself; off `0` the chart is
`Prep.trivialisation`, built from the Bézout pair `(-2, 1)`. -/
noncomputable def twoFiveFibration : SeifertFibration (ℂ × Circle) ℂ :=
  Prep.localModelFibration 2 5 (by norm_num) ⟨-2, 1, by norm_num⟩

/-- The multiplicities of the fibration of type `(2, 5)`: `5` at `0` and `1` elsewhere. -/
theorem twoFiveFibration_multiplicity (w : ℂ) :
    twoFiveFibration.multiplicity w = if w = 0 then 5 else 1 := rfl

/-- The projection of the meridian disc `ℂ × {1}` of the fibration of type `(2, 5)` is
five-to-one except at the centre, where it is one-to-one, while that of the product
`productFibration` is one-to-one everywhere. -/
theorem twoFiveFibration_meridian (w : ℂ) :
    {z : ℂ | twoFiveFibration.proj (z, 1) = w}.ncard = (if w = 0 then 1 else 5) ∧
      {z : ℂ | productFibration.proj (z, 1) = w}.ncard = 1 :=
  ⟨localModel_meridian_ncard 2 (by norm_num) w,
    (exceptionalFibration_prepWitness_meridian w).2⟩

end SeifertFiberedSanity

namespace SeifertFiberedSanity

open Set Topology Filter

/-- Every point of the circle has a `q`-th root on the circle, `q ≥ 1`. An object of the test
`localModel_fibre_eq_leaf_iff_isCoprime`. -/
lemma circle_exists_pow_eq (w : Circle) {q : ℕ} (hq : q ≠ 0) : ∃ v : Circle, v ^ q = w :=
  ⟨Circle.exp ((w : ℂ).arg / q), by
    rw [← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hq),
      Circle.exp_arg]⟩

/-- The point `e^{2πi/n}` of the circle has order `n`, `n ≥ 1`. An object of the tests below. -/
lemma orderOf_exp {n : ℕ} (hn : n ≠ 0) : orderOf (Circle.exp (2 * Real.pi / n)) = n := by
  have h2 : ((Circle.exp (2 * Real.pi / n) : Circle) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I / n) := by
    rw [Circle.coe_exp]
    congr 1
    push_cast
    ring
  have h := (Complex.isPrimitiveRoot_exp n hn).eq_orderOf
  rw [← h2] at h
  exact (orderOf_injective Circle.coeHom Circle.coe_injective _).symm.trans h.symm

/-- For `q ≥ 1`, every fibre of `SeifertFibration.localModel p q` is a single leaf
`{(z v^p, u v^q) | v ∈ S¹}` (the core circle if `z = 0`, and otherwise a closed curve winding `p`
times the short way and `q` times the long way) exactly when `p` is prime to `q`. By
`localModel_leaf` a leaf through `(z, 1)` lies in one fibre; the content here is the converse,
that a fibre is no more than one leaf, and that this is exactly the case `gcd(p, q) = 1`: for
other `(p, q)` the fibre through `(1, 1)` contains the point `(e^{2πi/q}, 1)`, which is off its
leaf. -/
theorem localModel_fibre_eq_leaf_iff_isCoprime {p : ℤ} {q : ℕ} (hq : q ≠ 0) :
    (∀ (z : ℂ) (u : Circle),
      SeifertFibration.localModel p q ⁻¹' {SeifertFibration.localModel p q (z, u)} =
        Set.range fun v : Circle => ((z * ((v ^ p : Circle) : ℂ), u * v ^ q) : ℂ × Circle)) ↔
      IsCoprime p (q : ℤ) := by
  have hu : ∀ w : Circle, (w : ℂ) ^ p ≠ 0 := fun w => zpow_ne_zero _ (Circle.coe_ne_zero w)
  constructor
  ·
    intro h
    have hord : orderOf (Circle.exp (2 * Real.pi / q)) = q := orderOf_exp hq
    have hξq : Circle.exp (2 * Real.pi / q) ^ q = 1 := by
      have := pow_orderOf_eq_one (Circle.exp (2 * Real.pi / q))
      rwa [hord] at this
    have hmem : ((Circle.exp (2 * Real.pi / q) : ℂ), (1 : Circle)) ∈
        SeifertFibration.localModel p q ⁻¹' {SeifertFibration.localModel p q ((1 : ℂ), 1)} := by
      show ((Circle.exp (2 * Real.pi / q) : Circle) : ℂ) ^ q *
        (((1 : Circle) ^ (-p) : Circle) : ℂ) = (1 : ℂ) ^ q * (((1 : Circle) ^ (-p) : Circle) : ℂ)
      rw [← Circle.coe_pow, hξq, Circle.coe_one, one_pow]
    rw [h] at hmem
    obtain ⟨v, hv⟩ := hmem
    rw [Prod.mk.injEq, one_mul, one_mul] at hv
    obtain ⟨hvp, hvq⟩ := hv
    have hvp' : v ^ p = Circle.exp (2 * Real.pi / q) := Circle.coe_injective hvp
    obtain ⟨p', hp'⟩ := Int.gcd_dvd_left p q
    obtain ⟨q', hq'⟩ := Int.gcd_dvd_right p q
    have h1 : Circle.exp (2 * Real.pi / q) ^ q' = 1 := by
      have hpq' : p * q' = (q : ℤ) * p' := by linear_combination q' * hp' - p' * hq'
      rw [← hvp', ← zpow_mul, hpq', zpow_mul, zpow_natCast, hvq, one_zpow]
    have h2 : (q : ℤ) ∣ q' := by
      have := orderOf_dvd_iff_zpow_eq_one.2 h1
      rwa [hord] at this
    obtain ⟨m, hm⟩ := h2
    have hq'0 : q' ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq'
      exact hq (by exact_mod_cast hq')
    have h3 : ((Int.gcd p q : ℕ) : ℤ) * m = 1 := by
      have h4 : q' * (((Int.gcd p q : ℕ) : ℤ) * m - 1) = 0 := by
        linear_combination (-1 : ℤ) * hm - m * hq'
      rcases mul_eq_zero.1 h4 with h5 | h5
      · exact absurd h5 hq'0
      · linear_combination h5
    have h5 : ((Int.gcd p q : ℕ) : ℤ) = 1 :=
      Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg _) h3
    exact Int.isCoprime_iff_gcd_eq_one.2 (by exact_mod_cast h5)
  · intro hpq z u
    ext ⟨z', u'⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range, Prod.mk.injEq]
    constructor
    · intro h
      change z' ^ q * ((u' ^ (-p) : Circle) : ℂ) = z ^ q * ((u ^ (-p) : Circle) : ℂ) at h
      rw [Circle.coe_zpow, Circle.coe_zpow, zpow_neg, zpow_neg, ← div_eq_mul_inv,
        ← div_eq_mul_inv, div_eq_div_iff (hu u') (hu u)] at h
      by_cases hz : z = 0
      ·
        subst hz
        rw [zero_pow hq, zero_mul, mul_eq_zero, or_iff_left (hu u), pow_eq_zero_iff hq] at h
        obtain ⟨v, hv⟩ := circle_exists_pow_eq (u⁻¹ * u') hq
        exact ⟨v, by rw [h, zero_mul], by rw [hv, mul_inv_cancel_left]⟩
      ·
        have hz' : z' ≠ 0 := by
          rintro rfl
          rw [zero_pow hq, zero_mul, eq_comm, mul_eq_zero, or_iff_left (hu u'),
            pow_eq_zero_iff hq] at h
          exact hz h
        have hnorm : ‖z'‖ = ‖z‖ := by
          have h' := congrArg norm h
          simp only [norm_mul, norm_pow, norm_zpow, Circle.norm_coe, one_zpow, mul_one] at h'
          exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hq).1 h'
        let r : Circle := ⟨z' / z, mem_sphere_zero_iff_norm.2 (by
          rw [norm_div, hnorm, div_self (norm_ne_zero_iff.2 hz)])⟩
        obtain ⟨a, c, hac⟩ := hpq
        have hr : r ^ (q : ℤ) = (u⁻¹ * u') ^ p := by
          apply Circle.coe_injective
          rw [Circle.coe_zpow, Circle.coe_zpow, Circle.coe_mul, Circle.coe_inv]
          show (z' / z) ^ (q : ℤ) = ((u : ℂ)⁻¹ * (u' : ℂ)) ^ p
          rw [zpow_natCast, div_pow, mul_zpow, inv_zpow, div_eq_iff (pow_ne_zero _ hz),
            mul_assoc, mul_comm _ (z ^ q), ← h, mul_comm (z' ^ q), inv_mul_cancel_left₀ (hu u)]
        obtain ⟨h1, h2⟩ := Prep.bezout_zpow hac hr
        refine ⟨r ^ a * (u⁻¹ * u') ^ c, ?_, ?_⟩
        · rw [h1]
          show z * (z' / z) = z'
          rw [mul_div_cancel₀ _ hz]
        · rw [← zpow_natCast, h2, mul_inv_cancel_left]
    ·
      rintro ⟨v, rfl, rfl⟩
      show (z * ((v ^ p : Circle) : ℂ)) ^ q * (((u * v ^ q) ^ (-p) : Circle) : ℂ) =
        z ^ q * ((u ^ (-p) : Circle) : ℂ)
      have h : (v ^ q) ^ (-p) = ((v ^ p) ^ q)⁻¹ := by group
      rw [mul_zpow, h, mul_pow, Circle.coe_mul, Circle.coe_inv, Circle.coe_pow]
      have hv : ((v ^ p : Circle) : ℂ) ^ q ≠ 0 := pow_ne_zero _ (Circle.coe_ne_zero _)
      field_simp

end SeifertFiberedSanity

namespace SeifertFiberedSanity

open Set Topology

section Fibration

variable {M B : Type*} [TopologicalSpace M] [TopologicalSpace B] [T2Space M] [T2Space B]

/-- The multiplicity of a fibre is determined by the projection near the fibre: if the
projection `p` of a Seifert fibration has, at the point `b`, a chart of type `(k, q)` with
`q ≠ 0` and `k` prime to `q`, then the multiplicity of `b` is `q`. The chart consists of a set
`U` containing `b` and homeomorphisms `φ : p ⁻¹' U ≃ₜ ℂ × S¹` and `ψ : U ≃ₜ ℂ` with `ψ b = 0`
that carry `p` to the local model `(z, u) ↦ z ^ q * u ^ (-k)`. -/
theorem SeifertFibration.multiplicity_eq_of_chart (S : SeifertFibration M B) {p : M → B}
    (hp : ⇑S.proj = p) {b : B} {U : Set B} (hb : b ∈ U) {k : ℤ} {q : ℕ} (hq : q ≠ 0)
    (hkq : IsCoprime k (q : ℤ)) (φ : p ⁻¹' U ≃ₜ ℂ × Circle) (ψ : U ≃ₜ ℂ) (h0 : ψ ⟨b, hb⟩ = 0)
    (h : ∀ x : p ⁻¹' U, ψ ⟨p x, x.2⟩ = SeifertFibration.localModel k q (φ x)) :
    S.multiplicity b = q := by
  subst hp
  obtain ⟨U', hU', hb', k', hk', φ', ψ', h0', h'⟩ := S.exists_localModel b
  exact (SeifertModel.eq_of_charts hU' hb hb' hq (SeifertFibration.multiplicity_pos S b).ne' hkq
    hk' φ ψ h0 h φ' ψ' h0' h').symm

/-- The multiplicities are not a choice: two Seifert fibrations with the same projection have
the same multiplicity at every point of the base. -/
theorem SeifertFibration.multiplicity_eq_of_proj_eq (S S' : SeifertFibration M B)
    (h : ⇑S.proj = ⇑S'.proj) : S.multiplicity = S'.multiplicity := by
  funext b
  obtain ⟨U', -, hb', k', hk', φ', ψ', h0', h'⟩ := S'.exists_localModel b
  exact SeifertFibration.multiplicity_eq_of_chart S h hb'
    (SeifertFibration.multiplicity_pos S' b).ne' hk' φ' ψ' h0' h'

/-- Every fibre of a Seifert fibration is a circle. -/
theorem SeifertFibration.nonempty_fibre_homeomorph_circle (S : SeifertFibration M B) (b : B) :
    Nonempty (S.proj ⁻¹' {b} ≃ₜ Circle) := by
  obtain ⟨U, -, hb, k, -, φ, ψ, h0, h⟩ := S.exists_localModel b
  have hq : S.multiplicity b ≠ 0 := (SeifertFibration.multiplicity_pos S b).ne'
  have hmem : ∀ x : S.proj ⁻¹' {b}, (x : M) ∈ S.proj ⁻¹' U := fun x => by
    show S.proj x ∈ U
    rw [show S.proj x = b from x.2]
    exact hb
  have hcore : ∀ x : S.proj ⁻¹' {b}, (φ ⟨x, hmem x⟩).1 = 0 := fun x => by
    have h1 := h ⟨x, hmem x⟩
    have h2 : (⟨S.proj x, hmem x⟩ : U) = ⟨b, hb⟩ := Subtype.ext x.2
    rw [h2, h0, SeifertFibration.localModel] at h1
    rcases mul_eq_zero.1 h1.symm with h3 | h3
    · exact (pow_eq_zero_iff hq).1 h3
    · exact absurd h3 (Circle.coe_ne_zero _)
  have hfib : ∀ u : Circle, S.proj (φ.symm ((0 : ℂ), u) : M) = b := fun u => by
    have h1 := h (φ.symm ((0 : ℂ), u))
    rw [φ.apply_symm_apply, SeifertFibration.localModel, zero_pow hq, zero_mul] at h1
    exact congrArg Subtype.val (ψ.injective (h1.trans h0.symm))
  exact ⟨{ toFun := fun x => (φ ⟨x, hmem x⟩).2
           invFun := fun u => ⟨(φ.symm ((0 : ℂ), u) : M), hfib u⟩
           left_inv := fun x => by
             apply Subtype.ext
             show ((φ.symm ((0 : ℂ), (φ ⟨x, hmem x⟩).2)) : M) = x
             rw [← hcore x, Prod.mk.eta, φ.symm_apply_apply]
           right_inv := fun u => by
             show (φ ⟨(φ.symm ((0 : ℂ), u) : M), _⟩).2 = u
             rw [Subtype.coe_eta, φ.apply_symm_apply]
           continuous_toFun := continuous_snd.comp (φ.continuous.comp
             (continuous_subtype_val.subtype_mk _))
           continuous_invFun := (continuous_subtype_val.comp (φ.symm.continuous.comp
             (continuous_const.prodMk continuous_id))).subtype_mk _ }⟩

/-- A Seifert fibration has only finitely many exceptional fibres: the points of the base of
multiplicity at least two form a finite set. -/
theorem SeifertFibration.finite_two_le_multiplicity (S : SeifertFibration M B) :
    {b | 2 ≤ S.multiplicity b}.Finite :=
  S.finite_singular.subset fun b (hb : 2 ≤ S.multiplicity b) => by
    show S.multiplicity b ≠ 1
    omega

/-- Away from the exceptional fibres the projection is a locally trivial circle bundle: a point
`b` of multiplicity one has an open neighbourhood `U` over which the total space is the product
`U × S¹`, the projection being the first coordinate. -/
theorem SeifertFibration.exists_homeomorph_prod_of_multiplicity_eq_one (S : SeifertFibration M B)
    {b : B} (hb1 : S.multiplicity b = 1) :
    ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ e : S.proj ⁻¹' U ≃ₜ U × Circle,
      ∀ x : S.proj ⁻¹' U, (e x).1 = ⟨S.proj x, x.2⟩ := by
  obtain ⟨U, hU, hb, k, -, φ, ψ, -, h⟩ := S.exists_localModel b
  rw [hb1] at h
  have hmodel : ∀ y : ℂ × Circle, SeifertFibration.localModel k 1 y =
      y.1 * ((y.2 ^ (-k) : Circle) : ℂ) := fun y => by
    rw [SeifertFibration.localModel, pow_one]
  have hinv : ∀ y : U × Circle,
      (⟨S.proj (φ.symm (ψ y.1 * ((y.2 ^ k : Circle) : ℂ), y.2) : M),
        (φ.symm (ψ y.1 * ((y.2 ^ k : Circle) : ℂ), y.2)).2⟩ : U) = y.1 := fun y => by
    apply ψ.injective
    rw [h, φ.apply_symm_apply, hmodel, mul_assoc, ← Circle.coe_mul, ← zpow_add, add_neg_cancel,
      zpow_zero, Circle.coe_one, mul_one]
  refine ⟨U, hU, hb, { toFun := fun x => (⟨S.proj x, x.2⟩, (φ x).2)
                       invFun := fun y => φ.symm (ψ y.1 * ((y.2 ^ k : Circle) : ℂ), y.2)
                       left_inv := fun x => ?_
                       right_inv := fun y => ?_
                       continuous_toFun := ?_
                       continuous_invFun := ?_ }, fun _ => rfl⟩
  · show φ.symm (ψ ⟨S.proj x, x.2⟩ * (((φ x).2 ^ k : Circle) : ℂ), (φ x).2) = x
    rw [h, hmodel, mul_assoc, ← Circle.coe_mul, ← zpow_add, neg_add_cancel, zpow_zero,
      Circle.coe_one, mul_one, Prod.mk.eta, φ.symm_apply_apply]
  · refine Prod.ext (hinv y) ?_
    show (φ (φ.symm (ψ y.1 * ((y.2 ^ k : Circle) : ℂ), y.2))).2 = y.2
    rw [φ.apply_symm_apply]
  · exact ((S.proj.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp φ.continuous)
  · have h1 : Continuous fun y : U × Circle => ((y.2 ^ k : Circle) : ℂ) :=
      continuous_subtype_val.comp
        ((continuous_snd : Continuous (Prod.snd : U × Circle → Circle)).zpow k)
    exact φ.symm.continuous.comp
      (((ψ.continuous.comp continuous_fst).mul h1).prodMk continuous_snd)

/-- The base of a Seifert fibration is a surface: every point of the base has an open
neighbourhood homeomorphic to the plane. -/
theorem SeifertFibration.exists_homeomorph_plane (S : SeifertFibration M B) (b : B) :
    ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ Nonempty (U ≃ₜ ℂ) := by
  obtain ⟨U, hU, hb, -, -, -, ψ, -, -⟩ := S.exists_localModel b
  exact ⟨U, hU, hb, ⟨ψ⟩⟩

/-- The total space of a Seifert fibration is a three-manifold: every point has an open
neighbourhood homeomorphic to the open solid torus `ℂ × S¹`. -/
theorem SeifertFibration.exists_homeomorph_solidTorus (S : SeifertFibration M B) (x : M) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ Nonempty (V ≃ₜ ℂ × Circle) := by
  obtain ⟨U, hU, hb, -, -, φ, -, -, -⟩ := S.exists_localModel (S.proj x)
  exact ⟨S.proj ⁻¹' U, hU.preimage S.proj.continuous, hb, ⟨φ⟩⟩

/-- The local type of an exceptional fibre can be normalised as in the source: at a point `b` of
multiplicity `n ≥ 2` there is a chart in which the projection is the model
`(z, u) ↦ z ^ n * u ^ (-m)` with `m` prime to `n` and `0 < m < n`. -/
theorem SeifertFibration.exists_chart_normalised (S : SeifertFibration M B) {b : B}
    (hb2 : 2 ≤ S.multiplicity b) :
    ∃ m : ℕ, 0 < m ∧ m < S.multiplicity b ∧ Nat.Coprime m (S.multiplicity b) ∧
      ∃ U : Set B, IsOpen U ∧ ∃ hb : b ∈ U, ∃ (φ : S.proj ⁻¹' U ≃ₜ ℂ × Circle) (ψ : U ≃ₜ ℂ),
        ψ ⟨b, hb⟩ = 0 ∧ ∀ x : S.proj ⁻¹' U,
          ψ ⟨S.proj x, x.2⟩ = SeifertFibration.localModel m (S.multiplicity b) (φ x) := by
  obtain ⟨U, hU, hb, k, hk, φ, ψ, h0, h⟩ := S.exists_localModel b
  generalize S.multiplicity b = q at hb2 hk h ⊢
  have hq0 : (0 : ℤ) < q := by exact_mod_cast (by omega : 0 < q)
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k hq0.ne')
  have hmq : (m : ℤ) < q := hm ▸ Int.emod_lt_of_pos k hq0
  have hkm : (m : ℤ) + q * (k / q) = k := hm ▸ Int.emod_add_mul_ediv k q
  have hcop : IsCoprime (m : ℤ) (q : ℤ) := by
    have h1 : (m : ℤ) = k + q * (-(k / q)) := by linarith
    rw [h1]
    exact hk.add_mul_left_left _
  refine ⟨m, ?_, by exact_mod_cast hmq, Nat.isCoprime_iff_coprime.1 hcop, U, hU, hb,
    φ.trans (SeifertModel.twistHomeomorph (-(k / q))), ψ, h0, fun x => ?_⟩
  · rcases Nat.eq_zero_or_pos m with h0m | h0m
    · subst h0m
      rw [Nat.cast_zero, isCoprime_zero_left] at hcop
      have h1 := Int.natAbs_of_isUnit hcop
      rw [Int.natAbs_natCast] at h1
      omega
    · exact h0m
  · rw [h x, SeifertFibration.localModel, SeifertFibration.localModel]
    show _ = (SeifertModel.twistHomeomorph (-(k / q)) (φ x)).1 ^ q *
      (((SeifertModel.twistHomeomorph (-(k / q)) (φ x)).2 ^ (-(m : ℤ)) : Circle) : ℂ)
    rw [SeifertModel.pow_mul_zpow_twistHomeomorph, hkm]

end Fibration

section Values

/-- The product has no exceptional fibre, whatever the charts: every Seifert fibration whose
projection is the projection `ℂ × S¹ → ℂ` has multiplicity one at every point. -/
theorem multiplicity_eq_one_of_proj_eq_fst (S : SeifertFibration (ℂ × Circle) ℂ)
    (h : ⇑S.proj = Prod.fst) (b : ℂ) : S.multiplicity b = 1 := by
  rw [SeifertFibration.multiplicity_eq_of_proj_eq S productFibration h]
  rfl

/-- The value of the source for its model: every Seifert fibration whose projection is the
local model `(z, u) ↦ z ^ q * u ^ (-p)`, with `q ≠ 0` and `p` prime to `q`, has multiplicity `q`
at the centre and multiplicity one at every other point. -/
theorem multiplicity_eq_of_proj_eq_localModel {p : ℤ} {q : ℕ} (hq : q ≠ 0)
    (hpq : IsCoprime p (q : ℤ)) (S : SeifertFibration (ℂ × Circle) ℂ)
    (h : ⇑S.proj = SeifertFibration.localModel p q) (w : ℂ) :
    S.multiplicity w = if w = 0 then q else 1 := by
  rw [SeifertFibration.multiplicity_eq_of_proj_eq S (Prep.localModelFibration p q hq hpq) h]
  rfl

/-- The product over a surface: if every point of `B` has an open neighbourhood homeomorphic to
the plane, then the projection `B × S¹ → B` is a Seifert fibration in which every fibre has
multiplicity one. -/
theorem exists_seifertFibration_fst_of_charts {B : Type*} [TopologicalSpace B] [T2Space B]
    (hB : ∀ b : B, ∃ U : Set B, IsOpen U ∧ ∃ hb : b ∈ U, ∃ ψ : U ≃ₜ ℂ, ψ ⟨b, hb⟩ = 0) :
    ∃ S : SeifertFibration (B × Circle) B, ⇑S.proj = Prod.fst ∧ ∀ b, S.multiplicity b = 1 := by
  refine ⟨{ proj := ⟨Prod.fst, continuous_fst⟩
            surjective := fun b => ⟨(b, 1), rfl⟩
            multiplicity := fun _ => 1
            finite_singular := by simp
            exists_localModel := fun b => ?_ }, rfl, fun _ => rfl⟩
  obtain ⟨U, hU, hb, ψ, h0⟩ := hB b
  obtain ⟨φ, hφ⟩ := SeifertModel.exists_chart_fst ψ
  refine ⟨U, hU, hb, 0, ?_, φ, ψ, h0, fun x => ?_⟩
  · rw [Nat.cast_one]
    exact isCoprime_one_right
  · rw [SeifertFibration.localModel, pow_one, neg_zero, zpow_zero, Circle.coe_one, mul_one]
    exact hφ x

/-- The example of the source: the three-torus `T² × S¹` fibres over the torus `T²` by the
projection, and every fibre has multiplicity one. -/
theorem exists_seifertFibration_torus :
    ∃ S : SeifertFibration ((Circle × Circle) × Circle) (Circle × Circle),
      ⇑S.proj = Prod.fst ∧ ∀ b, S.multiplicity b = 1 :=
  exists_seifertFibration_fst_of_charts SeifertModel.exists_chart_torus

/-- The three-torus has no exceptional fibre, whatever the charts: every Seifert fibration whose
projection is the projection `T² × S¹ → T²` has multiplicity one at every point. -/
theorem multiplicity_eq_one_of_proj_eq_fst_torus
    (S : SeifertFibration ((Circle × Circle) × Circle) (Circle × Circle))
    (h : ⇑S.proj = Prod.fst) (b : Circle × Circle) : S.multiplicity b = 1 := by
  obtain ⟨S', hS', h1⟩ := exists_seifertFibration_torus
  rw [SeifertFibration.multiplicity_eq_of_proj_eq S S' (h.trans hS'.symm)]
  exact h1 b

/-- Something that is not a Seifert fibration: the projection `ℂ × ℝ → ℂ`, whose fibres are
lines. -/
theorem not_exists_seifertFibration_fst_real :
    ¬ ∃ S : SeifertFibration (ℂ × ℝ) ℂ, ⇑S.proj = Prod.fst := by
  rintro ⟨S, hS⟩
  obtain ⟨e⟩ := SeifertFibration.nonempty_fibre_homeomorph_circle S 0
  have : CompactSpace (S.proj ⁻¹' {(0 : ℂ)}) := e.symm.compactSpace
  have h1 : IsCompact (Set.range fun x : S.proj ⁻¹' {(0 : ℂ)} => (x : ℂ × ℝ).2) :=
    isCompact_range (continuous_snd.comp continuous_subtype_val)
  have h2 : (Set.range fun x : S.proj ⁻¹' {(0 : ℂ)} => (x : ℂ × ℝ).2) = univ :=
    eq_univ_of_forall fun t => ⟨⟨((0 : ℂ), t), by show S.proj (0, t) = 0; rw [hS]⟩, rfl⟩
  rw [h2] at h1
  exact noncompact_univ ℝ h1

/-- Something that is not a Seifert fibration: the map `(z, u) ↦ z²` of the open solid torus
onto the plane, the local model without its twist. Its fibre over `1` consists of two
circles. -/
theorem not_exists_seifertFibration_sq :
    ¬ ∃ S : SeifertFibration (ℂ × Circle) ℂ, ∀ x, S.proj x = x.1 ^ 2 := by
  rintro ⟨S, hS⟩
  obtain ⟨e⟩ := SeifertFibration.nonempty_fibre_homeomorph_circle S 1
  have : ConnectedSpace (S.proj ⁻¹' {(1 : ℂ)}) :=
    e.symm.surjective.connectedSpace e.symm.continuous
  have hf : Continuous fun x : S.proj ⁻¹' {(1 : ℂ)} => ((x : ℂ × Circle).1).re :=
    Complex.continuous_re.comp (continuous_fst.comp continuous_subtype_val)
  have ha : ((1 : ℂ), (1 : Circle)) ∈ S.proj ⁻¹' {(1 : ℂ)} := by
    show S.proj _ = 1
    rw [hS, one_pow]
  have hb : ((-1 : ℂ), (1 : Circle)) ∈ S.proj ⁻¹' {(1 : ℂ)} := by
    show S.proj _ = 1
    rw [hS, neg_one_sq]
  obtain ⟨x, hx⟩ : (0 : ℝ) ∈ Set.range fun x : S.proj ⁻¹' {(1 : ℂ)} =>
      ((x : ℂ × Circle).1).re :=
    intermediate_value_univ (⟨_, hb⟩ : S.proj ⁻¹' {(1 : ℂ)}) ⟨_, ha⟩ hf
      ⟨by norm_num, by norm_num⟩
  have h1 : (x : ℂ × Circle).1 ^ 2 = 1 := by
    rw [← hS]
    exact x.2
  have hx' : ((x : ℂ × Circle).1).re = 0 := hx
  rcases mul_self_eq_one_iff.1 ((sq _).symm.trans h1) with h2 | h2
  all_goals
    rw [h2] at hx'
    norm_num at hx'

/-- Something that is not a Seifert fibration, by the finiteness of the set of singular points
alone: the disjoint union of countably many fibred solid tori of type `(1, 2)`, the map
`(n, (z, u)) ↦ (n, z² u⁻¹)` from `ℕ × (ℂ × S¹)` onto `ℕ × ℂ`. Every point of the base has a chart
of a Seifert fibration (`SeifertModel.exists_chart_familyProj`), and the fibres over the points
`(n, 0)` have multiplicity two, so there are infinitely many exceptional fibres. -/
theorem not_exists_seifertFibration_family :
    ¬ ∃ S : SeifertFibration (ℕ × (ℂ × Circle)) (ℕ × ℂ),
      ∀ x : ℕ × (ℂ × Circle), S.proj x = (x.1, x.2.1 ^ 2 * ((x.2.2⁻¹ : Circle) : ℂ)) := by
  rintro ⟨S, hS⟩
  have hS' : ⇑S.proj = ⇑(SeifertModel.familyProj ℕ) := funext fun x => by
    rw [hS x, SeifertModel.familyProj_apply, SeifertModel.sqDiv_apply, zpow_neg_one]
  have h2 : ∀ n : ℕ, S.multiplicity (n, 0) = 2 := fun n => by
    obtain ⟨U, -, hb, k, hk, φ, ψ, h0, h⟩ :=
      SeifertModel.exists_chart_familyProj ((n, 0) : ℕ × ℂ)
    rw [if_pos rfl] at hk
    exact SeifertFibration.multiplicity_eq_of_chart S hS' hb two_ne_zero hk φ ψ h0 fun x => by
      rw [h x, if_pos rfl]
      rfl
  exact S.finite_singular.not_infinite (Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => ((n, 0) : ℕ × ℂ)) (fun _ _ hab => (Prod.ext_iff.1 hab).1) fun n => by
      show S.multiplicity (n, 0) ≠ 1
      rw [h2]
      norm_num)

end Values

section Decomposition

variable {M B : Type*} [TopologicalSpace M] [TopologicalSpace B] [T2Space M] [T2Space B]

/-- The link with the notion `Manifold3.SeifertFibration`, a Seifert fibration as a decomposition
into circles: for a Seifert fibration `p : M → B` of an orientable 3-manifold `M`, the
decomposition of `M` into the fibres of `p` is a Seifert fibration in that sense. Every fibre is a
circle, and the part of `M` over a closed disc about a point `b` of the base is a fibred solid
torus of type `(k, q)`, where `q` is the multiplicity of `b`. -/
theorem SeifertFibration.exists_fibres_eq_ker (S : SeifertFibration M B)
    (hM : Manifold3.IsOrientableManifold M) :
    ∃ F : Manifold3.SeifertFibration M, F.fibres = Setoid.ker S.proj := by
  have hclass : ∀ c ∈ (Setoid.ker S.proj).classes, ∃ b, c = S.proj ⁻¹' {b} := by
    rintro c ⟨x, rfl⟩
    exact ⟨S.proj x, rfl⟩
  refine ⟨{ isOrientableManifold := hM
            fibres := Setoid.ker S.proj
            isCircle := fun c hc => ?_
            exists_fibredSolidTorus := fun c hc => ?_ }, rfl⟩
  · obtain ⟨b, rfl⟩ := hclass c hc
    exact SeifertFibration.nonempty_fibre_homeomorph_circle S b
  · obtain ⟨b, rfl⟩ := hclass c hc
    obtain ⟨U, hU, hb, k, hk, φ, ψ, h0, h⟩ := S.exists_localModel b
    have hq : S.multiplicity b ≠ 0 := (SeifertFibration.multiplicity_pos S b).ne'
    generalize S.multiplicity b = q at hk h hq
    have hnorm : ∀ x : S.proj ⁻¹' U, ‖ψ ⟨S.proj x, x.2⟩‖ = ‖(φ x).1‖ ^ q := fun x => by
      rw [h x, Prep.norm_localModel]
    have hNU : ∀ x ∈ S.proj ⁻¹' {b' | ∃ hb' : b' ∈ U, ‖ψ ⟨b', hb'⟩‖ ≤ 1}, x ∈ S.proj ⁻¹' U :=
      fun x hx => Exists.fst hx
    have hle : ∀ x (hx : x ∈ S.proj ⁻¹' {b' | ∃ hb' : b' ∈ U, ‖ψ ⟨b', hb'⟩‖ ≤ 1}),
        ‖(φ ⟨x, hNU x hx⟩).1‖ ≤ 1 := fun x hx => by
      have h1 : ‖(φ ⟨x, hNU x hx⟩).1‖ ^ q ≤ 1 := by
        rw [← hnorm ⟨x, hNU x hx⟩]
        exact Exists.snd hx
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hq).1 h1
    have hinv : ∀ y : Metric.closedBall (0 : ℂ) 1 × Circle,
        (φ.symm ((y.1 : ℂ), y.2) : M) ∈
          S.proj ⁻¹' {b' | ∃ hb' : b' ∈ U, ‖ψ ⟨b', hb'⟩‖ ≤ 1} := fun y => by
      refine ⟨(φ.symm ((y.1 : ℂ), y.2)).2, ?_⟩
      rw [hnorm (φ.symm ((y.1 : ℂ), y.2)), φ.apply_symm_apply]
      exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 y.1.2)
    have hleaf := (localModel_fibre_eq_leaf_iff_isCoprime hq).2 hk
    refine ⟨S.proj ⁻¹' {b' | ∃ hb' : b' ∈ U, ‖ψ ⟨b', hb'⟩‖ ≤ 1}, k, q,
      { toFun := fun x => (⟨(φ ⟨x, hNU x x.2⟩).1, mem_closedBall_zero_iff.2 (hle x x.2)⟩,
          (φ ⟨x, hNU x x.2⟩).2)
        invFun := fun y => ⟨(φ.symm ((y.1 : ℂ), y.2) : M), hinv y⟩
        left_inv := fun x => Subtype.ext (by
          show ((φ.symm ((φ ⟨x, hNU x x.2⟩).1, (φ ⟨x, hNU x x.2⟩).2)) : M) = x
          rw [Prod.mk.eta, φ.symm_apply_apply])
        right_inv := fun y => by
          have h1 : φ ⟨(φ.symm ((y.1 : ℂ), y.2) : M), hNU _ (hinv y)⟩ = ((y.1 : ℂ), y.2) := by
            rw [Subtype.coe_eta, φ.apply_symm_apply]
          refine Prod.ext (Subtype.ext ?_) ?_
          · show (φ ⟨(φ.symm ((y.1 : ℂ), y.2) : M), hNU _ (hinv y)⟩).1 = y.1
            rw [h1]
          · show (φ ⟨(φ.symm ((y.1 : ℂ), y.2) : M), hNU _ (hinv y)⟩).2 = y.2
            rw [h1]
        continuous_toFun := by
          have hc : Continuous fun x : S.proj ⁻¹' {b' | ∃ hb' : b' ∈ U, ‖ψ ⟨b', hb'⟩‖ ≤ 1} =>
              φ ⟨x, hNU x x.2⟩ := φ.continuous.comp (continuous_subtype_val.subtype_mk _)
          exact ((continuous_fst.comp hc).subtype_mk _).prodMk (continuous_snd.comp hc)
        continuous_invFun := (continuous_subtype_val.comp (φ.symm.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))).subtype_mk _ },
      ?_, ?_, hk, Nat.cast_ne_zero.2 hq, ?_⟩
    · refine mem_nhdsSet_iff_exists.2 ⟨S.proj ⁻¹' (Subtype.val '' (ψ ⁻¹' Metric.ball 0 1)),
        (hU.isOpenMap_subtype_val _ (Metric.isOpen_ball.preimage ψ.continuous)).preimage
          S.proj.continuous, fun x hx => ?_, fun x hx => ?_⟩
      · refine ⟨⟨b, hb⟩, ?_, (hx : S.proj x = b).symm⟩
        show ψ ⟨b, hb⟩ ∈ Metric.ball 0 1
        rw [h0]
        exact Metric.mem_ball_self one_pos
      · obtain ⟨y, hy, hyx⟩ := hx
        have hxU : S.proj x ∈ U := hyx ▸ y.2
        refine ⟨hxU, ?_⟩
        have hy' : y = ⟨S.proj x, hxU⟩ := Subtype.ext hyx
        rw [← hy']
        exact (mem_ball_zero_iff.1 hy).le
    · intro d hd
      obtain ⟨b', rfl⟩ := hclass d hd
      rintro ⟨y, hy1, hy2⟩ x hx
      show S.proj x ∈ {b' | ∃ hb' : b' ∈ U, ‖ψ ⟨b', hb'⟩‖ ≤ 1}
      rw [show S.proj x = S.proj y from (hx : S.proj x = b').trans (hy1 : S.proj y = b').symm]
      exact hy2
    · refine Setoid.ext fun x y => ?_
      show S.proj x = S.proj y ↔ ∃ θ : Circle,
        (φ ⟨y, hNU y y.2⟩).1 = ((θ ^ k : Circle) : ℂ) * (φ ⟨x, hNU x x.2⟩).1 ∧
          (φ ⟨y, hNU y y.2⟩).2 = θ ^ (q : ℤ) * (φ ⟨x, hNU x x.2⟩).2
      have hA : S.proj x = S.proj y ↔ φ ⟨y, hNU y y.2⟩ ∈ SeifertFibration.localModel k q ⁻¹'
          {SeifertFibration.localModel k q ((φ ⟨x, hNU x x.2⟩).1, (φ ⟨x, hNU x x.2⟩).2)} := by
        constructor
        · intro hxy
          show SeifertFibration.localModel k q (φ ⟨y, hNU y y.2⟩) =
            SeifertFibration.localModel k q (φ ⟨x, hNU x x.2⟩)
          rw [← h ⟨y, hNU y y.2⟩, ← h ⟨x, hNU x x.2⟩]
          exact congrArg ψ (Subtype.ext hxy.symm)
        · intro hmem
          have h1 : ψ ⟨S.proj y, hNU y y.2⟩ = ψ ⟨S.proj x, hNU x x.2⟩ := by
            rw [h ⟨y, hNU y y.2⟩, h ⟨x, hNU x x.2⟩]
            exact hmem
          exact (congrArg Subtype.val (ψ.injective h1)).symm
      rw [hA, hleaf]
      constructor
      · rintro ⟨v, hv⟩
        refine ⟨v, ?_, ?_⟩
        · rw [← hv]
          exact mul_comm _ _
        · rw [← hv, zpow_natCast]
          exact mul_comm _ _
      · rintro ⟨θ, h1, h2⟩
        exact ⟨θ, Prod.ext (by rw [h1]; exact mul_comm _ _)
          (by rw [h2, zpow_natCast]; exact mul_comm _ _)⟩

/-- The converse link: the decomposition of a closed 3-manifold into the circles of a
`Manifold3.SeifertFibration` is given by a Seifert fibration over a surface, the projection to the
space of fibres. -/
theorem exists_ker_eq_fibres {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (F : Manifold3.SeifertFibration M) :
    ∃ (_ : T2Space (Quotient F.fibres)) (S : SeifertFibration M (Quotient F.fibres)),
      Setoid.ker S.proj = F.fibres := by
  obtain ⟨h, S, hS, -⟩ := F.exists_proj_eq_fibreMk
  exact ⟨h, S, hS ▸ Setoid.ker_mk_eq F.fibres⟩

/-- The total space of a Seifert fibration over a surface is a manifold without boundary.  The
Seifert fibrations of manifolds with boundary, such as the closed solid torus, are the
decompositions of `Manifold3.SeifertFibration`. -/
theorem SeifertFibration.boundary_eq_empty (S : SeifertFibration M B) :
    TopManifold.boundary 3 M = ∅ := by
  have h : TopManifold.boundary 3 (ℂ × Circle) = ∅ :=
    TopManifold.boundary_eq_empty_of_forall_exists_chart fun x =>
      TopManifold.exists_chart_prod (k := 2) (m := 1)
        ⟨Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, trivial⟩
        (TopManifold.exists_chart_circle x.2)
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨V, hV, hxV, ⟨e⟩⟩ := SeifertFibration.exists_homeomorph_solidTorus S x
  have hx' : (⟨x, hxV⟩ : V) ∈ TopManifold.boundary 3 V :=
    (TopManifold.boundary_subtype_of_isOpen hV).ge hx
  rw [← TopManifold.preimage_boundary e, h] at hx'
  exact hx'

end Decomposition

end SeifertFiberedSanity
