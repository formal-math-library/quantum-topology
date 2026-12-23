/-
Tests for strips along curves.
-/
import Canon.Published2.CollaredMulticurve
import Canon.Published2.CurveStrip
import Canon.Published2.MobiusBand.Sanity
import Canon.Published2.OpenMobiusBand.Sanity
import Canon.Surface.Curve
import Mathlib.Topology.Covering.AddCircle

/-!
# Tests for strips along curves

* The core is a simple closed curve.
* The neighbourhood is an annulus if the sign is `1` and a Möbius band if the sign is `-1`, with the
  core of the strip as its core.
* Examples: strips along the core of the open annulus, of the open Möbius band and of every annular
  band in a surface, and one on the torus.  A map that runs twice around the annulus is no strip.
-/

namespace Published2.CurveStrip.Sanity

open Set Topology

/-- The integers are zero in the circle of length `1`. -/
theorem coe_add_intCast (x : ℝ) (k : ℤ) : ((x + k : ℝ) : AddCircle (1 : ℝ)) = x := by
  rw [AddCircle.coe_add, add_eq_left, AddCircle.coe_eq_zero_iff]
  exact ⟨k, by simp⟩

/-- A map of the plane that is invariant under the deck transformation is invariant under all powers
of it. -/
theorem apply_deck_zpow {X : Type*} {f : ℝ × ℝ → X} {ε : ℤˣ}
    (hf : ∀ x y, f (x + 1, ε • y) = f (x, y)) (k : ℤ) (x y : ℝ) :
    f (x + k, ε ^ k • y) = f (x, y) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [← ih, ← hf (x + (n : ℤ)), ← mul_smul, ← zpow_one_add, add_comm 1 (n : ℤ)]
    push_cast
    rw [add_assoc]
  | pred n ih =>
    rw [← ih, ← hf (x + (-n - 1 : ℤ)), ← mul_smul, ← zpow_one_add,
      add_sub_cancel (1 : ℤ) (-n : ℤ)]
    push_cast
    rw [add_assoc, sub_add_cancel]

/-- Its values are taken over the unit interval. -/
theorem apply_fract {X : Type*} {f : ℝ × ℝ → X} {ε : ℤˣ}
    (hf : ∀ x y, f (x + 1, ε • y) = f (x, y)) (x y : ℝ) :
    f (Int.fract x, ε ^ (-⌊x⌋) • y) = f (x, y) := by
  rw [← apply_deck_zpow hf (-⌊x⌋) x y, Int.cast_neg, ← sub_eq_add_neg, Int.fract]

/-! ### Examples -/

/-- A product of local homeomorphisms is one. -/
theorem isLocalHomeomorph_prodMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : ℝ → X} {g : ℝ → Y} (hf : IsLocalHomeomorph f) (hg : IsLocalHomeomorph g) :
    IsLocalHomeomorph (Prod.map f g) := fun p => by
  obtain ⟨e, he, h⟩ := hf p.1
  obtain ⟨e', he', h'⟩ := hg p.2
  refine ⟨e.prod e', ⟨he, he'⟩, ?_⟩
  ext q : 1
  exact Prod.ext (congrFun h q.1) (congrFun h' q.2)

/-- Example. The strip along the core of the open annulus. -/
def annulusStrip : CurveStrip (AddCircle (1 : ℝ) × ℝ) where
  sign := 1
  toFun := Prod.map (↑) id
  isLocalHomeomorph := isLocalHomeomorph_prodMap (AddCircle.isLocalHomeomorph_coe 1)
    (Homeomorph.refl ℝ).isLocalHomeomorph
  map_deck x y := by
    have := coe_add_intCast x 1
    rw [Int.cast_one] at this
    rw [one_smul, Prod.map_apply, this, Prod.map_apply]
  exists_eq_deck x y x' y' _ _ h := by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    obtain ⟨k, hk⟩ := AddCircle.coe_eq_zero_iff (1 : ℝ) |>.1 (sub_eq_zero.2 h₁.symm)
    rw [zsmul_one] at hk
    exact ⟨k, by linarith, by rw [one_zpow, one_smul]; exact h₂.symm⟩

/-- The core of the open annulus `S¹ × ℝ` is the circle `S¹ × {0}`. -/
theorem exists_annulusStrip : ∃ Θ : CurveStrip (AddCircle (1 : ℝ) × ℝ),
    Θ.toFun = Prod.map (↑) id ∧ ∀ x : ℝ, Θ.core x = (↑x, 0) :=
  ⟨annulusStrip, rfl, fun _ => rfl⟩

/-- Example. A strip on the torus whose parametrisation winds around the torus in both directions:
it is injective up to the deck transformation on the closed strip, but not beyond. -/
theorem exists_torusStrip : ∃ Θ : CurveStrip (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)),
    Θ.sign = 1 ∧ Θ.toFun = Prod.map (↑) fun y : ℝ => ((y / 3 : ℝ) : AddCircle (1 : ℝ)) := by
  have h₃ : IsLocalHomeomorph fun y : ℝ => ((y / 3 : ℝ) : AddCircle (1 : ℝ)) :=
    (AddCircle.isLocalHomeomorph_coe 1).comp
      (Homeomorph.mulRight₀ (3 : ℝ)⁻¹ (by norm_num)).isLocalHomeomorph
  refine ⟨⟨1, _, isLocalHomeomorph_prodMap (AddCircle.isLocalHomeomorph_coe 1) h₃, ?_, ?_⟩, rfl,
    rfl⟩
  · intro x y
    have := coe_add_intCast x 1
    rw [Int.cast_one] at this
    rw [one_smul, Prod.map_apply, this, Prod.map_apply]
  · intro x y x' y' hy hy' h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    obtain ⟨k, hk⟩ := AddCircle.coe_eq_zero_iff (1 : ℝ) |>.1 (sub_eq_zero.2 h₁.symm)
    obtain ⟨m, hm⟩ := AddCircle.coe_eq_zero_iff (1 : ℝ) |>.1 (sub_eq_zero.2 h₂.symm)
    rw [zsmul_one] at hk hm
    have hm₁ : (-1 : ℝ) < m := by linarith [abs_le.1 hy, abs_le.1 hy']
    have hm₂ : (m : ℝ) < 1 := by linarith [abs_le.1 hy, abs_le.1 hy']
    have hm₃ : m = 0 := by
      have h₃ : -1 < m := by exact_mod_cast hm₁
      have h₄ : m < 1 := by exact_mod_cast hm₂
      omega
    rw [hm₃, Int.cast_zero] at hm
    exact ⟨k, by linarith, by rw [one_zpow, one_smul]; linarith⟩

/-- A map that runs twice around the annulus is no strip. -/
theorem toFun_ne (Θ : CurveStrip (AddCircle (1 : ℝ) × ℝ)) :
    Θ.toFun ≠ fun p : ℝ × ℝ => (((2 * p.1 : ℝ) : AddCircle (1 : ℝ)), p.2) := by
  intro h
  obtain ⟨k, hk, -⟩ := Θ.exists_eq_deck 0 0 (1 / 2) 0 (by simp) (by simp) <| by
    have := coe_add_intCast 0 1
    rw [h]
    simpa using this.symm
  have h₁ : (1 : ℝ) = 2 * k := by linarith
  have h₂ : (1 : ℤ) = 2 * k := by exact_mod_cast h₁
  omega

/-- Example. The strip along the core of the open Möbius band. -/
theorem exists_mobiusStrip : ∃ Θ : CurveStrip OpenMobiusBand, Θ.sign = -1 ∧
    ∀ p : unitInterval × ℝ, Θ.toFun (p.1, p.2) = OpenMobiusBand.mk p := by
  obtain ⟨q, hq, hmk, hdeck⟩ := OpenMobiusBandSanity.exists_covering
  have h (x y : ℝ) : q (x + 1, (-1 : ℤˣ) • y) = q (x, y) := by
    rw [← (hdeck OpenMobiusBand.glide).2 (Subgroup.mem_zpowers _) (x, y)]
    congr 1
    simp [OpenMobiusBand.glide]
  refine ⟨⟨-1, q, hq.isLocalHomeomorph, h, fun x y x' y' _ _ hxy => ?_⟩, rfl, hmk⟩
  let u (x : ℝ) : unitInterval := ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hu (x : ℝ) : u x ≠ 1 := fun h => (Int.fract_lt_one x).ne (congrArg Subtype.val h)
  rw [← apply_fract h x, ← apply_fract h x'] at hxy
  have hm := (hmk (u x, _)).symm.trans (hxy.trans (hmk (u x', _)))
  rcases (OpenMobiusBandSanity.mk_eq_mk_iff _ _).1 hm with h' | ⟨-, h'⟩ | ⟨-, h'⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h'
    have h₃ : Int.fract x = Int.fract x' := congrArg Subtype.val h₁
    refine ⟨⌊x'⌋ - ⌊x⌋, ?_, ?_⟩
    · rw [Int.fract, Int.fract] at h₃
      push_cast
      linarith
    · change (-1 : ℤˣ) ^ (-⌊x⌋) • y = (-1 : ℤˣ) ^ (-⌊x'⌋) • y' at h₂
      rw [sub_eq_add_neg, zpow_add, mul_smul, h₂, ← mul_smul, ← zpow_add, add_neg_cancel, zpow_zero,
        one_smul]
  · exact (hu x' (congrArg Prod.fst h')).elim
  · exact (hu x (congrArg Prod.fst h')).elim

section Band

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] [T2Space S]

/-- Every annular band in a surface gives a strip along its core. -/
theorem exists_core_eq (b : DehnTwist.AnnularBand I S) :
    ∃ Θ : CurveStrip S, Θ.sign = 1 ∧ ∀ x, Θ.core x = b.core (Circle.exp (2 * Real.pi * x)) := by
  have hσ := unitInterval.continuous_sigmoid
  have hF : IsOpenEmbedding fun p : Circle × ℝ => b (p.1, unitInterval.sigmoid p.2) :=
    .of_continuous_injective_isOpenMap (b.contMDiff.continuous.comp (by fun_prop))
      (b.isEmbedding.injective.comp (Function.injective_id.prodMap unitInterval.sigmoid_injective))
      (CollaredMulticurve.isOpenMap_band b)
  have hG : IsLocalHomeomorph fun x : ℝ => Circle.exp (2 * Real.pi * x) :=
    isLocalHomeomorph_circleExp.comp
      (Homeomorph.mulLeft₀ (2 * Real.pi) Real.two_pi_pos.ne').isLocalHomeomorph
  refine ⟨⟨1, _, hF.isLocalHomeomorph.comp (isLocalHomeomorph_prodMap hG
    (Homeomorph.refl ℝ).isLocalHomeomorph), fun x y => ?_,
    fun x y x' y' _ _ h => ?_⟩, rfl, fun x => ?_⟩
  · have : Circle.exp (2 * Real.pi * (x + 1)) = Circle.exp (2 * Real.pi * x) :=
      Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩
    simp [this]
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hF.injective h)
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h₁.symm
    refine ⟨k, ?_, by rw [one_zpow, one_smul]; exact h₂.symm⟩
    exact mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
  · exact congrArg (fun t => b (Circle.exp (2 * Real.pi * x), t))
      (Subtype.ext (Real.sigmoid_zero.trans (one_div 2).symm))

end Band

/-! ### Properties -/

section Properties

variable {S : Type*} [TopologicalSpace S] (Θ : CurveStrip S)

/-- The core has period `1`. -/
theorem core_add_one (x : ℝ) : Θ.core (x + 1) = Θ.core x := by
  have h := Θ.map_deck x 0
  rwa [smul_zero] at h

/-- The open neighbourhood is open, and it contains the core. -/
theorem isOpen_image : IsOpen (Θ.toFun '' {p | |p.2| < 1}) ∧
    range Θ.core ⊆ Θ.toFun '' {p | |p.2| < 1} := by
  refine ⟨Θ.isLocalHomeomorph.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const), ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨(x, 0), by simp, rfl⟩

variable [T2Space S]

/-- The core is a simple closed curve. -/
theorem isSimpleClosedCurve_core : Surface.IsSimpleClosedCurve (range Θ.core) := by
  have hp : Function.Periodic Θ.core 1 := core_add_one Θ
  have hc : Continuous hp.lift :=
    continuous_quot_lift _ (Θ.isLocalHomeomorph.continuous.comp (by fun_prop))
  have hi : Function.Injective hp.lift := by
    rintro ⟨x⟩ ⟨x'⟩ h
    obtain ⟨k, rfl, -⟩ := Θ.exists_eq_deck x 0 x' 0 (by simp) (by simp) h
    exact (coe_add_intCast x k).symm
  let e := (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm
  refine ⟨hp.lift ∘ e, (hc.isClosedEmbedding hi).isEmbedding.comp e.isEmbedding, ?_⟩
  rw [e.surjective.range_comp]
  exact (Quot.mk_surjective.range_comp hp.lift).symm

/-- For the sign `1` the neighbourhood is an annulus around the core. -/
theorem exists_annulus (h : Θ.sign = 1) :
    ∃ e : AddCircle (1 : ℝ) × Icc (-1 : ℝ) 1 → S, IsEmbedding e ∧
      range e = Θ.toFun '' {p | |p.2| ≤ 1} ∧ ∀ x : ℝ, e (x, ⟨0, by simp⟩) = Θ.core x := by
  have hp (y : ℝ) : Function.Periodic (fun x => Θ.toFun (x, y)) 1 := fun x => by
    have := Θ.map_deck x y
    rwa [h, one_smul] at this
  let e (q : AddCircle (1 : ℝ) × Icc (-1 : ℝ) 1) : S := (hp q.2).lift q.1
  have hq : IsQuotientMap (Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) (id : Icc (-1 : ℝ) 1 → _)) :=
    (QuotientAddGroup.isOpenQuotientMap_mk.prodMap .id).isQuotientMap
  have hc : Continuous e :=
    hq.continuous_iff.2 (Θ.isLocalHomeomorph.continuous.comp (by fun_prop))
  have hi : Function.Injective e := by
    rintro ⟨⟨x⟩, y⟩ ⟨⟨x'⟩, y'⟩ h'
    obtain ⟨k, rfl, hy⟩ := Θ.exists_eq_deck x y x' y' (abs_le.2 y.2) (abs_le.2 y'.2) h'
    rw [h, one_zpow, one_smul] at hy
    exact Prod.ext (coe_add_intCast x k).symm (Subtype.ext hy.symm)
  refine ⟨e, (hc.isClosedEmbedding hi).isEmbedding, ?_, fun x => rfl⟩
  ext s
  constructor
  · rintro ⟨⟨⟨x⟩, y⟩, rfl⟩
    exact ⟨(x, y), abs_le.2 y.2, rfl⟩
  · rintro ⟨⟨x, y⟩, hy, rfl⟩
    exact ⟨(x, ⟨y, abs_le.1 hy⟩), rfl⟩

/-- For the sign `-1` the neighbourhood is a Möbius band with the same core. -/
theorem exists_mobiusBand (h : Θ.sign = -1) :
    ∃ e : MobiusBand → S, IsEmbedding e ∧ range e = Θ.toFun '' {p | |p.2| ≤ 1} ∧
      ∀ x, e (MobiusBand.core (Circle.exp (2 * Real.pi * x))) = Θ.core x := by
  have ht (t : unitInterval) : |2 * (t : ℝ) - 1| ≤ 1 :=
    abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have hr (p q : unitInterval × unitInterval) (hpq : p.1 = 0 ∧ q = (1, unitInterval.symm p.2)) :
      Θ.toFun (p.1, 2 * p.2 - 1) = Θ.toFun (q.1, 2 * q.2 - 1) := by
    obtain ⟨s, t⟩ := p
    obtain ⟨rfl, rfl⟩ := hpq
    rw [← Θ.map_deck, h]
    congr 1
    simp
    ring
  let e : MobiusBand → S := Quot.lift _ hr
  have hc : Continuous e :=
    continuous_quot_lift _ (Θ.isLocalHomeomorph.continuous.comp (by fun_prop))
  have hi : Function.Injective e := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ h'
    obtain ⟨k, hs, hy⟩ := Θ.exists_eq_deck s (2 * t - 1) s' (2 * t' - 1) (ht t) (ht t') h'
    have hk₁ : -1 ≤ k := by
      exact_mod_cast (by linarith [s.2.2, s'.2.1] : (-1 : ℝ) ≤ k)
    have hk₂ : k ≤ 1 := by
      exact_mod_cast (by linarith [s.2.1, s'.2.2] : (k : ℝ) ≤ 1)
    rw [h] at hy
    interval_cases k
    · simp at hs hy
      exact (Quot.sound ⟨Subtype.ext (show (s' : ℝ) = 0 by linarith [s.2.2, s'.2.1]),
        Prod.ext (Subtype.ext (show (s : ℝ) = 1 by linarith [s.2.2, s'.2.1]))
          (Subtype.ext (show (t : ℝ) = 1 - t' by linarith))⟩).symm
    · simp at hs hy
      exact congrArg (Quot.mk _) (Prod.ext (Subtype.ext hs.symm) (Subtype.ext hy.symm))
    · simp at hs hy
      exact Quot.sound ⟨Subtype.ext (show (s : ℝ) = 0 by linarith [s.2.1, s'.2.2]),
        Prod.ext (Subtype.ext (show (s' : ℝ) = 1 by linarith [s.2.1, s'.2.2]))
          (Subtype.ext (show (t' : ℝ) = 1 - t by linarith))⟩
  have hK : CompactSpace MobiusBand := inferInstanceAs (CompactSpace (Quot _))
  refine ⟨e, (hc.isClosedEmbedding hi).isEmbedding, ?_, fun x => ?_⟩
  · ext s
    constructor
    · rintro ⟨⟨x, y⟩, rfl⟩
      exact ⟨(x, 2 * y - 1), ht y, rfl⟩
    · rintro ⟨⟨x, y⟩, hy, rfl⟩
      have hy' : |(Θ.sign ^ (-⌊x⌋) • y)| ≤ 1 := by
        rcases Int.units_eq_one_or (Θ.sign ^ (-⌊x⌋)) with h | h <;> simpa [h] using hy
      refine ⟨MobiusBand.mk (⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩,
        ⟨(Θ.sign ^ (-⌊x⌋) • y + 1) / 2, ?_, ?_⟩), ?_⟩
      · linarith [(abs_le.1 hy').1]
      · linarith [(abs_le.1 hy').2]
      · rw [← apply_fract Θ.map_deck]
        exact congrArg (fun z => Θ.toFun (Int.fract x, z)) (by ring)
  · have h₁ : Circle.exp (2 * Real.pi * x) = Circle.exp (2 * Real.pi * Int.fract x) := by
      rw [Circle.exp_eq_exp]
      exact ⟨⌊x⌋, by rw [Int.fract]; ring⟩
    have h₂ := MobiusBandSanity.core_exp ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    rw [h₁, h₂, CurveStrip.core, ← apply_fract Θ.map_deck, smul_zero]
    exact congrArg (fun z => Θ.toFun (Int.fract x, z)) (by norm_num)

end Properties

end Published2.CurveStrip.Sanity
