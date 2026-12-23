import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanSchoenflies
import Canon.Other.Proofs.Lemmas.Topology.RadialExtension
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Arcs across the closed disc

An arc across the closed unit disc cuts it into two discs. Hence two arcs with the same two end
points on the circle are carried onto each other by a homeomorphism of the plane that is the
identity outside the open disc, and by the Alexander trick this homeomorphism is isotopic to the
identity through homeomorphisms of that kind.
-/

noncomputable section

open Complex Set Filter Metric Function
open scoped Topology Real unitInterval

namespace Canon

/-- A Jordan curve in the plane bounds a disc parametrised so that on the unit circle it is the
given curve. -/
theorem exists_jordan_disc_param {γ : Circle → ℂ} (hγ : Continuous γ) (hinj : Injective γ) :
    ∃ P : ℂ → ℂ, ContinuousOn P (closedBall 0 1) ∧ InjOn P (closedBall 0 1) ∧
      (∀ z : Circle, P z = γ z) ∧ IsOpen (P '' ball 0 1) ∧ Bornology.IsBounded (P '' ball 0 1) ∧
      frontier (P '' ball 0 1) = range γ := by
  obtain ⟨F, hFc, hFi, hFS, hFo, hFb, -, hFf⟩ := exists_jordan_disc hγ hinj
  have hcirc : ∀ z : Circle, (z : ℂ) ∈ sphere (0 : ℂ) 1 := fun z =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)
  let e := (hγ.isClosedEmbedding hinj).isEmbedding.toHomeomorph
  let h : Circle → Circle := fun z => e.symm ⟨F z, hFS ▸ mem_image_of_mem F (hcirc z)⟩
  have hhc : Continuous h := e.symm.continuous.comp
    ((hFc.comp_continuous continuous_subtype_val fun z =>
      sphere_subset_closedBall (hcirc z)).subtype_mk _)
  have hhi : Injective h := fun z w hzw => Subtype.ext (hFi (sphere_subset_closedBall (hcirc z))
    (sphere_subset_closedBall (hcirc w)) (congrArg Subtype.val (e.symm.injective hzw)))
  let H : Circle ≃ₜ Circle := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective h ⟨hhi, surjective_of_injective_circle hhc hhi⟩) hhc
  let c : sphere (0 : ℂ) 1 ≃ₜ Circle :=
    { toFun := fun y => ⟨y, y.2⟩
      invFun := fun z => ⟨z, hcirc z⟩
      left_inv := fun y => rfl
      right_inv := fun z => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let R := radialHomeomorph ((c.trans H.symm).trans c.symm)
  have hRball : R '' ball 0 1 = ball 0 1 := by
    ext x
    refine ⟨?_, fun hx => ⟨R.symm x, ?_, R.apply_symm_apply x⟩⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [R] using hy
    · have := norm_radialHomeomorph ((c.trans H.symm).trans c.symm) (R.symm x)
      rw [R.apply_symm_apply] at this
      simpa [← this] using hx
  have hmaps : MapsTo R (closedBall 0 1) (closedBall 0 1) := fun x hx => by simpa [R] using hx
  refine ⟨F ∘ R, hFc.comp R.continuous.continuousOn hmaps,
    hFi.comp R.injective.injOn hmaps, fun z => ?_, by rwa [image_comp, hRball],
    by rwa [image_comp, hRball], by rwa [image_comp, hRball]⟩
  have h1 : R z = (H.symm z : ℂ) := radialHomeomorph_coe _ ⟨(z : ℂ), hcirc z⟩
  have h2 : h (H.symm z) = z := H.apply_symm_apply z
  rw [comp_apply, h1]
  have h3 := congrArg (fun w => (e w : ℂ)) h2
  simp only [h, e.apply_symm_apply] at h3
  exact h3

/-- Two angles less than a turn apart with the same point on the circle are equal. -/
lemma eq_of_exp_eq_exp {a b : ℝ} (h : |a - b| < 2 * π) (e : Circle.exp a = Circle.exp b) : a = b :=
  Circle.exp_injOn_Icc (by rwa [max_sub_min_eq_abs']) ⟨min_le_left a b, le_max_left a b⟩
    ⟨min_le_right a b, le_max_right a b⟩ e

/-- An arc across the closed unit disc: it is embedded, its ends are on the circle and all its
other points are in the open disc. -/
structure IsDiscArc (u : ℝ → ℂ) : Prop where
  continuousOn : ContinuousOn u (Icc 0 1)
  injOn : InjOn u (Icc 0 1)
  norm_zero : ‖u 0‖ = 1
  norm_one : ‖u 1‖ = 1
  mapsTo : MapsTo u (Ioo 0 1) (ball 0 1)

/-- An arc across the disc read backwards is an arc across the disc. -/
theorem IsDiscArc.reverse {u : ℝ → ℂ} (hu : IsDiscArc u) : IsDiscArc fun s => u (1 - s) where
  continuousOn := hu.continuousOn.comp (by fun_prop)
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  injOn s hs r hr h := by
    have := hu.injOn (x₁ := 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      (x₂ := 1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩ h
    linarith
  norm_zero := by simp [hu.norm_one]
  norm_one := by simp [hu.norm_zero]
  mapsTo s hs := hu.mapsTo ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- The circular arc from the angle `a` to the angle `b`. -/
def circularArc (a b s : ℝ) : ℂ := Circle.exp (a + s * (b - a))

/-- The loop that runs along `u` on `[0, 1]` and along `A` on `[1, 2]`. -/
def joinArcs (u A : ℝ → ℂ) (x : ℝ) : ℂ := if x ≤ 1 then u x else A (x - 1)

/-- The curve on the circle that runs along `u` and back along `A`. -/
def joinCurve (u A : ℝ → ℂ) (z : Circle) : ℂ :=
  haveI : Fact ((0 : ℝ) < 2) := ⟨two_pos⟩
  AddCircle.liftIco (2 : ℝ) 0 (joinArcs u A)
    ((AddCircle.homeomorphCircle (T := (2 : ℝ)) two_ne_zero).symm z)

/-- Every point of the circle is `exp (π x)` for some `x` in `[0, 2)`. -/
lemma exists_exp_pi_mul_eq (z : Circle) : ∃ x ∈ Ico (0 : ℝ) 2, Circle.exp (π * x) = z := by
  have : Fact ((0 : ℝ) < 2) := ⟨two_pos⟩
  let q := (AddCircle.homeomorphCircle (T := (2 : ℝ)) two_ne_zero).symm z
  refine ⟨AddCircle.equivIco 2 0 q, by simpa using (AddCircle.equivIco 2 0 q).2, ?_⟩
  have h : (((AddCircle.equivIco 2 0 q : ℝ)) : AddCircle (2 : ℝ)) = q :=
    (AddCircle.equivIco 2 0).symm_apply_apply q
  have := (AddCircle.homeomorphCircle (T := (2 : ℝ)) two_ne_zero).apply_symm_apply z
  change AddCircle.homeomorphCircle two_ne_zero q = z at this
  rw [← h, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk] at this
  rw [← this]
  congr 1
  ring

section Join

variable {u A : ℝ → ℂ}

lemma joinArcs_one_add (h : u 1 = A 0) {s : ℝ} (hs : 0 ≤ s) :
    joinArcs u A (1 + s) = A s := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [joinArcs, h]
  · simp [joinArcs, hs]

variable (h₁ : u 1 = A 0) (h₂ : A 1 = u 0)
include h₁ h₂

lemma joinCurve_exp {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 2) :
    joinCurve u A (Circle.exp (π * x)) = joinArcs u A x := by
  have : Fact ((0 : ℝ) < 2) := ⟨two_pos⟩
  have h : (AddCircle.homeomorphCircle (T := (2 : ℝ)) two_ne_zero).symm
      (Circle.exp (π * x)) = ((x : ℝ) : AddCircle (2 : ℝ)) := by
    rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
    congr 1
    ring
  rw [joinCurve, h]
  rcases hx.2.lt_or_eq with hx' | rfl
  · exact AddCircle.liftIco_coe_apply ⟨hx.1, by simpa using hx'⟩
  · rw [AddCircle.coe_period, ← QuotientAddGroup.mk_zero,
      AddCircle.liftIco_coe_apply ⟨le_rfl, by simp⟩, show (2 : ℝ) = 1 + 1 by norm_num,
      joinArcs_one_add h₁ zero_le_one, h₂]
    simp [joinArcs]

lemma continuous_joinCurve (hu : ContinuousOn u (Icc 0 1)) (hA : ContinuousOn A (Icc 0 1)) :
    Continuous (joinCurve u A) := by
  have : Fact ((0 : ℝ) < 2) := ⟨two_pos⟩
  refine (AddCircle.liftIco_zero_continuous ?_ ?_).comp (Homeomorph.continuous _)
  · rw [show (2 : ℝ) = 1 + 1 by norm_num, joinArcs_one_add h₁ zero_le_one, h₂]
    simp [joinArcs]
  · rw [← Icc_union_Icc_eq_Icc (zero_le_one' ℝ) one_le_two]
    refine ContinuousOn.union_of_isClosed (hu.congr fun x hx => by simp [joinArcs, hx.2]) ?_
      isClosed_Icc isClosed_Icc
    refine (hA.comp (continuousOn_id.sub (continuousOn_const (c := (1 : ℝ))))
      fun x hx => ?_).congr fun x hx => ?_
    · exact ⟨show 0 ≤ x - 1 by linarith [hx.1], show x - 1 ≤ 1 by linarith [hx.2]⟩
    · have := joinArcs_one_add h₁ (show 0 ≤ x - 1 by linarith [hx.1])
      simpa using this

lemma injective_joinCurve (hu : InjOn u (Icc 0 1)) (hA : InjOn A (Icc 0 1))
    (hd : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, A s ≠ u t) :
    Injective (joinCurve u A) := by
  intro z w h
  obtain ⟨x, hx, rfl⟩ := exists_exp_pi_mul_eq z
  obtain ⟨y, hy, rfl⟩ := exists_exp_pi_mul_eq w
  rw [joinCurve_exp h₁ h₂ ⟨hx.1, hx.2.le⟩, joinCurve_exp h₁ h₂ ⟨hy.1, hy.2.le⟩] at h
  suffices x = y by rw [this]
  rcases le_or_gt x 1 with hx1 | hx1 <;> rcases le_or_gt y 1 with hy1 | hy1 <;>
    simp only [joinArcs, hx1, hy1, not_le.2, if_true, if_false] at h
  · exact hu ⟨hx.1, hx1⟩ ⟨hy.1, hy1⟩ h
  · exact absurd h.symm (hd _ ⟨by linarith, by linarith [hy.2]⟩ _ ⟨hx.1, hx1⟩)
  · exact absurd h (hd _ ⟨by linarith, by linarith [hx.2]⟩ _ ⟨hy.1, hy1⟩)
  · linarith [hA ⟨by linarith, by linarith [hx.2]⟩ ⟨by linarith, by linarith [hy.2]⟩ h]

lemma range_joinCurve : range (joinCurve u A) = u '' Icc 0 1 ∪ A '' Icc 0 1 := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨x, hx, rfl⟩ := exists_exp_pi_mul_eq z
    rw [joinCurve_exp h₁ h₂ ⟨hx.1, hx.2.le⟩]
    rcases le_or_gt x 1 with hx1 | hx1
    · exact Or.inl ⟨x, ⟨hx.1, hx1⟩, by simp [joinArcs, hx1]⟩
    · exact Or.inr ⟨x - 1, ⟨by linarith, by linarith [hx.2]⟩, by simp [joinArcs, hx1.not_ge]⟩
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact ⟨_, (joinCurve_exp h₁ h₂ ⟨hs.1, by linarith [hs.2]⟩).trans (by simp [joinArcs, hs.2])⟩
    · exact ⟨_, (joinCurve_exp h₁ h₂ ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans
        (joinArcs_one_add h₁ hs.1)⟩

end Join

/-- The image of the open disc under an embedding of the closed disc misses an arc along which
the embedding takes half the circle. -/
lemma notMem_arc_of_mem_image_ball {P : ℂ → ℂ} {v : ℝ → ℂ} (hi : InjOn P (closedBall 0 1))
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, P (Circle.exp (π * s)) = v s) :
    ∀ x ∈ P '' ball 0 1, x ∉ v '' Icc 0 1 := by
  rintro _ ⟨z, hz, rfl⟩ ⟨s, hs, e⟩
  have hzs := hi (ball_subset_closedBall hz) (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le)
    (e.symm.trans (hv s hs).symm)
  rw [hzs, mem_ball_zero_iff, Circle.norm_coe] at hz
  exact lt_irrefl _ hz

/-- The inverse of an injective continuous map on a compact set is continuous on the image. -/
lemma continuousOn_invFunOn_of_isCompact {X Y : Type*} [TopologicalSpace X] [Nonempty X]
    [TopologicalSpace Y] [T2Space Y] {K : Set X} (hK : IsCompact K) {P : X → Y}
    (hP : ContinuousOn P K) (hi : InjOn P K) : ContinuousOn (invFunOn P K) (P '' K) := by
  refine continuousOn_iff_isClosed.2 fun C hC => ⟨P '' (K ∩ C),
    ((hK.inter_right hC).image_of_continuousOn (hP.mono inter_subset_left)).isClosed, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, z, hz, rfl⟩
    rw [mem_preimage, hi.leftInvOn_invFunOn hz] at hx
    exact ⟨⟨z, ⟨hz, hx⟩, rfl⟩, z, hz, rfl⟩
  · rintro ⟨⟨z, ⟨hz, hzC⟩, rfl⟩, hx⟩
    exact ⟨by rwa [mem_preimage, hi.leftInvOn_invFunOn hz], hx⟩

/-- Two unit vectors are equal when they lie on one ray from an interior point of the disc. -/
lemma eq_of_direction_eq {x z w : ℂ} (hx : ‖x‖ < 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (h : (z - x) / ‖z - x‖ = (w - x) / ‖w - x‖) : z = w := by
  wlog hle : ‖z - x‖ ≤ ‖w - x‖ generalizing z w
  · exact (this hw hz h.symm (le_of_not_ge hle)).symm
  have hz0 : z - x ≠ 0 := sub_ne_zero.2 fun e => by rw [← e, hz] at hx; exact lt_irrefl _ hx
  have hw0 : w - x ≠ 0 := sub_ne_zero.2 fun e => by rw [← e, hw] at hx; exact lt_irrefl _ hx
  have hb : 0 < ‖w - x‖ := norm_pos_iff.2 hw0
  set θ := ‖z - x‖ / ‖w - x‖
  have hθ0 : 0 < θ := div_pos (norm_pos_iff.2 hz0) hb
  have hθ1 : θ ≤ 1 := (div_le_one hb).2 hle
  have hzθ : z = (1 - θ) • x + θ • w := by
    have : z - x = (θ : ℂ) * (w - x) := by
      have hz' : ((‖z - x‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz0)
      have hw' : ((‖w - x‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
      rw [ofReal_div, div_mul_eq_mul_div, eq_div_iff hw']
      rw [div_eq_div_iff hz' hw'] at h
      linear_combination h
    simp only [Complex.real_smul, ofReal_sub, ofReal_one]
    linear_combination this
  rcases hθ1.eq_or_lt with h1 | h1
  · simpa [h1] using hzθ
  · have : ‖z‖ < 1 := by
      rw [hzθ]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, norm_smul, hw, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hθ0.le]
      nlinarith
    exact absurd hz this.ne

/-- A nowhere-zero function on the closed disc has a continuous argument, with a prescribed value
at one point. -/
lemma exists_lift_direction {f : ℂ → Circle} (hf : ContinuousOn f (closedBall 0 1)) {a : ℂ}
    (ha : a ∈ closedBall (0 : ℂ) 1) {r : ℝ} (hr : Circle.exp r = f a) :
    ∃ L : ℂ → ℝ, ContinuousOn L (closedBall 0 1) ∧ L a = r ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, Circle.exp (L z) = f z := by
  classical
  have hc : Convex ℝ (closedBall (0 : ℂ) 1) := convex_closedBall _ _
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    hc.contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) := hc.locallyPathConnectedSpace
  obtain ⟨L, ⟨hLa, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨_, continuousOn_iff_continuous_domRestrict.1 hf⟩ ⟨a, ha⟩ r hr
  refine ⟨fun z => if h : z ∈ closedBall (0 : ℂ) 1 then L ⟨z, h⟩ else 0, ?_, ?_, fun z hz => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine L.continuous.congr fun z => ?_
    rw [Set.domRestrict_apply, dif_pos z.2]
  · simp only [dif_pos ha, hLa]
  · simp only [dif_pos hz]
    exact congrFun hL ⟨z, hz⟩

/-- The two discs into which an arc cuts the closed disc, parametrised by the arc and the two
circular arcs beside it: they cover the disc and meet along the arc only. -/
theorem exists_sides {u : ℝ → ℂ} (hu : IsDiscArc u) {α β : ℝ} (hαβ : α < β)
    (hβα : β < α + 2 * π) (h0 : Circle.exp α = u 0) (h1 : Circle.exp β = u 1) :
    ∃ P₁ P₂ : ℂ → ℂ,
      (ContinuousOn P₁ (closedBall 0 1) ∧ InjOn P₁ (closedBall 0 1) ∧
        ∀ z, P₁ (z : Circle) = joinCurve u (circularArc β α) z) ∧
      (ContinuousOn P₂ (closedBall 0 1) ∧ InjOn P₂ (closedBall 0 1) ∧
        ∀ z, P₂ (z : Circle) = joinCurve u (circularArc β (α + 2 * π)) z) ∧
      P₁ '' closedBall 0 1 ∪ P₂ '' closedBall 0 1 = closedBall 0 1 ∧
      (P₁ '' closedBall 0 1 ∩ P₂ '' closedBall 0 1 ⊆ u '' Icc 0 1) ∧
      MapsTo P₁ (ball 0 1) (ball 0 1) ∧ MapsTo P₂ (ball 0 1) (ball 0 1) := by
  set A₁ := circularArc β α with hA₁
  set A₂ := circularArc β (α + 2 * π) with hA₂
  have expinj : ∀ a b : ℝ, |a - b| < 2 * π → (Circle.exp a : ℂ) = Circle.exp b → a = b :=
    fun a b hab h => eq_of_exp_eq_exp hab (Subtype.ext h)
  have harc : ∀ b : ℝ, |b - β| < 2 * π → InjOn (circularArc β b) (Icc 0 1) ∨ b = β := by
    intro b hb
    by_cases hbβ : b = β
    · exact Or.inr hbβ
    refine Or.inl fun s hs t ht h => ?_
    have : (s - t) * (b - β) = 0 := by
      have hst : |s - t| ≤ 1 := abs_le.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
      have := expinj (β + s * (b - β)) (β + t * (b - β)) (by
        rw [show β + s * (b - β) - (β + t * (b - β)) = (s - t) * (b - β) by ring, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hst).trans_lt hb) h
      linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hbβ))
  have hA₁i : InjOn A₁ (Icc 0 1) :=
    (harc α (by rw [abs_lt]; constructor <;> linarith [Real.pi_pos])).resolve_right hαβ.ne
  have hA₂i : InjOn A₂ (Icc 0 1) :=
    (harc (α + 2 * π) (by rw [abs_lt]; constructor <;> linarith [Real.pi_pos])).resolve_right
      hβα.ne'
  have hA10 : u 1 = A₁ 0 := by simp [hA₁, circularArc, h1]
  have hA20 : u 1 = A₂ 0 := by simp [hA₂, circularArc, h1]
  have hA11 : A₁ 1 = u 0 := by simp [hA₁, circularArc, h0]
  have hA21 : A₂ 1 = u 0 := by simp [hA₂, circularArc, Circle.exp_add, h0]
  have hAn : ∀ a b s, ‖circularArc a b s‖ = 1 := fun a b s => Circle.norm_coe _
  have hAc : ∀ a b, ContinuousOn (circularArc a b) (Icc 0 1) := fun a b =>
    Continuous.continuousOn (by unfold circularArc; fun_prop)
  have hd : ∀ A : ℝ → ℂ, (∀ s, ‖A s‖ = 1) → InjOn A (Icc 0 1) → u 1 = A 0 → A 1 = u 0 →
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, A s ≠ u t := by
    intro A hA hAi e0 e1 s hs t ht h
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    · exact hs.2.ne (hAi (Ioo_subset_Icc_self hs) (right_mem_Icc.2 zero_le_one) (h.trans e1.symm))
    · exact hs.1.ne' (hAi (Ioo_subset_Icc_self hs) (left_mem_Icc.2 zero_le_one) (h.trans e0))
    · simpa [← h, hA s] using hu.mapsTo ht'
  have hr₁ := range_joinCurve hA10 hA11
  have hr₂ := range_joinCurve hA20 hA21
  obtain ⟨P₁, hP₁c, hP₁i, hP₁S, hP₁o, hP₁b, hP₁f⟩ := exists_jordan_disc_param
    (continuous_joinCurve hA10 hA11 hu.continuousOn (hAc _ _))
    (injective_joinCurve hA10 hA11 hu.injOn hA₁i (hd A₁ (hAn β α) hA₁i hA10 hA11))
  obtain ⟨P₂, hP₂c, hP₂i, hP₂S, hP₂o, hP₂b, hP₂f⟩ := exists_jordan_disc_param
    (continuous_joinCurve hA20 hA21 hu.continuousOn (hAc _ _))
    (injective_joinCurve hA20 hA21 hu.injOn hA₂i (hd A₂ (hAn β (α + 2 * π)) hA₂i hA20 hA21))
  refine ⟨P₁, P₂, ⟨hP₁c, hP₁i, hP₁S⟩, ⟨hP₂c, hP₂i, hP₂S⟩, ?_⟩
  -- each closed side is the open one with its boundary curve
  have himg : ∀ (P : ℂ → ℂ) (γ : Circle → ℂ), (∀ z : Circle, P z = γ z) →
      P '' closedBall 0 1 = P '' ball 0 1 ∪ range γ := by
    intro P γ hS
    rw [← ball_union_sphere, image_union]
    refine congrArg _ (subset_antisymm ?_ ?_)
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, (hS _).symm⟩
    · rintro _ ⟨z, rfl⟩
      exact ⟨z, mem_sphere_zero_iff_norm.2 (Circle.norm_coe z), hS z⟩
  have hball : ∀ (P : ℂ → ℂ) (A : ℝ → ℂ) (γ : Circle → ℂ), (∀ s, ‖A s‖ = 1) →
      range γ = u '' Icc 0 1 ∪ A '' Icc 0 1 → IsOpen (P '' ball 0 1) →
      Bornology.IsBounded (P '' ball 0 1) → frontier (P '' ball 0 1) = range γ →
      P '' ball 0 1 ⊆ ball 0 1 \ u '' Icc 0 1 := by
    intro P A γ hA hr ho hb hf x hx
    have hcl : closure (P '' ball 0 1) ⊆ closedBall 0 1 :=
      closure_subset_of_frontier_subset isBounded_closedBall
        (isPreconnected_compl_closedBall 0 1) ho hb (by
          rw [hf, hr]
          rintro _ (⟨s, hs, rfl⟩ | ⟨s, -, rfl⟩)
          · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
            · simp [hu.norm_zero]
            · simp [hu.norm_one]
            · exact ball_subset_closedBall (hu.mapsTo hs')
          · simp [hA s])
    refine ⟨?_, fun h => ?_⟩
    · rw [← interior_closedBall (0 : ℂ) one_ne_zero]
      exact interior_maximal (subset_closure.trans hcl) ho hx
    · have : x ∈ frontier (P '' ball 0 1) := by rw [hf, hr]; exact Or.inl h
      exact (ho.frontier_eq ▸ this : x ∈ closure _ \ P '' ball 0 1).2 hx
  have hb₁ := hball P₁ A₁ _ (hAn β α) hr₁ hP₁o hP₁b hP₁f
  have hb₂ := hball P₂ A₂ _ (hAn β (α + 2 * π)) hr₂ hP₂o hP₂b hP₂f
  have hconn : ∀ P : ℂ → ℂ, ContinuousOn P (closedBall 0 1) → IsPreconnected (P '' ball 0 1) :=
    fun P hP => (convex_ball (0 : ℂ) 1).isPreconnected.image P (hP.mono ball_subset_closedBall)
  -- the open sides do not meet
  have hsub : ∀ (P Q : ℂ → ℂ) (A : ℝ → ℂ), IsPreconnected (Q '' ball 0 1) →
      IsOpen (P '' ball 0 1) → (∀ s, ‖A s‖ = 1) →
      frontier (P '' ball 0 1) = u '' Icc 0 1 ∪ A '' Icc 0 1 →
      Q '' ball 0 1 ⊆ ball 0 1 \ u '' Icc 0 1 →
      (P '' ball 0 1 ∩ Q '' ball 0 1).Nonempty → Q '' ball 0 1 ⊆ P '' ball 0 1 := by
    intro P Q A hQ ho hA hf hQb ⟨x, hxP, hxQ⟩
    refine hQ.subset_left_of_subset_union (v := (closure (P '' ball 0 1))ᶜ) ho
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
      (fun y hy => ?_) ⟨x, hxQ, hxP⟩
    by_contra h
    rw [mem_union, mem_compl_iff, not_or, not_not] at h
    have hyf : y ∈ frontier (P '' ball 0 1) := by rw [ho.frontier_eq]; exact ⟨h.2, h.1⟩
    rw [hf] at hyf
    rcases hyf with hyu | ⟨s, -, rfl⟩
    · exact (hQb hy).2 hyu
    · simpa [hA s] using (hQb hy).1
  have hne : Disjoint (P₁ '' ball 0 1) (P₂ '' ball 0 1) := by
    rw [disjoint_iff_inter_eq_empty]
    by_contra h
    have hne := nonempty_iff_ne_empty.2 h
    have heq : P₁ '' ball 0 1 = P₂ '' ball 0 1 :=
      (hsub P₂ P₁ A₂ (hconn P₁ hP₁c) hP₂o (hAn β (α + 2 * π)) (hP₂f.trans hr₂) hb₁
        (by rwa [inter_comm])).antisymm
      (hsub P₁ P₂ A₁ (hconn P₂ hP₂c) hP₁o (hAn β α) (hP₁f.trans hr₁) hb₂ hne)
    have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have hm : A₁ (1 / 2) ∈ u '' Icc 0 1 ∪ A₂ '' Icc 0 1 := by
      rw [← hr₂, ← hP₂f, ← heq, hP₁f, hr₁]
      exact Or.inr (mem_image_of_mem _ hhalf)
    rcases hm with ⟨t, ht, e⟩ | ⟨t, ht, e⟩
    · exact hd A₁ (hAn β α) hA₁i hA10 hA11 _ (by norm_num) t ht e.symm
    · have := expinj _ _ ?_ e
      · have h1 : t * (α + 2 * π - β) = 1 / 2 * (α - β) := by linarith
        nlinarith [ht.1]
      · rw [abs_lt]
        constructor <;> nlinarith [ht.1, ht.2, Real.pi_pos]
  have hK₁ := himg P₁ _ hP₁S
  have hK₂ := himg P₂ _ hP₂S
  have hinter : P₁ '' closedBall 0 1 ∩ P₂ '' closedBall 0 1 ⊆ u '' Icc 0 1 := by
    intro x hx
    rw [hK₁, hK₂] at hx
    have hd₁ : x ∈ P₁ '' ball 0 1 → x ∉ frontier (P₂ '' ball 0 1) := fun h h' =>
      disjoint_left.1 (hne.closure_right hP₁o) h (frontier_subset_closure h')
    have hd₂ : x ∈ P₂ '' ball 0 1 → x ∉ frontier (P₁ '' ball 0 1) := fun h h' =>
      disjoint_left.1 (hne.symm.closure_right hP₂o) h (frontier_subset_closure h')
    rcases hx.1 with h | h <;> rcases hx.2 with h' | h'
    · exact absurd h' (disjoint_left.1 hne h)
    · exact absurd (hP₂f.symm ▸ h') (hd₁ h)
    · exact absurd (hP₁f.symm ▸ h) (hd₂ h')
    · rw [hr₁] at h
      rw [hr₂] at h'
      rcases h with h | ⟨s, hs, rfl⟩
      · exact h
      rcases h' with h' | ⟨t, ht, e⟩
      · exact h'
      have := expinj (β + t * (α + 2 * π - β)) (β + s * (α - β))
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
      · exact ⟨1, right_mem_Icc.2 zero_le_one, hA10⟩
      · exact ⟨0, left_mem_Icc.2 zero_le_one, hA11.symm⟩
      · exfalso
        have hlt : |β + t * (α + 2 * π - β) - (β + s * (α - β))| < 2 * π := by
          rw [abs_lt]
          constructor <;> nlinarith [ht.1, ht.2, hs'.1, hs'.2, Real.pi_pos]
        have := this hlt e
        nlinarith [ht.1, hs'.1]
  have hin : ∀ i ∈ ({P₁ '' closedBall 0 1, P₂ '' closedBall 0 1} : Set (Set ℂ)),
      i ⊆ closedBall 0 1 := by
    rintro i (rfl | rfl)
    · rw [hK₁, union_subset_iff, ← hP₁f]
      exact ⟨(hb₁.trans sdiff_subset).trans ball_subset_closedBall,
        frontier_subset_closure.trans (closure_minimal
          ((hb₁.trans sdiff_subset).trans ball_subset_closedBall) isClosed_closedBall)⟩
    · rw [hK₂, union_subset_iff, ← hP₂f]
      exact ⟨(hb₂.trans sdiff_subset).trans ball_subset_closedBall,
        frontier_subset_closure.trans (closure_minimal
          ((hb₂.trans sdiff_subset).trans ball_subset_closedBall) isClosed_closedBall)⟩
  refine ⟨subset_antisymm (union_subset (hin _ (Or.inl rfl)) (hin _ (Or.inr rfl))) ?_, hinter,
    fun x hx => (hb₁ (mem_image_of_mem _ hx)).1, fun x hx => (hb₂ (mem_image_of_mem _ hx)).1⟩
  -- a missed point would give a continuous injective argument on the circle
  set K := P₁ '' closedBall 0 1 ∪ P₂ '' closedBall 0 1 with hK
  have hsphere : ∀ z : Circle, (z : ℂ) ∈ K := by
    intro z
    obtain ⟨x, hx, rfl⟩ := exists_exp_pi_mul_eq z
    obtain ⟨n, θ, hθ, e⟩ : ∃ n : ℤ, ∃ θ ∈ Ico α (α + 2 * π), π * x = θ + n * (2 * π) := by
      refine ⟨⌊(π * x - α) / (2 * π)⌋, _, ⟨?_, ?_⟩, (sub_add_cancel _ _).symm⟩ <;>
        have h1 := Int.floor_le ((π * x - α) / (2 * π)) <;>
        have h2 := Int.lt_floor_add_one ((π * x - α) / (2 * π)) <;>
        rw [le_div_iff₀ Real.two_pi_pos] at h1 <;>
        rw [div_lt_iff₀ Real.two_pi_pos] at h2 <;> linarith
    rw [Circle.exp_eq_exp.2 ⟨n, e⟩]
    rcases le_or_gt θ β with h | h
    · refine Or.inl ?_
      rw [hK₁, hr₁]
      refine Or.inr (Or.inr ⟨(β - θ) / (β - α), ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hθ.1])⟩, ?_⟩)
      simp only [hA₁, circularArc]
      congr 2
      field_simp [sub_ne_zero.2 hαβ.ne']
      ring
    · refine Or.inr ?_
      rw [hK₂, hr₂]
      refine Or.inr (Or.inr ⟨(θ - β) / (α + 2 * π - β), ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hθ.2])⟩, ?_⟩)
      simp only [hA₂, circularArc]
      congr 2
      field_simp [show α + 2 * π - β ≠ 0 by linarith]
      ring
  intro x hx
  by_contra hxK
  have hx1 : ‖x‖ < 1 := by
    refine (mem_closedBall_zero_iff.1 hx).lt_of_ne fun h => hxK ?_
    exact hsphere ⟨x, mem_sphere_zero_iff_norm.2 h⟩
  let dir : ℂ → Circle := fun z => Circle.exp (arg (z - x))
  have hdir : ∀ z, z ≠ x → (dir z : ℂ) = (z - x) / ‖z - x‖ := by
    intro z hz
    have hn : ((‖z - x‖ : ℝ) : ℂ) ≠ 0 := by simpa [sub_eq_zero] using hz
    rw [eq_div_iff hn, mul_comm, Circle.coe_exp]
    exact norm_mul_exp_arg_mul_I (z - x)
  have hdc : ∀ P : ℂ → ℂ, ContinuousOn P (closedBall 0 1) → P '' closedBall 0 1 ⊆ K →
      ContinuousOn (dir ∘ P) (closedBall 0 1) := by
    intro P hP hPK
    refine Topology.IsEmbedding.subtypeVal.isInducing.continuousOn_iff.2 ?_
    have hne : ∀ z ∈ closedBall (0 : ℂ) 1, P z ≠ x := fun z hz e =>
      hxK (hPK ⟨z, hz, e⟩)
    refine ContinuousOn.congr ((hP.sub continuousOn_const).div
      (continuous_ofReal.comp_continuousOn (hP.sub continuousOn_const).norm) fun z hz => ?_)
      fun z hz => hdir _ (hne z hz)
    simpa [sub_eq_zero] using hne z hz
  have hb0 : (Circle.exp (π * 0) : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  obtain ⟨L₁, hL₁c, hL₁0, hL₁⟩ := exists_lift_direction (hdc P₁ hP₁c subset_union_left) hb0
    (r := arg (u 0 - x)) (by
      rw [comp_apply, hP₁S, joinCurve_exp hA10 hA11 ⟨le_rfl, zero_le_two⟩]
      simp [joinArcs, dir])
  obtain ⟨L₂, hL₂c, hL₂0, hL₂⟩ := exists_lift_direction (hdc P₂ hP₂c subset_union_right) hb0
    (r := arg (u 0 - x)) (by
      rw [comp_apply, hP₂S, joinCurve_exp hA20 hA21 ⟨le_rfl, zero_le_two⟩]
      simp [joinArcs, dir])
  have hcb : ∀ s : ℝ, (Circle.exp (π * s) : ℂ) ∈ closedBall (0 : ℂ) 1 := fun s =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe _).le
  have hjoin : ∀ (P : ℂ → ℂ) (A : ℝ → ℂ), u 1 = A 0 → A 1 = u 0 →
      (∀ z : Circle, P z = joinCurve u A z) → ∀ s ∈ Icc (0 : ℝ) 1,
      P (Circle.exp (π * s)) = u s := by
    intro P A e0 e1 hS s hs
    rw [hS, joinCurve_exp e0 e1 ⟨hs.1, by linarith [hs.2]⟩]
    simp [joinArcs, hs.2]
  have heq : EqOn (fun s => L₁ (Circle.exp (π * s))) (fun s => L₂ (Circle.exp (π * s)))
      (Icc 0 1) := by
    have hc : Continuous fun s : ℝ => (Circle.exp (π * s) : ℂ) := by fun_prop
    refine Circle.isCoveringMap_exp.eqOn_of_comp_eqOn isPreconnected_Icc
      (hL₁c.comp hc.continuousOn fun s _ => hcb s) (hL₂c.comp hc.continuousOn fun s _ => hcb s)
      (fun s hs => ?_) (left_mem_Icc.2 zero_le_one) (hL₁0.trans hL₂0.symm)
    show Circle.exp (L₁ _) = Circle.exp (L₂ _)
    rw [hL₁ _ (hcb s), hL₂ _ (hcb s), comp_apply, comp_apply,
      hjoin P₁ A₁ hA10 hA11 hP₁S s hs, hjoin P₂ A₂ hA20 hA21 hP₂S s hs]
  classical
  let L : ℂ → ℝ := fun y => if y ∈ P₁ '' closedBall 0 1
    then L₁ (invFunOn P₁ (closedBall 0 1) y) else L₂ (invFunOn P₂ (closedBall 0 1) y)
  have hE₁ : EqOn L (L₁ ∘ invFunOn P₁ (closedBall 0 1)) (P₁ '' closedBall 0 1) :=
    fun y hy => if_pos hy
  have hE₂ : EqOn L (L₂ ∘ invFunOn P₂ (closedBall 0 1)) (P₂ '' closedBall 0 1) := by
    intro y hy
    show (if y ∈ P₁ '' closedBall 0 1 then _ else _) = _
    split_ifs with h
    · obtain ⟨s, hs, rfl⟩ := hinter ⟨h, hy⟩
      have e₁ := hjoin P₁ A₁ hA10 hA11 hP₁S s hs
      have e₂ := hjoin P₂ A₂ hA20 hA21 hP₂S s hs
      rw [← e₁, hP₁i.leftInvOn_invFunOn (hcb s), e₁, comp_apply, ← e₂,
        hP₂i.leftInvOn_invFunOn (hcb s)]
      exact heq hs
    · rfl
  have hinv : ∀ (P : ℂ → ℂ) (f : ℂ → ℝ), ContinuousOn P (closedBall 0 1) →
      InjOn P (closedBall 0 1) → ContinuousOn f (closedBall 0 1) →
      ContinuousOn (f ∘ invFunOn P (closedBall 0 1)) (P '' closedBall 0 1) := fun P f hP hi hf =>
    hf.comp (continuousOn_invFunOn_of_isCompact (isCompact_closedBall _ _) hP hi)
      fun x hx => invFunOn_mem hx
  have hLc : ContinuousOn L K :=
    ((hinv P₁ L₁ hP₁c hP₁i hL₁c).congr hE₁).union_of_isClosed
      ((hinv P₂ L₂ hP₂c hP₂i hL₂c).congr hE₂)
      ((isCompact_closedBall _ _).image_of_continuousOn hP₁c).isClosed
      ((isCompact_closedBall _ _).image_of_continuousOn hP₂c).isClosed
  have hexp : ∀ y ∈ K, Circle.exp (L y) = dir y := by
    rintro y (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · rw [hE₁ (mem_image_of_mem _ hz), comp_apply, hP₁i.leftInvOn_invFunOn hz]
      exact hL₁ z hz
    · rw [hE₂ (mem_image_of_mem _ hz), comp_apply, hP₂i.leftInvOn_invFunOn hz]
      exact hL₂ z hz
  refine not_injective_of_continuous_circle (v := fun z : Circle => L z)
    (hLc.comp_continuous continuous_subtype_val hsphere) fun z w h => Subtype.ext ?_
  refine eq_of_direction_eq hx1 (Circle.norm_coe z) (Circle.norm_coe w) ?_
  have hne : ∀ z : Circle, (z : ℂ) ≠ x := fun z e => hxK (e ▸ hsphere z)
  rw [← hdir _ (hne z), ← hdir _ (hne w), ← hexp _ (hsphere z), ← hexp _ (hsphere w)]
  exact congrArg (fun r => (Circle.exp r : ℂ)) h

/-- Two arcs across the closed disc with the same ends correspond under a homeomorphism of the
plane which is the identity outside the open disc and respects the parameters of the arcs. -/
theorem exists_homeomorph_discArc {u v : ℝ → ℂ} (hu : IsDiscArc u) (hv : IsDiscArc v)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    ∃ h : ℂ ≃ₜ ℂ, (∀ x, 1 ≤ ‖x‖ → h x = x) ∧ ∀ s ∈ Icc (0 : ℝ) 1, h (u s) = v s := by
  classical
  obtain ⟨α, β, hαβ, hβα, ha, hb⟩ : ∃ α β : ℝ, α < β ∧ β < α + 2 * π ∧
      Circle.exp α = u 0 ∧ Circle.exp β = u 1 := by
    have hexp : ∀ p : ℂ, ‖p‖ = 1 → (Circle.exp (arg p) : ℂ) = p := fun p hp => by
      have := norm_mul_exp_arg_mul_I p
      rw [hp, ofReal_one, one_mul] at this
      rw [Circle.coe_exp, this]
    have hne : arg (u 0) ≠ arg (u 1) := fun h => zero_ne_one (α := ℝ) (hu.injOn
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      (by rw [← hexp _ hu.norm_zero, h, hexp _ hu.norm_one]))
    have hlo := neg_pi_lt_arg (u 0)
    have hhi := arg_le_pi (u 0)
    have hlo' := neg_pi_lt_arg (u 1)
    have hhi' := arg_le_pi (u 1)
    rcases hne.lt_or_gt with h | h
    · exact ⟨arg (u 0), arg (u 1), h, by linarith, hexp _ hu.norm_zero, hexp _ hu.norm_one⟩
    · refine ⟨arg (u 0), arg (u 1) + 2 * π, by linarith, by linarith, hexp _ hu.norm_zero, ?_⟩
      rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
      exact hexp _ hu.norm_one
  obtain ⟨P₁, P₂, ⟨hP₁c, hP₁i, hP₁S⟩, ⟨hP₂c, hP₂i, hP₂S⟩, hPK, hPI, hPb₁, hPb₂⟩ :=
    exists_sides hu hαβ hβα ha hb
  obtain ⟨Q₁, Q₂, ⟨hQ₁c, hQ₁i, hQ₁S⟩, ⟨hQ₂c, hQ₂i, hQ₂S⟩, hQK, hQI, hQb₁, hQb₂⟩ :=
    exists_sides hv hαβ hβα (ha.trans h0) (hb.trans h1)
  set D := closedBall (0 : ℂ) 1 with hD
  have hcb : ∀ z : Circle, (z : ℂ) ∈ D := fun z =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe z).le
  -- on the arc both sides agree
  have harc : ∀ (P : ℂ → ℂ) (w : ℝ → ℂ) (b : ℝ), w 1 = circularArc β b 0 →
      circularArc β b 1 = w 0 →
      (∀ z : Circle, P z = joinCurve w (circularArc β b) z) →
      ∀ s ∈ Icc (0 : ℝ) 1, P (Circle.exp (π * s)) = w s := by
    intro P w b e0 e1 hS s hs
    rw [hS, joinCurve_exp e0 e1 ⟨hs.1, by linarith [hs.2]⟩]
    simp [joinArcs, hs.2]
  have e10 : ∀ w : ℝ → ℂ, Circle.exp β = w 1 → ∀ b, w 1 = circularArc β b 0 := fun w hw b => by
    simp [circularArc, hw]
  have e11 : ∀ w : ℝ → ℂ, Circle.exp α = w 0 → circularArc β α 1 = w 0 ∧
      circularArc β (α + 2 * π) 1 = w 0 := fun w hw => by
    simp [circularArc, hw, Circle.exp_add]
  let g : (ℂ → ℂ) → (ℂ → ℂ) → (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ := fun P₁ P₂ Q₁ Q₂ x =>
    if x ∈ D then
      if x ∈ P₁ '' D then Q₁ (invFunOn P₁ D x) else Q₂ (invFunOn P₂ D x)
    else x
  -- the properties of one transfer
  have key : ∀ (w w' : ℝ → ℂ) (P₁ P₂ Q₁ Q₂ : ℂ → ℂ), IsDiscArc w →
      Circle.exp α = w 0 → Circle.exp β = w 1 → w 0 = w' 0 → w 1 = w' 1 →
      (ContinuousOn P₁ D ∧ InjOn P₁ D ∧ ∀ z, P₁ (z : Circle) = joinCurve w (circularArc β α) z) →
      (ContinuousOn P₂ D ∧ InjOn P₂ D ∧
        ∀ z, P₂ (z : Circle) = joinCurve w (circularArc β (α + 2 * π)) z) →
      P₁ '' D ∪ P₂ '' D = D → (P₁ '' D ∩ P₂ '' D ⊆ w '' Icc 0 1) →
      MapsTo P₁ (ball 0 1) (ball 0 1) → MapsTo P₂ (ball 0 1) (ball 0 1) →
      (ContinuousOn Q₁ D ∧ ∀ z, Q₁ (z : Circle) = joinCurve w' (circularArc β α) z) →
      (ContinuousOn Q₂ D ∧
        ∀ z, Q₂ (z : Circle) = joinCurve w' (circularArc β (α + 2 * π)) z) →
      Continuous (g P₁ P₂ Q₁ Q₂) ∧ (∀ x, 1 ≤ ‖x‖ → g P₁ P₂ Q₁ Q₂ x = x) ∧
      (∀ z ∈ D, g P₁ P₂ Q₁ Q₂ (P₁ z) = Q₁ z ∧ g P₁ P₂ Q₁ Q₂ (P₂ z) = Q₂ z) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, g P₁ P₂ Q₁ Q₂ (w s) = w' s := by
    intro w w' P₁ P₂ Q₁ Q₂ hw hwa hwb hw0 hw1 ⟨hc₁, hi₁, hS₁⟩ ⟨hc₂, hi₂, hS₂⟩ hK hI hb₁ hb₂
      ⟨hd₁, hT₁⟩ ⟨hd₂, hT₂⟩
    have a₁ := e10 w hwb
    have a₂ := e11 w hwa
    have b₁ := e10 w' (hwb.trans hw1)
    have b₂ := e11 w' (hwa.trans hw0)
    have hsub₁ : P₁ '' D ⊆ D := fun x hx => hK.subset (Or.inl hx)
    have hsub₂ : P₂ '' D ⊆ D := fun x hx => hK.subset (Or.inr hx)
    have h₁ : ∀ z ∈ D, g P₁ P₂ Q₁ Q₂ (P₁ z) = Q₁ z := fun z hz => by
      simp only [g, if_pos (hsub₁ (mem_image_of_mem _ hz)), if_pos (mem_image_of_mem P₁ hz),
        hi₁.leftInvOn_invFunOn hz]
    have hws : ∀ s ∈ Icc (0 : ℝ) 1, g P₁ P₂ Q₁ Q₂ (w s) = w' s := fun s hs => by
      rw [← harc P₁ w α (a₁ α) a₂.1 hS₁ s hs, h₁ _ (hcb _), harc Q₁ w' α (b₁ α) b₂.1 hT₁ s hs]
    have h₂ : ∀ z ∈ D, g P₁ P₂ Q₁ Q₂ (P₂ z) = Q₂ z := fun z hz => by
      by_cases h : P₂ z ∈ P₁ '' D
      · obtain ⟨s, hs, e⟩ := hI ⟨h, mem_image_of_mem _ hz⟩
        have hz' : z = Circle.exp (π * s) := hi₂ hz (hcb _)
          (e.symm.trans (harc P₂ w _ (a₁ _) a₂.2 hS₂ s hs).symm)
        rw [← e, hws s hs, hz', harc Q₂ w' _ (b₁ _) b₂.2 hT₂ s hs]
      · simp only [g, if_pos (hsub₂ (mem_image_of_mem _ hz)), if_neg h,
          hi₂.leftInvOn_invFunOn hz]
    have hout : ∀ x, 1 ≤ ‖x‖ → g P₁ P₂ Q₁ Q₂ x = x := by
      intro x hx
      rcases hx.lt_or_eq with hx' | hx'
      · simp [g, hD, hx'.not_ge]
      obtain ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ :=
        (hK.symm ▸ (mem_closedBall_zero_iff.2 hx'.ge : x ∈ D) : x ∈ P₁ '' D ∪ P₂ '' D)
      · rw [h₁ z hz]
        rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 hz) with hz1 | hz1
        · obtain ⟨t, ht, he⟩ := exists_exp_pi_mul_eq ⟨z, mem_sphere_zero_iff_norm.2 hz1⟩
          have hzt : z = Circle.exp (π * t) := (congrArg Subtype.val he).symm
          have ht' : t ∈ Icc (0 : ℝ) 2 := Ico_subset_Icc_self ht
          rw [hzt, hT₁, hS₁, joinCurve_exp (b₁ α) b₂.1 ht', joinCurve_exp (a₁ α) a₂.1 ht']
          rw [hzt, hS₁, joinCurve_exp (a₁ α) a₂.1 ht'] at hx'
          unfold joinArcs at hx' ⊢
          split_ifs at hx' ⊢ with h
          · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ⟨ht.1, h⟩ with rfl | rfl | h'
            · exact hw0.symm
            · exact hw1.symm
            · exact absurd hx'.symm (mem_ball_zero_iff.1 (hw.mapsTo h')).ne
          · rfl
        · exact absurd hx'.symm
            (mem_ball_zero_iff.1 (hb₁ (mem_ball_zero_iff.2 hz1))).ne
      · rw [h₂ z hz]
        rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 hz) with hz1 | hz1
        · obtain ⟨t, ht, he⟩ := exists_exp_pi_mul_eq ⟨z, mem_sphere_zero_iff_norm.2 hz1⟩
          have hzt : z = Circle.exp (π * t) := (congrArg Subtype.val he).symm
          have ht' : t ∈ Icc (0 : ℝ) 2 := Ico_subset_Icc_self ht
          rw [hzt, hT₂, hS₂, joinCurve_exp (b₁ _) b₂.2 ht', joinCurve_exp (a₁ _) a₂.2 ht']
          rw [hzt, hS₂, joinCurve_exp (a₁ _) a₂.2 ht'] at hx'
          unfold joinArcs at hx' ⊢
          split_ifs at hx' ⊢ with h
          · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ⟨ht.1, h⟩ with rfl | rfl | h'
            · exact hw0.symm
            · exact hw1.symm
            · exact absurd hx'.symm (mem_ball_zero_iff.1 (hw.mapsTo h')).ne
          · rfl
        · exact absurd hx'.symm
            (mem_ball_zero_iff.1 (hb₂ (mem_ball_zero_iff.2 hz1))).ne
    refine ⟨?_, hout, fun z hz => ⟨h₁ z hz, h₂ z hz⟩, hws⟩
    have hcl : ∀ P : ℂ → ℂ, ContinuousOn P D → IsClosed (P '' D) := fun P hP =>
      ((isCompact_closedBall _ _).image_of_continuousOn hP).isClosed
    have hcon : ∀ P Q : ℂ → ℂ, ContinuousOn P D → InjOn P D → ContinuousOn Q D →
        ContinuousOn (Q ∘ invFunOn P D) (P '' D) := fun P Q hP hi hQ =>
      hQ.comp (continuousOn_invFunOn_of_isCompact (isCompact_closedBall _ _) hP hi)
        fun x hx => invFunOn_mem hx
    rw [← continuousOn_univ, show (univ : Set ℂ) = (P₁ '' D ∪ P₂ '' D) ∪ {x | 1 ≤ ‖x‖} by
      rw [hK]; ext x; simp [hD, le_total]]
    refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_ (hcl _ hc₁)
      (hcl _ hc₂)) (continuousOn_id.congr fun x hx => hout x hx) ((hcl _ hc₁).union (hcl _ hc₂))
      (isClosed_le continuous_const continuous_norm)
    · exact (hcon P₁ Q₁ hc₁ hi₁ hd₁).congr fun x hx => by
        obtain ⟨z, hz, rfl⟩ := hx
        rw [h₁ z hz, comp_apply, hi₁.leftInvOn_invFunOn hz]
    · exact (hcon P₂ Q₂ hc₂ hi₂ hd₂).congr fun x hx => by
        obtain ⟨z, hz, rfl⟩ := hx
        rw [h₂ z hz, comp_apply, hi₂.leftInvOn_invFunOn hz]
  obtain ⟨hc, ho, hz, hs⟩ := key u v P₁ P₂ Q₁ Q₂ hu ha hb h0 h1 ⟨hP₁c, hP₁i, hP₁S⟩
    ⟨hP₂c, hP₂i, hP₂S⟩ hPK hPI hPb₁ hPb₂ ⟨hQ₁c, hQ₁S⟩ ⟨hQ₂c, hQ₂S⟩
  obtain ⟨hc', ho', hz', -⟩ := key v u Q₁ Q₂ P₁ P₂ hv (ha.trans h0) (hb.trans h1) h0.symm h1.symm
    ⟨hQ₁c, hQ₁i, hQ₁S⟩ ⟨hQ₂c, hQ₂i, hQ₂S⟩ hQK hQI hQb₁ hQb₂ ⟨hP₁c, hP₁S⟩ ⟨hP₂c, hP₂S⟩
  have hleft : ∀ (A₁ A₂ B₁ B₂ : ℂ → ℂ), A₁ '' D ∪ A₂ '' D = D →
      (∀ x, 1 ≤ ‖x‖ → g A₁ A₂ B₁ B₂ x = x) →
      (∀ x, 1 ≤ ‖x‖ → g B₁ B₂ A₁ A₂ x = x) →
      (∀ z ∈ D, g A₁ A₂ B₁ B₂ (A₁ z) = B₁ z ∧ g A₁ A₂ B₁ B₂ (A₂ z) = B₂ z) →
      (∀ z ∈ D, g B₁ B₂ A₁ A₂ (B₁ z) = A₁ z ∧ g B₁ B₂ A₁ A₂ (B₂ z) = A₂ z) →
      ∀ x, g B₁ B₂ A₁ A₂ (g A₁ A₂ B₁ B₂ x) = x := by
    intro A₁ A₂ B₁ B₂ hA hg hg' hz hz' x
    rcases le_or_gt 1 ‖x‖ with hx | hx
    · rw [hg x hx, hg' x hx]
    obtain ⟨z, hzD, rfl⟩ | ⟨z, hzD, rfl⟩ :=
      (hA.symm ▸ (mem_closedBall_zero_iff.2 hx.le : x ∈ D) : x ∈ A₁ '' D ∪ A₂ '' D)
    · rw [(hz z hzD).1, (hz' z hzD).1]
    · rw [(hz z hzD).2, (hz' z hzD).2]
  exact ⟨⟨⟨g P₁ P₂ Q₁ Q₂, g Q₁ Q₂ P₁ P₂, hleft _ _ _ _ hPK ho ho' hz hz',
    hleft _ _ _ _ hQK ho' ho hz' hz⟩, hc, hc'⟩, ho, hs⟩

/-- The Alexander isotopy of a map of the plane. -/
def alexander (h : ℂ → ℂ) (t : ℝ) (x : ℂ) : ℂ := x + t • (h (t⁻¹ • x) - t⁻¹ • x)

/-- The Alexander trick in the plane: a homeomorphism which is the identity outside the open disc
is joined to the identity by homeomorphisms with the same property, which keep the
centre if it does. -/
theorem exists_alexander_center (h : ℂ ≃ₜ ℂ) (hout : ∀ x, 1 ≤ ‖x‖ → h x = x) :
    ∃ H : I → ℂ → ℂ, Continuous (fun p : I × ℂ => H p.1 p.2) ∧ (∀ t, Bijective (H t)) ∧
      (∀ x, H 0 x = x) ∧ (∀ x, H 1 x = h x) ∧ (∀ t x, 1 ≤ ‖x‖ → H t x = x) ∧
      (h 0 = 0 → ∀ t, H t 0 = 0) := by
  have heq : ∀ t : ℝ, 0 < t → ∀ x, alexander h t x = t • h (t⁻¹ • x) := fun t ht x => by
    rw [alexander, smul_sub, smul_inv_smul₀ ht.ne', add_sub_cancel]
  have hzero : ∀ x, alexander h 0 x = x := fun x => by simp [alexander]
  have hfix : ∀ t : I, ∀ x, 1 ≤ ‖x‖ → alexander h t x = x := by
    intro t x hx
    rcases t.2.1.eq_or_lt with h0 | h0
    · rw [← h0, hzero]
    · rw [alexander, hout, sub_self, smul_zero, add_zero]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le, ← div_eq_inv_mul, le_div_iff₀ h0,
        one_mul]
      exact t.2.2.trans hx
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖h x - x‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      (h.continuous.sub continuous_id).continuousOn
    refine ⟨max C 0, fun x => ?_⟩
    rcases le_or_gt 1 ‖x‖ with hx | hx
    · simp [hout x hx]
    · exact (hC x (mem_closedBall_zero_iff.2 hx.le)).trans (le_max_left _ _)
  refine ⟨fun t x => alexander h t x, ?_, fun t => ?_, hzero, fun x => ?_, hfix,
    fun h0 t => by simp [alexander, h0]⟩
  · refine continuous_snd.add (continuous_iff_continuousAt.2 fun p => ?_)
    rcases eq_or_ne (p.1 : ℝ) 0 with h0 | h0
    · rw [ContinuousAt, h0, zero_smul]
      refine squeeze_zero_norm (a := fun q : I × ℂ => (q.1 : ℝ) * C) (fun q => ?_) ?_
      · rw [norm_smul, Real.norm_of_nonneg q.1.2.1]
        exact mul_le_mul_of_nonneg_left (hC _) q.1.2.1
      · exact Continuous.tendsto' (by fun_prop) p 0 (by simp [h0])
    · have h1 : ContinuousAt (fun q : I × ℂ => (q.1 : ℝ)) p := by fun_prop
      have h2 : ContinuousAt (fun q : I × ℂ => (q.1 : ℝ)⁻¹ • q.2) p :=
        (h1.inv₀ h0).smul continuousAt_snd
      exact h1.smul ((h.continuous.continuousAt.comp h2).sub h2)
  · rcases t.2.1.eq_or_lt with h0 | h0
    · have : (fun x => alexander h t x) = id := funext fun x => by
        simp only [← h0]
        exact hzero x
      show Bijective (fun x => alexander h t x)
      exact this ▸ bijective_id
    · refine ⟨fun x y e => ?_, fun y => ⟨(t : ℝ) • h.symm ((t : ℝ)⁻¹ • y), ?_⟩⟩
      · simp only [heq _ h0] at e
        exact smul_right_injective _ (inv_ne_zero h0.ne')
          (h.injective (smul_right_injective _ h0.ne' e))
      · simp only [heq _ h0]
        rw [inv_smul_smul₀ h0.ne', h.apply_symm_apply, smul_inv_smul₀ h0.ne']
  · simp [alexander]

/-- The Alexander trick in the plane, without the clause on the centre. -/
theorem exists_alexander (h : ℂ ≃ₜ ℂ) (hout : ∀ x, 1 ≤ ‖x‖ → h x = x) :
    ∃ H : I → ℂ → ℂ, Continuous (fun p : I × ℂ => H p.1 p.2) ∧ (∀ t, Bijective (H t)) ∧
      (∀ x, H 0 x = x) ∧ (∀ x, H 1 x = h x) ∧ ∀ t x, 1 ≤ ‖x‖ → H t x = x :=
  let ⟨H, a, b, c, d, e, _⟩ := exists_alexander_center h hout
  ⟨H, a, b, c, d, e⟩

end Canon
