import Canon.Manifold.CurveFraming.Sanity
import Canon.Models.Published5.BoxTangleSystem
import Canon.Published5.BlackboardFraming
import Canon.Skein.VerticalFraming.Sanity

/-!
# Tests of the blackboard framing

* A curve has a blackboard framing exactly when it is nowhere vertical, and the blackboard framings
  of a curve are the positive continuous multiples of one of them.
* Examples: every curve in a level of the thickened surface has a blackboard framing; a curve with a
  vertical segment has none; a field that points downwards is none.
* For the links with their vertical framing and for the framed tangles in a box the condition is
  that of the library.
-/

namespace Published5

namespace BlackboardFramingSanity

open Set Filter
open scoped Manifold Topology ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I 1 S]

/-- A vertical field depends continuously on the point when its length does. -/
theorem continuous_vertical {K : Set (S × ℝ)} {a : K → ℝ} (ha : Continuous a) :
    Continuous fun p : K =>
      (⟨p, ((0, a p) : E × ℝ)⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) := by
  have h1 : Continuous fun x : S => (⟨x, (0 : E)⟩ : TangentBundle I S) :=
    (Bundle.contMDiff_zeroSection (n := 1) (IB := I) ℝ (TangentSpace I : S → Type _)).continuous
  have h2 : Continuous fun x : ℝ × ℝ => (⟨x.1, x.2⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    Manifold.continuous_tangentBundle_mk_iff.2 ⟨continuous_fst, continuous_snd⟩
  have h3 := (contMDiff_equivTangentBundleProd_symm (n := 0) (I := I) (M := S) (I' := 𝓘(ℝ, ℝ))
    (M' := ℝ)).continuous
  exact h3.comp ((h1.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (h2.comp ((continuous_snd.comp continuous_subtype_val).prodMk ha)))

/-- A subset of the thickened surface with a blackboard framing is nowhere vertical: a curve that
stays in it and has a vertical velocity has the velocity zero. -/
theorem velocity_eq_zero {K : Set (S × ℝ)}
    {v : (p : K) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) (p : S × ℝ)} (hv : IsBlackboardFraming I K v)
    {γ : ℝ → S × ℝ} (hγ : ∀ᶠ t in 𝓝[≥] 0, γ t ∈ K)
    (hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ (Ici 0) 0)
    (h0 : (mfderivWithin 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ (Ici 0) 0 (1 : ℝ) : E × ℝ).1 = 0) :
    (mfderivWithin 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ (Ici 0) 0 (1 : ℝ) : E × ℝ) = 0 := by
  obtain ⟨⟨-, h1⟩, h2⟩ := hv
  by_contra hne
  set w : E × ℝ := mfderivWithin 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ (Ici 0) 0 (1 : ℝ) with hw
  have hw2 : w.2 ≠ 0 := fun h => hne (Prod.ext h0 h)
  have h3 := h2 ⟨γ 0, hγ.self_of_nhdsWithin self_mem_Ici⟩
  set u : E × ℝ := v ⟨γ 0, hγ.self_of_nhdsWithin self_mem_Ici⟩ with hu
  have h4 : u.1 = 0 ∧ 0 < u.2 := h3
  refine h1 γ hγ hd (u.2 / w.2) (show u = (u.2 / w.2) • w from Prod.ext ?_ ?_)
  · rw [Prod.smul_fst, h0, smul_zero, h4.1]
  · rw [Prod.smul_snd, smul_eq_mul, div_mul_cancel₀ _ hw2]

/-- The constant upward field is the blackboard framing of every subset of the thickened surface
that is nowhere vertical. -/
theorem isBlackboardFraming_up {K : Set (S × ℝ)}
    (h : ∀ γ : ℝ → S × ℝ, (∀ᶠ t in 𝓝[≥] 0, γ t ∈ K) →
      MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ (Ici 0) 0 →
      (mfderivWithin 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ (Ici 0) 0 (1 : ℝ) : E × ℝ).1 = 0 →
        (mfderivWithin 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ (Ici 0) 0 (1 : ℝ) : E × ℝ) = 0) :
    IsBlackboardFraming I K fun _ => ((0, 1) : E × ℝ) := by
  refine ⟨⟨continuous_vertical continuous_const, fun γ hγ hd c hc => ?_⟩, fun p => ⟨rfl, one_pos⟩⟩
  have h1 := h γ hγ hd
  set w : E × ℝ := mfderivWithin 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ (Ici 0) 0 (1 : ℝ) with hw
  have hc' : ((0, 1) : E × ℝ) = c • w := hc
  have h2 : (1 : ℝ) = c * w.2 := congrArg Prod.snd hc'
  have h3 : (0 : E) = c • w.1 := congrArg Prod.fst hc'
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at h2
  have h4 : w = 0 := h1 ((smul_eq_zero.1 h3.symm).resolve_left hc0)
  rw [h4] at h2
  simp at h2

omit [IsManifold I 1 S] in
/-- Two vectors that are vertical and point upwards differ by a positive factor. -/
theorem eq_smul_of_isUpward {u u' : E × ℝ} (h : u.1 = 0 ∧ 0 < u.2) (h' : u'.1 = 0) :
    u' = (u'.2 / u.2) • u :=
  Prod.ext (by rw [Prod.smul_fst, h.1, h', smul_zero])
    (by rw [Prod.smul_snd, smul_eq_mul, div_mul_cancel₀ _ h.2.ne'])

/-- A field is a blackboard framing of a curve exactly when it is a positive continuous multiple of
a given one. -/
theorem isBlackboardFraming_iff_exists_smul {K : Set (S × ℝ)}
    {v v' : (p : K) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) (p : S × ℝ)}
    (h : IsBlackboardFraming I K v) :
    IsBlackboardFraming I K v' ↔
      ∃ c : K → ℝ, Continuous c ∧ ∀ p, 0 < c p ∧ v' p = c p • v p := by
  have key : ∀ {v : (p : K) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) (p : S × ℝ)},
      IsBlackboardFraming I K v → Continuous fun p => (v p : E × ℝ).2 := fun {v} h => by
    have h1 := Manifold.IsCurveFraming.continuous_mfderiv h.1 (f := Prod.snd) contMDiff_snd
    refine h1.congr fun p => ?_
    rw [mfderiv_snd]
    rfl
  refine ⟨fun h' => ⟨fun p => (v' p : E × ℝ).2 / (v p : E × ℝ).2,
    (key h').div (key h) fun p => (h.2 p).2.ne',
    fun p => ⟨div_pos (h'.2 p).2 (h.2 p).2, eq_smul_of_isUpward (h.2 p) (h'.2 p).1⟩⟩, ?_⟩
  rintro ⟨c, hc, hv'⟩
  have h1 : ∀ p, (v' p : E × ℝ) = (0, c p * (v p : E × ℝ).2) := fun p => by
    refine ((hv' p).2).trans (Prod.ext ?_ rfl)
    exact (congrArg (c p • ·) (h.2 p).1).trans (smul_zero _)
  refine ⟨⟨(continuous_vertical (hc.mul (key h))).congr fun p => ?_, fun γ hγ hd d hd' => ?_⟩,
    fun p => ⟨congrArg Prod.fst (h1 p), ?_⟩⟩
  · exact congrArg (fun w => (⟨p, w⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))) (h1 p).symm
  · obtain ⟨h2, h3⟩ := hv' ⟨γ 0, hγ.self_of_nhdsWithin self_mem_Ici⟩
    refine h.1.2 γ hγ hd ((c ⟨γ 0, hγ.self_of_nhdsWithin self_mem_Ici⟩)⁻¹ * d) ?_
    rw [mul_smul, ← hd', h3, smul_smul, inv_mul_cancel₀ h2.ne', one_smul]
  · exact (mul_pos (hv' p).1 (h.2 p).2).trans_eq (congrArg Prod.snd (h1 p)).symm

omit [IsManifold I 1 S] in
/-- The height of a curve in the thickened surface changes with the vertical component of its
velocity. -/
theorem hasDerivWithinAt_height {γ : ℝ → S × ℝ}
    (hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ (Ici 0) 0) :
    HasDerivWithinAt (fun t => (γ t).2)
      (mfderivWithin 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ (Ici 0) 0 (1 : ℝ) : E × ℝ).2 (Ici 0) 0 := by
  have key : ∀ f' : ℝ →L[ℝ] ℝ, HasFDerivWithinAt (fun t => (γ t).2) f' (Ici 0) 0 →
      HasDerivWithinAt (fun t => (γ t).2) (f' 1) (Ici 0) 0 := fun f' h => h.hasDerivWithinAt
  exact key _ (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
    ((hasMFDerivAt_snd (I := I) (I' := 𝓘(ℝ, ℝ)) (γ 0)).comp_hasMFDerivWithinAt 0
      hd.hasMFDerivWithinAt))

/-- The constant upward field is the blackboard framing of every curve that lies in one level
`S × {c}` of the thickened surface. -/
theorem isBlackboardFraming_up_of_level {K : Set (S × ℝ)} {c : ℝ} (hK : ∀ p ∈ K, p.2 = c) :
    IsBlackboardFraming I K fun _ => ((0, 1) : E × ℝ) := by
  refine isBlackboardFraming_up fun γ hγ hd h0 => Prod.ext h0 ?_
  have h1 : HasDerivWithinAt (fun t => (γ t).2) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) c).congr_of_eventuallyEq
      (hγ.mono fun t ht => hK _ ht) (hK _ (hγ.self_of_nhdsWithin self_mem_Ici))
  exact (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ (hasDerivWithinAt_height hd) h1

/-- A curve that contains a vertical segment has no blackboard framing. -/
theorem not_isBlackboardFraming_of_segment {K : Set (S × ℝ)} {x : S} {a b : ℝ} (hab : a < b)
    (hK : {x} ×ˢ Icc a b ⊆ K) (v) : ¬ IsBlackboardFraming I K v := by
  intro hv
  have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (x, a + t)) (Ici 0) 0 _ :=
    (hasMFDerivWithinAt_const x (Ici (0 : ℝ)) (0 : ℝ)).prodMk
      (hasMFDerivWithinAt_iff_hasFDerivWithinAt.2
        ((hasDerivAt_id (0 : ℝ)).const_add a).hasDerivWithinAt.hasFDerivWithinAt)
  have h2 := velocity_eq_zero hv (γ := fun t => (x, a + t)) ?_ h1.mdifferentiableWithinAt
  · rw [h1.mfderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici))] at h2
    have h3 : (1 : ℝ) • (1 : ℝ) = 0 := congrArg Prod.snd (h2 rfl)
    rw [one_smul] at h3
    exact one_ne_zero h3
  · have h3 : ∀ᶠ t : ℝ in 𝓝[≥] 0, t < b - a :=
      nhdsWithin_le_nhds (eventually_lt_nhds (sub_pos.2 hab))
    filter_upwards [h3, self_mem_nhdsWithin] with t ht ht0
    exact hK ⟨rfl, by simpa using ht0, by linarith⟩

end General

/-! ### The unit circle -/

/-- The unit circle of the plane at the height zero. -/
def circle : Set ((ℝ × ℝ) × ℝ) :=
  {p | p.1.1 ^ 2 + p.1.2 ^ 2 = 1 ∧ p.2 = 0}

/-- The constant upward field is the blackboard framing of the unit circle. -/
theorem isBlackboardFraming_circle :
    IsBlackboardFraming 𝓘(ℝ, ℝ × ℝ) circle fun _ => ((0, 1) : (ℝ × ℝ) × ℝ) :=
  isBlackboardFraming_up_of_level fun _ hp => hp.2

/-- So is the constant upward field of length two: the length of the framing vector is free. -/
theorem isBlackboardFraming_circle_two :
    IsBlackboardFraming 𝓘(ℝ, ℝ × ℝ) circle fun _ => ((0, 2) : (ℝ × ℝ) × ℝ) := by
  refine (isBlackboardFraming_iff_exists_smul isBlackboardFraming_circle).2
    ⟨fun _ => 2, continuous_const, fun p => ⟨two_pos, ?_⟩⟩
  have h : ((0, 2) : (ℝ × ℝ) × ℝ) = (2 : ℝ) • (0, 1) := by simp
  exact h

/-- The constant downward field is not the blackboard framing of the unit circle. -/
theorem not_isBlackboardFraming_circle_down :
    ¬ IsBlackboardFraming 𝓘(ℝ, ℝ × ℝ) circle fun _ => ((0, -1) : (ℝ × ℝ) × ℝ) := by
  rintro ⟨-, h⟩
  have h1 : (0 : ℝ) < -1 := (h ⟨((1, 0), 0), by norm_num [circle]⟩).2
  norm_num at h1

/-- The radial field along the unit circle, a framing that lies in the plane, is not its blackboard
framing. -/
theorem not_isBlackboardFraming_circle_radial :
    ¬ IsBlackboardFraming 𝓘(ℝ, ℝ × ℝ) circle fun p => ((p : (ℝ × ℝ) × ℝ).1, (0 : ℝ)) := by
  rintro ⟨-, h⟩
  exact lt_irrefl (0 : ℝ) (h ⟨((1, 0), 0), by norm_num [circle]⟩).2

/-- The sum of the radial and the upward field along the unit circle, a framing that is tilted
against the vertical direction, is not its blackboard framing. -/
theorem not_isBlackboardFraming_circle_tilted :
    ¬ IsBlackboardFraming 𝓘(ℝ, ℝ × ℝ) circle fun p => ((p : (ℝ × ℝ) × ℝ).1, (1 : ℝ)) := by
  rintro ⟨-, h⟩
  have h1 : ((1, 0) : ℝ × ℝ) = 0 := (h ⟨((1, 0), 0), by norm_num [circle]⟩).1
  exact one_ne_zero (congrArg Prod.fst h1)

/-- The constant upward field along the vertical axis, which is tangent to the axis, is not its
blackboard framing. -/
theorem not_isBlackboardFraming_axis :
    ¬ IsBlackboardFraming 𝓘(ℝ, ℝ × ℝ) {p : (ℝ × ℝ) × ℝ | p.1 = 0}
        fun _ => ((0, 1) : (ℝ × ℝ) × ℝ) :=
  not_isBlackboardFraming_of_segment zero_lt_one (x := 0) (fun _ hp => hp.1) _

section Box

open Skein

variable {a c : ℕ}

/-- The blackboard framing of the tangles in a box, the constant vector `(0, -1, 0)`, is the
blackboard framing by vectors of length one, the tangle being seen along the axis of `y`. -/
theorem isBlackboard_iff (T : FramedTangleB a c)
    {v : curveSet (boxSystem T.toTangleB) → (ℝ × ℝ) × ℝ}
    (hv : IsFieldAlong (boxSystem T.toTangleB) (boxFraming T) v) :
    T.IsBlackboard ↔ IsBlackboardFraming 𝓘(ℝ, ℝ × ℝ) (curveSet (boxSystem T.toTangleB)) v ∧
      ∀ p, (v p).2 = 1 := by
  have h0 : ∀ u : ℝ × ℝ × ℝ, u = (0, -1, 0) ↔ (sideView u).1 = 0 ∧ (sideView u).2 = 1 := by
    rintro ⟨x, y, z⟩
    simp only [sideView_apply, Prod.mk.injEq, Prod.mk_eq_zero]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩
      norm_num
    · rintro ⟨⟨rfl, rfl⟩, h⟩
      exact ⟨rfl, by linarith, rfl⟩
  have h1 : T.IsBlackboard ↔ ∀ κ, ∀ t ∈ coreDomain c a κ,
      (boxFraming T κ t).1 = 0 ∧ (boxFraming T κ t).2 = 1 := by
    constructor
    · rintro ⟨h1, h2⟩ (j | i) t ht
      · exact (h0 _).1 (h2 j t)
      · exact (h0 _).1 (h1 i t ht)
    · refine fun h => ⟨fun i t ht => (h0 _).2 (h (Sum.inr i) t ht), fun j t => (h0 _).2 ?_⟩
      have h2 := h (Sum.inl j) (Int.fract t) ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
      have h3 := (periodic_boxFraming T j).sub_int_mul_eq (x := t) ⌊t⌋
      rw [mul_one] at h3
      rwa [show boxFraming T (Sum.inl j) (Int.fract t) = boxFraming T (Sum.inl j) t from h3] at h2
  rw [h1, (isCurveSystem_boxSystem T.toTangleB).isBlackboardFraming_iff (continuous_boxFraming T)
    (periodic_boxFraming T) hv]
  constructor
  · refine fun h => ⟨fun κ t ht => ⟨boxFraming_ne T κ t ht, (h κ t ht).1, ?_⟩, ?_⟩
    · rw [(h κ t ht).2]
      exact one_pos
    · rintro ⟨p, hp⟩
      obtain ⟨κ, t, ht, rfl⟩ := mem_iUnion.1 hp
      exact (congrArg Prod.snd (hv κ t ht)).trans (h κ t ht).2
  · rintro ⟨h2, h3⟩ κ t ht
    exact ⟨(h2 κ t ht).2.1, (congrArg Prod.snd (hv κ t ht)).symm.trans (h3 _)⟩

end Box

section Link

open Skein

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The vertical framing of the framed links of this library is the blackboard framing: a link `K`
under a framed link `L` with the vertical framing has the constant upward field as its blackboard
framing, and `L` is swept out by short segments in its direction. -/
theorem isBlackboardFraming_of_isVerticalFramingOf
    {L : Skein.FramedLink (𝓘(ℝ, F).prod 𝓘(ℝ, ℝ)) (F × ℝ)} {K : Set (F × ℝ)}
    (hL : L.IsVerticalFramingOf K) :
    IsBlackboardFraming 𝓘(ℝ, F) K (fun _ => ((0, 1) : F × ℝ)) ∧
      ∃ r : ℝ, 0 < r ∧
        (L : Set (F × ℝ)) = {p | ∃ q ∈ K, ∃ s ∈ Icc (-r) r, p = q + s • ((0, 1) : F × ℝ)} := by
  constructor
  · obtain ⟨n, γ, h, h1, h2, h3, h4, h5, h6, rfl⟩ :=
      VerticalFramingSanity.exists_immersed_of_isVerticalFramingOf hL
    let δ : Fin n ⊕ Fin 0 → ℝ → F × ℝ := Sum.elim (fun i t => (γ i t, h i t)) fun i => i.elim0
    have hδ : ∀ i t, HasDerivAt (δ (Sum.inl i)) (deriv (γ i) t, deriv (h i) t) t := fun i t =>
      (((contMDiff_iff_contDiff.1 (h1 i)).differentiable (by simp) t).hasDerivAt).prodMk
        (((h2 i).differentiable (by simp) t).hasDerivAt)
    have h7 : ∀ i t, deriv (γ i) t ≠ 0 := fun i t h0 => h5 i t (by
      rw [mfderiv_eq_fderiv]
      exact ContinuousLinearMap.ext_ring ((fderiv_apply_one_eq_deriv).trans h0))
    have hsys : IsCurveSystem δ := by
      refine ⟨?_, fun i t => Prod.ext (h3 i t) (h4 i t), ?_, ?_⟩
      · rintro (i | i)
        · exact ((contMDiff_iff_contDiff.1 (h1 i)).prodMk (h2 i)).of_le (by norm_cast)
        · exact i.elim0
      · rintro (i | i) t -
        · rw [(hδ i t).deriv]
          exact fun h0 => h7 i t (congrArg Prod.fst h0)
        · exact i.elim0
      · rintro (i | i) (i' | i') t ht t' ht' h0
        · obtain ⟨rfl, k, rfl⟩ := h6 i i' t t' h0
          have ht : t ∈ Ico (0 : ℝ) 1 := ht
          have ht' : t + k ∈ Ico (0 : ℝ) 1 := ht'
          have hk : k = 0 := by
            have h8 : (-1 : ℝ) < k := by linarith [ht.2, ht'.1]
            have h9 : (k : ℝ) < 1 := by linarith [ht.1, ht'.2]
            have h8 : (-1 : ℤ) < k := by exact_mod_cast h8
            have h9 : k < (1 : ℤ) := by exact_mod_cast h9
            omega
          simp [hk]
        · exact i'.elim0
        · exact i.elim0
        · exact i.elim0
    have hK : (⋃ i, range fun t => (γ i t, h i t)) = curveSet δ := by
      ext q
      constructor
      · intro hq
        obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
        exact mem_iUnion.2 ⟨Sum.inl i, _, hsys.exists_eq i t⟩
      · intro hq
        obtain ⟨i | i, t, -, rfl⟩ := mem_iUnion.1 hq
        · exact mem_iUnion.2 ⟨i, t, rfl⟩
        · exact i.elim0
    rw [hK]
    refine (hsys.isBlackboardFraming_iff (ν := fun _ _ => (0, 1)) (fun _ => continuous_const)
      (fun _ _ => rfl) fun _ _ _ => rfl).2 ?_
    rintro (i | i) t -
    · refine ⟨fun c hc => ?_, rfl, one_pos⟩
      rw [(hδ i t).deriv] at hc
      have h8 := (smul_eq_zero.1 (congrArg Prod.fst hc).symm).resolve_right (h7 i t)
      rw [h8, zero_smul] at hc
      exact one_ne_zero (congrArg Prod.snd hc)
    · exact i.elim0
  · obtain ⟨r, hr, h⟩ := VerticalFramingSanity.coe_eq_of_isVerticalFramingOf hL
    refine ⟨r, hr, h.trans (Set.ext fun p => exists_congr fun q => and_congr_right fun _ => ?_)⟩
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨p.2 - q.2, abs_le.1 h2, Prod.ext ?_ ?_⟩
      · simp [h1]
      · simp
    · rintro ⟨s, hs, rfl⟩
      refine ⟨by simp, ?_⟩
      simpa using abs_le.2 hs

end Link

end BlackboardFramingSanity

end Published5
