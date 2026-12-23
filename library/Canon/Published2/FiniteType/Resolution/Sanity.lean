/-
Tests for resolutions of singular links.
-/
import Canon.Published2.FiniteType.Resolution
import Canon.Lemmas.Clasper.SingularLink
import Canon.Lemmas.Links2.FiniteType.ResolutionUnique
import Canon.Vassiliev.Symbol

/-!
# Tests for resolutions of singular links

The rays of an unfolding, in the directions of the corners of the cube, are resolving families:
their members are the resolutions counted by the desingularization map.  In a real vector space of
dimension three every singular link of closed curves has a resolution for every choice of signs.
The plane figure-eight curve is resolved by two knots.
-/

namespace Published2.FiniteTypeSanity

open scoped Manifold ContDiff
open Clasper Set Filter Published2.FiniteType Clasper.SingularLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c k : ℕ} {P : Fin a × Bool → M} {o : Manifold.Orientation I M}

omit [IsManifold I 1 M] in
/-- The velocity of a point of the curves along a ray of a family, by the chain rule. -/
theorem velocity_ray {F : (Fin k → ℝ) → CurveParam a c → M} {x : CurveParam a c}
    (hF : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) I (fun u => F u x) 0) (w : Fin k → ℝ) :
    Knot.velocity I (fun s => F (s • w) x) 0 =
      (mfderiv 𝓘(ℝ, Fin k → ℝ) I (fun u => F u x) 0 : (Fin k → ℝ) →L[ℝ] E) w := by
  have hr : HasFDerivAt (fun s : ℝ => s • w) ((ContinuousLinearMap.id ℝ ℝ).smulRight w) 0 :=
    (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.smul_const w
  have hg : HasMFDerivAt 𝓘(ℝ, Fin k → ℝ) I (fun u => F u x) ((fun s : ℝ => s • w) 0)
      (mfderiv 𝓘(ℝ, Fin k → ℝ) I (fun u => F u x) 0 : (Fin k → ℝ) →L[ℝ] E) := by
    have e : (fun s : ℝ => s • w) 0 = 0 := zero_smul ℝ w
    rw [e]
    exact hF.hasMFDerivAt
  have h : mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => F (s • w) x) 0 = _ :=
    (hg.comp (0 : ℝ) hr.hasMFDerivAt).mfderiv
  unfold Knot.velocity
  rw [h]
  show (mfderiv 𝓘(ℝ, Fin k → ℝ) I (fun u => F u x) 0 : (Fin k → ℝ) →L[ℝ] E)
    ((1 : ℝ) • w) = _
  rw [one_smul]

omit [IsManifold I 1 M] in
/-- The velocity of a point of the curves along a ray is the combination of its velocities in the
coordinate directions. -/
theorem velocity_ray_eq_sum {F : (Fin k → ℝ) → CurveParam a c → M} {x : CurveParam a c}
    (hF : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) I (fun u => F u x) 0) (w : Fin k → ℝ) :
    Knot.velocity I (fun s => F (s • w) x) 0 = ∑ l, w l • drift I F 0 l x := by
  have hd : ∀ l, drift I F 0 l x = Knot.velocity I (fun s => F (s • Pi.single l 1) x) 0 := by
    intro l
    have h : (fun s : ℝ => F (s • Pi.single l 1) x) = fun s => F (Function.update 0 l s) x := by
      funext s
      congr 1
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rfl
    rw [h]
    rfl
  obtain ⟨D, hD⟩ : ∃ D : (Fin k → ℝ) →L[ℝ] E, ∀ w : Fin k → ℝ,
      Knot.velocity I (fun s => F (s • w) x) 0 = D w := ⟨_, velocity_ray hF⟩
  simp only [hd, hD]
  conv_lhs => rw [pi_eq_sum_univ' w, map_sum]
  simp only [map_smul]

/-- Along a ray of an unfolding the two branches at the `l`-th double point separate as in the
direction of the coordinate `l`. -/
theorem velocity_ray_sub {F : (Fin k → ℝ) → CurveParam a c → M} {A B : Fin k → CurveParam a c}
    (hF : Link.vassilievFiltration.IsUnfolding o F A B) (w : Fin k → ℝ) (l : Fin k) :
    Knot.velocity I (fun s => F (s • w) (A l)) 0 - Knot.velocity I (fun s => F (s • w) (B l)) 0 =
      w l • (drift I F 0 l (A l) - drift I F 0 l (B l)) := by
  have hd : ∀ x, MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) I (fun u => F u x) 0 := by
    intro x
    rcases x with ⟨i, t⟩ | ⟨j, s⟩
    · exact ((hF.1 i).comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
    · exact ((hF.2.1 j).comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  rw [velocity_ray_eq_sum (hd _), velocity_ray_eq_sum (hd _), ← Finset.sum_sub_distrib,
    Finset.sum_eq_single l, smul_sub]
  · intro m _ hm
    have h : (fun s => F (Function.update 0 m s) (A l)) =
        fun s => F (Function.update 0 m s) (B l) := by
      funext s
      exact ((hF.2.2 _).2.2.2.1 _ _).2 (Or.inr ⟨l, by rw [Function.update_of_ne hm.symm]; rfl,
        Or.inl ⟨SameParam.refl _, SameParam.refl _⟩⟩)
    have h' : drift I F 0 m (A l) = drift I F 0 m (B l) := by
      unfold drift
      rw [h]
      rfl
    rw [h', sub_self]
  · exact fun h => absurd (Finset.mem_univ l) h

/-! ### Signs -/

omit [IsManifold I 1 M] in
/-- A sign acts on vectors by multiplication with `1` or `-1`. -/
theorem units_smul_eq (ε : ℤˣ) (v : E) : ε • v = ((ε : ℤ) : ℝ) • v := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

/-- The rays of a family are smooth. -/
theorem contMDiff_ray (w : Fin k → ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin k → ℝ) ∞ fun s : ℝ => s • w :=
  (contDiff_id.smul contDiff_const).contMDiff

/-- **The resolutions of the desingularization map.**  Let the singular link `γ` be the centre of an
unfolding.  The ray of the unfolding in the direction of a corner `δ` of the cube resolves `γ`, with
the sign `δ l` at the `l`-th double point. -/
theorem isResolvingFamily_ray {F : (Fin k → ℝ) → CurveParam a c → M} {A B : Fin k → CurveParam a c}
    (hF : Link.vassilievFiltration.IsUnfolding o F A B) {γ : SingularLink I M P c}
    (h0 : F 0 = γ.curves) (δ : Fin k → ℤˣ) (ε : γ.doublePoints → ℤˣ)
    (hε : ∀ (p : γ.doublePoints) l, F 0 (A l) = p → ε p = δ l) :
    IsResolvingFamily o γ ε fun s => F (s • fun l => ((δ l : ℤ) : ℝ)) where
  arc_contMDiff i := (hF.1 i).comp (((contMDiff_ray _).comp contMDiff_fst).prodMk contMDiff_snd)
  circle_contMDiff j :=
    (hF.2.1 j).comp (((contMDiff_ray _).comp contMDiff_fst).prodMk contMDiff_snd)
  apply_eq_of_sameParam s x y h := ((hF.2.2 _).2.2.2.1 x y).2 (Or.inl h)
  apply_zero := by rw [zero_smul, h0]
  exists_link s hs := by
    have := γ.isManifold
    have := γ.t2Space
    obtain ⟨hvel, hproper, hends, hinj, -⟩ := hF.2.2 (s • fun l => ((δ l : ℤ) : ℝ))
    rw [h0] at hends
    refine Link.exists_curves_eq (fun i => ?_) (fun j => ?_) hvel hproper (fun x y => ?_)
      fun i => ⟨(hends i).1.trans (γ.arc_zero i), (hends i).2.trans (γ.arc_one i)⟩
    · exact (hF.1 i).comp (contMDiff_const.prodMk contMDiff_id)
    · exact (hF.2.1 j).comp (contMDiff_const.prodMk contMDiff_id)
    · rw [hinj x y]
      refine or_iff_left ?_
      rintro ⟨l, hl, -⟩
      rcases mul_eq_zero.1 (show s * ((δ l : ℤ) : ℝ) = 0 from hl) with h | h
      · exact hs.ne' h
      · exact (δ l).ne_zero (by exact_mod_cast h)
  isPositiveFrame p x y hxy hx hy := by
    have hinj := fun u => (hF.2.2 u).2.2.2.1
    have key : ∀ l, F 0 (A l) = p → IsPositiveFrame o (p : M)
        ![velocity I γ.curves (A l), velocity I γ.curves (B l),
          ε p • (Knot.velocity I (fun s => F (s • fun l => ((δ l : ℤ) : ℝ)) (A l)) 0 -
            Knot.velocity I (fun s => F (s • fun l => ((δ l : ℤ) : ℝ)) (B l)) 0)] := by
      intro l hl
      rw [velocity_ray_sub hF, hε p l hl, ← units_smul_eq, smul_smul, Int.units_mul_self, one_smul,
        ← hl, ← h0]
      exact (hF.2.2 0).2.2.2.2 l rfl
    have hsame : ∀ {z z' : CurveParam a c}, SameParam z z' →
        velocity I γ.curves z = velocity I γ.curves z' ∧ ∀ u, F u z = F u z' := fun h =>
      ⟨γ.velocity_eq_of_sameParam h, fun u => (hinj u _ _).2 (Or.inl h)⟩
    rw [← h0] at hx hy
    rcases (hinj 0 x y).1 (hx.trans hy.symm) with h | ⟨l, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact absurd h hxy
    · have h := key l (by rw [← (hsame h1).2, hx])
      rw [(hsame h1).1, (hsame h2).1]
      simp only [(hsame h1).2, (hsame h2).2]
      exact h
    · have h := (key l (by rw [← (hsame h2).2, hy])).swap
      rw [← smul_neg, neg_sub] at h
      rw [(hsame h1).1, (hsame h2).1]
      simp only [(hsame h1).2, (hsame h2).2]
      exact h

/-- Three vectors and the same vectors with the last one reversed are not both positively oriented
frames. -/
theorem not_isPositiveFrame_neg {p : M} {v v' w : E}
    (h : IsPositiveFrame o p ![v, v', w]) : ¬ IsPositiveFrame o p ![v, v', -w] := fun h' => by
  have h0 := (h.linearIndependent_combo h' zero_le_one zero_le_one (by norm_num)).ne_zero 2
  simp at h0

/-- A family resolves a singular link with one choice of signs only. -/
theorem sign_unique {γ : SingularLink I M P c} {ε ε' : γ.doublePoints → ℤˣ}
    {F : ℝ → CurveParam a c → M} (h : IsResolvingFamily o γ ε F)
    (h' : IsResolvingFamily o γ ε' F) : ε = ε' := by
  funext p
  obtain ⟨x, y, hxy, hx, hy⟩ := (γ.mem_doublePoints p).1 p.2
  by_contra hne
  have h1 := h.isPositiveFrame p x y hxy hx hy
  have h2 := h'.isPositiveFrame p x y hxy hx hy
  rw [Int.units_ne_iff_eq_neg.1 (Ne.symm hne), Units.neg_smul] at h2
  exact not_isPositiveFrame_neg h1 h2

/-- For the opposite orientation of the manifold a family resolves with the opposite signs. -/
theorem isResolvingFamily_neg {γ : SingularLink I M P c} {ε : γ.doublePoints → ℤˣ}
    {F : ℝ → CurveParam a c → M} (h : IsResolvingFamily o γ ε F) :
    IsResolvingFamily (-o) γ (-ε) F where
  arc_contMDiff := h.arc_contMDiff
  circle_contMDiff := h.circle_contMDiff
  apply_eq_of_sameParam := h.apply_eq_of_sameParam
  apply_zero := h.apply_zero
  exists_link := h.exists_link
  isPositiveFrame p x y hxy hx hy := by
    have h1 := (h.isPositiveFrame p x y hxy hx hy).neg (o' := -o) rfl
    rwa [← Units.neg_smul] at h1

/-! ### Links -/

/-- A link, as a singular link without double points, is resolved by the constant family. -/
theorem isResolvingFamily_ofLink (o : Manifold.Orientation I M) (L : Link I M P c)
    (ε : (ofLink L).doublePoints → ℤˣ) : IsResolvingFamily o (ofLink L) ε fun _ => L.curves where
  arc_contMDiff i := (L.arc_contMDiff i).comp contMDiff_snd
  circle_contMDiff j := (L.toLink.contMDiff j).comp contMDiff_snd
  apply_eq_of_sameParam _ _ _ h := L.curves_eq_iff.2 h
  apply_zero := rfl
  exists_link _ _ := ⟨L, rfl⟩
  isPositiveFrame p := absurd p.2 (Finset.notMem_empty _)

/-- A link is a resolution of itself. -/
theorem isResolution_ofLink (o : Manifold.Orientation I M) (L : Link I M P c)
    (ε : (ofLink L).doublePoints → ℤˣ) : IsResolution o (ofLink L) ε L :=
  ⟨_, L, isResolvingFamily_ofLink o L ε, rfl, Link.Equivalent.refl L⟩

/-- The resolutions of a singular link form classes of equivalent links. -/
theorem isResolution_of_equivalent {γ : SingularLink I M P c} {ε : γ.doublePoints → ℤˣ}
    {L L' : Link I M P c} (h : IsResolution o γ ε L) (hL : L.Equivalent L') :
    IsResolution o γ ε L' := by
  obtain ⟨F, L₁, hF, h1, h2⟩ := h
  exact ⟨F, L₁, hF, h1, h2.trans hL⟩

/-- A resolution is homotopic to the singular link. -/
theorem curveHomotopic {γ : SingularLink I M P c} {ε : γ.doublePoints → ℤˣ} {L : Link I M P c}
    (h : IsResolution o γ ε L) : CurveHomotopic γ.curves L.curves := by
  obtain ⟨F, L', hF, h1, h2⟩ := h
  have hc : Continuous fun p : ℝ × CurveParam a c => F p.1 p.2 :=
    continuous_prod_curveParam (fun i => (hF.arc_contMDiff i).continuous)
      fun j => (hF.circle_contMDiff j).continuous
  have hlink : ∀ s : ℝ, (∀ i, F (max s 0) (Sum.inl (i, 0)) = P (i, false) ∧
      F (max s 0) (Sum.inl (i, 1)) = P (i, true)) ∧
        ∀ x y, SameParam x y → F (max s 0) x = F (max s 0) y := by
    intro s
    rcases le_or_gt s 0 with hs | hs
    · rw [max_eq_right hs, hF.apply_zero]
      exact ⟨fun i => ⟨γ.arc_zero i, γ.arc_one i⟩, γ.curves_eq_of_sameParam⟩
    · obtain ⟨L₁, hL₁⟩ := hF.exists_link s hs
      rw [max_eq_left hs.le, ← hL₁]
      exact ⟨fun i => ⟨L₁.arc_zero i, L₁.arc_one i⟩, fun x y h => L₁.curves_eq_iff.2 h⟩
  have hγ : CurveHomotopic γ.curves L'.curves :=
    ⟨fun s => F (max s 0), hc.comp (((continuous_fst.max continuous_const).prodMk continuous_snd)),
      by simp only [max_self, hF.apply_zero], by simp only [max_eq_left zero_le_one, h1],
      fun s i => ⟨((hlink s).1 i).1.trans (γ.arc_zero i).symm,
        ((hlink s).1 i).2.trans (γ.arc_one i).symm⟩, fun s => (hlink s).2⟩
  exact hγ.trans h2.curveHomotopic

/-- A resolving family cannot jump from one link to another one. -/
theorem eq_of_jump {L L' : Link I M P c} {ε : (ofLink L).doublePoints → ℤˣ}
    (h : IsResolvingFamily o (ofLink L) ε fun s => if s ≤ 1 then L.curves else L'.curves) :
    L = L' := by
  have := L.toLink.t2Space
  refine Link.curves_injective (funext fun x => ?_)
  have hc : Continuous fun s : ℝ => (if s ≤ 1 then L.curves else L'.curves) x := by
    rcases x with ⟨i, t⟩ | ⟨j, t⟩
    · exact (h.arc_contMDiff i).continuous.comp (continuous_id.prodMk continuous_const)
    · exact (h.circle_contMDiff j).continuous.comp (continuous_id.prodMk continuous_const)
  have h1 := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
  rw [if_pos le_rfl] at h1
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [if_neg (not_le.2 hs)]

/-- The constant family does not resolve a singular link that has a double point. -/
theorem not_isResolvingFamily_const {γ : SingularLink I M P c} {p : M} (hp : p ∈ γ.doublePoints)
    (ε : γ.doublePoints → ℤˣ) : ¬ IsResolvingFamily o γ ε fun _ => γ.curves := fun h => by
  obtain ⟨L, hL⟩ := h.exists_link 1 one_pos
  have h0 := γ.exists_link_iff.1 ⟨L, hL⟩
  rw [h0] at hp
  exact absurd hp (Finset.notMem_empty p)

/-! ### The figure-eight curve -/

/-- The figure-eight family `t ↦ (cos t, sin 2t, u sin t)` is an unfolding with one double point. -/
theorem isUnfolding_figureEight : Link.vassilievFiltration.IsUnfolding
    (Manifold.Orientation.euclidean 3) figureEightFamily figureEightA figureEightB :=
  ⟨fun i => i.elim0, contMDiff_figureEightFamily, fun u => ⟨velocity_figureEightFamily_ne_zero u,
    isProper_of_boundaryless _, fun i => i.elim0, figureEightFamily_eq_iff u,
    fun l _ => isPositiveFrame_figureEightFamily u l⟩⟩

/-- The plane figure-eight curve `t ↦ (cos t, sin 2t, 0)`, as a singular knot. -/
noncomputable def figureEight :
    SingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 1 :=
  ofUnfolding isUnfolding_figureEight fun i => i.elim0

/-- The figure-eight curve has one double point. -/
theorem card_doublePoints_figureEight : figureEight.doublePoints.card = 1 :=
  card_doublePoints_ofUnfolding _ _

/-- The figure-eight family resolves the plane figure-eight curve, on the side `s > 0` with a
positive crossing and on the side `s < 0` with a negative one. -/
theorem isResolvingFamily_figureEight (ε : ℤˣ) :
    IsResolvingFamily (Manifold.Orientation.euclidean 3) figureEight (fun _ => ε)
      fun s => figureEightFamily fun _ => s * ((ε : ℤ) : ℝ) :=
  isResolvingFamily_ray isUnfolding_figureEight rfl (fun _ => ε) _ fun _ _ _ => rfl

/-- The positive resolution of the plane figure-eight curve is the knot
`t ↦ (cos t, sin 2t, sin t)`. -/
theorem isResolution_figureEight_one :
    IsResolution (Manifold.Orientation.euclidean 3) figureEight (fun _ => 1)
      (figureEightKnot 1 one_ne_zero) :=
  ⟨_, _, isResolvingFamily_figureEight 1, by
    rw [curves_figureEightKnot]
    simp, Link.Equivalent.refl _⟩

/-- The negative resolution of the plane figure-eight curve is the knot
`t ↦ (cos t, sin 2t, -sin t)`. -/
theorem isResolution_figureEight_neg_one :
    IsResolution (Manifold.Orientation.euclidean 3) figureEight (fun _ => -1)
      (figureEightKnot (-1) (neg_ne_zero.2 one_ne_zero)) :=
  ⟨_, _, isResolvingFamily_figureEight (-1), by
    rw [curves_figureEightKnot]
    simp, Link.Equivalent.refl _⟩

/-- The family `t ↦ (cos t, sin 2t, s sin t)` does not open the double point of the figure-eight
curve to a negative crossing. -/
theorem not_isResolvingFamily_figureEight :
    ¬ IsResolvingFamily (Manifold.Orientation.euclidean 3) figureEight (fun _ => -1)
      fun s => figureEightFamily fun _ => s := fun h => by
  have h1 := isResolvingFamily_figureEight 1
  simp only [Units.val_one, Int.cast_one, mul_one] at h1
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (card_doublePoints_figureEight.symm ▸ one_pos)
  exact absurd (congrFun (sign_unique h h1) ⟨p, hp⟩) (by decide)

/-! ### Closed curves in space -/

section Space

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P₀ : Fin 0 × Bool → V}

/-- The rays of an unfolding of a singular link of closed curves are resolving families. -/
theorem isResolvingFamily_closedFamily {o : Manifold.Orientation 𝓘(ℝ, V) V}
    {K : Knot.MarkedSingularLink 𝓘(ℝ, V) V c k} {F : (Fin k → ℝ) → Fin c → ℝ → V}
    (hF : K.IsUnfolding F)
    (hpos : ∀ (u : Fin k → ℝ) (l : Fin k), u l = 0 →
      IsPositiveFrame o (F u (K.branch l true).1 (K.branch l true).2)
        ![Knot.velocity 𝓘(ℝ, V) (F u (K.branch l true).1) (K.branch l true).2,
          Knot.velocity 𝓘(ℝ, V) (F u (K.branch l false).1) (K.branch l false).2,
          Knot.velocity 𝓘(ℝ, V) (fun s => F (Function.update u l s) (K.branch l true).1
              (K.branch l true).2) 0 -
            Knot.velocity 𝓘(ℝ, V) (fun s => F (Function.update u l s) (K.branch l false).1
              (K.branch l false).2) 0])
    {γ : SingularLink 𝓘(ℝ, V) V P₀ c} (hK : ∀ j s, K j s = γ.curves (Sum.inr (j, s)))
    (δ : Fin k → ℤˣ) (ε : γ.doublePoints → ℤˣ)
    (hε : ∀ (p : γ.doublePoints) l, K (K.branch l true).1 (K.branch l true).2 = p → ε p = δ l) :
    IsResolvingFamily o γ ε fun s => closedFamily F (s • fun l => ((δ l : ℤ) : ℝ)) := by
  have hU : Link.vassilievFiltration.IsUnfolding o (closedFamily F)
      (fun l => Sum.inr (K.branch l true)) fun l => Sum.inr (K.branch l false) :=
    ⟨fun i => i.elim0, hF.1, fun u => ⟨velocity_closedFamily_ne_zero hF u,
      isProper_of_boundaryless _, fun i => i.elim0, closedFamily_eq_iff hF u,
      fun l hl => isPositiveFrame_closedFamily hpos u l hl⟩⟩
  have h0 : closedFamily F 0 = γ.curves := by
    funext x
    rcases x with p | p
    · exact p.1.elim0
    · exact (hF.apply_zero p.1 p.2).trans (hK _ _)
  exact isResolvingFamily_ray hU h0 δ ε fun p l hl =>
    hε p l ((hF.apply_zero _ _).symm.trans hl)

/-- In a real vector space of dimension three every singular link of closed curves has a
resolution for every choice of signs. -/
theorem exists_isResolution [FiniteDimensional ℝ V] (hV : Module.finrank ℝ V = 3)
    (o : Manifold.Orientation 𝓘(ℝ, V) V) (γ : SingularLink 𝓘(ℝ, V) V P₀ c)
    (ε : γ.doublePoints → ℤˣ) : ∃ L, IsResolution o γ ε L := by
  obtain ⟨K, hK⟩ := γ.exists_knot
  obtain ⟨F, hF, hpos⟩ := exists_isUnfolding_isPositiveFrame hV o K
  have hp : ∀ l, K (K.branch l true).1 (K.branch l true).2 ∈ γ.doublePoints := fun l =>
    (γ.mem_doublePoints _).2 ⟨Sum.inr (K.branch l true), Sum.inr (K.branch l false),
      fun h => K.not_sameParam_branch l (sameParam_inr_inr.1 h), (hK _ _).symm, by
        rw [K.apply_branch l]
        exact (hK _ _).symm⟩
  have hR := isResolvingFamily_closedFamily hF hpos hK (fun l => ε ⟨_, hp l⟩) ε fun p l hl => by
    congr 1
    exact Subtype.ext hl.symm
  obtain ⟨L, hL⟩ := hR.exists_link 1 one_pos
  exact ⟨L, _, L, hR, hL, Link.Equivalent.refl L⟩

/-- The resolutions of a singular link of closed curves with given signs form one class of
equivalent links. -/
theorem equivalent_iff [FiniteDimensional ℝ V] {o : Manifold.Orientation 𝓘(ℝ, V) V}
    {γ : SingularLink 𝓘(ℝ, V) V P₀ c} {ε : γ.doublePoints → ℤˣ} {L L' : Link 𝓘(ℝ, V) V P₀ c}
    (h : IsResolution o γ ε L) : IsResolution o γ ε L' ↔ L.Equivalent L' :=
  ⟨h.equivalent, isResolution_of_equivalent h⟩

end Space

/-- **Positive complete resolutions.**  The links of a positive complete resolution of a singular
link of closed curves in Euclidean space are its resolutions, with the signs of their corners of
the cube. -/
theorem isResolution_of_isPositiveResolution
    {K : Knot.MarkedSingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) c k}
    {T : (Fin k → Bool) → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) c}
    (h : K.IsPositiveResolution T) (δ : Fin k → Bool)
    {P₀ : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)} (ε : (ofKnot (P₀ := P₀) K).doublePoints → ℤˣ)
    (hε : ∀ (p : (ofKnot (P₀ := P₀) K).doublePoints) l,
      K (K.branch l true).1 (K.branch l true).2 = p → ε p = if δ l then 1 else -1) :
    IsResolution (Manifold.Orientation.euclidean 3) (ofKnot K) ε (Link.ofLink (T δ)) := by
  obtain ⟨F, hF, hpos, hT⟩ := h
  refine ⟨_, _, isResolvingFamily_closedFamily hF
    (fun u l hl => (isPositiveFrame_euclidean_iff_tripleProduct _ _ _ _).2 (hpos u l hl))
    (fun _ _ => rfl) (fun l => if δ l then 1 else -1) ε hε, ?_, Link.Equivalent.refl _⟩
  funext x
  rcases x with p | p
  · exact p.1.elim0
  · refine (hT δ p.1 p.2).trans ?_
    have h1 : (fun l => if δ l then (1 : ℝ) else -1) =
        (1 : ℝ) • fun l => (((if δ l then 1 else -1 : ℤˣ) : ℤ) : ℝ) := by
      funext l
      cases h : δ l <;> simp [h]
    rw [h1]
    rfl

/-! ### Two circles that meet in a point -/

/-- The unit circle of the plane `z = 0` and the unit circle of the plane `y = 0` about the point
`(2, 0, 0)`, which meet in the point `(1, 0, 0)`. -/
noncomputable def circles : SingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))
    (fun e : Fin 0 × Bool => e.1.elim0) 2 :=
  ofKnot Vassiliev.crossingCircles

/-- Moving the second circle away from the first one opens their common point to a positive
crossing, moving it into the first one to a negative crossing. -/
theorem isResolution_circles (b : Bool) :
    IsResolution (Manifold.Orientation.euclidean 3) circles (fun _ => if b then 1 else -1)
      (Link.ofLink (Vassiliev.crossingResolution fun _ => b)) := by
  refine ⟨_, _, isResolvingFamily_closedFamily Vassiliev.isUnfolding_crossingFamily
    (fun u l hl => (isPositiveFrame_euclidean_iff_tripleProduct _ _ _ _).2
      (tripleProduct_crossingFamilyPi_pos u l hl)) (fun _ _ => rfl) (fun _ => if b then 1 else -1) _
    fun _ _ _ => rfl, ?_, Link.Equivalent.refl _⟩
  funext x
  rcases x with p | p
  · exact p.1.elim0
  · cases b <;> simp [closedFamily, Vassiliev.crossingFamilyPi, Vassiliev.crossingResolution_apply]

/-- The Hopf link is a resolution of the two circles that meet in a point, but not the positive
one: there the circles are not linked. -/
theorem not_isResolution_circles :
    ¬ IsResolution (Manifold.Orientation.euclidean 3) circles (fun _ => 1)
      (Link.ofLink (Vassiliev.crossingResolution fun _ => false)) := fun h => by
  have h1 := ((isResolution_circles true).equivalent h).isotopic_toLink.linkingNumber_eq 0 1
  have h2 := linkingNumber_crossingResolution_sub
  simp only [Link.toLink_ofLink] at h1
  omega

end Published2.FiniteTypeSanity
