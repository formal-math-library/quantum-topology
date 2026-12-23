import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.TwistLoops

/-!
# Twists on the tuples of loops of the standard surface

The twists along the holes, along the circles of the upper sheet about the first holes and along
the circles of the lower sheet about the last ones act on the loops as the corresponding twists of
tuples. So every sequence of twists of tuples is realised by a diffeomorphism that preserves
orientation.
-/

noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff
open Path.Homotopic.Quotient (mk)
open Canon.CharacterVariety.HandlebodyDensity

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g i j : ℕ}

variable (g) in
/-- The reflection in the horizontal plane. -/
def mirror (p : Surface g) : Surface g :=
  ⟨!₂[incl p 0, incl p 1, -incl p 2], by
    show rounded g _ = 0
    rw [rounded, profile_congr (q' := incl p) (by simp) (by simp), ← sq_height p]
    simp⟩

/-- The coordinates of a reflected point. -/
theorem incl_mirror (p : Surface g) :
    incl (mirror g p) = !₂[incl p 0, incl p 1, -incl p 2] := rfl

/-- Reflecting twice does nothing. -/
@[simp] theorem mirror_mirror (p : Surface g) : mirror g (mirror g p) = p :=
  isEmbedding_incl.injective (by
    rw [incl_mirror, incl_mirror]
    ext k
    fin_cases k <;> simp)

variable (g) in
/-- The reflection as a diffeomorphism. -/
def mirrorDiffeo : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g :=
  have h : ContMDiff (𝓡 2) (𝓡 2) ∞ (mirror g) := by
    have hF : ContDiff ℝ ∞ fun q : Space => (!₂[q 0, q 1, -q 2] : Space) :=
      contDiff_piLp' 2 fun k => by
        fin_cases k <;>
          simp <;> first
            | exact (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).contDiff
            | exact (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).contDiff
            | exact (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).contDiff.neg
    exact contMDiff_of_incl ((hF.contMDiff.comp contMDiff_incl).congr fun p => incl_mirror p)
  { toFun := mirror g
    invFun := mirror g
    left_inv := mirror_mirror
    right_inv := mirror_mirror
    contMDiff_toFun := h
    contMDiff_invFun := h }

/-- The reflection fixes the base point. -/
@[simp] theorem mirror_base : mirror g (base g) = base g :=
  isEmbedding_incl.injective (by rw [incl_mirror]; ext k; fin_cases k <;> simp)

/-- The reflection exchanges upper and lower quarters. -/
theorem mirror_mem {q : Bool × Bool} {p : Surface g} (h : p ∈ quarter g q) :
    mirror g p ∈ quarter g (q.1, !q.2) := by
  obtain ⟨s, τ⟩ := q
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [incl_mirror]; simpa using h1
  · rw [incl_mirror]; cases τ <;> simpa [sign] using h2

/-- The reflection fixes the right ends. -/
theorem mirror_rightEnd (k : ℕ) : mirror g (rightEnd g k) = rightEnd g k := by
  have hz : incl (rightEnd g k) 2 = 0 := by
    have h1 := (rightEnd_mem (g := g) k (true, false)).2
    have h2 := (rightEnd_mem (g := g) k (true, true)).2
    simp [sign] at h1 h2
    linarith
  refine isEmbedding_incl.injective ?_
  rw [incl_mirror]
  ext l
  fin_cases l <;> simp [hz]

/-- The map of fundamental groups of the reflection. -/
theorem mapOfEq_mirror_crossing (q q' : Bool × Bool) (k : ℕ) :
    FundamentalGroup.mapOfEq ⟨mirror g, (mirrorDiffeo g).continuous⟩ mirror_base
      (crossing g q q' k) = crossing g (q.1, !q.2) (q'.1, !q'.2) k := by
  have hray : ∀ q : Bool × Bool,
      mk (((joinedIn_base (rightEnd_mem (g := g) k q)).somePath.map
        (mirrorDiffeo g).continuous).cast mirror_base.symm (mirror_rightEnd k).symm) =
        ray (rightEnd_mem k (q.1, !q.2)) := fun q =>
    mk_eq_ray _ (range_subset_iff.2 fun t =>
      mirror_mem ((joinedIn_base (rightEnd_mem k q)).somePath_mem t))
  set γ := (joinedIn_base (rightEnd_mem (g := g) k q)).somePath
  set γ' := (joinedIn_base (rightEnd_mem (g := g) k q')).somePath
  have hc : crossing g q q' k = FundamentalGroup.fromPath (mk (γ'.trans γ.symm)) := by
    rw [crossing, switch, ray, ray, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_trans]
  conv_lhs => rw [hc]
  rw [FundamentalGroup.mapOfEq_apply]
  have hp : (((γ'.trans γ.symm).map (mirrorDiffeo g).continuous).cast mirror_base.symm
      mirror_base.symm) =
      ((γ'.map (mirrorDiffeo g).continuous).cast mirror_base.symm (mirror_rightEnd k).symm).trans
      ((γ.map (mirrorDiffeo g).continuous).cast mirror_base.symm
        (mirror_rightEnd k).symm).symm :=
    Path.ext (funext fun t => by
      show mirror g ((γ'.trans γ.symm) t) = _
      simp only [Path.trans_apply]
      split_ifs <;> rfl)
  refine (congrArg mk hp).trans ?_
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, hray q, hray q']
  rfl

/-- A diffeomorphism fixing the base point acts on the fundamental group. -/
def loopAction (φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g) (h : φ (base g) = base g) :
    FundamentalGroup (Surface g) (base g) →* FundamentalGroup (Surface g) (base g) :=
  FundamentalGroup.mapOfEq ⟨φ, φ.continuous⟩ h

/-- The action of a composite. -/
theorem loopAction_trans (φ ψ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g) (hφ : φ (base g) = base g)
    (hψ : ψ (base g) = base g) (γ : FundamentalGroup (Surface g) (base g)) :
    loopAction (φ.trans ψ) (by simp [hφ, hψ]) γ = loopAction ψ hψ (loopAction φ hφ γ) := by
  simp only [loopAction, FundamentalGroup.mapOfEq_apply]
  induction γ using Path.Homotopic.Quotient.ind with | mk γ => ?_
  rfl

/-- The two turn loops of an annulus on the upper sheet. -/
theorem turnLoop_eq (s : Bool) :
    turnLoop g i j s =
      (crossing g (true, true) (s, true) i)⁻¹ *
        (crossing g (true, true) (false, true) j *
          (crossing g (true, true) (false, true) i)⁻¹) * crossing g (true, true) (s, true) i := by
  have e : crossing g (false, true) (s, true) i =
      (crossing g (true, true) (false, true) i)⁻¹ * crossing g (true, true) (s, true) i := by
    rw [eq_inv_mul_iff_mul_eq, crossing_mul]
  have e' : crossing g (s, true) (true, true) i = (crossing g (true, true) (s, true) i)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, crossing_mul]
    exact switch_self _
  simp only [turnLoop, e, e', mul_assoc]

/-- The twists on the loops of the upper sheet and across the holes. -/
theorem mapOfEq_twist_loops (h : i < j) (hj : j ≤ g) (n : ℤ) (k : ℕ) :
    (FundamentalGroup.mapOfEq ⟨twist g h hj n, (twist g h hj n).continuous⟩ (twist_base h hj n)
        (crossing g (true, true) (false, true) k) =
      if i ≤ k ∧ k < j then
        (crossing g (true, true) (false, true) i *
            (crossing g (true, true) (false, true) j)⁻¹) ^ (-n) *
          crossing g (true, true) (false, true) k *
          (crossing g (true, true) (false, true) i)⁻¹ *
          (crossing g (true, true) (false, true) i *
            (crossing g (true, true) (false, true) j)⁻¹) ^ n *
          crossing g (true, true) (false, true) i
      else crossing g (true, true) (false, true) k) ∧
    FundamentalGroup.mapOfEq ⟨twist g h hj n, (twist g h hj n).continuous⟩ (twist_base h hj n)
        (crossing g (true, true) (true, false) k) =
      (if i ≤ k ∧ k < j then
        (crossing g (true, true) (false, true) i *
          (crossing g (true, true) (false, true) j)⁻¹) ^ (-n) else 1) *
        crossing g (true, true) (true, false) k := by
  have h1 : crossing g (true, true) (true, true) i = 1 := switch_self _
  have hT : turnLoop g i j true = (crossing g (true, true) (false, true) i *
      (crossing g (true, true) (false, true) j)⁻¹)⁻¹ := by
    rw [turnLoop_eq, h1]; group
  constructor <;> rw [mapOfEq_twist_crossing]
  · simp only [shift, true_and]
    split_ifs with hk
    · have hF : turnLoop g i j false = (crossing g (true, true) (false, true) i)⁻¹ *
          (crossing g (true, true) (false, true) i *
            (crossing g (true, true) (false, true) j)⁻¹)⁻¹ *
          ((crossing g (true, true) (false, true) i)⁻¹)⁻¹ := by
        rw [turnLoop_eq]; group
      rw [hT, hF, inv_zpow', conj_zpow, inv_zpow']
      group
    · rw [inv_one, one_mul, mul_one]
  · simp only [shift, true_and, Bool.false_eq_true, false_and, if_false, mul_one]
    split_ifs with hk
    · rw [hT, inv_zpow', neg_neg, zpow_neg]
    · rw [inv_one, one_mul]

/-- The identity acts trivially. -/
theorem loopAction_refl (γ : FundamentalGroup (Surface g) (base g)) :
    loopAction (Diffeomorph.refl (𝓡 2) (Surface g) ∞) rfl γ = γ := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ => ?_
  exact (FundamentalGroup.mapOfEq_apply _ _ _).trans (congrArg mk (Path.ext rfl))

/-- A twist of tuples is realised by a diffeomorphism that is the identity near the base
point. -/
theorem exists_diffeomorph_twist {τ : Twist} (hτ : τ.Valid g) :
    ∃ (φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g) (hb : φ (base g) = base g),
      ⇑φ =ᶠ[𝓝 (base g)] id ∧ ∀ k < g, loopAction φ hb ((loops g).x k) = (τ.self g (loops g)).x k ∧
        loopAction φ hb ((loops g).s k) = (τ.self g (loops g)).s k := by
  cases τ with
  | handle i =>
    have hi : i < g := hτ
    refine ⟨twist g i.lt_succ_self hi 1, twist_base _ _ _, twist_eventuallyEq_id _ _ _,
      fun k _ => ?_⟩
    obtain ⟨hA, hF⟩ := mapOfEq_twist_loops i.lt_succ_self hi 1 k
    obtain ⟨hA', -⟩ := mapOfEq_twist_loops i.lt_succ_self hi 1 (k + 1)
    simp only [loopAction, loops, upperLoop, arcLoop, Twist.self, Twist.act, Twist.center,
      map_mul, map_inv, hA, hA', hF]
    constructor
    · rcases lt_trichotomy k i with hk | rfl | hk
      · rcases eq_or_ne (k + 1) i with rfl | hk'
        · simp only [show ¬(k + 1 ≤ k ∧ k < k + 1 + 1) by omega, if_false,
            show k + 1 ≤ k + 1 ∧ k + 1 < k + 1 + 1 by omega, and_self, if_true]
          group
        · simp only [show ¬(i ≤ k ∧ k < i + 1) by omega, if_false,
            show ¬(i ≤ k + 1 ∧ k + 1 < i + 1) by omega]
      · simp only [show k ≤ k ∧ k < k + 1 by omega, and_self, if_true,
          show ¬(k ≤ k + 1 ∧ k + 1 < k + 1) by omega, if_false]
        group
      · simp only [show ¬(i ≤ k ∧ k < i + 1) by omega, if_false,
          show ¬(i ≤ k + 1 ∧ k + 1 < i + 1) by omega]
    · rcases eq_or_ne k i with rfl | hk
      · simp only [show k ≤ k ∧ k < k + 1 by omega, and_self, if_true]
        group
      · simp only [show ¬(i ≤ k ∧ k < i + 1) by omega, hk, if_false]
        group
  | inner j =>
    have hjg : j ≤ g := hτ
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · refine ⟨Diffeomorph.refl (𝓡 2) (Surface g) ∞, rfl, .rfl, fun k _ => ?_⟩
      simp only [loopAction_refl, Twist.self, Twist.act, Twist.center, Nat.not_lt_zero, if_false,
        and_self]
    refine ⟨twist g hj0 hjg (-1), twist_base _ _ _, twist_eventuallyEq_id _ _ _, fun k _ => ?_⟩
    obtain ⟨hA, hF⟩ := mapOfEq_twist_loops hj0 hjg (-1) k
    obtain ⟨hA', -⟩ := mapOfEq_twist_loops hj0 hjg (-1) (k + 1)
    simp only [Twist.self, Twist.act, Twist.center, prefixProd_upperLoop]
    simp only [loopAction, loops, upperLoop, arcLoop, map_mul, map_inv, hA, hA', hF,
      crossing_zero, Nat.zero_le, true_and]
    constructor
    · rcases lt_trichotomy (k + 1) j with hk | rfl | hk
      · simp only [show k < j by omega, hk, if_true]
        group
      · simp only [k.lt_succ_self, if_true, lt_irrefl, if_false]
        group
      · simp only [show ¬k < j by omega, show ¬k + 1 < j by omega, if_false]
    · split_ifs with hk
      · group
      · group
  | outer j =>
    have hjg : j ≤ g := hτ
    rcases eq_or_lt_of_le hjg with rfl | hj
    · refine ⟨Diffeomorph.refl (𝓡 2) (Surface j) ∞, rfl, .rfl, fun k hk => ?_⟩
      simp only [loopAction_refl, Twist.self, Twist.act, Twist.center, Nat.not_le.2 hk, if_false,
        and_self]
    let M := mirrorDiffeo g
    let T := twist g hj le_rfl (-1)
    have hM : M (base g) = base g := mirror_base
    have hT : T (base g) = base g := twist_base _ _ _
    refine ⟨(M.trans T).trans M, by simp [hM, hT], ?_, fun k hk => ?_⟩
    · have hTe := twist_eventuallyEq_id (g := g) hj le_rfl (-1)
      have ht : Tendsto M (𝓝 (base g)) (𝓝 (base g)) := by
        simpa only [hM] using M.continuous.tendsto (base g)
      filter_upwards [ht.eventually hTe] with p hp
      show M (T (M p)) = p
      rw [hp]
      exact mirror_mirror p
    have hact : ∀ γ, loopAction ((M.trans T).trans M) (by simp [hM, hT]) γ =
        loopAction M hM (loopAction T hT (loopAction M hM γ)) := fun γ => by
      rw [loopAction_trans (M.trans T) M (by simp [hM, hT]) hM, loopAction_trans M T hM hT]
    have hMc : ∀ q q' k, loopAction M hM (crossing g q q' k) =
        crossing g (q.1, !q.2) (q'.1, !q'.2) k := fun q q' k => mapOfEq_mirror_crossing q q' k
    have hTc : ∀ k, loopAction T hT (crossing g (true, false) (false, false) k) =
        crossing g (true, false) (false, false) k := fun k => by
      rw [loopAction, mapOfEq_twist_crossing]
      simp only [shift, Bool.false_eq_true, false_and, if_false, inv_one, one_mul, mul_one]
    have hinv : crossing g (true, false) (true, true) k =
        (crossing g (true, true) (true, false) k)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, crossing_mul]; exact switch_self _
    constructor
    · simp only [hact, loops, upperLoop, Twist.self, Twist.act, map_mul, map_inv, hMc,
        Bool.not_true, hTc, Bool.not_false]
    · have hF : loopAction T hT (crossing g (true, true) (true, false) k) =
          (if j ≤ k ∧ k < g then (crossing g (true, true) (false, true) j *
            (crossing g (true, true) (false, true) g)⁻¹) ^ (-(-1) : ℤ) else 1) *
          crossing g (true, true) (true, false) k := (mapOfEq_twist_loops hj le_rfl (-1) k).2
      simp only [Twist.self, Twist.act, Twist.center, suffixProd,
        prefixProd_lowerLoop hjg, prefixProd_lowerLoop le_rfl]
      simp only [loops, arcLoop]
      rw [map_inv, hact, hMc]
      simp only [Bool.not_true, Bool.not_false]
      rw [hinv, map_inv, map_inv, hF, map_mul]
      by_cases h : j ≤ k
      · rw [if_pos ⟨h, hk⟩, if_pos h, map_zpow, map_mul, map_inv, hMc, hMc, hMc]
        simp only [Bool.not_true, Bool.not_false, hinv]
        group
      · rw [if_neg fun e => h e.1, if_neg h, map_one, hMc]
        simp only [Bool.not_true, Bool.not_false, hinv, one_mul, inv_inv]

/-- Every sequence of twists of tuples is realised by a diffeomorphism that is the identity near
the base point. -/
theorem exists_diffeomorph_seq {L : List Twist} (hL : ∀ τ ∈ L, τ.Valid g) :
    ∃ (φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g) (hb : φ (base g) = base g),
      ⇑φ =ᶠ[𝓝 (base g)] id ∧
        (∀ k < g, loopAction φ hb ((loops g).x k) = (Twist.seq g L (loops g)).x k) ∧
        ∀ k < g, loopAction φ hb ((loops g).s k) = (Twist.seq g L (loops g)).s k := by
  induction L with
  | nil =>
    exact ⟨Diffeomorph.refl (𝓡 2) (Surface g) ∞, rfl, .rfl, fun k _ => loopAction_refl _,
      fun k _ => loopAction_refl _⟩
  | cons τ L ih =>
    obtain ⟨φ, hφ, hφe, hx, hs⟩ := ih fun t ht => hL t (List.mem_cons_of_mem _ ht)
    obtain ⟨T, hT, hTe, hk⟩ := exists_diffeomorph_twist (hL τ List.mem_cons_self)
    refine ⟨T.trans φ, by simp [hT, hφ], ?_, fun k hkg => ?_, fun k hkg => ?_⟩
    · filter_upwards [hTe, hφe] with p h1 h2
      show φ (T p) = p
      rw [h1]; exact h2
    all_goals
      rw [loopAction_trans T φ hT hφ]
      have hc := Twist.self_congr (hL τ List.mem_cons_self)
        (P := (loops g).map (loopAction φ hφ)) (P' := Twist.seq g L (loops g)) hx hs
      rw [Twist.self_map] at hc
    · rw [(hk k hkg).1]; exact hc.1 k hkg
    · rw [(hk k hkg).2]; exact hc.2 k hkg

/-- The realising diffeomorphisms preserve every orientation. -/
theorem exists_isOrientationPreserving_seq (o : ManifoldOrientation (𝓡 2) (Surface g))
    {L : List Twist} (hL : ∀ τ ∈ L, τ.Valid g) :
    ∃ (φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g) (hb : φ (base g) = base g),
      IsOrientationPreserving o o φ ∧
        (∀ k < g, loopAction φ hb ((loops g).x k) = (Twist.seq g L (loops g)).x k) ∧
        ∀ k < g, loopAction φ hb ((loops g).s k) = (Twist.seq g L (loops g)).s k :=
  let ⟨φ, hb, he, hx, hs⟩ := exists_diffeomorph_seq hL
  ⟨φ, hb, isOrientationPreserving_of_eventuallyEq_id o φ he, hx, hs⟩

end Canon.StandardSurface

end
