/-
Moves of cubes by contracting displacements.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Isotopy
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.CubeMoves

/-!
# Moves of cubes by contracting displacements

A piecewise-affine displacement which contracts and vanishes outside a cube moves the cube by an
isotopy.  Displacements are cut off coordinate by coordinate under a tent, so that translations and
affine maps near a point become such moves.

## Main definitions and results

* `Canon.MarkedSphere.clamp`, `Canon.MarkedSphere.tent`: cutting off.
* `Canon.MarkedSphere.isotopicToId_add`: a contracting displacement is isotopic to the identity.
* `Canon.MarkedSphere.isotopicToId_add_pair`: two small displacements differ by an isotopy.
-/

noncomputable section

open Set Topology Metric
open scoped NNReal

namespace Canon.MarkedSphere

variable {d : ℕ}

/-- Every coordinate cut off at `m` in absolute value. -/
def clamp (m : ℝ) (v : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ max (-m) (min m (v i))

/-- The tent of height `M` and slope `κ` over `p`, zero outside. -/
def tent (κ M : ℝ) (p x : Fin d → ℝ) : ℝ :=
  max 0 (M - κ * ‖x - p‖)

/-- A short vector is not cut. -/
theorem clamp_eq_self {m : ℝ} {v : Fin d → ℝ} (h : ‖v‖ ≤ m) : clamp m v = v := by
  funext i
  have := abs_le.1 ((norm_le_pi_norm v i).trans h)
  simp [clamp, this.1, this.2]

/-- Cut off at zero. -/
theorem clamp_zero (v : Fin d → ℝ) : clamp 0 v = 0 := by
  funext i
  simp [clamp]

/-- The zero vector stays. -/
theorem clamp_zero_right {m : ℝ} (hm : 0 ≤ m) : clamp m (0 : Fin d → ℝ) = 0 :=
  clamp_eq_self (by simpa using hm)

/-- Cutting off does not increase distances. -/
theorem norm_clamp_sub_le (m m' : ℝ) (v v' : Fin d → ℝ) :
    ‖clamp m v - clamp m' v'‖ ≤ max |m - m'| ‖v - v'‖ := by
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).2 fun i ↦ ?_
  rw [Real.norm_eq_abs, Pi.sub_apply]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [neg_sub_neg, abs_sub_comm]
    exact le_max_left _ _
  · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (le_max_left _ _) ?_)
    exact ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm (v - v') i)).trans (le_max_right _ _)

/-- The tent is not negative. -/
theorem tent_nonneg (κ M : ℝ) (p x : Fin d → ℝ) : 0 ≤ tent κ M p x :=
  le_max_left _ _

/-- The height at the middle. -/
theorem tent_self {κ M : ℝ} (hM : 0 ≤ M) (p : Fin d → ℝ) : tent κ M p p = M := by
  simp [tent, hM]

/-- Away from the middle the tent is zero. -/
theorem tent_eq_zero {κ M : ℝ} {p x : Fin d → ℝ} (h : M ≤ κ * ‖x - p‖) : tent κ M p x = 0 :=
  max_eq_left (by linarith)

/-- Near the middle the tent is high. -/
theorem le_tent (κ M : ℝ) (p x : Fin d → ℝ) : M - κ * ‖x - p‖ ≤ tent κ M p x :=
  le_max_right _ _

/-- The tent changes at most with its slope. -/
theorem abs_tent_sub_le {κ : ℝ} (hκ : 0 ≤ κ) (M : ℝ) (p x y : Fin d → ℝ) :
    |tent κ M p x - tent κ M p y| ≤ κ * ‖x - y‖ := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans
    (max_le (by rw [sub_self, abs_zero]; positivity) ?_)
  rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_of_nonneg hκ]
  refine mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans ?_) hκ
  rw [sub_sub_sub_cancel_right, norm_sub_rev]

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}

/-- A sum of piecewise-affine maps. -/
theorem affineOn_add {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f g : E → G}
    (hf : IsPiecewiseAffineOn f s) (hg : IsPiecewiseAffineOn g s) :
    IsPiecewiseAffineOn (fun x ↦ f x + g x) s :=
  (Ends.isPiecewiseAffineOn_affine_comp
    ((ContinuousLinearMap.fst ℝ G G + ContinuousLinearMap.snd ℝ G G).toContinuousAffineMap)
    (hf.prodMk hg)).congr fun x _ ↦ by simp

/-- A coordinate of a piecewise-affine map. -/
theorem affineOn_apply {f : E → Fin d → ℝ} (hf : IsPiecewiseAffineOn f s) (i : Fin d) :
    IsPiecewiseAffineOn (fun x ↦ f x i) s :=
  (Ends.isPiecewiseAffineOn_affine_comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).toContinuousAffineMap
    hf).congr fun x _ ↦ by simp

/-- A real multiple of a piecewise-affine map. -/
theorem affineOn_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} (c : ℝ) (hf : IsPiecewiseAffineOn f s) :
    IsPiecewiseAffineOn (fun x ↦ c • f x) s :=
  (Ends.isPiecewiseAffineOn_affine_comp
    (c • ContinuousLinearMap.id ℝ G).toContinuousAffineMap hf).congr fun x _ ↦ by simp

/-- A difference of piecewise-affine maps. -/
theorem affineOn_sub {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f g : E → G}
    (hf : IsPiecewiseAffineOn f s) (hg : IsPiecewiseAffineOn g s) :
    IsPiecewiseAffineOn (fun x ↦ f x - g x) s :=
  (affineOn_add hf (affineOn_smul (-1) hg)).congr fun x _ ↦ by simp [sub_eq_add_neg]

/-- Cutting off piecewise-affinely. -/
theorem affineOn_clamp {m : E → ℝ} {v : E → Fin d → ℝ}
    (hm : IsPiecewiseAffineOn m s) (hv : IsPiecewiseAffineOn v s) :
    IsPiecewiseAffineOn (fun x ↦ clamp (m x) (v x)) s :=
  isPiecewiseAffineOn_pi fun i ↦ ((affineOn_smul (-1) hm).congr fun x _ ↦ by simp).max
    (hm.min (affineOn_apply hv i))

/-- The norm of a piecewise-affine map. -/
theorem affineOn_norm {f : E → Fin d → ℝ} (hf : IsPiecewiseAffineOn f s) :
    IsPiecewiseAffineOn (fun x ↦ ‖f x‖) s :=
  (Ends.isPiecewiseAffineOn_norm univ).comp hf (mapsTo_univ _ _)

/-- A tent over a moving middle. -/
theorem affineOn_tent (κ M : ℝ) {p x : E → Fin d → ℝ}
    (hp : IsPiecewiseAffineOn p s) (hx : IsPiecewiseAffineOn x s) :
    IsPiecewiseAffineOn (fun z ↦ tent κ M (p z) (x z)) s :=
  (Ends.isPiecewiseAffineOn_const 0 s).max
    ((affineOn_sub (Ends.isPiecewiseAffineOn_const M s)
      (affineOn_smul κ (affineOn_norm (affineOn_sub hx hp)))).congr
      fun z _ ↦ by simp)

end Affine

/-- A cube is a finite union of compact convex sets. -/
theorem isConvexUnion_closedBall (R : ℝ) : IsConvexUnion (closedBall (0 : Fin d → ℝ) R) :=
  .of_convex (convex_closedBall _ _) (isCompact_closedBall _ _)

/-- A contracting displacement which vanishes outside a cube is a bijection of the cube. -/
theorem bijOn_add {ψ : (Fin d → ℝ) → Fin d → ℝ} {k : ℝ≥0} (hk : k < 1) (hlip : LipschitzWith k ψ)
    {R : ℝ} (h0 : ∀ x, R ≤ ‖x‖ → ψ x = 0) :
    BijOn (fun x ↦ x + ψ x) (closedBall 0 R) (closedBall 0 R) := by
  have hinj : ∀ x y, x + ψ x = y + ψ y → x = y := fun x y he ↦ by
    by_contra hne
    have h1 := hlip.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm,
      show ψ x - ψ y = -(x - y) by rw [eq_sub_of_add_eq' he]; abel, norm_neg] at h1
    exact absurd h1 (not_le.2 (mul_lt_of_lt_one_left (norm_pos_iff.2 (sub_ne_zero.2 hne))
      (by exact_mod_cast hk)))
  refine ⟨fun x hx ↦ ?_, fun x _ y _ ↦ hinj x y, fun y hy ↦ ?_⟩
  · simp only [mem_closedBall_zero_iff] at hx ⊢
    by_contra! hlt
    have := hinj (x + ψ x) x (by rw [h0 _ hlt.le, add_zero])
    rw [this] at hlt
    linarith
  · have hc : ContractingWith k fun x ↦ y - ψ x :=
      ⟨hk, LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [dist_sub_left]; exact hlip.dist_le_mul a b⟩
    set x := ContractingWith.fixedPoint _ hc
    have hx : y - ψ x = x := hc.fixedPoint_isFixedPt
    refine ⟨x, ?_, show x + ψ x = y by rw [← eq_sub_iff_add_eq]; exact hx.symm⟩
    simp only [mem_closedBall_zero_iff] at hy ⊢
    by_contra! hlt
    rw [h0 x hlt.le, sub_zero] at hx
    rw [← hx] at hlt
    linarith

/-- A bound on differences gives the Lipschitz property. -/
theorem lipschitzWith_of_norm {ψ : (Fin d → ℝ) → Fin d → ℝ} {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ x y, ‖ψ x - ψ y‖ ≤ k * ‖x - y‖) : LipschitzWith k.toNNReal ψ :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hk]
    exact h x y

/-- Contracting displacements which vanish outside a cube make a family on it. -/
theorem isFamily_add {ψ : (Fin d → ℝ) × ℝ → Fin d → ℝ} {k R : ℝ} (hk₀ : 0 ≤ k) (hk : k < 1)
    (hpl : IsPiecewiseAffineOn ψ (closedBall 0 R ×ˢ Icc 0 1))
    (hlip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, ‖ψ (x, t) - ψ (y, t)‖ ≤ k * ‖x - y‖)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, R ≤ ‖x‖ → ψ (x, t) = 0) :
    IsFamily (closedBall 0 R) fun z ↦ z.1 + ψ z :=
  .of_levels (affineOn_add (isPiecewiseAffineOn_continuousAffineMap
    (ContinuousLinearMap.fst ℝ (Fin d → ℝ) ℝ).toContinuousAffineMap _) hpl)
    fun t ht ↦ bijOn_add (Real.toNNReal_lt_one.2 hk) (lipschitzWith_of_norm hk₀ (hlip t ht))
      (h0 t ht)

/-- A contracting displacement is a piecewise-affine bijection of the cube. -/
theorem isPiecewiseAffineBijOn_displacement {ψ : (Fin d → ℝ) → Fin d → ℝ} {k R : ℝ} (hk₀ : 0 ≤ k)
    (hk : k < 1) (hpl : IsPiecewiseAffineOn ψ (closedBall 0 R))
    (hlip : ∀ x y, ‖ψ x - ψ y‖ ≤ k * ‖x - y‖) (h0 : ∀ x, R ≤ ‖x‖ → ψ x = 0) :
    IsPiecewiseAffineBijOn (fun x ↦ x + ψ x) (closedBall 0 R) (closedBall 0 R) :=
  ⟨affineOn_add (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ _) _) hpl,
    bijOn_add (Real.toNNReal_lt_one.2 hk) (lipschitzWith_of_norm hk₀ hlip) h0⟩

/-- **Two small displacements differ by an isotopy.**  If `b` and `e` are displacements of slope
at most a quarter, equal on `A`, then `e` undone by `b` is isotopic to the identity fixing `A` and
the outside. -/
theorem isotopicToId_add_pair {ψb ψe : (Fin d → ℝ) → Fin d → ℝ} {R : ℝ} {A : Set (Fin d → ℝ)}
    (hb : IsPiecewiseAffineOn ψb (closedBall 0 R)) (he : IsPiecewiseAffineOn ψe (closedBall 0 R))
    (hblip : ∀ x y, ‖ψb x - ψb y‖ ≤ 1 / 4 * ‖x - y‖)
    (helip : ∀ x y, ‖ψe x - ψe y‖ ≤ 1 / 4 * ‖x - y‖)
    (hb0 : ∀ x, R ≤ ‖x‖ → ψb x = 0) (he0 : ∀ x, R ≤ ‖x‖ → ψe x = 0)
    (hA : ∀ a ∈ A, ψb a = ψe a) {b' : (Fin d → ℝ) → Fin d → ℝ}
    (hb' : IsPiecewiseAffineBijOn b' (closedBall 0 R) (closedBall 0 R))
    (hinv : ∀ x ∈ closedBall (0 : Fin d → ℝ) R, b' (x + ψb x) = x) :
    IsotopicToId (closedBall 0 R) (A ∪ {x | R ≤ ‖x‖}) fun x ↦ b' (x + ψe x) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin d → ℝ) R).exists_bound_of_continuousOn
    (affineOn_sub he hb).1
  set C₁ := max C 0
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  set ψ : (Fin d → ℝ) × ℝ → Fin d → ℝ := fun z ↦ ψb z.1 + clamp (C₁ * z.2) (ψe z.1 - ψb z.1)
  have hfst : IsPiecewiseAffineOn (fun z : (Fin d → ℝ) × ℝ ↦ z.1)
      (closedBall (0 : Fin d → ℝ) R ×ˢ Icc (0 : ℝ) 1) :=
    isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ (Fin d → ℝ) ℝ).toContinuousAffineMap _
  have hsnd : IsPiecewiseAffineOn (fun z : (Fin d → ℝ) × ℝ ↦ z.2)
      (closedBall (0 : Fin d → ℝ) R ×ˢ Icc (0 : ℝ) 1) :=
    isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.snd ℝ (Fin d → ℝ) ℝ).toContinuousAffineMap _
  have hH : IsFamily (closedBall 0 R) fun z ↦ z.1 + ψ z := by
    refine isFamily_add (k := 3 / 4) (by norm_num) (by norm_num) ?_ (fun t _ x y ↦ ?_)
      fun t ht x hx ↦ ?_
    · exact affineOn_add (hb.comp hfst fun z hz ↦ hz.1) (affineOn_clamp
        ((affineOn_smul C₁ hsnd).congr fun z _ ↦ by simp)
        (affineOn_sub (he.comp hfst fun z hz ↦ hz.1) (hb.comp hfst fun z hz ↦ hz.1)))
    · refine le_trans (le_of_eq (congrArg _ (add_sub_add_comm ..))) ((norm_add_le _ _).trans ?_)
      refine (add_le_add (hblip x y) ((norm_clamp_sub_le _ _ _ _).trans
        (max_le (b := ‖ψe x - ψb x - (ψe y - ψb y)‖) (c := 1 / 2 * ‖x - y‖) ?_ ?_))).trans ?_
      · simp
      · rw [sub_sub_sub_comm]
        exact (norm_sub_le _ _).trans ((add_le_add (helip x y) (hblip x y)).trans (by linarith))
      · linarith
    · simp only [ψ, hb0 x hx, he0 x hx, sub_zero, zero_add]
      exact clamp_zero_right (mul_nonneg hC₁ ht.1)
  refine (hH.isotopicToId (A := A ∪ {x | R ≤ ‖x‖}) hb' (fun x hx ↦ ?_) fun a ha t ht ↦ ?_).congr
    fun x hx ↦ ?_
  · simp only [ψ, mul_zero, clamp_zero, add_zero]
    exact hinv x hx
  · have hab : ψe a - ψb a = 0 := by
      rcases ha.1 with h | h
      · rw [hA a h, sub_self]
      · rw [he0 a h, hb0 a h, sub_self]
    simp only [ψ, hab]
    rw [clamp_zero_right (mul_nonneg hC₁ ht.1), mul_zero, clamp_zero]
  · simp only [ψ, mul_one]
    rw [clamp_eq_self ((hC x hx).trans (le_max_left C 0)), add_sub_cancel]

/-- **A contracting displacement is isotopic to the identity**, fixing the points which it fixes
and the outside. -/
theorem isotopicToId_add {ψ : (Fin d → ℝ) → Fin d → ℝ} {R : ℝ} {A : Set (Fin d → ℝ)}
    (hψ : IsPiecewiseAffineOn ψ (closedBall 0 R))
    (hlip : ∀ x y, ‖ψ x - ψ y‖ ≤ 1 / 4 * ‖x - y‖) (h0 : ∀ x, R ≤ ‖x‖ → ψ x = 0)
    (hA : ∀ a ∈ A, ψ a = 0) :
    IsotopicToId (closedBall 0 R) (A ∪ {x | R ≤ ‖x‖}) fun x ↦ x + ψ x :=
  isotopicToId_add_pair (ψb := fun _ ↦ 0) (b' := id) (Ends.isPiecewiseAffineOn_const 0 _) hψ
    (fun x y ↦ by simp only [sub_self, norm_zero]; positivity) hlip (fun _ _ ↦ rfl) h0
    (fun a ha ↦ (hA a ha).symm) (.of_affine (ContinuousAffineMap.id ℝ _) (bijOn_id _))
    fun x _ ↦ add_zero x

end Canon.MarkedSphere
