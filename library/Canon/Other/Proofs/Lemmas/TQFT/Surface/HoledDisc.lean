import Canon.Other.Proofs.Lemmas.Manifold.Pants.Domain
import Canon.Other.Proofs.Lemmas.Manifold.Plane.Orientation

/-!
# Discs with round holes

Finitely many points of the plane with a small radius about each, inside a big disc about the
origin, cut out a compact planar domain with round boundary circles. It is a planar domain over
every one-manifold that is identified with one circle for each of these boundary circles.
-/

open scoped Manifold Topology ContDiff
open Function Set Complex

noncomputable section

namespace Canon.Manifold

/-! ### Polar collars -/

/-- The collar `(u, t) ↦ a + exp (c + σ φ t) u` of the circle of radius `exp c` about `a`, `φ`
the collar profile. It runs outwards for `σ = 1` and inwards for `σ = -1`. -/
def polarCollar (a : ℂ) (c σ : ℝ) (p : Circle × ℝ) : ℂ :=
  a + (Real.exp (c + σ * collarProfile p.2) : ℂ) * p.1

/-- The distance of a point of a polar collar from its centre. -/
theorem norm_polarCollar_sub (a : ℂ) (c σ : ℝ) (p : Circle × ℝ) :
    ‖polarCollar a c σ p - a‖ = Real.exp (c + σ * collarProfile p.2) := by
  rw [polarCollar, add_sub_cancel_left, PantsDomain.norm_smul_circle (Real.exp_pos _)]

/-- A polar collar is injective. -/
theorem injective_polarCollar (a : ℂ) (c : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    Injective (polarCollar a c σ) := fun p q h ↦ by
  have h' : polarCollar a c σ p - a = polarCollar a c σ q - a := by rw [h]
  have hn := congrArg norm h'
  rw [norm_polarCollar_sub, norm_polarCollar_sub, Real.exp_eq_exp, add_right_inj] at hn
  have hd := congrArg CollaredDisc.direction h'
  simp only [polarCollar, add_sub_cancel_left,
    PantsDomain.direction_smul_circle (Real.exp_pos _)] at hd
  exact Prod.ext hd (strictMono_collarProfile.injective (mul_left_cancel₀ hσ hn))

/-- A polar collar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_polarCollar (a : ℂ) (c : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ (polarCollar a c σ) := fun p ↦ by
  have hsq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  exact
  ⟨{ toFun := polarCollar a c σ
     invFun := fun z ↦ (CollaredDisc.direction (z - a),
       collarProfileInv (σ * (Real.log ‖z - a‖ - c)))
     source := univ
     target := {z | z ≠ a ∧ σ * (Real.log ‖z - a‖ - c) < 1 / 2}
     map_source' := fun q _ ↦ by
       refine ⟨fun h ↦ (Real.exp_pos (c + σ * collarProfile q.2)).ne' ?_, ?_⟩
       · rw [← norm_polarCollar_sub a c σ q, h, sub_self, norm_zero]
       · rw [norm_polarCollar_sub, Real.log_exp, add_sub_cancel_left, ← mul_assoc, hsq, one_mul]
         exact collarProfile_lt_half _
     map_target' := fun _ _ ↦ mem_univ _
     left_inv' := fun q _ ↦ by
       refine Prod.ext ?_ ?_
       · dsimp only
         rw [polarCollar, add_sub_cancel_left, PantsDomain.direction_smul_circle (Real.exp_pos _)]
       · dsimp only
         rw [norm_polarCollar_sub, Real.log_exp, add_sub_cancel_left, ← mul_assoc, hsq, one_mul,
           collarProfileInv_profile]
     right_inv' := fun z ⟨h₁, h₂⟩ ↦ by
       have hp : 0 < ‖z - a‖ := norm_pos_iff.2 (sub_ne_zero.2 h₁)
       rw [polarCollar, collarProfile_profileInv h₂, ← mul_assoc, hsq, one_mul, add_sub_cancel,
         Real.exp_log hp, PantsDomain.norm_mul_coe_direction (sub_ne_zero.2 h₁), add_sub_cancel]
     open_source := isOpen_univ
     open_target := by
       have hne : IsOpen {z : ℂ | z ≠ a} := isOpen_ne
       exact ContinuousOn.isOpen_inter_preimage (f := fun z ↦ σ * (Real.log ‖z - a‖ - c))
         ((((continuous_norm.comp (continuous_sub_right a)).continuousOn.log fun z hz ↦
           norm_ne_zero_iff.2 (sub_ne_zero.2 hz))).sub continuousOn_const |>.const_mul σ) hne
         isOpen_Iio
     contMDiffOn_toFun := (contDiff_const.add contDiff_id).contMDiff.comp
       (PantsDomain.contMDiff_radius_mul
         (Real.contDiff_exp.comp (contDiff_const.add
           (contDiff_const.mul contDiff_collarProfile)))) |>.contMDiffOn
     contMDiffOn_invFun := by
       have hw : ContDiff ℝ ∞ fun z : ℂ ↦ z - a := contDiff_id.sub contDiff_const
       refine (CollaredDisc.contMDiffOn_direction.comp hw.contMDiff.contMDiffOn
         fun z hz ↦ sub_ne_zero.2 hz.1).prodMk ?_
       refine (contDiffOn_collarProfileInv.comp ?_ fun z hz ↦ hz.2).contMDiffOn
       refine contDiffOn_const.mul (ContDiffOn.sub (fun z hz ↦ ?_) contDiffOn_const)
       exact (((contDiffAt_norm ℝ (sub_ne_zero.2 hz.1)).comp z hw.contDiffAt).log
         (norm_ne_zero_iff.2 (sub_ne_zero.2 hz.1))).contDiffWithinAt },
    mem_univ p, fun _ _ ↦ rfl⟩

/-- `exp (1 / 2) ≤ 2`. -/
theorem exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  rw [Real.exp_half, Real.sqrt_le_left zero_le_two]
  linarith [Real.exp_one_lt_d9]

/-! ### The configuration -/

/-- Centres with a common radius for the holes, well apart and well inside an outer circle about
the origin. -/
structure HoledDisc (n : ℕ) where
  /-- The centres of the holes. -/
  centre : Fin n → ℂ
  /-- The radius of the holes. -/
  radius : ℝ
  /-- The radius of the outer circle. -/
  outer : ℝ
  radius_pos : 0 < radius
  outer_pos : 0 < outer
  separated : ∀ i j, i ≠ j → 4 * radius ≤ ‖centre i - centre j‖
  inside : ∀ i, 2 * (‖centre i‖ + 2 * radius) ≤ outer

namespace HoledDisc

variable {n : ℕ} (D : HoledDisc n)

/-- The disc less the open holes. -/
def carrier : Set ℂ :=
  {z | (∀ i, D.radius ≤ ‖z - D.centre i‖) ∧ ‖z‖ ≤ D.outer}

/-- The part inside the outer and outside all hole circles. -/
def interiorSet : Set ℂ :=
  {z | (∀ i, D.radius < ‖z - D.centre i‖) ∧ ‖z‖ < D.outer}

/-- The disc less the open holes is compact. -/
theorem isCompact_carrier : IsCompact D.carrier := by
  refine (isCompact_closedBall (0 : ℂ) D.outer).of_isClosed_subset ?_
    fun z hz ↦ mem_closedBall_zero_iff.2 hz.2
  have h₁ : IsClosed {z : ℂ | ∀ i, D.radius ≤ ‖z - D.centre i‖} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun i ↦
      isClosed_le continuous_const (continuous_norm.comp (continuous_sub_right _))
  exact h₁.inter (isClosed_le continuous_norm continuous_const)

/-- The interior part is open. -/
theorem isOpen_interiorSet : IsOpen D.interiorSet := by
  have h₁ : IsOpen {z : ℂ | ∀ i, D.radius < ‖z - D.centre i‖} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const (continuous_norm.comp (continuous_sub_right _))
  exact h₁.inter (isOpen_lt continuous_norm continuous_const)

/-- The extended collar of each boundary circle: `some i` for a hole, `none` for the outer one. -/
def endCollar : Option (Fin n) → Circle × ℝ → ℂ
  | some i => polarCollar (D.centre i) (Real.log D.radius) 1
  | none => polarCollar 0 (Real.log D.outer) (-1)

/-- The extended collars are local diffeomorphisms. -/
theorem isLocalDiffeomorph_endCollar (e : Option (Fin n)) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ (D.endCollar e) := by
  cases e with
  | none => exact isLocalDiffeomorph_polarCollar _ _ (.inr rfl)
  | some i => exact isLocalDiffeomorph_polarCollar _ _ (.inl rfl)

/-- The radius reached in a hole collar. -/
theorem norm_endCollar_some (i : Fin n) (p : Circle × ℝ) :
    ‖D.endCollar (some i) p - D.centre i‖ = D.radius * Real.exp (collarProfile p.2) := by
  rw [endCollar, norm_polarCollar_sub, one_mul, Real.exp_add, Real.exp_log D.radius_pos]

/-- The radius reached in the outer collar. -/
theorem norm_endCollar_none (p : Circle × ℝ) :
    ‖D.endCollar none p‖ = D.outer * Real.exp (-collarProfile p.2) := by
  have h := norm_polarCollar_sub 0 (Real.log D.outer) (-1) p
  rw [sub_zero, neg_one_mul, Real.exp_add, Real.exp_log D.outer_pos] at h
  exact h

/-- A hole collar stays within twice the radius. -/
theorem norm_endCollar_some_lt (i : Fin n) (p : Circle × ℝ) :
    ‖D.endCollar (some i) p - D.centre i‖ < 2 * D.radius := by
  rw [D.norm_endCollar_some, mul_comm 2]
  refine mul_lt_mul_of_pos_left ?_ D.radius_pos
  calc Real.exp (collarProfile p.2) < Real.exp (1 / 2) :=
        Real.exp_lt_exp.2 (collarProfile_lt_half _)
    _ ≤ 2 := exp_half_le_two

/-- The outer collar stays outside half the radius. -/
theorem outer_half_lt_norm_endCollar_none (p : Circle × ℝ) :
    D.outer / 2 < ‖D.endCollar none p‖ := by
  rw [D.norm_endCollar_none, div_eq_mul_inv]
  refine mul_lt_mul_of_pos_left ?_ D.outer_pos
  calc (2 : ℝ)⁻¹ ≤ Real.exp (-(1 / 2)) := by
        rw [Real.exp_neg]
        exact inv_anti₀ (Real.exp_pos _) exp_half_le_two
    _ < Real.exp (-collarProfile p.2) :=
        Real.exp_lt_exp.2 (by linarith [collarProfile_lt_half p.2])

/-- Near a hole one is away from the other holes and inside the outer circle. -/
theorem far_of_near {i : Fin n} {z : ℂ} (hz : ‖z - D.centre i‖ < 2 * D.radius) :
    (∀ j, j ≠ i → 2 * D.radius < ‖z - D.centre j‖) ∧ ‖z‖ < D.outer / 2 := by
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · have := norm_sub_le_norm_sub_add_norm_sub (D.centre i) z (D.centre j)
    rw [norm_sub_rev (D.centre i) z] at this
    linarith [D.separated i j hj.symm]
  · have := norm_add_le (z - D.centre i) (D.centre i)
    rw [sub_add_cancel] at this
    linarith [D.inside i]

/-- Near the outer circle one is away from all holes. -/
theorem far_of_outer {z : ℂ} (hz : D.outer / 2 < ‖z‖) (i : Fin n) :
    2 * D.radius < ‖z - D.centre i‖ := by
  by_contra h
  have := norm_add_le (z - D.centre i) (D.centre i)
  rw [sub_add_cancel] at this
  linarith [D.inside i, D.radius_pos, norm_nonneg (D.centre i)]

/-- The extended collars of different circles have disjoint images. -/
theorem endCollar_injective2 {e e' : Option (Fin n)} {p q : Circle × ℝ}
    (h : D.endCollar e p = D.endCollar e' q) : e = e' ∧ p = q := by
  have he : e = e' := by
    rcases e with _ | i <;> rcases e' with _ | j
    · rfl
    · exact absurd (D.outer_half_lt_norm_endCollar_none p)
        (h ▸ (D.far_of_near (D.norm_endCollar_some_lt j q)).2.not_gt)
    · exact absurd (D.outer_half_lt_norm_endCollar_none q)
        (h ▸ (D.far_of_near (D.norm_endCollar_some_lt i p)).2.not_gt)
    · by_contra hij
      exact absurd (h ▸ D.norm_endCollar_some_lt i p)
        ((D.far_of_near (D.norm_endCollar_some_lt j q)).1 i fun h' ↦ hij (h' ▸ rfl)).not_gt
  subst he
  refine ⟨rfl, ?_⟩
  cases e with
  | none => exact injective_polarCollar _ _ (by norm_num) h
  | some i => exact injective_polarCollar _ _ one_ne_zero h

/-- A point of an extended collar is in the disc less holes exactly from the zero section on. -/
theorem endCollar_mem_iff (e : Option (Fin n)) (p : Circle × ℝ) :
    D.endCollar e p ∈ D.carrier ↔ 0 ≤ p.2 := by
  rw [← strictMono_collarProfile.le_iff_le (a := 0), collarProfile_zero]
  cases e with
  | none =>
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, ?_⟩⟩
    · have := h.2
      rw [D.norm_endCollar_none, mul_le_iff_le_one_right D.outer_pos, Real.exp_le_one_iff] at this
      linarith
    · linarith [D.far_of_outer (D.outer_half_lt_norm_endCollar_none p) i, D.radius_pos]
    · rw [D.norm_endCollar_none, mul_le_iff_le_one_right D.outer_pos, Real.exp_le_one_iff]
      linarith
  | some i =>
    have hn := D.far_of_near (D.norm_endCollar_some_lt i p)
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun j ↦ ?_, by linarith [hn.2, D.outer_pos]⟩⟩
    · have := h.1 i
      rwa [D.norm_endCollar_some, le_mul_iff_one_le_right D.radius_pos, Real.one_le_exp_iff] at this
    · rcases eq_or_ne j i with rfl | hj
      · rwa [D.norm_endCollar_some, le_mul_iff_one_le_right D.radius_pos, Real.one_le_exp_iff]
      · linarith [hn.1 j hj, D.radius_pos]

/-- Each boundary point is on the zero section of an extended collar. -/
theorem exists_endCollar_zero {z : ℂ} (hz : z ∈ D.carrier) (h : z ∉ D.interiorSet) :
    ∃ e u, D.endCollar e (u, 0) = z := by
  simp only [interiorSet, mem_ofPred_eq, not_and_or, not_forall, not_lt] at h
  rcases h with ⟨i, hi⟩ | ho
  · refine ⟨some i, CollaredDisc.direction (z - D.centre i), ?_⟩
    have hn : ‖z - D.centre i‖ = D.radius := le_antisymm hi (hz.1 i)
    rw [endCollar, polarCollar, collarProfile_zero, mul_zero, add_zero,
      Real.exp_log D.radius_pos, ← hn,
      PantsDomain.norm_mul_coe_direction (norm_pos_iff.1 (hn ▸ D.radius_pos)), add_sub_cancel]
  · refine ⟨none, CollaredDisc.direction z, ?_⟩
    have hn : ‖z‖ = D.outer := le_antisymm hz.2 ho
    rw [endCollar, polarCollar, collarProfile_zero, mul_zero, add_zero, zero_add,
      Real.exp_log D.outer_pos, ← hn,
      PantsDomain.norm_mul_coe_direction (norm_pos_iff.1 (hn ▸ D.outer_pos))]

/-- The zero section of an extended collar is not in the interior part. -/
theorem endCollar_zero_notMem (e : Option (Fin n)) (u : Circle) :
    D.endCollar e (u, 0) ∉ D.interiorSet := fun h ↦ by
  cases e with
  | none =>
    have := h.2
    rw [D.norm_endCollar_none] at this
    simp [collarProfile_zero] at this
  | some i =>
    have := h.1 i
    rw [D.norm_endCollar_some] at this
    simp [collarProfile_zero] at this

/-! ### The domain over a given one-manifold -/

variable {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) T]

/-- A one-manifold with one circle for each boundary circle: which circle, and the angle on it. -/
structure Boundary (n : ℕ) (T : Type) [TopologicalSpace T]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) T] where
  /-- The boundary circle of a point. -/
  index : T → Option (Fin n)
  /-- The angle of a point. -/
  angle : T → Circle
  isLocallyConstant_index : IsLocallyConstant index
  isLocalDiffeomorph_angle : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ angle
  bijective : Bijective fun x ↦ (index x, angle x)

/-- The collars of all boundary circles together. -/
def collarMap (B : Boundary n T) (p : T × ℝ) : ℂ :=
  D.endCollar (B.index p.1) (B.angle p.1, p.2)

/-- The collars of all boundary circles together are a local diffeomorphism. -/
theorem isLocalDiffeomorph_collarMap (B : Boundary n T) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ (D.collarMap B) := fun p ↦ by
  refine IsLocalDiffeomorphAt.congr_of_eventuallyEq
    (((B.isLocalDiffeomorph_angle p.1).prodMap
      ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph p.2)).comp _ _
      (D.isLocalDiffeomorph_endCollar (B.index p.1) _)) ?_
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    ((B.isLocallyConstant_index.isOpen_fiber (B.index p.1)).mem_nhds rfl)] with q hq
  show D.endCollar (B.index q.1) _ = _
  rw [show B.index q.1 = B.index p.1 from hq]
  rfl

/-- The interior part is what the zero sections leave over. -/
theorem carrier_diff (B : Boundary n T) :
    D.carrier \ D.collarMap B '' {p | p.2 = 0} = D.interiorSet := by
  ext z
  refine ⟨fun ⟨hz, h⟩ ↦ ?_, fun hz ↦
    ⟨⟨fun i ↦ (hz.1 i).le, hz.2.le⟩, ?_⟩⟩
  · by_contra hi
    obtain ⟨e, u, hu⟩ := D.exists_endCollar_zero hz hi
    obtain ⟨x, hx⟩ := B.bijective.2 (e, u)
    simp only [Prod.mk.injEq] at hx
    exact h ⟨(x, 0), rfl, by rw [collarMap, hx.1, hx.2, hu]⟩
  · rintro ⟨⟨x, t⟩, rfl : t = 0, rfl⟩
    exact D.endCollar_zero_notMem _ _ hz

/-- The disc less holes as a planar domain over the given one-manifold. -/
def domain (B : Boundary n T) : PlanarDomain T :=
  ⟨(D.carrier, D.collarMap B), D.isCompact_carrier, fun p q h ↦ by
      obtain ⟨he, hp⟩ := D.endCollar_injective2 h
      simp only [Prod.mk.injEq] at hp
      exact Prod.ext (B.bijective.1 (Prod.ext he hp.1)) hp.2,
    D.isLocalDiffeomorph_collarMap B, fun p ↦ D.endCollar_mem_iff _ _,
    D.carrier_diff B ▸ D.isOpen_interiorSet⟩

end HoledDisc

end Canon.Manifold
