import Canon.Other.Proofs.Manifold.LensSpace
import Canon.Other.Proofs.Lemmas.Manifold.Descent
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The smooth structure of a lens space

The two open solid tori are open subsets of the lens space, which is a compact Hausdorff smooth
three-manifold; exchanging the tori replaces the gluing matrix by its inverse.
-/

noncomputable section

open scoped Manifold Topology ContDiff
open Function Set Topology

namespace Canon

namespace LensGluing

variable (G : LensGluing)

/-- The inverse matrix, which exchanges the roles of the two solid tori. -/
def symm : LensGluing where
  a := -G.q
  p := G.p
  b := G.b
  q := -G.a
  det_eq := by linear_combination G.det_eq

theorem symm_symm : G.symm.symm = G := by
  cases G; simp [symm]

theorem phase_mul_norm (z : ℂ) : (phase z : ℂ) * ‖z‖ = z := by
  rw [phase, Circle.coe_exp, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

theorem phase_ofReal_mul {r : ℝ} (hr : 0 < r) (c : Circle) : phase (r * c) = c := by
  rw [phase, Complex.arg_real_mul _ hr, Circle.exp_arg]

theorem norm_torusChange (x : Circle × ℂ) : ‖(G.torusChange x).2‖ = ‖x.2‖⁻¹ := by
  simp [torusChange, -Circle.coe_mul, Circle.norm_coe]

theorem torusChange_snd_ne_zero {x : Circle × ℂ} (hx : x.2 ≠ 0) : (G.torusChange x).2 ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_torusChange]
  simpa using hx

theorem symm_torusChange {x : Circle × ℂ} (hx : x.2 ≠ 0) :
    G.symm.torusChange (G.torusChange x) = x := by
  have hr : 0 < ‖x.2‖⁻¹ := by positivity
  have key : ∀ (c d : Circle) (m₁ m₂ m₃ m₄ i j : ℤ),
      (c ^ m₁ * d ^ m₂) ^ i * (c ^ m₃ * d ^ m₄) ^ j =
        c ^ (m₁ * i + m₃ * j) * d ^ (m₂ * i + m₄ * j) := fun c d m₁ m₂ m₃ m₄ i j ↦ by
    rw [mul_zpow, mul_zpow, mul_mul_mul_comm, zpow_add, zpow_add]
    simp only [← zpow_mul]
  have h := G.det_eq
  have hphase : phase (G.torusChange x).2 = x.1 ^ G.b * phase x.2 ^ G.q :=
    phase_ofReal_mul hr _
  rw [torusChange, norm_torusChange, hphase, inv_inv]
  refine Prod.ext ?_ ?_
  · simp only [torusChange, key, symm]
    rw [show G.a * -G.q + G.b * G.p = 1 by linarith,
      show G.p * -G.q + G.q * G.p = 0 by ring]
    simp
  · simp only [torusChange, key, symm]
    rw [show G.a * G.b + G.b * -G.a = 0 by ring,
      show G.p * G.b + G.q * -G.a = 1 by linarith]
    simp only [zpow_zero, zpow_one, one_mul]
    rw [mul_comm]
    exact phase_mul_norm x.2

theorem torusChange_symm {x : Circle × ℂ} (hx : x.2 ≠ 0) :
    G.torusChange (G.symm.torusChange x) = x := by
  conv_lhs => arg 1; rw [← G.symm_symm]
  exact G.symm.symm_torusChange hx

/-- Points of the two tori with the same image in the lens space. -/
def Glued : (Circle × ℂ) ⊕ (Circle × ℂ) → (Circle × ℂ) ⊕ (Circle × ℂ) → Prop
  | .inl x, .inl y => x = y
  | .inr x, .inr y => x = y
  | .inl x, .inr y => x.2 ≠ 0 ∧ G.torusChange x = y
  | .inr x, .inl y => y.2 ≠ 0 ∧ G.torusChange y = x

theorem glued_equivalence : Equivalence G.Glued where
  refl := by rintro (x | x) <;> rfl
  symm := by rintro (x | x) (y | y) h <;> simp_all [Glued]
  trans := by
    rintro (x | x) (y | y) (z | z) h h'
    all_goals simp only [Glued] at h h' ⊢
    all_goals first
      | exact h.trans h'
      | (subst h; exact h')
      | (subst h'; exact h)
      | (rw [← G.symm_torusChange h.1, ← G.symm_torusChange h'.1, h.2, h'.2])
      | exact h.2.symm.trans h'.2

end LensGluing

namespace LensSpace

variable {G : LensGluing}

theorem proj_eq_proj_iff {x y : (Circle × ℂ) ⊕ (Circle × ℂ)} :
    proj G x = proj G y ↔ G.Glued x y := by
  refine Quot.eq.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | rel _ _ h => obtain ⟨z, hz, rfl, rfl⟩ := h; exact ⟨hz, rfl⟩
    | refl z => exact G.glued_equivalence.refl z
    | symm _ _ _ ih => exact G.glued_equivalence.symm ih
    | trans _ _ _ _ _ ih ih' => exact G.glued_equivalence.trans ih ih'
  · rcases x with x | x <;> rcases y with y | y
    · cases h; exact .refl _
    · obtain ⟨hx, rfl⟩ := h
      exact .rel _ _ ⟨x, hx, rfl, rfl⟩
    · obtain ⟨hy, rfl⟩ := h
      exact .symm _ _ (.rel _ _ ⟨y, hy, rfl, rfl⟩)
    · cases h; exact .refl _

theorem surjective_proj : Surjective (proj G) := Quot.mk_surjective

theorem left_eq_right_iff {x y : Circle × ℂ} :
    left G x = right G y ↔ x.2 ≠ 0 ∧ G.torusChange x = y :=
  proj_eq_proj_iff

theorem left_injective : Injective (left G) := fun _ _ h ↦ proj_eq_proj_iff.1 h

theorem right_injective : Injective (right G) := fun _ _ h ↦ proj_eq_proj_iff.1 h

theorem left_eq_right_torusChange {x : Circle × ℂ} (hx : x.2 ≠ 0) :
    left G x = right G (G.torusChange x) :=
  left_eq_right_iff.2 ⟨hx, rfl⟩

theorem range_left_union_range_right : range (left G) ∪ range (right G) = univ := by
  ext z
  obtain ⟨x | x, rfl⟩ := surjective_proj z
  · simp [left]
  · simp [right]

theorem continuous_proj : Continuous (proj G) := continuous_quot_mk

end LensSpace

namespace LensGluing

variable (G : LensGluing)

theorem isOpen_snd_ne_zero : IsOpen {x : Circle × ℂ | x.2 ≠ 0} :=
  isOpen_ne_fun continuous_snd continuous_const

theorem phase_mul {z : ℂ} (c : Circle) (hz : z ≠ 0) : phase (c * z) = c * phase z := by
  have h := phase_mul_norm z
  conv_lhs => rw [← h, ← mul_assoc, mul_comm, ← Circle.coe_mul]
  exact phase_ofReal_mul (norm_pos_iff.2 hz) _

theorem contMDiffAt_phase {z : ℂ} (hz : z ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ phase z := by
  have hd : (((phase z)⁻¹ : Circle) : ℂ) * z = (‖z‖ : ℂ) := by
    conv_lhs => arg 2; rw [← phase_mul_norm z]
    rw [← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]
  have hm : ((((phase z)⁻¹ : Circle) : ℂ) * z) ∈ Complex.slitPlane := by
    rw [hd, Complex.mem_slitPlane_iff]
    exact .inl (by simpa using norm_pos_iff.2 hz)
  have h₁ : ContDiffAt ℝ ∞ (fun w : ℂ ↦ Complex.arg ((((phase z)⁻¹ : Circle) : ℂ) * w)) z := by
    have hlog : ContDiffAt ℝ ∞ Complex.log ((((phase z)⁻¹ : Circle) : ℂ) * z) :=
      (Complex.contDiffAt_log hm).restrict_scalars ℝ
    have := Complex.imCLM.contDiff.contDiffAt.comp z
      (hlog.comp z (contDiffAt_const.mul contDiffAt_id))
    simpa [Function.comp_def, Complex.log_im] using this
  have h₂ : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞
      (fun w : ℂ ↦ phase z * Circle.exp (Complex.arg ((((phase z)⁻¹ : Circle) : ℂ) * w))) z :=
    contMDiffAt_const.mul (contMDiff_circleExp.contMDiffAt.comp z h₁.contMDiffAt)
  refine h₂.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with w (hw : w ≠ 0)
  have := phase_mul ((phase z)⁻¹) hw
  unfold phase at this ⊢
  rw [this, ← mul_assoc, mul_inv_cancel, one_mul]

theorem contMDiff_zpow (n : ℤ) : ContMDiff (𝓡 1) (𝓡 1) ∞ fun c : Circle ↦ c ^ n := by
  cases n with
  | ofNat m => simpa using contMDiff_pow (I := 𝓡 1) (G := Circle) (n := ∞) m
  | negSucc m =>
    simpa using (contMDiff_pow (I := 𝓡 1) (G := Circle) (n := ∞) (m + 1)).inv

theorem contMDiffAt_torusChange {x : Circle × ℂ} (hx : x.2 ≠ 0) :
    ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ G.torusChange x := by
  have hphase := (contMDiffAt_phase hx).comp x contMDiffAt_snd (I := (𝓡 1).prod 𝓘(ℝ, ℂ))
  have hu : ∀ m : ℤ, ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 1) ∞
      (fun y : Circle × ℂ ↦ y.1 ^ m) x := fun m ↦
    (contMDiff_zpow m).contMDiffAt.comp x contMDiffAt_fst
  have hω : ∀ m : ℤ, ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 1) ∞
      (fun y : Circle × ℂ ↦ phase y.2 ^ m) x := fun m ↦
    (contMDiff_zpow m).contMDiffAt.comp x hphase
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun c : Circle ↦ (c : ℂ)) :=
    contMDiff_coe_sphere (n := 1)
  refine ((hu G.a).mul (hω G.p)).prodMk ?_
  have hr : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun y : Circle × ℂ ↦ ((‖y.2‖⁻¹ : ℝ) : ℂ)) x :=
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp x.2
      ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx))).contMDiffAt).comp x contMDiffAt_snd
  have hc := hcoe.contMDiffAt.comp x ((hu G.b).mul (hω G.q))
  exact ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt (x := _)).comp x
    (hr.prodMk_space hc)

end LensGluing

namespace LensSpace

open LensGluing

variable {G : LensGluing}

theorem isOpenMap_proj : IsOpenMap (proj G) := by
  intro U hU
  let A := Sum.inl ⁻¹' U
  let B := Sum.inr ⁻¹' U
  have hA : IsOpen A := hU.preimage continuous_inl
  have hB : IsOpen B := hU.preimage continuous_inr
  have hc : ∀ H : LensGluing, ContinuousOn H.torusChange {x | x.2 ≠ 0} :=
    fun H x hx ↦ (H.contMDiffAt_torusChange hx).continuousAt.continuousWithinAt
  have hA' : IsOpen ({x | x.2 ≠ 0} ∩ G.symm.torusChange ⁻¹' A) :=
    (hc _).isOpen_inter_preimage isOpen_snd_ne_zero hA
  have hB' : IsOpen ({x | x.2 ≠ 0} ∩ G.torusChange ⁻¹' B) :=
    (hc _).isOpen_inter_preimage isOpen_snd_ne_zero hB
  refine (isQuotientMap_quot_mk.isOpen_preimage).1
    (isOpen_sum_iff.2 ⟨?_, ?_⟩)
  · convert hA.union hB' using 1
    ext x
    constructor
    · rintro ⟨y | y, hy, h⟩
      · rw [show x = y from (proj_eq_proj_iff.1 h).symm]
        exact .inl hy
      · obtain ⟨hx, rfl⟩ : x.2 ≠ 0 ∧ G.torusChange x = y := proj_eq_proj_iff.1 h
        exact .inr ⟨hx, hy⟩
    · rintro (hx | ⟨hx, hxB⟩)
      · exact ⟨.inl x, hx, rfl⟩
      · exact ⟨.inr (G.torusChange x), hxB, (left_eq_right_torusChange hx).symm⟩
  · convert hB.union hA' using 1
    ext x
    constructor
    · rintro ⟨y | y, hy, h⟩
      · obtain ⟨hy', rfl⟩ : y.2 ≠ 0 ∧ G.torusChange y = x := proj_eq_proj_iff.1 h
        refine .inr ⟨G.torusChange_snd_ne_zero hy', ?_⟩
        rwa [mem_preimage, G.symm_torusChange hy']
      · rw [show x = y from (proj_eq_proj_iff.1 h).symm]
        exact .inl hy
    · rintro (hx | ⟨hx, hxA⟩)
      · exact ⟨.inr x, hx, rfl⟩
      · refine ⟨.inl (G.symm.torusChange x), hxA, proj_eq_proj_iff.2 ?_⟩
        exact ⟨G.symm.torusChange_snd_ne_zero hx, G.torusChange_symm hx⟩

/-- The inclusion of the first solid torus is an open embedding. -/
theorem isOpenEmbedding_left : IsOpenEmbedding (left G) :=
  .of_continuous_injective_isOpenMap (continuous_proj.comp continuous_inl) left_injective
    (isOpenMap_proj.comp isOpenMap_inl)

/-- The inclusion of the second solid torus is an open embedding. -/
theorem isOpenEmbedding_right : IsOpenEmbedding (right G) :=
  .of_continuous_injective_isOpenMap (continuous_proj.comp continuous_inr) right_injective
    (isOpenMap_proj.comp isOpenMap_inr)

theorem isLocalHomeomorph_proj : IsLocalHomeomorph (proj G) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  rintro (x | x)
  · refine ⟨range Sum.inl, isOpen_range_inl.mem_nhds ⟨x, rfl⟩,
      .of_continuous_injective_isOpenMap (continuous_proj.comp continuous_subtype_val) ?_
        (isOpenMap_proj.comp isOpen_range_inl.isOpenEmbedding_subtypeVal.isOpenMap)⟩
    rintro ⟨_, y, rfl⟩ ⟨_, z, rfl⟩ h
    exact Subtype.ext (congrArg Sum.inl (left_injective h))
  · refine ⟨range Sum.inr, isOpen_range_inr.mem_nhds ⟨x, rfl⟩,
      .of_continuous_injective_isOpenMap (continuous_proj.comp continuous_subtype_val) ?_
        (isOpenMap_proj.comp isOpen_range_inr.isOpenEmbedding_subtypeVal.isOpenMap)⟩
    rintro ⟨_, y, rfl⟩ ⟨_, z, rfl⟩ h
    exact Subtype.ext (congrArg Sum.inr (right_injective h))

theorem hasSmoothLifts_proj : HasSmoothLifts ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (proj G) := by
  rintro (x | x) (y | y) h
  · refine ⟨id, contMDiffAt_id, ?_, .rfl⟩
    exact congrArg Sum.inl (left_injective h)
  · obtain ⟨hx, rfl⟩ := left_eq_right_iff.1 h
    refine ⟨fun z ↦ .inr (G.torusChange (z.elim id id)), ?_, rfl, ?_⟩
    · exact (ContMDiff.inr.contMDiffAt (x := _)).comp _
        ((G.contMDiffAt_torusChange hx).comp (.inl x)
          (contMDiff_id.sumElim contMDiff_id).contMDiffAt)
    · rw [show (𝓝 (Sum.inl x : (Circle × ℂ) ⊕ (Circle × ℂ))) = (𝓝 x).map Sum.inl from
        nhds_inl x, Filter.EventuallyEq, Filter.eventually_map]
      filter_upwards [isOpen_snd_ne_zero.mem_nhds hx] with z (hz : z.2 ≠ 0)
      exact (left_eq_right_torusChange hz).symm
  · obtain ⟨hy, rfl⟩ := left_eq_right_iff.1 h.symm
    have hx := G.torusChange_snd_ne_zero hy
    refine ⟨fun z ↦ .inl (G.symm.torusChange (z.elim id id)), ?_, ?_, ?_⟩
    · exact (ContMDiff.inl.contMDiffAt (x := _)).comp _
        ((G.symm.contMDiffAt_torusChange hx).comp (.inr _)
          (contMDiff_id.sumElim contMDiff_id).contMDiffAt)
    · exact congrArg Sum.inl (G.symm_torusChange hy)
    · rw [show (𝓝 (Sum.inr (G.torusChange y) : (Circle × ℂ) ⊕ (Circle × ℂ))) =
          (𝓝 (G.torusChange y)).map Sum.inr from nhds_inr _, Filter.EventuallyEq,
        Filter.eventually_map]
      filter_upwards [isOpen_snd_ne_zero.mem_nhds hx] with z (hz : z.2 ≠ 0)
      exact proj_eq_proj_iff.2 ⟨G.symm.torusChange_snd_ne_zero hz, G.torusChange_symm hz⟩
  · refine ⟨id, contMDiffAt_id, ?_, .rfl⟩
    exact congrArg Sum.inr (right_injective h)

instance : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) ℂ) (LensSpace G) :=
  isLocalHomeomorph_proj.chartedSpace surjective_proj

instance : IsManifold ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (LensSpace G) :=
  hasSmoothLifts_proj.isManifold isLocalHomeomorph_proj surjective_proj

/-- The projection of the two solid tori is a local diffeomorphism. -/
theorem isLocalDiffeomorph_proj :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (proj G) :=
  hasSmoothLifts_proj.isLocalDiffeomorph isLocalHomeomorph_proj surjective_proj

theorem contMDiff_left :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (left G) :=
  isLocalDiffeomorph_proj.contMDiff.comp ContMDiff.inl

theorem contMDiff_right :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (right G) :=
  isLocalDiffeomorph_proj.contMDiff.comp ContMDiff.inr

theorem injective_mfderiv_proj_comp {ι : Circle × ℂ → (Circle × ℂ) ⊕ (Circle × ℂ)}
    (hι : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ ι)
    (hid : ∀ y, Sum.elim id id (ι y) = y) (x : Circle × ℂ) :
    Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (proj G ∘ ι) x) := by
  have hx : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (proj G) (ι x) :=
    isLocalDiffeomorph_proj (ι x)
  have hout : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (Sum.elim id id ∘ hx.localInverse) (proj G (ι x)) :=
    (contMDiff_id.sumElim contMDiff_id).contMDiffAt.comp _ hx.localInverse_contMDiffAt
  have hev : (Sum.elim id id ∘ hx.localInverse) ∘ (proj G ∘ ι) =ᶠ[𝓝 x] id := by
    filter_upwards [hι.continuous.continuousAt.preimage_mem_nhds
      (hx.localInverse.open_target.mem_nhds hx.localInverse_mem_target)] with y hy
    simpa [hx.localInverse_left_inv hy] using hid y
  have hc := mfderiv_comp x (hout.mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_proj.contMDiff.comp hι).mdifferentiableAt (by simp))
  rw [hev.mfderiv_eq, mfderiv_id] at hc
  exact LeftInverse.injective (g := mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ))
    (Sum.elim id id ∘ hx.localInverse) (proj G (ι x))) fun v ↦
      (congrArg (fun f ↦ f v) hc).symm

theorem injective_mfderiv_left (x : Circle × ℂ) :
    Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (left G) x) :=
  injective_mfderiv_proj_comp ContMDiff.inl (fun _ ↦ rfl) x

theorem injective_mfderiv_right (x : Circle × ℂ) :
    Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (right G) x) :=
  injective_mfderiv_proj_comp ContMDiff.inr (fun _ ↦ rfl) x

theorem disjoint_left_right_ball :
    Disjoint (left G '' {x | ‖x.2‖ < 1}) (right G '' {x | ‖x.2‖ < 1}) := by
  rw [disjoint_iff_forall_ne]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
  obtain ⟨hne, rfl⟩ := left_eq_right_iff.1 h
  simp only [mem_ofPred_eq, norm_torusChange] at hx hy
  exact lt_asymm ((one_lt_inv₀ (norm_pos_iff.2 hne)).2 hx) hy

theorem mem_range_left_of_snd_ne_zero {x : Circle × ℂ} (hx : x.2 ≠ 0) :
    right G x ∈ range (left G) :=
  ⟨G.symm.torusChange x,
    left_eq_right_iff.2 ⟨G.symm.torusChange_snd_ne_zero hx, G.torusChange_symm hx⟩⟩

instance : T2Space (LensSpace G) := by
  refine ⟨fun z w hne ↦ ?_⟩
  have hopen : IsOpen {x : Circle × ℂ | ‖x.2‖ < 1} :=
    isOpen_lt continuous_snd.norm continuous_const
  have same : ∀ {f : Circle × ℂ → LensSpace G}, IsOpenEmbedding f → z ∈ range f → w ∈ range f →
      ∃ u v, IsOpen u ∧ IsOpen v ∧ z ∈ u ∧ w ∈ v ∧ Disjoint u v := by
    rintro f hf ⟨x, rfl⟩ ⟨y, rfl⟩
    obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation (ne_of_apply_ne f hne)
    exact ⟨f '' u, f '' v, hf.isOpenMap u hu, hf.isOpenMap v hv, ⟨x, hxu, rfl⟩, ⟨y, hyv, rfl⟩,
      disjoint_image_of_injective hf.injective huv⟩
  by_cases hz : z ∈ range (left G) <;> by_cases hw : w ∈ range (left G)
  · exact same isOpenEmbedding_left hz hw
  · have hw' : w ∈ range (right G) :=
      (range_left_union_range_right.ge (mem_univ w)).resolve_left hw
    by_cases hz' : z ∈ range (right G)
    · exact same isOpenEmbedding_right hz' hw'
    · obtain ⟨x, rfl⟩ := hz
      obtain ⟨y, rfl⟩ := hw'
      have hx : x.2 = 0 := not_not.1 fun h ↦ hz' ⟨_, (left_eq_right_torusChange h).symm⟩
      have hy : y.2 = 0 := not_not.1 fun h ↦ hw (mem_range_left_of_snd_ne_zero h)
      exact ⟨_, _, isOpenEmbedding_left.isOpenMap _ hopen, isOpenEmbedding_right.isOpenMap _ hopen,
        ⟨x, by simp [hx], rfl⟩, ⟨y, by simp [hy], rfl⟩, disjoint_left_right_ball⟩
  · have hz' : z ∈ range (right G) :=
      (range_left_union_range_right.ge (mem_univ z)).resolve_left hz
    by_cases hw' : w ∈ range (right G)
    · exact same isOpenEmbedding_right hz' hw'
    · obtain ⟨x, rfl⟩ := hw
      obtain ⟨y, rfl⟩ := hz'
      have hx : x.2 = 0 := not_not.1 fun h ↦ hw' ⟨_, (left_eq_right_torusChange h).symm⟩
      have hy : y.2 = 0 := not_not.1 fun h ↦ hz (mem_range_left_of_snd_ne_zero h)
      exact ⟨_, _, isOpenEmbedding_right.isOpenMap _ hopen, isOpenEmbedding_left.isOpenMap _ hopen,
        ⟨y, by simp [hy], rfl⟩, ⟨x, by simp [hx], rfl⟩, disjoint_left_right_ball.symm⟩
  · exact same isOpenEmbedding_right
      ((range_left_union_range_right.ge (mem_univ z)).resolve_left hz)
      ((range_left_union_range_right.ge (mem_univ w)).resolve_left hw)

instance : CompactSpace (LensSpace G) := by
  let K : Set (Circle × ℂ) := univ ×ˢ Metric.closedBall 0 1
  have hK : IsCompact K := isCompact_univ.prod (isCompact_closedBall 0 1)
  refine ⟨(congrArg IsCompact ?_).mp
    ((hK.image isOpenEmbedding_left.continuous).union (hK.image isOpenEmbedding_right.continuous))⟩
  refine eq_univ_of_forall fun z ↦ ?_
  have out : ∀ (H : LensGluing) {x : Circle × ℂ}, x ∉ K → x.2 ≠ 0 ∧ H.torusChange x ∈ K := by
    intro H x hx
    have hx' : 1 < ‖x.2‖ := by simpa [K] using hx
    exact ⟨norm_pos_iff.1 (one_pos.trans hx'),
      by simpa [K, norm_torusChange] using inv_le_one_of_one_le₀ hx'.le⟩
  obtain ⟨x | x, rfl⟩ := surjective_proj z
  · by_cases hx : x ∈ K
    · exact .inl ⟨x, hx, rfl⟩
    · exact .inr ⟨_, (out G hx).2, (left_eq_right_torusChange (out G hx).1).symm⟩
  · by_cases hx : x ∈ K
    · exact .inr ⟨x, hx, rfl⟩
    · refine .inl ⟨_, (out G.symm hx).2, proj_eq_proj_iff.2 ?_⟩
      exact ⟨G.symm.torusChange_snd_ne_zero (out G.symm hx).1,
        G.torusChange_symm (out G.symm hx).1⟩

end LensSpace

end Canon
