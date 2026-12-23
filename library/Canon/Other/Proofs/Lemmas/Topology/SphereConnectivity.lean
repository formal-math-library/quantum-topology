import Canon.Other.Proofs.Lemmas.Topology.SphereDegree
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Low homotopy groups of spheres

A map to a sphere from a compact piece of a space of smaller dimension is null-homotopic relative
to the set that it sends to the base point. Hence spheres of dimension at least two are simply
connected and `π_k(Sⁿ)` is trivial for `k < n`, while `π_n(Sⁿ)` is not.
-/

noncomputable section

open Metric Set Filter
open scoped Topology unitInterval

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma dist_unit_smul_le {v c : E} (hv : v ≠ 0) (hc : ‖c‖ = 1) :
    ‖‖v‖⁻¹ • v - c‖ ≤ 2 * ‖v - c‖ := by
  have h1 : ‖‖v‖⁻¹ • v - v‖ = |1 - ‖v‖| := by
    rw [show ‖v‖⁻¹ • v - v = (‖v‖⁻¹ - 1) • v by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs]
    nth_rewrite 2 [← abs_of_nonneg (norm_nonneg v)]
    rw [← abs_mul, sub_mul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv), one_mul]
  have h2 : |1 - ‖v‖| ≤ ‖v - c‖ := by
    rw [← hc, norm_sub_rev v c]; exact abs_norm_sub_norm_le c v
  linarith [norm_sub_le_norm_sub_add_norm_sub (‖v‖⁻¹ • v) v c]

/-- A map to the unit sphere from a space that is a retract of a space of dimension at most
`dim E - 2` is homotopic to a constant relative to the points sent to the base point. -/
theorem homotopicRel_const_of_finrank_lt {X V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hVE : Module.finrank ℝ V + 1 < Module.finrank ℝ E) (r : C(X, V)) (j : C(V, X))
    (hjr : ∀ x, j (r x) = x) (f : C(X, sphere (0 : E) 1)) (c : sphere (0 : E) 1) {A : Set X}
    (hA : ∀ a ∈ A, f a = c) : f.HomotopicRel (ContinuousMap.const X c) A := by
  classical
  have hnorm : ∀ w : sphere (0 : E) 1, ‖(w : E)‖ = 1 := fun w ↦ mem_sphere_zero_iff_norm.1 w.2
  obtain ⟨φ, hφ, happrox, -⟩ :=
    (continuous_subtype_val.comp (f.continuous.comp j.continuous) :
      Continuous fun w ↦ (f (j w) : E)).exists_contDiff_approx 1
      continuous_const (ε := fun _ ↦ (1 / 16 : ℝ)) fun _ ↦ by norm_num
  -- a direction near `-c` outside the cone over the image of the approximation
  obtain ⟨q, hq, hqc⟩ := ((show ContDiff ℝ 1 fun p : V × ℝ ↦ p.2 • φ p.1 from
      contDiff_snd.smul ((hφ.of_le le_rfl).comp contDiff_fst)).dense_compl_range_of_finrank_lt_finrank
      (by simpa using hVE)).exists_dist_lt (-(c : E)) (show (0 : ℝ) < 1 / 4 by norm_num)
  rw [dist_eq_norm, norm_sub_rev, sub_neg_eq_add] at hqc
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp [hnorm] at hqc
    norm_num at hqc
  let u : sphere (0 : E) 1 := unitSphereRetraction E ⟨q, hq0⟩
  have huc : 3 / 2 ≤ ‖(u : E) - c‖ := by
    have h1 := dist_unit_smul_le hq0 (c := -(c : E)) (by simp [hnorm])
    simp only [sub_neg_eq_add] at h1
    have h2 : ‖(c : E) + c‖ = 2 := by rw [← two_smul ℝ, norm_smul, hnorm]; norm_num
    have h3 := norm_sub_norm_le ((c : E) + c) ((u : E) + c)
    have h4 : ‖((c : E) + c) - ((u : E) + c)‖ = ‖(u : E) - c‖ := by
      rw [norm_sub_rev]; congr 1; abel
    have h5 : ‖(u : E) + c‖ < 1 / 2 := lt_of_le_of_lt h1 (by linarith)
    linarith
  -- the push of `f` off `u`
  let μ : C(X, ℝ) := ⟨fun x ↦ min 1 (4 * ‖(f x : E) - c‖), by fun_prop⟩
  have hμ : ∀ x, μ x ∈ Icc (0 : ℝ) 1 := fun x ↦
    ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
  have hmix : ∀ x (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      ‖(1 - t) • (f x : E) + t • φ (r x) - f x‖ ≤ 1 / 16 := fun x t ht ↦ by
    have := happrox (r x)
    simp only [Function.comp_apply, hjr, dist_eq_norm] at this
    rw [show (1 - t) • (f x : E) + t • φ (r x) - f x = t • (φ (r x) - f x) by module, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans this.le
  have hne : ∀ x (t : ℝ), t ∈ Icc (0 : ℝ) 1 → (1 - t) • (f x : E) + t • φ (r x) ≠ 0 := by
    intro x t ht h
    have := hmix x t ht
    rw [h, zero_sub, norm_neg, hnorm] at this
    norm_num at this
  have hprod : ∀ (p : I × X), (p.1 : ℝ) * μ p.2 ∈ Icc (0 : ℝ) 1 := fun p ↦
    ⟨mul_nonneg p.1.2.1 (hμ p.2).1, mul_le_one₀ p.1.2.2 (hμ p.2).1 (hμ p.2).2⟩
  let K : C(I × X, sphere (0 : E) 1) :=
    ⟨fun p ↦ unitSphereRetraction E ⟨_, hne p.2 _ (hprod p)⟩, (unitSphereRetraction E).continuous.comp
      (Continuous.subtype_mk (((continuous_const.sub
          ((continuous_subtype_val.comp continuous_fst).mul (μ.continuous.comp continuous_snd))).smul
        (continuous_subtype_val.comp (f.continuous.comp continuous_snd))).add
        (((continuous_subtype_val.comp continuous_fst).mul (μ.continuous.comp continuous_snd)).smul
          (hφ.continuous.comp (r.continuous.comp continuous_snd)))) _)⟩
  have hK0 : ∀ p : I × X, (p.1 : ℝ) * μ p.2 = 0 → K p = f p.2 := fun p hp ↦ by
    ext; simp [K, hp, hnorm]
  let h : C(X, sphere (0 : E) 1) := K.comp ((ContinuousMap.const X 1).prodMk (ContinuousMap.id X))
  have hAμ : ∀ a ∈ A, μ a = 0 := fun a ha ↦ by simp [μ, hA a ha]
  have hfh : f.HomotopicRel h A := ⟨{
    toContinuousMap := K
    map_zero_left := fun x ↦ hK0 (0, x) (by simp)
    map_one_left := fun x ↦ rfl
    prop' := fun t a ha ↦ hK0 (t, a) (by simp [hAμ a ha]) }⟩
  refine hfh.trans ?_
  have hhA : ∀ a ∈ A, h a = c := fun a ha ↦ (hK0 (1, a) (by simp [hAμ a ha])).trans (hA a ha)
  have hmiss : ∀ x, h x ≠ u := by
    intro x hxu
    set v := (1 - μ x) • (f x : E) + μ x • φ (r x) with hv
    have hhv : (h x : E) = ‖v‖⁻¹ • v := by simp [h, K, hv]
    have hv0 : v ≠ 0 := hne x _ (hμ x)
    rcases lt_or_ge (4 * ‖(f x : E) - c‖) 1 with hlt | hge
    · have h1 : ‖(f x : E) - c‖ < 1 / 4 := by linarith
      have h2 := dist_unit_smul_le hv0 (hnorm c)
      have h3 := hmix x _ (hμ x)
      have h4 := norm_sub_le_norm_sub_add_norm_sub v (f x : E) c
      rw [← hhv, hxu] at h2
      rw [← hv] at h3
      linarith
    · have hμ1 : μ x = 1 := min_eq_left hge
      refine hq ⟨(r x, ‖q‖ * ‖v‖⁻¹), ?_⟩
      have h1 : (u : E) = ‖q‖⁻¹ • q := rfl
      rw [← hxu, hhv] at h1
      have h2 : v = φ (r x) := by simp [hv, hμ1]
      rw [h2] at h1
      simp only [h2]
      rw [mul_smul, h1, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hq0), one_smul]
  -- the straight homotopy in the stereographic projection from `u`
  let s := stereographic (v := (u : E)) (hnorm u)
  have hsrc : ∀ w : sphere (0 : E) 1, w ≠ u → w ∈ s.source := fun w hw ↦ by
    simpa [s, stereographic_source] using hw
  have hcu : c ≠ u := fun hcu ↦ by rw [hcu, sub_self, norm_zero] at huc; norm_num at huc
  have hsc : Continuous s.symm := by
    rw [← continuousOn_univ, ← stereographic_target (v := (u : E)) (hnorm u)]
    exact s.continuousOn_symm
  refine ⟨{
    toFun := fun p ↦ s.symm ((1 - (p.1 : ℝ)) • s (h p.2) + (p.1 : ℝ) • s c)
    continuous_toFun := hsc.comp (((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).smul
      ((s.continuousOn.comp_continuous h.continuous fun x ↦ hsrc _ (hmiss x)).comp
        continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).smul continuous_const))
    map_zero_left := fun x ↦ by simpa using s.left_inv (hsrc _ (hmiss x))
    map_one_left := fun x ↦ by simpa using s.left_inv (hsrc _ hcu)
    prop' := fun t a ha ↦ by
      simp only [ContinuousMap.coe_mk, hhA a ha, ← add_smul, sub_add_cancel, one_smul]
      exact s.left_inv (hsrc _ hcu) }⟩

/-- Generalised loops of dimension less than `n` in the `n`-sphere are null-homotopic. -/
theorem genLoop_homotopic_const {N : Type*} [Fintype N] (hN : Fintype.card N + 1 < Module.finrank ℝ E)
    {c : sphere (0 : E) 1} (p : GenLoop N (sphere (0 : E) 1) c) :
    GenLoop.Homotopic p GenLoop.const :=
  homotopicRel_const_of_finrank_lt (V := N → ℝ) (by simpa using hN)
    ⟨fun x i ↦ (x i : ℝ), by fun_prop⟩
    ⟨fun v i ↦ Set.projIcc 0 1 zero_le_one (v i),
      continuous_pi fun i ↦ continuous_projIcc.comp (continuous_apply i)⟩
    (fun x ↦ funext fun i ↦ Set.projIcc_val zero_le_one (x i)) p.1 c p.2

/-- `π_k` of the `n`-sphere is trivial for `k < n`. -/
theorem subsingleton_homotopyGroup_sphere {k : ℕ} (hk : k + 1 < Module.finrank ℝ E)
    (c : sphere (0 : E) 1) : Subsingleton (HomotopyGroup (Fin k) (sphere (0 : E) 1) c) :=
  ⟨fun a b ↦ Quotient.inductionOn₂ a b fun p q ↦ Quotient.sound
    ((genLoop_homotopic_const (by simpa using hk) p).trans
      (genLoop_homotopic_const (by simpa using hk) q).symm)⟩

/-- A sphere of dimension at least two is simply connected. -/
theorem simplyConnectedSpace_sphere (hE : 2 < Module.finrank ℝ E) :
    SimplyConnectedSpace (sphere (0 : E) 1) := by
  refine simply_connected_iff_loops_nullhomotopic.2
    ⟨isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ 0 zero_le_one),
      fun c γ ↦ ?_⟩
  · rw [← Module.finrank_eq_rank]; exact_mod_cast one_lt_two.trans hE
  · exact homotopicRel_const_of_finrank_lt (V := ℝ) (by simpa using hE)
      ⟨fun x : I ↦ (x : ℝ), continuous_subtype_val⟩ ⟨_, continuous_projIcc (h := zero_le_one)⟩
      (fun x ↦ Set.projIcc_val zero_le_one x) γ.toContinuousMap c (by simp)

/-- The collapse of the boundary of the cube gives a map onto the sphere of the same dimension that
identifies only points of the boundary. -/
lemma exists_cube_collapse (n : ℕ) [NeZero n] :
    ∃ c : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ∃ q : GenLoop (Fin n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) c,
        Function.Surjective q ∧ ∀ x y, q x = q y → x = y ∨
          (x ∈ Cube.boundary (Fin n) ∧ y ∈ Cube.boundary (Fin n)) := by
  classical
  let U : Set (I^(Fin n)) := (Cube.boundary (Fin n))ᶜ
  have hU : ∀ x : I^(Fin n), x ∈ U ↔ ∀ i, 2 * (x i : ℝ) - 1 ∈ Ioo (-1 : ℝ) 1 := by
    intro x
    simp only [U, Cube.boundary, mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_or, mem_Ioo,
      ← Set.Icc.coe_eq_zero, ← Set.Icc.coe_eq_one]
    refine forall_congr' fun i ↦ ⟨fun ⟨h0, h1⟩ ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
    · have := (x i).2.1.lt_of_ne' h0
      have := (x i).2.2.lt_of_ne h1
      constructor <;> linarith
    all_goals intro h'; rw [h'] at h; norm_num at h
  have hopen : IsOpen U := by
    rw [show U = ⋂ i, (fun x : I^(Fin n) ↦ 2 * (x i : ℝ) - 1) ⁻¹' Ioo (-1) 1 by ext; simp [hU]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (by fun_prop)
  let θ := (orderIsoIooNegOneOne ℝ).toHomeomorph
  let a : U → Fin n → ℝ := fun x i ↦ θ.symm ⟨_, (hU x).1 x.2 i⟩
  have hamem : ∀ (v : Fin n → ℝ) i, ((θ (v i) : ℝ) + 1) / 2 ∈ I := fun v i ↦ by
    obtain ⟨h0, h1⟩ := (θ (v i)).2
    constructor <;> linarith
  let a' : (Fin n → ℝ) → U := fun v ↦ ⟨fun i ↦ ⟨_, hamem v i⟩, (hU _).2 fun i ↦ by
    simp [mul_div_cancel₀]⟩
  let e : U ≃ₜ (Fin n → ℝ) :=
    { toFun := a
      invFun := a'
      left_inv := fun x ↦ by ext i; simp [a, a']
      right_inv := fun v ↦ by
        funext i
        simp only [a, a', mul_div_cancel₀ _ (two_ne_zero' ℝ), add_sub_cancel_right]
        exact θ.symm_apply_apply _
      continuous_toFun := continuous_pi fun i ↦
        θ.symm.continuous.comp (Continuous.subtype_mk ((continuous_const.mul (continuous_subtype_val.comp
          ((continuous_apply i).comp continuous_subtype_val))).sub continuous_const) _)
      continuous_invFun := (continuous_pi fun i ↦ (((continuous_subtype_val.comp
        (θ.continuous.comp (continuous_apply i))).add continuous_const).div_const 2).subtype_mk _
        ).subtype_mk _ }
  let h : OnePoint (Fin n → ℝ) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    onePointEquivSphereOfFinrankEq (by simp)
  let q : (I^(Fin n)) → OnePoint (Fin n → ℝ) :=
    fun x ↦ if hx : x ∈ U then (e ⟨x, hx⟩ : OnePoint (Fin n → ℝ)) else OnePoint.infty
  have hqU : ∀ x : U, q x = (e x : OnePoint (Fin n → ℝ)) := fun x ↦ dif_pos x.2
  have hqc : Continuous q := by
    refine continuous_def.2 fun s hs ↦ ?_
    rw [OnePoint.isOpen_def] at hs
    by_cases hinf : OnePoint.infty ∈ s
    · have : q ⁻¹' s = ((fun v ↦ (e.symm v : I^(Fin n))) '' ((↑) ⁻¹' s)ᶜ)ᶜ := by
        ext x
        by_cases hx : x ∈ U
        · simp only [mem_preimage, hqU ⟨x, hx⟩, mem_compl_iff, mem_image, not_exists, not_and]
          refine ⟨fun h v hv hvx ↦ hv ?_, fun h ↦ by_contra fun h' ↦ h (e ⟨x, hx⟩) h' (by simp)⟩
          rwa [show v = e ⟨x, hx⟩ by
            rw [← e.symm_apply_eq.1 (Subtype.ext (a2 := ⟨x, hx⟩) hvx)]]
        · simp only [mem_preimage, q, dif_neg hx, hinf, mem_compl_iff, true_iff]
          rintro ⟨v, -, rfl⟩
          exact hx (e.symm v).2
      rw [this]
      exact ((hs.1 hinf).image
        (continuous_subtype_val.comp e.symm.continuous)).isClosed.isOpen_compl
    · have : q ⁻¹' s = Subtype.val '' ((fun x : U ↦ (e x : OnePoint (Fin n → ℝ))) ⁻¹' s) := by
        ext x
        by_cases hx : x ∈ U <;> simp [q, hx, hinf]
      rw [this]
      exact hopen.isOpenMap_subtype_val _ (hs.2.preimage e.continuous)
  have hbd : ∀ x ∈ Cube.boundary (Fin n), q x = OnePoint.infty := fun x hx ↦ dif_neg (fun h ↦ h hx)
  refine ⟨h OnePoint.infty, ⟨⟨h ∘ q, h.continuous.comp hqc⟩, fun x hx ↦ congrArg h (hbd x hx)⟩,
    fun z ↦ ?_, fun x y hxy ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := h.surjective z
    induction w using OnePoint.rec with
    | infty =>
      refine ⟨fun _ ↦ 0, congrArg h (hbd _ ⟨0, Or.inl rfl⟩)⟩
    | coe v => exact ⟨_, congrArg h ((hqU (e.symm v)).trans (by simp))⟩
  · replace hxy : q x = q y := h.injective hxy
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
    · simp only [q, dif_pos hx, dif_pos hy, OnePoint.coe_eq_coe] at hxy
      exact Or.inl (congrArg Subtype.val (e.injective hxy) :)
    · simp [q, hx, hy] at hxy
    · simp [q, hx, hy] at hxy
    · exact Or.inr ⟨not_not.1 hx, not_not.1 hy⟩

/-- `π_n` of the `n`-sphere is not trivial. -/
theorem exists_nontrivial_homotopyGroup_sphere (n : ℕ) [NeZero n] :
    ∃ c : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      Nontrivial (HomotopyGroup (Fin n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) c) := by
  obtain ⟨c, q, hsurj, hinj⟩ := exists_cube_collapse n
  refine ⟨c, ⟨⟨Quotient.mk _ q, Quotient.mk _ GenLoop.const, fun h ↦ ?_⟩⟩⟩
  obtain ⟨H⟩ := Quotient.exact h
  apply not_nullhomotopic_id_sphere (E := EuclideanSpace ℝ (Fin (n + 1)))
  refine ⟨c, ?_⟩
  let Q : C(I × (I^(Fin n)), I × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    ⟨fun p ↦ (p.1, q p.2), by fun_prop⟩
  have hQ : Topology.IsQuotientMap Q :=
    Topology.IsQuotientMap.of_surjective_continuous
      (fun p ↦ by obtain ⟨x, hx⟩ := hsurj p.2; exact ⟨(p.1, x), Prod.ext rfl hx⟩) Q.continuous
  have hfac : Function.FactorsThrough H.toContinuousMap Q := by
    rintro ⟨t, x⟩ ⟨t', y⟩ hxy
    obtain ⟨rfl, hq⟩ : t = t' ∧ q x = q y := Prod.ext_iff.1 hxy
    rcases hinj x y hq with rfl | ⟨hx, hy⟩
    · rfl
    · exact (H.eq_fst t hx).trans ((hq.trans (H.eq_fst t hy).symm))
  refine ⟨{ toContinuousMap := hQ.lift H.toContinuousMap hfac
            map_zero_left := fun z ↦ ?_
            map_one_left := fun z ↦ ?_ }⟩
  all_goals
    obtain ⟨x, rfl⟩ := hsurj z
  · exact (ContinuousMap.congr_fun (hQ.lift_comp H.toContinuousMap hfac) (0, x)).trans (H.apply_zero x)
  · exact (ContinuousMap.congr_fun (hQ.lift_comp H.toContinuousMap hfac) (1, x)).trans (H.apply_one x)

end Canon
