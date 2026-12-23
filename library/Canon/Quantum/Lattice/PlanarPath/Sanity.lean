import Canon.Lemmas.Quantum.Lattice.PlanarModel
import Canon.Lemmas.Quantum.Lattice.TracialState
import Canon.Lemmas.Quantum.Lattice.TwoDim.PathConcat
import Canon.Lemmas.Quantum.Lattice.TwoDim.PlanarCone
import Canon.Quantum.Lattice.PlanarPath

/-!
# Tests for gapped paths on the square lattice

* Below a right angle a cone is `|y| ≤ tan θ |x|`; the cones grow strictly and at a right angle give
  the whole lattice. The cone at `π/4` contains the diagonals and the first axis and misses
  `![0, 1]` and `![1, 2]`; the cone at `π/3` contains `![2, 3]` and misses `![1, 2]`.
* Automorphisms of a region: the identity, every automorphism for all sites, on-site actions and
  their composites; the flip of a site outside the region is none.
* The trace expectation exists, is unique, keeps the operators of its volume and kills traceless
  ones outside it; the norm `‖·‖_f` is the norm inside the square of side `3`, gains `1 / f 1` for
  `σ^z` at `![2, 0]`, and can be infinite.
* Growing one-site fields and the rotation of one spin are gapped paths; the zero interaction,
  the classical Ising one with its two ground states, and a family without uniform
  difference quotients are not.
* Short-range entanglement is equivalence to any one trivial interaction, also together with a
  symmetry; a trivial interaction has a product ground state and is short-range entangled.
* One-site fields are short-range entangled, the zero and the Ising interaction and a field of
  infinite range are not.
-/

namespace Quantum.Lattice.PlanarPathSanity

open Filter Topology Set
open scoped ENNReal ComplexOrder
open PlanarModel

/-! ### Cones -/

/-- Below a right angle the cone is the source's `|y| ≤ tan θ |x|`. -/
theorem mem_cone_iff_tan {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (p : Fin 2 → ℤ) :
    p ∈ planarCone θ ↔ |(p 1 : ℝ)| ≤ Real.tan θ * |(p 0 : ℝ)| :=
  mem_planarCone_iff (by linarith [Real.pi_pos]) h1

/-- The cone at `π/4` is `|y| ≤ |x|`. -/
theorem mem_cone_pi_div_four (p : Fin 2 → ℤ) : p ∈ planarCone (Real.pi / 4) ↔ |p 1| ≤ |p 0| := by
  rw [mem_planarCone_iff (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    Real.tan_pi_div_four, one_mul]
  norm_cast

/-- The diagonals and the axis belong to it, `![0, 1]` and `![1, 2]` do not. -/
theorem cone_pi_div_four :
    (![1, 1] : Fin 2 → ℤ) ∈ planarCone (Real.pi / 4) ∧
      (![-1, 1] : Fin 2 → ℤ) ∈ planarCone (Real.pi / 4) ∧
      (![1, -1] : Fin 2 → ℤ) ∈ planarCone (Real.pi / 4) ∧
      (![-2, 0] : Fin 2 → ℤ) ∈ planarCone (Real.pi / 4) ∧
      (![0, 1] : Fin 2 → ℤ) ∉ planarCone (Real.pi / 4) ∧
      (![1, 2] : Fin 2 → ℤ) ∉ planarCone (Real.pi / 4) := by
  simp [mem_cone_pi_div_four]

/-- Off the first axis no site is in the degenerate cone at angle zero. -/
theorem cone_zero : (![0, 1] : Fin 2 → ℤ) ∉ planarCone 0 := by
  simp [planarCone]

/-- Every cone contains the first axis and the origin, and no other site of the second one. -/
theorem cone_axes {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (k : ℤ) :
    (![k, 0] : Fin 2 → ℤ) ∈ planarCone θ ∧ ((![0, k] : Fin 2 → ℤ) ∈ planarCone θ ↔ k = 0) := by
  have := Real.tan_pos_of_pos_of_lt_pi_div_two h0 h1
  refine ⟨(mem_cone_iff_tan h0 h1 _).2 ?_, ?_⟩
  · simp
    positivity
  · rw [mem_cone_iff_tan h0 h1]
    simp

/-- At `π/3`, where the slope is `√3`, the site `![2, 3]` is inside and `![1, 2]` is outside. -/
theorem cone_pi_div_three :
    (![2, 3] : Fin 2 → ℤ) ∈ planarCone (Real.pi / 3) ∧
      (![1, 2] : Fin 2 → ℤ) ∉ planarCone (Real.pi / 3) := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hm := fun p : Fin 2 → ℤ =>
    mem_cone_iff_tan (θ := Real.pi / 3) (by positivity) (by linarith [Real.pi_pos]) p
  simp only [Real.tan_pi_div_three] at hm
  refine ⟨(hm _).2 ?_, fun h => ?_⟩
  · simp
    nlinarith [Real.sqrt_nonneg 3]
  · have := (hm _).1 h
    simp at this
    nlinarith

/-- The cones grow with the angle. -/
theorem cone_mono {θ₁ θ₂ : ℝ} (h0 : 0 < θ₁) (h : θ₁ ≤ θ₂) (h1 : θ₂ < Real.pi / 2) :
    planarCone θ₁ ⊆ planarCone θ₂ :=
  planarCone_mono (by linarith [Real.pi_pos]) h h1

/-- They grow strictly: every `C_{(θ₁, θ₂]}` has a site. -/
theorem cone_strictMono {θ₁ θ₂ : ℝ} (h0 : 0 < θ₁) (h : θ₁ < θ₂) (h1 : θ₂ < Real.pi / 2) :
    (planarCone θ₂ \ planarCone θ₁).Nonempty :=
  Set.nonempty_of_ssubset (planarCone_ssubset h0.le h h1)

/-- The cone of a right angle is the lattice, so `C_{(θ, π/2]}` is the complement of `C_θ`. -/
theorem cone_pi_div_two (θ : ℝ) :
    planarCone (Real.pi / 2) = Set.univ ∧
      planarCone (Real.pi / 2) \ planarCone θ = (planarCone θ)ᶜ := by
  simp [planarCone_pi_div_two, Set.compl_eq_univ_sdiff]

/-- Together the cones below a right angle hold the origin and the sites off the second axis. -/
theorem cone_iUnion :
    ⋃ θ ∈ Set.Ioo 0 (Real.pi / 2), planarCone θ = {p : Fin 2 → ℤ | p 0 ≠ 0 ∨ p = 0} :=
  iUnion_planarCone

/-! ### Automorphisms of regions -/

section region

variable {V : Type*} [DecidableEq V] {n : ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}

/-- The identity is an automorphism of every region. -/
theorem isAutOn_refl (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (Γ : Set V) :
    hι.IsAutOn Γ (StarAlgEquiv.refl ℂ A) :=
  ⟨Set.image_id _, fun _ _ => rfl⟩

/-- Composites and inverses of automorphisms of a region are ones. -/
theorem isAutOn_trans {hι : IsQuasiLocalAlgebra (fun _ => n) ι} {Γ : Set V} {e f : A ≃⋆ₐ[ℂ] A}
    (he : hι.IsAutOn Γ e) (hf : hι.IsAutOn Γ f) :
    hι.IsAutOn Γ (e.trans f) ∧ hι.IsAutOn Γ e.symm := by
  refine ⟨⟨?_, fun a ha => (congrArg f (he.2 a ha)).trans (hf.2 a ha)⟩, ?_, fun a ha => ?_⟩
  · rw [StarAlgEquiv.coe_trans, Set.image_comp, he.1, hf.1]
  · conv_lhs => rw [← he.1, Set.image_image]
    simp
  · conv_lhs => rw [← he.2 a ha]
    exact e.symm_apply_apply a

/-- An on-site action on a region is one of the region. -/
theorem isAutOn_action {hι : IsQuasiLocalAlgebra (fun _ => n) ι} {G : Type*} [Group G]
    {U : G →* Matrix.unitaryGroup (Fin n) ℂ} {Γ : Set V} {β : G → A ≃⋆ₐ[ℂ] A}
    (hβ : hι.IsOnSiteAction U Γ β) (g : G) : hι.IsAutOn Γ (β g) := by
  classical
  refine ⟨hβ.image_regionAlgebra g Γ, fun a ha => ?_⟩
  refine (isClosed_eq (StarAlgEquiv.isometry (β g)).continuous continuous_id).closure_subset_iff.2
    ?_ (Metric.mem_closure_iff.2 fun ε hε => ?_ :
      a ∈ closure {x | ∃ (X : Finset V) (b : VolumeOp (fun _ => n) X),
        (X : Set V) ⊆ Γᶜ ∧ ι X b = x})
  · rintro _ ⟨X, b, hX, rfl⟩
    show β g (ι X b) = ι X b
    rw [hβ]
    simp only [fun x : X => show (x : V) ∉ Γ from hX x.2, if_false, productOp_one, star_one,
      one_mul, mul_one]
  · obtain ⟨X, b, hX, hb⟩ := hι.exists_norm_sub_apply_lt ha hε
    exact ⟨_, ⟨X, b, hX, rfl⟩, by rwa [dist_eq_norm]⟩

end region

variable {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}

/-- The flip of every site is an automorphism of all sites, not of a region missing one of
them. -/
theorem isAutOn_univ_not (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) {Γ : Set (Fin 2 → ℤ)}
    {p : Fin 2 → ℤ} (hp : p ∉ Γ) :
    ∃ e : A ≃⋆ₐ[ℂ] A, hι.IsAutOn Set.univ e ∧ ¬ hι.IsAutOn Γ e := by
  classical
  obtain ⟨hs, hst, hc⟩ := sx_mul
  obtain ⟨e, he⟩ := hι.exists_siteAut fun _ =>
    ⟨sx, Unitary.mem_iff.2 ⟨by rw [hst, hs], by rw [hst, hs]⟩⟩
  refine ⟨e, ⟨?_, fun a ha => ?_⟩, fun h => ?_⟩
  · have : (hι.regionAlgebra Set.univ : Set A) = Set.univ :=
      Set.eq_univ_of_forall fun a => (hι.isClosed_regionAlgebra _).closure_subset_iff.2
        (Set.iUnion_subset fun X => Set.range_subset_iff.2
          fun x => hι.apply_mem_regionAlgebra (Set.subset_univ _) x) (hι.dense a)
    rw [this, Set.image_univ, Set.range_eq_univ.2 (EquivLike.surjective e)]
  · rw [Set.compl_univ] at ha
    refine (isClosed_eq (StarAlgEquiv.isometry e).continuous continuous_id).closure_subset_iff.2
      ?_ (Metric.mem_closure_iff.2 fun ε hε => ?_ :
        a ∈ closure {x | ∃ b : VolumeOp (fun _ => 2) (∅ : Finset (Fin 2 → ℤ)), ι ∅ b = x})
    · rintro _ ⟨b, rfl⟩
      show e (ι ∅ b) = ι ∅ b
      have h0 : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
          productOp (d := fun _ => 2) (fun _ : (∅ : Finset (Fin 2 → ℤ)) => M) = 1 := fun M =>
        (congrArg productOp (funext fun x => absurd x.2 (Finset.notMem_empty _))).trans
          productOp_one
      rw [he]
      simp [h0]
    · obtain ⟨X, b, hX, hb⟩ := hι.exists_norm_sub_apply_lt ha hε
      obtain rfl : X = ∅ := Finset.coe_eq_empty.1 (Set.subset_empty_iff.1 hX)
      exact ⟨_, ⟨b, rfl⟩, by rwa [dist_eq_norm]⟩
  · have h1 := h.2 _ (hι.apply_mem_regionAlgebra (X := {p})
      (by simpa using hp) (productOp fun _ => sz))
    rw [he, star_productOp, productOp_mul, productOp_mul] at h1
    simp only [hst, hc] at h1
    change atSite ι p (-sz) = atSite ι p sz at h1
    rw [atSite_neg, neg_eq_iff_add_eq_zero, ← two_smul ℂ, smul_eq_zero] at h1
    have := norm_sz hι p
    rw [h1.resolve_left two_ne_zero, norm_zero] at this
    exact zero_ne_one this

/-! ### Trace expectations and the norms -/

/-- The square `[-N, N]²`. -/
noncomputable def square (N : ℕ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(N : ℤ)) N

theorem mem_square {N : ℕ} {p : Fin 2 → ℤ} :
    p ∈ square N ↔ (-(N : ℤ) ≤ p 0 ∧ p 0 ≤ N) ∧ (-(N : ℤ) ≤ p 1 ∧ p 1 ≤ N) := by
  simp [square]

/-- There is exactly one trace expectation. -/
theorem existsUnique_traceExpectation (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
    (X : Finset (Fin 2 → ℤ)) (a : A) : ∃! b, hι.IsTraceExpectation X a b := by
  obtain ⟨b, hb⟩ := hι.exists_tracial_image X a
  refine ⟨ι X b, ⟨⟨b, rfl⟩, hb⟩, ?_⟩
  rintro _ ⟨⟨b', rfl⟩, h⟩
  exact congrArg (ι X) (hι.tracial_image_unique fun τ hτ hc c =>
    (h τ hτ hc c).trans (hb τ hτ hc c).symm)

/-- An element of the volume is its own expectation. -/
theorem isTraceExpectation_self (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) {X Y : Finset (Fin 2 → ℤ)}
    (h : X ⊆ Y) (a : VolumeOp (fun _ => 2) X) : hι.IsTraceExpectation Y (ι X a) (ι X a) :=
  ⟨⟨includeOp h a, hι.apply_includeOp h a⟩, fun _ _ _ _ => rfl⟩

/-- A scalar is its own expectation, onto no site as well. -/
theorem isTraceExpectation_scalar (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
    (X : Finset (Fin 2 → ℤ)) (z : ℂ) : hι.IsTraceExpectation X (z • 1) (z • 1) :=
  ⟨⟨z • 1, by rw [map_smul, map_one]⟩, fun _ _ _ _ => rfl⟩

/-- A traceless operator outside the volume has expectation zero. -/
theorem isTraceExpectation_sz (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) {X : Finset (Fin 2 → ℤ)}
    {p : Fin 2 → ℤ} (hp : p ∉ X) : hι.IsTraceExpectation X (atSite ι p sz) 0 := by
  refine ⟨⟨0, map_zero _⟩, fun τ _ hc c => ?_⟩
  obtain ⟨hs, -, hxz⟩ := sx_mul
  have hu : atSite ι p sx * atSite ι p sx = 1 := by rw [atSite_mul, hs, atSite_one]
  have hcomm : Commute (ι X c) (atSite ι p sx) :=
    hι.commute_apply (Finset.disjoint_singleton_right.2 hp) _ _
  have h2 : τ (atSite ι p sz * ι X c) = -τ (atSite ι p sz * ι X c) := calc
    τ (atSite ι p sz * ι X c) = τ (atSite ι p sx * (atSite ι p sx * (atSite ι p sz * ι X c))) := by
      rw [← mul_assoc (atSite ι p sx), hu, one_mul]
    _ = τ (atSite ι p sx * atSite ι p sz * atSite ι p sx * ι X c) := by
      rw [hc]; simp only [mul_assoc, hcomm.eq]
    _ = -τ (atSite ι p sz * ι X c) := by
      rw [atSite_mul, atSite_mul, hxz, atSite_neg, neg_mul, map_neg]
  rw [zero_mul, map_zero]
  exact (self_eq_neg.1 h2).symm

/-- The norm is at least the norm. -/
theorem norm_le_tailNorm (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) {f : ℝ → ℝ} {a : A}
    (h : hι.tailNorm f a < ⊤) : ‖a‖ ≤ (hι.tailNorm f a).toReal := by
  rw [← ENNReal.toReal_ofReal (norm_nonneg a)]
  exact ENNReal.toReal_mono h.ne le_self_add

/-- Inside the square of side `3`, and for scalars, it is the norm. -/
theorem tailNorm_of_subset (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (f : ℝ → ℝ)
    {X : Finset (Fin 2 → ℤ)} (hX : X ⊆ square 1) (a : VolumeOp (fun _ => 2) X) :
    hι.tailNorm f (ι X a) = ENNReal.ofReal ‖ι X a‖ := by
  refine le_antisymm (add_le_of_le_of_nonpos le_rfl ?_) le_self_add
  simp only [iSup_le_iff]
  intro N b hN hb
  have hsub : X ⊆ square N := hX.trans fun p hp => by
    rw [mem_square] at hp ⊢
    omega
  obtain rfl := (existsUnique_traceExpectation hι _ _).unique hb (isTraceExpectation_self hι hsub a)
  simp

/-- The scalars are in every domain. -/
theorem tailNorm_scalar (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (f : ℝ → ℝ) (z : ℂ) :
    hι.tailNorm f (z • 1) = ENNReal.ofReal ‖(z • 1 : A)‖ := by
  simpa using tailNorm_of_subset hι f (Finset.empty_subset _) (z • 1)

/-- A unit operator at `![2, 0]` is `1 / f 1` away from the first square and inside the others. -/
theorem tailNorm_sz (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (f : ℝ → ℝ) :
    hι.tailNorm f (atSite ι ![2, 0] sz) = ENNReal.ofReal 1 + ENNReal.ofReal (1 / f 1) := by
  have h1 := norm_sz hι ![2, 0]
  rw [IsQuasiLocalAlgebra.tailNorm, h1]
  congr 1
  refine le_antisymm ?_ ?_
  · simp only [iSup_le_iff]
    intro N b hN hb
    rcases eq_or_lt_of_le hN with rfl | hN
    · obtain rfl := (existsUnique_traceExpectation hι _ _).unique hb
        (isTraceExpectation_sz hι (by simp))
      simp [h1]
    · have hsub : ({![2, 0]} : Finset (Fin 2 → ℤ)) ⊆ square N := by
        rw [Finset.singleton_subset_iff, mem_square]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        omega
      obtain rfl := (existsUnique_traceExpectation hι _ _).unique hb
        (isTraceExpectation_self hι hsub _)
      simp [atSite]
  · refine le_iSup_of_le 1 (le_iSup_of_le 0 (le_iSup_of_le le_rfl
      (le_iSup_of_le (isTraceExpectation_sz hι (by simp)) ?_)))
    simp [h1]

/-- Some element is in no domain of a function that decays as `4^{-N}`. -/
theorem exists_tailNorm_eq_top (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ∃ a : A, hι.tailNorm (fun t => ((4 : ℝ) ^ t)⁻¹) a = ⊤ := by
  obtain ⟨ω, hω⟩ := exists_isVacuum hι
  set z : ℕ → A := fun k => ((1 / 2 : ℂ) ^ k) • atSite ι ![(k : ℤ) + 1, 0] sz with hz
  have hs : Summable z := Summable.of_norm_bounded (summable_geometric_two) fun k => by
    simp [hz, norm_smul, norm_sz hι]
  refine ⟨∑' k, z k, eq_top_iff.2 (ENNReal.le_of_forall_nnreal_lt fun r _ => ?_)⟩
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (r : ℝ) (show (1 : ℝ) < 2 by norm_num)
  have hb : hι.IsTraceExpectation (square (N + 1)) (∑' k, z k)
      (∑ k ∈ Finset.range (N + 1), z k) := by
    refine ⟨?_, fun τ hτ hc c => ?_⟩
    · refine ⟨∑ k ∈ (Finset.range (N + 1)).attach, ((1 / 2 : ℂ) ^ (k : ℕ)) •
        includeOp (X := {![((k : ℕ) : ℤ) + 1, 0]}) (by
          have := Finset.mem_range.1 k.2
          rw [Finset.singleton_subset_iff, mem_square]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          omega) (productOp fun _ => sz), ?_⟩
      rw [map_sum, ← Finset.sum_attach (Finset.range (N + 1))]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, hι.apply_includeOp]; rfl
    · have hcont : Continuous τ := IsVacuum.continuous_of_isState hτ
      have h := (hs.hasSum.mul_right (ι (square (N + 1)) c)).map τ hcont
      refine (h.unique ?_).symm
      rw [Finset.sum_mul, map_sum]
      refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
      have hout : (![(k : ℤ) + 1, 0] : Fin 2 → ℤ) ∉ square (N + 1) := by
        have : N + 1 ≤ k := by simpa using hk
        rw [mem_square]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        omega
      show τ (z k * _) = 0
      rw [hz, smul_mul_assoc, map_smul, ← (isTraceExpectation_sz hι hout).2 τ hτ hc c, zero_mul,
        map_zero, smul_zero]
  refine le_trans ?_ (le_add_left (le_iSup_of_le (N + 1) (le_iSup_of_le _ (le_iSup_of_le
    (by omega) (le_iSup_of_le hb le_rfl)))))
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  have hval : ∀ k, ω (z k) = (1 / 2 : ℂ) ^ k := fun k => by
    rw [hz, map_smul, atSite, hω.apply_local, opMatrix_site]
    simp [sz]
  have hsum : ω ((∑' k, z k) - ∑ k ∈ Finset.range (N + 1), z k) = (1 / 2 : ℂ) ^ N := by
    have hc := IsVacuum.continuous_of_isState hω.isState
    rw [map_sub, map_sum, (hs.hasSum.map ω hc).tsum_eq.symm]
    simp only [Function.comp_def, hval]
    rw [tsum_geometric_of_norm_lt_one (by norm_num), geom_sum_eq (by norm_num)]
    field_simp
    ring
  have hle := hω.isState.norm_apply_le ((∑' k, z k) - ∑ k ∈ Finset.range (N + 1), z k)
  rw [hsum, norm_pow] at hle
  norm_num at hle
  simp only [Real.rpow_natCast, div_inv_eq_mul]
  refine le_trans hN.le ?_
  calc (2 : ℝ) ^ N ≤ (1 / 2) ^ N * 4 ^ (N + 1) := by
        rw [pow_succ, ← mul_assoc, ← mul_pow]
        norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa using hle) (by positivity)

/-! ### Paths -/

/-- The field growing from `1` to `2` is a gapped path. -/
theorem isGappedPath_growing (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    hι.IsGappedPath fun s Z => (1 + s) • field Z := by
  obtain ⟨ω, hω⟩ := exists_isVacuum hι
  have hder : ∀ Z, ∀ s ∈ Icc (0 : ℝ) 1,
      derivWithin (fun r : ℝ => (1 + r) • field Z) (Icc 0 1) s = field Z := fun Z s hs => by
    refine HasDerivWithinAt.derivWithin ?_ (uniqueDiffOn_Icc zero_lt_one s hs)
    simpa using (((hasDerivAt_id s).const_add 1).smul_const (field Z)).hasDerivWithinAt
  refine ⟨fun s _ Z => ?_, ⟨1, fun s _ Z h => ?_⟩,
    fun Z => ((contDiff_const.add contDiff_id).smul contDiff_const).contDiffOn,
    ⟨3, fun s hs Z => ?_⟩, fun δ hδ => ⟨1, one_pos, fun Z s _ t ht hst _ => ?_⟩,
    ⟨fun _ => ω, 1, fun s hs => ?_, 1 / 2, by norm_num, 0, fun a _ s _ => ?_⟩⟩
  · rw [← siteTerm_eq_smul (fun _ => 1 + s)]
    exact isSelfAdjoint_diagonalOp Z _
  · rw [field_eq_zero (card_ne_one_of_dist h)]
    exact ContinuousLinearMap.ext fun _ => by simp
  · rw [hder Z s hs, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.1])]
    rcases eq_or_ne Z.card 1 with h | h
    · rw [h, (norm_field Z).2 h]
      push_cast
      linarith [hs.2]
    · rw [field_eq_zero h]
      norm_num
  · rw [hder Z t ht, show (1 + s) • field Z - (1 + t) • field Z = (s - t) • field Z by module,
      smul_smul,
      inv_mul_cancel₀ (sub_ne_zero.2 hst), one_smul, sub_self, norm_zero]
    exact hδ.le
  · have := field_groundState hι hω (c := fun _ => 1 + s) one_pos fun _ => by linarith [hs.1]
    rwa [show siteTerm (fun _ => 1 + s) = fun Z => (1 + s) • field Z from
      funext (siteTerm_eq_smul _)] at this
  · exact ⟨0, hasDerivWithinAt_const s _ (ω a), by simp⟩

/-- The zero interaction ends no path: it has many ground states. -/
theorem not_isGappedPath_zero (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
    {Ψ : ℝ → ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X} (h1 : ∀ X, Ψ 1 X = 0) :
    ¬ hι.IsGappedPath Ψ := fun h => by
  obtain ⟨φ, γ, hgs, -⟩ := h.groundState
  obtain ⟨hg, -⟩ := hgs 1 ⟨zero_le_one, le_rfl⟩
  rw [show Ψ 1 = fun _ => 0 from funext h1] at hg
  obtain ⟨ω, hω⟩ := exists_isVacuum hι
  obtain ⟨τ, ⟨hτ, htc⟩, -⟩ := hι.existsUnique_tracial
  have hgr : ∀ ψ : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState ψ →
      IsGroundState ι (fun _ => (0 : VolumeOp (fun _ => 2) _)) ψ := fun ψ hψ =>
    ⟨hι, hψ, fun Z => by
        rw [IsSelfAdjoint, ← map_zero (Matrix.toEuclideanCLM (𝕜 := ℂ)), ← map_star, star_zero],
      fun X a => ⟨0,
      tendsto_const_nhds.congr fun Λ => by rw [apply_volumeHamiltonian hι]; simp, by simp⟩⟩
  have hu := (hgs 1 ⟨zero_le_one, le_rfl⟩).2
  rw [show Ψ 1 = fun _ => 0 from funext h1] at hu
  have he := LinearMap.congr_fun ((hu ω (hgr ω hω.isState)).trans (hu τ (hgr τ hτ)).symm)
    (atSite ι ![0, 0] sz)
  have hτz := (isTraceExpectation_sz hι (X := ∅) (p := ![0, 0]) (by simp)).2 τ hτ htc 1
  rw [map_one, mul_one, mul_one, map_zero] at hτz
  rw [← hτz, atSite, hω.apply_local, opMatrix_site] at he
  simp [sz] at he

/-- The wiggling fields are no path, though continuously differentiable, bounded with their
derivatives and gapped. -/
theorem not_isGappedPath_wiggle (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ¬ hι.IsGappedPath wiggle := fun h => by
  obtain ⟨ε, hε, hu⟩ := h.uniform (1 / 2) (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (max (Real.pi / ε) Real.pi)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  set m : ℝ := ((k : ℝ) + 1) ^ 2 with hm
  have hm0 : 0 < m := by positivity
  have hle : (k : ℝ) + 1 ≤ m := by rw [hm]; nlinarith
  have hkε := (le_max_left _ _).trans_lt hk
  have hkπ := (le_max_right _ _).trans_lt hk
  have hs1 : Real.pi / m ≤ 1 := by rw [div_le_one hm0]; linarith
  have hsε : Real.pi / m < ε := by
    rw [div_lt_iff₀ hε] at hkε
    rw [div_lt_iff₀ hm0]
    nlinarith
  have hs0 : 0 < Real.pi / m := div_pos Real.pi_pos hm0
  have hval : (fun r : ℝ => wiggle r {![(k : ℤ), 0]}) =
      fun r => (2 + Real.sin (m * r) / m) • field {![(k : ℤ), 0]} := by
    funext r
    simp [wiggle, hm]
  have hd : derivWithin (fun r : ℝ => wiggle r {![(k : ℤ), 0]}) (Icc 0 1) 0 =
      field {![(k : ℤ), 0]} := by
    rw [hval]
    refine HasDerivWithinAt.derivWithin ?_ (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)
    have h := ((((hasDerivAt_id (0 : ℝ)).const_mul m).sin.div_const m).const_add 2).smul_const
      (field {![(k : ℤ), 0]})
    simpa [hm0.ne'] using h.hasDerivWithinAt
  have := hu {![(k : ℤ), 0]} (Real.pi / m) ⟨hs0.le, hs1⟩ 0 ⟨le_rfl, zero_le_one⟩ hs0.ne'
    (by rwa [sub_zero, abs_of_pos hs0])
  rw [hd, congrFun hval, congrFun hval, mul_div_cancel₀ _ hm0.ne', mul_zero, Real.sin_pi,
    Real.sin_zero, sub_self, smul_zero, zero_sub, norm_neg,
    (norm_field _).2 (Finset.card_singleton _)] at this
  norm_num at this

/-- The spread field is no path, having no finite range; its scalars change no ground state. -/
theorem not_isGappedPath_spread (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ¬ hι.IsGappedPath spread := fun h => by
  obtain ⟨R, hR⟩ := h.range
  obtain ⟨k, hk⟩ := exists_nat_gt R
  have hne : (![0, 0] : Fin 2 → ℤ) ≠ ![(k : ℤ) + 1, 0] := by
    simp
    omega
  have h2 := hR 0 ⟨le_rfl, zero_le_one⟩ {![0, 0], ![(k : ℤ) + 1, 0]}
    ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), _, Finset.mem_insert_self _ _, by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      rw [zero_pow two_ne_zero, add_zero, sub_zero,
        Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
      linarith⟩
  rw [spread, field_eq_zero (by rw [Finset.card_pair hne]; norm_num), Finset.card_pair hne,
    if_pos rfl] at h2
  have := congrArg (fun T => opMatrix (d := fun _ => 2) T (fun _ => 0) fun _ => 0) h2
  simp [opMatrix] at this

/-- The Ising interaction ends no path: it has two ground states. -/
theorem not_isGappedPath_ising (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
    {Ψ : ℝ → ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X} (h1 : ∀ X, Ψ 1 X = ising X) :
    ¬ hι.IsGappedPath Ψ := fun h => by
  obtain ⟨ψ, γ, hgs, -⟩ := h.groundState
  have hu := (hgs 1 ⟨zero_le_one, le_rfl⟩).2
  rw [show Ψ 1 = ising from funext h1] at hu
  obtain ⟨ω, φ, hne, -, hω, hφ⟩ := ising_two_groundStates hι
  exact hne ((hu ω hω).trans (hu φ hφ).symm)

/-- The field with one spin rotating is a gapped path along which the ground state moves. -/
theorem isGappedPath_rotated (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    hι.IsGappedPath rotated := by
  obtain ⟨hsa, hr, hc, hb, hu⟩ := rotated_regular hι
  obtain ⟨φ, hφ, hd, -⟩ := rotated_groundStates hι
  refine ⟨fun s _ Z => hsa s Z, ⟨1, fun s _ Z h => hr s Z h⟩, hc, hb, hu,
    ⟨φ, 1, fun s _ => hφ s, 1 / 2, by norm_num, 8, fun a ha s _ => ?_⟩⟩
  obtain ⟨D, hD, hle⟩ := hd a s
  exact ⟨D, hD.hasDerivWithinAt,
    hle.trans (mul_le_mul_of_nonneg_left (norm_le_tailNorm hι ha) (by norm_num))⟩

/-! ### Short-range entanglement -/

section trivialStart

variable {n : ℕ} [NeZero n] {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  (hι : IsQuasiLocalAlgebra (fun _ => n) ι) {h₀ : Matrix (Fin n) (Fin n) ℂ} {e₀ : ℝ}
  (hh₀ : h₀.IsHermitian)
  (he₀ : IsLeast {μ : ℝ | Module.End.HasEigenvalue (Matrix.toLin' h₀) (μ : ℂ)} e₀)
  (h1₀ : Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' h₀) (e₀ : ℂ)) = 1)

include hh₀ he₀ h1₀

/-- The source's notion: with one trivial interaction fixed, being short-range entangled is being
joined to that one by a gapped path. -/
theorem isShortRangeEntangled_iff_fixed (Φ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X) :
    hι.IsShortRangeEntangled Φ ↔
      ∃ Ψ, hι.IsGappedPath Ψ ∧ (∀ X, Ψ 1 X = Φ X) ∧ (∀ x, Ψ 0 {x} = productOp fun _ => h₀) ∧
        ∀ X : Finset (Fin 2 → ℤ), X.card ≠ 1 → Ψ 0 X = 0 :=
  IsQuasiLocalAlgebra.isShortRangeEntangled_iff hh₀ he₀ h1₀

/-- The source's `β`-invariant class: an invariant interaction with a unique gapped ground state,
joined to the fixed trivial interaction by a gapped path that need not be invariant. -/
theorem isShortRangeEntangled_symmetric_iff {G : Type*} (β : G → A ≃⋆ₐ[ℂ] A)
    (Φ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X) :
    (hι.IsShortRangeEntangled Φ ∧ ∀ g X, β g (ι X (Φ X)) = ι X (Φ X)) ↔
      ((∀ g X, β g (ι X (Φ X)) = ι X (Φ X)) ∧
        (∃ ω γ, IsGappedGroundState ι Φ ω γ ∧ ∀ φ, IsGroundState ι Φ φ → φ = ω) ∧
        ∃ Ψ, hι.IsGappedPath Ψ ∧ (∀ X, Ψ 1 X = Φ X) ∧ (∀ x, Ψ 0 {x} = productOp fun _ => h₀) ∧
          ∀ X : Finset (Fin 2 → ℤ), X.card ≠ 1 → Ψ 0 X = 0) := by
  rw [isShortRangeEntangled_iff_fixed hι hh₀ he₀ h1₀ Φ]
  refine ⟨fun ⟨⟨Ψ, hΨ, h1, h0⟩, hβ⟩ => ⟨hβ, ?_, Ψ, hΨ, h1, h0⟩, fun ⟨hβ, _, h⟩ => ⟨h, hβ⟩⟩
  obtain ⟨ω, γ, hω, -⟩ := hΨ.groundState
  rw [← show Ψ 1 = Φ from funext h1]
  exact ⟨ω 1, γ, hω 1 ⟨zero_le_one, le_rfl⟩⟩

/-- A trivial interaction is short-range entangled. -/
theorem isShortRangeEntangled_trivial {Φ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X}
    (hsite : ∀ x, Φ {x} = productOp fun _ => h₀)
    (hzero : ∀ X : Finset (Fin 2 → ℤ), X.card ≠ 1 → Φ X = 0) : hι.IsShortRangeEntangled Φ := by
  obtain ⟨Ψ, hΨ, h0, h1, hz⟩ := hι.exists_isGappedPath_onSite hh₀ hh₀ he₀ he₀ h1₀ h1₀
  refine ⟨h₀, e₀, Ψ, hh₀, he₀, h1₀, hΨ, fun X => ?_, h0, hz 0⟩
  by_cases hX : X.card = 1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hX
    rw [h1, hsite]
  · rw [hz 1 X hX, hzero X hX]

/-- Its ground state is pure and has product form. -/
theorem trivial_groundState_product {Φ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X}
    (hsite : ∀ x, Φ {x} = productOp fun _ => h₀)
    (hzero : ∀ X : Finset (Fin 2 → ℤ), X.card ≠ 1 → Φ X = 0) {ω : A →ₗ[ℂ] ℂ}
    (hω : IsGroundState ι Φ ω) :
    CStarAlgebra.IsPureState ω ∧ ∀ Γ : Set (Fin 2 → ℤ), ∀ a ∈ hι.regionAlgebra Γ,
      ∀ b ∈ hι.regionAlgebra Γᶜ, ω (a * b) = ω a * ω b := by
  obtain ⟨i, hi⟩ := hh₀.exists_forall_eigenvalues_lt he₀ h1₀
  obtain ⟨w, e, he, rfl⟩ := hh₀.exists_diagonal_lowest_zero hi
  exact hω.isPureState_and_product (fun X hX => hzero X (by omega)) w e he hsite

end trivialStart

/-- The eigenvalues of `diag (0, 1)` are not negative and `0` is simple. -/
theorem number_simple :
    (∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' !![(0 : ℂ), 0; 0, 1]) (μ : ℂ) → 0 ≤ μ) ∧
      Module.finrank ℂ
        (Module.End.eigenspace (Matrix.toLin' !![(0 : ℂ), 0; 0, 1]) ((0 : ℝ) : ℂ)) = 1 := by
  refine ⟨fun μ h => ?_, ?_⟩
  · obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    have he := hv.apply_eq_smul
    rw [Matrix.toLin'_apply] at he
    have h0 := congrFun he 0
    have h1 := congrFun he 1
    simp [Matrix.mulVec, dotProduct] at h0 h1
    rcases h0 with h0 | h0
    · exact h0.ge
    · have hv1 : v 1 ≠ 0 := fun hv1 => hv.2 (funext fun i => by fin_cases i <;> simpa)
      have : (μ : ℂ) = 1 := mul_right_cancel₀ hv1 (by rw [one_mul]; exact h1.symm)
      exact zero_le_one.trans_eq (by exact_mod_cast this.symm)
  · have hb : Module.End.eigenspace (Matrix.toLin' !![(0 : ℂ), 0; 0, 1]) ((0 : ℝ) : ℂ) =
        Submodule.span ℂ {(Pi.single 0 1 : Fin 2 → ℂ)} := by
      ext v
      rw [Module.End.mem_eigenspace_iff, Submodule.mem_span_singleton, Matrix.toLin'_apply]
      constructor
      · intro h
        have h1 := congrFun h 1
        simp [Matrix.mulVec, dotProduct] at h1
        exact ⟨v 0, funext fun i => by fin_cases i <;> simp [h1]⟩
      · rintro ⟨c, rfl⟩
        funext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct]
    rw [hb]
    exact finrank_span_singleton (by simp [funext_iff])

/-- So `0` is the least eigenvalue. -/
theorem number_isLeast :
    IsLeast {μ : ℝ | Module.End.HasEigenvalue (Matrix.toLin' !![(0 : ℂ), 0; 0, 1]) (μ : ℂ)} 0 :=
  ⟨Module.End.hasEigenvalue_iff.2 fun h => by
    have h1 := number_simple.2
    rw [h, finrank_bot] at h1
    exact zero_ne_one h1, number_simple.1⟩

/-- Twice the field is short-range entangled, the zero and the Ising interaction are not. -/
theorem isShortRangeEntangled_field (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    hι.IsShortRangeEntangled (fun Z => (2 : ℝ) • field Z) ∧
      ¬ hι.IsShortRangeEntangled (fun _ => 0) ∧ ¬ hι.IsShortRangeEntangled ising := by
  refine ⟨⟨!![0, 0; 0, 1], 0, _, ?_, number_isLeast, number_simple.2,
    isGappedPath_growing hι, fun Z => by norm_num, fun p => ?_, fun Z h => ?_⟩,
    fun ⟨_, _, Ψ, _, _, _, h, h1, _⟩ => not_isGappedPath_zero hι h1 h,
    fun ⟨_, _, Ψ, _, _, _, h, h1, _⟩ => not_isGappedPath_ising hι h1 h⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp [field_singleton]
  · simp [field_eq_zero h]

/-- Twice the spread field has the terms of twice the field at the sites and the same ground state,
but no finite range: it is not short-range entangled. -/
theorem not_isShortRangeEntangled_spread (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ¬ hι.IsShortRangeEntangled (fun Z => (2 : ℝ) • spread 0 Z) := by
  rintro ⟨_, _, Ψ, _, _, _, h, h1, _⟩
  obtain ⟨R, hR⟩ := h.range
  obtain ⟨k, hk⟩ := exists_nat_gt R
  have hne : (![0, 0] : Fin 2 → ℤ) ≠ ![(k : ℤ) + 1, 0] := by
    simp
    omega
  have h2 := hR 1 ⟨zero_le_one, le_rfl⟩ {![0, 0], ![(k : ℤ) + 1, 0]}
    ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), _, Finset.mem_insert_self _ _, by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      rw [zero_pow two_ne_zero, add_zero, sub_zero,
        Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
      linarith⟩
  rw [h1] at h2
  simp only [spread] at h2
  rw [field_eq_zero (by rw [Finset.card_pair hne]; norm_num), Finset.card_pair hne,
    if_pos rfl] at h2
  have := congrArg (fun T : VolumeOp (fun _ => 2) ({![0, 0], ![(k : ℤ) + 1, 0]} : Finset (Fin 2 → ℤ)) =>
    T (EuclideanSpace.single (fun _ => 0) (1 : ℂ)) (fun _ => 0)) h2
  simp at this

/-- So is the field with one spin turned by one radian. -/
theorem isShortRangeEntangled_rotated (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    hι.IsShortRangeEntangled (rotated 1) := by
  refine ⟨!![0, 0; 0, 1], 0, rotated, ?_, number_isLeast, number_simple.2,
    isGappedPath_rotated hι, fun _ => rfl, fun p => ?_, fun Z h => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [← field_singleton, rotated]
    split_ifs
    · have h0 : ∀ T : VolumeOp (fun _ => 2) {p}, (0 : ℝ) • T = 0 := fun T => zero_smul ℝ T
      simp [h0]
    · rfl
  · rw [rotated, if_neg (fun hZ => h (by rw [hZ]; rfl)), field_eq_zero h]

/-- Short-range entangled interactions exist on a lattice. -/
theorem exists_isShortRangeEntangled : ∃ (B : Type) (_ : CStarAlgebra B)
    (κ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] B)
    (hκ : IsQuasiLocalAlgebra (fun _ => 2) κ), ∃ Φ, hκ.IsShortRangeEntangled Φ := by
  obtain ⟨B, i, κ, hκ⟩ := exists_isQuasiLocalAlgebra (fun _ : Fin 2 → ℤ => 2) fun _ => by norm_num
  exact ⟨B, i, κ, hκ, _, (isShortRangeEntangled_field hκ).1⟩

end Quantum.Lattice.PlanarPathSanity
