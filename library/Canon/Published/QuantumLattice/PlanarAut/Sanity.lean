import Canon.Lemmas.Links.QuantumLattice.PairCoupling
import Canon.Lemmas.Quantum.Lattice.TwoDim.PlanarCone
import Canon.Published.QuantumLattice.PlanarAut

/-!
# Tests for automorphisms of planar spin systems that factor along cones

* The half planes are those of the source.
* In a decomposition along one cone the factors of the half planes commute, and on the cone they
  give the automorphism up to an inner one. In a decomposition along nine cones the factors of each
  layer commute.
* The inclusions of the source: `SQAut` and `GUQAut` in `QAut`; besides `HAut` in `SQAut` and in
  `QAut`. For a trivial symmetry `GSQAut` is `SQAut`; in general its automorphisms commute with the
  symmetry up to inner ones.
* Products of automorphisms of the sites are in `SQAut`, and in `GSQAut` if they commute with the
  symmetry; the flip of all spins is not in `HAut`.
* Three automorphisms of qubits couple infinitely many pairs of sites. Couplings across the first
  axis are in `HAut`, but not in `GSQAut` for the flip of the upper half plane. Couplings along the
  second axis are in `SQAut`, but not in `HAut`. Couplings of two oblique half lines are in none of
  the classes.
-/

namespace Published.QuantumLattice.PlanarAutSanity

open Quantum.Lattice Quantum.Lattice.PlanarModel

/-! ### Half planes -/

/-- The left, right, lower and upper half planes. -/
theorem halfPlane_eq : halfPlane 0 false = {p | p 0 ≤ -1} ∧ halfPlane 0 true = {p | 0 ≤ p 0} ∧
    halfPlane 1 false = {p | p 1 ≤ -1} ∧ halfPlane 1 true = {p | 0 ≤ p 1} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext p <;> simp [halfPlane] <;> omega

section general

variable {A : Type*} [CStarAlgebra A] {d : (Fin 2 → ℤ) → ℕ}
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X →⋆ₐ[ℂ] A} {hι : IsQuasiLocalAlgebra d ι}
  {α β αL αR Θ : A ≃⋆ₐ[ℂ] A} {Γ Γ' : Set (Fin 2 → ℤ)} {θ : ℝ}

/-- Automorphisms of disjoint regions commute. -/
theorem commute_of_isAutOn (h : hι.IsAutOn Γ α) (h' : hι.IsAutOn Γ' β) (hd : Disjoint Γ Γ') :
    Commute α β :=
  hι.commute_of_supportedAut (isAutOn_iff.1 h) (isAutOn_iff.1 h') hd

/-- The automorphisms of a region form a group. -/
theorem isAutOn_mul (h : hι.IsAutOn Γ α) (h' : hι.IsAutOn Γ β) : hι.IsAutOn Γ (α * β) :=
  isAutOn_iff.2 (mul_mem (isAutOn_iff.1 h) (isAutOn_iff.1 h'))

/-- The two halves in a direction are disjoint. -/
theorem disjoint_halfPlane (i : Fin 2) : Disjoint (halfPlane i false) (halfPlane i true) :=
  Set.disjoint_left.2 fun _ h h' => Bool.false_ne_true (h.2 (h'.1 rfl))

/-- The products of automorphisms of the two halves form a group. -/
theorem isHalvesAut_mul {i : Fin 2} (h : IsHalvesAut hι i Γ α) (h' : IsHalvesAut hι i Γ β) :
    IsHalvesAut hι i Γ (α * β) := by
  obtain ⟨f, hf, rfl⟩ := h
  obtain ⟨g, hg, rfl⟩ := h'
  refine ⟨fun s => f s * g s, fun s => isAutOn_mul (hf s) (hg s), ?_⟩
  have hc : Commute (f true) (g false) := commute_of_isAutOn (hf true) (hg false)
    ((disjoint_halfPlane i).symm.mono Set.inter_subset_right Set.inter_subset_right)
  rw [mul_assoc, ← mul_assoc (f true), hc.eq]
  simp only [mul_assoc]

/-- They grow with the region. -/
theorem isHalvesAut_mono {i : Fin 2} (hΓ : Γ ⊆ Γ') (h : IsHalvesAut hι i Γ α) :
    IsHalvesAut hι i Γ' α := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨f, fun s => isAutOn_mono (Set.inter_subset_inter_left _ hΓ) (hf s), h⟩

/-- A product of automorphisms of the quarters is one of automorphisms of the halves, in both
directions. -/
theorem isHalvesAut_of_isQuartersAut (h : IsQuartersAut hι Γ α) (i : Fin 2) :
    IsHalvesAut hι i Γ α := by
  obtain ⟨f, hf, rfl⟩ := h
  fin_cases i
  · exact ⟨fun s => f s false * f s true, fun s => isAutOn_mul
      (isAutOn_mono Set.inter_subset_left (hf s false))
      (isAutOn_mono Set.inter_subset_left (hf s true)), rfl⟩
  · refine ⟨fun t => f false t * f true t, fun t => isAutOn_mul
      (isAutOn_mono (Set.inter_subset_inter_left _ Set.inter_subset_left) (hf false t))
      (isAutOn_mono (Set.inter_subset_inter_left _ Set.inter_subset_left) (hf true t)), ?_⟩
    have hc : Commute (f false true) (f true false) :=
      commute_of_isAutOn (hf false true) (hf true false) ((disjoint_halfPlane 0).mono
        (Set.inter_subset_left.trans Set.inter_subset_right)
        (Set.inter_subset_left.trans Set.inter_subset_right))
    rw [mul_assoc, ← mul_assoc (f false true), hc.eq]
    simp only [mul_assoc]

/-- A product of automorphisms of the halves is an automorphism of the region. -/
theorem isAutOn_of_isHalvesAut {i : Fin 2} (h : IsHalvesAut hι i Γ α) : hι.IsAutOn Γ α := by
  obtain ⟨f, hf, rfl⟩ := h
  exact isAutOn_mul (isAutOn_mono Set.inter_subset_left (hf _))
    (isAutOn_mono Set.inter_subset_left (hf _))

/-! ### Decompositions along one cone -/

/-- The automorphisms of the two half planes commute. -/
theorem commute_of_isHalfPlaneDecomposition (h : IsHalfPlaneDecomposition hι θ α αL αR Θ) :
    Commute αL αR :=
  commute_of_isAutOn h.left h.right (disjoint_halfPlane 0)

/-- On the halves of the cone the automorphism is, up to one inner automorphism, the one of the half
plane. -/
theorem exists_apply_eq_of_isHalfPlaneDecomposition
    (h : IsHalfPlaneDecomposition hι θ α αL αR Θ) : ∃ v : unitary A,
      (∀ a ∈ hι.regionAlgebra (planarCone θ ∩ halfPlane 0 false), α a = v * αL a * star (v : A)) ∧
      ∀ a ∈ hι.regionAlgebra (planarCone θ ∩ halfPlane 0 true), α a = v * αR a * star (v : A) := by
  obtain ⟨v, hv⟩ := h.exists_eq
  refine ⟨v, fun a ha => ?_, fun a ha => ?_⟩
  · rw [hv]
    change v * αL (αR (Θ a)) * star (v : A) = _
    rw [h.outside.2 a (hι.regionAlgebra_mono (by rw [compl_compl]; exact Set.inter_subset_left) ha),
      h.right.2 a (hι.regionAlgebra_mono
        (Set.inter_subset_right.trans (disjoint_halfPlane 0).subset_compl_right) ha)]
  · rw [hv]
    change v * αL (αR (Θ a)) * star (v : A) = _
    rw [h.outside.2 a (hι.regionAlgebra_mono (by rw [compl_compl]; exact Set.inter_subset_left) ha),
      h.left.2 _ (hι.regionAlgebra_mono (disjoint_halfPlane 0).subset_compl_left
        (h.right.1.subset ⟨a, hι.regionAlgebra_mono Set.inter_subset_right ha, rfl⟩))]

/-- The class `QAut` through products of automorphisms of the half planes. -/
theorem isQAut_iff : IsQAut hι α ↔ ∀ θ ∈ Set.Ioo 0 (Real.pi / 2), ∃ (v : unitary A)
    (e Θ : A ≃⋆ₐ[ℂ] A), IsHalvesAut hι 0 Set.univ e ∧ hι.IsAutOn (planarCone θ)ᶜ Θ ∧
      α = Unitary.conjStarAlgAut ℂ A v * e * Θ := by
  refine forall₂_congr fun θ _ => ⟨?_, ?_⟩
  · rintro ⟨αL, αR, Θ, hL, hR, hΘ, v, h⟩
    exact ⟨v, αL * αR, Θ, ⟨fun s => bif s then αR else αL, fun s => by
      cases s
      exacts [by simpa using hL, by simpa using hR], rfl⟩, hΘ, h⟩
  · rintro ⟨v, _, Θ, ⟨f, hf, rfl⟩, hΘ, h⟩
    exact ⟨f false, f true, Θ, by simpa using hf false, by simpa using hf true, hΘ, v, h⟩

/-- An automorphism of the class `QAut` after one of the class `HAut` is of the class `QAut`. -/
theorem isQAut_mul_of_isHAut (h : IsQAut hι α) (h' : IsHAut hι β) : IsQAut hι (α * β) := by
  refine isQAut_iff.2 fun θ hθ => ?_
  obtain ⟨v, e, Θ, he, hΘ, rfl⟩ := isQAut_iff.1 h θ hθ
  obtain ⟨w, βL, βR, hL, hR, rfl⟩ := h' θ hθ
  obtain ⟨w', hw'⟩ := exists_mul_conj (Unitary.conjStarAlgAut ℂ A v * e * Θ) w
  have hβ : IsHalvesAut hι 0 (planarCone θ) (βL * βR) :=
    ⟨fun s => bif s then βR else βL, fun s => by
      cases s
      exacts [hL, hR], rfl⟩
  refine ⟨w' * v, e * (βL * βR), Θ, isHalvesAut_mul he (isHalvesAut_mono (Set.subset_univ _) hβ),
    hΘ, ?_⟩
  rw [← mul_assoc, hw', map_mul]
  simp only [mul_assoc]
  rw [← (commute_of_isAutOn (isAutOn_of_isHalvesAut hβ) hΘ disjoint_compl_right).eq]
  simp only [mul_assoc]

/-- Inner automorphisms may be put in front. -/
theorem isQAut_conj_mul (v : unitary A) (h : IsQAut hι α) :
    IsQAut hι (Unitary.conjStarAlgAut ℂ A v * α) := by
  refine isQAut_iff.2 fun θ hθ => ?_
  obtain ⟨w, e, Θ, he, hΘ, rfl⟩ := isQAut_iff.1 h θ hθ
  exact ⟨v * w, e, Θ, he, hΘ, by rw [map_mul]; simp only [mul_assoc]⟩

/-- The identity is in all the classes that need no symmetry. -/
theorem isHAut_one : IsHAut hι (1 : A ≃⋆ₐ[ℂ] A) := fun _ _ =>
  ⟨1, 1, 1, isAutOn_iff.2 (one_mem _), isAutOn_iff.2 (one_mem _), by rw [map_one]; rfl⟩

/-- The class `HAut` is contained in the class `QAut`. -/
theorem isQAut_of_isHAut (h : IsHAut hι α) : IsQAut hι α := by
  refine isQAut_iff.2 fun θ hθ => ?_
  obtain ⟨v, αL, αR, hL, hR, rfl⟩ := h θ hθ
  exact ⟨v, αL * αR, 1, isHalvesAut_mono (Set.subset_univ (planarCone θ))
    ⟨fun s => bif s then αR else αL, fun s => by
      cases s
      exacts [hL, hR], rfl⟩, isAutOn_iff.2 (one_mem _), rfl⟩

/-! ### Decompositions along nine cones -/

/-- The cones of increasing angles grow. -/
theorem cone_subset {θ : Fin 9 → ℝ} (hθ : StrictMono θ) (h0 : 0 < θ 0) (h8 : θ 8 < Real.pi / 2)
    {i j : Fin 9} (hij : i ≤ j) : planarCone (θ i) ⊆ planarCone (θ j) :=
  planarCone_mono (by linarith [hθ.monotone (Fin.zero_le i), Real.pi_pos]) (hθ.monotone hij)
    ((hθ.monotone (Fin.le_last j)).trans_lt h8)

/-- The factors of each of the two layers commute. -/
theorem commute_of_isConeDecomposition {θ : Fin 9 → ℝ} (hθ : StrictMono θ) (h0 : 0 < θ 0)
    (h8 : θ 8 < Real.pi / 2) {τ : Fin 4 → A ≃⋆ₐ[ℂ] A} {σ : Fin 3 → A ≃⋆ₐ[ℂ] A}
    (h : IsConeDecomposition hι θ α τ σ) :
    (∀ i j, Commute (τ i) (τ j)) ∧ ∀ i j, Commute (σ i) (σ j) := by
  have hm : ∀ {i j}, i ≤ j → Disjoint (planarCone (θ i)) (planarCone (θ j))ᶜ := fun {i j} hij =>
    Set.disjoint_compl_right_iff_subset.2 (cone_subset hθ h0 h8 hij)
  have hτ0 := isAutOn_of_isHalvesAut h.tau_zero
  have hτ1 := isAutOn_of_isHalvesAut (isHalvesAut_of_isQuartersAut h.tau_one 0)
  have hτ2 := isAutOn_of_isHalvesAut (isHalvesAut_of_isQuartersAut h.tau_two 0)
  have hτ3 := isAutOn_of_isHalvesAut h.tau_three
  have hσ0 := isAutOn_of_isHalvesAut (isHalvesAut_of_isQuartersAut h.sigma_zero 0)
  have hσ1 := isAutOn_of_isHalvesAut (isHalvesAut_of_isQuartersAut h.sigma_one 0)
  have hσ2 := isAutOn_of_isHalvesAut (isHalvesAut_of_isQuartersAut h.sigma_two 0)
  have t01 := commute_of_isAutOn hτ0 hτ1 ((hm (le_refl 1)).mono_right (Set.sdiff_subset_compl _ _))
  have t02 := commute_of_isAutOn hτ0 hτ2
    ((hm (i := 1) (j := 4) (by decide)).mono_right (Set.sdiff_subset_compl _ _))
  have t03 := commute_of_isAutOn hτ0 hτ3 (hm (i := 1) (j := 7) (by decide))
  have t12 := commute_of_isAutOn hτ1 hτ2
    ((hm (le_refl 4)).mono Set.sdiff_subset (Set.sdiff_subset_compl _ _))
  have t13 := commute_of_isAutOn hτ1 hτ3
    ((hm (i := 4) (j := 7) (by decide)).mono_left Set.sdiff_subset)
  have t23 := commute_of_isAutOn hτ2 hτ3 ((hm (le_refl 7)).mono_left Set.sdiff_subset)
  have s01 := commute_of_isAutOn hσ0 hσ1
    ((hm (i := 2) (j := 3) (by decide)).mono Set.sdiff_subset (Set.sdiff_subset_compl _ _))
  have s02 := commute_of_isAutOn hσ0 hσ2
    ((hm (i := 2) (j := 6) (by decide)).mono Set.sdiff_subset (Set.sdiff_subset_compl _ _))
  have s12 := commute_of_isAutOn hσ1 hσ2
    ((hm (i := 5) (j := 6) (by decide)).mono Set.sdiff_subset (Set.sdiff_subset_compl _ _))
  refine ⟨fun i j => ?_, fun i j => ?_⟩ <;> fin_cases i <;> fin_cases j <;>
    first | exact Commute.refl _ | assumption | exact Commute.symm (by assumption)

/-- The source's inclusion of the class `SQAut` in the class `QAut`. -/
theorem isQAut_of_isSQAut (h : IsSQAut hι α) : IsQAut hι α := by
  refine isQAut_iff.2 fun θ hθ => ?_
  obtain ⟨h1, h2⟩ := hθ
  set φ : Fin 9 → ℝ := ![θ * (1 / 7), θ * (2 / 7), θ * (3 / 7), θ * (4 / 7), θ * (5 / 7),
    θ * (6 / 7), θ, θ + (Real.pi / 2 - θ) * (1 / 3), θ + (Real.pi / 2 - θ) * (2 / 3)]
  have hφ : StrictMono φ := Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i <;> simp [φ] <;> linarith
  have h8 : φ 8 < Real.pi / 2 := by
    change θ + (Real.pi / 2 - θ) * (2 / 3) < Real.pi / 2
    linarith
  have h0 : 0 < φ 0 := by
    change 0 < θ * (1 / 7)
    linarith
  obtain ⟨τ, σ, hd⟩ := h φ hφ h0 h8
  obtain ⟨v, hv⟩ := hd.exists_eq
  have hs : ∀ {Γ e}, IsQuartersAut hι Γ e → IsHalvesAut hι 0 Set.univ e := fun he =>
    isHalvesAut_mono (Set.subset_univ _) (isHalvesAut_of_isQuartersAut he 0)
  have hτ3 := isAutOn_of_isHalvesAut hd.tau_three
  have hσ2 := isAutOn_of_isHalvesAut (isHalvesAut_of_isQuartersAut hd.sigma_two 0)
  have hc : Commute (τ 3) (σ 0 * σ 1) := by
    refine commute_of_isAutOn hτ3 (isAutOn_mul
      (isAutOn_mono (Set.sdiff_subset.trans (cone_subset hφ h0 h8 (j := 7) (by decide)))
        (isAutOn_of_isHalvesAut (isHalvesAut_of_isQuartersAut hd.sigma_zero 0)))
      (isAutOn_mono (Set.sdiff_subset.trans (cone_subset hφ h0 h8 (j := 7) (by decide)))
        (isAutOn_of_isHalvesAut (isHalvesAut_of_isQuartersAut hd.sigma_one 0))))
      disjoint_compl_left
  refine ⟨v, τ 0 * τ 1 * τ 2 * (σ 0 * σ 1), τ 3 * σ 2, isHalvesAut_mul (isHalvesAut_mul
    (isHalvesAut_mul (isHalvesAut_mono (Set.subset_univ _) hd.tau_zero) (hs hd.tau_one))
    (hs hd.tau_two)) (isHalvesAut_mul (hs hd.sigma_zero) (hs hd.sigma_one)),
    isAutOn_mul (isAutOn_mono (Set.compl_subset_compl.2
      (cone_subset hφ h0 h8 (i := 6) (j := 7) (by decide))) hτ3)
      (isAutOn_mono (Set.sdiff_subset_compl _ _) hσ2), ?_⟩
  have hc' : τ 3 * (σ 0 * (σ 1 * σ 2)) = σ 0 * (σ 1 * (τ 3 * σ 2)) := by
    rw [← mul_assoc (σ 0), ← mul_assoc (τ 3), hc.eq]
    simp only [mul_assoc]
  rw [hv]
  simp only [mul_assoc, hc']

/-- The identity is a product of identities. -/
theorem isHalvesAut_one (i : Fin 2) (Γ : Set (Fin 2 → ℤ)) : IsHalvesAut hι i Γ 1 :=
  ⟨fun _ => 1, fun _ => isAutOn_iff.2 (one_mem _), rfl⟩

/-- So it is for quarters. -/
theorem isQuartersAut_one (Γ : Set (Fin 2 → ℤ)) : IsQuartersAut hι Γ 1 :=
  ⟨fun _ _ => 1, fun _ _ => isAutOn_iff.2 (one_mem _), rfl⟩

/-- The class `HAut` is contained in the class `SQAut`. -/
theorem isSQAut_of_isHAut (h : IsHAut hι α) : IsSQAut hι α := fun θ hθ h0 h8 => by
  obtain ⟨v, αL, αR, hL, hR, hv⟩ := h (θ 1) ⟨h0.trans (hθ (by decide)), (hθ (by decide)).trans h8⟩
  refine ⟨![αL * αR, 1, 1, 1], fun _ => 1, ⟨fun s => bif s then αR else αL, fun s => by
    cases s
    exacts [hL, hR], rfl⟩, isQuartersAut_one _, isQuartersAut_one _, isHalvesAut_one _ _,
    isQuartersAut_one _, isQuartersAut_one _, isQuartersAut_one _, v, ?_⟩
  rw [hv]
  simp

end general

/-! ### Symmetries -/

section symmetry

variable {A : Type*} [CStarAlgebra A] {n : ℕ}
  {κ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  {hκ : IsQuasiLocalAlgebra (fun _ => n) κ} {α : A ≃⋆ₐ[ℂ] A} {G : Type*} [Group G]
  {U : G →* Matrix.unitaryGroup (Fin n) ℂ}

/-- For a trivial symmetry the class `GSQAut` is the class `SQAut`. -/
theorem isGSQAut_one_iff :
    IsGSQAut hκ (1 : G →* Matrix.unitaryGroup (Fin n) ℂ) α ↔ IsSQAut hκ α := by
  refine ⟨fun ⟨β, _, h⟩ θ hθ h0 h8 => ?_, fun h => ⟨_, isOnSiteAction_one hκ _,
    fun θ hθ h0 h8 => ?_⟩⟩
  · obtain ⟨τ, σ, hd, -⟩ := h θ hθ h0 h8
    exact ⟨τ, σ, hd⟩
  · obtain ⟨τ, σ, hd⟩ := h θ hθ h0 h8
    exact ⟨τ, σ, hd, fun _ => ⟨fun _ => Commute.one_right _, fun _ => Commute.one_right _⟩⟩

/-- The class `GSQAut` is contained in the class `SQAut`. -/
theorem isSQAut_of_isGSQAut (h : IsGSQAut hκ U α) : IsSQAut hκ α := fun θ hθ h0 h8 => by
  obtain ⟨β, -, h⟩ := h
  obtain ⟨τ, σ, hd, -⟩ := h θ hθ h0 h8
  exact ⟨τ, σ, hd⟩

/-- An automorphism of the class `GSQAut` commutes with the action on the upper half plane up to
inner automorphisms. -/
theorem exists_comm_of_isGSQAut {β : G → A ≃⋆ₐ[ℂ] A}
    (hβ : hκ.IsOnSiteAction U (halfPlane 1 true) β) (h : IsGSQAut hκ U α) (g : G) :
    ∃ v : unitary A, α * β g = Unitary.conjStarAlgAut ℂ A v * (β g * α) := by
  obtain ⟨β', hβ', h⟩ := h
  obtain rfl := (hκ.existsUnique_isOnSiteAction U _).unique hβ hβ'
  obtain ⟨τ, σ, hd, hc⟩ := h (fun i => ((i : ℕ) + 1) / 10) (fun i j hij => by
    have : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
    dsimp only
    linarith) (by norm_num) (by
      rw [show ((8 : Fin 9) : ℕ) = 8 from rfl]
      have := Real.two_le_pi
      norm_num
      linarith)
  obtain ⟨v, hv⟩ := hd.exists_eq
  obtain ⟨hτ, hσ⟩ := hc g
  rw [hv, mul_assoc (Unitary.conjStarAlgAut ℂ A v)]
  exact exists_conj_mul_comm (((((hτ 0).mul_left (hτ 1)).mul_left (hτ 2)).mul_left (hτ 3)).mul_left
    (((hσ 0).mul_left (hσ 1)).mul_left (hσ 2))) v

/-- Both classes of factors are contained in the class `GUQAut`, and this in the class `QAut`. -/
theorem isGUQAut_inclusions :
    (IsGSQAut hκ U α → IsGUQAut hκ U α) ∧ (IsHAut hκ α → IsGUQAut hκ U α) ∧
      (IsGUQAut hκ U α → IsQAut hκ α) := by
  obtain ⟨β, hβ, -⟩ := hκ.existsUnique_isOnSiteAction U (halfPlane 1 true)
  refine ⟨fun h => ⟨α, 1, h, isHAut_one, (mul_one α).symm⟩,
    fun h => ⟨1, α, ⟨β, hβ, fun θ _ _ _ => ⟨fun _ => 1, fun _ => 1, ⟨isHalvesAut_one _ _,
      isQuartersAut_one _, isQuartersAut_one _, isHalvesAut_one _ _, isQuartersAut_one _,
      isQuartersAut_one _, isQuartersAut_one _, 1, by simp⟩,
      fun _ => ⟨fun _ => Commute.one_left _, fun _ => Commute.one_left _⟩⟩⟩, h,
      (one_mul α).symm⟩, ?_⟩
  rintro ⟨γC, γH, hC, hH, rfl⟩
  exact isQAut_mul_of_isHAut (isQAut_of_isSQAut (isSQAut_of_isGSQAut hC)) hH

/-- Products of automorphisms of the single sites that commute with the symmetry in the upper half
plane belong to the class `GSQAut`. -/
theorem isGSQAut_of_site {w : (Fin 2 → ℤ) → Matrix.unitaryGroup (Fin n) ℂ}
    (hα : ∀ (X : Finset (Fin 2 → ℤ)) (a : VolumeOp (fun _ => n) X), α (κ X a) =
      κ X (productOp (fun x : X => (w x : Matrix (Fin n) (Fin n) ℂ)) * a *
        star (productOp (fun x : X => (w x : Matrix (Fin n) (Fin n) ℂ)))))
    (hc : ∀ g, ∀ x ∈ halfPlane 1 true, Commute (w x) (U g)) : IsGSQAut hκ U α := by
  classical
  obtain ⟨T, hT, hTs⟩ := exists_siteHom hκ
  obtain ⟨β, hβ, -⟩ := hκ.existsUnique_isOnSiteAction U (halfPlane 1 true)
  have hext : ∀ {e f : A ≃⋆ₐ[ℂ] A}, (∀ X a, e (κ X a) = f (κ X a)) → e = f := fun {e f} h =>
    StarAlgEquiv.ext fun a => DFunLike.congr_fun
      (hκ.hom_ext (f := (e : A →⋆ₐ[ℂ] A)) (g := (f : A →⋆ₐ[ℂ] A)) h) a
  set r : Set (Fin 2 → ℤ) → (Fin 2 → ℤ) → Matrix.unitaryGroup (Fin n) ℂ := fun Γ => Γ.piecewise w 1
  obtain rfl : α = T w := hext fun X a => (hα X a).trans (hT w X a).symm
  have hβT : ∀ g, β g = T ((halfPlane 1 true).piecewise (fun _ => U g) 1) := fun g =>
    hext fun X a => by
      rw [hβ, hT]
      simp only [Set.piecewise, apply_ite (Subtype.val : Matrix.unitaryGroup (Fin n) ℂ → _),
        Pi.one_apply, Matrix.UnitaryGroup.one_val]
  have hr : ∀ Γ S : Set (Fin 2 → ℤ), T (r Γ) = T (r (Γ ∩ S)) * T (r (Γ \ S)) := fun Γ S => by
    rw [← map_mul]
    refine congrArg T (funext fun x => ?_)
    by_cases h1 : x ∈ Γ <;> by_cases h2 : x ∈ S <;> simp [r, h1, h2]
  have hsupp : ∀ Γ, hκ.IsAutOn Γ (T (r Γ)) := fun Γ => isAutOn_iff.2 (hTs _ Γ fun x hx =>
    Set.piecewise_eq_of_notMem _ _ _ hx)
  have hcomm : ∀ Γ g, Commute (T (r Γ)) (β g) := fun Γ g => by
    rw [hβT]
    refine Commute.map (funext fun x => ?_) T
    by_cases h : x ∈ Γ <;> by_cases h' : x ∈ halfPlane 1 true <;> simp [r, h, h', (hc g x _).eq]
  have hdiff : ∀ (Γ : Set (Fin 2 → ℤ)) i, Γ \ halfPlane i false = Γ ∩ halfPlane i true :=
    fun Γ i => Set.ext fun x => and_congr_right fun _ => by simp [halfPlane]
  have hH : ∀ Γ i, IsHalvesAut hκ i Γ (T (r Γ)) := fun Γ i =>
    ⟨fun s => T (r (Γ ∩ halfPlane i s)), fun s => hsupp _, by rw [hr Γ (halfPlane i false), hdiff]⟩
  have hQ : ∀ Γ, IsQuartersAut hκ Γ (T (r Γ)) := fun Γ =>
    ⟨fun s t => T (r (Γ ∩ halfPlane 0 s ∩ halfPlane 1 t)), fun s t => hsupp _, by
      rw [hr Γ (halfPlane 0 false), hdiff, hr _ (halfPlane 1 false), hdiff,
        hr (Γ ∩ halfPlane 0 true) (halfPlane 1 false), hdiff]⟩
  refine ⟨β, hβ, fun θ hθ h0 h8 => ?_⟩
  refine ⟨![T (r (planarCone (θ 1))), T (r (planarCone (θ 4) \ planarCone (θ 1))),
    T (r (planarCone (θ 7) \ planarCone (θ 4))), T (r (planarCone (θ 7))ᶜ)], fun _ => 1,
    ⟨hH _ 0, hQ _, hQ _, hH _ 1, isQuartersAut_one _, isQuartersAut_one _, isQuartersAut_one _, 1,
      ?_⟩, fun g => ⟨fun i => ?_, fun i => Commute.one_left _⟩⟩
  · have h1 := hr (planarCone (θ 4)) (planarCone (θ 1))
    have h4 := hr (planarCone (θ 7)) (planarCone (θ 4))
    have h7 := hr Set.univ (planarCone (θ 7))
    rw [Set.inter_eq_right.2 (cone_subset hθ h0 h8 (by decide))] at h1 h4
    rw [Set.univ_inter, ← Set.compl_eq_univ_sdiff, h4, h1,
      show r Set.univ = w from funext fun x => by simp [r]] at h7
    rw [h7]
    simp
  · fin_cases i <;> exact hcomm _ g

end symmetry

/-! ### Qubits -/

section qubit

variable {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}

/-- Couplings across the first axis are in the class `HAut`. -/
theorem exists_isHAut_coupling (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ∃ α : A ≃⋆ₐ[ℂ] A, (∀ n : ℕ, α (atSite ι ![n, -1] sx) =
      atSite ι ![n, -1] sx * atSite ι ![n, 0] sz) ∧ IsHAut hι α := by
  obtain ⟨α, hα, h⟩ := exists_coupling hι (p := fun n : ℕ => ![n, -1]) (q := fun n : ℕ => ![n, 0])
    (idx := fun s => (s 0).natAbs) (by simp) (by simp) (by simp)
  refine ⟨α, hα, fun θ hθ => ?_⟩
  obtain ⟨N, hN⟩ := exists_forall_mem_cone hθ (-1)
  obtain ⟨M, hM⟩ := exists_forall_mem_cone hθ 0
  obtain ⟨v, e, he, hv⟩ := h (max N M) (planarCone θ ∩ halfPlane 0 true) fun n hn =>
    ⟨⟨hN n (by simpa using (le_max_left N M).trans hn), by simp [halfPlane]⟩,
      ⟨hM n (by simpa using (le_max_right N M).trans hn), by simp [halfPlane]⟩⟩
  exact ⟨v, 1, e, isAutOn_iff.2 (one_mem _), he, by rw [one_mul, hv]⟩

/-- Couplings of the half planes along the second axis are in the class `SQAut`, so in `QAut`, but
not in the class `HAut`. -/
theorem exists_isSQAut_coupling (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ∃ α : A ≃⋆ₐ[ℂ] A, (∀ n : ℕ, α (atSite ι ![-1, n] sx) =
      atSite ι ![-1, n] sx * atSite ι ![0, n] sz) ∧ IsSQAut hι α ∧ ¬ IsHAut hι α := by
  have hp : ∀ n : ℕ, ((![-1, n] : Fin 2 → ℤ) 1).natAbs = n := by simp
  have hq : ∀ n : ℕ, ((![0, n] : Fin 2 → ℤ) 1).natAbs = n := by simp
  obtain ⟨α, hα, h⟩ := exists_coupling hι (p := fun n : ℕ => ![-1, n]) (q := fun n : ℕ => ![0, n])
    (idx := fun s => (s 1).natAbs) hp hq (by simp)
  refine ⟨α, hα, fun θ hθ h0 h8 => ?_, fun hH => ?_⟩
  · have hθ7 : θ 7 ∈ Set.Ioo 0 (Real.pi / 2) :=
      ⟨h0.trans (hθ (by decide)), (hθ (by decide)).trans h8⟩
    obtain ⟨N, hN⟩ := exists_forall_notMem_cone hθ7 (-1)
    obtain ⟨M, hM⟩ := exists_forall_notMem_cone hθ7 0
    obtain ⟨v, e, he, hv⟩ := h (max N M + 1) ((planarCone (θ 7))ᶜ ∩ halfPlane 1 true) fun n hn =>
      ⟨⟨hN n (by simpa using (le_max_left N M).trans_lt hn), by simp [halfPlane]⟩,
        ⟨hM n (by simpa using (le_max_right N M).trans_lt hn), by simp [halfPlane]⟩⟩
    refine ⟨![1, 1, 1, e], fun _ => 1, ⟨isHalvesAut_one _ _, isQuartersAut_one _,
      isQuartersAut_one _, ⟨fun s => bif s then e else 1, fun s => by
        cases s
        exacts [isAutOn_iff.2 (one_mem _), he], (one_mul e).symm⟩, isQuartersAut_one _,
      isQuartersAut_one _, isQuartersAut_one _, v, ?_⟩⟩
    rw [hv]
    simp
  · have hθ : Real.pi / 4 ∈ Set.Ioo 0 (Real.pi / 2) := by
      constructor <;> linarith [Real.pi_pos]
    obtain ⟨v, αL, αR, hL, hR, hv⟩ := hH _ hθ
    obtain ⟨N, hN⟩ := exists_forall_notMem_cone hθ (-1)
    refine coupling_not_split (idx := fun s => (s 1).natAbs) hι hp hq hα hv (N + 1) fun n hn =>
      ⟨{![-1, (n : ℤ)]}, by simp, ?_⟩
    have hout : ∀ s, ![-1, (n : ℤ)] ∈ (planarCone (Real.pi / 4) ∩ halfPlane 0 s)ᶜ := fun s h =>
      hN n (by simpa using hn) h.1
    change αL (αR (atSite ι ![-1, n] sx)) ∈ _
    rw [hR.2 _ (atSite_mem hι (hout true) _), hL.2 _ (atSite_mem hι (hout false) _)]
    exact atSite_mem hι (Set.mem_singleton _) _

/-- Couplings of the half planes along two oblique half lines, which exist by
`exists_oblique_coupling`, are in none of the classes. -/
theorem not_mem_of_oblique_coupling {hι : IsQuasiLocalAlgebra (fun _ => 2) ι} {α : A ≃⋆ₐ[ℂ] A}
    (hα : ∀ n : ℕ, α (atSite ι ![-1 - n, 3 + 3 * n] sx) =
      atSite ι ![-1 - n, 3 + 3 * n] sx * atSite ι ![1 + n, 3 + 3 * n] sz) :
    ¬ IsQAut hι α ∧ ∀ U : ℤˣ →* Matrix.unitaryGroup (Fin 2) ℂ, ¬ IsGUQAut hι U α := by
  have hQ : ¬ IsQAut hι α := fun h => by
    have ht : Real.arctan 3 ∈ Set.Ioo 0 (Real.pi / 2) :=
      ⟨Real.arctan_pos.2 (by norm_num), Real.arctan_lt_pi_div_two 3⟩
    obtain ⟨αL, αR, Θ, hL, hR, hΘ, v, hv⟩ := h _ ht
    refine coupling_not_split (idx := fun s => (s 0).natAbs - 1) hι (fun n => ?_) (fun n => ?_) hα
      (hv.trans (mul_assoc _ _ _)) 0 fun n _ => ⟨halfPlane 0 false, ?_, ?_⟩
    · simp only [Matrix.cons_val_zero]
      omega
    · simp only [Matrix.cons_val_zero]
      omega
    · simp [halfPlane]
      omega
    · have hL' : (![-1 - n, 3 + 3 * n] : Fin 2 → ℤ) ∈ halfPlane 0 false := by
        simp [halfPlane]
        omega
      have hC : (![-1 - n, 3 + 3 * n] : Fin 2 → ℤ) ∈ planarCone (Real.arctan 3) := by
        rw [mem_planarCone_iff (by linarith [ht.1, Real.pi_pos]) ht.2, Real.tan_arctan]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        rw [show (3 + 3 * n : ℝ) = 3 * (1 + n) by ring, show (-1 - n : ℝ) = -(1 + n) by ring,
          abs_neg, abs_mul, abs_of_pos (three_pos : (0 : ℝ) < 3)]
      change αL (αR (Θ (atSite ι ![-1 - n, 3 + 3 * n] sx))) ∈ _
      rw [hΘ.2 _ (atSite_mem hι (by simpa using hC) _),
        hR.2 _ (atSite_mem hι ((disjoint_halfPlane 0).subset_compl_right hL') _)]
      exact hL.1.subset ⟨_, atSite_mem hι hL' _, rfl⟩
  exact ⟨hQ, fun U h => hQ (isGUQAut_inclusions.2.2 h)⟩

/-- The flip of all spins is not in the class `HAut`. -/
theorem not_isHAut_of_flip {hι : IsQuasiLocalAlgebra (fun _ => 2) ι} {α : A ≃⋆ₐ[ℂ] A}
    (hα : ∀ a, α (atSite ι a sz) = -atSite ι a sz) : ¬ IsHAut hι α := fun h => by
  have hθ : Real.pi / 4 ∈ Set.Ioo 0 (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  obtain ⟨v, αL, αR, hL, hR, hv⟩ := h _ hθ
  obtain ⟨N, hN⟩ := exists_forall_notMem_cone hθ 0
  obtain ⟨n, hn⟩ := conj_ne_neg (idx := fun s => (s 1).natAbs - (N + 1)) hι v
    (a := fun n => atSite ι ![0, N + 1 + n] sz) (fun n => Unitary.mem_iff.2 (by
      rw [star_atSite, sz_mul.2, atSite_mul, sz_mul.1, atSite_one]
      exact ⟨rfl, rfl⟩))
    fun n => atSite_mem hι (by
      simp only [Set.mem_ofPred_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      omega) _
  refine hn ?_
  have hout : ∀ s, ![0, (N : ℤ) + 1 + n] ∈ (planarCone (Real.pi / 4) ∩ halfPlane 0 s)ᶜ :=
    fun s h => hN _ (by rw [abs_of_nonneg] <;> omega) h.1
  rw [← hα, hv]
  change _ = Unitary.conjStarAlgAut ℂ A v (αL (αR _))
  rw [hR.2 _ (atSite_mem hι (hout true) _), hL.2 _ (atSite_mem hι (hout false) _)]

/-- Couplings across the first axis do not commute with the flip of the spins in the upper half
plane, so they are not in the class `GSQAut` of the flip. -/
theorem exists_isHAut_not_isGSQAut (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ∃ α : A ≃⋆ₐ[ℂ] A, IsHAut hι α ∧ ¬ IsGSQAut hι spinFlip α := by
  obtain ⟨α, hα, hH⟩ := exists_isHAut_coupling hι
  obtain ⟨β, hβ, -⟩ := hι.existsUnique_isOnSiteAction spinFlip (halfPlane 1 true)
  refine ⟨α, hH, fun h => ?_⟩
  obtain ⟨v, hv⟩ := exists_comm_of_isGSQAut hβ h (-1)
  obtain ⟨n, hn⟩ := conj_ne_neg (idx := fun s => (s 0).natAbs) hι v
    (a := fun n : ℕ => atSite ι ![n, -1] sx * atSite ι ![n, 0] sz)
    (fun n => mul_mem (Unitary.mem_iff.2 (by
      rw [star_atSite, sx_mul.2.1, atSite_mul, sx_mul.1, atSite_one]
      exact ⟨rfl, rfl⟩)) (Unitary.mem_iff.2 (by
      rw [star_atSite, sz_mul.2, atSite_mul, sz_mul.1, atSite_one]
      exact ⟨rfl, rfl⟩)))
    fun n => mul_mem (atSite_mem hι (by simp) _) (atSite_mem hι (by simp) _)
  refine hn ?_
  have hx := (apply_atSite_spinFlip hβ (a := ![n, -1]) sx).2 (by simp [halfPlane])
  have hz := (apply_atSite_spinFlip hβ (a := ![n, 0]) sz).1 (by simp [halfPlane])
  rw [sx_mul.2.2, atSite_neg] at hz
  have h4 := DFunLike.congr_fun hv (atSite ι ![n, -1] sx)
  change α (β (-1) (atSite ι ![n, -1] sx)) =
    Unitary.conjStarAlgAut ℂ A v (β (-1) (α (atSite ι ![n, -1] sx))) at h4
  rw [hx, hα, map_mul, hx, hz, mul_neg, map_neg] at h4
  exact neg_eq_iff_eq_neg.1 h4.symm

end qubit

end Published.QuantumLattice.PlanarAutSanity
