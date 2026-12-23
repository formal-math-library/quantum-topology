/-
The complement of a disc in a piecewise-linear two-sphere.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.CubeSphere

/-!
# The complement of a disc in a piecewise-linear two-sphere

A bijection of the square fixing the boundary acts on the sphere through a disc.  In this way the
disc is first shrunk into an affine piece and this piece is moved to the middle of the top face of
the cube; the cup with the rest of that face is a cell.

## Main results

* `Canon.MarkedSphere.exists_supported`: a move of a disc acting on the sphere.
* `Canon.MarkedSphere.isPLCell_compl`: the complementary cell.
-/

noncomputable section

open Set Topology Metric Filter

namespace Canon.MarkedSphere

/-- The square shrunk radially, with its boundary fixed. -/
theorem exists_radial {R ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) (hR : R < 1) :
    ∃ ρ, IsPiecewiseAffineBijOn ρ (plBall 2) (plBall 2) ∧ EqOn ρ id (plSphere 1) ∧ ρ 0 = 0 ∧
      ∀ x ∈ plBall 2, (‖ρ x‖ < ε ↔ ‖x‖ < R) ∧ (‖ρ x‖ = ε ↔ ‖x‖ = R) := by
  set δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hδε : δ < ε := half_lt_self hε
  obtain ⟨σ, τ, hσ, hτ, hinv, hσ0, hnorm⟩ :=
    Ends.exists_shell_chart (m := 1) hδ (hδε.trans_le (hεR.trans hR.le))
  set a := R - δ
  set b := ε - δ
  set c := 1 - δ
  have ha : 0 < a := by simp only [a]; linarith
  have hb : 0 < b := by simp only [b]; linarith
  have hba : b ≤ a := by simp only [a, b]; linarith
  have hac : a < c := by simp only [a, c]; linarith
  set s := (c - b) / (c - a)
  have hs1 : 1 ≤ s := by simp only [s]; rw [le_div_iff₀ (by linarith)]; linarith
  set μ : ℝ → ℝ := fun t ↦ max (b / a * t) (b + s * (t - a))
  have hμ0 : μ 0 = 0 := by
    simp only [μ, mul_zero, zero_sub, mul_neg]
    exact max_eq_left (by nlinarith)
  have hμa : μ a = b := by
    simp only [μ, sub_self, mul_zero, add_zero, div_mul_cancel₀ _ ha.ne', max_self]
  have hμc : μ c = c := by
    have h : b + s * (c - a) = c := by
      simp only [s]; rw [div_mul_cancel₀ _ (by linarith)]; ring
    simp only [μ, h]
    exact max_eq_right ((mul_le_of_le_one_left (by linarith) ((div_le_one ha).2 hba)))
  have hmono : StrictMono μ := fun x y h ↦ max_lt_max (mul_lt_mul_of_pos_left h (div_pos hb ha))
    (by nlinarith)
  have hμc' : Continuous μ := by fun_prop
  have hμI : BijOn μ (Icc 0 c) (Icc 0 c) := by
    refine ⟨fun t ht ↦ ⟨?_, ?_⟩, hmono.injective.injOn, fun y hy ↦ ?_⟩
    · exact hμ0 ▸ hmono.monotone ht.1
    · exact hμc ▸ hmono.monotone ht.2
    · exact intermediate_value_Icc (by linarith) hμc'.continuousOn (by rwa [hμ0, hμc])
  set Z := plSphere 1 ×ˢ Icc (0 : ℝ) c
  have hM : IsPiecewiseAffineBijOn (fun p : (Fin 2 → ℝ) × ℝ ↦ (p.1, μ p.2)) Z Z := by
    let l₁ : (Fin 2 → ℝ) × ℝ →ᴬ[ℝ] ℝ :=
      ((b / a) • ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ).toContinuousAffineMap
    let l₂ : (Fin 2 → ℝ) × ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ _ b +
      s • ((ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ).toContinuousAffineMap -
        ContinuousAffineMap.const ℝ _ a)
    refine ⟨(isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ).toContinuousAffineMap Z).prodMk
      (((isPiecewiseAffineOn_continuousAffineMap l₁ Z).max
        (isPiecewiseAffineOn_continuousAffineMap l₂ Z)).congr fun p _ ↦ by simp [μ, l₁, l₂]),
      fun p hp ↦ ⟨hp.1, hμI.mapsTo hp.2⟩, fun p hp p' hp' h ↦ ?_, fun p hp ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext h1 (hμI.injOn hp.2 hp'.2 h2)
    · obtain ⟨t, ht, he⟩ := hμI.surjOn hp.2
      exact ⟨(p.1, t), ⟨hp.1, ht⟩, Prod.ext rfl he⟩
  have hshell : IsPiecewiseAffineBijOn (σ ∘ (fun p ↦ (p.1, μ p.2)) ∘ τ) (Ends.cubeShell 1 δ)
      (Ends.cubeShell 1 δ) := hσ.comp (hM.comp hτ)
  have hheight : ∀ x ∈ Ends.cubeShell 1 δ, (τ x).2 = ‖x‖ - δ ∧
      ‖(σ ∘ (fun p ↦ (p.1, μ p.2)) ∘ τ) x‖ = δ + μ (‖x‖ - δ) := fun x hx ↦ by
    have hp := hτ.bijOn.mapsTo hx
    have h := hnorm _ hp
    rw [hinv.2 hx] at h
    refine ⟨by linarith, ?_⟩
    rw [Function.comp_apply, Function.comp_apply, hnorm _ (hM.bijOn.mapsTo hp)]
    simp only
    rw [show (τ x).2 = ‖x‖ - δ by linarith]
  have hfix : ∀ x ∈ Ends.cubeShell 1 δ, μ (‖x‖ - δ) = ‖x‖ - δ →
      (σ ∘ (fun p ↦ (p.1, μ p.2)) ∘ τ) x = x := fun x hx h ↦ by
    simp only [Function.comp_apply]
    rw [(hheight x hx).1, h, ← (hheight x hx).1]
    exact hinv.2 hx
  have hlow : ∀ x ∈ closedBall (0 : Fin 2 → ℝ) δ ∩ Ends.cubeShell 1 δ,
      (σ ∘ (fun p ↦ (p.1, μ p.2)) ∘ τ) x = x := fun x hx ↦ by
    have hn : ‖x‖ = δ := le_antisymm (mem_closedBall_zero_iff.1 hx.1) hx.2.1
    exact hfix x hx.2 (by rw [hn, sub_self, hμ0])
  obtain ⟨ρ, hρ, hρid, hρsh⟩ := IsPiecewiseAffineBijOn.exists_union isClosed_closedBall
    Ends.isCompact_cubeShell.isClosed (.of_affine (ContinuousAffineMap.id ℝ _) (bijOn_id _))
    hshell (fun x hx ↦ (hlow x hx).symm) fun y hy ↦ ⟨y, hy, rfl⟩
  have hcov : closedBall (0 : Fin 2 → ℝ) δ ∪ Ends.cubeShell 1 δ = plBall 2 := by
    ext x
    simp only [plBall_eq_closedBall, mem_union, Ends.cubeShell, mem_ofPred_eq,
      mem_closedBall_zero_iff]
    refine ⟨fun h ↦ h.elim (fun h ↦ h.trans (by linarith)) (·.2), fun h ↦ ?_⟩
    exact (le_total ‖x‖ δ).imp id fun h' ↦ ⟨h', h⟩
  rw [hcov] at hρ
  refine ⟨ρ, hρ, fun x hx ↦ ?_, hρid (mem_closedBall_self hδ.le), fun x hx ↦ ?_⟩
  · rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm] at hx
    have hxs : x ∈ Ends.cubeShell 1 δ := ⟨by rw [hx]; linarith, hx.le⟩
    rw [hρsh hxs]
    exact hfix x hxs (by rw [hx]; exact hμc)
  · rcases hcov.ge hx with h | h
    · rw [hρid h]
      rw [mem_closedBall_zero_iff] at h
      show (‖x‖ < ε ↔ _) ∧ (‖x‖ = ε ↔ _)
      constructor <;> constructor <;> intro _ <;> linarith
    · rw [hρsh h, (hheight x h).2]
      have h1 : δ + μ a = ε := by rw [hμa]; ring
      constructor
      · rw [show ‖x‖ < R ↔ ‖x‖ - δ < a by simp [a], ← hmono.lt_iff_lt (a := ‖x‖ - δ)]
        constructor <;> intro _ <;> linarith
      · rw [show ‖x‖ = R ↔ ‖x‖ - δ = a by simp [a], ← hmono.injective.eq_iff (a := ‖x‖ - δ)]
        constructor <;> intro _ <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E}
  {φ : (Fin 3 → ℝ) → E}

/-- **A move of a disc acts on the sphere.** -/
theorem exists_supported (hφ : IsPiecewiseAffineBijOn φ (plSphere 2) S) {j : (Fin 2 → ℝ) → E}
    {D : Set E} (hj : IsPiecewiseAffineBijOn j (plBall 2) D) (hD : D ⊆ S)
    {Φ : (Fin 2 → ℝ) → Fin 2 → ℝ} (hΦ : IsPiecewiseAffineBijOn Φ (plBall 2) (plBall 2))
    (hΦs : EqOn Φ id (plSphere 1)) :
    ∃ T, IsPiecewiseAffineBijOn T S S ∧ (∀ x ∈ plBall 2, T (j x) = j (Φ x)) ∧
      EqOn T id (S \ j '' ball 0 1) := by
  obtain ⟨p, hp, hpj⟩ := (IsConvexUnion.of_convex (convex_plBall 2)
    (isCompact_plBall 2)).exists_inverse hj
  have hball : ball (0 : Fin 2 → ℝ) 1 ⊆ plBall 2 :=
    plBall_eq_closedBall 2 ▸ ball_subset_closedBall
  have hC := isClosed_sdiff_image hφ isOpen_ball (hj.isPiecewiseAffineOn.1.mono hball)
    (hj.bijOn.injOn.mono hball) fun x hx ↦ hD (hj.bijOn.mapsTo (hball hx))
  have hDc : IsCompact D := hj.bijOn.image_eq ▸
    (isCompact_plBall 2).image_of_continuousOn hj.isPiecewiseAffineOn.1
  have hmeet : ∀ y ∈ D ∩ (S \ j '' ball 0 1), (j ∘ Φ ∘ p) y = y := fun y hy ↦ by
    have hpy : p y ∈ plSphere 1 := by
      have h := hp.bijOn.mapsTo hy.1
      rw [plBall_eq_closedBall, mem_closedBall_zero_iff] at h
      rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm]
      refine h.antisymm (not_lt.1 fun hlt ↦ hy.2.2 ⟨p y, mem_ball_zero_iff.2 hlt, hpj.2 hy.1⟩)
    simp only [Function.comp_apply, hΦs hpy, id, hpj.2 hy.1]
  obtain ⟨T, hT, hTD, hTC⟩ := IsPiecewiseAffineBijOn.exists_union hDc.isClosed hC
    (hj.comp (hΦ.comp hp)) (.of_affine (ContinuousAffineMap.id ℝ _) (bijOn_id _))
    (fun y hy ↦ hmeet y hy) fun y hy ↦ ⟨y, hy, hmeet y hy⟩
  rw [show D ∪ S \ j '' ball 0 1 = S from Subset.antisymm (union_subset hD sdiff_subset)
    fun y hy ↦ (em (y ∈ j '' ball 0 1)).imp
      (fun ⟨x, hx, e⟩ ↦ e ▸ hj.bijOn.mapsTo (hball hx)) fun h ↦ ⟨hy, h⟩] at hT
  refine ⟨T, hT, fun x hx ↦ ?_, hTC⟩
  rw [hTD (hj.bijOn.mapsTo hx), Function.comp_apply, Function.comp_apply, hpj.1 hx]

omit [FiniteDimensional ℝ E] in
/-- A bijection of a set carries cells in it to cells. -/
theorem isPLCell_image_of_subset {T : E → E} (hT : IsPiecewiseAffineBijOn T S S) {n : ℕ}
    {B R : Set E} (hB : Ends.IsPLCell n B R) (hBS : B ⊆ S) :
    Ends.IsPLCell n (T '' B) (T '' R) :=
  hB.image ⟨hT.isPiecewiseAffineOn.mono hBS, (hT.bijOn.injOn.mono hBS).bijOn_image⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The image of a part cut out. -/
theorem image_sdiff_of_bijOn {T : E → E} (hT : BijOn T S S) {B : Set E} (hB : B ⊆ S) :
    T '' (S \ B) = S \ T '' B := by
  rw [hT.injOn.image_sdiff, inter_eq_right.2 hB, hT.image_eq]

/-- The complement of a small square in the middle of the top face. -/
theorem isPLCell_compl_top {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    Ends.IsPLCell 1 (plSphere 2 \ (fun y ↦ Ends.wallPoint 1 (y, 1 / 2)) '' ball 0 ε)
      ((fun y ↦ Ends.wallPoint 1 (y, 1 / 2)) '' sphere 0 ε) := by
  let i : (Fin 2 → ℝ) →ᴬ[ℝ] Fin 3 → ℝ := (Ends.wallPoint 1).comp
    ((ContinuousAffineMap.id ℝ (Fin 2 → ℝ)).prod (ContinuousAffineMap.const ℝ _ (1 / 2 : ℝ)))
  have hi' : (fun y ↦ Ends.wallPoint 1 (y, 1 / 2)) = i := by funext y; simp [i]
  rw [hi']
  have hinj : Function.Injective i := fun x y h ↦ by
    simpa [i] using Ends.wallPoint_injective (n := 1)
      (show Ends.wallPoint 1 (x, (1 / 2 : ℝ)) = Ends.wallPoint 1 (y, 1 / 2) by simpa [i] using h)
  set cup := Ends.wallPoint 1 '' (plBall 2 ×ˢ {0} ∪ plSphere 1 ×ˢ Icc (0 : ℝ) (1 / 2))
  have htop : ∀ s : Set (Fin 2 → ℝ),
      Ends.wallPoint 1 '' (s ×ˢ {(1 / 2 : ℝ)}) = i '' s := fun s ↦ by
    rw [prod_singleton, image_image, hi'.symm]
  have hcup : Ends.IsPLCell 1 cup (i '' plSphere 1) := htop _ ▸ Ends.isPLCell_cup 1
  have hmeet : cup ∩ i '' plBall 2 ⊆ i '' plSphere 1 := by
    rintro _ ⟨⟨z, hz, rfl⟩, y, hy, he⟩
    have he' : Ends.wallPoint 1 (y, (1 / 2 : ℝ)) = Ends.wallPoint 1 z := by simpa [i] using he
    have hzy := Ends.wallPoint_injective he'
    rcases hz with hz | hz
    · rw [← hzy] at hz
      norm_num at hz
    · exact ⟨y, by rw [← hzy] at hz; exact hz.1, he⟩
  convert Ends.exists_cell_cap_shell hcup hinj.injOn hmeet hε hε1 using 1
  have hun := Ends.wallPoint_image_union (n := 1)
  rw [htop] at hun
  refine Subset.antisymm (fun y hy ↦ ?_) (union_subset (fun y hy ↦ ⟨hun ▸ .inr hy, ?_⟩) ?_)
  · rcases hun.ge hy.1 with ⟨x, hx, rfl⟩ | h
    · refine .inr ⟨x, ⟨not_lt.1 fun h ↦ hy.2 ⟨x, mem_ball_zero_iff.2 h, rfl⟩, ?_⟩, rfl⟩
      rwa [plBall_eq_closedBall, mem_closedBall_zero_iff] at hx
    · exact .inl h
  · rintro ⟨x, hx, rfl⟩
    rw [mem_ball_zero_iff] at hx
    obtain ⟨x', hx', he⟩ := hmeet ⟨hy, x, by
      rw [plBall_eq_closedBall, mem_closedBall_zero_iff]; linarith, rfl⟩
    rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm, hinj he] at hx'
    linarith
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨hun ▸ .inl ⟨x, by rw [plBall_eq_closedBall]; exact mem_closedBall_zero_iff.2 hx.2,
      rfl⟩, ?_⟩
    rintro ⟨x', hx', he⟩
    rw [mem_ball_zero_iff, hinj he] at hx'
    linarith [hx.1]

/-- The complementary cell in the surface of the cube. -/
theorem isPLCell_compl_cube {j : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 3 → ℝ)}
    (hj : IsPiecewiseAffineBijOn j (plBall 2) D) (hD : D ⊆ plSphere 2) {R : ℝ} (hR : 0 < R)
    (hR1 : R < 1) : Ends.IsPLCell 1 (plSphere 2 \ j '' ball 0 R) (j '' sphere 0 R) := by
  set Sph := plSphere 2
  have hid : IsPiecewiseAffineBijOn id Sph Sph :=
    .of_affine (ContinuousAffineMap.id ℝ _) (bijOn_id _)
  have hSph : IsConvexUnion Sph := isConvexUnion_sphere hid
  have hball : ∀ {r : ℝ}, r ≤ 1 → closedBall (0 : Fin 2 → ℝ) r ⊆ plBall 2 := fun h ↦
    plBall_eq_closedBall 2 ▸ closedBall_subset_closedBall h
  obtain ⟨g, q, c, L, hg, hq, hc, hflat⟩ := exists_flat_piece hj.isPiecewiseAffineOn hj.bijOn.injOn
    fun x hx ↦ hD (hj.bijOn.mapsTo hx)
  obtain ⟨g', hg', hgg'⟩ := hSph.exists_inverse hg
  obtain ⟨S₁, Φ₁, hΦ₁, hΦ₁s, hΦ₁0⟩ := Ends.exists_cube_placement hq L
  obtain ⟨S₂, Φ₂, hΦ₂, hΦ₂s, hΦ₂0⟩ := Ends.exists_cube_placement hc (LinearEquiv.refl ℝ _)
  obtain ⟨ε₀, hε₀, hsmall⟩ := nhds_basis_closedBall.eventually_iff.1
    (hΦ₁0.and (hΦ₂0.and ((S₁.continuous.tendsto' 0 0 (map_zero _)).eventually hflat)))
  set ε := min ε₀ R
  have hε : 0 < ε := lt_min hε₀ hR
  have hεR : ε ≤ R := min_le_right _ _
  obtain ⟨ρ, hρ, hρs, -, hρn⟩ := exists_radial hε hεR hR1
  obtain ⟨T₁, hT₁, hT₁j, -⟩ := exists_supported hid hj hD (hΦ₁.comp hρ)
    fun x hx ↦ by rw [Function.comp_apply, hρs hx]; exact hΦ₁s hx
  let w : (Fin 2 → ℝ) → Fin 3 → ℝ := fun y ↦ Ends.wallPoint 1 (y, 1 / 2)
  have hw : IsPiecewiseAffineBijOn w (plBall 2) (w '' plBall 2) := by
    refine ⟨(isPiecewiseAffineOn_continuousAffineMap ((Ends.wallPoint 1).comp
      ((ContinuousAffineMap.id ℝ (Fin 2 → ℝ)).prod (ContinuousAffineMap.const ℝ _ (1 / 2 : ℝ))))
      _).congr fun y _ ↦ by simp [w], InjOn.bijOn_image fun x _ y _ h ↦ ?_⟩
    exact congrArg Prod.fst (Ends.wallPoint_injective h :)
  have hwD : w '' plBall 2 ⊆ Sph := by
    rintro _ ⟨y, hy, rfl⟩
    exact (Ends.wallPoint_image_union (n := 1)).le (.inl ⟨(y, 1 / 2), ⟨hy, rfl⟩, rfl⟩)
  obtain ⟨T₂, hT₂, hT₂w, -⟩ := exists_supported hid hw hwD hΦ₂ hΦ₂s
  obtain ⟨T₁', hT₁', hT₁inv⟩ := hSph.exists_inverse (hg.comp hT₁)
  -- the two small discs agree
  set S₃ := S₁.trans S₂.symm
  have hmap : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ ε → g (j (Φ₁ x)) = T₂ (w (S₃ x)) := fun x hx ↦ by
    have hS : ‖S₃ x‖ ≤ ε := (S₃.norm_map x).trans_le hx
    obtain ⟨h1, -, h3⟩ := hsmall (mem_closedBall_zero_iff.2 (hx.trans (min_le_left _ _)))
    obtain ⟨-, h2, -⟩ := hsmall (mem_closedBall_zero_iff.2 (hS.trans (min_le_left _ _)))
    rw [h1, h3, hT₂w _ (hball (hεR.trans hR1.le) (mem_closedBall_zero_iff.2 hS)), h2]
    simp [w, S₃]
  have hρim : ∀ P : ℝ → Prop, ∀ Q : ℝ → Prop, (∀ x ∈ plBall 2, P ‖ρ x‖ ↔ Q ‖x‖) →
      (∀ r, P r → r ≤ 1) → (∀ r, Q r → r ≤ 1) → ρ '' {x | Q ‖x‖} = {x | P ‖x‖} := by
    intro P Q hPQ hP1 hQ1
    refine Subset.antisymm ?_ fun y hy ↦ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact (hPQ x (hball le_rfl (mem_closedBall_zero_iff.2 (hQ1 _ hx)))).2 hx
    · obtain ⟨x, hx, rfl⟩ := hρ.bijOn.surjOn (hball le_rfl (mem_closedBall_zero_iff.2 (hP1 _ hy)))
      exact ⟨x, (hPQ x hx).1 hy, rfl⟩
  have himg : ∀ P Q : ℝ → Prop, (∀ x ∈ plBall 2, P ‖ρ x‖ ↔ Q ‖x‖) → (∀ r, P r → r ≤ ε) →
      (∀ r, Q r → r ≤ 1) → T₂ '' (w '' {x | P ‖x‖}) = (g ∘ T₁) '' (j '' {x | Q ‖x‖}) := by
    intro P Q hPQ hP hQ
    have e1 : (g ∘ T₁) '' (j '' {x | Q ‖x‖}) = (fun x ↦ g (j (Φ₁ x))) '' {x | P ‖x‖} := by
      rw [← hρim P Q hPQ (fun r hr ↦ (hP r hr).trans (hεR.trans hR1.le)) hQ, image_image,
        image_image]
      exact image_congr fun x hx ↦ by
        rw [Function.comp_apply, hT₁j x (hball le_rfl (mem_closedBall_zero_iff.2 (hQ _ hx)))]
        rfl
    have e2 : S₃ '' {x | P ‖x‖} = {x | P ‖x‖} :=
      Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; show P ‖S₃ x‖; rwa [S₃.norm_map])
        fun y hy ↦ ⟨S₃.symm y, show P ‖S₃.symm y‖ by rwa [S₃.symm.norm_map],
          S₃.apply_symm_apply y⟩
    rw [e1, ← e2, image_image, image_image, e2]
    exact image_congr fun x hx ↦ (hmap x (hP _ hx)).symm
  have h0 : {x : Fin 2 → ℝ | ‖x‖ < ε} = ball 0 ε ∧ {x : Fin 2 → ℝ | ‖x‖ < R} = ball 0 R ∧
      {x : Fin 2 → ℝ | ‖x‖ = ε} = sphere 0 ε ∧ {x : Fin 2 → ℝ | ‖x‖ = R} = sphere 0 R := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;> simp
  have hb := himg (· < ε) (· < R) (fun x hx ↦ (hρn x hx).1) (fun _ h ↦ h.le)
    fun _ h ↦ h.le.trans hR1.le
  have hsph := himg (· = ε) (· = R) (fun x hx ↦ (hρn x hx).2) (fun _ h ↦ h.le)
    fun _ h ↦ h.le.trans hR1.le
  rw [h0.1, h0.2.1] at hb
  rw [h0.2.2.1, h0.2.2.2] at hsph
  have hsubw : ∀ s ⊆ closedBall (0 : Fin 2 → ℝ) ε, w '' s ⊆ Sph := fun s hs ↦
    (image_mono (hs.trans (hball (hεR.trans hR1.le)))).trans hwD
  have hsubj : ∀ s ⊆ closedBall (0 : Fin 2 → ℝ) R, j '' s ⊆ Sph := fun s hs ↦ by
    rintro _ ⟨x, hx, rfl⟩
    exact hD (hj.bijOn.mapsTo (hball hR1.le (hs hx)))
  have h2 := isPLCell_image_of_subset hT₂ (isPLCell_compl_top hε (hεR.trans_lt hR1)) sdiff_subset
  rw [image_sdiff_of_bijOn hT₂.bijOn (hsubw _ ball_subset_closedBall), hb, hsph,
    ← image_sdiff_of_bijOn (hg.comp hT₁).bijOn (hsubj _ ball_subset_closedBall)] at h2
  have h3 := isPLCell_image_of_subset hT₁' h2
    (by rintro _ ⟨x, hx, rfl⟩; exact (hg.comp hT₁).bijOn.mapsTo hx.1)
  rwa [hT₁inv.1.image_image' sdiff_subset,
    hT₁inv.1.image_image' (hsubj _ sphere_subset_closedBall)] at h3

/-- **The complement of a disc is a cell.** -/
theorem isPLCell_compl (hφ : IsPiecewiseAffineBijOn φ (plSphere 2) S) {j : (Fin 2 → ℝ) → E}
    {D : Set E} (hj : IsPiecewiseAffineBijOn j (plBall 2) D) (hD : D ⊆ S) {R : ℝ} (hR : 0 < R)
    (hR1 : R < 1) : Ends.IsPLCell 1 (S \ j '' ball 0 R) (j '' sphere 0 R) := by
  have hid : IsPiecewiseAffineBijOn id (plSphere 2) (plSphere 2) :=
    .of_affine (ContinuousAffineMap.id ℝ _) (bijOn_id _)
  obtain ⟨φ', hφ', hinv⟩ := (isConvexUnion_sphere hid).exists_inverse hφ
  have hj' : IsPiecewiseAffineBijOn (φ' ∘ j) (plBall 2) (φ' '' D) :=
    (⟨hφ'.isPiecewiseAffineOn.mono hD, (hφ'.bijOn.injOn.mono hD).bijOn_image⟩ :
      IsPiecewiseAffineBijOn φ' D (φ' '' D)).comp hj
  have h := isPLCell_compl_cube hj'
    ((image_mono hD).trans hφ'.bijOn.mapsTo.image_subset) hR hR1
  have h' := h.image (f := φ)
    ⟨hφ.isPiecewiseAffineOn.mono sdiff_subset, (hφ.bijOn.injOn.mono sdiff_subset).bijOn_image⟩
  have hsub : ∀ s ⊆ closedBall (0 : Fin 2 → ℝ) R, j '' s ⊆ S := by
    rintro s hs _ ⟨x, hx, rfl⟩
    refine hD (hj.bijOn.mapsTo ?_)
    exact plBall_eq_closedBall 2 ▸ closedBall_subset_closedBall hR1.le (hs hx)
  rw [hφ.bijOn.injOn.image_sdiff, hφ.bijOn.image_eq, image_comp, image_comp,
    inter_eq_right.2 ((image_mono (hsub _ ball_subset_closedBall)).trans
      hφ'.bijOn.mapsTo.image_subset),
    hinv.2.image_image' (hsub _ ball_subset_closedBall),
    hinv.2.image_image' (hsub _ sphere_subset_closedBall)] at h'
  exact h'

end Canon.MarkedSphere
