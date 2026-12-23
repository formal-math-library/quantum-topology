/-
Normal forms of a few half lines of the plane.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.Germs

/-!
# Few half lines of the plane in normal form

A PL homeomorphism of the plane that commutes with the positive multiples carries one, two or
three different half lines from the origin onto a half line, a line, or a line with a half line
on one side.

## Main results

* `HandleCalculus.Shadow.exists_planeAut_half`, `exists_planeAut_line`,
  `exists_planeAut_triple`: the normal forms.
* `HandleCalculus.Shadow.liftPlane`: a homeomorphism of the plane acting on the first two of four
  coordinates.
-/

noncomputable section

open Set Function Topology Canon Canon.Ends

namespace HandleCalculus.Shadow

variable {s : Set (ℝ × ℝ)}

/-- The first coordinate of the plane is piecewise affine. -/
theorem isPiecewiseAffineOn_fst : IsPiecewiseAffineOn (fun p : ℝ × ℝ => p.1) s :=
  isPiecewiseAffineOn_continuousAffineMap (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap s

/-- The second coordinate of the plane is piecewise affine. -/
theorem isPiecewiseAffineOn_snd : IsPiecewiseAffineOn (fun p : ℝ × ℝ => p.2) s :=
  isPiecewiseAffineOn_continuousAffineMap (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap s

/-- A PL homeomorphism of the plane that fixes the origin and commutes with the positive
multiples. -/
structure IsPlaneAut (φ : (ℝ × ℝ) ≃ (ℝ × ℝ)) : Prop where
  toFun_pa : IsPiecewiseAffineOn φ univ
  invFun_pa : IsPiecewiseAffineOn φ.symm univ
  map_smul : ∀ t : ℝ, 0 ≤ t → ∀ p, φ (t • p) = t • φ p

/-- Composites of such homeomorphisms are such. -/
theorem IsPlaneAut.trans {φ ψ : (ℝ × ℝ) ≃ (ℝ × ℝ)} (hφ : IsPlaneAut φ) (hψ : IsPlaneAut ψ) :
    IsPlaneAut (φ.trans ψ) where
  toFun_pa := hψ.toFun_pa.comp hφ.toFun_pa (mapsTo_univ _ _)
  invFun_pa := hφ.invFun_pa.comp hψ.invFun_pa (mapsTo_univ _ _)
  map_smul t ht p := by simp [hφ.map_smul t ht, hψ.map_smul t ht]

/-- The origin is fixed. -/
theorem IsPlaneAut.map_zero {φ : (ℝ × ℝ) ≃ (ℝ × ℝ)} (hφ : IsPlaneAut φ) : φ 0 = 0 := by
  simpa using hφ.map_smul 0 le_rfl 0

/-- The half line from the origin through `d`. -/
def ray (d : ℝ × ℝ) : Set (ℝ × ℝ) := {p | ∃ t : ℝ, 0 ≤ t ∧ t • d = p}

/-- Half lines go to half lines. -/
theorem IsPlaneAut.mem_ray_iff {φ : (ℝ × ℝ) ≃ (ℝ × ℝ)} (hφ : IsPlaneAut φ) (d p : ℝ × ℝ) :
    p ∈ ray d ↔ φ p ∈ ray (φ d) := by
  simp only [ray, mem_ofPred_eq]
  refine exists_congr fun t => and_congr_right fun ht => ?_
  rw [← hφ.map_smul t ht, φ.injective.eq_iff]

/-- The linear map that sends `u` to `(1, 0)` and `v` to `(0, 1)`. -/
def planeBasis (u v : ℝ × ℝ) (h : u.1 * v.2 - u.2 * v.1 ≠ 0) : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun p := ((u.1 * v.2 - u.2 * v.1)⁻¹ * (v.2 * p.1 - v.1 * p.2),
    (u.1 * v.2 - u.2 * v.1)⁻¹ * (u.1 * p.2 - u.2 * p.1))
  invFun p := (u.1 * p.1 + v.1 * p.2, u.2 * p.1 + v.2 * p.2)
  left_inv p := by ext <;> field_simp <;> ring
  right_inv p := by ext <;> field_simp <;> ring

/-- Changes of basis are such homeomorphisms. -/
theorem isPlaneAut_planeBasis (u v : ℝ × ℝ) (h : u.1 * v.2 - u.2 * v.1 ≠ 0) :
    IsPlaneAut (planeBasis u v h) where
  toFun_pa :=
    (isPiecewiseAffineOn_const_mul _ (isPiecewiseAffineOn_sub
      (isPiecewiseAffineOn_const_mul _ isPiecewiseAffineOn_fst)
      (isPiecewiseAffineOn_const_mul _ isPiecewiseAffineOn_snd))).prodMk
    (isPiecewiseAffineOn_const_mul _ (isPiecewiseAffineOn_sub
      (isPiecewiseAffineOn_const_mul _ isPiecewiseAffineOn_snd)
      (isPiecewiseAffineOn_const_mul _ isPiecewiseAffineOn_fst)))
  invFun_pa :=
    (isPiecewiseAffineOn_add (isPiecewiseAffineOn_const_mul _ isPiecewiseAffineOn_fst)
      (isPiecewiseAffineOn_const_mul _ isPiecewiseAffineOn_snd)).prodMk
    (isPiecewiseAffineOn_add (isPiecewiseAffineOn_const_mul _ isPiecewiseAffineOn_fst)
      (isPiecewiseAffineOn_const_mul _ isPiecewiseAffineOn_snd))
  map_smul t _ p := by
    simp only [planeBasis, Equiv.coe_fn_mk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.smul_mk]
    ext <;> ring

/-- The basis vectors go to the axes. -/
theorem planeBasis_apply_self (u v : ℝ × ℝ) (h : u.1 * v.2 - u.2 * v.1 ≠ 0) :
    planeBasis u v h u = (1, 0) ∧ planeBasis u v h v = (0, 1) := by
  constructor <;> ext <;> simp only [planeBasis, Equiv.coe_fn_mk] <;> field_simp <;> ring

/-- The crease along the second axis. -/
def planeBend : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun p := (p.1 - p.2, p.1 + p.2 - |p.1 - p.2|)
  invFun p := ((p.1 + p.2 + |p.1|) / 2, (p.2 + |p.1| - p.1) / 2)
  left_inv p := by
    ext
    · simp
      ring
    · simp
  right_inv p := by
    have : ((p.1 + p.2 + |p.1|) / 2) - (p.2 + |p.1| - p.1) / 2 = p.1 := by ring
    ext
    · simp only [this]
    · simp only [this]
      ring

/-- The crease is such a homeomorphism. -/
theorem isPlaneAut_planeBend : IsPlaneAut planeBend where
  toFun_pa := (isPiecewiseAffineOn_sub isPiecewiseAffineOn_fst isPiecewiseAffineOn_snd).prodMk
    (isPiecewiseAffineOn_sub (isPiecewiseAffineOn_add isPiecewiseAffineOn_fst
      isPiecewiseAffineOn_snd) ((isPiecewiseAffineOn_abs univ).comp (isPiecewiseAffineOn_sub
        isPiecewiseAffineOn_fst isPiecewiseAffineOn_snd) (mapsTo_univ _ _)))
  invFun_pa := by
    have habs : IsPiecewiseAffineOn (fun p : ℝ × ℝ => |p.1|) univ :=
      (isPiecewiseAffineOn_abs univ).comp isPiecewiseAffineOn_fst (mapsTo_univ _ _)
    refine ((isPiecewiseAffineOn_const_mul 2⁻¹ (isPiecewiseAffineOn_add (isPiecewiseAffineOn_add
      isPiecewiseAffineOn_fst isPiecewiseAffineOn_snd) habs)).prodMk (isPiecewiseAffineOn_const_mul
      2⁻¹ (isPiecewiseAffineOn_sub (isPiecewiseAffineOn_add isPiecewiseAffineOn_snd habs)
        isPiecewiseAffineOn_fst))).congr fun p _ => ?_
    simp only [planeBend, Equiv.coe_fn_symm_mk]
    ext <;> ring
  map_smul t ht p := by
    have : |t * p.1 - t * p.2| = t * |p.1 - p.2| := by rw [← mul_sub, abs_mul, abs_of_nonneg ht]
    simp only [planeBend, Equiv.coe_fn_mk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, this,
      Prod.smul_mk]
    ext <;> ring

theorem ray_one_zero : ray ((1 : ℝ), (0 : ℝ)) = halfGraph := by
  ext ⟨a, b⟩
  simp [ray, halfGraph]
  grind

/-- One half line in normal form. -/
theorem exists_planeAut_half {d : ℝ × ℝ} (hd : d ≠ 0) :
    ∃ φ, IsPlaneAut φ ∧ φ d = (1, 0) ∧ ∀ p, p ∈ ray d ↔ φ p ∈ halfGraph := by
  have h : d.1 * d.1 - d.2 * (-d.2) ≠ 0 := by
    intro h0
    refine hd (Prod.ext ?_ ?_) <;> simp <;>
      nlinarith [sq_nonneg d.1, sq_nonneg d.2]
  refine ⟨planeBasis d (-d.2, d.1) h, isPlaneAut_planeBasis d (-d.2, d.1) h,
    (planeBasis_apply_self d (-d.2, d.1) h).1, fun p => ?_⟩
  rw [(isPlaneAut_planeBasis d (-d.2, d.1) h).mem_ray_iff, (planeBasis_apply_self d (-d.2, d.1) h).1, ray_one_zero]

/-- Two different half lines in normal form. -/
theorem exists_planeAut_line {d d' : ℝ × ℝ} (hd : d ≠ 0) (hd' : d' ≠ 0)
    (hne : ∀ t : ℝ, 0 < t → d' ≠ t • d) :
    ∃ φ, ∃ c : ℝ, IsPlaneAut φ ∧ 0 < c ∧ φ d = (1, 0) ∧ φ d' = (-c, 0) ∧
      ∀ p, p ∈ ray d ∪ ray d' ↔ φ p ∈ lineGraph := by
  suffices h : ∃ φ, ∃ c : ℝ, IsPlaneAut φ ∧ 0 < c ∧ φ d = (1, 0) ∧ φ d' = (-c, 0) by
    obtain ⟨φ, c, hφ, hc, h1, h2⟩ := h
    refine ⟨φ, c, hφ, hc, h1, h2, fun p => ?_⟩
    rw [mem_union, hφ.mem_ray_iff d, hφ.mem_ray_iff d', h1, h2]
    obtain ⟨a, b⟩ := φ p
    constructor
    · rintro (⟨t, ht, he⟩ | ⟨t, ht, he⟩) <;> simp [lineGraph] at he ⊢ <;> grind
    · intro hb
      simp only [lineGraph, mem_ofPred_eq] at hb
      rcases le_total 0 a with ha | ha
      · exact Or.inl ⟨a, ha, by simp [hb]⟩
      · exact Or.inr ⟨-a / c, div_nonneg (by linarith) hc.le, by simp [hb, hc.ne']⟩
  by_cases hD : d.1 * d'.2 - d.2 * d'.1 = 0
  · obtain ⟨φ, hφ, h1, -⟩ := exists_planeAut_half hd
    obtain ⟨t, ht⟩ : ∃ t : ℝ, d' = t • d := by
      obtain ⟨a, b⟩ := d
      obtain ⟨a', b'⟩ := d'
      simp only [ne_eq, Prod.mk_eq_zero, not_and] at hd
      simp only at hD
      by_cases ha : a = 0
      · subst ha
        have hb := hd rfl
        refine ⟨b' / b, Prod.ext ?_ ?_⟩ <;> simp_all
      · refine ⟨a' / a, Prod.ext ?_ ?_⟩ <;> simp <;> field_simp
        linarith
    have ht0 : t < 0 := by
      rcases lt_trichotomy t 0 with h | h | h
      · exact h
      · exact absurd (by simp [ht, h]) hd'
      · exact absurd ht (hne t h)
    have h : d.1 * d.1 - d.2 * (-d.2) ≠ 0 := by
      intro h0
      refine hd (Prod.ext ?_ ?_) <;> simp <;> nlinarith [sq_nonneg d.1, sq_nonneg d.2]
    refine ⟨_, -t, isPlaneAut_planeBasis d (-d.2, d.1) h, by linarith,
      (planeBasis_apply_self d (-d.2, d.1) h).1, ?_⟩
    have h1 := (planeBasis_apply_self d (-d.2, d.1) h).1
    simp only [planeBasis, Equiv.coe_fn_mk, Prod.mk.injEq, ht, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at h1 ⊢
    constructor
    · linear_combination t * h1.1
    · linear_combination t * h1.2
  · refine ⟨_, 1, (isPlaneAut_planeBasis d d' hD).trans isPlaneAut_planeBend, one_pos, ?_, ?_⟩
    · simp [(planeBasis_apply_self d d' hD).1, planeBend]
    · simp [(planeBasis_apply_self d d' hD).2, planeBend]

/-- Three different half lines in normal form. -/
theorem exists_planeAut_triple {d d' d'' : ℝ × ℝ} (hd : d ≠ 0) (hd' : d' ≠ 0) (hd'' : d'' ≠ 0)
    (hne : ∀ t : ℝ, 0 < t → d' ≠ t • d) (hne₁ : ∀ t : ℝ, 0 < t → d'' ≠ t • d)
    (hne₂ : ∀ t : ℝ, 0 < t → d'' ≠ t • d') :
    ∃ φ, ∃ c : ℝ, IsPlaneAut φ ∧ 0 < c ∧ φ d = (1, 0) ∧ φ d' = (-c, 0) ∧ φ d'' = (0, 1) ∧
      ∀ p, p ∈ ray d ∪ ray d' ∪ ray d'' ↔ φ p ∈ tripleGraph := by
  obtain ⟨φ, c, hφ, hc, h1, h2, hline⟩ := exists_planeAut_line hd hd' hne
  have hb : (φ d'').2 ≠ 0 := by
    intro h0
    rcases (hline d'').2 h0 with ⟨t, ht, he⟩ | ⟨t, ht, he⟩ <;>
      rcases ht.eq_or_lt with rfl | ht'
    · exact hd'' (by simpa using he.symm)
    · exact hne₁ t ht' he.symm
    · exact hd'' (by simpa using he.symm)
    · exact hne₂ t ht' he.symm
  have hD : ((1 : ℝ), (0 : ℝ)).1 * (φ d'').2 - ((1 : ℝ), (0 : ℝ)).2 * (φ d'').1 ≠ 0 := by simpa
  refine ⟨_, c, hφ.trans (isPlaneAut_planeBasis (1, 0) (φ d'') hD), hc, ?_, ?_, ?_, fun p => ?_⟩
  · rw [Equiv.trans_apply, h1]
    exact (planeBasis_apply_self _ _ hD).1
  · rw [Equiv.trans_apply, h2]
    simp [planeBasis, hb, mul_comm]
  · rw [Equiv.trans_apply]
    exact (planeBasis_apply_self _ _ hD).2
  · rw [mem_union, hline p, hφ.mem_ray_iff, (isPlaneAut_planeBasis _ _ hD).mem_ray_iff,
      (planeBasis_apply_self _ _ hD).2, Equiv.trans_apply]
    have hl : φ p ∈ lineGraph ↔ (planeBasis (1, 0) (φ d'') hD (φ p)).2 = 0 := by
      simp [planeBasis, lineGraph, hb]
    rw [hl]
    obtain ⟨a, b⟩ := planeBasis (1, 0) (φ d'') hD (φ p)
    simp [ray, tripleGraph]
    grind

/-- A homeomorphism of the plane acting on the first two of four coordinates. -/
def liftPlane (φ : (ℝ × ℝ) ≃ (ℝ × ℝ)) : (Fin 4 → ℝ) ≃ (Fin 4 → ℝ) where
  toFun y := ![(φ (y 0, y 1)).1, (φ (y 0, y 1)).2, y 2, y 3]
  invFun y := ![(φ.symm (y 0, y 1)).1, (φ.symm (y 0, y 1)).2, y 2, y 3]
  left_inv y := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp

@[simp] theorem liftPlane_apply (φ : (ℝ × ℝ) ≃ (ℝ × ℝ)) (y : Fin 4 → ℝ) :
    liftPlane φ y = ![(φ (y 0, y 1)).1, (φ (y 0, y 1)).2, y 2, y 3] := rfl

/-- The lift of a PL homeomorphism of the plane is one. -/
theorem isPLAut_liftPlane {φ : (ℝ × ℝ) ≃ (ℝ × ℝ)} (hφ : IsPlaneAut φ) : IsPLAut (liftPlane φ) := by
  have key : ∀ {ψ : (ℝ × ℝ) → (ℝ × ℝ)}, IsPiecewiseAffineOn ψ univ → IsPiecewiseAffineOn
      (fun y : Fin 4 → ℝ => ![(ψ (y 0, y 1)).1, (ψ (y 0, y 1)).2, y 2, y 3]) univ := by
    intro ψ hψ
    have h : IsPiecewiseAffineOn (fun y : Fin 4 → ℝ => ψ (y 0, y 1)) univ :=
      hψ.comp ((isPiecewiseAffineOn_coord 0).prodMk (isPiecewiseAffineOn_coord 1))
        (mapsTo_univ _ _)
    refine isPiecewiseAffineOn_pi fun i => ?_
    fin_cases i
    · exact (isPiecewiseAffineOn_fst (s := univ)).comp h (mapsTo_univ _ _)
    · exact (isPiecewiseAffineOn_snd (s := univ)).comp h (mapsTo_univ _ _)
    · exact isPiecewiseAffineOn_coord 2
    · exact isPiecewiseAffineOn_coord 3
  exact ⟨key hφ.toFun_pa, key hφ.invFun_pa⟩

end HandleCalculus.Shadow
