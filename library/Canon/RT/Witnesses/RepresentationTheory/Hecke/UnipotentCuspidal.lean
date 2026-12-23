import Canon.RepresentationTheory.Hecke.UnipotentCuspidal
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section

open LaurentSeries PowerSeries Pointwise

namespace RT.Witnesses.RepresentationTheory.Hecke.UnipotentCuspidal

section Flags

variable (K : Type) [Field K]

/-- The standard symplectic form `⟨x, y⟩ = x₀ y₁ - x₁ y₀` on `K²`. -/
def symp : LinearMap.BilinForm K (Fin 2 → K) :=
  LinearMap.mk₂ K (fun x y ↦ x 0 * y 1 - x 1 * y 0)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem symp_apply (x y : Fin 2 → K) : symp K x y = x 0 * y 1 - x 1 * y 0 := rfl

/-- The line `K e₀`. -/
abbrev line : Submodule K (Fin 2 → K) := Submodule.span K {Pi.single 0 1}

theorem finrank_line : Module.finrank K (line K) = 1 :=
  finrank_span_singleton fun h ↦ one_ne_zero (α := K) (by simpa using congrFun h 0)

theorem finrank_fun_two : Module.finrank K (Fin 2 → K) = 2 := by simp

/-- The standard complete flag `0 ⊂ K e₀ ⊂ K²`. -/
def stdFlag : NatCompleteFlag K (Fin 2 → K) where
  subspace i := if i = 0 then ⊥ else if i = 1 then line K else ⊤
  monotone := monotone_nat_of_le_succ fun n ↦ by
    rcases n with _ | _ | n <;> simp
  finrank_subspace i hi := by
    rw [finrank_fun_two] at hi
    interval_cases i
    · simp
    · simpa using finrank_line K
    · simp

/-- The Lagrangian flag `0 ⊂ K e₀` in `(K², ⟨,⟩)`. -/
def lagrangianFlag : IsotropicFlag (symp K) 1 where
  subspace i := if i = 0 then ⊥ else line K
  monotone a b hab := by
    fin_cases a <;> fin_cases b <;> simp_all
  finrank_subspace i := by
    fin_cases i
    · simp
    · simpa using finrank_line K
  isotropic x hx y hy := by
    simp only [Fin.last, show (⟨1, by omega⟩ : Fin 2) ≠ 0 from by decide, if_false] at hx hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
    simp [symp_apply]

/-- `(K², ⟨x, y⟩ = x₀ y₁ - x₁ y₀)` is a symplectic space of rank `1`. -/
theorem symp_isSymplecticOfRank : (symp K).IsSymplecticOfRank 1 where
  finiteDimensional := inferInstance
  isAlt x := by rw [symp_apply, mul_comm, sub_self]
  nondegenerate := by
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have h0 := hx (Pi.single 0 1)
      have h1 := hx (Pi.single 1 1)
      simp only [symp_apply] at h0 h1
      simp at h0 h1
      ext i; fin_cases i <;> simp [h0, h1]
    · have h0 := hx (Pi.single 0 1)
      have h1 := hx (Pi.single 1 1)
      simp only [symp_apply] at h0 h1
      simp at h0 h1
      ext i; fin_cases i <;> simp [h0, h1]
  finrank_eq := by simp

end Flags

/-- **Model.** The standard complete flag `0 ⊂ F_2 e₀ ⊂ F_2²` (§0.4 with `q = 2`, `n = 2`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.4. -/
def natCompleteFlagModel : NatCompleteFlag (ZMod 2) (Fin 2 → ZMod 2) := stdFlag (ZMod 2)

/-- **Model.** The Lagrangian flag `0 ⊂ F_2 e₀` in symplectic `F_2²`
(§0.5 with `q = 2`, `m = r = 1`, `k = 0`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.5. -/
def isotropicFlagModel : IsotropicFlag (symp (ZMod 2)) 1 := lagrangianFlag (ZMod 2)

/-- **Model.** The symplectic plane `F_2²` with `⟨x, y⟩ = x₀ y₁ - x₁ y₀`: finite-dimensional of
dimension `2 = 2 · 1`, alternating and nondegenerate (§0.5 with `q = 2`, `n = 1`: `Sp_2(F_2)`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.5. -/
theorem isSymplecticOfRankModel : (symp (ZMod 2)).IsSymplecticOfRank 1 :=
  symp_isSymplecticOfRank (ZMod 2)

section Lattice

variable {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf]

/-- The lattice `a O ⊕ b O ⊆ Kf²`. -/
def lat (a b : Kf) : Submodule O (Fin 2 → Kf) :=
  Submodule.span O {Pi.single 0 a, Pi.single 1 b}

theorem mem_lat {a b : Kf} {x : Fin 2 → Kf} :
    x ∈ lat (O := O) a b ↔ x 0 ∈ Submodule.span O {a} ∧ x 1 ∈ Submodule.span O {b} := by
  rw [lat, Submodule.mem_span_pair]
  simp only [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, d, rfl⟩
    exact ⟨⟨c, by simp⟩, ⟨d, by simp⟩⟩
  · rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
    exact ⟨c, d, by ext i; fin_cases i <;> simp [hc, hd]⟩

theorem single_zero_mem_lat (a b : Kf) : Pi.single 0 a ∈ lat (O := O) a b :=
  Submodule.subset_span (by simp)

theorem single_one_mem_lat (a b : Kf) : Pi.single 1 b ∈ lat (O := O) a b :=
  Submodule.subset_span (by simp)

theorem isLattice_lat {a b : Kf} (ha : a ≠ 0) (hb : b ≠ 0) : (lat (O := O) a b).IsLattice Kf where
  fg := Submodule.fg_span ((Set.finite_singleton _).insert _)
  span_eq_top := by
    rw [eq_top_iff]
    intro x _
    have h0 : Pi.single 0 a ∈ Submodule.span Kf (lat (O := O) a b : Set (Fin 2 → Kf)) :=
      Submodule.subset_span (single_zero_mem_lat a b)
    have h1 : Pi.single 1 b ∈ Submodule.span Kf (lat (O := O) a b : Set (Fin 2 → Kf)) :=
      Submodule.subset_span (single_one_mem_lat a b)
    have e : x = (x 0 * a⁻¹) • Pi.single 0 a + (x 1 * b⁻¹) • Pi.single 1 b := by
      ext i; fin_cases i <;> simp [ha, hb]
    rw [e]
    exact add_mem (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)

theorem lat_mono {a b a' b' : Kf} (ha : a ∈ Submodule.span O {a'})
    (hb : b ∈ Submodule.span O {b'}) : lat (O := O) a b ≤ lat a' b' := fun x hx ↦ by
  rw [mem_lat] at hx ⊢
  exact ⟨Submodule.span_singleton_le_iff_mem _ _ |>.2 ha hx.1,
    Submodule.span_singleton_le_iff_mem _ _ |>.2 hb hx.2⟩

theorem smul_lat (c a b : Kf) : c • lat (O := O) a b = lat (c * a) (c * b) := by
  have e0 : c • (Pi.single 0 a : Fin 2 → Kf) = Pi.single 0 (c * a) := by
    ext i; fin_cases i <;> simp
  have e1 : c • (Pi.single 1 b : Fin 2 → Kf) = Pi.single 1 (c * b) := by
    ext i; fin_cases i <;> simp
  rw [lat, Submodule.smul_span, Set.smul_set_insert, Set.smul_set_singleton, e0, e1, lat]

theorem hasVolume_lat (a b : Kf) (ϖ : Kf) (r : ℤ) (h : a * b = ϖ ^ (-r)) :
    (lat (O := O) a b).HasVolume Matrix.detRowAlternating ϖ r := by
  unfold Submodule.HasVolume
  rw [← h]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    obtain ⟨hx₀, hy₀⟩ := mem_lat.1 (x 0).2
    obtain ⟨hx₁, hy₁⟩ := mem_lat.1 (x 1).2
    obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.1 hx₀
    obtain ⟨d₀, hd₀⟩ := Submodule.mem_span_singleton.1 hy₀
    obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.1 hx₁
    obtain ⟨d₁, hd₁⟩ := Submodule.mem_span_singleton.1 hy₁
    change Matrix.det (Matrix.of fun i ↦ ((x i : Fin 2 → Kf))) ∈ _
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply]
    rw [← hc₀, ← hd₀, ← hc₁, ← hd₁]
    refine Submodule.mem_span_singleton.2 ⟨c₀ * d₁ - d₀ * c₁, ?_⟩
    simp only [Algebra.smul_def, map_sub, map_mul]
    ring
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    refine Submodule.subset_span
      ⟨![⟨_, single_zero_mem_lat (O := O) a b⟩, ⟨_, single_one_mem_lat (O := O) a b⟩], ?_⟩
    change Matrix.det (Matrix.of ![Pi.single 0 a, Pi.single 1 b]) = a * b
    simp [Matrix.det_fin_two]

theorem mul_mem_one_iff {a x : Kf} (ha : a ≠ 0) :
    x * a ∈ (1 : Submodule O Kf) ↔ x ∈ Submodule.span O {a⁻¹} := by
  rw [Submodule.mem_one, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨o, ho⟩
    exact ⟨o, by rw [Algebra.smul_def, ho, mul_assoc, mul_inv_cancel₀ ha, mul_one]⟩
  · rintro ⟨o, rfl⟩
    exact ⟨o, by rw [Algebra.smul_def, mul_assoc, inv_mul_cancel₀ ha, mul_one]⟩

theorem dualSubmodule_lat {a b : Kf} (ha : a ≠ 0) (hb : b ≠ 0) :
    (symp Kf).dualSubmodule (lat (O := O) a b) = lat b⁻¹ a⁻¹ := by
  ext x
  rw [LinearMap.BilinForm.mem_dualSubmodule, mem_lat]
  constructor
  · intro h
    have h0 := h _ (single_zero_mem_lat a b)
    have h1 := h _ (single_one_mem_lat a b)
    simp only [symp_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, zero_sub, sub_zero,
      neg_mem_iff] at h0 h1
    exact ⟨(mul_mem_one_iff hb).1 h1, (mul_mem_one_iff ha).1 h0⟩
  · rintro ⟨hx₀, hx₁⟩ y hy
    obtain ⟨hy₀, hy₁⟩ := mem_lat.1 hy
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hx₀
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx₁
    obtain ⟨e, he⟩ := Submodule.mem_span_singleton.1 hy₀
    obtain ⟨f, hf⟩ := Submodule.mem_span_singleton.1 hy₁
    refine Submodule.mem_one.2 ⟨c * f - d * e, ?_⟩
    rw [symp_apply, ← hc, ← hd, ← he, ← hf]
    simp only [Algebra.smul_def, map_sub, map_mul]
    field_simp

variable (π : O)

/-- `ϖ^{-s} ∈ O ϖ^{-t}` for `s ≤ t`, `ϖ = π` in `Kf`. -/
theorem zpow_mem_span {s t : ℤ} (hϖ : algebraMap O Kf π ≠ 0) (h : s ≤ t) :
    algebraMap O Kf π ^ (-s) ∈ Submodule.span O {algebraMap O Kf π ^ (-t)} := by
  refine Submodule.mem_span_singleton.2 ⟨π ^ (t - s).toNat, ?_⟩
  rw [Algebra.smul_def, map_pow, ← zpow_natCast, ← zpow_add₀ hϖ]
  congr 1
  omega

/-- The chain `L_j = ϖ^{-⌈j/2⌉} O ⊕ ϖ^{-⌊j/2⌋} O`. -/
def chainLat (j : ℤ) : Submodule O (Fin 2 → Kf) :=
  lat (algebraMap O Kf π ^ (-(j - j / 2))) (algebraMap O Kf π ^ (-(j / 2)))

variable {π}

theorem isLattice_chainLat (hϖ : algebraMap O Kf π ≠ 0) (j : ℤ) :
    (chainLat (Kf := Kf) π j).IsLattice Kf :=
  isLattice_lat (zpow_ne_zero _ hϖ) (zpow_ne_zero _ hϖ)

theorem chainLat_mono (hϖ : algebraMap O Kf π ≠ 0) {j j' : ℤ} (h : j ≤ j') :
    chainLat (Kf := Kf) π j ≤ chainLat π j' :=
  lat_mono (zpow_mem_span π hϖ (by omega)) (zpow_mem_span π hϖ (by omega))

theorem hasVolume_chainLat (hϖ : algebraMap O Kf π ≠ 0) (j : ℤ) :
    (chainLat (Kf := Kf) π j).HasVolume Matrix.detRowAlternating (algebraMap O Kf π) j :=
  hasVolume_lat _ _ _ _ (by rw [← zpow_add₀ hϖ]; congr 1; omega)

theorem smul_chainLat (hϖ : algebraMap O Kf π ≠ 0) (j : ℤ) :
    algebraMap O Kf π • chainLat (Kf := Kf) π j = chainLat π (j - 2) := by
  rw [chainLat, smul_lat, chainLat, ← zpow_one_add₀ hϖ, ← zpow_one_add₀ hϖ]
  congr 2 <;> omega

theorem dualSubmodule_chainLat (hϖ : algebraMap O Kf π ≠ 0) (j : ℤ) :
    (symp Kf).dualSubmodule (chainLat (Kf := Kf) π j) = chainLat π (-j) := by
  rw [chainLat, dualSubmodule_lat (zpow_ne_zero _ hϖ) (zpow_ne_zero _ hϖ), chainLat,
    ← zpow_neg, ← zpow_neg]
  congr 2 <;> omega

/-- `ω = det` is a volume form for `⟨,⟩`: `det(x₀, x₁)² = det(⟨x_i, x_j⟩)`. -/
theorem det_sq_eq (x : Fin (2 * 1) → Fin 2 → Kf) :
    Matrix.detRowAlternating (R := Kf) (n := Fin 2) x ^ 2 =
      (Matrix.of fun i j ↦ symp Kf (x i) (x j)).det := by
  change Matrix.det (Matrix.of fun i : Fin 2 ↦ x i) ^ 2 =
    Matrix.det (Matrix.of fun i j : Fin 2 ↦ symp Kf (x i) (x j))
  simp only [Matrix.det_fin_two, Matrix.of_apply, symp_apply]
  ring

/-- The `SL_2` periodic lattice chain over any `O ⊆ Kf` with uniformiser image `ϖ ≠ 0`. -/
def sl2Chain (hϖ : algebraMap O Kf π ≠ 0) :
    PeriodicLatticeChain (O := O) (n := 2) (Matrix.detRowAlternating (R := Kf) (n := Fin 2))
      (algebraMap O Kf π) where
  lattice := chainLat π
  isLattice := isLattice_chainLat hϖ
  mono j := chainLat_mono hϖ (by omega)
  hasVolume := hasVolume_chainLat hϖ
  periodic := smul_chainLat hϖ

/-- The `Sp_2` periodic self-dual chain (`m = 1`, `k = 0`, `r = 1`, `N = ℤ`). -/
def sp2Chain (hϖ : algebraMap O Kf π ≠ 0) :
    PeriodicSelfDualLatticeChain (O := O) (symp Kf) 1 0 1
      (Matrix.detRowAlternating (R := Kf) (n := Fin 2)) det_sq_eq (algebraMap O Kf π) where
  lattice j := chainLat π j.1
  isLattice j := isLattice_chainLat hϖ j.1
  mono _ _ h := chainLat_mono hϖ h
  dual j := dualSubmodule_chainLat hϖ j.1
  periodic j := smul_chainLat hϖ j.1
  hasVolume j := hasVolume_chainLat hϖ j.1

end Lattice

/-- `ε ≠ 0` in `F_2((ε))`. -/
theorem algebraMap_X_ne_zero :
    algebraMap (ZMod 2)⟦X⟧ (ZMod 2)⸨X⸩ PowerSeries.X ≠ 0 := by
  rw [ne_eq, ← map_zero (algebraMap (ZMod 2)⟦X⟧ (ZMod 2)⸨X⸩)]
  exact fun h ↦ PowerSeries.X_ne_zero (HahnSeries.ofPowerSeries_injective h)

/-- **Model.** The standard periodic lattice chain of `SL_2` over `O = F_2[[ε]] ⊆ F_2((ε))`:
`L_j = ε^{-⌈j/2⌉} O ⊕ ε^{-⌊j/2⌋} O`, `vol(L_j) = j` for `ω = det`, `ε L_j = L_{j-2}`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.7 (`n = 2`, `q = 2`). -/
def periodicLatticeChainModel :
    PeriodicLatticeChain (O := (ZMod 2)⟦X⟧) (n := 2)
      (Matrix.detRowAlternating (R := (ZMod 2)⸨X⸩) (n := Fin 2))
      (algebraMap (ZMod 2)⟦X⟧ (ZMod 2)⸨X⸩ PowerSeries.X) :=
  sl2Chain algebraMap_X_ne_zero

/-- **Model.** The standard periodic self-dual lattice chain of `Sp_2` over
`O = F_2[[ε]] ⊆ F_2((ε))`, `⟨x, y⟩ = x₀y₁ - x₁y₀`: `L_j = ε^{-⌈j/2⌉} O ⊕ ε^{-⌊j/2⌋} O`,
`L_j^# = L_{-j}`, `ε L_j = L_{j-2}`, `vol(L_j) = j`, `j ∈ N = ℤ`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.8 (`m = r = 1`, `k = l = 0`). -/
def periodicSelfDualLatticeChainModel :
    PeriodicSelfDualLatticeChain (O := (ZMod 2)⟦X⟧) (symp (ZMod 2)⸨X⸩) 1 0 1
      (Matrix.detRowAlternating (R := (ZMod 2)⸨X⸩) (n := Fin 2)) det_sq_eq
      (algebraMap (ZMod 2)⟦X⟧ (ZMod 2)⸨X⸩ PowerSeries.X) :=
  sp2Chain algebraMap_X_ne_zero

section GL2

variable (K : Type) [Field K]

theorem fin_two_ne_cases {i j : Fin 2} (h : i ≠ j) : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
  fin_cases i <;> fin_cases j <;> simp_all

/-- The matrices of `GL_2(K)` with `(i, j)` entry `0`, `i ≠ j`. -/
def entryZero (i j : Fin 2) (hij : i ≠ j) : Subgroup (GL (Fin 2) K) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) K) i j = 0}
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] at hg hh ⊢
    rcases fin_two_ne_cases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hg, hh]
  one_mem' := by simp [Matrix.one_apply_ne hij]
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    have e : ∀ a b, ((g⁻¹ : GL (Fin 2) K) * (g : Matrix (Fin 2) (Fin 2) K)) a b =
        (1 : Matrix (Fin 2) (Fin 2) K) a b := fun a b ↦ by rw [Units.inv_mul]
    have e1 := e i j
    have e2 := e j j
    rw [Matrix.one_apply_ne hij] at e1
    rw [Matrix.one_apply_eq] at e2
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at e1 e2
    rcases fin_two_ne_cases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [hg, mul_zero, zero_add] at e1 e2
      exact (mul_eq_zero.1 e1).resolve_right (right_ne_zero_of_mul_eq_one e2)
    · simp only [hg, mul_zero, add_zero] at e1 e2
      exact (mul_eq_zero.1 e1).resolve_right (right_ne_zero_of_mul_eq_one e2)

/-- The Borel subgroup `B` of upper triangular matrices. -/
abbrev borel : Subgroup (GL (Fin 2) K) := entryZero K 1 0 (by decide)

/-- The diagonal torus `T`. -/
abbrev diagTorus : Subgroup (GL (Fin 2) K) := entryZero K 0 1 (by decide) ⊓ borel K

variable {K}

/-- The `(i, j)` entry of `g ∈ B`. -/
abbrev ent (g : borel K) (i j : Fin 2) : K := ((g : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) i j

theorem diag_ne_zero (g : borel K) :
    ent g 0 0 ≠ 0 ∧ ent g 1 1 ≠ 0 := by
  have hd := Matrix.det_ne_zero_of_left_inverse (Units.inv_mul (g : GL (Fin 2) K))
  have h10 : ((g : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := g.2
  rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hd
  exact ⟨left_ne_zero_of_mul hd, right_ne_zero_of_mul hd⟩

/-- The diagonal part `diag(g₀₀, g₁₁)` of `g ∈ B`. -/
def diagPart (g : borel K) : GL (Fin 2) K where
  val := Matrix.diagonal ![ent g 0 0, ent g 1 1]
  inv := Matrix.diagonal
    ![(ent g 0 0)⁻¹, (ent g 1 1)⁻¹]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> simp [(diag_ne_zero g).1, (diag_ne_zero g).2]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> simp [(diag_ne_zero g).1, (diag_ne_zero g).2]

theorem diagPart_mem (g : borel K) : diagPart g ∈ diagTorus K :=
  ⟨by simp [entryZero, diagPart], by simp [entryZero, diagPart]⟩

/-- The Levi projection `B → T`, `g ↦ diag(g₀₀, g₁₁)` (the quotient by `U_B`). -/
def leviProj : borel K →* diagTorus K where
  toFun g := ⟨diagPart g, diagPart_mem g⟩
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagPart, ent]
  map_mul' g h := by
    have hg : ((g : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := g.2
    have hh : ((h : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := h.2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagPart, ent, Matrix.mul_apply, Fin.sum_univ_two, hg, hh]

end GL2

/-- The Coxeter element `c = [[0, 1], [1, 1]]` of `GL_2(F_2)`, a generator of `F_4^×`. -/
def coxeterElt : GL (Fin 2) (ZMod 2) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 1] (by decide)

theorem coxeterElt_notMem_borel : coxeterElt ∉ borel (ZMod 2) := by
  change ¬ (!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 = 0
  decide

theorem top_notMem_borelConjugates :
    (⊤ : Subgroup (GL (Fin 2) (ZMod 2))) ∉
      {P | ∃ g : GL (Fin 2) (ZMod 2), P = (borel (ZMod 2)).map (MulAut.conj g).toMonoidHom} := by
  rintro ⟨g, hg⟩
  have hmem : g * coxeterElt * g⁻¹ ∈ (borel (ZMod 2)).map (MulAut.conj g).toMonoidHom :=
    hg ▸ Subgroup.mem_top _
  obtain ⟨b, hb, e⟩ := Subgroup.mem_map.1 hmem
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_left_inj, mul_right_inj] at e
  exact coxeterElt_notMem_borel (e ▸ hb)

/-- The group `G` itself, whose ideal is `⊥`, is not a proper `F`-stable parabolic.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.2. -/
theorem bot_notMem_properParabolics {k H ι X Y : Type} [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
    [Module.Finite ℤ Y] (D : FiniteReductiveData k H ι X Y) :
    (⊥ : Ideal H) ∉ D.properParabolics :=
  fun h ↦ h.2 rfl



end RT.Witnesses.RepresentationTheory.Hecke.UnipotentCuspidal
