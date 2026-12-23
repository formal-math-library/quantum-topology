import Canon.RepresentationTheory.Smooth.OrthogonalSet
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

noncomputable section

open Set MeasureTheory

namespace OrthogonalSetSanity

/-- The roots `±α` of `PGL₂` in `X^*(A) = Hom(ℤ, ℤ)`: `α = id`. -/
def rootP : Fin 2 ↪ Module.Dual ℤ ℤ :=
  ⟨fun i => (![1, -1] : Fin 2 → ℤ) i • LinearMap.id, fun i j h => by
    have := LinearMap.congr_fun h 1
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at this⟩

/-- The coroots `±α^∨ = ±2` of `PGL₂` in `X_*(A) = ℤ`. -/
def corootP : Fin 2 ↪ ℤ :=
  ⟨![2, -2], fun i j h => by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h⟩

@[simp] theorem rootP_apply (i : Fin 2) :
    rootP i = (![1, -1] : Fin 2 → ℤ) i • LinearMap.id := rfl

@[simp] theorem corootP_apply (i : Fin 2) : corootP i = ![2, -2] i := rfl

/-- The root datum of `PGL₂`: `⟨α, x⟩ = x`, `α^∨ = 2`. -/
def pgl2 : RootPairing (Fin 2) ℤ (Module.Dual ℤ ℤ) ℤ where
  toLinearMap := (Module.Dual.eval ℤ ℤ).flip
  root := rootP
  coroot := corootP
  root_coroot_two i := by fin_cases i <;> norm_num [rootP_apply, corootP_apply]
  reflectionPerm _ := Equiv.swap 0 1
  reflectionPerm_root i j := by
    fin_cases i <;> fin_cases j <;> ext <;> norm_num [rootP_apply, corootP_apply]
  reflectionPerm_coroot i j := by
    fin_cases i <;> fin_cases j <;> norm_num [rootP_apply, corootP_apply]

theorem pairing_root (i : Fin 2) (x : ℤ) : pgl2.toLinearMap (pgl2.root i) x = ![1, -1] i * x :=
  rfl

theorem coroot_apply (i : Fin 2) : pgl2.coroot i = ![2, -2] i := rfl

/-- The base `{α}` (the Borel `B`). -/
def base0 : pgl2.Base where
  support := {0}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton' fun r h => by
      simpa [pgl2, rootP_apply] using LinearMap.congr_fun h 1
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton' fun r h => by simpa [pgl2, corootP_apply] using h
  root_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp, by ext; simp [pgl2, rootP_apply]⟩)
  coroot_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp, by simp [pgl2, corootP_apply]⟩)

/-- The base `{-α}` (the opposite Borel `B̄`). -/
def base1 : pgl2.Base where
  support := {1}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton' fun r h => by
      simpa [pgl2, rootP_apply] using LinearMap.congr_fun h 1
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton' fun r h => by simpa [pgl2, corootP_apply] using h
  root_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp, by ext; simp [pgl2, rootP_apply]⟩)
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
  coroot_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp, by simp [pgl2, corootP_apply]⟩)
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)

theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

theorem isPos_one_iff (b : pgl2.Base) : b.IsPos 1 ↔ ¬ b.IsPos 0 :=
  RootPairing.Base.IsPos.neg_iff_not b 0

theorem isPos_base0 (i : Fin 2) : base0.IsPos i ↔ i = 0 := by
  have h0 : base0.IsPos 0 :=
    RootPairing.Base.isPos_of_mem_support (b := base0) (Finset.mem_singleton_self 0)
  rcases fin2_cases i with rfl | rfl
  · exact ⟨fun _ => rfl, fun _ => h0⟩
  · exact ⟨fun h => ((isPos_one_iff base0).mp h h0).elim, fun h => absurd h (by decide)⟩

theorem isPos_base1 (i : Fin 2) : base1.IsPos i ↔ i = 1 := by
  have h1 : base1.IsPos 1 :=
    RootPairing.Base.isPos_of_mem_support (b := base1) (Finset.mem_singleton_self 1)
  rcases fin2_cases i with rfl | rfl
  · exact ⟨fun h => ((isPos_one_iff base1).mp h1 h).elim, fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => rfl, fun _ => h1⟩

theorem of_adj {b b' : pgl2.Base} {i : Fin 2} (h : {j | b.IsPos j ∧ ¬ b'.IsPos j} = {i}) :
    b.IsPos i ∧ ¬ b'.IsPos i := by
  have hi : i ∈ {j | b.IsPos j ∧ ¬ b'.IsPos j} := by rw [h]; exact mem_singleton i
  exact hi

theorem adj01 : {j | base0.IsPos j ∧ ¬ base1.IsPos j} = {0} := by
  ext j; rcases fin2_cases j with rfl | rfl <;> simp [isPos_base0, isPos_base1]

open Classical in
/-- The family `H_B(g)`: `2 = α^∨` on `B`, `0` on `B̄`. -/
def xHB (b : pgl2.Base) : ℤ := if b.IsPos 0 then 2 else 0

/-- Test (`H_B(g)` is a positive orthogonal set): `x_B = α^∨`, `x_{B̄} = 0` is a positive
`(G,A)`-orthogonal set (`x_B - x_{B̄} = 1 • α^∨`, `x_{B̄} - x_B = 1 • (-α)^∨`).
Catalogue: nt-def-g-a-orthogonal-set. -/
theorem isOrthogonalSet_xHB : pgl2.IsOrthogonalSet (Ici 0) xHB := by
  intro b b' i h
  obtain ⟨hb, hb'⟩ := of_adj h
  refine ⟨1, by simp, ?_⟩
  rcases fin2_cases i with rfl | rfl
  · norm_num [xHB, hb, hb', coroot_apply]
  · rw [isPos_one_iff] at hb
    rw [isPos_one_iff, not_not] at hb'
    norm_num [xHB, hb, hb', coroot_apply]

/-- Non-instance: the negated family `x_B = -α^∨`, `x_{B̄} = 0` is not positive
(`x_B - x_{B̄} = -1 • α^∨`).
Catalogue: nt-def-g-a-orthogonal-set. -/
theorem not_isOrthogonalSet_neg : ¬ pgl2.IsOrthogonalSet (Ici 0) (fun b => -xHB b) := by
  intro h
  obtain ⟨r, hr, he⟩ := h base0 base1 0 adj01
  simp [xHB, isPos_base0, isPos_base1, coroot_apply] at he hr
  omega

open Classical in
/-- Non-instance: `x_B = 1`, `x_{B̄} = 0` is not a `(G,A)`-orthogonal set in `X_*(A)`: the
difference `1` is not an integral multiple of `α^∨ = 2`.
Catalogue: nt-def-g-a-orthogonal-set. -/
theorem not_isOrthogonalSet_odd :
    ¬ pgl2.IsOrthogonalSet univ (fun b => if b.IsPos 0 then (1 : ℤ) else 0) := by
  intro h
  obtain ⟨r, -, he⟩ := h base0 base1 0 adj01
  simp [isPos_base0, isPos_base1, coroot_apply] at he
  omega

theorem base_eq (b : pgl2.Base) : b = base0 ∨ b = base1 := by
  obtain ⟨i, hi⟩ := b.support_nonempty
  have hs : b.support = {i} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => ?_⟩
    by_contra hji
    have hpi := RootPairing.Base.isPos_of_mem_support (b := b) hi
    have hpj := RootPairing.Base.isPos_of_mem_support (b := b) hj
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · exact hji rfl
    · exact (isPos_one_iff b).mp hpj hpi
    · exact (isPos_one_iff b).mp hpi hpj
    · exact hji rfl
  obtain ⟨s, _, _, _, _⟩ := b
  dsimp only at hs
  subst hs
  rcases fin2_cases i with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Degenerate case: on `PGL₂` a family is both a positive and a negative `(G,A)`-orthogonal set
iff it is constant, `x_B = x_{B̄}` (the only coefficient in `Ici 0 ∩ Iic 0` is `r = 0`).
Catalogue: nt-def-g-a-orthogonal-set. -/
theorem isOrthogonalSet_Ici_and_Iic_iff (x : pgl2.Base → ℤ) :
    pgl2.IsOrthogonalSet (Ici 0) x ∧ pgl2.IsOrthogonalSet (Iic 0) x ↔ x base0 = x base1 := by
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨r₁, hr₁, he₁⟩ := h₁ base0 base1 0 adj01
    obtain ⟨r₂, hr₂, he₂⟩ := h₂ base0 base1 0 adj01
    simp [coroot_apply] at he₁ he₂ hr₁ hr₂
    omega
  · intro hx
    have hc : ∀ b b' : pgl2.Base, x b = x b' := fun b b' => by
      rcases base_eq b with rfl | rfl <;> rcases base_eq b' with rfl | rfl <;> simp [hx]
    exact ⟨fun b b' _ _ => ⟨0, by simp, by simp [hc b b']⟩,
      fun b b' _ _ => ⟨0, by simp, by simp [hc b b']⟩⟩

theorem leviRootSet_zero : pgl2.leviRootSet {0} = ∅ := by
  ext i; rcases fin2_cases i with rfl | rfl <;>
    simp [RootPairing.leviRootSet, RootPairing.negRootSet, pgl2]

theorem leviRootSet_one : pgl2.leviRootSet {1} = ∅ := by
  ext i; rcases fin2_cases i with rfl | rfl <;>
    simp [RootPairing.leviRootSet, RootPairing.negRootSet, pgl2]

theorem leviRootSet_univ : pgl2.leviRootSet univ = univ := by
  ext i; simp [RootPairing.leviRootSet, RootPairing.negRootSet]

theorem unip_singleton (i : Fin 2) : pgl2.unipotentRadicalRootSet {i} = {i} := by
  rcases fin2_cases i with rfl | rfl
  · rw [RootPairing.unipotentRadicalRootSet, leviRootSet_zero, sdiff_empty]
  · rw [RootPairing.unipotentRadicalRootSet, leviRootSet_one, sdiff_empty]

theorem root_add_ne (i j k : Fin 2) (hij : i = j) : pgl2.root k ≠ pgl2.root i + pgl2.root j := by
  subst hij
  intro hk
  have := LinearMap.congr_fun hk 1
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases k with rfl | rfl <;>
    simp [pgl2, rootP_apply] at this

theorem isParabolic_singleton (i : Fin 2) (b : pgl2.Base) (hb : ∀ j, b.IsPos j ↔ j = i) :
    b.IsParabolicRootSet {i} :=
  ⟨fun _ hi _ hj k hk => absurd hk (root_add_ne _ _ k (hi.trans hj.symm)),
    fun j hj => (hb j).mp hj⟩

/-- `P(A)` is the two Borels `{α}` and `{-α}`.
Catalogue: nt-def-g-m-orthogonal-set-2. -/
theorem mem_P_empty {Ψ : Set (Fin 2)} :
    Ψ ∈ pgl2.parabolicRootSetsWithLevi ∅ ↔ Ψ = {0} ∨ Ψ = {1} := by
  constructor
  · rintro ⟨⟨b, -, hpos⟩, hL⟩
    have hnot : ∀ i, i ∈ Ψ → pgl2.reflectionPerm i i ∈ Ψ → False := fun i h h' => by
      have : i ∈ pgl2.leviRootSet Ψ := ⟨h, h'⟩
      rw [hL] at this
      exact this
    have h01 : (0 : Fin 2) ∈ Ψ → (1 : Fin 2) ∉ Ψ := fun h0 h1 => hnot 0 h0 h1
    by_cases hb : b.IsPos 0
    · have h0 : (0 : Fin 2) ∈ Ψ := hpos hb
      left; ext j; rcases fin2_cases j with rfl | rfl
      · simp [h0]
      · simp only [mem_singleton_iff]
        exact ⟨fun h1 => (h01 h0 h1).elim, fun h => absurd h (by decide)⟩
    · have h1 : (1 : Fin 2) ∈ Ψ := hpos ((isPos_one_iff b).mpr hb)
      right; ext j; rcases fin2_cases j with rfl | rfl
      · simp only [mem_singleton_iff]
        exact ⟨fun h0 => (h01 h0 h1).elim, fun h => absurd h (by decide)⟩
      · simp [h1]
  · rintro (rfl | rfl)
    · exact ⟨⟨base0, isParabolic_singleton 0 base0 isPos_base0⟩, leviRootSet_zero⟩
    · exact ⟨⟨base1, isParabolic_singleton 1 base1 isPos_base1⟩, leviRootSet_one⟩

/-- `P(G) = {G}`: the only parabolic with Levi `G` is `G` itself (all roots).
Catalogue: nt-def-g-m-orthogonal-set-2. -/
theorem mem_P_univ {Ψ : Set (Fin 2)} : Ψ ∈ pgl2.parabolicRootSetsWithLevi univ ↔ Ψ = univ := by
  constructor
  · rintro ⟨-, hL⟩
    have : pgl2.leviRootSet Ψ ⊆ Ψ := inter_subset_left
    rw [hL] at this
    exact eq_univ_of_univ_subset this
  · rintro rfl
    exact ⟨⟨base0, fun _ _ _ _ _ _ => mem_univ _, subset_univ _⟩, leviRootSet_univ⟩

/-- `Λ_A = ℤ ⧸ span ∅`. -/
abbrev LamA := ℤ ⧸ Submodule.span ℤ (pgl2.coroot '' (∅ : Set (Fin 2)))

theorem mkA_inj (a b : ℤ) :
    (Submodule.Quotient.mk a : LamA) = Submodule.Quotient.mk b ↔ a = b := by
  rw [Submodule.Quotient.eq, image_empty, Submodule.span_empty, Submodule.mem_bot, sub_eq_zero]

theorem sep_self (i : Fin 2) : pgl2.separatingCorootImages {i} {i} = ∅ := by
  rw [RootPairing.separatingCorootImages, unip_singleton]
  have : {i} ∩ pgl2.negRootSet {i} = ∅ := by
    ext j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [RootPairing.negRootSet, pgl2]
  rw [this, image_empty, image_empty]

theorem sep_pair (i j : Fin 2) (hij : i ≠ j) :
    pgl2.separatingCorootImages {i} {j} = {pgl2.leviProjection {i} (pgl2.coroot i)} := by
  rw [RootPairing.separatingCorootImages, unip_singleton, unip_singleton]
  have : {i} ∩ pgl2.negRootSet {j} = {i} := by
    ext k
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      rcases fin2_cases k with rfl | rfl <;> simp_all [RootPairing.negRootSet, pgl2]
  rw [this, image_singleton, image_singleton]

theorem beta_pair (i j : Fin 2) (hij : i ≠ j) :
    pgl2.adjacentParabolicCoroot {i} {j} = pgl2.leviProjection {i} (pgl2.coroot i) := by
  have hS := sep_pair i j hij
  have hex : ∃ β ∈ pgl2.separatingCorootImages {i} {j},
      ∀ γ ∈ pgl2.separatingCorootImages {i} {j}, ∃ n : ℕ, 0 < n ∧ γ = n • β :=
    ⟨pgl2.leviProjection {i} (pgl2.coroot i), by rw [hS]; exact mem_singleton _, fun γ hγ =>
      ⟨1, one_pos, by rw [hS, mem_singleton_iff] at hγ; rw [hγ, one_smul]⟩⟩
  unfold RootPairing.adjacentParabolicCoroot
  rw [dif_pos hex]
  have hmem : ∀ x ∈ pgl2.separatingCorootImages {i} {j},
      x = pgl2.leviProjection {i} (pgl2.coroot i) := fun x hx => by rw [hS] at hx; exact hx
  exact hmem _ hex.choose_spec.1

theorem adj_pair (i j : Fin 2) (hij : i ≠ j) : ∃ β ∈ pgl2.separatingCorootImages {i} {j},
    ∀ γ ∈ pgl2.separatingCorootImages {i} {j}, ∃ n : ℕ, 0 < n ∧ γ = n • β := by
  rw [sep_pair i j hij]
  exact ⟨_, mem_singleton _, fun γ hγ => ⟨1, one_pos, by rw [mem_singleton_iff.mp hγ, one_smul]⟩⟩

/-- Characterisation on `PGL₂`, `M = A`: orthogonality is one condition per ordered pair of the
adjacent Borels, with `β_{B,B̄} = α^∨ = 2`, `β_{B̄,B} = -2`.
Catalogue: nt-def-g-m-orthogonal-set-2. -/
theorem isLeviOrthogonalSet_iff (S : Set ℤ) (y : Set (Fin 2) → LamA) :
    pgl2.IsLeviOrthogonalSet S ∅ y ↔
      (∃ r ∈ S, y {0} - y {1} = r • Submodule.Quotient.mk (pgl2.coroot 0)) ∧
        ∃ r ∈ S, y {1} - y {0} = r • Submodule.Quotient.mk (pgl2.coroot 1) := by
  constructor
  · intro h
    obtain ⟨r, hr, he⟩ := h {0} (mem_P_empty.mpr (Or.inl rfl)) {1}
      (mem_P_empty.mpr (Or.inr rfl)) (adj_pair 0 1 (by decide))
    obtain ⟨r', hr', he'⟩ := h {1} (mem_P_empty.mpr (Or.inr rfl)) {0}
      (mem_P_empty.mpr (Or.inl rfl)) (adj_pair 1 0 (by decide))
    rw [beta_pair 0 1 (by decide)] at he
    rw [beta_pair 1 0 (by decide)] at he'
    exact ⟨⟨r, hr, he⟩, ⟨r', hr', he'⟩⟩
  · rintro ⟨⟨r, hr, he⟩, ⟨r', hr', he'⟩⟩ Ψ hΨ Ψ' hΨ' hadj
    rcases mem_P_empty.mp hΨ with rfl | rfl <;> rcases mem_P_empty.mp hΨ' with rfl | rfl
    · obtain ⟨β, hβ, -⟩ := hadj; rw [sep_self] at hβ; exact hβ.elim
    · rw [beta_pair 0 1 (by decide)]; exact ⟨r, hr, he⟩
    · rw [beta_pair 1 0 (by decide)]; exact ⟨r', hr', he'⟩
    · obtain ⟨β, hβ, -⟩ := hadj; rw [sep_self] at hβ; exact hβ.elim

open Classical in
/-- The family `H_P(g)` for `M = A`: `2` on `P = B = {α}`, `0` on `B̄`. -/
def yHP (Ψ : Set (Fin 2)) : LamA :=
  if (0 : Fin 2) ∈ Ψ then Submodule.Quotient.mk 2 else Submodule.Quotient.mk 0

theorem yHP_zero : yHP {0} = Submodule.Quotient.mk 2 := by simp [yHP]

theorem yHP_one : yHP {1} = Submodule.Quotient.mk 0 := by simp [yHP]

/-- Test (`H_P(g)` is a positive `(G,M)`-orthogonal set), `M = A`: `y_B = α^∨`, `y_{B̄} = 0`.
Catalogue: nt-def-g-m-orthogonal-set-2. -/
theorem isLeviOrthogonalSet_yHP : pgl2.IsLeviOrthogonalSet (Ici 0) ∅ yHP := by
  rw [isLeviOrthogonalSet_iff]
  refine ⟨⟨1, by simp, ?_⟩, ⟨1, by simp, ?_⟩⟩ <;>
    rw [yHP_zero, yHP_one, one_smul, ← Submodule.Quotient.mk_sub, mkA_inj, coroot_apply] <;>
    norm_num

/-- Non-instance, `M = A`: the swapped family `y_B = 0`, `y_{B̄} = α^∨` is not positive.
Catalogue: nt-def-g-m-orthogonal-set-2. -/
theorem not_isLeviOrthogonalSet_swap :
    ¬ pgl2.IsLeviOrthogonalSet (Ici 0) ∅ (fun Ψ => yHP Ψᶜ) := by
  rw [isLeviOrthogonalSet_iff]
  rintro ⟨⟨r, hr, he⟩, -⟩
  have e0 : yHP ({0} : Set (Fin 2))ᶜ = Submodule.Quotient.mk 0 := by simp [yHP]
  have e1 : yHP ({1} : Set (Fin 2))ᶜ = Submodule.Quotient.mk 2 := by simp [yHP]
  rw [e0, e1, ← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_smul, mkA_inj,
    coroot_apply] at he
  simp at he hr
  omega

open Classical in
/-- The Weyl orbit of `µ = 1`: `µ_B = 1`, `µ_{B̄} = -1` (`µ_B` the `B`-dominant member). -/
def xMu (b : pgl2.Base) : ℤ := if b.IsPos 0 then 1 else -1

theorem isOrthogonalSet_xMu : pgl2.IsOrthogonalSet univ xMu := by
  intro b b' i h
  obtain ⟨hb, hb'⟩ := of_adj h
  refine ⟨1, mem_univ _, ?_⟩
  rcases fin2_cases i with rfl | rfl
  · norm_num [xMu, hb, hb', coroot_apply]
  · rw [isPos_one_iff] at hb
    rw [isPos_one_iff, not_not] at hb'
    norm_num [xMu, hb, hb', coroot_apply]

/-- Test (the Weyl-orbit family `(µ_B)` of §12.8 is special): `µ_B = 1`, `µ_{B̄} = -1`.
Catalogue: nt-def-special-g-a-and-g-m-orthogonal-set. -/
theorem isSpecialOrthogonalSet_xMu : pgl2.IsSpecialOrthogonalSet xMu := by
  refine ⟨isOrthogonalSet_xMu, fun b i hi => ?_⟩
  rw [pairing_root]
  by_cases hb : b.IsPos 0
  · have : i = 0 := by
      rcases fin2_cases i with rfl | rfl
      · rfl
      · exact ((isPos_one_iff b).mp hi hb).elim
    subst this; simp [xMu, hb]
  · have : i = 1 := by
      rcases fin2_cases i with rfl | rfl
      · exact (hb hi).elim
      · rfl
    subst this; simp [xMu, hb]

/-- Non-instance: the anti-dominant orbit family `x_B = -1`, `x_{B̄} = 1` is orthogonal but
not special.
Catalogue: nt-def-special-g-a-and-g-m-orthogonal-set. -/
theorem not_isSpecialOrthogonalSet_neg : ¬ pgl2.IsSpecialOrthogonalSet (fun b => -xMu b) := by
  rintro ⟨-, h⟩
  have := h base0 0 ((isPos_base0 0).mpr rfl)
  rw [pairing_root] at this
  simp [xMu, isPos_base0] at this

open Classical in
/-- Non-instance: `x_B = 1`, `x_{B̄} = 0` is dominant for every Borel but not orthogonal, so not
special.
Catalogue: nt-def-special-g-a-and-g-m-orthogonal-set. -/
theorem not_isSpecialOrthogonalSet_odd :
    ¬ pgl2.IsSpecialOrthogonalSet (fun b => if b.IsPos 0 then (1 : ℤ) else 0) :=
  fun h => not_isOrthogonalSet_odd h.1

theorem mem_rootVanishing_empty (z : ℤ) : z ∈ pgl2.rootVanishingSubspace ∅ := by
  simp [RootPairing.rootVanishingSubspace]

open Classical in
/-- The orbit family in `Λ_A`: `µ_B = 1`, `µ_{B̄} = -1`. -/
def yMu (Ψ : Set (Fin 2)) : LamA :=
  if (0 : Fin 2) ∈ Ψ then Submodule.Quotient.mk 1 else Submodule.Quotient.mk (-1)

/-- Test, `M = A`: the orbit family `µ_B = 1`, `µ_{B̄} = -1` is a special `(G,A)`-orthogonal set
in the `(G,M)` form (each `µ_P` in `closure a_P^+`).
Catalogue: nt-def-special-g-a-and-g-m-orthogonal-set. -/
theorem isSpecialLeviOrthogonalSet_yMu : pgl2.IsSpecialLeviOrthogonalSet ∅ yMu := by
  have a0 : yMu {0} = Submodule.Quotient.mk 1 := by simp [yMu]
  have a1 : yMu {1} = Submodule.Quotient.mk (-1) := by simp [yMu]
  refine ⟨(isLeviOrthogonalSet_iff _ _).mpr ⟨⟨1, mem_univ _, ?_⟩, ⟨1, mem_univ _, ?_⟩⟩, ?_⟩
  · rw [a0, a1, one_smul, ← Submodule.Quotient.mk_sub, mkA_inj, coroot_apply]; norm_num
  · rw [a0, a1, one_smul, ← Submodule.Quotient.mk_sub, mkA_inj, coroot_apply]; norm_num
  · intro Ψ hΨ
    rcases mem_P_empty.mp hΨ with rfl | rfl
    · refine ⟨1, one_pos, 1, mem_rootVanishing_empty 1, by simp [yMu], fun i hi => ?_⟩
      rw [unip_singleton, mem_singleton_iff] at hi
      subst hi; rw [pairing_root]; simp
    · refine ⟨1, one_pos, -1, mem_rootVanishing_empty (-1), by simp [yMu], fun i hi => ?_⟩
      rw [unip_singleton, mem_singleton_iff] at hi
      subst hi; rw [pairing_root]; simp

/-- Non-instance, `M = A`: the anti-dominant family `µ_B = -1`, `µ_{B̄} = 1` is not special.
Catalogue: nt-def-special-g-a-and-g-m-orthogonal-set. -/
theorem not_isSpecialLeviOrthogonalSet_neg :
    ¬ pgl2.IsSpecialLeviOrthogonalSet ∅ (fun Ψ => -yMu Ψ) := by
  rintro ⟨-, h⟩
  obtain ⟨n, hn, z, -, hz, hpos⟩ := h {0} (mem_P_empty.mpr (Or.inl rfl))
  have h0 := hpos 0 (by rw [unip_singleton]; exact mem_singleton 0)
  rw [pairing_root] at h0
  have e : yMu {0} = Submodule.Quotient.mk 1 := by simp [yMu]
  beta_reduce at hz
  rw [e, ← Submodule.Quotient.mk_neg, ← Submodule.Quotient.mk_smul, mkA_inj] at hz
  simp at h0
  rw [hz] at h0
  simp at h0
  omega

/-- `Λ_G = ℤ ⧸ span {±2} = ℤ/2`. -/
abbrev LamG := ℤ ⧸ Submodule.span ℤ (pgl2.coroot '' (univ : Set (Fin 2)))

theorem mem_span_coroot_iff (m : ℤ) : m ∈ Submodule.span ℤ (range pgl2.coroot) ↔ 2 ∣ m := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    simp [Fin.sum_univ_two, coroot_apply] at hc
    exact ⟨c 0 - c 1, by linarith⟩
  · rintro ⟨k, rfl⟩
    exact ⟨![k, 0], by simp [Fin.sum_univ_two, coroot_apply]; ring⟩

theorem mkG_eq_zero (m : ℤ) : (Submodule.Quotient.mk m : LamG) = 0 ↔ 2 ∣ m := by
  rw [Submodule.Quotient.mk_eq_zero, image_univ, mem_span_coroot_iff]

theorem sep_univ : pgl2.separatingCorootImages univ univ = ∅ := by
  rw [RootPairing.separatingCorootImages, RootPairing.unipotentRadicalRootSet, leviRootSet_univ,
    sdiff_self, empty_inter, image_empty, image_empty]

/-- Degenerate (`M = G`, `Λ_G = ℤ/2`): the family at the nonzero torsion point `1 ∈ Λ_G` is
special (its image in `a_G` is `0`, in the closure of the unique chamber).
Catalogue: nt-def-special-g-a-and-g-m-orthogonal-set. -/
theorem isSpecialLeviOrthogonalSet_univ :
    pgl2.IsSpecialLeviOrthogonalSet univ (fun _ => (Submodule.Quotient.mk 1 : LamG)) := by
  refine ⟨fun Ψ hΨ Ψ' hΨ' hadj => ?_, fun Ψ hΨ => ?_⟩
  · rw [mem_P_univ.mp hΨ, mem_P_univ.mp hΨ', sep_univ] at hadj
    obtain ⟨β, hβ, -⟩ := hadj
    exact hβ.elim
  · refine ⟨2, two_pos, 0, Submodule.zero_mem _, ?_, fun i hi => ?_⟩
    · rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_zero, eq_comm, mkG_eq_zero]
      exact ⟨1, by simp⟩
    · rw [mem_P_univ.mp hΨ, RootPairing.unipotentRadicalRootSet, leviRootSet_univ, sdiff_self]
        at hi
      exact hi.elim

/-- `M = A`, `P = B`: `x_B` is the point `x_B` itself (the only Borel in `B`).
Catalogue: nt-con-the-point-x-p-attached-to-a-parabolic-subgroup-from-a-g-a-or. -/
theorem orthogonalSetPoint_borel :
    pgl2.orthogonalSetPoint xHB ∅ {0} = (Submodule.Quotient.mk 2 : LamA) := by
  have hex : ∃ b : pgl2.Base, {i | b.IsPos i} ⊆ {0} :=
    ⟨base0, fun i hi => (isPos_base0 i).mp hi⟩
  unfold RootPairing.orthogonalSetPoint
  rw [dif_pos hex]
  have hb : hex.choose.IsPos 0 := by
    by_contra h
    have := hex.choose_spec ((isPos_one_iff _).mpr h)
    exact absurd (mem_singleton_iff.mp this) (by decide)
  show Submodule.Quotient.mk (xHB hex.choose) = _
  rw [xHB, if_pos hb]

/-- `M = G`: `x_G` is the common image in `Λ_G = ℤ/2` of the orbit family `±1`, the nonzero
element (not the junk `0`).
Catalogue: nt-con-the-point-x-p-attached-to-a-parabolic-subgroup-from-a-g-a-or. -/
theorem orthogonalSetPoint_univ : pgl2.orthogonalSetPoint xMu univ univ =
    (Submodule.Quotient.mk 1 : LamG) ∧ (Submodule.Quotient.mk 1 : LamG) ≠ 0 := by
  refine ⟨?_, fun h => by rw [mkG_eq_zero] at h; omega⟩
  have hex : ∃ b : pgl2.Base, {i | b.IsPos i} ⊆ univ := ⟨base0, subset_univ _⟩
  unfold RootPairing.orthogonalSetPoint
  rw [dif_pos hex, xMu]
  split_ifs
  · rfl
  · rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, mkG_eq_zero]
    exact ⟨-1, by norm_num⟩

/-- Characterisation on `PGL₂`: `x ∈ Λ_M^0` iff a representative lies in the coroot lattice `2ℤ`.
Catalogue: nt-def-volume-of-the-convex-hull-of-a-positive-orthogonal-set. -/
theorem mem_kernel_iff (L : Set (Fin 2)) (m : ℤ) :
    (Submodule.Quotient.mk m : ℤ ⧸ Submodule.span ℤ (pgl2.coroot '' L)) ∈
      pgl2.leviCorootKernel L ↔ 2 ∣ m := by
  rw [RootPairing.leviCorootKernel, LinearMap.mem_ker, ← Submodule.mkQ_apply,
    Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_span_coroot_iff]

/-- `M = A`: `Λ_A^0` is the coroot lattice `2ℤ`: it contains `α^∨ = 2` but not `1 ∈ X_*(A)`.
Catalogue: nt-def-volume-of-the-convex-hull-of-a-positive-orthogonal-set. -/
theorem leviCorootKernel_empty :
    (Submodule.Quotient.mk 2 : LamA) ∈ pgl2.leviCorootKernel ∅ ∧
      (Submodule.Quotient.mk 1 : LamA) ∉ pgl2.leviCorootKernel ∅ := by
  rw [mem_kernel_iff, mem_kernel_iff]
  exact ⟨by norm_num, by norm_num⟩

/-- `M = G`: `Λ_G^0 = 0`.
Catalogue: nt-def-volume-of-the-convex-hull-of-a-positive-orthogonal-set. -/
theorem leviCorootKernel_univ : pgl2.leviCorootKernel univ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [mem_kernel_iff] at hx
  rw [Submodule.mem_bot, mkG_eq_zero]
  exact hx

/-- The generator `α^∨` of `Λ_A^0`. -/
def g2 : pgl2.leviCorootKernel ∅ :=
  ⟨Submodule.Quotient.mk 2, leviCorootKernel_empty.1⟩

theorem coe_smul_g2 (n : ℤ) :
    ((n • g2 : pgl2.leviCorootKernel ∅) : LamA) = Submodule.Quotient.mk (n * 2) := by
  rw [Submodule.coe_smul]
  show n • (Submodule.Quotient.mk 2 : LamA) = _
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul]

theorem bij_g2 : Function.Bijective (LinearMap.toSpanSingleton ℤ _ g2) := by
  refine ⟨fun a b h => ?_, fun z => ?_⟩
  · have := congrArg Subtype.val h
    change ((a • g2 : pgl2.leviCorootKernel ∅) : LamA) = ((b • g2 : _) : LamA) at this
    rw [coe_smul_g2, coe_smul_g2, mkA_inj] at this
    omega
  · obtain ⟨x, hx⟩ := z
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨k, rfl⟩ := (mem_kernel_iff ∅ m).mp hx
    refine ⟨k, Subtype.ext ?_⟩
    change ((k • g2 : pgl2.leviCorootKernel ∅) : LamA) = _
    rw [coe_smul_g2, mul_comm]

/-- `ℤ ≃ Λ_A^0`, `n ↦ n α^∨`. -/
def eqvA : ℤ ≃ₗ[ℤ] pgl2.leviCorootKernel ∅ := LinearEquiv.ofBijective _ bij_g2

/-- The basis `{α^∨}` of `Λ_A^0`. -/
def eA : Module.Basis (Fin 1) ℤ (pgl2.leviCorootKernel ∅) :=
  (Module.Basis.singleton (Fin 1) ℤ).map eqvA

theorem eA_repr (z : pgl2.leviCorootKernel ∅) (k : Fin 1) : eA.repr z k = eqvA.symm z := by
  show (Module.Basis.singleton (Fin 1) ℤ).repr (eqvA.symm z) k = _
  rw [Module.Basis.singleton_repr]

theorem coe_eqvA (n : ℤ) : ((eqvA n : pgl2.leviCorootKernel ∅) : LamA) =
    Submodule.Quotient.mk (n * 2) :=
  coe_smul_g2 n

/-- Characterisation, `M = A`: the volume is the Lebesgue volume of the hull of the translated
points in coroot coordinates (`n α^∨ ↦ n`).
Catalogue: nt-def-volume-of-the-convex-hull-of-a-positive-orthogonal-set. -/
theorem volume_empty_eq (s : Set LamA) : pgl2.convexHullVolume ∅ eA s =
    volume (convexHull ℝ ((fun n : ℤ => fun _ : Fin 1 => (n : ℝ)) ''
      {n | Submodule.Quotient.mk (n * 2) + Classical.epsilon (· ∈ s) ∈ s})) := by
  unfold RootPairing.convexHullVolume
  congr 2
  ext v
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨eqvA.symm z, ?_, funext fun k => by rw [eA_repr]⟩
    show _ ∈ s
    rwa [← coe_eqvA, LinearEquiv.apply_symm_apply]
  · rintro ⟨n, hn, rfl⟩
    refine ⟨eqvA n, by rwa [coe_eqvA], funext fun k => by rw [eA_repr,
      LinearEquiv.symm_apply_apply]⟩

theorem volume_hull_pair (a b : ℝ) (h : b = a + 1) :
    volume (convexHull ℝ {(fun _ : Fin 1 => b), fun _ => a}) = 1 := by
  subst h
  rw [pair_comm, convexHull_pair]
  have : segment ℝ (fun _ : Fin 1 => a) (fun _ => a + 1) = Icc (fun _ => a) (fun _ => a + 1) := by
    ext f
    constructor
    · rintro ⟨s, t, hs, ht, hst, rfl⟩
      have e : s * a + t * (a + 1) = a + t := by linear_combination a * hst
      refine ⟨fun k => ?_, fun k => ?_⟩ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
      · linarith
      · linarith
    · rintro ⟨h1, h2⟩
      have h1 := h1 0
      have h2 := h2 0
      refine ⟨1 - (f 0 - a), f 0 - a, by linarith, by linarith, by ring, funext fun k => ?_⟩
      rw [Subsingleton.elim k 0]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  rw [this, Real.volume_Icc_pi]
  simp

theorem volume_singleton_fin1 (v : Fin 1 → ℝ) : volume ({v} : Set (Fin 1 → ℝ)) = 0 := by
  rw [← Icc_self, Real.volume_Icc_pi]
  simp

/-- Test (the normalisation of §24.7): in `Λ_A = ℤ` two points one coroot step apart
(`y_B - y_{B̄} = α^∨`) span a hull of volume `1`, wherever they sit.
Catalogue: nt-def-volume-of-the-convex-hull-of-a-positive-orthogonal-set. -/
theorem convexHullVolume_pair (c : ℤ) : pgl2.convexHullVolume ∅ eA
    {Submodule.Quotient.mk (c + 2), Submodule.Quotient.mk c} = 1 := by
  rw [volume_empty_eq]
  set s : Set LamA := {Submodule.Quotient.mk (c + 2), Submodule.Quotient.mk c}
  have hmem : Classical.epsilon (· ∈ s) ∈ s := Classical.epsilon_spec ⟨_, mem_insert _ _⟩
  rcases hmem with h | h
  · have : {n : ℤ | Submodule.Quotient.mk (n * 2) + Classical.epsilon (· ∈ s) ∈ s} = {0, -1} := by
      ext n
      rw [mem_ofPred_eq, h]
      simp only [s, mem_insert_iff, mem_singleton_iff,
        ← Submodule.Quotient.mk_add, mkA_inj]
      omega
    rw [this, image_pair]
    exact volume_hull_pair _ _ (by push_cast; ring)
  · have : {n : ℤ | Submodule.Quotient.mk (n * 2) + Classical.epsilon (· ∈ s) ∈ s} = {1, 0} := by
      ext n
      rw [mem_singleton_iff] at h
      rw [mem_ofPred_eq, h]
      simp only [s, mem_insert_iff, mem_singleton_iff,
        ← Submodule.Quotient.mk_add, mkA_inj]
      omega
    rw [this, image_pair]
    exact volume_hull_pair _ _ (by push_cast; ring)

/-- Degenerate, `M = A`: a single point has volume `0`.
Catalogue: nt-def-volume-of-the-convex-hull-of-a-positive-orthogonal-set. -/
theorem convexHullVolume_singleton (c : ℤ) :
    pgl2.convexHullVolume ∅ eA {Submodule.Quotient.mk c} = 0 := by
  rw [volume_empty_eq]
  have hmem := Classical.epsilon_spec (p := (· ∈ ({Submodule.Quotient.mk c} : Set LamA)))
    ⟨_, mem_singleton _⟩
  have : {n : ℤ | Submodule.Quotient.mk (n * 2) + Classical.epsilon
      (· ∈ ({Submodule.Quotient.mk c} : Set LamA)) ∈ ({Submodule.Quotient.mk c} : Set LamA)} =
      {0} := by
    ext n
    rw [mem_singleton_iff.mp hmem]
    simp only [mem_singleton_iff, mem_ofPred_eq, ← Submodule.Quotient.mk_add, mkA_inj]
    omega
  rw [this, image_singleton, convexHull_singleton, volume_singleton_fin1]

instance : Subsingleton (pgl2.leviCorootKernel univ) := by
  rw [leviCorootKernel_univ]; infer_instance

/-- The empty basis of `Λ_G^0 = 0`. -/
def eG : Module.Basis (Fin 0) ℤ (pgl2.leviCorootKernel univ) := Module.Basis.empty _

/-- Dimension zero (`M = G`, `Λ_G^0 = 0`): the hull of any nonempty set of points has volume `1`
(the point `ℝ^0`), whence `v_G = 1`.
Catalogue: nt-def-volume-of-the-convex-hull-of-a-positive-orthogonal-set. -/
theorem convexHullVolume_univ {s : Set LamG} (hs : s.Nonempty) :
    pgl2.convexHullVolume univ eG s = 1 := by
  unfold RootPairing.convexHullVolume
  have hne : (convexHull ℝ {v : Fin 0 → ℝ | ∃ z : pgl2.leviCorootKernel univ,
      (z : LamG) + Classical.epsilon (· ∈ s) ∈ s ∧ v = fun k => (eG.repr z k : ℝ)}).Nonempty :=
    ⟨_, subset_convexHull ℝ _ ⟨0, by simpa using Classical.epsilon_spec hs, rfl⟩⟩
  obtain ⟨v, hv⟩ := hne
  rw [volume_pi, Measure.pi_of_empty (x := v)]
  exact Measure.dirac_apply_of_mem hv

/-- The group `ℤ²`, multiplicatively. -/
abbrev Gp := Multiplicative (ℤ × ℤ)

/-- `A = ℤ × 0`. -/
abbrev Ap : Subgroup Gp := Subgroup.zpowers (Multiplicative.ofAdd (1, 0))

/-- `U_B = 0 × ℤ`. -/
abbrev U0 : Subgroup Gp := Subgroup.zpowers (Multiplicative.ofAdd (0, 1))

/-- `U_{B̄} = ℤ (1, 1)`. -/
abbrev U1 : Subgroup Gp := Subgroup.zpowers (Multiplicative.ofAdd (1, 1))

/-- `H_A = pr₁ : A → X_*(A) = ℤ`. -/
def HA : Ap →* Multiplicative ℤ :=
  (AddMonoidHom.toMultiplicative (AddMonoidHom.fst ℤ ℤ)).comp Ap.subtype

theorem hc_U0 (p q : ℤ) :
    Subgroup.harishChandraMap Ap U0 ⊥ HA (Multiplicative.ofAdd (p, q)) = p := by
  have hex : ∃ m : Ap, ∃ u ∈ U0, ∃ k ∈ (⊥ : Subgroup Gp),
      Multiplicative.ofAdd (p, q) = m * u * k :=
    ⟨⟨Multiplicative.ofAdd (1, 0) ^ p, Subgroup.zpow_mem_zpowers _ _⟩,
      Multiplicative.ofAdd (0, 1) ^ q, Subgroup.zpow_mem_zpowers _ _, 1, Subgroup.one_mem _, by
        apply Multiplicative.toAdd.injective
        ext <;> simp⟩
  unfold Subgroup.harishChandraMap
  rw [dif_pos hex]
  obtain ⟨u, hu, k, hk, he⟩ := hex.choose_spec
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp hex.choose.2
  obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hu
  rw [Subgroup.mem_bot] at hk
  rw [← ha, ← ht, hk] at he
  have h1 := congrArg (fun x : Gp => (Multiplicative.toAdd x).1) he
  show (Multiplicative.toAdd (hex.choose : Gp)).1 = _
  rw [← ha]
  simp at h1 ⊢
  omega

theorem hc_U1 (p q : ℤ) :
    Subgroup.harishChandraMap Ap U1 ⊥ HA (Multiplicative.ofAdd (p, q)) = p - q := by
  have hex : ∃ m : Ap, ∃ u ∈ U1, ∃ k ∈ (⊥ : Subgroup Gp),
      Multiplicative.ofAdd (p, q) = m * u * k :=
    ⟨⟨Multiplicative.ofAdd (1, 0) ^ (p - q), Subgroup.zpow_mem_zpowers _ _⟩,
      Multiplicative.ofAdd (1, 1) ^ q, Subgroup.zpow_mem_zpowers _ _, 1, Subgroup.one_mem _, by
        apply Multiplicative.toAdd.injective
        ext <;> simp⟩
  unfold Subgroup.harishChandraMap
  rw [dif_pos hex]
  obtain ⟨u, hu, k, hk, he⟩ := hex.choose_spec
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp hex.choose.2
  obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hu
  rw [Subgroup.mem_bot] at hk
  rw [← ha, ← ht, hk] at he
  have h1 := congrArg (fun x : Gp => (Multiplicative.toAdd x).1) he
  have h2 := congrArg (fun x : Gp => (Multiplicative.toAdd x).2) he
  show (Multiplicative.toAdd (hex.choose : Gp)).1 = _
  rw [← ha]
  simp at h1 h2 ⊢
  omega

open Classical in
/-- `U_B` for the Borel `B`, `U_{B̄}` for `B̄`. -/
def UB (b : pgl2.Base) : Subgroup Gp := if b.IsPos 0 then U0 else U1

theorem range_HB (p q : ℤ) : (range fun b => (Submodule.Quotient.mk
    (Subgroup.harishChandraMap Ap (UB b) ⊥ HA (Multiplicative.ofAdd (p, q))) : LamA)) =
    {Submodule.Quotient.mk p, Submodule.Quotient.mk (p - q)} := by
  ext y
  constructor
  · rintro ⟨b, rfl⟩
    by_cases hb : b.IsPos 0
    · left; simp only [UB, hb, if_true, hc_U0]
    · right; simp only [UB, hb, if_false, hc_U1]; rfl
  · rintro (rfl | h)
    · exact ⟨base0, by simp only [UB, (isPos_base0 0).mpr rfl, if_true, hc_U0]⟩
    · rw [mem_singleton_iff] at h
      subst h
      have : ¬ base1.IsPos 0 := fun h => absurd ((isPos_base1 0).mp h) (by decide)
      exact ⟨base1, by simp only [UB, this, if_false, hc_U1]⟩

/-- Test (`GL₂`: `v_A(g) = d(g)`, the length of `[H_{B̄}(g), H_B(g)]` in coroot steps, not twice
it): for `g = (4, 2)`, `H_B(g) = 4`, `H_{B̄}(g) = 2` are one step `α^∨ = 2` apart, `v_A(g) = 1`.
Catalogue: nt-def-arthur-s-weight-factor. -/
theorem weightFactor_test :
    pgl2.weightFactor Ap ⊥ UB HA eA (Multiplicative.ofAdd (4, 2)) = 1 := by
  unfold RootPairing.weightFactor
  rw [range_HB, show (4 : ℤ) - 2 = 2 by norm_num, show (4 : ℤ) = 2 + 2 by norm_num]
  exact convexHullVolume_pair 2

/-- Degenerate: for `g = (3, 0) ∈ A` all `H_B(g)` coincide and `v_A(g) = 0`.
Catalogue: nt-def-arthur-s-weight-factor. -/
theorem weightFactor_of_mem :
    pgl2.weightFactor Ap ⊥ UB HA eA (Multiplicative.ofAdd (3, 0)) = 0 := by
  unfold RootPairing.weightFactor
  rw [range_HB, sub_zero, pair_eq_singleton]
  exact convexHullVolume_singleton 3

/-- `H_A` valued in `Λ_A = ℤ ⧸ span ∅`. -/
def HM : Ap →* Multiplicative LamA :=
  (AddMonoidHom.toMultiplicative (Submodule.mkQ _).toAddMonoidHom).comp HA

theorem hc_comp (U : Subgroup Gp) (g : Gp) : Subgroup.harishChandraMap Ap U ⊥ HM g =
    Submodule.Quotient.mk (Subgroup.harishChandraMap Ap U ⊥ HA g) := by
  unfold Subgroup.harishChandraMap
  split_ifs <;> rfl

open Classical in
/-- `U_P` for `P ∈ P(A)`: `U_B` on `{α}`, `U_{B̄}` on `{-α}`. -/
def UP (Ψ : Set (Fin 2)) : Subgroup Gp := if (0 : Fin 2) ∈ Ψ then U0 else U1

theorem image_HP (p q : ℤ) : (fun Ψ => Subgroup.harishChandraMap Ap (UP Ψ) ⊥ HM
    (Multiplicative.ofAdd (p, q))) '' pgl2.parabolicRootSetsWithLevi ∅ =
    {Submodule.Quotient.mk p, Submodule.Quotient.mk (p - q)} := by
  have : pgl2.parabolicRootSetsWithLevi ∅ = {{0}, {1}} := by
    ext Ψ; simp only [mem_P_empty, mem_insert_iff, mem_singleton_iff]
  have u0 : UP {0} = U0 := by simp [UP]
  have u1 : UP {1} = U1 := by simp [UP]
  rw [this, image_pair, u0, u1, hc_comp, hc_comp, hc_U0, hc_U1]

/-- Test (`v_A` is the case `M = A` of `v_M`): on the data above, `v_M(g) = v_A(g)` for `L = ∅`.
Catalogue: nt-def-arthur-s-weight-factor-2. -/
theorem leviWeightFactor_eq_weightFactor :
    pgl2.leviWeightFactor ∅ Ap ⊥ UP HM eA (Multiplicative.ofAdd (4, 2)) =
      pgl2.weightFactor Ap ⊥ UB HA eA (Multiplicative.ofAdd (4, 2)) := by
  rw [weightFactor_test]
  unfold RootPairing.leviWeightFactor
  rw [image_HP, show (4 : ℤ) - 2 = 2 by norm_num, show (4 : ℤ) = 2 + 2 by norm_num]
  exact convexHullVolume_pair 2

/-- Dimension zero (`M = G`): `v_G(g) = 1` for all group data (Arthur's convention, the weighted
orbital integral for `M = G` is the ordinary one).
Catalogue: nt-def-arthur-s-weight-factor-2. -/
theorem leviWeightFactor_univ {G : Type*} [Group G] (Mₗ K : Subgroup G)
    (U : Set (Fin 2) → Subgroup G) (H : Mₗ →* Multiplicative LamG) (g : G) :
    pgl2.leviWeightFactor univ Mₗ K U H eG g = 1 :=
  convexHullVolume_univ ⟨_, mem_image_of_mem _ (mem_P_univ.mpr rfl)⟩

end OrthogonalSetSanity
