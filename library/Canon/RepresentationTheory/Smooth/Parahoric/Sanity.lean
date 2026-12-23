import Canon.RepresentationTheory.Smooth.Parahoric
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.RootDatum
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Analysis.Normed.Group.Ultra

noncomputable section

open WithConv HopfAlgebra AlgebraicGeometry AffineSubspace

namespace ParahoricSanity

/-- The roots `±2·id` of `SL₂`. -/
def a1Root : Bool ↪ Module.Dual ℝ ℝ :=
  ⟨fun b => if b then (2 : ℝ) • LinearMap.id else -((2 : ℝ) • LinearMap.id), by
    intro a b h
    cases a <;> cases b <;> first | rfl | (have := LinearMap.congr_fun h 1; norm_num at this)⟩

@[simp] theorem a1Root_apply (b : Bool) :
    a1Root b = if b then (2 : ℝ) • LinearMap.id else -((2 : ℝ) • LinearMap.id) := rfl

/-- The coroots `±1` of `SL₂`. -/
def a1Coroot : Bool ↪ ℝ :=
  ⟨fun b => if b then 1 else -1, by
    intro a b h
    cases a <;> cases b <;> first | rfl | norm_num at h⟩

@[simp] theorem a1Coroot_apply (b : Bool) : a1Coroot b = if b then 1 else -1 := rfl

/-- The root pairing of `SL₂` over `ℝ`: `M = ℝ*`, `N = ℝ`, roots `±2·id`,
coroots `±1`. -/
def a1 : RootPairing Bool ℝ (Module.Dual ℝ ℝ) ℝ where
  toLinearMap := LinearMap.id
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.id
  root := a1Root
  coroot := a1Coroot
  root_coroot_two i := by cases i <;> norm_num
  reflectionPerm _ := Equiv.swap true false
  reflectionPerm_root i j := by cases i <;> cases j <;> ext <;> norm_num
  reflectionPerm_coroot i j := by cases i <;> cases j <;> norm_num

@[simp] theorem a1_root'_true (x : ℝ) : a1.root' true x = 2 * x := by
  simp [a1, RootPairing.root']

@[simp] theorem a1_root'_false (x : ℝ) : a1.root' false x = -(2 * x) := by
  simp [a1, RootPairing.root']

@[simp] theorem a1_coroot_true : a1.coroot true = 1 := by simp [a1]

@[simp] theorem a1_coroot_false : a1.coroot false = -1 := by simp [a1]

theorem a1_coreflection (i : Bool) (x : ℝ) : a1.coreflection i x = -x := by
  cases i <;> simp [RootPairing.coreflection_apply] <;> ring

theorem a1_affineReflection (i : Bool) (m : ℤ) (x : ℝ) :
    a1.flip.affineReflection i m x = (if i then (m : ℝ) else -m) - x := by
  cases i <;> simp [RootPairing.affineReflection_apply,
    ← RootPairing.coreflection_eq_flip_reflection, a1_coreflection] <;> ring

/-- The base `{α}` of `a1`. -/
def a1Base : a1.Base where
  support := {true}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton (R := ℝ) (v := a1.root) (i := true) (a1.ne_zero true)
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton (R := ℝ) (v := a1.coroot) (i := true) (a1.ne_zero' true)
  root_mem_or_neg_mem i := by
    cases i
    · right
      have h : -a1.root false = a1.root true := by ext; simp [a1]
      rw [h]
      exact AddSubmonoid.subset_closure ⟨true, by simp, rfl⟩
    · exact Or.inl (AddSubmonoid.subset_closure ⟨true, by simp, rfl⟩)
  coroot_mem_or_neg_mem i := by
    cases i
    · right
      have h : -a1.coroot false = a1.coroot true := by simp
      rw [h]
      exact AddSubmonoid.subset_closure ⟨true, by simp, rfl⟩
    · exact Or.inl (AddSubmonoid.subset_closure ⟨true, by simp, rfl⟩)

theorem a1_isPos_true : a1Base.IsPos true :=
  RootPairing.Base.isPos_of_mem_support (Finset.mem_singleton_self true)

theorem a1_not_isPos_false : ¬ a1Base.IsPos false := by
  have h := a1Base.height_reflectionPerm_self true
  have h1 : a1Base.height true = 1 :=
    RootPairing.Base.height_one_of_mem_support (Finset.mem_singleton_self true)
  change a1Base.height false = -a1Base.height true at h
  rw [RootPairing.Base.isPos_iff, h, h1]
  norm_num

/-- Characterisation: the base alcove of `SL₂` is `{x | -1 < 2x < 0}`, i.e. `(-1/2, 0)`. -/
theorem a1_mem_baseAlcove_iff (x : ℝ) : x ∈ a1Base.baseAlcove ↔ -1 < 2 * x ∧ 2 * x < 0 := by
  refine ⟨fun h => by simpa using h true a1_isPos_true, fun h i hi => ?_⟩
  cases i
  · exact absurd hi a1_not_isPos_false
  · simpa using h

/-- Test (Clay's B-negative convention): `-1/4` lies in the base alcove of `SL₂`; `1/4` (in the
dominant alcove) and the vertex `0` do not. -/
theorem baseAlcove_a1 : (-1/4 : ℝ) ∈ a1Base.baseAlcove ∧ (1/4 : ℝ) ∉ a1Base.baseAlcove ∧
    (0 : ℝ) ∉ a1Base.baseAlcove := by
  simp only [a1_mem_baseAlcove_iff]
  norm_num

/-- The root pairing of a rank-one torus: no roots. -/
def torus : RootPairing Empty ℝ (Module.Dual ℝ ℝ) ℝ where
  toLinearMap := LinearMap.id
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.id
  root := ⟨Empty.elim, fun a => a.elim⟩
  coroot := ⟨Empty.elim, fun a => a.elim⟩
  root_coroot_two i := i.elim
  reflectionPerm _ := Equiv.refl _
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- The empty base of `torus`. -/
def torusBase : torus.Base where
  support := ∅
  linearIndepOn_root := by simp only [Finset.coe_empty, linearIndepOn_empty]
  linearIndepOn_coroot := by simp only [Finset.coe_empty, linearIndepOn_empty]
  root_mem_or_neg_mem i := i.elim
  coroot_mem_or_neg_mem i := i.elim

/-- Degenerate case: for a torus the base alcove is the whole apartment. -/
theorem baseAlcove_torus : torusBase.baseAlcove = Set.univ :=
  Set.eq_univ_of_forall fun _ i => i.elim

/-- Degenerate case: for a torus there are no walls, `S_aff = ∅`, and every element of `W̃`
stabilises the base alcove (the whole apartment), `Ω = W̃`. -/
theorem alcoveWallReflections_alcoveStabilizer_torus (Λ : AddSubgroup ℝ) :
    torusBase.alcoveWallReflections = ∅ ∧
    torusBase.alcoveStabilizer Λ = torus.apartmentWeylGroup Λ := by
  refine ⟨Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim, ?_⟩
  ext w
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rw [baseAlcove_torus, Set.image_univ_of_surjective w.surjective]

/-- `X_*(T) = ℤ` for `SL₂`. -/
abbrev sl2Lattice : AddSubgroup ℝ := AddSubgroup.zmultiples 1

/-- `X_*(T) = ½ℤ` for `PGL₂`. -/
abbrev pgl2Lattice : AddSubgroup ℝ := AddSubgroup.zmultiples (1 / 2)

/-- `W̃` of `SL₂` (lattice `ℤ`) maps integers to integers and non-integers to non-integers. -/
theorem apartmentWeylGroup_sl2_int {w : ℝ ≃ᵃ[ℝ] ℝ} (hw : w ∈ a1.apartmentWeylGroup sl2Lattice) :
    ∀ x : ℝ, (∃ n : ℤ, (n : ℝ) = x) ↔ ∃ n : ℤ, (n : ℝ) = w x := by
  rw [RootPairing.apartmentWeylGroup, RootPairing.extendedAffineWeylGroup,
    RootPairing.affineWeylGroup, ← Subgroup.closure_union] at hw
  induction hw using Subgroup.closure_induction with
  | mem g hg =>
    intro x
    rcases hg with ⟨⟨i, m⟩, rfl⟩ | ⟨l, hl, rfl⟩
    · rw [a1_affineReflection]
      obtain ⟨c, hc⟩ : ∃ c : ℤ, (c : ℝ) = if i then (m : ℝ) else -m :=
        ⟨if i then m else -m, by split_ifs <;> push_cast <;> rfl⟩
      rw [← hc]
      constructor
      · rintro ⟨n, rfl⟩
        exact ⟨c - n, by push_cast; ring⟩
      · rintro ⟨n, hn⟩
        exact ⟨c - n, by push_cast; linarith⟩
    · obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hl
      show (∃ n : ℤ, (n : ℝ) = x) ↔ ∃ n : ℤ, (n : ℝ) = k • (1 : ℝ) + x
      rw [zsmul_eq_mul, mul_one]
      constructor
      · rintro ⟨n, rfl⟩
        exact ⟨k + n, by push_cast; ring⟩
      · rintro ⟨n, hn⟩
        exact ⟨n - k, by push_cast; linarith⟩
  | one => intro x; exact Iff.rfl
  | mul g h _ _ ihg ihh =>
    intro x
    rw [AffineEquiv.coe_mul, Function.comp_apply, ihh x, ihg (h x)]
  | inv g _ ih =>
    intro x
    have e : g (g⁻¹ x) = x := by rw [AffineEquiv.inv_def]; exact g.apply_symm_apply x
    have h := ih (g⁻¹ x)
    rw [e] at h
    exact h.symm

theorem a1_wall_mem (m : ℤ) (hm : -1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 0) :
    a1.flip.affineReflection true m ∈ a1Base.alcoveWallReflections := by
  refine ⟨true, m, rfl, fun x hx => mem_affineSpan (k := ℝ) ⟨fun j hj => ?_, hx⟩⟩
  cases j
  · exact absurd hj a1_not_isPos_false
  · have hx' : 2 * x = m := by simpa using hx
    rw [a1_root'_true, hx']
    exact hm

/-- `s_{α,1}`, the reflection in the wall `x = 1/2` of the dominant alcove, is not in `S_aff`. -/
theorem a1_not_wall_one : a1.flip.affineReflection true 1 ∉ a1Base.alcoveWallReflections := by
  rintro ⟨i, m, h, hH⟩
  have hfix : a1.flip.affineReflection i m (1/2) = 1/2 := by
    rw [← h, a1_affineReflection]
    norm_num
  rw [a1_affineReflection] at hfix
  have key : a1.root' i (1/2) = m ∧ ∀ x, a1.root' i x = m → 2 * x = 1 := by
    cases i <;>
      simp only [↓reduceIte, Bool.false_eq_true, a1_root'_true, a1_root'_false] at hfix ⊢ <;>
      exact ⟨by linarith, fun x hx => by linarith⟩
  have h12 : (1/2 : ℝ) ∈ affineSpan ℝ (∅ : Set ℝ) :=
    affineSpan_mono (k := ℝ) (fun x hx => by
      have h1 := (hx.1 true a1_isPos_true).2
      rw [a1_root'_true] at h1
      have h2 := key.2 x hx.2
      exfalso
      linarith) (hH key.1)
  rw [span_empty] at h12
  rw [← SetLike.mem_coe, AffineSubspace.bot_coe] at h12
  exact Set.notMem_empty _ h12

/-- `S_aff` of `SL₂` contains `s₀ = s_{α,-1} = t_{-α^∨} s_α` and `s₁ = s_{α,0}`, not `s_{α,1}`. -/
theorem alcoveWallReflections_a1 :
    a1.flip.affineReflection true (-1) ∈ a1Base.alcoveWallReflections ∧
    a1.flip.affineReflection true 0 ∈ a1Base.alcoveWallReflections ∧
    a1.flip.affineReflection true 1 ∉ a1Base.alcoveWallReflections :=
  ⟨a1_wall_mem (-1) (by norm_num), a1_wall_mem 0 (by norm_num), a1_not_wall_one⟩

/-- `Ã₁` is infinite dihedral: the two simple affine reflections `s₀, s₁` of `SL₂` lie in
`W_aff` and `s₀ s₁` (the translation by `-1`) has infinite order. -/
theorem affineWeylGroup_a1_infiniteDihedral :
    a1.flip.affineReflection true (-1) ∈ a1.flip.affineWeylGroup ∧
    a1.flip.affineReflection true 0 ∈ a1.flip.affineWeylGroup ∧
    orderOf (a1.flip.affineReflection true (-1) * a1.flip.affineReflection true 0) = 0 := by
  refine ⟨Subgroup.subset_closure ⟨(true, -1), rfl⟩, Subgroup.subset_closure ⟨(true, 0), rfl⟩, ?_⟩
  have hpow : ∀ (n : ℕ) (x : ℝ), ((a1.flip.affineReflection true (-1) *
      a1.flip.affineReflection true 0) ^ n) x = x - n := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ, AffineEquiv.coe_mul, Function.comp_apply, ih, AffineEquiv.coe_mul,
        Function.comp_apply, a1_affineReflection, a1_affineReflection]
      simp only [↓reduceIte]
      push_cast
      ring
  rw [orderOf_eq_zero_iff']
  intro n hn h
  have := hpow n 0
  rw [h] at this
  simp only [AffineEquiv.coe_one, id_eq] at this
  have h0 : (n : ℝ) = 0 := by linarith
  exact absurd (by exact_mod_cast h0 : n = 0) hn.ne'

/-- Test (`Ã₁` is infinite dihedral, generators): `S_aff` of `SL₂` is exactly
`{s₀, s₁} = {s_{α,-1}, s_{α,0}}`. -/
theorem alcoveWallReflections_a1_eq : a1Base.alcoveWallReflections =
    {a1.flip.affineReflection true (-1), a1.flip.affineReflection true 0} := by
  refine Set.Subset.antisymm ?_ (Set.insert_subset_iff.2
    ⟨a1_wall_mem (-1) (by norm_num), Set.singleton_subset_iff.2 (a1_wall_mem 0 (by norm_num))⟩)
  rintro _ ⟨i, m, rfl, hH⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, a1.root' i x₀ = m :=
    ⟨if i then (m : ℝ) / 2 else -(m : ℝ) / 2, by cases i <;> simp <;> ring⟩
  have hspan := hH hx₀
  obtain ⟨y, hy, hym⟩ : ({x : ℝ | ∀ j, a1Base.IsPos j → -1 ≤ a1.root' j x ∧ a1.root' j x ≤ 0} ∩
      {x | a1.root' i x = m}).Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.1 he, span_empty, AffineSubspace.bot_coe] at hspan
    exact Set.notMem_empty _ hspan
  have hb := hy true a1_isPos_true
  rw [a1_root'_true] at hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  cases i
  · rw [Set.mem_ofPred_eq, a1_root'_false] at hym
    have h0 : 0 ≤ m := by exact_mod_cast (show (0 : ℝ) ≤ m by linarith)
    have h1 : m ≤ 1 := by exact_mod_cast (show (m : ℝ) ≤ 1 by linarith)
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · right; ext x; rw [a1_affineReflection, a1_affineReflection]; simp
    · left; ext x; rw [a1_affineReflection, a1_affineReflection]; simp
  · rw [Set.mem_ofPred_eq, a1_root'_true] at hym
    have h0 : -1 ≤ m := by exact_mod_cast (show (-1 : ℝ) ≤ m by linarith)
    have h1 : m ≤ 0 := by exact_mod_cast (show (m : ℝ) ≤ 0 by linarith)
    rcases (show m = -1 ∨ m = 0 by omega) with rfl | rfl <;> simp

/-- Test (`Ã₁` is infinite dihedral, generation): `W_aff` of `SL₂` is generated by `S_aff`, so by
the two reflections `s₀, s₁` (`alcoveWallReflections_a1_eq`), whose product has infinite order
(`affineWeylGroup_a1_infiniteDihedral`). -/
theorem affineWeylGroup_a1_eq_closure :
    a1.flip.affineWeylGroup = Subgroup.closure a1Base.alcoveWallReflections := by
  refine le_antisymm (Subgroup.closure_le _ |>.2 ?_)
    (Subgroup.closure_le _ |>.2 fun _ ⟨i, m, h, _⟩ => Subgroup.subset_closure ⟨(i, m), h.symm⟩)
  rintro _ ⟨⟨i, m⟩, rfl⟩
  set s₀ := a1.flip.affineReflection true (-1)
  set s₁ := a1.flip.affineReflection true 0
  have h₀ : s₀ ∈ Subgroup.closure a1Base.alcoveWallReflections :=
    Subgroup.subset_closure (a1_wall_mem (-1) (by norm_num))
  have h₁ : s₁ ∈ Subgroup.closure a1Base.alcoveWallReflections :=
    Subgroup.subset_closure (a1_wall_mem 0 (by norm_num))
  have hT : s₀ * s₁ = AffineEquiv.constVAdd ℝ ℝ (-1) := by
    ext x
    simp only [s₀, s₁, AffineEquiv.coe_mul, Function.comp_apply, a1_affineReflection,
      AffineEquiv.constVAdd_apply, vadd_eq_add, ↓reduceIte]
    push_cast
    ring
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ℝ) = if i then (m : ℝ) else -m :=
    ⟨if i then m else -m, by split_ifs <;> push_cast <;> rfl⟩
  have he : a1.flip.affineReflection i m = (s₀ * s₁) ^ (-n) * s₁ := by
    ext x
    rw [hT, ← AffineEquiv.constVAdd_zsmul, AffineEquiv.coe_mul, Function.comp_apply,
      AffineEquiv.constVAdd_apply, vadd_eq_add, a1_affineReflection, a1_affineReflection, ← hn]
    simp only [↓reduceIte, zsmul_eq_mul, Int.cast_neg]
    push_cast
    ring
  show a1.flip.affineReflection i m ∈ Subgroup.closure a1Base.alcoveWallReflections
  rw [he]
  exact mul_mem (zpow_mem (mul_mem h₀ h₁) _) h₁

/-- `ω = t_{-1/2} s_α : x ↦ -1/2 - x` (`s_α = s_{α,0}`), the non-trivial element of `Ω` for `PGL₂`. -/
def omegaPGL2 : ℝ ≃ᵃ[ℝ] ℝ :=
  AffineEquiv.constVAdd ℝ ℝ (-1/2) * a1.flip.affineReflection true 0

theorem omegaPGL2_apply (x : ℝ) : omegaPGL2 x = -1/2 - x := by
  simp only [omegaPGL2, AffineEquiv.coe_mul, Function.comp_apply, a1_affineReflection,
    AffineEquiv.constVAdd_apply, vadd_eq_add, ↓reduceIte]
  push_cast
  ring

/-- Unfolding of `Ω`. -/
theorem mem_alcoveStabilizer_iff {Λ : AddSubgroup ℝ} {w : ℝ ≃ᵃ[ℝ] ℝ} :
    w ∈ a1Base.alcoveStabilizer Λ ↔
      w ∈ a1.apartmentWeylGroup Λ ∧ w '' a1Base.baseAlcove = a1Base.baseAlcove :=
  Iff.rfl

theorem omegaPGL2_mem : omegaPGL2 ∈ a1Base.alcoveStabilizer pgl2Lattice := by
  refine mem_alcoveStabilizer_iff.2 ⟨mul_mem (Subgroup.mem_sup_right (Subgroup.subset_closure
    ⟨-1/2, AddSubgroup.mem_zmultiples_iff.mpr ⟨-1, by norm_num⟩, rfl⟩))
    (Subgroup.mem_sup_left (Subgroup.subset_closure ⟨(true, 0), rfl⟩)), ?_⟩
  ext y
  simp only [Set.mem_image, a1_mem_baseAlcove_iff, omegaPGL2_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    constructor <;> linarith [hx.1, hx.2]
  · intro hy
    exact ⟨-1/2 - y, ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩, by ring⟩

theorem omegaPGL2_ne_one : omegaPGL2 ≠ 1 := fun h => by
  have := omegaPGL2_apply 0
  rw [h] at this
  norm_num at this

/-- For `PGL₂` (lattice `½ℤ`), `Ω` contains the vertex swap `ω ≠ 1` but not the translation
`t_{1/2} ∈ W̃`, which moves the base alcove. -/
theorem alcoveStabilizer_pgl2 :
    omegaPGL2 ∈ a1Base.alcoveStabilizer pgl2Lattice ∧ omegaPGL2 ≠ 1 ∧
    AffineEquiv.constVAdd ℝ ℝ (1/2 : ℝ) ∉ a1Base.alcoveStabilizer pgl2Lattice := by
  refine ⟨omegaPGL2_mem, omegaPGL2_ne_one, fun h => ?_⟩
  have hmem : (-1/4 : ℝ) ∈ a1Base.baseAlcove := (a1_mem_baseAlcove_iff _).2 (by norm_num)
  have := (mem_alcoveStabilizer_iff.1 h).2.subset (Set.mem_image_of_mem _ hmem)
  rw [AffineEquiv.constVAdd_apply, vadd_eq_add, a1_mem_baseAlcove_iff] at this
  norm_num at this

/-- For `SL₂` (lattice `ℤ`), `ω` is not in `Ω`: it stabilises the base alcove but is not in `W̃`. -/
theorem omegaPGL2_not_mem_alcoveStabilizer_sl2 :
    omegaPGL2 ∉ a1Base.alcoveStabilizer sl2Lattice := by
  intro h
  have hw : omegaPGL2 ∈ a1.apartmentWeylGroup sl2Lattice ∧ _ := h
  obtain ⟨n, hn⟩ := (apartmentWeylGroup_sl2_int hw.1 0).1 ⟨0, by simp⟩
  rw [omegaPGL2_apply] at hn
  have h2 : ((2 * n : ℤ) : ℝ) = -1 := by push_cast; linarith
  have : 2 * n = -1 := by exact_mod_cast h2
  omega

/-- `ℓ(s_{α,0}) = 1` for `SL₂`. -/
theorem alcoveWordLength_a1_s1 :
    a1Base.alcoveWordLength sl2Lattice (a1.flip.affineReflection true 0) = 1 := by
  have hs := a1_wall_mem 0 (by norm_num)
  have h1 : 1 ∈ {n | ∃ L : List (ℝ ≃ᵃ[ℝ] ℝ), (∀ s ∈ L, s ∈ a1Base.alcoveWallReflections) ∧
      L.length = n ∧ ∃ σ ∈ a1Base.alcoveStabilizer sl2Lattice,
        a1.flip.affineReflection true 0 = L.prod * σ} :=
    ⟨[a1.flip.affineReflection true 0], by simpa using hs, rfl, 1, one_mem _, by simp⟩
  apply le_antisymm (Nat.sInf_le h1)
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  rcases Nat.sInf_eq_zero.1 h0 with ⟨L, -, hL, σ, hσ, hw⟩ | he
  · obtain rfl := List.eq_nil_of_length_eq_zero hL
    rw [List.prod_nil, one_mul] at hw
    rw [← hw] at hσ
    have hmem : (-1/4 : ℝ) ∈ a1Base.baseAlcove := (a1_mem_baseAlcove_iff _).2 (by norm_num)
    have := (mem_alcoveStabilizer_iff.1 hσ).2.subset (Set.mem_image_of_mem _ hmem)
    rw [a1_affineReflection, a1_mem_baseAlcove_iff] at this
    norm_num at this
  · exact Set.eq_empty_iff_forall_notMem.1 he 1 h1

/-- `1 ≤ s_{α,0}` in the Bruhat order of `W̃` for `SL₂`. -/
theorem alcoveBruhatLE_a1_one_s1 :
    a1Base.AlcoveBruhatLE sl2Lattice 1 (a1.flip.affineReflection true 0) :=
  ⟨[a1.flip.affineReflection true 0], by simpa using a1_wall_mem 0 (by norm_num),
    by simp [alcoveWordLength_a1_s1], 1, one_mem _, by simp, [], List.nil_sublist _, by simp⟩

/-- For `PGL₂`, `1 ≰ ω`: elements with different `Ω`-components are incomparable. -/
theorem not_alcoveBruhatLE_pgl2_one_omega : ¬ a1Base.AlcoveBruhatLE pgl2Lattice 1 omegaPGL2 := by
  rintro ⟨L, -, hlen, σ, -, hy, L', hsub, hx⟩
  have h0 : a1Base.alcoveWordLength pgl2Lattice omegaPGL2 = 0 :=
    Nat.sInf_eq_zero.2 (Or.inl ⟨[], by simp, rfl, omegaPGL2, omegaPGL2_mem, by simp⟩)
  rw [h0] at hlen
  obtain rfl := List.eq_nil_of_length_eq_zero hlen
  obtain rfl := List.sublist_nil.1 hsub
  simp only [List.prod_nil, one_mul] at hy hx
  exact omegaPGL2_ne_one (hy.trans hx.symm)

/-- Degenerate case: for a torus (`S_aff = ∅`, `Ω = W̃`) the length vanishes on `W̃`. -/
theorem alcoveWordLength_torus (Λ : AddSubgroup ℝ) {w : ℝ ≃ᵃ[ℝ] ℝ}
    (hw : w ∈ torus.apartmentWeylGroup Λ) : torusBase.alcoveWordLength Λ w = 0 := by
  have hΩ := (alcoveWallReflections_alcoveStabilizer_torus Λ).2
  exact Nat.sInf_eq_zero.2 (Or.inl ⟨[], by simp, rfl, w, hΩ ▸ hw, by simp⟩)

/-- Degenerate case: for a torus (`S_aff = ∅`) the Bruhat order is equality. -/
theorem alcoveBruhatLE_torus (Λ : AddSubgroup ℝ) (x y : ℝ ≃ᵃ[ℝ] ℝ)
    (h : torusBase.AlcoveBruhatLE Λ x y) : x = y := by
  obtain ⟨L, hL, -, σ, -, hy, L', hsub, hx⟩ := h
  have hS := (alcoveWallReflections_alcoveStabilizer_torus Λ).1
  obtain rfl : L = [] := List.eq_nil_iff_forall_not_mem.2 fun s hs => by
    simpa [hS] using hL s hs
  obtain rfl := List.sublist_nil.1 hsub
  simp only [List.prod_nil, one_mul] at hx hy
  rw [hx, hy]

/-- For `PGL₂` (lattice `½ℤ`) the two vertices `0` and `-1/2` of the base alcove are equivalent. -/
theorem facetEquivalent_pgl2_vertices : a1.FacetEquivalent pgl2Lattice {0} {-1/2} :=
  ⟨AffineEquiv.constVAdd ℝ ℝ (1/2),
    Subgroup.mem_sup_right (Subgroup.subset_closure ⟨1/2, AddSubgroup.mem_zmultiples _, rfl⟩), by
    rw [Set.image_singleton, AffineEquiv.constVAdd_apply, vadd_eq_add]
    norm_num⟩

/-- For `SL₂` (lattice `ℤ`) the two vertices `0` and `-1/2` are not equivalent. -/
theorem not_facetEquivalent_sl2_vertices : ¬ a1.FacetEquivalent sl2Lattice {0} {-1/2} := by
  rintro ⟨w, hw, h⟩
  rw [Set.image_singleton] at h
  have h' := congrArg (fun S : AffineSubspace ℝ ℝ => (S : Set ℝ)) h
  simp only [coe_affineSpan_singleton, Set.singleton_eq_singleton_iff] at h'
  obtain ⟨n, hn⟩ := (apartmentWeylGroup_sl2_int hw (-1/2)).2 ⟨0, by rw [← h']; simp⟩
  have h2 : ((2 * n : ℤ) : ℝ) = -1 := by push_cast; linarith
  have : 2 * n = -1 := by exact_mod_cast h2
  omega

/-- Degenerate case (facets are arbitrary subsets, `generality: wider`): at every `Λ`, the empty set
is equivalent only to the empty set, since `A(∅) = ⊥` and `A(w F) = ⊥` forces `F = ∅`. -/
theorem facetEquivalent_empty_iff (Λ : AddSubgroup ℝ) (F : Set ℝ) :
    a1.FacetEquivalent Λ ∅ F ↔ F = ∅ := by
  constructor
  · rintro ⟨w, -, h⟩
    rw [AffineSubspace.span_empty, eq_comm, affineSpan_eq_bot, Set.image_eq_empty] at h
    exact h
  · rintro rfl
    exact ⟨1, one_mem _, by simp⟩

/-- Test for `A(F)` (Mathlib's `affineSpan`): the affine span of the base alcove of `SL₂` is the
whole apartment, and that of a vertex is the vertex. -/
theorem affineSpan_a1 : affineSpan ℝ a1Base.baseAlcove = ⊤ ∧
    (affineSpan ℝ ({0} : Set ℝ) : Set ℝ) = {0} := by
  refine ⟨eq_top_iff.2 fun x _ => ?_, by rw [coe_affineSpan_singleton]⟩
  have h0 : (-1/4 : ℝ) ∈ a1Base.baseAlcove := (a1_mem_baseAlcove_iff _).2 (by norm_num)
  have h1 : (-1/8 : ℝ) ∈ a1Base.baseAlcove := (a1_mem_baseAlcove_iff _).2 (by norm_num)
  have hx : x = AffineMap.lineMap (-1/4 : ℝ) (-1/8) (8 * (x + 1/4)) := by
    rw [AffineMap.lineMap_apply_ring']
    ring
  rw [hx]
  exact affineSpan_mono (k := ℝ) (Set.insert_subset_iff.2 ⟨h0, Set.singleton_subset_iff.2 h1⟩)
    (AffineMap.lineMap_mem_affineSpan_pair _ _ _)

/-- Degenerate case: a torus has no roots, so `1` is the longest element `w_0` of its (trivial)
Weyl group (`w_0` is the library's `RootPairing.Base.IsLongestElement`, `w_0(R⁺) = -R⁺`). -/
theorem isLongestElement_torus : torusBase.IsLongestElement 1 :=
  fun i => i.elim

/-- For `SL₂`, `1` is not the longest element `w_0` of `W_0`: it fixes the B-positive root `α`
(`w_0` is the library's `RootPairing.Base.IsLongestElement`, `w_0(R⁺) = -R⁺`). -/
theorem not_isLongestElement_one_a1 : ¬ a1Base.IsLongestElement 1 := fun h =>
  h true a1_isPos_true (by rw [map_one]; exact a1_isPos_true)

/-- Degenerate value: the identity of `W_0` has length `ℓ(1) = 0` (the empty word). -/
theorem simpleReflectionLength_one {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) :
    b.simpleReflectionLength 1 = 0 := by
  unfold RootPairing.Base.simpleReflectionLength
  exact Nat.sInf_eq_zero.mpr (Or.inl ⟨[], by simp, rfl, by simp⟩)

/-- Value: a simple reflection `s_i` (`i` in the support of the base) has length
`ℓ(s_i) = 1`. -/
theorem simpleReflectionLength_ofIdx {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) {i : ι}
    (hi : i ∈ b.support) :
    b.simpleReflectionLength (RootPairing.weylGroup.ofIdx P i) = 1 := by
  unfold RootPairing.Base.simpleReflectionLength
  have hne : ({n | ∃ L : List ι, (∀ j ∈ L, j ∈ b.support) ∧ L.length = n ∧
      (L.map (RootPairing.weylGroup.ofIdx P)).prod = RootPairing.weylGroup.ofIdx P i} :
      Set ℕ).Nonempty :=
    ⟨1, show ∃ L : List ι, _ from ⟨[i], by simp [hi], rfl, by simp⟩⟩
  apply le_antisymm
    (Nat.sInf_le (show ∃ L : List ι, _ from ⟨[i], by simp [hi], rfl, by simp⟩))
  apply Nat.one_le_iff_ne_zero.mpr
  intro h0
  obtain ⟨L, -, hL, hprod⟩ := h0 ▸ Nat.sInf_mem hne
  rw [List.length_eq_zero_iff] at hL
  subst hL
  have h := congrArg (fun g : P.weylGroup => g • P.root i) hprod
  simp [RootPairing.weylGroup.ofIdx_smul] at h
  have h2 : (2 : ℝ) • P.root i = 0 := by rw [two_smul]; nth_rewrite 1 [h]; simp
  exact P.ne_zero i (by simpa using h2)

/-- `U_m = {f : ℤ → ℤ/2 | f n = 0 for n < m}`. -/
def testU (m : ℤ) : Subgroup (ℤ → Multiplicative (ZMod 2)) :=
  ⨅ (n : ℤ) (_ : n < m), (Pi.evalMonoidHom (fun _ : ℤ => Multiplicative (ZMod 2)) n).ker

/-- Root-group data with `U_{±α+m} = U_m` and `A(R)^+ = 1` (a toy, not a model:
the model is `sl2Q3ClayRootGroups` below). -/
def testRootGroups : RootPairing.AffineRootGroups (ι := Bool) (ℤ → Multiplicative (ZMod 2)) where
  rootGroup _ m := testU m
  torusPlus := ⊥
  rootGroup_succ_le _ m f hf := by
    simp only [testU, Subgroup.mem_iInf] at hf ⊢
    exact fun n hn => hf n (by omega)
  torusPlus_le_normalizer _ _ := bot_le

/-- Degenerate case: for a torus (no roots) `G_x^+ = A(R)^+` at every point. -/
theorem proUnipotentRadical_of_isEmpty {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) [IsEmpty ι] {Γ : Type*} [Group Γ]
    (D : RootPairing.AffineRootGroups (ι := ι) Γ) (x : N) :
    D.proUnipotentRadical P x = D.torusPlus := by
  rw [RootPairing.AffineRootGroups.proUnipotentRadical, iSup_of_empty, sup_bot_eq]

/-- At the vertex `0`, the affine root `α + 0` vanishes, so `U_{α+0} ⊄ G_0^+`: the indicator of
`0` lies in `U_{α+0}` but not in `G_0^+` (which lies in the parahoric `G_0`, not equal to it). -/
theorem proUnipotentRadical_a1_zero :
    Pi.mulSingle (0 : ℤ) (Multiplicative.ofAdd (1 : ZMod 2)) ∈ testRootGroups.rootGroup true 0 ∧
    Pi.mulSingle (0 : ℤ) (Multiplicative.ofAdd (1 : ZMod 2)) ∉
      testRootGroups.proUnipotentRadical a1 0 := by
  constructor
  · show _ ∈ testU 0
    simp only [testU, Subgroup.mem_iInf, MonoidHom.mem_ker, Pi.evalMonoidHom_apply]
    exact fun n hn => Pi.mulSingle_eq_of_ne (by omega) _
  · intro h
    have hle : testRootGroups.proUnipotentRadical a1 0 ≤
        (Pi.evalMonoidHom (fun _ : ℤ => Multiplicative (ZMod 2)) 0).ker := by
      refine sup_le bot_le (iSup_le fun i => iSup_le fun m => iSup_le fun hm => ?_)
      have hm' : 0 < m := by simpa using hm
      show testU m ≤ _
      exact iInf₂_le 0 hm'
    have := hle h
    rw [MonoidHom.mem_ker, Pi.evalMonoidHom_apply, Pi.mulSingle_eq_same] at this
    exact absurd this (by decide)

/-- At `x = -1/4` (in the base alcove) the affine root `-α + 0` is positive, so
`U_{-α+0} ⊆ G_x^+`. -/
theorem rootGroup_le_proUnipotentRadical_a1 :
    testRootGroups.rootGroup false 0 ≤ testRootGroups.proUnipotentRadical a1 (-1/4) :=
  le_sup_of_le_right (le_iSup₂_of_le false 0 (le_iSup_of_le (by norm_num) le_rfl))

/-- Characterisation (only the least admissible `m` counts, since `U_{α+m}` decreases in `m`): for
any root-group data over `SL₂` and any `x`, `G_x^+ = A(R)^+ ⊔ U_{α+k} ⊔ U_{-α+l}` with `k`, `l` the
least integers making `α + k`, `-α + l` positive at `x`. -/
theorem proUnipotentRadical_a1_eq {Γ : Type*} [Group Γ]
    (D : RootPairing.AffineRootGroups (ι := Bool) Γ) (x : ℝ) (k l : ℤ)
    (hk : ∀ m : ℤ, 0 < 2 * x + m ↔ k ≤ m) (hl : ∀ m : ℤ, 0 < -(2 * x) + m ↔ l ≤ m) :
    D.proUnipotentRadical a1 x = D.torusPlus ⊔ D.rootGroup true k ⊔ D.rootGroup false l := by
  have anti : ∀ i, Antitone (D.rootGroup i) := fun i =>
    antitone_int_of_succ_le (D.rootGroup_succ_le i)
  have hk' : 0 < a1.root' true x + k := by rw [a1_root'_true, hk]
  have hl' : 0 < a1.root' false x + l := by rw [a1_root'_false, hl]
  have hT : D.rootGroup true k ≤
      ⨆ (i : Bool) (m : ℤ) (_ : 0 < a1.root' i x + m), D.rootGroup i m :=
    le_iSup₂_of_le true k (le_iSup_of_le hk' le_rfl)
  have hF : D.rootGroup false l ≤
      ⨆ (i : Bool) (m : ℤ) (_ : 0 < a1.root' i x + m), D.rootGroup i m :=
    le_iSup₂_of_le false l (le_iSup_of_le hl' le_rfl)
  rw [RootPairing.AffineRootGroups.proUnipotentRadical, sup_assoc]
  refine le_antisymm (sup_le_sup_left (iSup_le fun i => iSup_le fun m => iSup_le fun hm => ?_) _)
    (sup_le_sup_left (sup_le hT hF) _)
  cases i
  · rw [a1_root'_false, hl] at hm
    exact (anti false hm).trans le_sup_right
  · rw [a1_root'_true, hk] at hm
    exact (anti true hm).trans le_sup_left

/-- At the point `-1/4` of the base alcove, for any root-group data over `SL₂`,
`G_a^+ = A(R)^+ ⊔ U_{α+1} ⊔ U_{-α+0}`. -/
theorem proUnipotentRadical_a1_baseAlcove {Γ : Type*} [Group Γ]
    (D : RootPairing.AffineRootGroups (ι := Bool) Γ) :
    D.proUnipotentRadical a1 (-1/4) = D.torusPlus ⊔ D.rootGroup true 1 ⊔ D.rootGroup false 0 :=
  proUnipotentRadical_a1_eq D _ 1 0 (fun m => by
    constructor <;> intro h
    · have : (1 : ℝ) / 2 < m := by linarith
      exact_mod_cast (show (0 : ℝ) < m by linarith)
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      linarith) (fun m => by
    constructor <;> intro h
    · have h' : ((-1 : ℤ) : ℝ) < m := by push_cast; linarith
      have : (-1 : ℤ) < m := by exact_mod_cast h'
      omega
    · have : (0 : ℝ) ≤ m := by exact_mod_cast h
      linarith)

section SL2

open Matrix MatrixGroups

variable (p : ℕ) [Fact p.Prime]

theorem norm_eq_one_of_norm_sub_one_lt {x : ℚ_[p]} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
    (show ‖x - 1‖ ≠ ‖(1 : ℚ_[p])‖ by rw [norm_one]; exact h.ne)
  rwa [sub_add_cancel, norm_one, max_eq_right h.le] at e

theorem norm_mul_sub_one_lt {x y : ℚ_[p]} (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) :
    ‖x * y - 1‖ < 1 := by
  have e : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hx)
  rwa [norm_mul, norm_eq_one_of_norm_sub_one_lt p hx, one_mul]

/-- Upper unipotent matrices `(1 x; 0 1)` with `‖x‖ ≤ p^{-m}`: `U_{-α+m}` in Clay's
normalisation. -/
def upperRootGroup (m : ℤ) : Subgroup SL(2, ℚ_[p]) where
  carrier := {g | g 0 0 = 1 ∧ g 1 1 = 1 ∧ g 1 0 = 0 ∧ ‖g 0 1‖ ≤ (p : ℝ) ^ (-m)}
  mul_mem' := by
    rintro a b ⟨ha0, ha1, ha2, ha3⟩ ⟨hb0, hb1, hb2, hb3⟩
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two,
      ha0, ha1, ha2, hb0, hb1, hb2]
    refine ⟨by ring, by ring, by ring, ?_⟩
    rw [one_mul, mul_one]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hb3 ha3)
  one_mem' := by
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_one, one_apply_eq, true_and]
    refine ⟨one_apply_ne (by decide), ?_⟩
    rw [one_apply_ne (by decide), norm_zero]
    exact zpow_nonneg (Nat.cast_nonneg p) _
  inv_mem' := by
    rintro a ⟨ha0, ha1, ha2, ha3⟩
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_inv, adjugate_fin_two, of_apply,
      cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, ha0, ha1, ha2,
      neg_zero, norm_neg]
    exact ⟨trivial, trivial, trivial, ha3⟩

/-- Lower unipotent matrices `(1 0; x 1)` with `‖x‖ ≤ p^{-m}`: `U_{α+m}` for the
B-positive `α` in Clay's normalisation. -/
def lowerRootGroup (m : ℤ) : Subgroup SL(2, ℚ_[p]) where
  carrier := {g | g 0 0 = 1 ∧ g 1 1 = 1 ∧ g 0 1 = 0 ∧ ‖g 1 0‖ ≤ (p : ℝ) ^ (-m)}
  mul_mem' := by
    rintro a b ⟨ha0, ha1, ha2, ha3⟩ ⟨hb0, hb1, hb2, hb3⟩
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two,
      ha0, ha1, ha2, hb0, hb1, hb2]
    refine ⟨by ring, by ring, by ring, ?_⟩
    rw [one_mul, mul_one]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha3 hb3)
  one_mem' := by
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_one, one_apply_eq, true_and]
    refine ⟨one_apply_ne (by decide), ?_⟩
    rw [one_apply_ne (by decide), norm_zero]
    exact zpow_nonneg (Nat.cast_nonneg p) _
  inv_mem' := by
    rintro a ⟨ha0, ha1, ha2, ha3⟩
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_inv, adjugate_fin_two, of_apply,
      cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, ha0, ha1, ha2,
      neg_zero, norm_neg]
    exact ⟨trivial, trivial, trivial, ha3⟩

/-- `A(R)^+`: diagonal matrices `diag(t, t⁻¹)` with `‖t - 1‖ < 1`, i.e. `t ∈ 1 + p𝒪` (helper
term). -/
def torusPlus : Subgroup SL(2, ℚ_[p]) where
  carrier := {g | g 0 1 = 0 ∧ g 1 0 = 0 ∧ ‖g 0 0 - 1‖ < 1 ∧ ‖g 1 1 - 1‖ < 1}
  mul_mem' := by
    rintro a b ⟨ha0, ha1, ha2, ha3⟩ ⟨hb0, hb1, hb2, hb3⟩
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two,
      ha0, ha1, hb0, hb1, mul_zero, zero_mul, add_zero, zero_add]
    exact ⟨trivial, trivial, norm_mul_sub_one_lt p ha2 hb2, norm_mul_sub_one_lt p ha3 hb3⟩
  one_mem' := by
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_one, one_apply_eq, sub_self, norm_zero,
      zero_lt_one, and_true]
    exact ⟨one_apply_ne (by decide), one_apply_ne (by decide)⟩
  inv_mem' := by
    rintro a ⟨ha0, ha1, ha2, ha3⟩
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_inv, adjugate_fin_two, of_apply,
      cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, ha0, ha1, neg_zero]
    exact ⟨trivial, trivial, ha3, ha2⟩

variable {p} in
/-- Conjugation by a diagonal `g = diag(a, d)` fixes the diagonal of `h` and scales the
off-diagonal entries by `a²` and `d²`. -/
theorem conj_diag_apply {g : SL(2, ℚ_[p])} (h : SL(2, ℚ_[p])) (g01 : g 0 1 = 0)
    (g10 : g 1 0 = 0) :
    (g * h * g⁻¹) 0 0 = h 0 0 ∧ (g * h * g⁻¹) 1 1 = h 1 1 ∧
      (g * h * g⁻¹) 0 1 = g 0 0 ^ 2 * h 0 1 ∧ (g * h * g⁻¹) 1 0 = g 1 1 ^ 2 * h 1 0 := by
  have hdet : g 0 0 * g 1 1 = 1 := by
    have := g.2
    rw [det_fin_two] at this
    simpa [g01, g10] using this
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, adjugate_fin_two,
    mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one, g01, g10, neg_zero, mul_zero, zero_mul, add_zero, zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination h 0 0 * hdet
  · linear_combination h 1 1 * hdet
  · ring
  · ring

variable {p} in
theorem torusPlus_norm {g : SL(2, ℚ_[p])} (hg : g ∈ torusPlus p) :
    ‖g 0 0‖ = 1 ∧ ‖g 1 1‖ = 1 :=
  ⟨norm_eq_one_of_norm_sub_one_lt p hg.2.2.1, norm_eq_one_of_norm_sub_one_lt p hg.2.2.2⟩

theorem torusPlus_le_normalizer_upper (m : ℤ) :
    torusPlus p ≤ Subgroup.normalizer (upperRootGroup p m : Set SL(2, ℚ_[p])) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro h
  obtain ⟨e00, e11, e01, e10⟩ := conj_diag_apply h hg.1 hg.2.1
  obtain ⟨n0, n1⟩ := torusPlus_norm hg
  have h1 : g 1 1 ≠ 0 := norm_ne_zero_iff.1 (by rw [n1]; exact one_ne_zero)
  change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
  rw [e00, e11, e01, e10, norm_mul, norm_pow, n0, one_pow, one_mul, mul_eq_zero,
    or_iff_right (pow_ne_zero 2 h1)]

theorem torusPlus_le_normalizer_lower (m : ℤ) :
    torusPlus p ≤ Subgroup.normalizer (lowerRootGroup p m : Set SL(2, ℚ_[p])) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro h
  obtain ⟨e00, e11, e01, e10⟩ := conj_diag_apply h hg.1 hg.2.1
  obtain ⟨n0, n1⟩ := torusPlus_norm hg
  have h0 : g 0 0 ≠ 0 := norm_ne_zero_iff.1 (by rw [n0]; exact one_ne_zero)
  change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
  rw [e00, e11, e01, e10, norm_mul, norm_pow, n1, one_pow, one_mul, mul_eq_zero,
    or_iff_right (pow_ne_zero 2 h0)]

theorem radius_succ_le (m : ℤ) : (p : ℝ) ^ (-(m + 1)) ≤ (p : ℝ) ^ (-m) :=
  zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by omega)

/-- The root-group data of `SL₂(ℚ₃)` in Clay's normalisation (the labelled model of
`AffineRootGroups`): `U_{α+m}` is the lower unipotent `(1 0; 3^mℤ₃ 1)`, `U_{-α+m}` the upper
`(1 3^mℤ₃; 0 1)`, `A(R)^+ = diag(1 + 3ℤ₃)`. `SL₂` over the `p`-adic field `ℚ₃` (Clay, §3.2,
Table 2). -/
def sl2Q3ClayRootGroups : RootPairing.AffineRootGroups (ι := Bool) SL(2, ℚ_[3]) where
  rootGroup i m := if i then lowerRootGroup 3 m else upperRootGroup 3 m
  torusPlus := torusPlus 3
  rootGroup_succ_le i m g hg := by
    cases i
    · exact ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.trans (radius_succ_le 3 m)⟩
    · exact ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.trans (radius_succ_le 3 m)⟩
  torusPlus_le_normalizer i m := by
    cases i
    · exact torusPlus_le_normalizer_upper 3 m
    · exact torusPlus_le_normalizer_lower 3 m

/-- Nondegeneracy of the model: the filtration is strict,
`(1 0; 1 1) ∈ U_{α+0} \ U_{α+1}` in `SL₂(ℚ₃)`. -/
theorem sl2Q3ClayRootGroups_strict : ∃ g, g ∈ sl2Q3ClayRootGroups.rootGroup true 0 ∧
    g ∉ sl2Q3ClayRootGroups.rootGroup true 1 := by
  refine ⟨⟨!![1, 0; 1, 1], by simp [det_fin_two]⟩, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, ?_⟩
    change ‖(1 : ℚ_[3])‖ ≤ _
    norm_num
  · rintro ⟨-, -, -, h⟩
    change ‖(1 : ℚ_[3])‖ ≤ _ at h
    norm_num at h

end SL2

/-- `𝔾_m = Spec ℤ[T, T⁻¹]`. -/
abbrev Gm := LaurentPolynomial ℤ

/-- The value `g(T)` of a point `g ∈ 𝔾_m(R)`. -/
def ev {R : Type*} [CommRing R] {_ : Algebra ℤ R} (g : Points ℤ Gm R) : R :=
  (g : WithConv (Gm →ₐ[ℤ] R)).ofConv (LaurentPolynomial.T 1)

theorem ev_mul {R : Type*} [CommRing R] {_ : Algebra ℤ R} (f g : Points ℤ Gm R) :
    ev (f * g) = ev f * ev g := by
  simp only [ev, Units.val_mul, AlgHom.convMul_def, AlgHom.coe_comp, Function.comp_apply,
    Bialgebra.comulAlgHom_apply, LaurentPolynomial.comul_T, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul]

theorem ev_mul_inv {R : Type*} [CommRing R] {_ : Algebra ℤ R} (g : Points ℤ Gm R) :
    ev g * ev g⁻¹ = 1 := by
  rw [← ev_mul, mul_inv_cancel]
  simp only [ev, Units.val_one, AlgHom.convOne_apply, LaurentPolynomial.counit_T, map_one]

theorem ev_injective {R : Type*} [CommRing R] {_ : Algebra ℤ R} :
    Function.Injective (fun g : Points ℤ Gm R => ev g) := fun _ _ h =>
  Units.ext (WithConv.ofConv_injective
    (AddMonoidAlgebra.algHom_ext' (MonoidHom.ext_mint h) (Subsingleton.elim _ _)))

theorem ev_pointsMap {R S : Type*} [CommRing R] {_ : Algebra ℤ R} [CommRing S] {_ : Algebra ℤ S}
    (φ : R →ₐ[ℤ] S) (g : Points ℤ Gm R) : ev (pointsMap ℤ Gm φ g) = φ (ev g) :=
  rfl

theorem ev_comap_counit {R : Type*} [CommRing R] {_ : Algebra ℤ R} (h : Points ℤ ℤ R) :
    ev (Points.comap ℤ (Bialgebra.counitBialgHom ℤ Gm) R h) = 1 := by
  show (h : WithConv (ℤ →ₐ[ℤ] R)).ofConv (Bialgebra.counitBialgHom ℤ Gm (LaurentPolynomial.T 1)) = 1
  rw [show Bialgebra.counitBialgHom ℤ Gm (LaurentPolynomial.T 1) = 1 from
    LaurentPolynomial.counit_T 1, map_one]

/-- The point `T ↦ u` of `𝔾_m(R)`. -/
def pt {R : Type*} [CommRing R] {_ : Algebra ℤ R} (u : Rˣ) : Points ℤ Gm R :=
  Points.ofAlgHom ℤ Gm (AddMonoidAlgebra.lift ℤ R ℤ
    { toFun := fun n => ((u ^ n.toAdd : Rˣ) : R)
      map_one' := by simp
      map_mul' := fun a b => by simp [zpow_add] })

theorem ev_pt {R : Type*} [CommRing R] {inst : Algebra ℤ R} (u : Rˣ) :
    @ev R _ inst (@pt R _ inst u) = u := by
  change AddMonoidAlgebra.lift ℤ R ℤ _ (LaurentPolynomial.T 1) = _
  rw [LaurentPolynomial.T, AddMonoidAlgebra.lift_single, Algebra.smul_def, map_one, one_mul]
  simp

/-- `G(ℤ) ⊆ G(ℚ)` for `G = 𝔾_m`: the point `T ↦ 2` is not integral. -/
theorem pt_two_not_mem_hyperspecial :
    pt (Units.mk0 (2 : ℚ) two_ne_zero) ∉ hyperspecialSubgroup ℤ Gm ℚ := by
  rintro ⟨g, hg⟩
  have h := congrArg ev hg
  rw [ev_pointsMap, ev_pt, Units.val_mk0, Algebra.ofId_apply, eq_intCast] at h
  have h2 : ev g = 2 := by exact_mod_cast h
  have h3 := ev_mul_inv g
  rw [h2] at h3
  omega

/-- `T ↦ -1` is an integral point of `𝔾_m`. -/
theorem pt_neg_one_mem_hyperspecial : pt (-1 : ℚˣ) ∈ hyperspecialSubgroup ℤ Gm ℚ :=
  ⟨pt (-1 : ℤˣ), ev_injective (by
    simp only [ev_pointsMap, ev_pt, eq_intCast, Units.val_neg, Units.val_one]
    norm_num)⟩

section General

variable (O : Type*) [CommRing O] (H : Type*) [CommRing H] [HopfAlgebra O H]
  (F : Type*) [CommRing F] [Algebra O F] (𝔭 : Ideal O)

theorem range_comap_id (R : Type*) [CommRing R] [Algebra O R] :
    (Points.comap O (BialgHom.id O H) R).range = ⊤ :=
  MonoidHom.range_eq_top.2 fun g =>
    ⟨g, Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))⟩

/-- Degenerate case `F = 𝒪`: the image of `G(𝒪) → G(𝒪)` is all of `G(𝒪)`. -/
theorem hyperspecialSubgroup_self : hyperspecialSubgroup O H O = ⊤ :=
  MonoidHom.range_eq_top.2 fun g =>
    ⟨g, Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))⟩

/-- Degenerate case: for `B = G` (a torus is its own Borel) the Iwahori subgroup is `G(𝒪)`. -/
theorem standardIwahoriSubgroup_id :
    standardIwahoriSubgroup O H F 𝔭 (BialgHom.id O H) = hyperspecialSubgroup O H F := by
  rw [standardIwahoriSubgroup, range_comap_id, Subgroup.comap_top, hyperspecialSubgroup,
    MonoidHom.range_eq_map]

/-- For `P = G` the standard parahoric subgroup is the hyperspecial `G(𝒪)` (Clay's `P_0`). -/
theorem standardParahoricOfParabolic_id :
    standardParahoricOfParabolic O H F 𝔭 (BialgHom.id O H) = hyperspecialSubgroup O H F := by
  rw [standardParahoricOfParabolic, range_comap_id, Subgroup.comap_top, hyperspecialSubgroup,
    MonoidHom.range_eq_map]

end General

/-- The congruence condition: for the trivial subgroup scheme `B = 1` and `𝔭 = (3)`, the integral
point `T ↦ -1` of `𝔾_m` is not in the preimage of `B(ℤ/3)`, since `-1 ≢ 1 (mod 3)`. -/
theorem pt_neg_one_not_mem_standardIwahori :
    pt (-1 : ℚˣ) ∉ standardIwahoriSubgroup ℤ Gm ℚ (Ideal.span {3})
      (Bialgebra.counitBialgHom ℤ Gm) := by
  rintro ⟨g, ⟨h, hh⟩, hgq⟩
  have e1 := congrArg ev hgq
  rw [ev_pointsMap, ev_pt, Algebra.ofId_apply, eq_intCast, Units.val_neg, Units.val_one] at e1
  have e1' : ev g = -1 := by exact_mod_cast e1
  have e2 := congrArg ev hh
  rw [ev_pointsMap, e1', ev_comap_counit, Ideal.Quotient.mkₐ_eq_mk,
    ← map_one (Ideal.Quotient.mk (Ideal.span {(3 : ℤ)})), Ideal.Quotient.eq,
    Ideal.mem_span_singleton] at e2
  omega

/-- The same congruence condition for the standard parahoric subgroup of `P = 1`. -/
theorem pt_neg_one_not_mem_standardParahoric :
    pt (-1 : ℚˣ) ∉ standardParahoricOfParabolic ℤ Gm ℚ (Ideal.span {3})
      (Bialgebra.counitBialgHom ℤ Gm) := by
  rintro ⟨g, ⟨h, hh⟩, hgq⟩
  have e1 := congrArg ev hgq
  rw [ev_pointsMap, ev_pt, Algebra.ofId_apply, eq_intCast, Units.val_neg, Units.val_one] at e1
  have e1' : ev g = -1 := by exact_mod_cast e1
  have e2 := congrArg ev hh
  rw [ev_pointsMap, e1', ev_comap_counit, Ideal.Quotient.mkₐ_eq_mk,
    ← map_one (Ideal.Quotient.mk (Ideal.span {(3 : ℤ)})), Ideal.Quotient.eq,
    Ideal.mem_span_singleton] at e2
  omega

/-- The congruence condition, positive case: for `B = 1` and `𝔭 = (2)`, the integral point
`T ↦ -1` of `𝔾_m` reduces to `1 ∈ B(ℤ/2)`, since `-1 ≡ 1 (mod 2)`, so it is in the Iwahori-type
subgroup (it is not in the image of `B(ℤ)`). -/
theorem pt_neg_one_mem_standardIwahori :
    pt (-1 : ℚˣ) ∈ standardIwahoriSubgroup ℤ Gm ℚ (Ideal.span {2})
      (Bialgebra.counitBialgHom ℤ Gm) := by
  refine ⟨pt (-1 : ℤˣ), ⟨1, ev_injective ?_⟩, ev_injective ?_⟩
  · change ev (Points.comap ℤ (Bialgebra.counitBialgHom ℤ Gm) _ 1) = ev (pointsMap ℤ Gm _ _)
    rw [ev_comap_counit, ev_pointsMap, ev_pt, Ideal.Quotient.mkₐ_eq_mk,
      ← map_one (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)})), Ideal.Quotient.eq,
      Ideal.mem_span_singleton]
    norm_num
  · change ev (pointsMap ℤ Gm _ _) = ev (pt _)
    simp only [ev_pointsMap, ev_pt, eq_intCast, Units.val_neg, Units.val_one]
    norm_num

/-- The same positive congruence case for the standard parahoric subgroup of `P = 1`. -/
theorem pt_neg_one_mem_standardParahoric :
    pt (-1 : ℚˣ) ∈ standardParahoricOfParabolic ℤ Gm ℚ (Ideal.span {2})
      (Bialgebra.counitBialgHom ℤ Gm) := by
  refine ⟨pt (-1 : ℤˣ), ⟨1, ev_injective ?_⟩, ev_injective ?_⟩
  · change ev (Points.comap ℤ (Bialgebra.counitBialgHom ℤ Gm) _ 1) = ev (pointsMap ℤ Gm _ _)
    rw [ev_comap_counit, ev_pointsMap, ev_pt, Ideal.Quotient.mkₐ_eq_mk,
      ← map_one (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)})), Ideal.Quotient.eq,
      Ideal.mem_span_singleton]
    norm_num
  · change ev (pointsMap ℤ Gm _ _) = ev (pt _)
    simp only [ev_pointsMap, ev_pt, eq_intCast, Units.val_neg, Units.val_one]
    norm_num

end ParahoricSanity
