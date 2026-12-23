import Canon.RepresentationTheory.Hecke.Parameters
import Canon.RepresentationTheory.Hecke.Trace.Sanity
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Analysis.Normed.Group.Ultra

noncomputable section

open LaurentPolynomial Pointwise

namespace DiscreteEquivariantBundle

/-- The sign representation of `ℤˣ` on `ℚ` over the point.
Catalogue: rt-def-hecke-algebra-3-sanity-helper. -/
def signRep : Representation ℚ ℤˣ (Π₀ _ : Unit, ℚ) where
  toFun g := ((g : ℤ) : ℚ) • 1
  map_one' := by simp
  map_mul' g h := by rw [Units.val_mul, Int.cast_mul, smul_mul_smul_comm, one_mul]

/-- The sign bundle over the point.
Catalogue: rt-def-hecke-algebra-3-sanity-helper. -/
def signBundle : DiscreteEquivariantBundle ℚ ℤˣ (fun _ : Unit ↦ ℚ) where
  ρ := signRep
  apply_single_eq_zero _ _ _ y h := absurd (Subsingleton.elim y _) h

/-- The swap `(a, b) ↦ (b, a)` on `⊕_{pt} ℚ²`.
Catalogue: rt-def-hecke-algebra-3-sanity-helper. -/
def swapOp : Module.End ℚ (Π₀ _ : Unit, ℚ × ℚ) :=
  DFinsupp.lsingle () ∘ₗ (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap ∘ₗ DFinsupp.lapply ()

/-- The projection `(a, b) ↦ (a, 0)` on `⊕_{pt} ℚ²`.
Catalogue: rt-def-hecke-algebra-3-sanity-helper. -/
def projOp : Module.End ℚ (Π₀ _ : Unit, ℚ × ℚ) :=
  DFinsupp.lsingle () ∘ₗ (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ) ∘ₗ DFinsupp.lapply ()

/-- The swap is an involution.
Catalogue: rt-def-hecke-algebra-3-sanity-helper. -/
theorem swapOp_mul_self : swapOp * swapOp = 1 :=
  DFinsupp.lhom_ext fun i v ↦ by cases i; simp [swapOp]

/-- `ℤˣ` acting on `ℚ²` by the swap.
Catalogue: rt-def-hecke-algebra-3-sanity-helper. -/
def swapRep : Representation ℚ ℤˣ (Π₀ _ : Unit, ℚ × ℚ) where
  toFun g := if (g : ℤ) = 1 then 1 else swapOp
  map_one' := by simp
  map_mul' g h := by
    rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl <;>
      simp [swapOp_mul_self]

/-- The swap bundle over the point.
Catalogue: rt-def-hecke-algebra-3-sanity-helper. -/
def swapBundle : DiscreteEquivariantBundle ℚ ℤˣ (fun _ : Unit ↦ ℚ × ℚ) where
  ρ := swapRep
  apply_single_eq_zero _ _ _ y h := absurd (Subsingleton.elim y _) h

/-- The trivial bundle `ℚ²` over the point.
Catalogue: rt-def-hecke-algebra-3-sanity-helper. -/
def trivialBundle : DiscreteEquivariantBundle ℚ ℤˣ (fun _ : Unit ↦ ℚ × ℚ) where
  ρ := 1
  apply_single_eq_zero _ _ _ y h := absurd (Subsingleton.elim y _) h

/-- Over the point with a one-dimensional fibre, `H = End_Γ(E) = End(E)`, which is the
ground field.
Catalogue: rt-def-hecke-algebra-3-sanity-1. -/
theorem heckeAlgebra_signBundle :
    signBundle.heckeAlgebra = ⊤ ∧ ∀ φ : Module.End ℚ (Π₀ _ : Unit, ℚ), ∃ c : ℚ, φ = c • 1 := by
  refine ⟨eq_top_iff.mpr fun φ _ ↦ (Subalgebra.mem_centralizer_iff ℚ).mpr ?_, fun φ ↦ ?_⟩
  · rintro _ ⟨g, rfl⟩
    change signRep g * φ = φ * signRep g
    simp only [signRep, MonoidHom.coe_mk, OneHom.coe_mk, smul_mul_assoc, mul_smul_comm, one_mul,
      mul_one]
  · refine ⟨φ (DFinsupp.single () 1) (), DFinsupp.lhom_ext fun i v ↦ ?_⟩
    obtain ⟨⟩ := i
    have h1 : φ (DFinsupp.single () 1) = DFinsupp.single () (φ (DFinsupp.single () 1) ()) :=
      DFinsupp.ext fun j ↦ by cases j; simp
    have h2 : (DFinsupp.single () v : Π₀ _ : Unit, ℚ) =
        v • (DFinsupp.single () (1 : ℚ) : Π₀ _ : Unit, ℚ) := by
      rw [← DFinsupp.single_smul, smul_eq_mul, mul_one]
    rw [h2, map_smul, h1]
    ext j
    cases j
    simp [mul_comm]

/-- Non-instance: the projection onto the first coordinate does not commute with the swap.
Catalogue: rt-def-hecke-algebra-3-sanity-2. -/
theorem projOp_not_mem_heckeAlgebra_swapBundle : projOp ∉ swapBundle.heckeAlgebra := by
  intro h
  have h1 := (Subalgebra.mem_centralizer_iff ℚ).mp h (swapRep (-1)) ⟨-1, rfl⟩
  have h2 := congrArg (fun φ : Module.End ℚ (Π₀ _ : Unit, ℚ × ℚ) ↦
    φ (DFinsupp.single () ((1 : ℚ), (0 : ℚ))) ()) h1
  simp [swapRep, swapOp, projOp] at h2

/-- For the trivial action every endomorphism, e.g. the projection, lies in `H`.
Catalogue: rt-def-hecke-algebra-3-sanity-3. -/
theorem projOp_mem_heckeAlgebra_trivialBundle : projOp ∈ trivialBundle.heckeAlgebra :=
  (Subalgebra.mem_centralizer_iff ℚ).mpr fun _ ⟨g, hg⟩ ↦ by
    subst hg
    simp [trivialBundle]

/-- Non-instance: the regular `Γ`-set `Γ = ℤ/2` with fibres `ℚ` cannot carry the trivial
representation (`g` must move `E_x` to `E_{gx}`).
Catalogue: rt-def-hecke-algebra-3-sanity-4. -/
theorem not_exists_regular_trivial :
    ¬ ∃ D : DiscreteEquivariantBundle ℚ (Multiplicative (ZMod 2))
      (fun _ : Multiplicative (ZMod 2) ↦ ℚ), D.ρ = 1 := by
  rintro ⟨D, hD⟩
  have hne : (1 : Multiplicative (ZMod 2)) ≠
      Multiplicative.ofAdd (1 : ZMod 2) • (1 : Multiplicative (ZMod 2)) := by
    rw [smul_eq_mul, mul_one]
    exact fun h ↦ absurd (congrArg Multiplicative.toAdd h) (by decide)
  have h := D.apply_single_eq_zero (Multiplicative.ofAdd (1 : ZMod 2)) 1 (1 : ℚ) 1 hne
  rw [hD] at h
  simp at h

/-- `κ(1)(x, x, g) = tr(g | E_x)`; for the sign at `g = −1` it is `−1`.
Catalogue: rt-con-trace-map-h-b-sanity-1. -/
theorem traceMap_one_signBundle : signBundle.traceMap 1 () () (-1) = -1 := by
  have key : ∀ f : ℚ →ₗ[ℚ] ℚ, f = (-1 : ℚ) • LinearMap.id → LinearMap.trace ℚ ℚ f = -1 := by
    rintro f rfl
    rw [map_smul, LinearMap.trace_id, Module.finrank_self]
    norm_num
  exact key _ (LinearMap.ext_ring (by simp [signBundle, signRep]))

/-- `κ(1)(x, x', g) = 0` for `x ≠ x'` (only the diagonal blocks of `1` are nonzero).
Catalogue: rt-con-trace-map-h-b-sanity-2. -/
theorem traceMap_one_of_ne {k Γ X : Type*} [DecidableEq X] {E : X → Type*} [Field k] [Group Γ]
    [MulAction Γ X] [∀ x, AddCommGroup (E x)] [∀ x, Module k (E x)]
    (D : DiscreteEquivariantBundle k Γ E) {x x' : X} (h : x ≠ x') (g : Γ) :
    D.traceMap 1 x x' g = 0 := by
  have key : ∀ f : E x →ₗ[k] E x, f = 0 → LinearMap.trace k (E x) f = 0 := by
    rintro f rfl
    exact map_zero _
  exact key _ (LinearMap.ext fun v ↦ by simp [h.symm])

/-- Non-instance: the constant function `1` on `Y₀` of the regular `ℤ`-set (`1` where `gx = x'`)
meets infinitely many orbits, whatever the radicals.
Catalogue: rt-con-extension-realization-27-1-27-13-setup-0-6-sanity-2. -/
theorem one_not_mem_finiteOrbitFunctions
    (D : ParabolicHeckeDatum ℚ (Multiplicative ℤ) (fun _ : Multiplicative ℤ ↦ ℚ)) :
    (fun x x' (g : Multiplicative ℤ) ↦ if g • x = x' then (1 : ℚ) else 0) ∉
      D.finiteOrbitFunctions := by
  rintro ⟨-, -, s, hs⟩
  obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset
    (s.image fun p : Multiplicative ℤ × Multiplicative ℤ ↦ p.2.toAdd - p.1.toAdd)
  obtain ⟨⟨p₁, p₂⟩, hp, g, hg⟩ := hs 1 (Multiplicative.ofAdd d) (Multiplicative.ofAdd d)
    (by beta_reduce; rw [if_pos (by rw [smul_eq_mul, mul_one])]; exact one_ne_zero)
  refine hd (Finset.mem_image.mpr ⟨(p₁, p₂), hp, ?_⟩)
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hg
  have e1 : Multiplicative.toAdd g + Multiplicative.toAdd p₁ = 0 := by
    simpa using congrArg Multiplicative.toAdd hg.1
  have e2 : Multiplicative.toAdd g + Multiplicative.toAdd p₂ = d := by
    simpa using congrArg Multiplicative.toAdd hg.2
  show Multiplicative.toAdd p₂ - Multiplicative.toAdd p₁ = d
  omega

end DiscreteEquivariantBundle

namespace ParabolicHeckeDatum

open DiscreteEquivariantBundle

/-- The trivial finite datum: `Γ = ℤˣ` acting trivially on `ℚ` over the point, radical `⊥`.
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-helper. -/
def trivialDatum : FiniteHeckeDatum ℚ ℤˣ (fun _ : Unit ↦ ℚ) where
  ρ := 1
  apply_single_eq_zero _ _ _ y h := absurd (Subsingleton.elim y _) h
  pretransitive := ⟨fun _ _ ↦ ⟨1, rfl⟩⟩
  radical _ := ⊥
  radical_le _ := bot_le
  radical_normal _ := by rw [Subgroup.bot_subgroupOf]; infer_instance
  radical_smul g _ := (Subgroup.smul_bot _).symm
  radical_trivial _ u hu v := by simp [Subgroup.mem_bot.mp hu]
  finite := inferInstance

/-- A finite group acting on a point with radical `⊥` is a finite datum.
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-5. -/
theorem nonempty_finiteHeckeDatum :
    Nonempty (FiniteHeckeDatum ℚ ℤˣ (fun _ : Unit ↦ ℚ)) :=
  ⟨trivialDatum⟩

/-- Non-instance: `ℤ` is infinite, so it carries no finite datum.
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-6. -/
theorem not_nonempty_finiteHeckeDatum_int :
    ¬ Nonempty (FiniteHeckeDatum ℚ (Multiplicative ℤ) (fun _ : Unit ↦ ℚ)) := by
  rintro ⟨D⟩
  have := D.finite
  exact not_finite (Multiplicative ℤ)

/-- Non-instance: the radical must act trivially on the fibre, so the sign representation of `ℤˣ`
over the point has no datum with radical `⊤`.
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-7. -/
theorem not_exists_sign_radical_top :
    ¬ ∃ D : ParabolicHeckeDatum ℚ ℤˣ (fun _ : Unit ↦ ℚ), D.ρ = signRep ∧ D.radical () = ⊤ := by
  rintro ⟨D, hρ, hU⟩
  have h := D.radical_trivial () (-1) (hU ▸ Subgroup.mem_top _) (1 : ℚ)
  rw [hρ] at h
  have h' := congrArg (fun f : Π₀ _ : Unit, ℚ ↦ f ()) h
  norm_num [signRep] at h'

/-- Non-instance: for `ℤ` (discrete) on a point the stabiliser `ℤ` is not compact: no
open-compact datum.
Catalogue: rt-con-extension-realization-27-1-27-13-setup-0-6-sanity-3. -/
theorem not_nonempty_openCompactHeckeDatum_int :
    ¬ Nonempty (OpenCompactHeckeDatum ℚ (Multiplicative ℤ) (fun _ : Unit ↦ ℚ)) := by
  rintro ⟨D⟩
  have h := D.isCompact_stabilizer ()
  have huniv : (MulAction.stabilizer (Multiplicative ℤ) () : Set (Multiplicative ℤ)) = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ rfl
  rw [huniv, isCompact_iff_finite, Set.finite_univ_iff] at h
  exact not_finite (Multiplicative ℤ)

attribute [local instance] Subsingleton.discreteTopology in
/-- The trivial group on a point is an open-compact datum (open compact stabiliser, open radical).
Catalogue: rt-con-extension-realization-27-1-27-13-setup-0-6-sanity-4. -/
theorem nonempty_openCompactHeckeDatum_unit :
    Nonempty (OpenCompactHeckeDatum ℚ Unit (fun _ : Unit ↦ ℚ)) :=
  ⟨{ ρ := 1
     apply_single_eq_zero := fun _ _ _ y h ↦ absurd (Subsingleton.elim y _) h
     pretransitive := ⟨fun _ _ ↦ ⟨(), rfl⟩⟩
     radical := fun _ ↦ ⊤
     radical_le := fun _ _ _ ↦ MulAction.mem_stabilizer_iff.mpr (Subsingleton.elim _ _)
     radical_normal := fun _ ↦ by rw [Subgroup.top_subgroupOf]; infer_instance
     radical_smul := fun g _ ↦ by rw [Subsingleton.elim g 1, map_one, one_smul]
     radical_trivial := fun _ _ _ _ ↦ by simp
     isOpen_stabilizer := fun _ ↦ isOpen_discrete _
     isCompact_stabilizer := fun _ ↦ Set.toFinite _ |>.isCompact
     isOpen_radical := fun _ ↦ isOpen_discrete _ }⟩

/-- `{0}` is not open in `ℤ_[2]`: `2^n → 0`.
Catalogue: rt-con-extension-realization-27-1-27-13-setup-0-6-sanity-helper. -/
theorem not_isOpen_bot_padicInt :
    ¬ IsOpen ((⊥ : Subgroup (Multiplicative ℤ_[2])) : Set (Multiplicative ℤ_[2])) := by
  intro h
  rw [Subgroup.coe_bot] at h
  change IsOpen ({0} : Set ℤ_[2]) at h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp h 0 rfl
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hx : ((2 : ℤ_[2]) ^ n) ∈ Metric.ball (0 : ℤ_[2]) ε := by
    rw [Metric.mem_ball, dist_zero_right, norm_pow]
    have h2 : ‖(2 : ℤ_[2])‖ = 1 / 2 := by simpa using PadicInt.norm_p (p := 2)
    rw [h2]
    exact hn
  exact pow_ne_zero n two_ne_zero (Set.mem_singleton_iff.mp (hball hx))

/-- Non-instance: the radical must be open, so `ℤ_[2]` acting on a point has no open-compact datum
with radical `⊥` (its stabiliser `ℤ_[2]` is open and compact).
Catalogue: rt-con-extension-realization-27-1-27-13-setup-0-6-sanity-5. -/
theorem not_exists_openCompactHeckeDatum_padicInt_bot :
    ¬ ∃ D : OpenCompactHeckeDatum ℚ (Multiplicative ℤ_[2]) (fun _ : Unit ↦ ℚ),
      D.radical () = ⊥ := by
  rintro ⟨D, hD⟩
  have h := D.isOpen_radical ()
  rw [hD] at h
  exact not_isOpen_bot_padicInt h

/-- `^1φ` (the diagonal orbit, `α = 1`) is the identity of `H`.
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-1. -/
theorem orbitElement_trivialDatum :
    trivialDatum.orbitElement () Set.univ (fun _ _ ↦ 1) = 1 := by
  refine DFinsupp.lhom_ext fun i v ↦ ?_
  cases i
  simp only [orbitElement, trivialDatum]
  simp
  exact Fintype.sum_eq_single ((), ()) fun c hc ↦ absurd rfl hc

/-- `^wφ` vanishes off its orbit: for `O = ∅` it is `0`.
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-2. -/
theorem orbitElement_empty {k Γ X : Type*} [DecidableEq X] [Fintype X] {E : X → Type*} [Field k]
    [Group Γ] [MulAction Γ X] [∀ x, AddCommGroup (E x)] [∀ x, Module k (E x)]
    (D : ParabolicHeckeDatum k Γ E) (x₀ : X) (α : Γ → Γ → Module.End k (E x₀)) :
    D.orbitElement x₀ ∅ α = 0 := by
  simp [orbitElement]

/-- `f_1(x, x, g) = tr(g | E_x)`, here `1`: `f_1` is not identically zero.
Catalogue: rt-con-functions-f-w-y-sanity-1. -/
theorem orbitTraceFunction_one (g : ℤˣ) :
    trivialDatum.orbitTraceFunction 1 0 () Set.univ (fun _ _ ↦ 1) () () g = 1 := by
  have key : ∀ f : ℚ →ₗ[ℚ] ℚ, f = LinearMap.id → LinearMap.trace ℚ ℚ f = 1 := by
    rintro f rfl
    rw [LinearMap.trace_id, Module.finrank_self, Nat.cast_one]
  simp only [orbitTraceFunction, orbitElement_trivialDatum, pow_zero, inv_one, one_smul]
  exact key _ (LinearMap.ext_ring (by simp [trivialDatum]))

/-- The normalisation `c⁻¹`, `c = sqrtq ^ n`: with `sqrtq = 2`, `n = 1` and `φ = 1`, the value at
`(x, x, 1)` is `1/2`.
Catalogue: rt-con-functions-f-w-y-sanity-2. -/
theorem orbitTraceFunction_sqrtq :
    trivialDatum.orbitTraceFunction 2 1 () Set.univ (fun _ _ ↦ 1) () () 1 = 1 / 2 := by
  have key : ∀ f : ℚ →ₗ[ℚ] ℚ, f = (1 / 2 : ℚ) • LinearMap.id → LinearMap.trace ℚ ℚ f = 1 / 2 := by
    rintro f rfl
    rw [map_smul, LinearMap.trace_id, Module.finrank_self]
    norm_num
  simp only [orbitTraceFunction, orbitElement_trivialDatum]
  exact key _ (LinearMap.ext_ring (by simp [trivialDatum]))

variable (G : Type*) [Group G] [DecidableEq G]

/-- The left regular representation of `G` on `⊕_{x ∈ G} ℚ`: `g δ_x = δ_{gx}`.
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-helper. -/
def regularRep : Representation ℚ G (Π₀ _ : G, ℚ) where
  toFun g :=
    { toFun := fun f ↦ DFinsupp.comapDomain' (fun y ↦ g⁻¹ * y) (h' := fun y ↦ g * y)
        (fun y ↦ mul_inv_cancel_left g y) f
      map_add' := fun f f' ↦ DFinsupp.comapDomain'_add _ _ f f'
      map_smul' := fun c f ↦ DFinsupp.comapDomain'_smul _ _ c f }
  map_one' := LinearMap.ext fun f ↦ DFinsupp.ext fun y ↦ by simp
  map_mul' g h := LinearMap.ext fun f ↦ DFinsupp.ext fun y ↦ by simp [mul_assoc]

variable {G}

/-- `g δ_x = δ_{gx}`.
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-helper. -/
theorem regularRep_single (g x : G) (v : ℚ) :
    regularRep G g (DFinsupp.single x v) = DFinsupp.single (g * x) v := by
  refine DFinsupp.ext fun y ↦ ?_
  simp only [regularRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    DFinsupp.comapDomain'_apply]
  by_cases hy : y = g * x
  · subst hy
    simp
  · rw [DFinsupp.single_eq_of_ne hy, DFinsupp.single_eq_of_ne]
    rintro rfl
    exact hy (mul_inv_cancel_left g y).symm

variable (G)

/-- The regular permutation bundle of `G` on itself (fibres `ℚ`), radical `⊥`.
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-helper. -/
def regularDatum : ParabolicHeckeDatum ℚ G (fun _ : G ↦ ℚ) where
  ρ := regularRep G
  apply_single_eq_zero g x v y hy := by
    rw [regularRep_single, DFinsupp.single_eq_of_ne (by rwa [smul_eq_mul] at hy)]
  pretransitive := ⟨fun x y ↦ ⟨y * x⁻¹, by simp⟩⟩
  radical _ := ⊥
  radical_le _ := bot_le
  radical_normal _ := by rw [Subgroup.bot_subgroupOf]; infer_instance
  radical_smul g _ := (Subgroup.smul_bot _).symm
  radical_trivial _ u hu v := by simp [Subgroup.mem_bot.mp hu]

variable {G} [Fintype G]

open Classical in
/-- On the regular bundle with `x₀ = 1`, `α = 1`: `^wφ δ_y = Σ_{(x, y) ∈ O} δ_x`.
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-helper. -/
theorem regularDatum_orbitElement_single (O : Set (G × G)) (y : G) (v : ℚ) :
    (regularDatum G).orbitElement 1 O (fun _ _ ↦ 1) (DFinsupp.single y v) =
      ∑ x ∈ Finset.univ.filter (fun x ↦ (x, y) ∈ O), DFinsupp.single x v := by
  classical
  have hg : ∀ x : G, ((regularDatum G).pretransitive.exists_smul_eq 1 x).choose = x := fun x ↦ by
    have h := ((regularDatum G).pretransitive.exists_smul_eq 1 x).choose_spec
    rwa [smul_eq_mul, mul_one] at h
  simp only [orbitElement, hg, LinearMap.sum_apply, LinearMap.comp_apply]
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single y]
  · split_ifs <;> simp [regularDatum, regularRep_single]
  · intro b _ hb
    split_ifs <;> simp [DFinsupp.single_eq_of_ne hb]
  · simp

/-- On the regular bundle of `ℤ/2` (`x₀ = 1`, `O` the off-diagonal, `α = 1`), `^wφ` is the
swap `ρ(σ)`, `σ` the generator.
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-3. -/
theorem orbitElement_regularDatum_swap :
    (regularDatum (Multiplicative (ZMod 2))).orbitElement 1 {q | q.1 ≠ q.2} (fun _ _ ↦ 1) =
      regularRep _ (Multiplicative.ofAdd 1) := by
  classical
  refine DFinsupp.lhom_ext fun y v ↦ ?_
  rw [regularDatum_orbitElement_single, regularRep_single]
  convert Finset.sum_singleton (fun x ↦ (DFinsupp.single x v : Π₀ _ : Multiplicative (ZMod 2), ℚ))
    (Multiplicative.ofAdd 1 * y)
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Set.mem_ofPred_eq]
  revert x y
  decide

/-- `^wφ ∈ H` for `α = 1` and a `Γ`-stable `O` on the regular bundle of a finite group.
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-4. -/
theorem orbitElement_mem_heckeAlgebra_regularDatum (O : Set (G × G))
    (hO : ∀ g : G, ∀ q ∈ O, (g * q.1, g * q.2) ∈ O) :
    (regularDatum G).orbitElement 1 O (fun _ _ ↦ 1) ∈ (regularDatum G).heckeAlgebra := by
  classical
  refine (Subalgebra.mem_centralizer_iff ℚ).mpr ?_
  rintro _ ⟨g, rfl⟩
  refine DFinsupp.lhom_ext fun y v ↦ ?_
  rw [Module.End.mul_apply, Module.End.mul_apply]
  change regularRep G g _ = (regularDatum G).orbitElement 1 O (fun _ _ ↦ 1) (regularRep G g _)
  rw [regularRep_single, regularDatum_orbitElement_single, regularDatum_orbitElement_single,
    map_sum, Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun x ↦ ?_
  have hiff : (x, y) ∈ O ↔ (g * x, g * y) ∈ O :=
    ⟨hO g (x, y), fun h ↦ by simpa using hO g⁻¹ _ h⟩
  by_cases hx : (x, y) ∈ O
  · rw [if_pos hx, if_pos (show ((Equiv.mulLeft g) x, g * y) ∈ O from hiff.mp hx),
      regularRep_single]
    rfl
  · rw [if_neg hx, if_neg (show ((Equiv.mulLeft g) x, g * y) ∉ O from mt hiff.mpr hx)]

section Tied

variable {k Γ X : Type*} [DecidableEq X] {E : X → Type*} [Field k] [Group Γ] [MulAction Γ X]
  [∀ x, AddCommGroup (E x)] [∀ x, Module k (E x)] (D : ParabolicHeckeDatum k Γ E)

/-- `ρ(g)` maps `E_x` into `E_{gx}`: `ρ(g) δ_x(v) = δ_{gx}(ρ(g) δ_x(v))_{gx}`.
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-helper. -/
theorem single_apply_smul_eq (g : Γ) (x : X) (v : E x) :
    DFinsupp.single (g • x) (D.ρ g (DFinsupp.single x v) (g • x)) =
      D.ρ g (DFinsupp.single x v) := by
  refine DFinsupp.ext fun y ↦ ?_
  by_cases hy : y = g • x
  · subst hy
    rw [DFinsupp.single_eq_same]
  · rw [DFinsupp.single_eq_of_ne hy, D.apply_single_eq_zero g x v y hy]

/-- The `z`-coordinate of `ρ(h) w` comes from the `h⁻¹z`-coordinate of `w`.
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-helper. -/
theorem rho_apply_eq (h : Γ) (w : Π₀ x, E x) (z : X) :
    D.ρ h w z = D.ρ h (DFinsupp.single (h⁻¹ • z) (w (h⁻¹ • z))) z := by
  have key : DFinsupp.lapply z ∘ₗ D.ρ h = DFinsupp.lapply z ∘ₗ D.ρ h ∘ₗ
      DFinsupp.lsingle (h⁻¹ • z) ∘ₗ DFinsupp.lapply (h⁻¹ • z) := by
    refine DFinsupp.lhom_ext fun y v ↦ ?_
    simp only [LinearMap.comp_apply, DFinsupp.lapply_apply, DFinsupp.lsingle_apply]
    by_cases hy : y = h⁻¹ • z
    · subst hy
      rw [DFinsupp.single_eq_same]
    · rw [DFinsupp.single_eq_of_ne fun e ↦ hy e.symm, DFinsupp.single_zero, map_zero,
        DFinsupp.zero_apply]
      exact D.apply_single_eq_zero h y v z fun e ↦ hy (by rw [e, inv_smul_smul])
  exact LinearMap.congr_fun key w

open Classical in
/-- The `(x₁, x₂)`-block of `orbitElement` at the chosen `g_x` (`g_x x₀ = x`).
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-helper. -/
theorem orbitElement_single_apply [Fintype X] (x₀ : X) (O : Set (X × X))
    (α : Γ → Γ → Module.End k (E x₀)) (x₁ x₂ : X) (v : E x₂) :
    D.orbitElement x₀ O α (DFinsupp.single x₂ v) x₁ = if (x₁, x₂) ∈ O then
      D.ρ (D.pretransitive.exists_smul_eq x₀ x₁).choose (DFinsupp.single x₀
        (α (D.pretransitive.exists_smul_eq x₀ x₁).choose
          (D.pretransitive.exists_smul_eq x₀ x₂).choose
          (D.ρ (D.pretransitive.exists_smul_eq x₀ x₂).choose⁻¹ (DFinsupp.single x₂ v) x₀))) x₁
      else 0 := by
  unfold orbitElement
  rw [LinearMap.sum_apply, DFinsupp.finsetSum_apply, Finset.sum_filter,
    Fintype.sum_eq_single (x₁, x₂)]
  · split_ifs <;> simp
  · rintro ⟨y₁, y₂⟩ hy
    split_ifs
    · simp only [LinearMap.comp_apply, DFinsupp.lsingle_apply, DFinsupp.lapply_apply]
      by_cases h2 : y₂ = x₂
      · subst h2
        have h1 : x₁ ≠ y₁ := fun h1 ↦ hy (by rw [h1])
        rw [DFinsupp.single_eq_of_ne h1]
      · simp [DFinsupp.single_eq_of_ne h2]
    · rfl

/-- For `g • x = y`: `δ_y((ρ(g) δ_x v)_y) = ρ(g) δ_x v`.
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-helper. -/
theorem single_apply_eq_of_smul_eq {g : Γ} {x y : X} (hg : g • x = y) (v : E x) :
    DFinsupp.single y (D.ρ g (DFinsupp.single x v) y) = D.ρ g (DFinsupp.single x v) := by
  subst hg
  exact D.single_apply_smul_eq g x v

/-- On tied data the `(x₁, x₂)`-block of `^wφ` is `g₁ ∘ α(g₁, g₂) ∘ g₂⁻¹` for every `g₁, g₂` with
`g_i x₀ = x_i`: it does not depend on the choice.
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-8. -/
theorem orbitElement_single_apply_of_isOrbitDatum [Fintype X] {x₀ : X} {O : Set (X × X)}
    {α : Γ → Γ → Module.End k (E x₀)} (h : D.IsOrbitDatum x₀ O α) {x₁ x₂ : X} (hx : (x₁, x₂) ∈ O)
    {g₁ g₂ : Γ} (h₁ : g₁ • x₀ = x₁) (h₂ : g₂ • x₀ = x₂) (v : E x₂) :
    D.orbitElement x₀ O α (DFinsupp.single x₂ v) x₁ =
      D.ρ g₁ (DFinsupp.single x₀ (α g₁ g₂ (D.ρ g₂⁻¹ (DFinsupp.single x₂ v) x₀))) x₁ := by
  rw [orbitElement_single_apply, if_pos hx]
  have s₁ := (D.pretransitive.exists_smul_eq x₀ x₁).choose_spec
  have s₂ := (D.pretransitive.exists_smul_eq x₀ x₂).choose_spec
  generalize (D.pretransitive.exists_smul_eq x₀ x₁).choose = c₁ at s₁ ⊢
  generalize (D.pretransitive.exists_smul_eq x₀ x₂).choose = c₂ at s₂ ⊢
  obtain ⟨p₁, rfl⟩ : ∃ p₁, c₁ = g₁ * p₁ := ⟨g₁⁻¹ * c₁, (mul_inv_cancel_left g₁ c₁).symm⟩
  obtain ⟨p₂, rfl⟩ : ∃ p₂, c₂ = g₂ * p₂ := ⟨g₂⁻¹ * c₂, (mul_inv_cancel_left g₂ c₂).symm⟩
  have hp₁ : p₁ ∈ MulAction.stabilizer Γ x₀ :=
    (smul_left_cancel_iff g₁).mp (by rw [← mul_smul, s₁, h₁])
  have hp₂ : p₂ ∈ MulAction.stabilizer Γ x₀ :=
    (smul_left_cancel_iff g₂).mp (by rw [← mul_smul, s₂, h₂])
  have hi₁ : p₁⁻¹ • x₀ = x₀ := by
    rw [inv_smul_eq_iff, MulAction.mem_stabilizer_iff.mp hp₁]
  have hi₂ : (g₂ * p₂)⁻¹ • x₂ = x₀ := by rw [← s₂, inv_smul_smul]
  have e₁ : ∀ w, D.ρ (g₁ * p₁) (D.ρ p₁⁻¹ w) = D.ρ g₁ w := fun w ↦ by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_right]
  have e₂ : D.ρ p₂ (D.ρ (g₂ * p₂)⁻¹ (DFinsupp.single x₂ v)) = D.ρ g₂⁻¹ (DFinsupp.single x₂ v) := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_rev, mul_inv_cancel_left]
  rw [h.mul_stabilizer g₁ g₂ p₁ hp₁ p₂ hp₂]
  simp only [LinearMap.comp_apply, DFinsupp.lapply_apply, DFinsupp.lsingle_apply]
  rw [D.single_apply_eq_of_smul_eq hi₂, e₂, D.single_apply_eq_of_smul_eq hi₁, e₁]

/-- On tied data `^wφ ∈ H`: it commutes with `Γ`.
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-9. -/
theorem orbitElement_mem_heckeAlgebra_of_isOrbitDatum [Fintype X] {x₀ : X} {O : Set (X × X)}
    {α : Γ → Γ → Module.End k (E x₀)} (h : D.IsOrbitDatum x₀ O α) :
    D.orbitElement x₀ O α ∈ D.heckeAlgebra := by
  refine (Subalgebra.mem_centralizer_iff k).mpr ?_
  rintro _ ⟨g, rfl⟩
  refine DFinsupp.lhom_ext fun y v ↦ DFinsupp.ext fun z ↦ ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, D.rho_apply_eq g _ z,
    ← D.single_apply_smul_eq g y v]
  have hiff : (g⁻¹ • z, y) ∈ O ↔ (z, g • y) ∈ O := by
    obtain ⟨p, rfl⟩ := h.isOrbit
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨g * a, show (g * a) • p = _ by
        rw [mul_smul, show a • p = _ from ha, Prod.smul_mk, smul_inv_smul]⟩
    · rintro ⟨a, ha⟩
      exact ⟨g⁻¹ * a, show (g⁻¹ * a) • p = _ by
        rw [mul_smul, show a • p = _ from ha, Prod.smul_mk, inv_smul_smul]⟩
  by_cases hO : (g⁻¹ • z, y) ∈ O
  · obtain ⟨g₁, h₁⟩ := D.pretransitive.exists_smul_eq x₀ (g⁻¹ • z)
    obtain ⟨g₂, h₂⟩ := D.pretransitive.exists_smul_eq x₀ y
    rw [D.orbitElement_single_apply_of_isOrbitDatum h hO h₁ h₂,
      D.orbitElement_single_apply_of_isOrbitDatum h (hiff.mp hO) (g₁ := g * g₁) (g₂ := g * g₂)
        (by rw [mul_smul, h₁, smul_inv_smul]) (by rw [mul_smul, h₂]),
      h.mul_left, D.single_apply_eq_of_smul_eq h₁, D.single_apply_smul_eq g y v,
      ← Module.End.mul_apply (D.ρ g), ← map_mul, ← Module.End.mul_apply (D.ρ (g * g₂)⁻¹),
      ← map_mul, mul_inv_rev, inv_mul_cancel_right]
  · rw [orbitElement_single_apply, if_neg hO, orbitElement_single_apply, if_neg (mt hiff.mpr hO),
      DFinsupp.single_zero, map_zero, DFinsupp.zero_apply]

/-- `heckeOrbitElement` lies in `H`.
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-10. -/
theorem heckeOrbitElement_mem_heckeAlgebra [Fintype X] {x₀ : X} {O : Set (X × X)}
    {α : Γ → Γ → Module.End k (E x₀)} (h : D.IsOrbitDatum x₀ O α) :
    D.heckeOrbitElement x₀ O α h ∈ D.heckeAlgebra :=
  D.orbitElement_mem_heckeAlgebra_of_isOrbitDatum h

end Tied

omit [Fintype G] in
/-- Inhabitant: on the regular bundle of a group, an orbit `O` with `α = 1` is tied (the
stabiliser of `1` is trivial).
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-11. -/
theorem isOrbitDatum_regularDatum (p : G × G) :
    (regularDatum G).IsOrbitDatum 1 (MulAction.orbit G p) (fun _ _ ↦ 1) where
  isOrbit := ⟨p, rfl⟩
  mul_left _ _ _ := rfl
  mul_stabilizer g₁ g₂ p₁ hp₁ p₂ hp₂ := by
    have e₁ : p₁ = 1 := by simpa using MulAction.mem_stabilizer_iff.mp hp₁
    have e₂ : p₂ = 1 := by simpa using MulAction.mem_stabilizer_iff.mp hp₂
    subst e₁ e₂
    refine LinearMap.ext fun v ↦ ?_
    simp only [inv_one, map_one, LinearMap.comp_apply, Module.End.one_apply,
      DFinsupp.lsingle_apply, DFinsupp.lapply_apply, DFinsupp.single_eq_same]

/-- The tied inhabitant on the regular bundle of `ℤ/2`: the off-diagonal orbit with `α = 1`.
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-helper. -/
theorem isOrbitDatum_regularDatum_swap :
    (regularDatum (Multiplicative (ZMod 2))).IsOrbitDatum 1
      (MulAction.orbit (Multiplicative (ZMod 2)) (1, Multiplicative.ofAdd 1)) (fun _ _ ↦ 1) :=
  isOrbitDatum_regularDatum _

/-- On the regular bundle of `ℤ/2` (`O` the diagonal orbit, `α = 1`) the `(1, 1)`-block of
`^wφ` is the identity of `E_1`, so `^wφ ≠ 0`.
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-12. -/
theorem heckeOrbitElement_regularDatum_single :
    (regularDatum (Multiplicative (ZMod 2))).heckeOrbitElement 1
      (MulAction.orbit (Multiplicative (ZMod 2)) (1, 1))
      (fun _ _ ↦ 1) (isOrbitDatum_regularDatum _) (DFinsupp.single 1 1) 1 = 1 := by
  rw [heckeOrbitElement, orbitElement_single_apply_of_isOrbitDatum _ (isOrbitDatum_regularDatum _)
    (MulAction.mem_orbit_self _) (one_smul _ _) (one_smul _ _)]
  simp only [inv_one, map_one, Module.End.one_apply, DFinsupp.single_eq_same]

/-- Non-instance, the untied template: on the regular bundle of `ℤ/2`, `O = {(1, 1)}` is not a
`Γ`-orbit (its orbit also holds `(σ, σ)`), so the data are not tied.
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-13. -/
theorem exists_not_isOrbitDatum_singleton :
    ∃ D : ParabolicHeckeDatum ℚ (Multiplicative (ZMod 2)) (fun _ : Multiplicative (ZMod 2) ↦ ℚ),
      ¬ D.IsOrbitDatum 1 {(1, 1)} (fun _ _ ↦ 1) := by
  refine ⟨regularDatum _, ?_⟩
  rintro ⟨⟨p, hp⟩, -, -⟩
  have h1 : p ∈ ({(1, 1)} : Set (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) :=
    hp ▸ MulAction.mem_orbit_self p
  have h2 : Multiplicative.ofAdd (1 : ZMod 2) • p ∈
      ({(1, 1)} : Set (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) :=
    hp ▸ MulAction.mem_orbit p (Multiplicative.ofAdd (1 : ZMod 2))
  rw [Set.mem_singleton_iff] at h1 h2
  rw [h1] at h2
  exact absurd h2 (by decide)

/-- Non-instance: `α` must be `Γ`-invariant. On the regular bundle of `ℤ/2` (trivial stabilisers),
`α(g₁, g₂) = [g₁ = 1]` on the diagonal orbit is not: `α(σ, σ) = 0 ≠ 1 = α(1, 1)`.
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-14. -/
theorem exists_not_isOrbitDatum_mul_left :
    ∃ D : ParabolicHeckeDatum ℚ (Multiplicative (ZMod 2)) (fun _ : Multiplicative (ZMod 2) ↦ ℚ),
      ¬ D.IsOrbitDatum 1 (MulAction.orbit (Multiplicative (ZMod 2)) (1, 1))
        (fun g₁ _ ↦ if g₁ = 1 then 1 else 0) := by
  refine ⟨regularDatum _, fun h ↦ ?_⟩
  have e := h.mul_left (Multiplicative.ofAdd 1) 1 1
  beta_reduce at e
  rw [mul_one, if_neg (by decide), if_pos rfl] at e
  exact zero_ne_one e

/-- Non-instance: `α` must be compatible with the stabiliser of `x₀`. Over the point with `ℤˣ`
acting trivially, `α(g₁, g₂) = [g₁ = g₂]` is `Γ`-invariant on the one orbit but
`α(1, −1) = 0 ≠ 1 = α(1, 1)`, with `−1` in the stabiliser.
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-15. -/
theorem exists_not_isOrbitDatum_stabilizer :
    ∃ D : ParabolicHeckeDatum ℚ ℤˣ (fun _ : Unit ↦ ℚ),
      ¬ D.IsOrbitDatum () Set.univ (fun g₁ g₂ ↦ if g₁ = g₂ then 1 else 0) := by
  refine ⟨trivialDatum.toParabolicHeckeDatum, fun h ↦ ?_⟩
  have e := LinearMap.congr_fun (h.mul_stabilizer 1 1 1 (Subsingleton.elim _ _) (-1)
    (Subsingleton.elim _ _)) 1
  beta_reduce at e
  rw [if_neg (by decide), if_pos rfl] at e
  simp only [trivialDatum, MonoidHom.one_apply, LinearMap.comp_apply, Module.End.one_apply,
    DFinsupp.lsingle_apply, DFinsupp.lapply_apply, DFinsupp.single_eq_same,
    LinearMap.zero_apply] at e
  exact zero_ne_one e

/-- `B` holds functions on `Y₀` only. Over the point with `Γ = ℤ/2` acting trivially and
radical `U = Γ`, the indicator of `g = 1` is not constant on the coset `gU = Γ`, so it is not in `B`
although its support lies in one orbit.
Catalogue: rt-con-extension-realization-27-1-27-13-setup-0-6-sanity-6. -/
theorem exists_radical_top_not_mem_finiteOrbitFunctions :
    ∃ D : ParabolicHeckeDatum ℚ (Multiplicative (ZMod 2)) (fun _ : Unit ↦ ℚ), D.radical () = ⊤ ∧
      (fun _ _ (g : Multiplicative (ZMod 2)) ↦ if g = 1 then (1 : ℚ) else 0) ∉
        D.finiteOrbitFunctions := by
  refine ⟨{ ρ := 1
            apply_single_eq_zero := fun _ _ _ y h ↦ absurd (Subsingleton.elim y _) h
            pretransitive := ⟨fun _ _ ↦ ⟨1, rfl⟩⟩
            radical := fun _ ↦ ⊤
            radical_le := fun _ _ _ ↦ MulAction.mem_stabilizer_iff.mpr (Subsingleton.elim _ _)
            radical_normal := fun _ ↦ by rw [Subgroup.top_subgroupOf]; infer_instance
            radical_smul := fun _ _ ↦ (eq_top_iff.mpr fun _ _ ↦
              Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (Subgroup.mem_top _)).symm
            radical_trivial := fun _ _ _ _ ↦ by rw [MonoidHom.one_apply, Module.End.one_apply] },
    rfl, ?_⟩
  rintro ⟨-, hu, -⟩
  have h := hu () () 1 (Multiplicative.ofAdd 1) (Subgroup.mem_top _)
  beta_reduce at h
  rw [one_mul, if_pos rfl, if_neg (by decide)] at h
  exact zero_ne_one h

/-- Non-instance: `B` holds only functions vanishing off `gx = x'`. On the regular bundle of `ℤ/2`
the constant function `1` is nonzero at `(1, 1, σ)` with `σ · 1 ≠ 1`.
Catalogue: rt-con-extension-realization-27-1-27-13-setup-0-6-sanity-7. -/
theorem exists_const_not_mem_finiteOrbitFunctions :
    ∃ D : ParabolicHeckeDatum ℚ (Multiplicative (ZMod 2)) (fun _ : Multiplicative (ZMod 2) ↦ ℚ),
      (fun _ _ _ ↦ (1 : ℚ)) ∉ D.finiteOrbitFunctions :=
  ⟨regularDatum _, fun ⟨h0, _, _⟩ ↦ one_ne_zero (h0 1 1 (Multiplicative.ofAdd 1) (by decide))⟩

/-- The sign datum of `ℤˣ` over the point, radical `⊥`.
Catalogue: rt-con-functions-f-w-y-sanity-helper. -/
def signDatum : ParabolicHeckeDatum ℚ ℤˣ (fun _ : Unit ↦ ℚ) where
  toDiscreteEquivariantBundle := signBundle
  pretransitive := ⟨fun _ _ ↦ ⟨1, rfl⟩⟩
  radical _ := ⊥
  radical_le _ := bot_le
  radical_normal _ := by rw [Subgroup.bot_subgroupOf]; infer_instance
  radical_smul g _ := (Subgroup.smul_bot _).symm
  radical_trivial _ u hu v := by simp [Subgroup.mem_bot.mp hu]

/-- `f_1(x, x, g) = tr(g | E_x)` at a non-trivial action: for the sign, `f_1((), (), −1)
= −1`.
Catalogue: rt-con-functions-f-w-y-sanity-3. -/
theorem orbitTraceFunction_signDatum :
    signDatum.orbitTraceFunction 1 0 () Set.univ (fun _ _ ↦ 1) () () (-1) = -1 := by
  have hu : ∀ g : ℤˣ, ((g : ℤ) : ℚ) * (g : ℤ) = 1 := fun g ↦ by
    rcases Int.units_eq_one_or g with rfl | rfl <;> norm_num
  have h1 : signDatum.orbitElement () Set.univ (fun _ _ ↦ 1) = 1 := by
    refine DFinsupp.lhom_ext fun i v ↦ ?_
    cases i
    simp only [orbitElement, signDatum, signBundle, signRep]
    rw [Finset.sum_filter, Fintype.sum_eq_single ((), ()) fun c hc ↦ absurd rfl hc,
      if_pos (Set.mem_univ _)]
    refine DFinsupp.ext fun z ↦ ?_
    cases z
    simp [← mul_assoc, hu]
  simp only [orbitTraceFunction, h1, pow_zero, inv_one, one_smul]
  exact traceMap_one_signBundle

/-- The normalisation of the scheme for `f_w`, on every datum: the value at `(sqrtq, n)` is
`(sqrtq ^ n)⁻¹` times the value at `(1, 0)`, the unnormalised `κ(^wφ)`. So `q^{-ℓ(w)/2}` divides
(not multiplies), is not dropped, and at `sqrtq = 0`, `n ≥ 1` gives `0⁻¹ = 0`.
Catalogue: rt-con-functions-f-w-y -/
theorem orbitTraceFunction_eq_inv_pow_mul :
    ∀ (Γ X : Type) [Group Γ] [MulAction Γ X] [Fintype X] [DecidableEq X]
      (D : ParabolicHeckeDatum ℚ Γ (fun _ : X ↦ ℚ)) (sqrtq : ℚ) (n : ℕ) (x₀ : X)
      (O : Set (X × X)) (α : Γ → Γ → Module.End ℚ ℚ) (x x' : X) (g : Γ),
      D.orbitTraceFunction sqrtq n x₀ O α x x' g =
        (sqrtq ^ n)⁻¹ * D.orbitTraceFunction 1 0 x₀ O α x x' g := by
  intro Γ X _ _ _ _ D sqrtq n x₀ O α x x' g
  simp only [orbitTraceFunction, DiscreteEquivariantBundle.traceMap, pow_zero, inv_one, one_smul,
    LinearMap.comp_smul, LinearMap.smul_comp, map_smul, smul_eq_mul]

#print axioms orbitTraceFunction_eq_inv_pow_mul

end ParabolicHeckeDatum

namespace DiscreteEquivariantBundle

/-- The indicator of `{(x, x, 1)}` on the regular `ℤ`-set is a function on `Y₀` whose support, the
diagonal, lies in one orbit on `X × X`: it is in `B` although its support is infinite.
Catalogue: rt-con-extension-realization-27-1-27-13-setup-0-6-sanity-1. -/
theorem diagonal_mem_finiteOrbitFunctions :
    ∃ D : ParabolicHeckeDatum ℚ (Multiplicative ℤ) (fun _ : Multiplicative ℤ ↦ ℚ),
      (fun x x' (g : Multiplicative ℤ) ↦ if g = 1 ∧ x = x' then (1 : ℚ) else 0) ∈
        D.finiteOrbitFunctions := by
  refine ⟨ParabolicHeckeDatum.regularDatum _, ?_, ?_, {(1, 1)}, ?_⟩
  · intro x x' g h
    refine if_neg fun hg ↦ h ?_
    rw [hg.1, one_smul, hg.2]
  · intro x x' g u hu
    rw [Subgroup.mem_bot.mp hu, mul_one]
  · intro x x' _ hf
    refine ⟨(1, 1), Finset.mem_singleton_self _, MulAction.mem_orbit_iff.mpr ⟨x, ?_⟩⟩
    have hxx : x = x' := by by_contra hne; exact hf (if_neg fun h ↦ hne h.2)
    subst hxx
    rw [Prod.smul_mk, smul_eq_mul, mul_one]

end DiscreteEquivariantBundle

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Agreement: in the split case `L = ℓ`, `v_s = v`.
Catalogue: rt-not-ring-parameters-v-s-sanity-1. -/
theorem weightParameter_length (i : B) :
    cs.weightParameter (fun w ↦ (cs.length w : ℤ)) i = T 1 := by
  simp [weightParameter, cs.length_simple]

/-- Degenerate: `L = 0` gives `v_s = 1`.
Catalogue: rt-not-ring-parameters-v-s-sanity-2. -/
theorem weightParameter_zero (i : B) : cs.weightParameter 0 i = 1 := by
  simp [weightParameter, T_zero]

/-- `v_s` is exponential in `L`: `v^{(L + L')(s)} = v^{L(s)} v^{L'(s)}`.
Catalogue: rt-not-ring-parameters-v-s-sanity-3. -/
theorem weightParameter_add (L L' : W → ℤ) (i : B) :
    cs.weightParameter (L + L') i = cs.weightParameter L i * cs.weightParameter L' i := by
  rw [weightParameter, weightParameter, weightParameter, Pi.add_apply, T_add]

/-- `s` is a left descent of itself.
Catalogue: rt-con-iwahori-hecke-algebra-h-attached-u-l-sanity-helper. -/
theorem isLeftDescent_simple_self (i : B) : cs.IsLeftDescent (cs.simple i) i := by
  unfold IsLeftDescent; rw [cs.simple_mul_simple_self, cs.length_one, cs.length_simple]; omega

/-- Lusztig's quadratic relation `(T_s − v_s)(T_s + v_s⁻¹) = 0`, read on the regular module:
`T_s δ_s = (v_s − v_s⁻¹) δ_s + δ_1` (as `T_s δ_1 = δ_s`).
Catalogue: rt-con-iwahori-hecke-algebra-h-attached-u-l-sanity-1. -/
theorem lusztig_generator_single_simple (L : W → ℤ)
    (hL : ∀ i j, Odd (M i j) → L (cs.simple i) = L (cs.simple j)) (i : B) :
    cs.iwahoriHeckeOperator (.lusztig (fun i ↦ L (cs.simple i)) hL) i
        (Finsupp.single (cs.simple i) 1) =
      (T (L (cs.simple i)) - T (-L (cs.simple i)) : ℤ[T;T⁻¹]) •
          (Finsupp.single (cs.simple i) 1 : W →₀ ℤ[T;T⁻¹]) +
        (Finsupp.single 1 1 : W →₀ ℤ[T;T⁻¹]) := by
  simp [iwahoriHeckeOperator, CoxeterMatrix.HeckeParameters.lusztig,
    cs.isLeftDescent_simple_self, cs.simple_mul_simple_self]

/-- `T_s` (with Lusztig's parameters) lies in `H(W, L)`.
Catalogue: rt-con-iwahori-hecke-algebra-h-attached-u-l-sanity-3. -/
theorem iwahoriHeckeOperator_mem_weightedHeckeAlgebra (L : W → ℤ)
    (hL : ∀ i j, Odd (M i j) → L (cs.simple i) = L (cs.simple j)) (i : B) :
    cs.iwahoriHeckeOperator (.lusztig (fun i ↦ L (cs.simple i)) hL) i ∈
      cs.weightedHeckeAlgebra L hL :=
  Algebra.subset_adjoin ⟨i, rfl⟩

/-- Degenerate: at `L = 0`, `T_s δ_s = δ_1`: `T_s² = 1`, the group algebra `A[W]`.
Catalogue: rt-con-iwahori-hecke-algebra-h-attached-u-l-sanity-2. -/
theorem lusztig_zero_generator_single_simple
    (hL : ∀ i j, Odd (M i j) → (0 : W → ℤ) (cs.simple i) = (0 : W → ℤ) (cs.simple j)) (i : B) :
    cs.iwahoriHeckeOperator (.lusztig (fun i ↦ (0 : W → ℤ) (cs.simple i)) hL) i
        (Finsupp.single (cs.simple i) 1) =
      (Finsupp.single 1 1 : W →₀ ℤ[T;T⁻¹]) := by
  simp [iwahoriHeckeOperator, CoxeterMatrix.HeckeParameters.lusztig, cs.simple_mul_simple_self]

/-- Degenerate: `Ω^1 = Ω`.
Catalogue: rt-con-group-u-j-semidirect-product-algebra-h-u-j-sanity-1. -/
theorem autCentralizer_one (Ω : Subgroup (MulAut W)) : autCentralizer Ω 1 = Ω :=
  inf_eq_left.mpr fun _ _ ↦ Subgroup.mem_centralizer_iff.mpr (by simp)

/-- Degenerate: `Ω^{u,∅} = Ω^u`.
Catalogue: rt-con-group-u-j-semidirect-product-algebra-h-u-j-sanity-2. -/
theorem autStabilizer_empty (Ω : Subgroup (MulAut W)) (u : MulAut W) :
    cs.autStabilizer Ω u ∅ = autCentralizer Ω u :=
  inf_eq_left.mpr fun _ _ ↦ by simp [MulAction.mem_stabilizer_iff]

/-- In type `A₂`, conjugation by `w₀ = s₁s₂s₁` swaps `s₁` and `s₂`; it lies in `Ω^{u,S}` for
`Ω = Aut(W)`, `u` itself (`a(J) = J` as a set, not pointwise).
Catalogue: rt-con-group-u-j-semidirect-product-algebra-h-u-j-sanity-3. -/
theorem conj_longest_mem_autStabilizer {W : Type*} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.A 2) W) :
    MulAut.conj (cs.simple 0 * cs.simple 1 * cs.simple 0) ∈
      cs.autStabilizer ⊤ (MulAut.conj (cs.simple 0 * cs.simple 1 * cs.simple 0)) Set.univ := by
  have hm : (CoxeterMatrix.A 2) 0 1 = 3 := rfl
  have h3 := cs.simple_mul_simple_pow 0 1
  rw [hm] at h3
  rw [pow_three'] at h3
  simp only [← mul_assoc] at h3
  have hs : MulAut.conj (cs.simple 0 * cs.simple 1 * cs.simple 0) (cs.simple 0) = cs.simple 1 := by
    rw [MulAut.conj_apply]
    simp only [mul_inv_rev, cs.inv_simple, mul_assoc, cs.simple_mul_simple_cancel_left]
    have h5 := (eq_inv_of_mul_eq_one_left h3).trans (cs.inv_simple 1)
    simpa only [mul_assoc] using h5
  have ht : MulAut.conj (cs.simple 0 * cs.simple 1 * cs.simple 0) (cs.simple 1) = cs.simple 0 := by
    rw [MulAut.conj_apply]
    simp only [mul_inv_rev, cs.inv_simple]
    calc _ = cs.simple 0 * cs.simple 1 * cs.simple 0 * cs.simple 1 * cs.simple 0 * cs.simple 1 *
          cs.simple 0 := by simp only [mul_assoc]
      _ = cs.simple 0 := by rw [h3, one_mul]
  unfold autStabilizer autCentralizer
  refine Subgroup.mem_inf.mpr ⟨Subgroup.mem_inf.mpr ⟨Subgroup.mem_top _,
    Subgroup.mem_centralizer_iff.mpr fun h hh ↦ by rw [Set.mem_singleton_iff.mp hh]⟩,
    MulAction.mem_stabilizer_iff.mpr ?_⟩
  ext x
  simp only [Set.mem_smul_set, Set.image_univ, Set.mem_range, Fin.exists_fin_two, MulAut.smul_def]
  constructor
  · rintro ⟨_, h | h, rfl⟩ <;> subst h
    · exact Or.inr hs.symm
    · exact Or.inl ht.symm
  · rintro (h | h) <;> subst h
    · exact ⟨_, Or.inr rfl, ht⟩
    · exact ⟨_, Or.inl rfl, hs⟩

variable {R : Type*} [CommRing R] (p : M.HeckeParameters R) {Ω : Type*} [Group Ω]
  (σ : Ω →* MulAut W)

/-- An automorphism mapping simple reflections to simple reflections does not increase length.
Catalogue: rt-con-group-u-j-semidirect-product-algebra-h-u-j-sanity-helper. -/
theorem length_apply_of_forall_exists_simple {a : MulAut W}
    (ha : ∀ i, ∃ j, a (cs.simple i) = cs.simple j) (w : W) : cs.length (a w) ≤ cs.length w := by
  have hword : ∀ ω : List B, ∃ ω' : List B, ω'.length = ω.length ∧
      a (cs.wordProd ω) = cs.wordProd ω' := by
    intro ω
    induction ω with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons i ω ih =>
      obtain ⟨ω', hl, hω'⟩ := ih
      obtain ⟨j, hj⟩ := ha i
      exact ⟨j :: ω', by simp [hl], by rw [wordProd_cons, map_mul, hj, hω', wordProd_cons]⟩
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  obtain ⟨ω', hl, hω'⟩ := hword ω
  rw [hω', hω.eq, ← hl]
  exact cs.length_wordProd_le ω'

variable {p σ}

/-- `P_{σ a} T_s P_{σ a}⁻¹ = T_{σ a (s)}` on `R[W]` for `σ a` preserving `S` and the parameters.
Catalogue: rt-con-group-u-j-semidirect-product-algebra-h-u-j-sanity-helper. -/
theorem conj_iwahoriHeckeOperator
    (hΩ : ∀ a i, ∃ j, σ a (cs.simple i) = cs.simple j ∧ p.a j = p.a i ∧ p.b j = p.b i)
    (a₀ : Ω) {i j : B} (hj : σ a₀ (cs.simple i) = cs.simple j)
    (haj : p.a j = p.a i) (hbj : p.b j = p.b i) :
    Finsupp.lmapDomain R R (σ a₀) * cs.iwahoriHeckeOperator p i *
        Finsupp.lmapDomain R R ⇑(σ a₀)⁻¹ = cs.iwahoriHeckeOperator p j := by
  set a := σ a₀ with ha
  have hS : ∀ b, ∀ i, ∃ j, σ b (cs.simple i) = cs.simple j := fun b i ↦
    (hΩ b i).imp fun _ h ↦ h.1
  have hlen : ∀ w, cs.length (a w) = cs.length w := fun w ↦
    le_antisymm (cs.length_apply_of_forall_exists_simple (hS a₀) w)
      (by simpa [ha] using cs.length_apply_of_forall_exists_simple (hS a₀⁻¹) (a w))
  refine Finsupp.lhom_ext fun w r ↦ ?_
  have hw : a (cs.simple i * a⁻¹ w) = cs.simple j * w := by
    rw [map_mul, hj, MulAut.apply_inv_self]
  have hd : cs.IsLeftDescent (a⁻¹ w) i ↔ cs.IsLeftDescent w j := by
    unfold IsLeftDescent
    rw [← hlen (cs.simple i * a⁻¹ w), ← hlen (a⁻¹ w), hw, MulAut.apply_inv_self]
  simp only [Module.End.mul_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    iwahoriHeckeOperator, map_smul, Finsupp.linearCombination_single]
  by_cases hwj : cs.IsLeftDescent w j
  · rw [if_pos (hd.mpr hwj), if_pos hwj]
    simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single, hj, haj, hbj]
  · rw [if_neg (mt hd.mp hwj), if_neg hwj]
    simp [Finsupp.mapDomain_single, hj]

variable (hΩ : ∀ a i, ∃ j, σ a (cs.simple i) = cs.simple j ∧ p.a j = p.a i ∧ p.b j = p.b i)

/-- `h ⊗ a` in `H ⋊ A[Ω]`.
Catalogue: rt-con-group-u-j-semidirect-product-algebra-h-u-j-sanity-helper. -/
def semidirectSingle (a : Ω) (h : cs.iwahoriHeckeAlgebra p) : cs.semidirectHeckeAlgebra p σ hΩ :=
  SkewMonoidAlgebra.single a h

/-- `a T_s a⁻¹ = T_{σ a (s)}` in `H ⋊ A[Ω]`, for `σ a` preserving `S` and the parameters.
Catalogue: rt-con-group-u-j-semidirect-product-algebra-h-u-j-sanity-6. -/
theorem semidirect_conj
    (a : Ω) {i j : B} (hj : σ a (cs.simple i) = cs.simple j)
    (haj : p.a j = p.a i) (hbj : p.b j = p.b i) :
    cs.semidirectSingle hΩ a 1 * cs.semidirectSingle hΩ 1 (cs.iwahoriHeckeGenerator p i) *
      cs.semidirectSingle hΩ a⁻¹ 1 = cs.semidirectSingle hΩ 1 (cs.iwahoriHeckeGenerator p j) := by
  let _ := cs.heckeAutAction p σ hΩ
  have e : a • cs.iwahoriHeckeGenerator p i = cs.iwahoriHeckeGenerator p j :=
    Subtype.ext (cs.conj_iwahoriHeckeOperator hΩ a hj haj hbj)
  calc _ = (SkewMonoidAlgebra.single (a * 1 * a⁻¹)
        (1 * a • cs.iwahoriHeckeGenerator p i * (a * 1) • 1) :
          SkewMonoidAlgebra (cs.iwahoriHeckeAlgebra p) Ω) := by
        rw [← SkewMonoidAlgebra.single_mul_single, ← SkewMonoidAlgebra.single_mul_single]; rfl
    _ = _ := by rw [mul_one, mul_inv_cancel, smul_one, mul_one, one_mul, e]; rfl

/-- The elements `1 ⊗ a` of `H ⋊ A[Ω]` compose as `Ω`: `a · b = ab`.
Catalogue: rt-con-group-u-j-semidirect-product-algebra-h-u-j-sanity-4. -/
theorem semidirect_single_mul_single (a b : Ω) :
    cs.semidirectSingle hΩ a 1 * cs.semidirectSingle hΩ b 1 = cs.semidirectSingle hΩ (a * b) 1 := by
  let _ := cs.heckeAutAction p σ hΩ
  exact SkewMonoidAlgebra.single_mul_single.trans (by rw [smul_one, mul_one]; rfl)

/-- `(T_s ⊗ 1)(1 ⊗ a) = T_s ⊗ a`: the untwisted side of the product.
Catalogue: rt-con-group-u-j-semidirect-product-algebra-h-u-j-sanity-5. -/
theorem semidirect_generator_mul_single (a : Ω) (i : B) :
    cs.semidirectSingle hΩ 1 (cs.iwahoriHeckeGenerator p i) * cs.semidirectSingle hΩ a 1 =
      cs.semidirectSingle hΩ a (cs.iwahoriHeckeGenerator p i) := by
  let _ := cs.heckeAutAction p σ hΩ
  exact SkewMonoidAlgebra.single_mul_single.trans (by rw [one_smul, mul_one, one_mul]; rfl)

/-- `H ⋊ A[Ω]` is an `A`-algebra acting on the `H` factor: `r • (h ⊗ a) = (r • h) ⊗ a`.
Catalogue: rt-con-group-u-j-semidirect-product-algebra-h-u-j-sanity-7. -/
theorem semidirect_smul_single (r : R) (a : Ω) (h : cs.iwahoriHeckeAlgebra p) :
    r • cs.semidirectSingle hΩ a h = cs.semidirectSingle hΩ a (r • h) :=
  SkewMonoidAlgebra.smul_single r a h

/-- `σ` need not be injective: for `W` trivial (type `A₀`), `Ω = ℤ/2` and `σ = 1`, `H ⋊ A[Ω]` is
`A[ℤ/2]` and `1 ⊗ a ≠ 1 ⊗ 1` for the generator `a` (Lusztig's `C̃₄`, `u = 1`, `J = S − {s₂}`:
`𝒲^u = {1}` but `Ω^{u,J} = ℤ/2`).
Catalogue: rt-con-group-u-j-semidirect-product-algebra-h-u-j-sanity-8. -/
theorem semidirect_single_ofAdd_ne_single_one_of_trivial :
    letI cs := (CoxeterMatrix.A 0).toCoxeterSystem
    letI σ : Multiplicative (ZMod 2) →* MulAut (CoxeterMatrix.A 0).Group := 1
    letI hΩ : ∀ a i, ∃ j, σ a (cs.simple i) = cs.simple j ∧
        (CoxeterMatrix.HeckeParameters.generic _).a j =
          (CoxeterMatrix.HeckeParameters.generic _).a i ∧
        (CoxeterMatrix.HeckeParameters.generic _).b j =
          (CoxeterMatrix.HeckeParameters.generic _).b i := fun _ i ↦ i.elim0
    (SkewMonoidAlgebra.single (Multiplicative.ofAdd 1) 1 :
        cs.semidirectHeckeAlgebra (.generic _) σ hΩ) ≠
      (SkewMonoidAlgebra.single 1 1 : cs.semidirectHeckeAlgebra (.generic _) σ hΩ) :=
  fun h ↦ absurd ((SkewMonoidAlgebra.single_left_inj one_ne_zero).mp h) (by decide)

/-- `(h, h') = ε(i(h) h')`.
Catalogue: rt-def-bilinear-form-hecke-algebra-sanity-helper. -/
theorem heckeForm_apply (h h' : cs.heckeAlgebra) :
    cs.heckeForm h h' = cs.heckeTrace ((cs.heckeIndexInversion h).unop * h') := rfl

/-- Degenerate: `(1, h) = ε(h)`.
Catalogue: rt-def-bilinear-form-hecke-algebra-sanity-1. -/
theorem heckeForm_one_left (h : cs.heckeAlgebra) : cs.heckeForm 1 h = cs.heckeTrace h := by
  rw [heckeForm_apply, map_one, MulOpposite.unop_one, one_mul]

/-- `(H_s, H_s) = ε(H_s H_s) = 1`.
Catalogue: rt-def-bilinear-form-hecke-algebra-sanity-3. -/
theorem heckeForm_generator_self (i : B) :
    cs.heckeForm (cs.heckeGenerator i) (cs.heckeGenerator i) = 1 := by
  rw [heckeForm_apply, HeckeTraceSanity.heckeIndexInversion_heckeGenerator,
    HeckeTraceSanity.heckeTrace_heckeGenerator_mul_self]

/-- `i` is an involution: `i(i(h)) = h`.
Catalogue: rt-def-bilinear-form-hecke-algebra-sanity-helper. -/
theorem heckeIndexInversion_unop_unop (h : cs.heckeAlgebra) :
    (cs.heckeIndexInversion (cs.heckeIndexInversion h).unop).unop = h :=
  HeckeTraceSanity.ext_single cs fun y ↦ Finsupp.ext fun x ↦ by
    rw [HeckeTraceSanity.coeff_heckeIndexInversion, HeckeTraceSanity.coeff_heckeIndexInversion]

/-- The form is symmetric: `(h, h') = (h', h)` (as `ε ∘ i = ε` and `i` is an anti-involution).
Catalogue: rt-def-bilinear-form-hecke-algebra-sanity-4. -/
theorem heckeForm_comm (h h' : cs.heckeAlgebra) : cs.heckeForm h h' = cs.heckeForm h' h := by
  rw [heckeForm_apply, heckeForm_apply,
    ← HeckeTraceSanity.heckeTrace_heckeIndexInversion cs ((cs.heckeIndexInversion h').unop * h),
    map_mul cs.heckeIndexInversion, MulOpposite.unop_mul, heckeIndexInversion_unop_unop]

/-- The generator `H_s δ_w` when `s` is not a left descent of `w`.
Catalogue: rt-def-bilinear-form-hecke-algebra-sanity-helper. -/
theorem heckeOperator_single_of_not {w : W} {i : B} (h : ¬ cs.IsLeftDescent w i) :
    cs.heckeOperator i (Finsupp.single w 1) = Finsupp.single (cs.simple i * w) 1 := by
  simp [heckeOperator, h]

/-- The generator `H_s δ_w` when `s` is a left descent of `w`.
Catalogue: rt-def-bilinear-form-hecke-algebra-sanity-helper. -/
theorem heckeOperator_single_of {w : W} {i : B} (h : cs.IsLeftDescent w i) :
    cs.heckeOperator i (Finsupp.single w 1) =
      Finsupp.single (cs.simple i * w) 1 + (T (-1) - T 1 : ℤ[T;T⁻¹]) • Finsupp.single w 1 := by
  simp [heckeOperator, h]

/-- `(H_s H_t, H_s H_t) = ε(H_t H_s H_s H_t) = 1` for `s ≠ t`: the anti-involution reverses the
word (without it the value is `ε(H_sH_tH_sH_t)`, `0` when `m_st ≥ 3`).
Catalogue: rt-def-bilinear-form-hecke-algebra-sanity-2. -/
theorem heckeForm_generator_mul (i j : B) (hij : cs.simple i ≠ cs.simple j) :
    cs.heckeForm (cs.heckeGenerator i * cs.heckeGenerator j)
      (cs.heckeGenerator i * cs.heckeGenerator j) = 1 := by
  have hunop : (MulOpposite.opLinearEquiv ℤ[T;T⁻¹]).symm
      (cs.heckeIndexInversion.toAlgHom (cs.heckeGenerator i * cs.heckeGenerator j)) =
        cs.heckeGenerator j * cs.heckeGenerator i :=
    HeckeTraceSanity.heckeIndexInversion_heckeGenerator_mul cs i j
  have hne1 : ∀ k : B, cs.simple k ≠ 1 := fun k h ↦ by
    have := cs.length_simple k
    rw [h, cs.length_one] at this
    omega
  have hij1 : cs.simple i * cs.simple j ≠ 1 := fun h ↦
    hij (mul_right_cancel (h.trans (cs.simple_mul_simple_self j).symm))
  have hjij : cs.simple j * (cs.simple i * cs.simple j) ≠ 1 := fun h ↦ by
    refine hne1 i ?_
    calc cs.simple i = cs.simple j * (cs.simple j * (cs.simple i * cs.simple j)) * cs.simple j := by
          rw [cs.simple_mul_simple_cancel_left, mul_assoc, cs.simple_mul_simple_self, mul_one]
      _ = 1 := by rw [h, mul_one, cs.simple_mul_simple_self]
  have hsi := cs.length_simple i
  have hsj := cs.length_simple j
  have hlen : cs.length (cs.simple i * cs.simple j) = 2 := by
    rcases cs.length_simple_mul (cs.simple j) i with h | h
    · omega
    · exact absurd (cs.length_eq_zero_iff.mp (by omega)) hij1
  have d1 : ¬ cs.IsLeftDescent (cs.simple j) i := by
    unfold IsLeftDescent; omega
  have d2 : cs.IsLeftDescent (cs.simple i * cs.simple j) i := by
    unfold IsLeftDescent; rw [cs.simple_mul_simple_cancel_left]; omega
  have d3 : cs.IsLeftDescent (cs.simple j) j := by
    unfold IsLeftDescent; rw [cs.simple_mul_simple_self, cs.length_one]; omega
  simp only [heckeForm, LinearMap.compr₂_apply, LinearMap.comp_apply, LinearMap.mul_apply',
    LinearEquiv.coe_coe, AlgHom.toLinearMap_apply, hunop]
  change ((cs.heckeGenerator j * cs.heckeGenerator i * (cs.heckeGenerator i *
    cs.heckeGenerator j) : cs.heckeAlgebra) : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]))
      (Finsupp.single 1 1) 1 = 1
  simp only [Subalgebra.coe_mul, Module.End.mul_apply, heckeGenerator]
  rw [cs.heckeOperator_single_of_not (cs.not_isLeftDescent_one j), mul_one,
    cs.heckeOperator_single_of_not d1, cs.heckeOperator_single_of d2,
    cs.simple_mul_simple_cancel_left, map_add, map_smul, cs.heckeOperator_single_of d3,
    cs.simple_mul_simple_self]
  by_cases d4 : cs.IsLeftDescent (cs.simple i * cs.simple j) j
  · rw [cs.heckeOperator_single_of d4]
    simp [hne1, hij1, hjij]
  · rw [cs.heckeOperator_single_of_not d4]
    simp [hne1, hjij]

end CoxeterSystem

noncomputable section

open Pointwise Matrix

namespace RT.Witnesses.RepresentationTheory.Hecke.Parameters

section Permutation

variable (k : Type*) [Field k] (G : Type*) [Group G] (X : Type*) [MulAction G X]

/-- The permutation representation of `G` on `⊕_{x ∈ X} k`: `(g f)(y) = f(g⁻¹ y)`. -/
def permRep : Representation k G (Π₀ _ : X, k) where
  toFun g :=
    { toFun := fun f ↦ DFinsupp.comapDomain' (fun y ↦ g⁻¹ • y) (h' := fun y ↦ g • y)
        (fun y ↦ smul_inv_smul g y) f
      map_add' := fun f f' ↦ DFinsupp.comapDomain'_add _ _ f f'
      map_smul' := fun c f ↦ DFinsupp.comapDomain'_smul _ _ c f }
  map_one' := LinearMap.ext fun f ↦ DFinsupp.ext fun y ↦ by simp
  map_mul' g h := LinearMap.ext fun f ↦ DFinsupp.ext fun y ↦ by simp [mul_smul]

variable {k G X} [DecidableEq X]

theorem permRep_single (g : G) (x : X) (v : k) :
    permRep k G X g (DFinsupp.single x v) = DFinsupp.single (g • x) v := by
  refine DFinsupp.ext fun y ↦ ?_
  simp only [permRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    DFinsupp.comapDomain'_apply]
  by_cases hy : y = g • x
  · subst hy
    simp
  · rw [DFinsupp.single_eq_of_ne hy, DFinsupp.single_eq_of_ne]
    rintro rfl
    exact hy (smul_inv_smul g y).symm

variable (k G X)

/-- The permutation bundle `k[X]`: the trivial line bundle over the `G`-set `X`. -/
def permBundle : DiscreteEquivariantBundle k G (fun _ : X ↦ k) where
  ρ := permRep k G X
  apply_single_eq_zero g x v y hy := by
    rw [permRep_single, DFinsupp.single_eq_of_ne hy]

end Permutation

section Coset

variable {G : Type*} [Group G] (K K₁ : Subgroup G)

/-- The radical `U_{gK} = g K₁ g⁻¹` over the coset space `G ⧸ K`. -/
def cosetRadical (x : G ⧸ K) : Subgroup G where
  carrier := {h | ∀ g : G, (g : G ⧸ K) = x → g⁻¹ * h * g ∈ K₁}
  one_mem' g _ := by simp
  mul_mem' {a b} ha hb g hg := by
    have e : g⁻¹ * (a * b) * g = (g⁻¹ * a * g) * (g⁻¹ * b * g) := by group
    rw [e]
    exact K₁.mul_mem (ha g hg) (hb g hg)
  inv_mem' {a} ha g hg := by
    have e : g⁻¹ * a⁻¹ * g = (g⁻¹ * a * g)⁻¹ := by group
    rw [e]
    exact K₁.inv_mem (ha g hg)

variable {K K₁}

theorem mem_cosetRadical_mk (hN : ∀ c ∈ K, ∀ u ∈ K₁, c * u * c⁻¹ ∈ K₁) (g h : G) :
    h ∈ cosetRadical K K₁ (g : G ⧸ K) ↔ g⁻¹ * h * g ∈ K₁ := by
  refine ⟨fun hh ↦ hh g rfl, fun hh g' hg' ↦ ?_⟩
  have hc : g'⁻¹ * g ∈ K := QuotientGroup.eq.mp hg'
  have e : g'⁻¹ * h * g' = (g'⁻¹ * g) * (g⁻¹ * h * g) * (g'⁻¹ * g)⁻¹ := by group
  rw [e]
  exact hN _ hc _ hh

theorem mem_stabilizer_mk (g h : G) :
    h ∈ MulAction.stabilizer G (g : G ⧸ K) ↔ g⁻¹ * h * g ∈ K := by
  rw [MulAction.mem_stabilizer_iff, MulAction.Quotient.smul_mk, QuotientGroup.eq]
  have e : (h * g)⁻¹ * g = (g⁻¹ * h * g)⁻¹ := by group
  rw [smul_eq_mul, e, inv_mem_iff]

variable (k : Type*) [Field k] (K K₁)

open Classical in
/-- The datum `(G, G ⧸ K, k[G ⧸ K], U_{gK} = g K₁ g⁻¹)` for `K₁ ⊴ K`. -/
def cosetDatum (hle : K₁ ≤ K) (hN : ∀ c ∈ K, ∀ u ∈ K₁, c * u * c⁻¹ ∈ K₁) :
    ParabolicHeckeDatum k G (fun _ : G ⧸ K ↦ k) where
  toDiscreteEquivariantBundle := permBundle k G (G ⧸ K)
  pretransitive := inferInstance
  radical := cosetRadical K K₁
  radical_le x := QuotientGroup.induction_on x fun g h hh ↦
    (mem_stabilizer_mk g h).2 (hle ((mem_cosetRadical_mk hN g h).1 hh))
  radical_normal x := QuotientGroup.induction_on x fun g ↦ by
    refine (Subgroup.normal_subgroupOf_iff fun h hh ↦
      (mem_stabilizer_mk g h).2 (hle ((mem_cosetRadical_mk hN g h).1 hh))).2 fun h c hh hc ↦ ?_
    rw [mem_cosetRadical_mk hN] at hh ⊢
    rw [mem_stabilizer_mk] at hc
    have e : g⁻¹ * (c * h * c⁻¹) * g = (g⁻¹ * c * g) * (g⁻¹ * h * g) * (g⁻¹ * c * g)⁻¹ := by
      group
    rw [e]
    exact hN _ hc _ hh
  radical_smul a x := QuotientGroup.induction_on x fun g ↦ by
    ext h
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAction.Quotient.smul_mk,
      mem_cosetRadical_mk hN, mem_cosetRadical_mk hN, MulAut.smul_def, ← map_inv,
      MulAut.conj_apply]
    have e : (a * g)⁻¹ * h * (a * g) = g⁻¹ * (a⁻¹ * h * a⁻¹⁻¹) * g := by group
    rw [smul_eq_mul, e]
  radical_trivial x u hu v := by
    have hx : u • x = x := by
      induction x using QuotientGroup.induction_on with
      | H g => exact (mem_stabilizer_mk g u).2 (hle ((mem_cosetRadical_mk hN g u).1 hu))
    change permRep k G (G ⧸ K) u _ = _
    rw [permRep_single, hx]

end Coset

section SLTwo

variable (R : Type*) [CommRing R]

/-- The upper-triangular Borel subgroup `B` of `SL₂(R)`. -/
def borel : Subgroup (SpecialLinearGroup (Fin 2) R) where
  carrier := {g | g 1 0 = 0}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two] at *
    rw [ha, hb]
    ring
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_inv, adjugate_fin_two] at *
    simp [ha]

/-- The unipotent radical `U` of `B`: upper unitriangular matrices. -/
def unipotent : Subgroup (SpecialLinearGroup (Fin 2) R) where
  carrier := {g | g 1 0 = 0 ∧ g 0 0 = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two] at *
    rw [ha.1, hb.1, ha.2, hb.2]
    constructor <;> ring
  inv_mem' {a} ha := by
    have hdet := a.2
    rw [det_fin_two, ha.1, ha.2] at hdet
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_inv, adjugate_fin_two] at *
    simp [ha.1]
    linear_combination hdet

theorem unipotent_le_borel : unipotent R ≤ borel R := fun _ h ↦ h.1

theorem borel_conj_mem_unipotent :
    ∀ c ∈ borel R, ∀ u ∈ unipotent R, c * u * c⁻¹ ∈ unipotent R := by
  intro c hc u hu
  have hdet := c.2
  rw [det_fin_two] at hdet
  change c 1 0 = 0 at hc
  obtain ⟨hu1, hu2⟩ := hu
  refine ⟨?_, ?_⟩ <;>
    simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, adjugate_fin_two, mul_apply,
      Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one, hc, hu1, hu2] at hdet ⊢
  · ring
  · linear_combination hdet

end SLTwo

section Padic

variable (p : ℕ) [Fact p.Prime]

theorem norm_add_le_one {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem norm_add_lt_one {x y : ℚ_[p]} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x + y‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)

/-- The maximal parahoric `SL₂(ℤ_p)` of `SL₂(ℚ_p)`: integral entries. -/
def integralSL : Subgroup (SpecialLinearGroup (Fin 2) ℚ_[p]) where
  carrier := {g | ∀ i j, ‖g i j‖ ≤ 1}
  one_mem' i j := by
    by_cases h : i = j <;> simp [one_apply, h]
  mul_mem' {a b} ha hb i j := by
    simp only [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two]
    refine norm_add_le_one p ?_ ?_ <;> rw [norm_mul] <;>
      exact mul_le_one₀ (ha _ _) (norm_nonneg _) (hb _ _)
  inv_mem' {a} ha i j := by
    simp only [SpecialLinearGroup.coe_inv, adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> simp <;> exact ha _ _

/-- The principal congruence subgroup `1 + p M₂(ℤ_p)`: the pro-unipotent radical of `SL₂(ℤ_p)`. -/
def congruenceSL : Subgroup (SpecialLinearGroup (Fin 2) ℚ_[p]) where
  carrier := {g | ∀ i j, ‖g i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ < 1}
  one_mem' i j := by simp
  mul_mem' {a b} ha hb i j := by
    have e : ((a * b : SpecialLinearGroup (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1 =
        ((a : Matrix _ _ _) - 1) + ((b : Matrix _ _ _) - 1) +
          ((a : Matrix _ _ _) - 1) * ((b : Matrix _ _ _) - 1) := by
      rw [SpecialLinearGroup.coe_mul]; noncomm_ring
    rw [← Matrix.sub_apply, e]
    simp only [Matrix.add_apply, Matrix.sub_apply, mul_apply, Fin.sum_univ_two]
    refine norm_add_lt_one p (norm_add_lt_one p (ha i j) (hb i j)) (norm_add_lt_one p ?_ ?_) <;>
      rw [norm_mul] <;>
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (ha _ _) (hb _ _).le
  inv_mem' {a} ha i j := by
    simp only [SpecialLinearGroup.coe_inv, adjugate_fin_two]
    have h00 := ha 0 0
    have h01 := ha 0 1
    have h10 := ha 1 0
    have h11 := ha 1 1
    simp only [one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, one_apply_ne,
      sub_zero] at h00 h01 h10 h11
    fin_cases i <;> fin_cases j <;> simpa [norm_neg]

theorem congruenceSL_le_integralSL : congruenceSL p ≤ integralSL p := fun g hg i j ↦ by
  have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1 := by
    by_cases h : i = j <;> simp [one_apply, h]
  simpa using norm_add_le_one p (hg i j).le h1

theorem norm_mul_apply_lt {A B : Matrix (Fin 2) (Fin 2) ℚ_[p]} (i j : Fin 2)
    (h : ∀ l, ‖A i l‖ * ‖B l j‖ < 1) : ‖(A * B) i j‖ < 1 := by
  rw [mul_apply, Fin.sum_univ_two]
  exact norm_add_lt_one p (by rw [norm_mul]; exact h 0) (by rw [norm_mul]; exact h 1)

theorem integralSL_conj_mem_congruenceSL :
    ∀ c ∈ integralSL p, ∀ u ∈ congruenceSL p, c * u * c⁻¹ ∈ congruenceSL p := by
  intro c hc u hu i j
  have hc' : c⁻¹ ∈ integralSL p := (integralSL p).inv_mem hc
  have hcc : ((c : Matrix (Fin 2) (Fin 2) ℚ_[p]) * ((c⁻¹ : SpecialLinearGroup (Fin 2) ℚ_[p]) :
      Matrix (Fin 2) (Fin 2) ℚ_[p])) = 1 := by
    rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one]
  have e : ((c * u * c⁻¹ : SpecialLinearGroup (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1 =
      (c : Matrix _ _ _) * ((u : Matrix _ _ _) - 1) *
        ((c⁻¹ : SpecialLinearGroup (Fin 2) ℚ_[p]) : Matrix _ _ _) := by
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, mul_sub, sub_mul, mul_one, hcc]
  rw [← Matrix.sub_apply, e]
  refine norm_mul_apply_lt p i j fun l ↦
    mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) ?_ (hc' l j)
  exact norm_mul_apply_lt p i l fun m ↦
    mul_lt_one_of_nonneg_of_lt_one_right (hc i m) (norm_nonneg _) (hu m l)

theorem isOpen_integralSL : IsOpen (integralSL p : Set (SpecialLinearGroup (Fin 2) ℚ_[p])) := by
  have e : (integralSL p : Set (SpecialLinearGroup (Fin 2) ℚ_[p])) =
      ⋂ i, ⋂ j, (fun g : SpecialLinearGroup (Fin 2) ℚ_[p] ↦ g i j) ⁻¹' Metric.closedBall 0 1 := by
    ext g
    simp only [Set.mem_iInter, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    rfl
  rw [e]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    (IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).preimage (by fun_prop)

theorem isOpen_congruenceSL :
    IsOpen (congruenceSL p : Set (SpecialLinearGroup (Fin 2) ℚ_[p])) := by
  have e : (congruenceSL p : Set (SpecialLinearGroup (Fin 2) ℚ_[p])) =
      ⋂ i, ⋂ j, (fun g : SpecialLinearGroup (Fin 2) ℚ_[p] ↦ g i j) ⁻¹'
        Metric.ball ((1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j) 1 := by
    ext g
    simp only [Set.mem_iInter, Set.mem_preimage, Metric.mem_ball, dist_eq_norm]
    rfl
  rw [e]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    Metric.isOpen_ball.preimage (by fun_prop)

theorem isCompact_integralSL :
    IsCompact (integralSL p : Set (SpecialLinearGroup (Fin 2) ℚ_[p])) := by
  let S : Set (Matrix (Fin 2) (Fin 2) ℚ_[p]) :=
    Set.univ.pi fun _ : Fin 2 ↦ Set.univ.pi fun _ : Fin 2 ↦ Metric.closedBall (0 : ℚ_[p]) 1
  have hS : IsCompact S :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1
  have e : (integralSL p : Set (SpecialLinearGroup (Fin 2) ℚ_[p])) = Subtype.val ⁻¹' S := by
    ext g
    change (∀ i j, ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1) ↔ (g : Matrix _ _ _) ∈ S
    exact ⟨fun h i _ j _ ↦ by simpa using h i j, fun h i j ↦ by simpa using h i trivial j trivial⟩
  rw [e]
  exact (SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℚ_[p])).isCompact_preimage hS

theorem norm_mul_le_one {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy

theorem norm_mul_lt_one_left {x y : ℚ_[p]} (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ < 1 := by
  rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hx hy

theorem norm_mul_lt_one_right {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ < 1) : ‖x * y‖ < 1 := by
  rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right hx (norm_nonneg _) hy

/-- The Iwahori subgroup `I ⊆ SL₂(ℤ_p)`: integral entries, lower-left entry in `pℤ_p` (the
preimage of the Borel `B(𝔽_p)` under reduction). -/
def iwahoriSL : Subgroup (SpecialLinearGroup (Fin 2) ℚ_[p]) where
  carrier := {g | (∀ i j, ‖g i j‖ ≤ 1) ∧ ‖g 1 0‖ < 1}
  one_mem' := ⟨(integralSL p).one_mem, by simp⟩
  mul_mem' {a b} ha hb := by
    refine ⟨(integralSL p).mul_mem ha.1 hb.1, ?_⟩
    simp only [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two]
    exact norm_add_lt_one p (norm_mul_lt_one_left p ha.2 (hb.1 0 0))
      (norm_mul_lt_one_right p (ha.1 1 1) hb.2)
  inv_mem' {a} ha := by
    refine ⟨(integralSL p).inv_mem ha.1, ?_⟩
    simpa [SpecialLinearGroup.coe_inv, adjugate_fin_two] using ha.2

/-- The pro-unipotent radical `I⁺` of the Iwahori subgroup: `I` with diagonal `≡ 1 (mod p)` (the
preimage of the unipotent radical `U(𝔽_p)`; `I / I⁺ = T(𝔽_p)`). -/
def iwahoriRadical : Subgroup (SpecialLinearGroup (Fin 2) ℚ_[p]) where
  carrier := {g | g ∈ iwahoriSL p ∧ ‖g 0 0 - 1‖ < 1 ∧ ‖g 1 1 - 1‖ < 1}
  one_mem' := ⟨(iwahoriSL p).one_mem, by simp, by simp⟩
  mul_mem' {a b} ha hb := by
    obtain ⟨⟨ha, ha10⟩, ha00, ha11⟩ := ha
    obtain ⟨⟨hb, hb10⟩, hb00, hb11⟩ := hb
    refine ⟨(iwahoriSL p).mul_mem ⟨ha, ha10⟩ ⟨hb, hb10⟩, ?_, ?_⟩ <;>
      simp only [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two]
    · have e : a 0 0 * b 0 0 + a 0 1 * b 1 0 - 1 =
          (a 0 0 - 1) * b 0 0 + (b 0 0 - 1) + a 0 1 * b 1 0 := by ring
      rw [e]
      exact norm_add_lt_one p (norm_add_lt_one p (norm_mul_lt_one_left p ha00 (hb 0 0)) hb00)
        (norm_mul_lt_one_right p (ha 0 1) hb10)
    · have e : a 1 0 * b 0 1 + a 1 1 * b 1 1 - 1 =
          a 1 0 * b 0 1 + ((a 1 1 - 1) * b 1 1 + (b 1 1 - 1)) := by ring
      rw [e]
      exact norm_add_lt_one p (norm_mul_lt_one_left p ha10 (hb 0 1))
        (norm_add_lt_one p (norm_mul_lt_one_left p ha11 (hb 1 1)) hb11)
  inv_mem' {a} ha := by
    refine ⟨(iwahoriSL p).inv_mem ha.1, ?_, ?_⟩
    · simpa [SpecialLinearGroup.coe_inv, adjugate_fin_two] using ha.2.2
    · simpa [SpecialLinearGroup.coe_inv, adjugate_fin_two] using ha.2.1

theorem iwahoriRadical_le_iwahoriSL : iwahoriRadical p ≤ iwahoriSL p := fun _ h ↦ h.1

theorem congruenceSL_le_iwahoriRadical : congruenceSL p ≤ iwahoriRadical p := fun g hg ↦ by
  have h10 := hg 1 0
  have h00 := hg 0 0
  have h11 := hg 1 1
  simp only [one_apply_eq, ne_eq, one_ne_zero, not_false_eq_true, one_apply_ne, sub_zero]
    at h10 h00 h11
  exact ⟨⟨congruenceSL_le_integralSL p hg, h10⟩, h00, h11⟩

theorem iwahoriSL_conj_mem_iwahoriRadical :
    ∀ c ∈ iwahoriSL p, ∀ u ∈ iwahoriRadical p, c * u * c⁻¹ ∈ iwahoriRadical p := by
  intro c hc u hu
  have hcu : c * u * c⁻¹ ∈ iwahoriSL p :=
    (iwahoriSL p).mul_mem ((iwahoriSL p).mul_mem hc hu.1) ((iwahoriSL p).inv_mem hc)
  have hdet := c.2
  rw [det_fin_two] at hdet
  obtain ⟨hc, hc10⟩ := hc
  obtain ⟨⟨hu, hu10⟩, hu00, hu11⟩ := hu
  refine ⟨hcu, ?_, ?_⟩ <;>
    simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, adjugate_fin_two, mul_apply,
      Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one]
  · have key : ‖c 0 0 * c 1 1 * (u 0 0 - 1) + c 0 1 * c 1 1 * u 1 0 +
        (-c 0 0 * u 0 1) * c 1 0 + (-c 0 1 * c 1 0) * (u 1 1 - 1)‖ < 1 :=
      norm_add_lt_one p (norm_add_lt_one p (norm_add_lt_one p
        (norm_mul_lt_one_right p (norm_mul_le_one p (hc 0 0) (hc 1 1)) hu00)
        (norm_mul_lt_one_right p (norm_mul_le_one p (hc 0 1) (hc 1 1)) hu10))
        (norm_mul_lt_one_right p (norm_mul_le_one p (by simpa using hc 0 0) (hu 0 1)) hc10))
        (norm_mul_lt_one_right p (norm_mul_le_one p (by simpa using hc 0 1) hc10.le) hu11)
    convert key using 2
    linear_combination hdet
  · have key : ‖(-c 1 0 * c 0 1) * (u 0 0 - 1) + (-c 1 1 * c 0 1) * u 1 0 +
        (c 0 0 * u 0 1) * c 1 0 + c 1 1 * c 0 0 * (u 1 1 - 1)‖ < 1 :=
      norm_add_lt_one p (norm_add_lt_one p (norm_add_lt_one p
        (norm_mul_lt_one_right p (norm_mul_le_one p (by simpa using hc 1 0) (hc 0 1)) hu00)
        (norm_mul_lt_one_right p (norm_mul_le_one p (by simpa using hc 1 1) (hc 0 1)) hu10))
        (norm_mul_lt_one_right p (norm_mul_le_one p (hc 0 0) (hu 0 1)) hc10))
        (norm_mul_lt_one_right p (norm_mul_le_one p (hc 1 1) (hc 0 0)) hu11)
    convert key using 2
    linear_combination hdet

theorem isOpen_iwahoriRadical :
    IsOpen (iwahoriRadical p : Set (SpecialLinearGroup (Fin 2) ℚ_[p])) :=
  Subgroup.isOpen_mono (congruenceSL_le_iwahoriRadical p) (isOpen_congruenceSL p)

theorem isOpen_iwahoriSL : IsOpen (iwahoriSL p : Set (SpecialLinearGroup (Fin 2) ℚ_[p])) :=
  Subgroup.isOpen_mono ((congruenceSL_le_iwahoriRadical p).trans (iwahoriRadical_le_iwahoriSL p))
    (isOpen_congruenceSL p)

theorem isCompact_iwahoriSL : IsCompact (iwahoriSL p : Set (SpecialLinearGroup (Fin 2) ℚ_[p])) :=
  (isCompact_integralSL p).of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (isOpen_iwahoriSL p))
    fun _ h ↦ h.1

end Padic

section Parahoric

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (k : Type*) [Field k]
  (K K₁ : Subgroup G)

open Classical in
/-- The open-compact datum on `G ⧸ K` for `K` open compact and `K₁ ⊴ K` open. -/
def cosetParahoric (hle : K₁ ≤ K) (hN : ∀ c ∈ K, ∀ u ∈ K₁, c * u * c⁻¹ ∈ K₁)
    (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) (hK₁o : IsOpen (K₁ : Set G)) :
    OpenCompactHeckeDatum k G (fun _ : G ⧸ K ↦ k) where
  toParabolicHeckeDatum := cosetDatum (k := k) (K := K) (K₁ := K₁) hle hN
  isOpen_stabilizer x := QuotientGroup.induction_on x fun g ↦ by
    have e : (MulAction.stabilizer G (g : G ⧸ K) : Set G) = (fun h ↦ g⁻¹ * h * g) ⁻¹' K :=
      Set.ext fun h ↦ mem_stabilizer_mk g h
    rw [e]
    exact hKo.preimage (by fun_prop)
  isCompact_stabilizer x := QuotientGroup.induction_on x fun g ↦ by
    have e : (MulAction.stabilizer G (g : G ⧸ K) : Set G) = (fun c ↦ g * c * g⁻¹) '' K := by
      ext h
      rw [SetLike.mem_coe, mem_stabilizer_mk]
      constructor
      · intro hh
        exact ⟨_, hh, by group⟩
      · rintro ⟨c, hc, rfl⟩
        have e' : g⁻¹ * (g * c * g⁻¹) * g = c := by group
        rwa [e']
    rw [e]
    exact hKc.image (by fun_prop)
  isOpen_radical x := QuotientGroup.induction_on x fun g ↦ by
    show IsOpen (cosetRadical K K₁ (g : G ⧸ K) : Set G)
    have e : (cosetRadical K K₁ (g : G ⧸ K) : Set G) = (fun h ↦ g⁻¹ * h * g) ⁻¹' K₁ :=
      Set.ext fun h ↦ mem_cosetRadical_mk hN g h
    rw [e]
    exact hK₁o.preimage (by fun_prop)

end Parahoric

section Models

open Classical in
/-- The permutation bundle `ℚ[SL₂(𝔽₃)/B]` over the flag variety `SL₂(𝔽₃)/B = ℙ¹(𝔽₃)` (four
points); its Hecke algebra is the Iwahori–Hecke algebra `H(SL₂(𝔽₃), B, 1)`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.1, p. 3.
Catalogue: rt-def-hecke-algebra-3. -/
def sl2F3Bundle : DiscreteEquivariantBundle ℚ (SpecialLinearGroup (Fin 2) (ZMod 3))
    (fun _ : SpecialLinearGroup (Fin 2) (ZMod 3) ⧸ borel (ZMod 3) ↦ ℚ) :=
  permBundle ℚ _ _

open Classical in
/-- Lusztig's datum for `G^F = SL₂(𝔽₃)`: `𝒫^F = SL₂(𝔽₃)/B` (the Borel subgroups), `E = ℚ`
trivial, `U_{gB} = gUg⁻¹` the unipotent radical of the Borel `gBg⁻¹`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.3, p. 4.
Catalogue: rt-con-element-w-h-f-fixed-w. -/
def sl2F3ParabolicDatum : ParabolicHeckeDatum ℚ (SpecialLinearGroup (Fin 2) (ZMod 3))
    (fun _ : SpecialLinearGroup (Fin 2) (ZMod 3) ⧸ borel (ZMod 3) ↦ ℚ) :=
  cosetDatum (k := ℚ) (K := borel (ZMod 3)) (K₁ := unipotent (ZMod 3)) (unipotent_le_borel _)
    (borel_conj_mem_unipotent _)

open Classical in
/-- The finite datum of `H(SL₂(𝔽₃), B, 1)`: `SL₂(𝔽₃)` is finite (order 24).
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.3, p. 4.
Catalogue: rt-con-element-w-h-f-fixed-w. -/
def sl2F3FiniteDatum : FiniteHeckeDatum ℚ (SpecialLinearGroup (Fin 2) (ZMod 3))
    (fun _ : SpecialLinearGroup (Fin 2) (ZMod 3) ⧸ borel (ZMod 3) ↦ ℚ) where
  toParabolicHeckeDatum := sl2F3ParabolicDatum
  finite := inferInstance

open Classical in
/-- The parahoric datum for `G^F = SL₂(ℚ₃)`: `𝒫^F = SL₂(ℚ₃)/SL₂(ℤ₃)` (the conjugates of the
maximal parahoric `SL₂(ℤ₃)`, self-normalising), `E = ℚ` trivial, radical the principal congruence
subgroup (the pro-unipotent radical, quotient `SL₂(𝔽₃)`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.6, p. 6.
Catalogue: rt-con-extension-realization-27-1-27-13-setup-0-6. Not the labelled model: the
trivial `SL₂(𝔽₃)`-module is unipotent but not cuspidal (the labelled one is `sl2Q3IwahoriDatum`). -/
def sl2Q3ParahoricDatum : OpenCompactHeckeDatum ℚ (SpecialLinearGroup (Fin 2) ℚ_[3])
    (fun _ : SpecialLinearGroup (Fin 2) ℚ_[3] ⧸ integralSL 3 ↦ ℚ) :=
  cosetParahoric (k := ℚ) (K := integralSL 3) (K₁ := congruenceSL 3)
    (congruenceSL_le_integralSL 3)
    (integralSL_conj_mem_congruenceSL 3) (isOpen_integralSL 3) (isCompact_integralSL 3)
    (isOpen_congruenceSL 3)

open Classical in
/-- The parahoric datum of the affine Iwahori–Hecke algebra of `SL₂(ℚ₃)`: `𝒫^F = SL₂(ℚ₃)/I` (the
Iwahori subgroups, `I` self-normalising), `E = ℚ` trivial (unipotent cuspidal for `Ī = T(𝔽₃)`),
radical `U_{gI} = gI⁺g⁻¹` the pro-unipotent radical; `H(G^F, 𝒫^F, E)` is the Iwahori–Hecke
algebra of the affine Weyl group `W̃(A₁)` with equal parameters `q = 3`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.6, p. 6.
Catalogue: rt-con-extension-realization-27-1-27-13-setup-0-6. -/
def sl2Q3IwahoriDatum : OpenCompactHeckeDatum ℚ (SpecialLinearGroup (Fin 2) ℚ_[3])
    (fun _ : SpecialLinearGroup (Fin 2) ℚ_[3] ⧸ iwahoriSL 3 ↦ ℚ) :=
  cosetParahoric (k := ℚ) (K := iwahoriSL 3) (K₁ := iwahoriRadical 3)
    (iwahoriRadical_le_iwahoriSL 3) (iwahoriSL_conj_mem_iwahoriRadical 3) (isOpen_iwahoriSL 3)
    (isCompact_iwahoriSL 3) (isOpen_iwahoriRadical 3)

end Models

end RT.Witnesses.RepresentationTheory.Hecke.Parameters

namespace ParabolicHeckeDatum

open DiscreteEquivariantBundle RT.Witnesses.RepresentationTheory.Hecke.Parameters

/-- Inhabitant with a stabiliser acting non-trivially on the fibre: on the sign datum of `ℤˣ` over
the point (stabiliser `ℤˣ`, acting on `E` by `ε`), `α(g₁, g₂) = ε(g₁g₂)` on the one orbit is tied.
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-16. -/
theorem isOrbitDatum_signDatum :
    signDatum.IsOrbitDatum () Set.univ (fun g₁ g₂ ↦ (((g₁ * g₂ : ℤˣ) : ℤ) : ℚ) • 1) where
  isOrbit := ⟨((), ()), (Set.eq_univ_of_forall fun _ ↦
    MulAction.mem_orbit_iff.mpr ⟨1, Subsingleton.elim _ _⟩).symm⟩
  mul_left h g₁ g₂ := by
    simp only [mul_mul_mul_comm h g₁ h g₂, Int.units_mul_self, one_mul]
  mul_stabilizer g₁ g₂ p₁ _ p₂ _ := by
    refine LinearMap.ext_ring ?_
    simp only [signDatum, signBundle, signRep, LinearMap.comp_apply, DFinsupp.lsingle_apply,
      DFinsupp.lapply_apply, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply,
      Module.End.one_apply, DFinsupp.smul_apply, DFinsupp.single_eq_same, smul_eq_mul, mul_one,
      Int.units_inv_eq_self, Units.val_mul, Int.cast_mul]
    rcases Int.units_eq_one_or p₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or p₂ with rfl | rfl <;>
      simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, mul_one, mul_neg,
        neg_mul, one_mul, neg_neg]

/-- Non-instance: on the sign datum `α = 1` is `Γ`-invariant but not compatible with the
stabiliser: `α(−1, 1) = 1 ≠ −1 = ε(−1)⁻¹ α(1, 1)`. So `mul_stabilizer` is not vacuous there.
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-17. -/
theorem not_isOrbitDatum_signDatum_one :
    ¬ signDatum.IsOrbitDatum () Set.univ (fun _ _ ↦ 1) := fun h ↦ by
  have e := LinearMap.congr_fun (h.mul_stabilizer 1 1 (-1) (Subsingleton.elim _ _) 1
    (Subsingleton.elim _ _)) 1
  simp [signDatum, signBundle, signRep] at e
  norm_num at e

/-- The Weyl element `s = [[0, −1], [1, 0]]` of `SL₂(𝔽₃)`.
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-helper. -/
def weylSL2F3 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) :=
  ⟨!![0, -1; 1, 0], by rw [Matrix.det_fin_two_of]; decide⟩

/-- The base point `B` of `SL₂(𝔽₃)/B`.
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-helper. -/
def baseSL2F3 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) ⧸ borel (ZMod 3) :=
  QuotientGroup.mk 1

/-- The stabiliser of the base point `B` of `SL₂(𝔽₃)/B` is not trivial: it holds
`[[1, 1], [0, 1]] ≠ 1`.
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-18. -/
theorem exists_ne_one_mem_stabilizer_sl2F3 :
    ∃ u ∈ MulAction.stabilizer (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) baseSL2F3, u ≠ 1 := by
  refine ⟨⟨!![1, 1; 0, 1], by rw [Matrix.det_fin_two_of]; decide⟩, ?_, ?_⟩
  · refine (mem_stabilizer_mk (K := borel (ZMod 3)) 1 _).mpr ?_
    simp only [inv_one, mul_one]
    show (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 3)) 1 0 = 0
    rfl
  · intro h
    have h' := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) ↦ g.1 0 1) h
    exact absurd h' (by decide)

open Classical in
/-- Inhabitant in the source's own datum, with a non-trivial stabiliser: on Lusztig's datum for
`SL₂(𝔽₃)` (`𝒫^F = SL₂(𝔽₃)/B`, `E = ℚ` trivial, radicals `gUg⁻¹`), the orbit of `(B, sB)` with
`α = 1` is tied; `mul_stabilizer` runs over the stabiliser `B`, which is not trivial. Not claimed:
that the orbit is `O_s` and `α = ι(α_{g₁,g₂})` of §27.1 (there is no `w` or `ι` here); uncited.
Catalogue: rt-con-element-w-h-f-fixed-w-sanity-19. -/
theorem isOrbitDatum_sl2F3ParabolicDatum :
    sl2F3ParabolicDatum.IsOrbitDatum baseSL2F3
      (MulAction.orbit (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))
        (baseSL2F3, weylSL2F3 • baseSL2F3)) (fun _ _ ↦ 1) where
  isOrbit := ⟨_, rfl⟩
  mul_left _ _ _ := rfl
  mul_stabilizer g₁ g₂ p₁ hp₁ p₂ hp₂ := by
    have h₁ : p₁⁻¹ • baseSL2F3 = baseSL2F3 := by
      rw [inv_smul_eq_iff, MulAction.mem_stabilizer_iff.mp hp₁]
    have h₂ : p₂ • baseSL2F3 = baseSL2F3 := MulAction.mem_stabilizer_iff.mp hp₂
    refine LinearMap.ext fun v ↦ ?_
    change v = (permRep ℚ _ _ p₁⁻¹ (DFinsupp.single baseSL2F3
      ((permRep ℚ _ _ p₂ (DFinsupp.single baseSL2F3 v)) baseSL2F3))) baseSL2F3
    rw [permRep_single, permRep_single, h₂, h₁, DFinsupp.single_eq_same, DFinsupp.single_eq_same]

end ParabolicHeckeDatum
