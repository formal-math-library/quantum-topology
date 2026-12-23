import Canon.RepresentationTheory.Smooth.Contragredient
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.RepresentationTheory.Tannaka

open MeasureTheory TensorProduct Multiplicative Representation
open scoped ENNReal

universe u v

namespace ContragredientSanity

/-- Every subset of `ℤ` (written multiplicatively) is measurable. -/
instance : MeasurableSpace (Multiplicative ℤ) := ⊤

/-- A representation on a simple module is irreducible. -/
theorem isIrreducible_of_isSimpleModule {k G W : Type*} [Field k] [Monoid G] [AddCommGroup W]
    [Module k W] [IsSimpleModule k W] (σ : Representation k G W) :
    Representation.IsIrreducible σ where
  exists_pair_ne := by
    have := IsSimpleModule.nontrivial k W
    obtain ⟨x, hx⟩ := exists_ne (0 : W)
    refine ⟨⊥, ⊤, fun h => hx ?_⟩
    have hx' : x ∈ (⊤ : Subrepresentation σ).toSubmodule := Submodule.mem_top
    rw [← h] at hx'
    exact (Submodule.mem_bot k).1 hx'
  eq_bot_or_eq_top W' := (IsSimpleOrder.eq_bot_or_eq_top W'.toSubmodule).imp
    (fun h => Subrepresentation.ext h) (fun h => Subrepresentation.ext h)

/-- A representation on the zero space is not irreducible. -/
theorem not_isIrreducible_of_subsingleton {k G W : Type*} [Field k] [Monoid G] [AddCommGroup W]
    [Module k W] [Subsingleton W] (σ : Representation k G W) :
    ¬ Representation.IsIrreducible σ := fun h => by
  have : IsSimpleOrder (Subrepresentation σ) := h
  obtain ⟨a, b, hab⟩ := exists_pair_ne (Subrepresentation σ)
  refine hab (Subrepresentation.ext (Submodule.ext fun x => ?_))
  rw [Subsingleton.elim x 0]
  exact iff_of_true a.toSubmodule.zero_mem b.toSubmodule.zero_mem

/-- The character `χ₂(n) = 2ⁿ` of `ℤ`. -/
noncomputable def chiTwo : Multiplicative ℤ →* ℂˣ :=
  zpowersHom ℂˣ (Units.mk0 2 two_ne_zero)

/-- `ρ₂ = 1 ⊗ χ₂`: `n ∈ ℤ` acts on `ℂ` by `2ⁿ`. -/
noncomputable def rhoTwo : Representation ℂ (Multiplicative ℤ) ℂ :=
  (trivial ℂ _ ℂ).twist chiTwo

/-- The delta function `δ₀` at the identity, in `C_c^∞(ℤ, ℂ)`. -/
noncomputable def deltaOne : smoothCompactSupportVec ℂ (Multiplicative ℤ) ℂ :=
  ⟨Pi.single 1 1, IsLocallyConstant.of_discrete _,
    HasCompactSupport.intro (isCompact_singleton (x := (1 : Multiplicative ℤ))) fun x hx => by
      simp_all⟩

/-- The identity `ℂ → ℂ`, a smooth linear form for the trivial representation (fixed by `G`). -/
def idTrivial (G : Type*) [Group G] [TopologicalSpace G] : (trivial ℂ G ℂ).smoothDual :=
  ⟨LinearMap.id, ⊤, isOpen_univ, fun k _ => by
    ext
    simp [Representation.dual_apply, Module.Dual.transpose_apply]⟩

/-- The identity `ℂ → ℂ`, a smooth linear form for `ρ₂` (fixed by the open subgroup `{0}`). -/
noncomputable def idTwo : rhoTwo.smoothDual :=
  ⟨LinearMap.id, ⊥, isOpen_discrete _, fun k hk => by
    rw [Subgroup.mem_bot.1 hk, map_one, Module.End.one_apply]⟩

/-- `ℤ` written multiplicatively, with the indiscrete topology. -/
def IndiscreteInt : Type := Multiplicative ℤ

instance : Group IndiscreteInt := inferInstanceAs (Group (Multiplicative ℤ))

instance : DecidableEq IndiscreteInt := inferInstanceAs (DecidableEq (Multiplicative ℤ))

instance : TopologicalSpace IndiscreteInt := ⊤

/-- `δ₀` as an element of `C_u^∞(ℤ, ℂ)` (bi-invariant under the compact open subgroup `{0}`). -/
noncomputable def deltaOneU : uniformSmoothVec ℂ (Multiplicative ℤ) :=
  ⟨Pi.single 1 1, Submodule.mem_iSup_of_mem
    ⟨⊥, by rw [Subgroup.coe_bot]; exact isCompact_singleton, isOpen_discrete _⟩
    fun k₁ h₁ k₂ h₂ g => by rw [Subgroup.mem_bot.1 h₁, Subgroup.mem_bot.1 h₂, one_mul, mul_one]⟩

/-- `rotI`: `n ∈ ℤ` acts on `ℂ`, viewed as a 2-dimensional `ℝ`-space, by multiplication by `iⁿ`. -/
noncomputable def rotI : Representation ℝ (Multiplicative ℤ) ℂ :=
  (Algebra.lmul ℝ ℂ).toMonoidHom.comp
    ((Units.coeHom ℂ).comp (zpowersHom ℂˣ (Units.mk0 Complex.I Complex.I_ne_zero)))

/-- `x ⊗ y ↦ x y`, a `ℂ`-linear map `ℂ ⊗_ℝ ℂ → ℂ` (`ℂ` acting on the left factor). -/
noncomputable def mulTensor : ℂ ⊗[ℝ] ℂ →ₗ[ℂ] ℂ :=
  TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton ℂ (ℂ →ₗ[ℝ] ℂ) LinearMap.id)

/-- `x ⊗ y ↦ x ȳ`, a `ℂ`-linear map `ℂ ⊗_ℝ ℂ → ℂ` (`ℂ` acting on the left factor). -/
noncomputable def mulConjTensor : ℂ ⊗[ℝ] ℂ →ₗ[ℂ] ℂ :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton ℂ (ℂ →ₗ[ℝ] ℂ) Complex.conjAe.toLinearMap)

/-- The sign representation of `ℤˣ = {±1}` on `ℂ`: `u` acts by `u`. -/
noncomputable def signRep : Representation ℂ ℤˣ ℂ :=
  (Algebra.lmul ℂ ℂ).toMonoidHom.comp ((Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ))

/-- The measure formula `Σ_w (μ{k ∈ K : π(k) v = w} / μ(K)) · w` for `P^K v` over `ℂ`, with
real-valued measures cast to `ℂ`. -/
noncomputable def measureAverage {G V : Type*} [Group G] [MeasurableSpace G] [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ G V) (μ : Measure G) (K : Subgroup G) (v : V) : V :=
  ∑ᶠ w : V, ((μ.real {k | k ∈ K ∧ ρ k v = w} / μ.real (K : Set G) : ℝ) : ℂ) • w

theorem rotI_apply (g : Multiplicative ℤ) (z : ℂ) :
    rotI g z = ((zpowersHom ℂˣ (Units.mk0 Complex.I Complex.I_ne_zero) g : ℂˣ) : ℂ) * z :=
  rfl

theorem mulTensor_tmul (x y : ℂ) : mulTensor (x ⊗ₜ y) = x * y := by
  simp [mulTensor]

theorem mulConjTensor_tmul (x y : ℂ) : mulConjTensor (x ⊗ₜ y) = x * (starRingEnd ℂ) y := by
  simp [mulConjTensor]

theorem signRep_apply (u : ℤˣ) (z : ℂ) : signRep u z = ((u : ℤ) : ℂ) * z :=
  rfl

/-- Every subset of `ℤˣ` is measurable (`ℤˣ` carries the σ-algebra pulled back from `ℤ`). -/
theorem measurableSet_units_int (s : Set ℤˣ) : MeasurableSet s :=
  ⟨Units.val '' s, MeasurableSet.of_discrete, Set.preimage_image_eq _ Units.val_injective⟩

/-- The orbit of `1` under `ℤˣ` acting on `ℂ` by `u ↦ u` is `{1, -1}`. -/
theorem range_units_int_cast : (fun u : ℤˣ => ((u : ℤ) : ℂ) * 1) '' Set.univ = {1, -1} := by
  ext z
  simp only [Set.image_univ, Set.mem_range, mul_one, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, rfl⟩
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    exacts [⟨1, by simp⟩, ⟨-1, by simp⟩]

/-- In `1 ⊗ χ₂`, the generator `1 ∈ ℤ` acts on `1 ∈ ℂ` by `χ₂(1) = 2`. -/
theorem twist_trivial_chiTwo :
    (trivial ℂ (Multiplicative ℤ) ℂ).twist chiTwo (ofAdd 1) 1 = 2 := by
  simp [chiTwo]

/-- `ρ₂(1) 1 = 2` (the computation above, in the name `rhoTwo`). -/
theorem rhoTwo_ofAdd_one : rhoTwo (ofAdd 1) 1 = 2 :=
  twist_trivial_chiTwo

/-- Degenerate case: twisting by the trivial character changes nothing. -/
theorem twist_one {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (ρ : Representation F G V) : ρ.twist 1 = ρ :=
  MonoidHom.ext fun g => LinearMap.ext fun v => by simp

/-- `R_g δ₀ = δ_{-g}`; for `g = 1`, `(R_1 δ₀)(-1) = δ₀(-1 + 1) = 1`. -/
theorem smoothRightRegular_deltaOne :
    (smoothRightRegular ℂ (Multiplicative ℤ) (ofAdd 1) deltaOne).1 (ofAdd (-1)) = 1 := by
  show (Pi.single 1 1 : Multiplicative ℤ → ℂ) (ofAdd (-1) * ofAdd 1) = 1
  rw [← ofAdd_add, neg_add_cancel, ofAdd_zero, Pi.single_eq_same]

/-- Agreement with Mathlib's `rightRegular` on `G → ℂ`, at `δ₀` and `g = 1`. -/
theorem smoothRightRegular_deltaOne_eq :
    (smoothRightRegular ℂ (Multiplicative ℤ) (ofAdd 1) deltaOne).1 =
      TannakaDuality.FiniteGroup.rightRegular (ofAdd 1) (Pi.single 1 1) :=
  rfl

/-- `L_g δ₀ = δ_g`; for `g = 1`, `(L_1 δ₀)(1) = δ₀(-1 + 1) = 1`. -/
theorem smoothLeftRegular_deltaOne :
    (smoothLeftRegular ℂ (Multiplicative ℤ) (ofAdd 1) deltaOne).1 (ofAdd 1) = 1 := by
  show (Pi.single 1 1 : Multiplicative ℤ → ℂ) ((ofAdd 1)⁻¹ * ofAdd 1) = 1
  rw [inv_mul_cancel, Pi.single_eq_same]

/-- Agreement with Mathlib's `leftRegular` on `G → ℂ`, at `δ₀` and `g = 1`. -/
theorem smoothLeftRegular_deltaOne_eq :
    (smoothLeftRegular ℂ (Multiplicative ℤ) (ofAdd 1) deltaOne).1 =
      TannakaDuality.FiniteGroup.leftRegular (ofAdd 1) (Pi.single 1 1) :=
  rfl

/-- `(R_g f)(x) = f(xg)` on `C_c^∞(G, F)`, with `F` and `G` in independent universes (here
`G : Type 1` and `F : Type` are allowed). -/
theorem smoothRightRegular_apply {F : Type u} {G : Type v} [CommRing F] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (g x : G) (f : smoothCompactSupportVec F G F) :
    (smoothRightRegular F G g f).1 x = f.1 (x * g) :=
  rfl

/-- `(L_g f)(x) = f(g⁻¹x)` on `C_c^∞(G, F)`, with `F` and `G` in independent universes. -/
theorem smoothLeftRegular_apply {F : Type u} {G : Type v} [CommRing F] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (g x : G) (f : smoothCompactSupportVec F G F) :
    (smoothLeftRegular F G g f).1 x = f.1 (g⁻¹ * x) :=
  rfl

/-- On `C_u^∞(ℤ, ℂ)`, `(R_1 δ₀)(-1) = δ₀(-1 + 1) = 1`. -/
theorem uniformRightRegular_deltaOne :
    (uniformRightRegular ℂ (Multiplicative ℤ) (ofAdd 1) deltaOneU).1 (ofAdd (-1)) = 1 := by
  show (Pi.single 1 1 : Multiplicative ℤ → ℂ) (ofAdd (-1) * ofAdd 1) = 1
  rw [← ofAdd_add, neg_add_cancel, ofAdd_zero, Pi.single_eq_same]

/-- On `C_u^∞(ℤ, ℂ)`, `(L_1 δ₀)(1) = δ₀(-1 + 1) = 1`. -/
theorem uniformLeftRegular_deltaOne :
    (uniformLeftRegular ℂ (Multiplicative ℤ) (ofAdd 1) deltaOneU).1 (ofAdd 1) = 1 := by
  show (Pi.single 1 1 : Multiplicative ℤ → ℂ) ((ofAdd 1)⁻¹ * ofAdd 1) = 1
  rw [inv_mul_cancel, Pi.single_eq_same]

/-- `C_c^∞ ⊆ C_u^∞` on the discrete group `ℤ`: every function is bi-invariant under `{0}`. -/
theorem smoothCompactSupportVec_le_uniformSmoothVec :
    smoothCompactSupportVec ℂ (Multiplicative ℤ) ℂ ≤ uniformSmoothVec ℂ (Multiplicative ℤ) :=
  fun f _ => Submodule.mem_iSup_of_mem
    ⟨⊥, by rw [Subgroup.coe_bot]; exact isCompact_singleton, isOpen_discrete _⟩
    fun k₁ h₁ k₂ h₂ g => by rw [Subgroup.mem_bot.1 h₁, Subgroup.mem_bot.1 h₂, one_mul, mul_one]

/-- For the indiscrete topology on `ℤ` the only open subgroup is `ℤ` (compact), so
`C_u^∞(ℤ, ℂ)` is the constant functions and `δ₀ ∉ C_u^∞(ℤ, ℂ)`. -/
theorem pi_single_notMem_uniformSmoothVec_indiscrete :
    (Pi.single 1 1 : IndiscreteInt → ℂ) ∉ uniformSmoothVec ℂ IndiscreteInt := by
  intro hf
  have hconst : ∀ x y, (Pi.single 1 1 : IndiscreteInt → ℂ) x =
      (Pi.single 1 1 : IndiscreteInt → ℂ) y := by
    refine Submodule.iSup_induction _ (motive := fun f : IndiscreteInt → ℂ => ∀ x y, f x = f y)
      hf (fun K f hf x y => ?_) (fun _ _ => rfl) fun f g hf hg x y => by
        rw [Pi.add_apply, Pi.add_apply, hf x y, hg x y]
    have hK : ∀ k, k ∈ K.1 := by
      rcases (TopologicalSpace.isOpen_top_iff _).1 K.2.2 with h | h
      · exact absurd (h ▸ K.1.one_mem : (1 : IndiscreteInt) ∈ (∅ : Set IndiscreteInt)) id
      · exact fun k => (Set.ext_iff.1 h k).2 trivial
    have := hf (x * y⁻¹) (hK _) 1 (hK _) y
    rwa [inv_mul_cancel_right, mul_one] at this
  have h := hconst 1 (show IndiscreteInt from ofAdd 1)
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide)] at h
  exact one_ne_zero h

/-- Mathlib's `IsIrreducible`: the one-dimensional trivial representation is irreducible. -/
theorem isIrreducible_trivial_self (F G : Type*) [Field F] [Monoid G] :
    Representation.IsIrreducible (trivial F G F) :=
  isIrreducible_of_isSimpleModule _

/-- Mathlib's `IsIrreducible`: the representation on the zero space is not irreducible. -/
theorem not_isIrreducible_trivial_punit (F G : Type*) [Field F] [Monoid G] :
    ¬ Representation.IsIrreducible (trivial F G PUnit.{1}) :=
  not_isIrreducible_of_subsingleton _

/-- The one-dimensional trivial representation is absolutely irreducible (`E ⊗_F F ≅ E`). -/
theorem isAbsolutelyIrreducible_trivial_self (F : Type u) (G : Type*) [Field F] [Group G] :
    (trivial F G F).IsAbsolutelyIrreducible := by
  intro E _ _
  have : IsSimpleModule E (E ⊗[F] F) :=
    IsSimpleModule.congr (TensorProduct.AlgebraTensorModule.rid F E E)
  exact isIrreducible_of_isSimpleModule _

/-- Degenerate case: the representation on the zero space is not absolutely irreducible. -/
theorem not_isAbsolutelyIrreducible_trivial_punit (F : Type u) (G : Type*) [Field F] [Group G] :
    ¬ (trivial F G PUnit.{1}).IsAbsolutelyIrreducible := fun h => by
  have : Subsingleton (F ⊗[F] PUnit.{1}) := (TensorProduct.lid F PUnit.{1}).toEquiv.subsingleton
  exact not_isIrreducible_of_subsingleton _ (h F)

/-- `rotI` (`1 ∈ ℤ` acting on the `ℝ`-space `ℂ` by `i`) is irreducible over `ℝ` (a nonzero stable
subspace contains `v` and `iv`, which span `ℂ`) but not absolutely irreducible: in `ℂ ⊗_ℝ ℂ` the
kernel of `x ⊗ y ↦ xy`, the line through `1 ⊗ 1 + i ⊗ i`, is a proper nonzero subrepresentation. -/
theorem isIrreducible_and_not_isAbsolutelyIrreducible_rotI :
    Representation.IsIrreducible rotI ∧ ¬ rotI.IsAbsolutelyIrreducible := by
  refine ⟨{ exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun W => ?_ }, fun h => ?_⟩
  · have h1 : (1 : ℂ) ∈ (⊤ : Subrepresentation rotI).toSubmodule := Submodule.mem_top
    rw [← h] at h1
    exact one_ne_zero ((Submodule.mem_bot ℝ).1 h1)
  · by_cases hW : W.toSubmodule = ⊥
    · exact Or.inl (Subrepresentation.ext hW)
    right
    obtain ⟨v, hv, hv0⟩ := W.toSubmodule.ne_bot_iff.1 hW
    refine Subrepresentation.ext (eq_top_iff.2 fun z _ => ?_)
    have hIv : Complex.I * v ∈ W.toSubmodule := by
      have := W.apply_mem_toSubmodule (ofAdd 1) hv
      simpa [rotI_apply] using this
    have hz : z = (z / v).re • v + (z / v).im • (Complex.I * v) := by
      rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im,
        div_mul_cancel₀ _ hv0]
    rw [hz]
    exact add_mem (W.toSubmodule.smul_mem _ hv) (W.toSubmodule.smul_mem _ hIv)
  · have hσ := h ℂ
    set σ := (Module.End.baseChangeHom ℝ ℂ ℂ : Module.End ℝ ℂ →* Module.End ℂ (ℂ ⊗[ℝ] ℂ)).comp
      rotI
    have heq : ∀ g, mulTensor ∘ₗ σ g =
        ((zpowersHom ℂˣ (Units.mk0 Complex.I Complex.I_ne_zero) g : ℂˣ) : ℂ) • mulTensor := by
      intro g
      refine TensorProduct.AlgebraTensorModule.ext fun x y => ?_
      show mulTensor ((rotI g).baseChange ℂ (x ⊗ₜ y)) = _
      rw [LinearMap.baseChange_tmul, LinearMap.smul_apply, mulTensor_tmul, mulTensor_tmul,
        rotI_apply, smul_eq_mul]
      ring
    let W : Subrepresentation σ :=
      { toSubmodule := LinearMap.ker mulTensor
        apply_mem_toSubmodule := fun g t ht => by
          rw [LinearMap.mem_ker] at ht ⊢
          rw [← LinearMap.comp_apply, heq, LinearMap.smul_apply, ht, smul_zero] }
    rcases hσ.eq_bot_or_eq_top W with hW | hW
    · have hv : (1 ⊗ₜ 1 + Complex.I ⊗ₜ Complex.I : ℂ ⊗[ℝ] ℂ) ∈ W.toSubmodule := by
        simp [W, mulTensor_tmul]
      rw [hW] at hv
      have h0 := congrArg mulConjTensor ((Submodule.mem_bot ℂ).1 hv)
      simp [mulConjTensor_tmul] at h0
    · have hv : (1 ⊗ₜ 1 : ℂ ⊗[ℝ] ℂ) ∈ W.toSubmodule := by rw [hW]; exact Submodule.mem_top
      simp [W, mulTensor_tmul] at hv

/-- The trivial representation on `ℂ` is unitary: `⟨v, w⟩ = v̄ w` is invariant and anisotropic. -/
theorem isUnitary_trivial_complex (G : Type*) [Group G] :
    (trivial ℂ G ℂ).IsUnitary (starRingEnd ℂ) :=
  ⟨innerₛₗ ℂ, ⟨fun x y => by simp only [innerₛₗ_apply_apply]; exact inner_conj_symm _ _⟩,
    fun v hv => inner_self_eq_zero.1 (by simpa only [innerₛₗ_apply_apply] using hv),
    fun g v w => by simp only [trivial_apply]⟩

/-- `ρ₂` (`n` acting by `2ⁿ`) is not unitary for any `ε`: an invariant form has `B(1,1) = 4 B(1,1)`,
so `B(1,1) = 0`. -/
theorem not_isUnitary_rhoTwo (ε : ℂ →+* ℂ) : ¬ rhoTwo.IsUnitary ε := by
  rintro ⟨B, -, hB, hinv⟩
  have h := hinv (ofAdd 1) 1 1
  rw [rhoTwo_ofAdd_one] at h
  have h2 : B 2 2 = 4 * B 1 1 := by
    have e : (2 : ℂ) = (2 : ℂ) • (1 : ℂ) := by norm_num
    rw [e, B.map_smulₛₗ 2 1, LinearMap.smul_apply, map_smul (B 1) (2 : ℂ) (1 : ℂ), map_ofNat,
      smul_eq_mul, smul_eq_mul]
    ring
  exact one_ne_zero (hB 1 (by linear_combination (1 / 3 : ℂ) * (h2.symm.trans h)))

/-- Degenerate case (module docstring): `V = 0` is unitary, with the zero form. -/
theorem isUnitary_trivial_punit (G : Type*) [Group G] :
    (trivial ℂ G PUnit.{1}).IsUnitary (starRingEnd ℂ) :=
  ⟨0, ⟨fun _ _ => by simp⟩, fun v _ => Subsingleton.elim v 0, fun _ _ _ => rfl⟩

/-- `P^{0} 1 = 1` for `ρ₂` (the orbit of `1` under `K = {0}` is `{1}`); dropping
`k ∈ K` gives the infinite orbit `{2ⁿ}` and the value `0`. -/
theorem averagingProjection_rhoTwo_bot : rhoTwo.averagingProjection ⊥ 1 = 1 := by
  have hS : (fun k => rhoTwo k 1) '' ((⊥ : Subgroup (Multiplicative ℤ)) : Set _) = {1} := by
    rw [Subgroup.coe_bot, Set.image_singleton]
    simp
  rw [averagingProjection, hS, finsum_mem_singleton, Set.ncard_singleton, Nat.cast_one, inv_one,
    one_smul]

/-- For the trivial representation, `P^K v = v` for every subgroup `K`: the average of a
`K`-fixed vector is itself. -/
theorem averagingProjection_trivial {F G V : Type*} [Field F] [CharZero F] [Group G]
    [AddCommGroup V] [Module F V] (K : Subgroup G) (v : V) :
    (trivial F G V).averagingProjection K v = v := by
  have hS : (fun k => trivial F G V k v) '' (K : Set G) = {v} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, K.one_mem, rfl⟩, fun _ ⟨_, _, h⟩ => h.symm⟩
  rw [averagingProjection, hS, finsum_mem_singleton, Set.ncard_singleton, Nat.cast_one, inv_one,
    one_smul]

/-- Haar test on the finite group `ℤˣ = {±1}` with the sign representation: `P^{±1} 1 = 0` (the
projection onto `V^K = 0`), while `P^{1} 1 = 1`. -/
theorem averagingProjection_signRep :
    signRep.averagingProjection ⊤ 1 = 0 ∧ signRep.averagingProjection ⊥ 1 = 1 := by
  have hS : (fun k => signRep k 1) '' ((⊤ : Subgroup ℤˣ) : Set ℤˣ) = {1, -1} := by
    rw [Subgroup.coe_top, ← range_units_int_cast]
    rfl
  have h1 : (1 : ℂ) ≠ -1 := by norm_num
  refine ⟨?_, ?_⟩
  · rw [averagingProjection, hS, finsum_mem_pair h1, Set.ncard_pair h1, smul_neg, add_neg_cancel]
  · have hS' : (fun k => signRep k 1) '' ((⊥ : Subgroup ℤˣ) : Set ℤˣ) = {1} := by
      rw [Subgroup.coe_bot, Set.image_singleton]
      simp
    rw [averagingProjection, hS', finsum_mem_singleton, Set.ncard_singleton, Nat.cast_one,
      inv_one, one_smul]

/-- Agreement with the measure formula at `K = {1}`: for every complex representation and every
measure with `0 < μ{1} < ∞`, `Σ_w (μ{k ∈ {1} : π(k) v = w} / μ{1}) · w = v = P^{1} v`. -/
theorem averagingProjection_eq_measureAverage_bot {G V : Type*} [Group G] [MeasurableSpace G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (μ : Measure G)
    (h0 : μ {1} ≠ 0) (htop : μ {1} ≠ ∞) (v : V) :
    ρ.averagingProjection ⊥ v = measureAverage ρ μ ⊥ v := by
  have hS : (fun k => ρ k v) '' ((⊥ : Subgroup G) : Set G) = {v} := by
    rw [Subgroup.coe_bot, Set.image_singleton, map_one, Module.End.one_apply]
  rw [averagingProjection, hS, finsum_mem_singleton, Set.ncard_singleton, Nat.cast_one, inv_one,
    one_smul, measureAverage, finsum_eq_single _ v]
  · have hv : {k : G | k ∈ (⊥ : Subgroup G) ∧ ρ k v = v} = {1} := by
      ext k
      simp only [Set.mem_ofPred_eq, Subgroup.mem_bot, Set.mem_singleton_iff]
      exact ⟨And.left, fun h => ⟨h, by rw [h, map_one, Module.End.one_apply]⟩⟩
    have hμ : μ.real {1} ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨h0, htop⟩
    rw [hv, Subgroup.coe_bot, div_self hμ, Complex.ofReal_one, one_smul]
  · intro w hw
    have hw' : {k : G | k ∈ (⊥ : Subgroup G) ∧ ρ k v = w} = ∅ :=
      Set.eq_empty_of_forall_notMem fun k ⟨hk, h⟩ => hw (by
        rw [← h, Subgroup.mem_bot.1 hk, map_one, Module.End.one_apply])
    rw [hw']
    simp

/-- Agreement with the measure formula on the finite group `ℤˣ` with its Haar (counting) measure
and `K = ℤˣ`: `(μ{1}/μ(ℤˣ)) · 1 + (μ{-1}/μ(ℤˣ)) · (-1) = 0 = P^{ℤˣ} 1` for the sign
representation. -/
theorem averagingProjection_signRep_eq_measureAverage :
    signRep.averagingProjection ⊤ 1 = measureAverage signRep Measure.count ⊤ 1 := by
  rw [averagingProjection_signRep.1, measureAverage,
    finsum_eq_sum_of_support_subset _ (s := {1, -1}) ?_]
  · have hfib : ∀ u : ℤˣ, {k : ℤˣ | k ∈ (⊤ : Subgroup ℤˣ) ∧ signRep k 1 = ((u : ℤ) : ℂ)} =
        {u} := by
      intro u
      ext k
      simp only [Set.mem_ofPred_eq, Subgroup.mem_top, true_and, signRep_apply, mul_one,
        Set.mem_singleton_iff, Int.cast_inj, Units.val_inj]
    have hcount : ∀ u : ℤˣ, (Measure.count : Measure ℤˣ).real {u} = 1 := fun u => by
      rw [measureReal_def, Measure.count_singleton' (measurableSet_units_int _)]
      rfl
    have htop : (Measure.count : Measure ℤˣ).real ((⊤ : Subgroup ℤˣ) : Set ℤˣ) = 2 := by
      rw [Subgroup.coe_top, measureReal_def,
        Measure.count_apply_finite' Set.finite_univ (measurableSet_units_int _)]
      simp
    have h1 := hfib 1
    have h2 := hfib (-1)
    push_cast at h1 h2
    rw [Finset.sum_pair (by norm_num), h1, h2, hcount, hcount, htop]
    norm_num
  · intro w hw
    by_contra hmem
    apply hw
    have hne : ∀ u : ℤˣ, ((u : ℤ) : ℂ) ≠ w := fun u h => hmem (by
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp [← h])
    have : {k : ℤˣ | k ∈ (⊤ : Subgroup ℤˣ) ∧ signRep k 1 = w} = ∅ :=
      Set.eq_empty_of_forall_notMem fun k ⟨_, hk⟩ => hne k (by rwa [signRep_apply, mul_one] at hk)
    dsimp only
    rw [this]
    simp

/-- `V(K) = 0` for the trivial representation: every `π(k) v - v` vanishes. -/
theorem averagingKernel_trivial {F G V : Type*} [Field F] [Group G] [AddCommGroup V]
    [Module F V] (K : Subgroup G) : (trivial F G V).averagingKernel K = ⊥ := by
  rw [averagingKernel, Submodule.span_eq_bot]
  rintro _ ⟨k, -, v, rfl⟩
  simp

/-- `V(ℤ)` for `ρ₂` is all of `ℂ`, the span of `1 = ρ₂(1) 1 - 1`. -/
theorem averagingKernel_rhoTwo : rhoTwo.averagingKernel ⊤ = Submodule.span ℂ {(1 : ℂ)} := by
  refine le_antisymm (fun x _ => Submodule.mem_span_singleton.2 ⟨x, by simp⟩)
    (Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.subset_span
      ⟨ofAdd 1, Subgroup.mem_top _, 1, ?_⟩)))
  rw [rhoTwo_ofAdd_one]
  norm_num

/-- `V({0}) = 0` for `ρ₂`: only `k = 0` is allowed, and `ρ₂(0) v - v = 0`. -/
theorem averagingKernel_rhoTwo_bot : rhoTwo.averagingKernel ⊥ = ⊥ := by
  rw [averagingKernel, Submodule.span_eq_bot]
  rintro _ ⟨k, hk, v, rfl⟩
  rw [Subgroup.mem_bot.1 hk, map_one, Module.End.one_apply, sub_self]

/-- Mathlib's `Representation.dual` is `g ↦ ᵗρ(g⁻¹)`: for `ρ₂`,
`(ρ₂^(1) id)(1) = ρ₂(-1) 1 = 1/2`. -/
theorem dual_rhoTwo : Representation.dual rhoTwo (ofAdd 1) LinearMap.id 1 = (2 : ℂ)⁻¹ := by
  simp [Representation.dual_apply, Module.Dual.transpose_apply, rhoTwo, chiTwo]

/-- Mathlib's `Representation.dual` of a trivial representation is trivial. -/
theorem dual_trivial (F G V : Type*) [Field F] [Group G] [AddCommGroup V] [Module F V] :
    (trivial F G V).dual = trivial F G (Module.Dual F V) := by
  ext g f v
  simp [Representation.dual_apply, Module.Dual.transpose_apply]

/-- `{1}^⊥ = 0` in the smooth dual of the trivial representation on `ℂ`. -/
theorem smoothAnnihilator_trivial_one (G : Type*) [Group G] [TopologicalSpace G] :
    (trivial ℂ G ℂ).smoothAnnihilator {1} = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hl =>
    Subtype.ext (LinearMap.ext_ring (hl 1 (Set.mem_singleton 1)))

/-- Degenerate case: `∅^⊥ = V~`. -/
theorem smoothAnnihilator_empty {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ G V) : ρ.smoothAnnihilator ∅ = ⊤ :=
  eq_top_iff.2 fun _ _ x hx => (Set.notMem_empty x hx).elim

/-- Agreement with Mathlib's evaluation `Module.Dual.eval`: `⟨1, id⟩ = id(1) = 1`. -/
theorem smoothPairing_trivial_one (G : Type*) [Group G] [TopologicalSpace G] :
    (trivial ℂ G ℂ).smoothPairing 1 (idTrivial G) = Module.Dual.eval ℂ ℂ 1 LinearMap.id ∧
      (trivial ℂ G ℂ).smoothPairing 1 (idTrivial G) = 1 :=
  ⟨rfl, rfl⟩

/-- For the trivial representation on `ℂ`, a vector pairing to zero with all of `V~` is zero. -/
theorem smoothPairing_trivial_nondegenerate (G : Type*) [Group G] [TopologicalSpace G] (v : ℂ)
    (h : ∀ l, (trivial ℂ G ℂ).smoothPairing v l = 0) : v = 0 := by
  simpa [idTrivial] using h (idTrivial G)

/-- Test (catalogue): the matrix coefficient of the trivial representation at `v = ṽ = 1` is
the constant function `1`. -/
theorem smoothMatrixCoeff_trivial (G : Type*) [Group G] [TopologicalSpace G] :
    (trivial ℂ G ℂ).smoothMatrixCoeff 1 (idTrivial G) = fun _ => 1 := by
  funext g
  simp [smoothMatrixCoeff, idTrivial]

/-- For `ρ₂`, `c_{1, id}(1) = ⟨ρ₂(1) 1, id⟩ = 2` (not `ρ₂(-1) 1 = 1/2`). -/
theorem smoothMatrixCoeff_rhoTwo : rhoTwo.smoothMatrixCoeff 1 idTwo (ofAdd 1) = 2 :=
  rhoTwo_ofAdd_one

end ContragredientSanity
