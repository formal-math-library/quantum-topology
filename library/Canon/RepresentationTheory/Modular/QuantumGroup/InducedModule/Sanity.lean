import Canon.RepresentationTheory.Modular.QuantumGroup.InducedModule
import Mathlib.Algebra.Field.ZMod
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue

noncomputable section

open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits Set

namespace QuantumGroupInducedModuleSanity

open QuantumGroup

section RootComplement

variable {k U X : Type*} [CommRing k] [Ring U] [Algebra k U] [AddCommGroup X]

/-- If `U^+` has weights only in `ℤα` (rank one), then `Q(α) = 0`. -/
theorem rootComplement_eq_bot (U0 : Subalgebra k U) (Uplus : X → Submodule k U) (E F : U)
    (α : X) (h : ∀ ν ∉ AddSubgroup.zmultiples α, Uplus ν = ⊥) :
    rootComplement U0 Uplus E F α = ⊥ := by
  rw [rootComplement, iSup₂_eq_bot.2 h, Submodule.mul_bot]

/-- A vector of `U^+` of weight `ν ∉ ℤα` lies in `Q(α)`. -/
theorem mem_rootComplement (U0 : Subalgebra k U) (Uplus : X → Submodule k U) (E F : U)
    (α ν : X) (hν : ν ∉ AddSubgroup.zmultiples α) {x : U} (hx : x ∈ Uplus ν) :
    x ∈ rootComplement U0 Uplus E F α := by
  have h := Submodule.mul_mem_mul (Submodule.mul_mem_mul (Submodule.mul_mem_mul
    (show (1 : U) ∈ Subalgebra.toSubmodule (Algebra.adjoin k {F}) from Subalgebra.one_mem _)
    (show (1 : U) ∈ Subalgebra.toSubmodule U0 from U0.one_mem))
    (show (1 : U) ∈ Subalgebra.toSubmodule (Algebra.adjoin k {E}) from Subalgebra.one_mem _))
    (le_iSup₂ (f := fun ν (_ : ν ∉ AddSubgroup.zmultiples α) => Uplus ν) ν hν hx)
  simpa [rootComplement] using h

end RootComplement

section Induced

variable {B P R : Type*} [Ring B] [Ring P] [Ring R] (f : B →+* P) (χ : B →+* R)

/-- `1 ⊗ 1` is a weight vector for the character: `f(b) · (1 ⊗ 1) = 1 ⊗ χ(b)`. -/
theorem inducedCharacterModule_weightVector (b : B) :
    f b • (Submodule.Quotient.mk ((1 : P) ⊗ₜ[ℤ] (1 : R)) : InducedCharacterModule f χ) =
      Submodule.Quotient.mk ((1 : P) ⊗ₜ[ℤ] χ b) := by
  rw [← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    Submodule.Quotient.eq]
  refine Submodule.subset_span ⟨(b, 1), ?_⟩
  change f b ⊗ₜ[ℤ] (1 : R) - (1 : P) ⊗ₜ[ℤ] (χ b * 1) = _
  rw [mul_one]

/-- If the character extends to `P` and `R ≠ 0`, then `1 ⊗ 1 ≠ 0` (the induced module does not
collapse). -/
theorem inducedCharacterModule_ne_zero [Nontrivial R] (χ' : P →+* R) (hχ : χ'.comp f = χ) :
    (Submodule.Quotient.mk ((1 : P) ⊗ₜ[ℤ] (1 : R)) : InducedCharacterModule f χ) ≠ 0 := by
  subst hχ
  let φ : P ⊗[ℤ] R →ₗ[ℤ] R := TensorProduct.lift (LinearMap.mk₂ ℤ (fun p a => χ' p * a)
    (fun _ _ _ => by simp [add_mul]) (fun c m n => by simp [mul_assoc])
    (fun _ _ _ => by simp [mul_add])
    (fun c m n => by
      simp only [zsmul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, (Int.cast_commute c (χ' m)).eq]))
  have hφ : ∀ (p : P) (x : P ⊗[ℤ] R), φ (p • x) = χ' p * φ x := by
    intro p x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul q a =>
      rw [TensorProduct.smul_tmul']
      show χ' (p * q) * a = χ' p * (χ' q * a)
      rw [map_mul, mul_assoc]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy, mul_add]
  intro h
  rw [Submodule.Quotient.mk_eq_zero] at h
  generalize hx1 : (1 : P) ⊗ₜ[ℤ] (1 : R) = x at h
  have key : φ x = 0 := by
    clear hx1
    induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨b, a⟩, rfl⟩ := hy
      change φ (f b ⊗ₜ[ℤ] a - (1 : P) ⊗ₜ[ℤ] (χ' (f b) * a)) = 0
      rw [map_sub]
      show χ' (f b) * a - χ' 1 * (χ' (f b) * a) = 0
      rw [map_one, one_mul, sub_self]
    | zero => exact map_zero φ
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
    | smul p y _ hy => rw [hφ, hy, mul_zero]
  rw [← hx1] at key
  have key' : χ' 1 * 1 = 0 := key
  simp at key'

open scoped InducedCharacterModule.RightAction in
/-- With `R` (`= A`) commutative and acting on the right factor (the scoped instance
`InducedCharacterModule.RightAction.instModule`), `1 ⊗ 1` has weight `χ`: `B` acts on it through
`P` as `χ(b)` acts through `R`, `f(b) · (1 ⊗ 1) = χ(b) · (1 ⊗ 1)`. -/
theorem inducedCharacterModule_smul_weightVector {R : Type*} [CommRing R] (χ : B →+* R) (b : B) :
    f b • (Submodule.Quotient.mk ((1 : P) ⊗ₜ[ℤ] (1 : R)) : InducedCharacterModule f χ) =
      χ b • (Submodule.Quotient.mk ((1 : P) ⊗ₜ[ℤ] (1 : R)) : InducedCharacterModule f χ) := by
  rw [inducedCharacterModule_weightVector]
  show _ = Submodule.Quotient.mk ((1 : P) ⊗ₜ[ℤ] (χ b * 1))
  rw [mul_one]

end Induced

section MomentGraph

open MomentGraph

private theorem one_smul_int (lam : ℤ) : ((1 : ℤˣ) • lam) = lam := one_smul _ _

private theorem neg_one_smul_int (lam : ℤ) : ((-1 : ℤˣ) • lam) = -lam := by
  change ((-1 : ℤˣ) : ℤ) • lam = -lam
  simp

/-- For the reflection `x = −1`, `c^λ_x = x(λ) ⊗ 1 = −c^λ_1`. -/
theorem structureAlgebraElement_neg_one (lam : ℤ) :
    structureAlgebraElement ℤˣ ℤ ℚ lam (-1) = -structureAlgebraElement ℤˣ ℤ ℚ lam 1 := by
  simp only [structureAlgebraElement, AddMonoidHom.mk'_apply, one_smul_int, neg_one_smul_int,
    TensorProduct.tmul_neg, map_neg]

/-- The congruence defining `Z_T` in rank one: `c^λ_1 − c^λ_{−1}` is divisible by the root. -/
theorem structureAlgebraElement_congruence (lam : ℤ) :
    structureAlgebraElement ℤˣ ℤ ℚ lam 1 - structureAlgebraElement ℤˣ ℤ ℚ lam (-1) ∈
      Ideal.span {SymmetricAlgebra.ι ℚ (ℚ ⊗[ℤ] ℤ) (1 ⊗ₜ 1)} := by
  have hmem : ∀ n : ℤ, SymmetricAlgebra.ι ℚ (ℚ ⊗[ℤ] ℤ) (1 ⊗ₜ n) ∈
      Ideal.span {SymmetricAlgebra.ι ℚ (ℚ ⊗[ℤ] ℤ) (1 ⊗ₜ 1)} := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [TensorProduct.tmul_add, map_add]
      exact add_mem ih (Ideal.subset_span (Set.mem_singleton _))
    | pred n ih =>
      rw [sub_eq_add_neg, TensorProduct.tmul_add, map_add]
      refine add_mem ih ?_
      rw [TensorProduct.tmul_neg, map_neg]
      exact neg_mem (Ideal.subset_span (Set.mem_singleton _))
  simp only [structureAlgebraElement, AddMonoidHom.mk'_apply, one_smul_int, neg_one_smul_int]
  exact sub_mem (hmem lam) (hmem (-lam))

end MomentGraph

section Upsilon

/-- If all `g_s` have the same image `h`, then `υ = (Σ_s a_s) h`. -/
theorem upsilon_const {H Γ : Type*} [Group H] [Group Γ] (π : H →* Γ) {l : ℕ} (a : Fin l → ℚ)
    (h : H) : ComponentGroup.upsilon π a (fun _ => h) = MonoidAlgebra.single (π h) (∑ s, a s) :=
  (map_sum (MonoidAlgebra.singleAddHom (π h)) a Finset.univ).symm

/-- In `ℚ[ℤ/2]`, `υ` for `a = (1/2, −1/2)`, `g = (1, σ)` has coefficient `−1/2` at `σ`. -/
theorem upsilon_coeff :
    (ComponentGroup.upsilon (MonoidHom.id (Multiplicative (ZMod 2))) ![1 / 2, -1 / 2]
      ![1, Multiplicative.ofAdd 1]).coeff (Multiplicative.ofAdd 1) = -1 / 2 := by
  simp [ComponentGroup.upsilon, Fin.sum_univ_two, MonoidAlgebra.coeff_add,
    MonoidAlgebra.coeff_single]

end Upsilon

section Equiconstituted

variable {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]

/-- Every object is equiconstituted with itself. -/
theorem equiconstituted_refl (M : C) : Equiconstituted M M := by
  have : Unique (Σ _ : Unit, Fin 1) :=
    ⟨⟨⟨(), 0⟩⟩, fun ⟨(), i⟩ => by rw [Fin.fin_one_eq_zero i]; rfl⟩
  exact ⟨Unit, inferInstance, fun _ => M, fun _ => 1, fun _ => 1, fun _ => Nat.one_pos,
    fun _ => Nat.one_pos, ⟨(biproductUniqueIso (fun _ : Σ _ : Unit, Fin 1 => M)).symm⟩,
    ⟨(biproductUniqueIso (fun _ : Σ _ : Unit, Fin 1 => M)).symm⟩⟩

/-- An object equiconstituted with a zero object is zero (multiplicities are positive). -/
theorem equiconstituted_isZero {M₁ M₂ : C} (h : Equiconstituted M₁ M₂) (h₁ : IsZero M₁) :
    IsZero M₂ := by
  obtain ⟨ι, _, N, d₁, d₂, hd₁, -, ⟨e₁⟩, ⟨e₂⟩⟩ := h
  have hB : IsZero (⨁ fun q : Σ i, Fin (d₁ i) => N q.1) := h₁.of_iso e₁.symm
  have hN : ∀ i, IsZero (N i) := fun i => by
    rw [IsZero.iff_id_eq_zero]
    have := biproduct.ι_π_self (fun q : Σ i, Fin (d₁ i) => N q.1) ⟨i, ⟨0, hd₁ i⟩⟩
    rw [hB.eq_of_src (biproduct.π _ _) 0, comp_zero] at this
    exact this.symm
  have := Fintype.ofFinite ι
  refine IsZero.of_iso ?_ e₂
  rw [IsZero.iff_id_eq_zero, ← biproduct.total]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [(hN q.1).eq_of_src (biproduct.ι (fun q : Σ i, Fin (d₂ i) => N q.1) q) 0, comp_zero]

end Equiconstituted

section Alcoves

open AffineHyperplanes

/-- The coroot of `A₁` on `h*_ℝ = ℝ`, as a linear form. -/
def a1Coroot : Unit → Module.Dual ℝ ℝ := fun _ => LinearMap.id

/-- For `A₁`, the open interval `(0, 1)` is an alcove. -/
theorem Ioo_mem_alcoves : Ioo (0 : ℝ) 1 ∈ alcoves a1Coroot := by
  have hS : Ioo (0 : ℝ) 1 ⊆ complement a1Coroot := by
    intro x hx
    simp only [complement, Set.mem_ofPred_eq]
    intro i n hn
    simp only [a1Coroot, LinearMap.id_apply] at hn
    rw [hn] at hx
    have h0 : (0 : ℤ) < n := by exact_mod_cast hx.1
    have h1 : n < 1 := by exact_mod_cast hx.2
    omega
  have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨1 / 2, hS h12, Subset.antisymm (isPreconnected_Ioo.subset_connectedComponentIn h12 hS) ?_⟩
  intro y hy
  have hC := isPreconnected_connectedComponentIn (F := complement a1Coroot) (x := (1 / 2 : ℝ))
  have hm := mem_connectedComponentIn (hS h12)
  have hsub := connectedComponentIn_subset (complement a1Coroot) (1 / 2 : ℝ)
  constructor
  · by_contra hy0
    push Not at hy0
    have h0 := hsub (hC.Icc_subset hy hm ⟨hy0, by norm_num⟩)
    exact h0 () 0 (by simp [a1Coroot])
  · by_contra hy1
    push Not at hy1
    have h1 := hsub (hC.Icc_subset hm hy ⟨by norm_num, hy1⟩)
    exact h1 () 1 (by simp [a1Coroot])

/-- With no roots there is one alcove, the whole space. -/
theorem univ_mem_alcoves_of_isEmpty :
    (Set.univ : Set ℝ) ∈ alcoves (fun e : Empty => (e.elim : Module.Dual ℝ ℝ)) := by
  have hc : complement (fun e : Empty => (e.elim : Module.Dual ℝ ℝ)) = Set.univ := by
    ext x
    simp [complement]
  refine ⟨0, by simp [hc], ?_⟩
  rw [hc, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]

end Alcoves

section Roots

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (P : RootPairing ι ℤ X Y) (ρ : X)

/-- `R_{−ρ} = R`: the weight `−ρ` is fixed by all of `W_p`. -/
theorem stabilizerRoots_neg_rho (p : ℕ) : P.stabilizerRoots ρ p (-ρ) = Set.univ := by
  ext α
  simp [RootPairing.stabilizerRoots]

/-- `R_μ` only depends on `μ` modulo `pX`. -/
theorem stabilizerRoots_add_smul (p : ℕ) (μ lam : X) :
    P.stabilizerRoots ρ p (μ + (p : ℤ) • lam) = P.stabilizerRoots ρ p μ := by
  ext α
  simp only [RootPairing.stabilizerRoots, Set.mem_ofPred_eq]
  rw [show μ + (p : ℤ) • lam + ρ = (μ + ρ) + (p : ℤ) • lam by abel, map_add, map_zsmul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  exact dvd_add_left (dvd_mul_right _ _)

/-- If `p` divides no `⟨μ + ρ, α^∨⟩` (`μ` is `p`-regular), then `R_μ = ∅`. -/
theorem stabilizerRoots_eq_empty (p : ℕ) (μ : X)
    (h : ∀ α, ¬ (p : ℤ) ∣ P.toLinearMap (μ + ρ) (P.coroot α)) :
    P.stabilizerRoots ρ p μ = ∅ :=
  Set.subset_empty_iff.1 fun α hα => h α hα

/-- `s_{α,0}` fixes `−ρ` (dot action). -/
theorem affineDotReflection_neg_rho (α : ι) : P.affineDotReflection ρ α 0 (-ρ) = -ρ := by
  simp [RootPairing.affineDotReflection]

/-- `s_{α,m}` fixes the weights on its wall `⟨λ + ρ, α^∨⟩ = m`. -/
theorem affineDotReflection_of_wall (α : ι) (m : ℤ) (lam : X)
    (h : P.toLinearMap (lam + ρ) (P.coroot α) = m) : P.affineDotReflection ρ α m lam = lam := by
  rw [RootPairing.affineDotReflection, h, sub_self, zero_smul, sub_zero]

/-- `s_{α,m}` is an involution. -/
theorem affineDotReflection_involutive (α : ι) (m : ℤ) (lam : X) :
    P.affineDotReflection ρ α m (P.affineDotReflection ρ α m lam) = lam := by
  have h2 := P.root_coroot_two α
  simp only [RootPairing.affineDotReflection]
  set n := P.toLinearMap (lam + ρ) (P.coroot α)
  have hn : P.toLinearMap (lam - (n - m) • P.root α + ρ) (P.coroot α) = n - (n - m) * 2 := by
    rw [show lam - (n - m) • P.root α + ρ = (lam + ρ) - (n - m) • P.root α by abel, map_sub,
      map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, h2, smul_eq_mul]
  rw [hn]
  module

/-- The affine generator `s_{α,p}` (`α` highest short) is a wall reflection. -/
theorem affine_mem_wallReflections (p : ℕ) (S H : Set ι) {α : ι} (hα : α ∈ H) :
    P.affineDotReflection ρ α p ∈ P.wallReflections ρ p S H :=
  Or.inr ⟨α, hα, rfl⟩

/-- The simple reflections `s_α = s_{α,0}` are wall reflections. -/
theorem simple_mem_wallReflections (p : ℕ) (S H : Set ι) {α : ι} (hα : α ∈ S) :
    P.affineDotReflection ρ α 0 ∈ P.wallReflections ρ p S H :=
  Or.inl ⟨α, hα, rfl⟩

end Roots

section WallCases

/-- A test upper closure on `ℤ`. -/
def upEx : ℤ → ℤ := fun n => if n = 0 then 1 else n

/-- A test projection on `ℤ`. -/
def projEx : ℤ → ℤ := fun n => if n = 0 then 5 else if n = 1 then 7 else n

/-- A weight off the wall whose image is on the wall and whose upper closure's image is shifted by
`pβ` is in case (c). -/
theorem wallCase_c_example : WallCase.Holds upEx projEx 2 1 0 .c := by
  norm_num [WallCase.Holds, upEx, projEx]

/-- Case (b) is inhabited: a weight off the wall, projected constantly onto a point of the wall,
with its upper closure projected onto the same point. -/
theorem wallCase_b_example :
    WallCase.Holds (fun n : ℤ => if n = 0 then 0 else n + 1) (fun _ => 0) 2 1 1 .b := by
  norm_num [WallCase.Holds]

/-- Case (d) is inhabited: with `proj = id` and `up = succ`, nothing is on the wall and
`(β↑λ)_Γ = β↑(λ_Γ)`. -/
theorem wallCase_d_example : WallCase.Holds (fun n : ℤ => n + 1) id 2 1 0 .d := by
  norm_num [WallCase.Holds]

variable {X : Type*} [AddCommGroup X] (up proj : X → X) (p : ℤ) (β lam : X)

/-- Degenerate case: when `up = id` every weight is on the wall, so every weight is in case (a). -/
theorem wallCase_a_of_id : WallCase.Holds id proj p β lam .a :=
  ⟨rfl, rfl⟩

/-- Cases (b) and (c) are exclusive when `pβ ≠ 0`. -/
theorem wallCase_b_c_exclusive (hpβ : p • β ≠ 0) :
    ¬ (WallCase.Holds up proj p β lam .b ∧ WallCase.Holds up proj p β lam .c) := by
  rintro ⟨⟨-, -, hb⟩, ⟨-, -, hc⟩⟩
  rw [hb] at hc
  exact hpβ (by simpa using hc)

/-- Cases (c) and (d) are exclusive. -/
theorem wallCase_c_d_exclusive :
    ¬ (WallCase.Holds up proj p β lam .c ∧ WallCase.Holds up proj p β lam .d) := by
  rintro ⟨⟨-, hc, -⟩, ⟨-, hd, -⟩⟩
  exact hd hc

/-- Case (a) excludes the other three. -/
theorem wallCase_a_excludes (w : WallCase) (hc : w ≠ .a) :
    WallCase.Holds up proj p β lam .a → ¬ WallCase.Holds up proj p β lam w := by
  intro ha hc'
  cases w with
  | a => exact hc rfl
  | b => exact hc'.1 ha.1
  | c => exact hc'.1 ha.1
  | d => exact hc'.1 ha.1

end WallCases

section Bar

/-- `w₀ = −1` on the weight lattice `ℤ` of `A₁`. -/
def w0A1 : (Unit → ℤ) →+ (Unit → ℤ) := -AddMonoidHom.id _

/-- `A₁`, `p = 3`: `4 = 1 + 3·1`, so `4̄ = w₀·1 + 3(1 + 2) = −3 + 9 = 6`. -/
theorem weightBar_A1_four : weightBar w0A1 3 (fun _ => 4) = fun _ => 6 := by
  funext i
  norm_num [weightBar, w0A1]

/-- `A₁`, `p = 3`: `−2 = 1 + 3·(−1)`, so `(−2)̄ = w₀·1 + 3(−1 + 2) = 0`. -/
theorem weightBar_A1_neg_two : weightBar w0A1 3 (fun _ => -2) = fun _ => 0 := by
  funext i
  norm_num [weightBar, w0A1]

/-- Degenerate case, `A₁`, `p = 3`: the dot-action origin `−ρ = 2 + 3·(−1)` is fixed by the bar
operation, `(−ρ)̄ = w₀·2 + 3(−1 + 2) = −1`. -/
theorem weightBar_A1_neg_one : weightBar w0A1 3 (fun _ => -1) = fun _ => -1 := by
  funext i
  norm_num [weightBar, w0A1]

/-- Degenerate case, `A₁`, `p = 3`: the restricted weight `0` (`λ¹ = 0`) has
`0̄ = w₀·0 + 2pρ = 4`. -/
theorem weightBar_A1_zero : weightBar w0A1 3 0 = fun _ => 4 := by
  funext i
  norm_num [weightBar, w0A1]

end Bar

section Bracket

/-- Case 1: `[k_α; μ] = h_α` when `⟨μ, α^∨⟩ = 0`. -/
theorem kBracketClassical_zero {F : Type*} [Field F] (H h : F) (hH : H ≠ 0) :
    kBracketClassical H h 0 = h := by
  simp [kBracketClassical, hH]

/-- Case 1 in characteristic `p`: `[k_α; μ] = h_α` when `⟨μ, α^∨⟩ = p`. -/
theorem kBracketClassical_charP (p : ℕ) [Fact p.Prime] (H h : ZMod p) (hH : H ≠ 0) :
    kBracketClassical H h p = h := by
  simp [kBracketClassical, hH]

/-- Case 1 over `ℚ`: `(1 + 1) · 1⁻¹ · 1 = 2`. -/
theorem kBracketClassical_rat : kBracketClassical (1 : ℚ) 1 1 = 2 := by
  norm_num [kBracketClassical]

/-- Case 2: `[k_α; μ] = h_α` when `⟨μ, α^∨⟩ = 0` (and `K ≠ K⁻¹`). -/
theorem kBracketQuantum_zero {F : Type*} [Field F] (K v h : F) (hK : K - K⁻¹ ≠ 0) :
    kBracketQuantum K v h 0 = h := by
  simp [kBracketQuantum, hK]

/-- Case 2 over `ℚ`, `K = v = 2`, `n = 1`: `(4 − 1/4)/(2 − 1/2) = 5/2`. -/
theorem kBracketQuantum_rat : kBracketQuantum (2 : ℚ) 2 1 1 = 5 / 2 := by
  norm_num [kBracketQuantum]

end Bracket

end QuantumGroupInducedModuleSanity
