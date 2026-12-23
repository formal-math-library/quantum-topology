import Canon.RingTheory.Perfectoid.ZariskiClosed
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Sheaves.Skyscraper
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.ContinuousMap.Algebra

open Topology CategoryTheory TopologicalSpace

namespace ZariskiClosedSanity

/-- In a discrete ring every subset is bounded (`{0}` is a neighbourhood of `0`). -/
theorem isBounded_of_discrete {R : Type*} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
    (S : Set R) : ∀ U ∈ 𝓝 (0 : R), ∃ W ∈ 𝓝 (0 : R), ∀ w ∈ W, ∀ s ∈ S, w * s ∈ U := by
  intro U hU
  refine ⟨{0}, (isOpen_discrete _).mem_nhds rfl, ?_⟩
  rintro w (rfl : w = 0) s -
  rw [zero_mul]
  exact mem_of_mem_nhds hU

/-- Degenerate case: in a discrete ring every element is power-bounded, `R° = R`. -/
theorem powerBoundedSubring_eq_top_of_discrete (R : Type*) [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] [NonarchimedeanRing R] : powerBoundedSubring R = ⊤ :=
  eq_top_iff.2 fun x _ => isBounded_of_discrete (Set.range (x ^ · : ℕ → R))

/-- `ℚ_[p]` is a nonarchimedean topological ring (helper instance: its norm is ultrametric). -/
instance padicNonarchimedeanRing (p : ℕ) [Fact p.Prime] : NonarchimedeanRing ℚ_[p] :=
  { (inferInstance : IsTopologicalRing ℚ_[p]) with
    is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }

/-- `1/p` is not power-bounded in `ℚ_[p]`: the powers `p⁻ⁿ` are unbounded. -/
theorem inv_p_not_mem_powerBoundedSubring (p : ℕ) [Fact p.Prime] :
    (p : ℚ_[p])⁻¹ ∉ powerBoundedSubring ℚ_[p] := by
  intro h
  have h' : ∀ U ∈ 𝓝 (0 : ℚ_[p]), ∃ V ∈ 𝓝 (0 : ℚ_[p]), ∀ v ∈ V, ∀ n : ℕ,
      v * ((p : ℚ_[p])⁻¹) ^ n ∈ U := fun U hU =>
    (h U hU).imp fun V hV => ⟨hV.1, fun v hv n => hV.2 v hv _ ⟨n, rfl⟩⟩
  obtain ⟨V, hV, hVU⟩ := h' (Metric.ball 0 1) (Metric.ball_mem_nhds 0 one_pos)
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  have hp : ‖(p : ℚ_[p])‖ < 1 := by
    rw [Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hp
  have hmem : (p : ℚ_[p]) ^ n ∈ V := hεV (by rw [mem_ball_zero_iff, norm_pow]; exact hn)
  have h1 := hVU _ hmem n
  rw [← mul_pow, mul_inv_cancel₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero), one_pow,
    mem_ball_zero_iff, norm_one] at h1
  exact lt_irrefl _ h1

/-- `R° ≠ R` for the genuine affinoid field `ℚ_[2]` (`1/2` is not power-bounded). Catches a
definition that counts every element as power-bounded (`R° = R`, right only for discrete rings).
Catalogue: nt-not-ring-of-power-bounded-elements. -/
theorem powerBoundedSubring_padic_ne_top : powerBoundedSubring ℚ_[2] ≠ ⊤ := fun h =>
  inv_p_not_mem_powerBoundedSubring 2 (by rw [h]; exact Subring.mem_top _)

/-- Every `x ∈ ℚ_[p]` with `‖x‖ ≤ 1` (i.e. `ℤ_[p]`) is power-bounded. -/
theorem mem_powerBoundedSubring_of_norm_le_one (p : ℕ) [Fact p.Prime] (x : ℚ_[p])
    (hx : ‖x‖ ≤ 1) : x ∈ powerBoundedSubring ℚ_[p] := by
  show ∀ U ∈ 𝓝 (0 : ℚ_[p]), ∃ V ∈ 𝓝 (0 : ℚ_[p]), ∀ v ∈ V,
    ∀ s ∈ Set.range (x ^ · : ℕ → ℚ_[p]), v * s ∈ U
  intro U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, ?_⟩
  rintro v hv _ ⟨n, rfl⟩
  refine hεU ?_
  rw [mem_ball_zero_iff] at hv ⊢
  rw [norm_mul, norm_pow]
  calc ‖v‖ * ‖x‖ ^ n ≤ ‖v‖ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) hx
    _ < ε := by rwa [mul_one]

/-- For `m = 0` every module is almost zero, so `(N^a)_* = Hom(0, N) = 0`. -/
theorem almostStar_bot_subsingleton (N : ModuleCat.{0} ℤ) :
    Subsingleton ((ModuleCat.almostStar (⊥ : Ideal ℤ)).obj N) := by
  refine ⟨fun f g => ?_⟩
  show @Eq (ModuleCat.of ℤ (⊥ : Ideal ℤ) ⟶ N) f g
  ext x
  rw [Subsingleton.elim (α := (⊥ : Ideal ℤ)) x 0, map_zero, map_zero]

/-- For `m = V = ℤ` (no almost structure) `(ℤ^a)_* = Hom(ℤ, ℤ)` is nonzero. -/
theorem almostStar_top_nontrivial :
    Nontrivial ((ModuleCat.almostStar (⊤ : Ideal ℤ)).obj (ModuleCat.of ℤ ℤ)) := by
  let f : ModuleCat.of ℤ (⊤ : Ideal ℤ) ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom (⊤ : Ideal ℤ).subtype
  let g : ModuleCat.of ℤ (⊤ : Ideal ℤ) ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom 0
  refine ⟨⟨f, g, fun h => ?_⟩⟩
  have h1 := congrArg (fun k : ModuleCat.of ℤ (⊤ : Ideal ℤ) ⟶ ModuleCat.of ℤ ℤ =>
    k.hom ⟨1, Submodule.mem_top⟩) h
  simp [f, g] at h1

/-- For `m = 0`, `(N^a)_! = 0 ⊗ N_* = 0`. -/
theorem almostShriek_bot_subsingleton (N : ModuleCat.{0} ℤ) :
    Subsingleton ((ModuleCat.almostShriek (⊥ : Ideal ℤ)).obj N) := by
  have : Subsingleton ((ModuleCat.almostStar (⊥ : Ideal ℤ)).obj N) :=
    almostStar_bot_subsingleton N
  change Subsingleton (TensorProduct ℤ (⊥ : Ideal ℤ) ((ModuleCat.almostStar (⊥ : Ideal ℤ)).obj N))
  infer_instance

section AlmostShriek

open MonoidalCategory TrivSqZeroExt

namespace Shriek

/-- `V₂ = 𝔽₂[X, Y]/(X, Y)²`, as the trivial square-zero extension `𝔽₂ ⊕ 𝔽₂²`. -/
abbrev V₂ := TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)

/-- The non-cyclic ideal `m₂ = (X, Y)` of `V₂`. -/
def m₂ : Ideal V₂ := RingHom.ker (fstHom (ZMod 2) (ZMod 2) (ZMod 2 × ZMod 2))

/-- Membership in `m₂`: vanishing constant term. -/
theorem mem_m₂ {v : V₂} : v ∈ m₂ ↔ v.fst = 0 := RingHom.mem_ker

/-- The residue field `N₂ = V₂/m₂ = 𝔽₂`. -/
abbrev N₂ := V₂ ⧸ m₂

/-- Every class in `N₂` is that of a constant. -/
theorem mk_eq_mk_inl (v : V₂) :
    Ideal.Quotient.mk m₂ v = Ideal.Quotient.mk m₂ (inl v.fst) := by
  rw [Ideal.Quotient.eq, mem_m₂, fst_sub, fst_inl, sub_self]

/-- Constants are distinct in `N₂`. -/
theorem mk_inl_injective :
    Function.Injective fun c : ZMod 2 => Ideal.Quotient.mk m₂ (inl c : V₂) := by
  intro a b h
  rw [Ideal.Quotient.eq, mem_m₂] at h
  simpa [sub_eq_zero] using h

/-- The generator `X ∈ m₂`. -/
def X₂ : m₂ := ⟨inr (1, 0), mem_m₂.2 rfl⟩
/-- The generator `Y ∈ m₂`. -/
def Y₂ : m₂ := ⟨inr (0, 1), mem_m₂.2 rfl⟩

/-- `m₂` is generated by `X` and `Y`. -/
theorem eq_smul_add_smul (a : m₂) :
    a = (inl (a : V₂).snd.1 : V₂) • X₂ + (inl (a : V₂).snd.2 : V₂) • Y₂ := by
  have h := mem_m₂.1 a.2
  apply Subtype.ext
  ext
  · simp [X₂, Y₂, h]
  · simp [X₂, Y₂]
  · simp [X₂, Y₂]

/-- The coordinate `m₂ → N₂` along a linear form `p` on `m₂/m₂² = 𝔽₂²`. -/
noncomputable def coord (p : ZMod 2 × ZMod 2 →ₗ[ZMod 2] ZMod 2) : m₂ →ₗ[V₂] N₂ where
  toFun a := Ideal.Quotient.mk m₂ (inl (p (a : V₂).snd))
  map_add' a b := by simp
  map_smul' v a := by
    have ha := mem_m₂.1 a.2
    have hs : ((v • a : m₂) : V₂).snd = v.fst • (a : V₂).snd := by
      rw [Submodule.coe_smul, smul_eq_mul, snd_mul, ha, MulOpposite.op_zero, zero_smul, add_zero]
    rw [RingHom.id_apply, hs, map_smul, smul_eq_mul, inl_mul, map_mul, ← mk_eq_mk_inl v]
    rfl

/-- The `X`-coordinate `m₂ → N₂`. -/
noncomputable abbrev c₁ := coord (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2))
/-- The `Y`-coordinate `m₂ → N₂`. -/
noncomputable abbrev c₂ := coord (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2))

/-- `H₂ = Hom_V(m₂, N₂) = (almostStar m₂).obj N₂`. -/
noncomputable abbrev H₂ := (ModuleCat.almostStar m₂).obj (ModuleCat.of V₂ N₂)

/-- The dual basis element of `H₂` picking out `X`. -/
noncomputable def g₁ : H₂ := ModuleCat.ofHom c₁
/-- The dual basis element of `H₂` picking out `Y`. -/
noncomputable def g₂ : H₂ := ModuleCat.ofHom c₂

/-- Evaluation of `f ∈ H₂` at `a ∈ m₂`. -/
noncomputable def ev (a : m₂) (f : H₂) : N₂ :=
  (show ModuleCat.of V₂ m₂ ⟶ ModuleCat.of V₂ N₂ from f).hom a

/-- Evaluation is additive in `f`. -/
theorem ev_add (a : m₂) (f g : H₂) : ev a (f + g) = ev a f + ev a g := rfl
/-- Evaluation is `V₂`-linear in `f`. -/
theorem ev_smul (a : m₂) (v : V₂) (f : H₂) : ev a (v • f) = v • ev a f := rfl

/-- The bilinear map `m₂ × H₂ → N₂⁴`, `(a, f) ↦ (c_i(a) · f(x_j))_{i,j}`. -/
noncomputable def B : m₂ →ₗ[V₂] H₂ →ₗ[V₂] (N₂ × N₂) × (N₂ × N₂) :=
  LinearMap.mk₂ V₂ (fun a f => ((c₁ a * ev X₂ f, c₁ a * ev Y₂ f), (c₂ a * ev X₂ f, c₂ a * ev Y₂ f)))
    (fun a b f => by simp only [map_add, add_mul, Prod.mk_add_mk])
    (fun v a f => by simp only [map_smul, smul_mul_assoc, Prod.smul_mk])
    (fun a f g => by simp only [ev_add, mul_add, Prod.mk_add_mk])
    (fun v a f => by simp only [ev_smul, mul_smul_comm, Prod.smul_mk])

/-- The induced linear map `m₂ ⊗ H₂ → N₂⁴`. -/
noncomputable def T : TensorProduct V₂ m₂ H₂ →ₗ[V₂] (N₂ × N₂) × (N₂ × N₂) := TensorProduct.lift B

/-- Arithmetic in `N₂`. -/
theorem mk_inl_one : Ideal.Quotient.mk m₂ (inl 1 : V₂) = 1 := by rw [inl_one, map_one]
/-- Arithmetic in `N₂`. -/
theorem mk_inl_zero : Ideal.Quotient.mk m₂ (inl 0 : V₂) = 0 := by rw [inl_zero, map_zero]
/-- Arithmetic in `N₂`. -/
theorem smul_one_N₂ (v : V₂) : v • (1 : N₂) = Ideal.Quotient.mk m₂ v := by
  rw [← map_one (Ideal.Quotient.mk m₂), ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul,
    smul_eq_mul, mul_one, Ideal.Quotient.mk_eq_mk]

/-- Arithmetic in `N₂` (stated with the instances of `B`). -/
theorem mul_one_N₂ (x : N₂) : x * 1 = x := mul_one x
/-- Arithmetic in `N₂` (stated with the instances of `B`). -/
theorem mul_zero_N₂ (x : N₂) : x * 0 = 0 := mul_zero x
/-- Arithmetic in `N₂` (stated with the instances of `B`). -/
theorem smul_zero_N₂ (v : V₂) : v • (0 : N₂) = 0 := smul_zero v
/-- Arithmetic in `N₂` (stated with the instances of `B`). -/
theorem add_zero_N₂ (x : N₂) : x + 0 = x := add_zero x
/-- Arithmetic in `N₂` (stated with the instances of `B`). -/
theorem zero_add_N₂ (x : N₂) : 0 + x = x := zero_add x

/-- `g₁(X) = 1`. -/
theorem ev_X₂_g₁ : ev X₂ g₁ = 1 := mk_inl_one
/-- `g₁(Y) = 0`. -/
theorem ev_Y₂_g₁ : ev Y₂ g₁ = 0 := mk_inl_zero
/-- `g₂(X) = 0`. -/
theorem ev_X₂_g₂ : ev X₂ g₂ = 0 := mk_inl_zero
/-- `g₂(Y) = 1`. -/
theorem ev_Y₂_g₂ : ev Y₂ g₂ = 1 := mk_inl_one
/-- `c₁(X) = 1`. -/
theorem c₁_X₂ : c₁ X₂ = 1 := mk_inl_one
/-- `c₁(Y) = 0`. -/
theorem c₁_Y₂ : c₁ Y₂ = 0 := mk_inl_zero
/-- `c₂(X) = 0`. -/
theorem c₂_X₂ : c₂ X₂ = 0 := mk_inl_zero
/-- `c₂(Y) = 1`. -/
theorem c₂_Y₂ : c₂ Y₂ = 1 := mk_inl_one

/-- The element `Σ εᵢⱼ xᵢ ⊗ gⱼ` of `m₂ ⊗ H₂` for `ε ∈ 𝔽₂⁴`. -/
noncomputable def P (e : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) : TensorProduct V₂ m₂ H₂ :=
  (inl e.1.1 : V₂) • (X₂ ⊗ₜ g₁) + (inl e.1.2 : V₂) • (X₂ ⊗ₜ g₂) +
    (inl e.2.1 : V₂) • (Y₂ ⊗ₜ g₁) + (inl e.2.2 : V₂) • (Y₂ ⊗ₜ g₂)

/-- `T(Σ εᵢⱼ xᵢ ⊗ gⱼ) = ε`, so `𝔽₂⁴` injects into `m₂ ⊗ H₂`. -/
theorem T_P (e : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) :
    T (P e) = ((Ideal.Quotient.mk m₂ (inl e.1.1), Ideal.Quotient.mk m₂ (inl e.1.2)),
      (Ideal.Quotient.mk m₂ (inl e.2.1), Ideal.Quotient.mk m₂ (inl e.2.2))) := by
  simp only [T, P, map_add, map_smul, TensorProduct.lift.tmul, B, LinearMap.mk₂_apply,
    ev_X₂_g₁, ev_Y₂_g₁, ev_X₂_g₂, ev_Y₂_g₂, c₁_X₂, c₁_Y₂, c₂_X₂, c₂_Y₂, Prod.smul_mk,
    Prod.mk_add_mk]
  simp only [mul_one_N₂, mul_zero_N₂, smul_zero_N₂, smul_one_N₂, add_zero_N₂,
    zero_add_N₂]

end Shriek

open Shriek in
/-- `M_!` is not `M_*`: for the non-cyclic ideal `m = (X, Y)` of `V = 𝔽₂[X, Y]/(X, Y)²` and
`N = V/m`, `Hom_V(m, N) ≅ 𝔽₂²` has 4 elements while `m ⊗_V Hom_V(m, N) ≅ 𝔽₂⁴` has 16, so
`almostShriek m N` and `almostStar m N` are not isomorphic. -/
theorem isEmpty_almostShriek_iso_almostStar :
    IsEmpty ((ModuleCat.almostShriek m₂).obj (ModuleCat.of V₂ N₂) ≅
      (ModuleCat.almostStar m₂).obj (ModuleCat.of V₂ N₂)) := by
  refine ⟨fun e => ?_⟩
  let Φ : H₂ → N₂ × N₂ := fun f => (ev X₂ f, ev Y₂ f)
  have hΦ : Function.Injective Φ := by
    intro f g hfg
    simp only [Φ, Prod.mk.injEq] at hfg
    refine ModuleCat.hom_ext (f := (show ModuleCat.of V₂ m₂ ⟶ ModuleCat.of V₂ N₂ from f))
      (g := g) (LinearMap.ext fun a => ?_)
    rw [eq_smul_add_smul a, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    exact congrArg₂ (· + ·) (congrArg _ hfg.1) (congrArg _ hfg.2)
  have hP : Function.Injective P := by
    intro x y hxy
    have h := congrArg T hxy
    rw [T_P, T_P] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact Prod.ext (Prod.ext (mk_inl_injective h1) (mk_inl_injective h2))
      (Prod.ext (mk_inl_injective h3) (mk_inl_injective h4))
  let q : ZMod 2 × ZMod 2 → N₂ × N₂ := fun c =>
    (Ideal.Quotient.mk m₂ (inl c.1), Ideal.Quotient.mk m₂ (inl c.2))
  have hq : Function.Surjective q := by
    rintro ⟨x, y⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨(x.fst, y.fst), by simp only [q, ← mk_eq_mk_inl]⟩
  have : Finite (N₂ × N₂) := Finite.of_surjective q hq
  have h1 := Nat.card_le_card_of_injective (fun x => Φ (e.toLinearEquiv (P x)))
    (hΦ.comp (e.toLinearEquiv.injective.comp hP))
  have h2 := Nat.card_le_card_of_surjective q hq
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card] at h1 h2
  omega

end AlmostShriek

section AlmostMaps

variable {V M N : Type*} [CommRing V] [AddCommGroup M] [Module V M] [AddCommGroup N] [Module V N]

/-- For `m = 0` every linear map is almost injective. -/
theorem isAlmostInjective_bot (f : M →ₗ[V] N) : f.IsAlmostInjective ⊥ :=
  fun a ha x _ => by rw [Ideal.mem_bot.1 ha, zero_smul]

/-- For `m = 0` every linear map is almost surjective. -/
theorem isAlmostSurjective_bot (f : M →ₗ[V] N) : f.IsAlmostSurjective ⊥ :=
  fun a ha y => by rw [Ideal.mem_bot.1 ha, zero_smul]; exact zero_mem _

/-- For `m = V`, almost injective means injective. -/
theorem injective_of_isAlmostInjective_top {f : M →ₗ[V] N} (h : f.IsAlmostInjective ⊤) :
    Function.Injective f :=
  (injective_iff_map_eq_zero f).2 fun x hx => by
    simpa using h 1 Submodule.mem_top x (LinearMap.mem_ker.2 hx)

/-- For `m = V`, almost surjective means surjective. -/
theorem surjective_of_isAlmostSurjective_top {f : M →ₗ[V] N} (h : f.IsAlmostSurjective ⊤) :
    Function.Surjective f :=
  fun y => by simpa using h 1 Submodule.mem_top y

end AlmostMaps

section ZariskiClosed

variable {R : Type*} [CommRing R]

/-- `I = 0` gives `Z = X`. -/
theorem isZariskiClosedIn_self (X : Set (ValuativeRel R)) : ValuativeRel.IsZariskiClosedIn X X := by
  refine ⟨⊥, Set.ext fun v => ⟨fun hv => ⟨hv, fun f hf => ?_⟩, fun hv => hv.1⟩⟩
  rw [Ideal.mem_bot.1 hf]

/-- `I = R` gives `Z = ∅`, since `|1(x)| ≠ 0` at every point. -/
theorem isZariskiClosedIn_empty (X : Set (ValuativeRel R)) :
    ValuativeRel.IsZariskiClosedIn X ∅ := by
  refine ⟨⊤, Set.ext fun v => ⟨fun hv => False.elim hv, fun hv => ?_⟩⟩
  exact (@ValuativeRel.not_vle_one_zero R _ v (hv.2 1 Submodule.mem_top)).elim

/-- A Zariski closed subset of `X` lies in `X`. -/
theorem isZariskiClosedIn_subset {X Z : Set (ValuativeRel R)}
    (h : ValuativeRel.IsZariskiClosedIn X Z) : Z ⊆ X := by
  obtain ⟨I, rfl⟩ := h
  exact fun v hv => hv.1

end ZariskiClosed

/-- The identity of `(R, R⁺)` is strongly Zariski closed. -/
theorem isStronglyZariskiClosed_id {V R : Type*} [CommRing V] [CommRing R] [Algebra V R]
    (m : Ideal V) (Rp : Subalgebra V R) :
    AlgHom.IsStronglyZariskiClosed m Rp Rp (AlgHom.id V R) :=
  ⟨fun _ hx => hx, fun a _ s hs => ⟨a • s, Subalgebra.smul_mem Rp hs a, rfl⟩⟩

/-- With `m = 0`, `(ℚ, ℤ) → (ℚ, ℚ)` is strongly Zariski closed although `ℤ → ℚ` is not onto. -/
theorem isStronglyZariskiClosed_bot_int_rat :
    AlgHom.IsStronglyZariskiClosed (⊥ : Ideal ℤ) (⊥ : Subalgebra ℤ ℚ) ⊤ (AlgHom.id ℤ ℚ) := by
  refine ⟨fun _ _ => Algebra.mem_top, fun a ha s _ => ⟨0, zero_mem _, ?_⟩⟩
  rw [Ideal.mem_bot.1 ha, zero_smul, map_zero]

/-- With `m = ℤ` (genuine surjectivity), `(ℚ, ℤ) → (ℚ, ℚ)` is not strongly Zariski closed. -/
theorem not_isStronglyZariskiClosed_top_int_rat :
    ¬ AlgHom.IsStronglyZariskiClosed (⊤ : Ideal ℤ) (⊥ : Subalgebra ℤ ℚ) ⊤ (AlgHom.id ℤ ℚ) := by
  rintro ⟨-, h⟩
  obtain ⟨r, hr, hrs⟩ := h 1 Submodule.mem_top (1 / 2) Algebra.mem_top
  obtain ⟨n, rfl⟩ := Algebra.mem_bot.1 hr
  simp only [AlgHom.id_apply, one_smul, algebraMap_int_eq, eq_intCast] at hrs
  have h2 : (2 : ℚ) * n = 1 := by rw [hrs]; norm_num
  have h3 : (2 : ℤ) * n = 1 := by exact_mod_cast h2
  omega

/-- The trivial valuation on `ℤ`, a point of `Spv ℤ`. -/
@[instance_reducible]
noncomputable def trivialRel : ValuativeRel ℤ :=
  ValuativeRel.ofValuation (1 : Valuation ℤ (WithZero (Multiplicative ℤ)))

/-- The trivial valuation is a point of `Spa(ℤ, ℤ)` for the discrete topology. -/
theorem trivialRel_mem_adicSpectrum :
    trivialRel ∈ ValuativeRel.adicSpectrum (⊤ : Subring ℤ) := by
  refine ⟨fun b => isOpen_discrete _, fun f _ => ?_⟩
  show (1 : Valuation ℤ (WithZero (Multiplicative ℤ))) f ≤
    (1 : Valuation ℤ (WithZero (Multiplicative ℤ))) 1
  rw [map_one, Valuation.one_apply_def]
  split_ifs <;> simp

/-- A discrete ring is a Huber ring, with ring of definition `⊤` and ideal of
definition `0`. -/
theorem isHuberRing_of_discrete (R : Type*) [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] : IsHuberRing R :=
  ⟨⟨⊤, isOpen_discrete _, ⊥, Submodule.fg_bot,
    isAdic_iff.2 ⟨fun _ => isOpen_discrete _, fun s hs => ⟨1, by
      rw [pow_one, Submodule.bot_coe]
      exact Set.singleton_subset_iff.2 (mem_of_mem_nhds hs)⟩⟩⟩⟩

attribute [local instance] isHuberRing_of_discrete

/-- For `I = 0` (`Z = X`) the identity of a complete Hausdorff Huber ring with `R⁺` a bounded
ring of integral elements is the Zariski closed embedding. -/
theorem isZariskiClosedEmbedding_id_bot {V R : Type*} [CommRing V] [CommRing R] [UniformSpace R]
    [IsHuberRing R] [IsUniformAddGroup R] [CompleteSpace R] [T2Space R] [Algebra V R]
    (Rp : Subring R) (hi : Rp.IsRingOfIntegralElements)
    (hb : TopologicalRing.IsBounded (Rp : Set R)) :
    AlgHom.IsZariskiClosedEmbedding (⊥ : Ideal R) Rp Rp (AlgHom.id V R) where
  continuous := by simpa using continuous_id
  map_plus := fun _ hx => hx
  isRingOfIntegralElements := hi
  bounded := hb
  vanish := fun y _ f hf => by
    rw [Ideal.mem_bot.1 hf, map_zero]
  universal := by
    intro T _ _ _ _ _ _ _ Tp _ _ ψ hψ hψp _
    refine ⟨ψ, ⟨hψ, hψp, AlgHom.comp_id ψ⟩, fun χ hχ => ?_⟩
    have := hχ.2.2
    rwa [AlgHom.comp_id] at this

/-- With `I ≠ 0`: for an ideal `I` of nilpotent elements (`Z = X` again, since every valuation
kills nilpotents), the identity of a complete Hausdorff Huber ring with `R⁺` a bounded ring of
integral elements is the Zariski closed embedding for `I`. -/
theorem isZariskiClosedEmbedding_id_of_le_nilradical {V R : Type*} [CommRing V] [CommRing R]
    [UniformSpace R] [IsHuberRing R] [IsUniformAddGroup R] [CompleteSpace R] [T2Space R]
    [Algebra V R] {I : Ideal R} (hI : I ≤ nilradical R) (Rp : Subring R)
    (hi : Rp.IsRingOfIntegralElements) (hb : TopologicalRing.IsBounded (Rp : Set R)) :
    AlgHom.IsZariskiClosedEmbedding I Rp Rp (AlgHom.id V R) where
  continuous := by simpa using continuous_id
  map_plus := fun _ hx => hx
  isRingOfIntegralElements := hi
  bounded := hb
  vanish := fun y _ f hf => by
    let _ : ValuativeRel R := y
    obtain ⟨n, hn⟩ := (mem_nilradical.1 (hI hf))
    rw [AlgHom.id_apply, ← ValuativeRel.valuation_eq_zero_iff]
    have h := congrArg (ValuativeRel.valuation R) hn
    rw [map_pow, map_zero] at h
    exact eq_zero_of_pow_eq_zero h
  universal := by
    intro T _ _ _ _ _ _ _ Tp _ _ ψ hψ hψp _
    refine ⟨ψ, ⟨hψ, hψp, AlgHom.comp_id ψ⟩, fun χ hχ => ?_⟩
    have := hχ.2.2
    rwa [AlgHom.comp_id] at this

/-- The universal field with `R⁺ ≠ S⁺`: if `S⁺ ⊇ R⁺` is a bounded ring of integral elements,
integral over `R⁺` (e.g. the integral closure of `R⁺`), then `id : (R, R⁺) → (R, S⁺)` is the Zariski
closed embedding for `I = 0`. The factorisation needs every test `T⁺` to be integrally closed: were
`T⁺` only bounded, the test pair `(R, R⁺)` would force `S⁺ ⊆ R⁺`. -/
theorem isZariskiClosedEmbedding_id_of_isIntegral {V R : Type*} [CommRing V] [CommRing R]
    [UniformSpace R] [IsHuberRing R] [IsUniformAddGroup R] [CompleteSpace R] [T2Space R]
    [Algebra V R] {Rp Sp : Subring R} (hle : Rp ≤ Sp) (hint : ∀ s ∈ Sp, IsIntegral Rp s)
    (hi : Sp.IsRingOfIntegralElements) (hb : TopologicalRing.IsBounded (Sp : Set R)) :
    AlgHom.IsZariskiClosedEmbedding (⊥ : Ideal R) Rp Sp (AlgHom.id V R) where
  continuous := by simpa using continuous_id
  map_plus := fun _ hx => hle hx
  isRingOfIntegralElements := hi
  bounded := hb
  vanish := fun y _ f hf => by
    rw [Ideal.mem_bot.1 hf, map_zero]
  universal := by
    intro T _ _ _ _ _ _ _ Tp hTp _ ψ hψ hψp _
    refine ⟨ψ, ⟨hψ, fun s hs => ?_, AlgHom.comp_id ψ⟩, fun χ hχ => ?_⟩
    · have h1 : IsIntegral Tp (ψ s) :=
        (hint s hs).map_of_comp_eq ((ψ : R →+* T).restrict Rp Tp hψp) (ψ : R →+* T)
          (RingHom.ext fun _ => rfl)
      obtain ⟨y, hy⟩ := hTp.2.1.isIntegral_iff.1 h1
      rw [← hy]
      exact y.2
    · have := hχ.2.2
      rwa [AlgHom.comp_id] at this

/-- In a discrete ring, `⊤` is a ring of integral elements. -/
theorem isRingOfIntegralElements_top_of_discrete (R : Type*) [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] : (⊤ : Subring R).IsRingOfIntegralElements :=
  ⟨isOpen_discrete _,
    ⟨Subtype.val_injective, fun {x} => ⟨fun _ => ⟨⟨x, trivial⟩, rfl⟩,
      fun ⟨_, hy⟩ => hy ▸ isIntegral_algebraMap⟩⟩,
    fun x _ => isBounded_of_discrete (Set.range (x ^ · : ℕ → R))⟩

/-- The universal field with `φ ≠ id` (uniqueness): the diagonal `ℤ → ℤ × ℤ` of discrete rings is
not the Zariski closed embedding for `I = 0`, since `id : ℤ → ℤ` factors through it both by `fst`
and by `snd`. -/
theorem not_isZariskiClosedEmbedding_diagonal :
    ¬ AlgHom.IsZariskiClosedEmbedding (⊥ : Ideal ℤ) (⊤ : Subring ℤ) (⊤ : Subring (ℤ × ℤ))
      (Algebra.ofId ℤ (ℤ × ℤ)) := by
  intro h
  obtain ⟨χ, -, hu⟩ := h.universal ℤ ⊤ (isRingOfIntegralElements_top_of_discrete ℤ)
    (isBounded_of_discrete _) (AlgHom.id ℤ ℤ) continuous_of_discreteTopology
    (fun _ _ => trivial)
    (fun y _ f hf => by rw [Ideal.mem_bot.1 hf, map_zero]; exact @ValuativeRel.vle_refl ℤ _ y 0)
  have h1 := hu (AlgHom.fst ℤ ℤ ℤ)
    ⟨continuous_of_discreteTopology, fun _ _ => trivial, Subsingleton.elim _ _⟩
  have h2 := hu (AlgHom.snd ℤ ℤ ℤ)
    ⟨continuous_of_discreteTopology, fun _ _ => trivial, Subsingleton.elim _ _⟩
  have := congrArg (fun g : ℤ × ℤ →ₐ[ℤ] ℤ => g (1, 0)) (h1.trans h2.symm)
  simp at this

/-- For `I = ℤ` (`Z = ∅`) the identity of `(ℤ, ℤ)` is not a Zariski closed embedding: `Spa(ℤ, ℤ)`
has a point, which would have to lie in `Z`. -/
theorem not_isZariskiClosedEmbedding_id_top :
    ¬ AlgHom.IsZariskiClosedEmbedding (⊤ : Ideal ℤ) (⊤ : Subring ℤ) ⊤ (AlgHom.id ℤ ℤ) := by
  intro h
  have h1 := h.vanish trivialRel trivialRel_mem_adicSpectrum 1 Submodule.mem_top
  rw [AlgHom.id_apply] at h1
  exact @ValuativeRel.not_vle_one_zero ℤ _ trivialRel h1

/-- With `m = 0`, `(PUnit, ∅, PUnit)` is a good triple for every presheaf. -/
theorem isGoodTriple_bot_punit (F : TopCat.Presheaf (ModuleCat.{0} ℤ) (TopCat.of PUnit)) :
    F.IsGoodTriple (⊥ : Ideal ℤ) ⊥ ⊤ where
  isCompact := by rw [Opens.coe_top]; exact isCompact_univ
  le_compl := by
    intro x _
    show x ∉ ((⊥ : Closeds (TopCat.of PUnit)) : Set (TopCat.of PUnit))
    simp
  almostInjective_compl := isAlmostInjective_bot _
  almostSurjective_compl := isAlmostSurjective_bot _
  almostInjective_open := isAlmostInjective_bot _

/-- `U` must be quasicompact: `(ℕ, ∅, ℕ)` is never a good triple for discrete `ℕ`. -/
theorem not_isGoodTriple_nat (m : Ideal ℤ) (F : TopCat.Presheaf (ModuleCat.{0} ℤ) (TopCat.of ℕ)) :
    ¬ F.IsGoodTriple m ⊥ ⊤ := fun h =>
  noncompact_univ ℕ (by simpa using h.isCompact)

/-- The restriction `F(X) → F(X \ Z)` must be almost injective: for the skyscraper presheaf `ℤ` at
the point of `PUnit`, `Z = X` and `m = ℤ`, the restriction `ℤ → F(∅) = 0` is not injective. -/
theorem not_isGoodTriple_skyscraper
    [∀ U : Opens (TopCat.of PUnit.{1}), Decidable (PUnit.unit ∈ U)] :
    ¬ (skyscraperPresheaf (X := TopCat.of PUnit.{1}) PUnit.unit (ModuleCat.of ℤ ℤ)).IsGoodTriple
      (⊤ : Ideal ℤ) ⊤ ⊥ := by
  intro h
  set F := skyscraperPresheaf (X := TopCat.of PUnit.{1}) PUnit.unit (ModuleCat.of ℤ ℤ)
  have hZ : PUnit.unit ∉ (⊤ : Closeds (TopCat.of PUnit.{1})).compl := fun h => h trivial
  have hT : Limits.IsTerminal (F.obj (Opposite.op (⊤ : Closeds (TopCat.of PUnit.{1})).compl)) :=
    (if_neg hZ).symm.ndrec Limits.terminalIsTerminal
  have hs := (ModuleCat.isZero_iff_subsingleton).1 hT.isZero
  let e : F.obj (Opposite.op ⊤) ≅ ModuleCat.of ℤ ℤ := eqToIso (if_pos trivial)
  have h1 : e.inv.hom 1 = 0 :=
    injective_of_isAlmostInjective_top h.almostInjective_compl (Subsingleton.elim _ _)
  have h2 := congrArg e.hom.hom h1
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, e.inv_hom_id, ModuleCat.hom_id,
    LinearMap.id_apply, map_zero] at h2
  exact one_ne_zero h2

open Classical in
/-- `ℤ` extended by zero from an open `W`, as a presheaf of submodules of `ℤ`:
`F(U) = ℤ` if `U ⊆ W` and `F(U) = 0` otherwise, with the inclusions as restrictions. -/
noncomputable def extendByZero {X : TopCat.{0}} (W : Opens X) :
    TopCat.Presheaf (ModuleCat.{0} ℤ) X where
  obj U := ModuleCat.of ℤ ↥(if U.unop ≤ W then (⊤ : Submodule ℤ ℤ) else ⊥)
  map {U V} i := ModuleCat.ofHom (Submodule.inclusion (by
    split_ifs with hU hV hV
    exacts [le_rfl, absurd (i.unop.le.trans hU) hV, bot_le, bot_le]))
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

open Classical in
/-- The restriction `F(X) → F(X \ Z)` must be almost surjective: for `ℤ` extended by zero from
`X \ Z = ∅` on `PUnit` (`F(X) = 0`, `F(∅) = ℤ`), `Z = X` and `m = ℤ`, it is not surjective. -/
theorem not_isGoodTriple_extendByZero :
    ¬ (extendByZero (⊤ : Closeds (TopCat.of PUnit.{1})).compl).IsGoodTriple (⊤ : Ideal ℤ) ⊤ ⊥ := by
  intro h
  set W := (⊤ : Closeds (TopCat.of PUnit.{1})).compl
  have hle : ¬ (⊤ : Opens (TopCat.of PUnit.{1})) ≤ W :=
    fun hle => hle (Set.mem_univ PUnit.unit) trivial
  let y : ↥(if W ≤ W then (⊤ : Submodule ℤ ℤ) else ⊥) :=
    ⟨1, by rw [if_pos le_rfl]; exact Submodule.mem_top⟩
  obtain ⟨x, hx⟩ := h.almostSurjective_compl 1 Submodule.mem_top y
  let x' : ↥(if (⊤ : Opens (TopCat.of PUnit.{1})) ≤ W then (⊤ : Submodule ℤ ℤ) else ⊥) := x
  have key : ∀ z : ℤ, z ∈ (if (⊤ : Opens (TopCat.of PUnit.{1})) ≤ W then (⊤ : Submodule ℤ ℤ)
      else ⊥) → z = 0 := by
    rw [if_neg hle]
    exact fun z hz => (Submodule.mem_bot ℤ).1 hz
  have h0 : (x' : ℤ) = 0 := key _ x'.2
  have h1 : (x' : ℤ) = (1 : ℤ) • (1 : ℤ) := congrArg Subtype.val hx
  rw [one_smul] at h1
  exact one_ne_zero (h1.symm.trans h0)

namespace PrepWitness

open Filter

/-- `2 ≠ 0` in `ℚ_[2]`. -/
theorem two_ne_zero_padic : ((2 : ℕ) : ℚ_[2]) ≠ 0 := by norm_num

/-- Subsets of `ℚ_[2]` of norm `≤ 1` are bounded. -/
theorem isBounded_of_norm_le_one {S : Set ℚ_[2]} (hS : ∀ s ∈ S, ‖s‖ ≤ 1) :
    TopologicalRing.IsBounded S := by
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun v hv s hs => hball ?_⟩
  rw [mem_ball_zero_iff] at hv ⊢
  rw [norm_mul]
  calc ‖v‖ * ‖s‖ ≤ ‖v‖ * 1 := mul_le_mul_of_nonneg_left (hS s hs) (norm_nonneg v)
    _ < ε := by rwa [mul_one]

/-- An element of `ℚ_[2]` of norm `> 1` is not power-bounded. -/
theorem not_isPowerBounded_of_one_lt {x : ℚ_[2]} (hx : 1 < ‖x‖) : ¬ IsPowerBounded x := by
  intro h
  obtain ⟨V, hV, hVS⟩ := h (Metric.ball 0 1) (Metric.ball_mem_nhds 0 one_pos)
  obtain ⟨m, hm⟩ :=
    ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := 2))).eventually
      hV).exists
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (((2 : ℕ) : ℝ) ^ m) hx
  have h' := hVS (((2 : ℕ) : ℚ_[2]) ^ m) hm (x ^ n) ⟨n, rfl⟩
  have hp0 : (0 : ℝ) < ((2 : ℕ) : ℝ) ^ m := by positivity
  rw [mem_ball_zero_iff, norm_mul, norm_pow, norm_pow, Padic.norm_p, inv_pow,
    inv_mul_lt_iff₀ hp0, mul_one] at h'
  exact lt_asymm hn h'

/-- `ℚ_[2]° = ℤ_[2]`. -/
theorem powerBounded_padic_two :
    powerBounded ℚ_[2] = (PadicInt.subring 2 : Set ℚ_[2]) := by
  ext x
  refine ⟨fun h => not_lt.mp fun hx => not_isPowerBounded_of_one_lt hx h, fun hx => ?_⟩
  apply isBounded_of_norm_le_one
  rintro _ ⟨n, rfl⟩
  show ‖x ^ n‖ ≤ 1
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg x) hx

/-- `2` as an element of the subring `ℤ_[2] ⊆ ℚ_[2]`. -/
noncomputable def twoInt : PadicInt.subring 2 := ⟨(2 : ℕ), Padic.norm_p_lt_one.le⟩

/-- `(2)ⁿ ⊆ ℤ_[2]` is the closed ball of radius `‖2‖ⁿ`. -/
theorem mem_span_twoInt_pow_iff (n : ℕ) (x : PadicInt.subring 2) :
    x ∈ Ideal.span {twoInt} ^ n ↔ ‖(x : ℚ_[2])‖ ≤ ‖((2 : ℕ) : ℚ_[2])‖ ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    rw [Subring.coe_mul, Subring.coe_pow, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) a.2
  · intro hx
    have hpn : ((2 : ℕ) : ℚ_[2]) ^ n ≠ 0 := pow_ne_zero n two_ne_zero_padic
    refine ⟨⟨(x : ℚ_[2]) / ((2 : ℕ) : ℚ_[2]) ^ n, ?_⟩, ?_⟩
    · show ‖(x : ℚ_[2]) / ((2 : ℕ) : ℚ_[2]) ^ n‖ ≤ 1
      rw [norm_div, norm_pow, div_le_one (pow_pos (norm_pos_iff.mpr two_ne_zero_padic) n)]
      exact hx
    · apply Subtype.ext
      rw [Subring.coe_mul, Subring.coe_pow]
      exact div_mul_cancel₀ _ hpn

/-- `ℚ_[2]` is a Huber ring, with ring of definition `ℤ_[2]` and ideal of definition
`(2)`. -/
instance isHuberRing_padic_two : IsHuberRing ℚ_[2] := by
  refine ⟨PadicInt.subring 2, ?_, Ideal.span {twoInt}, Submodule.fg_span_singleton _, ?_⟩
  · show IsOpen {x : ℚ_[2] | ‖x‖ ≤ 1}
    simpa only [Metric.closedBall, dist_eq_norm_sub, sub_zero] using
      IsUltrametricDist.isOpen_closedBall (0 : ℚ_[2]) one_ne_zero
  · refine isAdic_iff.mpr ⟨fun n => ?_, fun s hs => ?_⟩
    · have hset : ((Ideal.span {twoInt} ^ n : Ideal (PadicInt.subring 2)) :
            Set (PadicInt.subring 2)) =
          Subtype.val ⁻¹' Metric.closedBall (0 : ℚ_[2]) (‖((2 : ℕ) : ℚ_[2])‖ ^ n) := by
        ext x
        rw [SetLike.mem_coe, mem_span_twoInt_pow_iff, Set.mem_preimage, mem_closedBall_zero_iff]
      rw [hset]
      exact (IsUltrametricDist.isOpen_closedBall _
        (pow_ne_zero n (norm_ne_zero_iff.mpr two_ne_zero_padic))).preimage continuous_subtype_val
    · obtain ⟨u, hu, hus⟩ := (mem_nhds_induced Subtype.val _ s).mp hs
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hu
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (Padic.norm_p_lt_one (p := 2))
      refine ⟨n, fun x hx => hus (hball ?_)⟩
      show dist (x : ℚ_[2]) 0 < ε
      rw [dist_zero_right]
      exact ((mem_span_twoInt_pow_iff n x).mp hx).trans_lt hn

/-- `ℤ_[2]` is a ring of integral elements of `ℚ_[2]`: open, integrally closed (a discrete
valuation ring with fraction field `ℚ_[2]`), and equal to `ℚ_[2]°`. -/
theorem isRingOfIntegralElements_padicInt_two :
    (PadicInt.subring 2).IsRingOfIntegralElements := by
  refine ⟨?_, (isIntegrallyClosed_iff_isIntegrallyClosedIn (R := ℤ_[2]) ℚ_[2]).mp inferInstance,
    ?_⟩
  · have hset : (PadicInt.subring 2 : Set ℚ_[2]) = Metric.closedBall 0 1 := by
      ext x; simp [PadicInt.mem_subring_iff]
    rw [hset]
    exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  · rw [powerBounded_padic_two]

/-- `ℤ_[2]` is bounded in `ℚ_[2]`. -/
theorem isBounded_padicInt_two : TopologicalRing.IsBounded (PadicInt.subring 2 : Set ℚ_[2]) :=
  isBounded_of_norm_le_one fun _ hs => hs

/-- If `x = ϖ a x` with `ϖ` topologically nilpotent and `a` in a bounded set, then
`x = 0` (Hausdorff). -/
theorem eq_zero_of_eq_mul {T : Type*} [CommRing T] [TopologicalSpace T] [IsTopologicalRing T]
    [T2Space T] {Tp : Subring T} (hb : TopologicalRing.IsBounded (Tp : Set T)) {ϖ : T}
    (htn : Tendsto (fun n : ℕ => ϖ ^ n) atTop (𝓝 0)) {a x : T} (ha : a ∈ Tp)
    (hx : x = ϖ * a * x) : x = 0 := by
  have hpow : ∀ n : ℕ, x = ϖ ^ n * a ^ n * x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc x = ϖ ^ n * a ^ n * x := ih
        _ = ϖ ^ n * a ^ n * (ϖ * a * x) := by rw [← hx]
        _ = ϖ ^ (n + 1) * a ^ (n + 1) * x := by ring
  by_contra hx0
  have hU : (fun y : T => y * x) ⁻¹' {x}ᶜ ∈ 𝓝 (0 : T) := by
    apply (continuous_mul_const x).continuousAt.preimage_mem_nhds
    rw [zero_mul]
    exact isOpen_compl_singleton.mem_nhds (Ne.symm hx0)
  obtain ⟨V, hV, hVU⟩ := hb _ hU
  obtain ⟨n, hn⟩ := (htn.eventually hV).exists
  exact hVU _ hn _ (pow_mem ha n) (hpow n).symm

/-- A field identity used for the continuity of the constructed valuation. -/
theorem sub_div_one_sub_mul {K : Type*} [Field K] {b a x c : K} (hb : b ≠ 0)
    (hu : 1 - c * x / b ≠ 0) :
    b - c / (1 - c * x / b) * a = (1 - c * x / b)⁻¹ * (b - c * (a + x)) := by
  have h : (1 - c * x / b) * b = b - c * x := by field_simp
  rw [eq_inv_mul_iff_mul_eq₀ hu, mul_sub, h, ← mul_assoc, mul_div_cancel₀ _ hu]
  ring

/-- `2 ∈ ℚ_[2] × ℚ_[2]` is a unit. -/
theorem isUnit_two_prod : IsUnit (2 : ℚ_[2] × ℚ_[2]) :=
  Prod.isUnit_iff.2 ⟨isUnit_iff_ne_zero.2 two_ne_zero, isUnit_iff_ne_zero.2 two_ne_zero⟩

/-- `2ⁿ → 0` in `ℚ_[2] × ℚ_[2]`. -/
theorem tendsto_two_pow_prod :
    Tendsto (fun n : ℕ => (2 : ℚ_[2] × ℚ_[2]) ^ n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (2 : ℚ_[2]) ^ n) atTop (𝓝 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    have := Padic.norm_p_lt_one (p := 2)
    simpa using this
  exact h.prodMk_nhds h

/-- The ring of integral elements `ℤ_[2] × ℤ_[2]` of `ℚ_[2] × ℚ_[2]`. -/
noncomputable def prodPlus : Subring (ℚ_[2] × ℚ_[2]) :=
  (PadicInt.subring 2).prod (PadicInt.subring 2)

/-- The sheaf of continuous `ℤ_[2]`-valued functions on `X`, as a presheaf of
`ℤ_[2]`-modules: `W ↦ C(W, ℤ_[2])`, restriction by composition with the inclusion. -/
noncomputable def contFun (X : TopCat.{0}) : TopCat.Presheaf (ModuleCat.{0} ℤ_[2]) X where
  obj W := ModuleCat.of ℤ_[2] C(W.unop, ℤ_[2])
  map i := ModuleCat.ofHom
    { toFun := fun f => f.comp ⟨fun x => ⟨x.1, leOfHom i.unop x.2⟩,
        continuous_subtype_val.subtype_mk _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The Sierpiński space `Prop` (open points: `True`). -/
abbrev sierpinski : TopCat.{0} := TopCat.of Prop

/-- The open point `{True}` of the Sierpiński space. -/
def openPt : Opens sierpinski := ⟨{True}, isOpen_singleton_true⟩

/-- The closed point `{False}` of the Sierpiński space, the complement of `{True}`. -/
def closedPt : Closeds sierpinski := openPt.compl

/-- On an open set of the Sierpiński space containing `True`, every continuous
`ℤ_[2]`-valued function is constant, since `True ⤳ False`. -/
theorem contFun_eq_true {W : Opens sierpinski} (hT : True ∈ W) (f : C(W, ℤ_[2])) (x : W) :
    f x = f ⟨True, hT⟩ := by
  obtain ⟨x, hx⟩ := x
  rcases em x with h | h
  · obtain rfl : x = True := eq_true h
    rfl
  · obtain rfl : x = False := eq_false h
    have hs : (⟨True, hT⟩ : W) ⤳ ⟨False, hx⟩ := by
      rw [← IsInducing.subtypeVal.specializes_iff, specializes_iff_nhds]
      show 𝓝 (True : Prop) ≤ 𝓝 False
      rw [nhds_false]
      exact le_top
    exact ((hs.map f.continuous).eq).symm

/-- The restriction `F(W) → F(W')` is injective when `True ∈ W' ⊆ W`. -/
theorem contFun_map_injective {W W' : Opens sierpinski} (h : W' ≤ W) (hT : True ∈ W') :
    Function.Injective ((contFun sierpinski).map (homOfLE h).op).hom := by
  intro (f : C(W, ℤ_[2])) (g : C(W, ℤ_[2])) hfg
  refine ContinuousMap.ext fun x => ?_
  rw [contFun_eq_true (h hT) f x, contFun_eq_true (h hT) g x]
  exact congrArg (fun k : C(W', ℤ_[2]) => k ⟨True, hT⟩) hfg

/-- `True ∈ X \ Z`. -/
theorem true_mem_compl : True ∈ closedPt.compl := by
  show True ∈ ((closedPt : Set sierpinski)ᶜ)
  exact fun h => h (Set.mem_singleton True)

end PrepWitness

namespace PrepWitness

open Filter

/-- A point of `Spa(T, T⁺)` not killing a nonzero idempotent `e` (Huber's existence of points,
in the Tate case): `T⁺` open and bounded, `ϖ ∈ T⁺` a topologically nilpotent unit. Construction:
a prime `P` of `T` avoiding `e` and every `1 - ϖa` (`a ∈ T⁺`); a valuation ring `B` of
`K = Frac(T/P)` containing `T⁺` with `ϖ` in its maximal ideal (Chevalley); the prime `Q` of
elements of `B` infinitesimal against `ϖ`, and the valuation that `B` induces on the residue field
of `B_Q` (`|a| ≤ |b|` iff `a ∈ B b + Q B_Q`), which is continuous since `ϖ` is cofinal in it. -/
theorem exists_mem_adicSpectrum_not_vle_zero {T : Type*} [CommRing T] [TopologicalSpace T]
    [IsTopologicalRing T] [T2Space T] (Tp : Subring T) (hopen : IsOpen (Tp : Set T))
    (hb : TopologicalRing.IsBounded (Tp : Set T)) {ϖ : T} (hϖ : ϖ ∈ Tp) (hu : IsUnit ϖ)
    (htn : Tendsto (fun n : ℕ => ϖ ^ n) atTop (𝓝 0)) {e : T} (he : IsIdempotentElem e)
    (he0 : e ≠ 0) :
    ∃ y ∈ ValuativeRel.adicSpectrum Tp, ¬ @ValuativeRel.vle T _ y e 0 := by
  classical
  let S : Submonoid T :=
    { carrier := {x | ∃ a ∈ Tp, ∃ k : ℕ, x = e ^ k * (1 - ϖ * a)}
      one_mem' := ⟨0, Tp.zero_mem, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, k, rfl⟩ ⟨b, hb', l, rfl⟩
        exact ⟨a + b - ϖ * a * b,
          Tp.sub_mem (Tp.add_mem ha hb') (Tp.mul_mem (Tp.mul_mem hϖ ha) hb'), k + l, by ring⟩ }
  have hS0 : Disjoint ((⊥ : Ideal T) : Set T) S := by
    rw [Set.disjoint_left]
    rintro x hx ⟨a, ha, k, rfl⟩
    have h0 : e ^ k * (1 - ϖ * a) = 0 := (Submodule.mem_bot T).1 hx
    apply he0
    apply eq_zero_of_eq_mul hb htn ha
    have h1 : e ^ (k + 1) * (1 - ϖ * a) = 0 := by rw [pow_succ', mul_assoc, h0, mul_zero]
    rw [he.pow_succ_eq k] at h1
    linear_combination h1
  obtain ⟨P, hP, -, hPS⟩ := Ideal.exists_le_prime_disjoint ⊥ S hS0
  have hPS' : ∀ x ∈ S, x ∉ P := fun x hx hxP => Set.disjoint_left.1 hPS hxP hx
  have heP : e ∉ P := hPS' e ⟨0, Tp.zero_mem, 1, by simp⟩
  have h1P : ∀ a ∈ Tp, 1 - ϖ * a ∉ P := fun a ha => hPS' _ ⟨a, ha, 0, by simp⟩
  have hϖP : ϖ ∉ P := fun h => hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)
  let K := FractionRing (T ⧸ P)
  let f : T →+* K := (algebraMap (T ⧸ P) K).comp (Ideal.Quotient.mk P)
  have hf : ∀ x, f x = 0 ↔ x ∈ P := by
    intro x
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact (injective_iff_map_eq_zero' _).1 (IsFractionRing.injective (T ⧸ P) K) _
  have hfTp : ∀ x ∈ Tp, f x ∈ Tp.map f := fun x hx => Subring.mem_map.2 ⟨x, hx, rfl⟩
  let A : Subring K := Tp.map f
  have hϖA : f ϖ ∈ A := hfTp ϖ hϖ
  obtain ⟨B, hAB, hBn⟩ := Ideal.image_subset_nonunits_valuationSubring
    (Ideal.span {(⟨f ϖ, hϖA⟩ : A)}) (by
      intro htop
      have h1 : (1 : A) ∈ Ideal.span {(⟨f ϖ, hϖA⟩ : A)} := htop ▸ Submodule.mem_top
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h1
      obtain ⟨a, ha, hac⟩ := Subring.mem_map.1 c.2
      apply h1P a ha
      rw [← hf, map_sub, map_one, map_mul, hac]
      have h2 := congrArg Subtype.val hc
      simp only [Subring.coe_mul, OneMemClass.coe_one] at h2
      linear_combination -h2)
  let w := B.valuation
  have hwϖ : w (f ϖ) < 1 := B.mem_nonunits_iff.1 (hBn ⟨_, Ideal.subset_span rfl, rfl⟩)
  have hϖB : f ϖ ∈ B := hAB hϖA
  have hfϖ0 : f ϖ ≠ 0 := fun h => hϖP ((hf ϖ).1 h)
  have hw0 : 0 < w (f ϖ) := (Valuation.pos_iff _).2 hfϖ0
  let Q : Ideal B :=
    { carrier := {b | ∀ n : ℕ, w (b : K) ≤ w (f ϖ) ^ n}
      zero_mem' := fun n => by
        show w 0 ≤ _
        rw [map_zero]
        exact zero_le
      add_mem' := fun {x y} hx hy n => (w.map_add (x : K) y).trans (max_le (hx n) (hy n))
      smul_mem' := fun c x hx n => by
        show w ((c : K) * x) ≤ _
        rw [map_mul]
        exact (mul_le_of_le_one_left zero_le (B.valuation_le_one c)).trans (hx n) }
  have hQ : Q.IsPrime := by
    refine Ideal.isPrime_iff.2 ⟨?_, ?_⟩
    · rw [Ideal.ne_top_iff_one]
      intro h
      have h1 : w 1 ≤ w (f ϖ) ^ 1 := h 1
      rw [map_one, pow_one] at h1
      exact not_le.2 hwϖ h1
    · intro x y hxy
      by_contra! H
      obtain ⟨hx, hy⟩ := H
      change ¬ ∀ n : ℕ, w (x : K) ≤ w (f ϖ) ^ n at hx
      simp only [not_forall, not_le] at hx
      obtain ⟨m, hm⟩ := hx
      apply hy
      intro n
      have h : w ((x : K) * y) ≤ w (f ϖ) ^ (n + m) := hxy (n + m)
      rw [map_mul, pow_add, mul_comm (w x)] at h
      have hx0 : 0 < w (x : K) := lt_of_le_of_lt zero_le hm
      exact le_of_mul_le_mul_right (h.trans (mul_le_mul_right hm.le _)) hx0
  let B' := B.ofPrime Q
  let w' := B'.valuation
  have hBB' : B ≤ B' := B.le_ofPrime Q
  have hBle : ∀ c ∈ B, w' c ≤ 1 := fun c hc => (B'.valuation_le_one_iff c).2 (hBB' hc)
  have hQ' : ∀ b : B, b ∈ Q ↔ w' (b : K) < 1 := by
    intro b
    rw [← B.idealOfLE_ofPrime Q]
    exact B'.valuation_lt_one_iff _
  have hw'ϖ : w' (f ϖ) = 1 := by
    apply (B.ofPrime_valuation_eq_one_iff_mem_primeCompl Q ⟨f ϖ, hϖB⟩).2
    intro h
    have h2 : w (f ϖ) ≤ w (f ϖ) ^ 2 := h 2
    exact not_lt.2 h2 (pow_lt_self_of_lt_one₀ hw0 hwϖ (by norm_num))
  have hfT : ∀ t : T, w' (f t) ≤ 1 := by
    intro t
    have hlim := htn.mul_const t
    rw [zero_mul] at hlim
    obtain ⟨n, hn⟩ := (hlim.eventually (hopen.mem_nhds Tp.zero_mem)).exists
    have h1 : w' (f (ϖ ^ n * t)) ≤ 1 := hBle _ (hAB (hfTp _ hn))
    rwa [map_mul, map_pow, map_mul, map_pow, hw'ϖ, one_pow, one_mul] at h1
  let M : K → Prop := fun x => w' x < 1
  have hM0 : M 0 := by
    show w' 0 < 1
    rw [map_zero]
    exact zero_lt_one
  have hMadd : ∀ x y, M x → M y → M (x + y) := fun x y hx hy => w'.map_add_lt hx hy
  have hMmul : ∀ c x, w' c ≤ 1 → M x → M (c * x) := fun c x hc hx => by
    show w' (c * x) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hc) hx
  have hcof : ∀ z : K, ¬ M z → ∃ n : ℕ, w (f ϖ) ^ n < w z := by
    intro z hz
    by_contra! H
    have hzB : z ∈ B := (B.valuation_le_one_iff z).1 ((H 0).trans_eq (pow_zero _))
    exact hz ((hQ' ⟨z, hzB⟩).1 H)
  have hL1 : ∀ a b : T, w (f a) ≤ w (f b) → ∃ c ∈ B, M (f a - c * f b) := by
    intro a b h
    by_cases hb0 : f b = 0
    · refine ⟨0, B.zero_mem, ?_⟩
      rw [hb0, map_zero] at h
      have ha0 : f a = 0 := (Valuation.zero_iff _).1 (le_antisymm h zero_le)
      rw [ha0, zero_mul, sub_zero]
      exact hM0
    · refine ⟨f a / f b, (B.valuation_le_one_iff _).1 ?_, ?_⟩
      · rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 hb0)]
        exact h
      · rw [div_mul_cancel₀ _ hb0, sub_self]
        exact hM0
  refine ⟨
    { vle := fun a b => ∃ c ∈ B, M (f a - c * f b)
      vle_total := by
        intro a b
        rcases le_total (w (f a)) (w (f b)) with h | h
        · exact Or.inl (hL1 _ _ h)
        · exact Or.inr (hL1 _ _ h)
      vle_trans := by
        intro z y x h1 h2
        obtain ⟨c, hc, h1⟩ := h1
        obtain ⟨d, hd, h2⟩ := h2
        refine ⟨c * d, mul_mem hc hd, ?_⟩
        have h3 := hMadd _ _ h1 (hMmul c _ (hBle c hc) h2)
        convert h3 using 1
        ring
      vle_add := by
        intro x y z h1 h2
        obtain ⟨c, hc, h1⟩ := h1
        obtain ⟨d, hd, h2⟩ := h2
        refine ⟨c + d, add_mem hc hd, ?_⟩
        convert hMadd _ _ h1 h2 using 1
        rw [map_add]
        ring
      mul_vle_mul_left := by
        intro x y h z
        obtain ⟨c, hc, h⟩ := h
        refine ⟨c, hc, ?_⟩
        convert hMmul (f z) _ (hfT z) h using 1
        rw [map_mul, map_mul]
        ring
      vle_mul_cancel := by
        intro x y z hz h
        obtain ⟨c, hc, h⟩ := h
        have hz' : ¬ M (f z) := fun hM =>
          hz ⟨0, B.zero_mem, by rw [map_zero, mul_zero, sub_zero]; exact hM⟩
        have hz1 : w' (f z) = 1 := le_antisymm (hfT z) (not_lt.1 hz')
        have hz0 : f z ≠ 0 := fun h0 => by
          rw [h0, map_zero] at hz1
          exact zero_ne_one hz1
        refine ⟨c, hc, ?_⟩
        have h3 := hMmul (f z)⁻¹ _ (by rw [map_inv₀, hz1, inv_one]) h
        convert h3 using 1
        have h4 : f x * f z - c * (f y * f z) = (f x - c * f y) * f z := by ring
        rw [map_mul, map_mul, h4, mul_comm (f z)⁻¹, mul_assoc, mul_inv_cancel₀ hz0, mul_one]
      not_vle_one_zero := by
        rintro ⟨c, -, h⟩
        rw [map_one, map_zero, mul_zero, sub_zero] at h
        exact lt_irrefl _ (h.trans_eq (map_one w').symm)
      vle_mul_comm := by
        intro x y
        refine ⟨1, B.one_mem, ?_⟩
        rw [map_mul, map_mul, one_mul, mul_comm, sub_self]
        exact hM0 }, ⟨?_, ?_⟩, ?_⟩
  ·
    intro b
    rw [isOpen_iff_forall_mem_open]
    intro a ha
    change ¬ ∃ c ∈ B, M (f b - c * f a) at ha
    by_cases hb : M (f b)
    · exact absurd ⟨0, B.zero_mem, by rw [zero_mul, sub_zero]; exact hb⟩ ha
    obtain ⟨n, hn⟩ := hcof _ hb
    have hfb0 : f b ≠ 0 := fun h => hb (by rw [h]; exact hM0)
    refine ⟨{z | (↑hu.unit⁻¹ : T) ^ n * (z - a) ∈ Tp}, ?_, ?_, ?_⟩
    · intro z hz hvz
      change ∃ c ∈ B, M (f b - c * f z) at hvz
      obtain ⟨c, hc, h⟩ := hvz
      apply ha
      obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Tp, z = a + ϖ ^ n * t := by
        refine ⟨_, hz, ?_⟩
        rw [← mul_assoc, ← mul_pow, hu.mul_val_inv, one_pow, one_mul]
        ring
      set r := c * f (ϖ ^ n * t) / f b with hr_def
      have hr : w r < 1 := by
        rw [hr_def, map_div₀, div_lt_one₀ ((Valuation.pos_iff _).2 hfb0)]
        simp only [map_mul, map_pow]
        have h1 : w c ≤ 1 := (B.valuation_le_one_iff c).2 hc
        have h2 : w (f t) ≤ 1 := (B.valuation_le_one_iff _).2 (hAB (hfTp t ht))
        calc w c * (w (f ϖ) ^ n * w (f t)) ≤ 1 * (w (f ϖ) ^ n * 1) :=
              mul_le_mul' h1 (mul_le_mul' le_rfl h2)
          _ = w (f ϖ) ^ n := by rw [one_mul, mul_one]
          _ < w (f b) := hn
      have hu1 : w (1 - r) = 1 := w.map_one_sub_of_lt hr
      have hu0 : 1 - r ≠ 0 := fun h0 => by
        rw [h0, map_zero] at hu1
        exact zero_ne_one hu1
      refine ⟨c / (1 - r), (B.valuation_le_one_iff _).1 ?_, ?_⟩
      · rw [map_div₀, hu1, div_one]
        exact (B.valuation_le_one_iff c).2 hc
      · have hinv : w' (1 - r)⁻¹ ≤ 1 :=
          hBle _ ((B.valuation_le_one_iff _).1 (by rw [map_inv₀, hu1, inv_one]))
        have h3 := hMmul _ _ hinv h
        rw [map_add] at h3
        rw [hr_def] at hu0 h3 ⊢
        rwa [sub_div_one_sub_mul hfb0 hu0]
    · exact hopen.preimage (continuous_const.mul (continuous_id.sub continuous_const))
    · show _ ∈ Tp
      rw [sub_self, mul_zero]
      exact Tp.zero_mem
  · intro t ht
    exact ⟨f t, hAB (hfTp t ht), by rw [map_one, mul_one, sub_self]; exact hM0⟩
  · rintro ⟨c, -, h⟩
    have hfe : f e = 1 :=
      (IsIdempotentElem.iff_eq_zero_or_one.1 (he.map f)).resolve_left
        fun h0 => heP ((hf e).1 h0)
    rw [map_zero, mul_zero, sub_zero, hfe] at h
    exact lt_irrefl _ (h.trans_eq (map_one w').symm)

/-- An injective linear map is almost injective for every ideal. -/
theorem isAlmostInjective_of_injective {M N : Type*} [AddCommGroup M] [Module ℤ_[2] M]
    [AddCommGroup N] [Module ℤ_[2] N] (m : Ideal ℤ_[2]) {f : M →ₗ[ℤ_[2]] N}
    (hf : Function.Injective f) : f.IsAlmostInjective m := by
  intro a _ x hx
  rw [LinearMap.mem_ker, ← map_zero f] at hx
  rw [hf hx, smul_zero]

end PrepWitness

open Filter PrepWitness in
/-- `Spa(ℚ_[2] × ℚ_[2], ℤ_[2] × ℤ_[2])` consists of two points, one per factor; the ideal
`I = ((1, 0))` cuts out the point of the second factor, `Z = V(I) = Spa(ℚ_[2], ℤ_[2]) ≠ X`, and
the second projection `(ℚ_[2] × ℚ_[2], ℤ_[2] × ℤ_[2]) → (ℚ_[2], ℤ_[2])` (not injective, not the
identity) is its Zariski closed embedding over `V = ℤ_[2]`. The universal property uses that a
continuous map `ψ` to a complete Huber pair whose `Spa` lands in `Z` kills the idempotent
`(1, 0)`: otherwise some point of `Spa(T, T⁺)` sees `ψ(1, 0)`
(`exists_mem_adicSpectrum_not_vle_zero`, with `ϖ = 2`).
Catalogue: nt-def-zariski-closed-embedding. -/
theorem snd_padic_two_prepWitness :
    AlgHom.IsZariskiClosedEmbedding
      (Ideal.span {((1 : ℚ_[2]), (0 : ℚ_[2]))}) prodPlus (PadicInt.subring 2)
      (AlgHom.snd ℤ_[2] ℚ_[2] ℚ_[2]) where
  continuous := continuous_snd
  map_plus := fun _ hx => hx.2
  isRingOfIntegralElements := isRingOfIntegralElements_padicInt_two
  bounded := isBounded_padicInt_two
  vanish := fun y _ x hx => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    have h0 : AlgHom.snd ℤ_[2] ℚ_[2] ℚ_[2] (c * ((1 : ℚ_[2]), (0 : ℚ_[2]))) = 0 := by simp
    rw [h0]
    exact @ValuativeRel.vle_refl ℚ_[2] _ y 0
  universal := by
    intro T _ _ _ _ _ _ _ Tp hTp hTb ψ hψ hψp hvan
    have he : ψ ((1 : ℚ_[2]), (0 : ℚ_[2])) = 0 := by
      by_contra h
      have hϖ : ψ 2 ∈ Tp := hψp 2 (by
        have h2 := prodPlus.add_mem prodPlus.one_mem prodPlus.one_mem
        rwa [one_add_one_eq_two] at h2)
      have htn : Tendsto (fun n : ℕ => ψ 2 ^ n) atTop (𝓝 0) := by
        have := (hψ.tendsto 0).comp tendsto_two_pow_prod
        rw [map_zero] at this
        refine this.congr fun n => ?_
        simp
      have hid : IsIdempotentElem (ψ ((1 : ℚ_[2]), (0 : ℚ_[2]))) :=
        IsIdempotentElem.map (by ext <;> simp) ψ
      obtain ⟨y, hy, hne⟩ := exists_mem_adicSpectrum_not_vle_zero Tp hTp.1 hTb hϖ
        (isUnit_two_prod.map ψ) htn hid h
      exact hne (hvan y hy _ (Ideal.subset_span rfl))
    have hkey : ∀ a b : ℚ_[2], ψ (a, b) = ψ (b, b) := by
      intro a b
      have h : ((a, b) : ℚ_[2] × ℚ_[2]) = (b, b) + (a - b, a - b) * (1, 0) := by
        ext <;> simp
      rw [h, map_add, map_mul, he, mul_zero, add_zero]
    let χ : ℚ_[2] →ₐ[ℤ_[2]] T :=
      ψ.comp ((AlgHom.id ℤ_[2] ℚ_[2]).prod (AlgHom.id ℤ_[2] ℚ_[2]))
    have hχ : ∀ s, χ s = ψ (s, s) := fun _ => rfl
    refine ⟨χ, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact hψ.comp (continuous_id.prodMk continuous_id)
    · intro s hs
      rw [hχ]
      exact hψp _ ⟨hs, hs⟩
    · ext ⟨a, b⟩
      rw [AlgHom.comp_apply, hχ, hkey a b]
      rfl
    · rintro χ' ⟨-, -, hc⟩
      ext s
      rw [hχ, ← hc]
      rfl

open PrepWitness in
/-- The Sierpiński space with its closed point `Z = {False}` and `U = X \ Z = {True}` is a good
triple for the sheaf of continuous `ℤ_[2]`-valued functions and the maximal ideal `m ≠ 0` of
`ℤ_[2]`: restriction from `X` to `X \ Z` is an isomorphism (every continuous function on `X \ Z`
extends uniquely across `Z`) and restriction from `X \ Z` to `U` is injective.
Catalogue: nt-def-good-triple-x-z-u-for-a-perfectoid-space. -/
theorem isGoodTriple_sierpinski_prepWitness :
    (contFun sierpinski).IsGoodTriple (IsLocalRing.maximalIdeal ℤ_[2]) closedPt openPt where
  isCompact := by
    show IsCompact ({True} : Set Prop)
    exact isCompact_singleton
  le_compl := by
    intro x hx
    show x ∈ ((closedPt : Set sierpinski)ᶜ)
    exact fun h => h hx
  almostInjective_compl :=
    isAlmostInjective_of_injective _ (contFun_map_injective _ true_mem_compl)
  almostSurjective_compl := by
    intro a _ (g : C(closedPt.compl, ℤ_[2]))
    refine ⟨a • ContinuousMap.const _ (g ⟨True, true_mem_compl⟩), ?_⟩
    refine ContinuousMap.ext fun x => ?_
    show a • g ⟨True, true_mem_compl⟩ = a • g x
    rw [contFun_eq_true true_mem_compl g x]
  almostInjective_open :=
    isAlmostInjective_of_injective _
      (contFun_map_injective _ (Set.mem_singleton True))

end ZariskiClosedSanity
