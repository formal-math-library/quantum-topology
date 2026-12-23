import Canon.Lemmas.ComplementaryLemmas.HarishChandraPair.Adjoint
import Canon.Lemmas.ComplementaryLemmas.HarishChandraPair.Finite
import Canon.Lemmas.ComplementaryLemmas.HarishChandraPair.HopfAlgebra
import Canon.Lemmas.ComplementaryLemmas.HarishChandraPair.Matrix
import Canon.Lemmas.ComplementaryLemmas.HarishChandraPair.Orthogonal
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Exponential
import Canon.RepresentationTheory.Lie.HarishChandraPair
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace ComplementaryLemmas.HarishChandraPairSanity

open Module Matrix LieAlgebra LieAlgebra.HarishChandraPair
open ComplementaryLemmas.HarishChandraPair (adjointModule ofFinite gkModuleOfFinite ofMatrix)

attribute [local instance 100] LieRing.ofAssociativeRing

section General

variable {k g : Type*} [Field k] [LieRing g] [LieAlgebra k g]

/-- Degenerate case: `exp(ad 0) = 1`. Catches a series that does not start at `n = 0`.
Catalogue: rt-def-harish-chandra-pair. -/
theorem expAd_zero : expAdNilpotent k g 0 = 1 := by
  rcases subsingleton_or_nontrivial g with hg | hg
  · ext x; exact Subsingleton.elim _ _
  · simp [expAdNilpotent]

variable (k g) in
/-- The pair `(𝔤, 1)` with `𝔨 = 0`. -/
noncomputable abbrev trivialPair : HarishChandraPair k g Unit :=
  ComplementaryLemmas.HarishChandraPair.trivial k g

/-- Degenerate case: the flag variety `borelSubalgebras` of a solvable Lie algebra is the single
point `{𝔤}`. Catalogue: rt-def-harish-chandra-pair. -/
theorem flagVariety_eq_of_isSolvable [IsAlgClosed k] [IsSolvable g] : borelSubalgebras k g = {⊤} := by
  have htop : IsSolvable (⊤ : LieSubalgebra k g) :=
    (solvable_iff_equiv_solvable LieSubalgebra.topEquiv).mpr ‹_›
  ext b
  simp only [borelSubalgebras, Set.mem_ofPred_eq, Set.mem_singleton_iff, LieSubalgebra.IsBorel]
  refine ⟨fun hb => le_antisymm le_top (hb.2 htop le_top), ?_⟩
  rintro rfl
  exact ⟨htop, fun _ _ _ => le_top⟩

/-- Degenerate case: for solvable `𝔤` the trivial group has finitely many (one) orbits on `X`.
Catches a `FiniteOrbits` over the minimal solvable subalgebras or over all solvable
subalgebras. Catalogue: rt-def-harish-chandra-pair. -/
theorem finiteOrbits_trivialPair [IsAlgClosed k] [IsSolvable g] :
    (trivialPair k g).FiniteOrbits := by
  refine ⟨fun _ => Subgroup.one_mem _, {⊤}, Set.finite_singleton _, fun b hb => ⟨⊤, rfl, (), ?_⟩⟩
  rw [flagVariety_eq_of_isSolvable, Set.mem_singleton_iff] at hb
  subst hb
  exact (Submodule.map_id _).symm

/-- For `K = 1` the `K`-orbits on `X` are points, so `FiniteOrbits` (through its orbit clause)
forces the flag variety `borelSubalgebras` to be finite. Catches a `FiniteOrbits` without the
orbit clause or over the minimal solvable subalgebras.
Catalogue: rt-def-harish-chandra-pair. -/
theorem finite_flagVariety_of_finiteOrbits_trivialPair [IsAlgClosed k]
    (h : (trivialPair k g).FiniteOrbits) : (borelSubalgebras k g).Finite := by
  obtain ⟨-, S, hS, hcov⟩ := h
  refine hS.subset fun b hb => ?_
  obtain ⟨s, hs, _, hbs⟩ := hcov b hb
  have hb' : b = s := LieSubalgebra.toSubmodule_injective (hbs.trans (Submodule.map_id _))
  exact hb' ▸ hs

/-- Non-instance: on a non-abelian Lie algebra, `𝔨 = 0` is the fixed algebra of no involution.
Catches `𝔨` as the `(-1)`-eigenspace and a dropped `σ² = 1`.
Catalogue: rt-def-involutive-harish-chandra-pair. -/
theorem not_isInvolutive_of_lieAlgebra_eq_bot [CharZero k] {K : Type*} [Group K]
    (P : HarishChandraPair k g K) (hP : P.lieAlgebra = ⊥) (hg : ∃ x y : g, ⁅x, y⁆ ≠ 0) :
    ¬ P.IsInvolutive := by
  rintro ⟨-, σ, hσ, hfix⟩
  have hneg : ∀ x, σ x = -x := fun x => by
    have h1 : x + σ x ∈ P.lieAlgebra := (hfix _).2 (by rw [map_add, hσ, add_comm])
    rw [hP, LieSubalgebra.mem_bot] at h1
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact h1
  obtain ⟨x, y, hxy⟩ := hg
  have h2 : ⁅x, y⁆ = -⁅x, y⁆ := by
    rw [← hneg, LieHom.map_lie, hneg, hneg, neg_lie, lie_neg, neg_neg]
  have h3 : (2 : k) • ⁅x, y⁆ = 0 := by rw [two_smul]; nth_rw 2 [h2]; exact add_neg_cancel _
  exact hxy ((smul_eq_zero.mp h3).resolve_left two_ne_zero)

/-- Agreement with Mathlib: `expAdNilpotent` is `IsNilpotent.exp` of `ad x` (characteristic zero).
Catches a series without the `1/n!` factors. Catalogue: rt-def-harish-chandra-pair. -/
theorem expAd_eq_isNilpotent_exp [CharZero k] [Module ℚ (Module.End k g)]
    [IsScalarTower ℚ k (Module.End k g)] (x : g) :
    expAdNilpotent k g x = IsNilpotent.exp (ad k g x) := by
  rw [expAdNilpotent, IsNilpotent.exp]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Rat.cast_natCast (α := k), ← Rat.cast_inv, ← Rat.smul_one_eq_cast, smul_assoc, one_smul]

variable {K : Type*} [Group K] {P : HarishChandraPair k g K}
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule g V] [LieModule k g V]

/-- A finite-dimensional `(𝔤, K)`-module is a Harish-Chandra module. Catches an `fg`
clause that is not implied by finite dimension. Catalogue: rt-def-harish-chandra-module. -/
theorem exists_harishChandraModule_of_finiteDimensional [FiniteDimensional k V]
    (M : P.GKModule V) : ∃ H : P.HarishChandraModule V, H.toGKModule = M := by
  refine ⟨{ toGKModule := M
            fg := ⟨_, Set.finite_range (Module.finBasis k V), ?_⟩
            zFinite := fun _ => inferInstance }, rfl⟩
  rw [eq_top_iff]
  intro v _
  have hv : v ∈ Submodule.span k (Set.range (Module.finBasis k V)) := by
    rw [(Module.finBasis k V).span_eq]; trivial
  exact LieSubmodule.submodule_span_le_lieSpan hv

/-- Finite generation over `U(𝔤)`: a Harish-Chandra module with trivial `𝔤`-action is
finite-dimensional. Catches an `fg` clause that only asks for a finite set.
Catalogue: rt-def-harish-chandra-module. -/
theorem finiteDimensional_of_isTrivial [LieModule.IsTrivial g V] (H : P.HarishChandraModule V) :
    FiniteDimensional k V := by
  obtain ⟨S, hS, htop⟩ := H.fg
  let N : LieSubmodule k g V :=
    { Submodule.span k S with
      lie_mem := fun {x m} _ => by rw [trivial_lie_zero]; exact (Submodule.span k S).zero_mem }
  have h : ∀ v : V, v ∈ Submodule.span k S := fun v => by
    have hv : v ∈ LieSubmodule.lieSpan k g S := by rw [htop]; exact LieSubmodule.mem_top v
    exact (LieSubmodule.lieSpan_le (N := N)).mpr Submodule.subset_span hv
  exact ⟨⟨hS.toFinset, by rw [hS.coe_toFinset]; exact eq_top_iff.mpr fun v _ => h v⟩⟩

/-- The Lie algebra of a finite group is zero. Catches a pair whose `𝔨` is not the Lie algebra of
`K`.
Catalogue: rt-def-harish-chandra-pair. -/
theorem lieAlgebra_eq_bot_of_finite [Finite K] (P : HarishChandraPair k g K) : P.lieAlgebra = ⊥ :=
  ComplementaryLemmas.HarishChandraPair.lieAlgebra_eq_bot P

/-- The derivative of `Ad` is `ad`: if `K` acts trivially on `𝔤` then `𝔨` is central. Catches a pair
without this law. Catalogue: rt-def-harish-chandra-pair. -/
theorem lie_eq_zero_of_Ad_eq_one (P : HarishChandraPair k g K) (h : ∀ κ, P.Ad κ = 1) {x : g}
    (hx : x ∈ P.lieAlgebra) (y : g) : ⁅x, y⁆ = 0 := by
  by_contra hxy
  obtain ⟨ℓ, hℓ, hd⟩ := P.exists_hasDerivative _ hxy
  obtain ⟨ξ, hξ⟩ := P.lieEquiv.surjective ⟨x, hx⟩
  obtain ⟨f, hf, hf'⟩ := hd y
  have hf₁ : f = algebraMap k P.regular.Ring (ℓ y) := RegularFunctions.Ring.ext fun κ => by
    simp [hf, h]
  have h₁ := hf' ξ
  rw [hf₁, RegularFunctions.toForm_algebraMap] at h₁
  refine hℓ (h₁.trans ?_).symm
  exact congrArg (fun z : P.lieAlgebra => ℓ ⁅(z : g), y⁆) hξ

/-- The adjoint actions of `𝔤` and `K` make `𝔤` a `(𝔤, K)`-module. Catches an action of `K`
that does not preserve the bracket, and a compatibility law with `Ad(κ⁻¹)`.
Catalogue: rt-not-harish-chandra-pair. -/
theorem exists_gkModule_adjoint [FiniteDimensional k g] (P : HarishChandraPair k g K) :
    ∃ M : P.GKModule g, ∀ κ, M.rep κ = (P.Ad κ : Module.End k g) :=
  ⟨adjointModule P, fun _ => rfl⟩

/-- The derivative of the action of `K` is the action of `𝔨`: if `K` acts trivially on a
`(𝔤, K)`-module then so does `𝔨`. Catches a module without this law.
Catalogue: rt-not-harish-chandra-pair. -/
theorem lie_eq_zero_of_rep_eq_one (M : P.GKModule V) (h : M.rep = 1) {x : g}
    (hx : x ∈ P.lieAlgebra) (v : V) : ⁅x, v⁆ = 0 := by
  obtain ⟨ξ, hξ⟩ := P.lieEquiv.surjective ⟨x, hx⟩
  have h₁ := M.isAlgebraic.derivative_eq_zero (v := v) (fun κ => by rw [h]; rfl) ξ
  exact (congrArg (fun z : P.lieAlgebra => ⁅(z : g), v⁆) hξ).symm.trans h₁

/-- Degenerate case: for `N = 1`, `𝔫 = 0`, every `𝔤`-module is a
`(𝔤, N)`-module with the trivial action. Catches a `GNModule` that excludes the trivial group.
Catalogue: rt-def-module-2. -/
theorem nonempty_gnModule_trivialPair : Nonempty ((trivialPair k g).GNModule V) :=
  ⟨{ toGKModule := gkModuleOfFinite 1 fun _ _ _ => rfl
     locallyNilpotent := fun x hx v => ⟨1, by rw [(LieSubalgebra.mem_bot x).1 hx]; simp⟩ }⟩

end General

section InfinitesimalCharacter

/-- Miličić's `Mf_g(U_θ, K)` consists of `U_θ`-modules: on a module with infinitesimal character
`χ_λ`, every central `z` in the kernel of `χ_λ` acts by `0`. Catches a shifted character `χ_{λ-ρ}`. Catalogue: rt-def-harish-chandra-module. -/
theorem smul_eq_zero_of_mem_kernel {k g : Type*} [Field k] [CharZero k] [LieRing g]
    [LieAlgebra k g] [IsKilling k g] [FiniteDimensional k g] (H : LieSubalgebra k g)
    [H.IsCartanSubalgebra] [LieModule.IsTriangularizable k H g]
    (b : (IsKilling.rootSystem H).Base)
    {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule g V] [LieModule k g V]
    (l : Dual k H) (h : LieModule.HasInfinitesimalCharacter k g H b V l)
    (z : Subalgebra.center k (UniversalEnvelopingAlgebra k g))
    (hz : z ∈ IsKilling.infinitesimalCharacterKernel H b l) (v : V) :
    UniversalEnvelopingAlgebra.lift k (LieModule.toEnd k g V) z v = 0 := by
  rw [h z v]
  have hz' : IsKilling.infinitesimalCharacter H b l z = 0 := hz
  rw [hz', zero_smul]

/-- A nonzero module has at most one infinitesimal character. Catches a predicate that does not
pin the action of `Z(𝔤)` down. Catalogue: rt-def-harish-chandra-module. -/
theorem infinitesimalCharacter_eq_of_hasInfinitesimalCharacter {k g : Type*} [Field k]
    [CharZero k] [LieRing g] [LieAlgebra k g] [IsKilling k g] [FiniteDimensional k g]
    (H : LieSubalgebra k g) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable k H g]
    (b : (IsKilling.rootSystem H).Base)
    {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule g V] [LieModule k g V]
    [Nontrivial V] {l l' : Dual k H} (h : LieModule.HasInfinitesimalCharacter k g H b V l)
    (h' : LieModule.HasInfinitesimalCharacter k g H b V l') :
    IsKilling.infinitesimalCharacter H b l = IsKilling.infinitesimalCharacter H b l' := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  funext z
  exact smul_left_injective k hv ((h z v).symm.trans (h' z v))

end InfinitesimalCharacter

section Abelian

/-- `ℂ` as a one-dimensional abelian Lie algebra, with the group `{±1}` acting by signs (not
inner). -/
noncomputable def signPair : HarishChandraPair ℂ ℂ ℤˣ :=
  ofFinite (Units.map (Int.castRingHom (Module.End ℂ ℂ)).toMonoidHom) fun _ _ _ => by
    simp [Ring.lie_def, mul_comm]

/-- Degenerate case: `Int(ℂ) = 1` for the abelian `ℂ`. Catches `Int(𝔤) = GL(𝔤)`.
Catalogue: rt-def-harish-chandra-pair. -/
theorem innerAutomorphisms_complex : innerAutomorphisms ℂ ℂ = ⊥ := by
  rw [eq_bot_iff, innerAutomorphisms, Subgroup.closure_le]
  rintro u ⟨x, -, hu⟩
  have hx : ad ℂ ℂ x = 0 := by ext; simp [Ring.lie_def]
  rw [Subgroup.coe_bot, Set.mem_singleton_iff]
  ext1
  rw [hu, expAdNilpotent, hx]
  simp

/-- Signs are not inner on `ℂ`. Catches `Int(𝔤) = GL(𝔤)`.
Catalogue: rt-def-harish-chandra-pair. -/
theorem signPair_not_inner : ¬ ∀ κ, signPair.Ad κ ∈ innerAutomorphisms ℂ ℂ := by
  intro h
  have h2 := h (-1)
  rw [innerAutomorphisms_complex, Subgroup.mem_bot] at h2
  have := congrArg (fun u : (Module.End ℂ ℂ)ˣ => (u : Module.End ℂ ℂ) 1) h2
  norm_num [signPair, ofFinite] at this

/-- Non-instance: signs acting on the abelian `ℂ` (not by inner automorphisms) do not form a
Harish-Chandra pair in Miličić's sense, although the flag variety is a point. Catches a
`FiniteOrbits` without `Ad(K) ≤ Int(𝔤)` and `Int(𝔤) = GL(𝔤)`.
Catalogue: rt-def-harish-chandra-pair. -/
theorem not_finiteOrbits_signPair : ¬ signPair.FiniteOrbits :=
  fun h => signPair_not_inner h.1

/-- Non-instance: the pair of signs is not involutive (its action is not inner). Catches
`Int(𝔤) = GL(𝔤)`. Catalogue: rt-def-involutive-harish-chandra-pair. -/
theorem not_isInvolutive_signPair : ¬ signPair.IsInvolutive :=
  fun h => signPair_not_inner h.1

/-- Degenerate case: `𝔨 = 0` in the abelian `ℂ` is the fixed algebra of the involution `-1`.
Catches an `IsInvolutive` that forbids `𝔨 = 0` outright.
Catalogue: rt-def-involutive-harish-chandra-pair. -/
theorem isInvolutive_trivialPair_complex : (trivialPair ℂ ℂ).IsInvolutive := by
  refine ⟨fun _ => Subgroup.one_mem _, ⟨{ toLinearMap := -LinearMap.id, map_lie' := ?_ },
    fun x => neg_neg x, fun x => ?_⟩⟩
  · intro x y; simp [Ring.lie_def, mul_comm]
  · show x ∈ (⊥ : LieSubalgebra ℂ ℂ) ↔ -x = x
    rw [LieSubalgebra.mem_bot]
    constructor
    · rintro rfl; simp
    · exact fun h => self_eq_neg.mp h.symm

/-- The module `ℂ` of the pair of signs with `K` acting trivially. -/
noncomputable def signTrivialGKModule : signPair.GKModule ℂ :=
  gkModuleOfFinite 1 fun _ _ _ => by simp [Ring.lie_def, mul_comm]

/-- The adjoint module `ℂ` of the pair of signs. -/
noncomputable def signAdjointGKModule : signPair.GKModule ℂ :=
  adjointModule signPair

/-- Non-instance: `id : ℂ → ℂ` commutes with `𝔤` but not with `K` (`κ = -1`), so it is not a
morphism from the trivial-`K` module to the adjoint one. Catches an `IsHom` without
`K`-equivariance. Catalogue: rt-def-harish-chandra-module. -/
theorem not_isHom_id_sign :
    (∀ x v : ℂ, (LinearMap.id : ℂ →ₗ[ℂ] ℂ) ⁅x, v⁆ = ⁅x, (LinearMap.id : ℂ →ₗ[ℂ] ℂ) v⁆) ∧
      ¬ signTrivialGKModule.IsHom signAdjointGKModule LinearMap.id := by
  refine ⟨fun _ _ => rfl, fun h => ?_⟩
  have := h.2 (-1) 1
  norm_num [signTrivialGKModule, signAdjointGKModule, signPair, ofFinite, gkModuleOfFinite,
    adjointModule] at this

end Abelian

section GL2

/-- `𝔤𝔩₂(ℂ)`. -/
abbrev gl2 := Matrix (Fin 2) (Fin 2) ℂ

/-- The nilpotent `e = E₁₂`. -/
def E12 : gl2 := !![0, 1; 0, 0]

/-- `f = E₂₁`. -/
def E21 : gl2 := !![0, 0; 1, 0]

theorem ad_E12_pow_three : ad ℂ gl2 E12 ^ 3 = 0 := LinearMap.ext fun X => by
  rw [pow_three, Matrix.eta_fin_two X]
  ext i j; fin_cases i <;> fin_cases j <;> simp [E12, Ring.lie_def]

theorem nilpotencyClass_ad_E12 : nilpotencyClass (ad ℂ gl2 E12) = 3 := by
  refine nilpotencyClass_eq_succ_iff.mpr ⟨ad_E12_pow_three, fun h => ?_⟩
  have := congrArg (fun f : Module.End ℂ gl2 => f E21 0 1) h
  norm_num [E12, E21, Ring.lie_def, pow_two] at this

/-- `exp(ad e) = Ad(exp e)`, i.e. `exp(ad e) X = (1 + e) X (1 - e)`. Catches a series
without the `1/n!` factors. Catalogue: rt-def-harish-chandra-pair. -/
theorem expAd_E12 (X : gl2) : expAdNilpotent ℂ gl2 E12 X = (1 + E12) * X * (1 - E12) := by
  rw [expAdNilpotent, nilpotencyClass_ad_E12, Matrix.eta_fin_two X, Matrix.one_fin_two]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  ext i j; fin_cases i <;> fin_cases j <;> simp [E12, Ring.lie_def, pow_two] <;> ring

/-- Non-instance: on `𝔤𝔩₂`, the zero subalgebra is the fixed algebra of no involution. Catches
`𝔨` as the `(-1)`-eigenspace and a dropped `σ² = 1`.
Catalogue: rt-def-involutive-harish-chandra-pair. -/
theorem not_isInvolutive_trivialPair_gl2 : ¬ (trivialPair ℂ gl2).IsInvolutive :=
  not_isInvolutive_of_lieAlgebra_eq_bot _ rfl ⟨E12, E21, fun h => by
    have := congrFun (congrFun h 0) 0
    norm_num [E12, E21, Ring.lie_def] at this⟩

/-- `Lie(O(2)) = 𝔰𝔬₂`: it contains the rotation generator and not the nilpotent `e`.
Catches `𝔨 = 0` and `𝔨 = 𝔤`. Catalogue: rt-not-harish-chandra-pair. -/
theorem gl2O2_lieAlgebra : !![0, -1; 1, 0] ∈ gl2O2.lieAlgebra ∧ E12 ∉ gl2O2.lieAlgebra := by
  refine ⟨?_, fun h => ?_⟩
  · show _ ∈ Orthogonal.so (Fin 2) ℂ
    rw [Orthogonal.mem_so]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · change E12 ∈ Orthogonal.so (Fin 2) ℂ at h
    rw [Orthogonal.mem_so] at h
    have := congrFun (congrFun h 1) 0
    simp [E12] at this

/-- `exp(ad x)` is the truncated sum at any `n` with `(ad x)ⁿ = 0`. -/
theorem expAd_eq_sum {k g : Type*} [Field k] [LieRing g] [LieAlgebra k g] {x : g} {n : ℕ}
    (hn : ad k g x ^ n = 0) :
    expAdNilpotent k g x = ∑ j ∈ Finset.range n, (j.factorial : k)⁻¹ • ad k g x ^ j := by
  have hle : nilpotencyClass (ad k g x) ≤ n := Nat.sInf_le hn
  rw [expAdNilpotent]
  refine Finset.sum_subset (Finset.range_subset_range.mpr hle) fun j _ hj => ?_
  rw [Finset.mem_range, not_lt] at hj
  rw [pow_eq_zero_of_le hj (pow_nilpotencyClass ⟨n, hn⟩), smul_zero]

/-- Agreement with `Canon.RepresentationTheory.Lie.AbstractCartan`: for finite-dimensional `𝔤` and
`ad x` nilpotent, `expAdNilpotent` (truncated at the nilpotency class) is `LieAlgebra.expAd`
(truncated at `dim 𝔤 + 1`). Catalogue: rt-def-harish-chandra-pair. -/
theorem expAdNilpotent_eq_expAd {k g : Type*} [Field k] [LieRing g] [LieAlgebra k g]
    [FiniteDimensional k g] {x : g} (hx : IsNilpotent (ad k g x)) :
    expAdNilpotent k g x = LieAlgebra.expAd k g x := by
  obtain ⟨n, hn⟩ := hx
  have hfin : ad k g x ^ finrank k g = 0 := by
    rw [← LinearMap.ker_eq_top, eq_top_iff, ← LinearMap.ker_eq_top.mpr hn]
    exact Module.End.ker_pow_le_ker_pow_finrank _ n
  rw [expAd_eq_sum (pow_eq_zero_of_le (Nat.le_succ _) hfin), LieAlgebra.expAd]

/-- The adjoint `(𝔤, N)`-module `𝔤` of a pair on finite-dimensional `𝔤` whose `𝔫` acts by
nilpotent `ad`: `ρ = Ad`. -/
noncomputable def adjointGNModule {k g : Type*} [Field k] [LieRing g] [LieAlgebra k g]
    [FiniteDimensional k g] {K : Type*} [Group K] (P : HarishChandraPair k g K)
    (hnil : ∀ x ∈ P.lieAlgebra, IsNilpotent (ad k g x)) : P.GNModule g where
  toGKModule := adjointModule P
  locallyNilpotent x hx v := by
    obtain ⟨m, hm⟩ := hnil x hx
    exact ⟨m, by rw [show LieModule.toEnd k g g x = ad k g x from rfl, hm, LinearMap.zero_apply]⟩

/-- The adjoint `(𝔤𝔩₂, O(2))`-module `𝔤𝔩₂`: `O(2)` acting by conjugation. -/
noncomputable def gl2O2AdjointGKModule : gl2O2.GKModule gl2 :=
  adjointModule gl2O2

/-- `O(2)` acts on `𝔤𝔩₂` by conjugation. Catalogue: rt-not-harish-chandra-pair. -/
theorem gl2O2_Ad_apply (κ : orthogonalGroup (Fin 2) ℝ) (X : gl2) :
    (gl2O2.Ad κ : Module.End ℂ gl2) X = RegularFunctions.orthogonalMatrix ℂ (Fin 2) κ * X *
      RegularFunctions.orthogonalMatrix ℂ (Fin 2) κ⁻¹ :=
  (mul_assoc _ _ _).symm

/-- Non-instance: on the adjoint `(𝔤𝔩₂, O(2))`-module, transpose commutes with `O(2)`
(`κᵀ = κ⁻¹`) but not with `𝔤` (`[e, E₁₁]ᵀ ≠ [e, E₁₁ᵀ]`), so it is not a morphism. Catches an
`IsHom` without `𝔤`-equivariance. Catalogue: rt-def-harish-chandra-module. -/
theorem transpose_not_isHom_gl2O2 :
    (∀ κ (v : gl2), (gl2O2AdjointGKModule.rep κ v)ᵀ = gl2O2AdjointGKModule.rep κ vᵀ) ∧
      ¬ gl2O2AdjointGKModule.IsHom gl2O2AdjointGKModule
        (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℂ ℂ).toLinearMap := by
  refine ⟨fun κ v => ?_, fun h => ?_⟩
  · refine (congrArg transpose (gl2O2_Ad_apply κ v)).trans (Eq.trans ?_ (gl2O2_Ad_apply κ _).symm)
    rw [transpose_mul, transpose_mul, RegularFunctions.orthogonalMatrix_inv, transpose_transpose,
      mul_assoc]
  · have := congrFun (congrFun (h.1 !![0, 1; 0, 0] !![1, 0; 0, 0]) 1) 0
    simp [Ring.lie_def, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.mul_apply] at this

/-- Frenkel's pair `(𝔤𝔩₂, O(2))`, `O(2)` acting on `𝔤𝔩₂(ℂ)` by conjugation, `𝔨 = 𝔰𝔬₂(ℂ)`. -/
noncomputable def gl2O2Pair :
    HarishChandraPair ℂ gl2 (Matrix.orthogonalGroup (Fin 2) ℝ) :=
  gl2O2

/-- The adjoint Harish-Chandra module of `(𝔤𝔩₂, O(2))`: finite-dimensional, hence finitely
generated and `Z(𝔤)`-finite. -/
noncomputable def gl2O2AdjointHCModule : gl2O2.HarishChandraModule gl2 where
  toGKModule := gl2O2AdjointGKModule
  fg := ⟨_, Set.finite_range (Module.finBasis ℂ gl2), by
    rw [eq_top_iff]
    intro v _
    have hv : v ∈ Submodule.span ℂ (Set.range (Module.finBasis ℂ gl2)) := by
      rw [(Module.finBasis ℂ gl2).span_eq]; trivial
    exact LieSubmodule.submodule_span_le_lieSpan hv⟩
  zFinite _ := inferInstance

/-- `𝔫 = ℂ e`, the Lie algebra of the upper unitriangular group. -/
def nLie : LieSubalgebra ℂ gl2 :=
  { Submodule.span ℂ {E12} with
    lie_mem' := fun {x y} hx hy => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
      exact (Submodule.span ℂ {E12}).zero_mem }

theorem mem_nLie {x : gl2} : x ∈ nLie ↔ ∃ a : ℂ, a • E12 = x := Submodule.mem_span_singleton

/-- The upper unitriangular group `N = {[[1, t], [0, 1]]} ≅ (ℂ, +)`. -/
def unitri : Multiplicative ℂ →* gl2ˣ where
  toFun t := ⟨!![1, t.toAdd; 0, 1], !![1, -t.toAdd; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' s t := by ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]

/-- Conjugation `X ↦ u X u⁻¹` by a unit of `𝔤𝔩₂`. -/
noncomputable def conjAd : gl2ˣ →* (Module.End ℂ gl2)ˣ := MonoidHom.toHomUnits
  { toFun u := LinearMap.mulLeft ℂ (u : gl2) ∘ₗ LinearMap.mulRight ℂ ((u⁻¹ : gl2ˣ) : gl2)
    map_one' := LinearMap.ext fun X => by simp
    map_mul' u v := LinearMap.ext fun X => by simp [mul_assoc] }

theorem conjAd_apply (u : gl2ˣ) (X : gl2) :
    (conjAd u : Module.End ℂ gl2) X = u * X * ((u⁻¹ : gl2ˣ) : gl2) := by
  simp [conjAd, mul_assoc]

theorem ad_smul_E12_pow_three (c : ℂ) : ad ℂ gl2 (c • E12) ^ 3 = 0 := by
  rw [map_smul, smul_pow, ad_E12_pow_three, smul_zero]

/-- `Ad([[1, c], [0, 1]]) = exp(ad(c e))`. Catches a series without the `1/n!` factors. Catalogue: rt-def-harish-chandra-pair. -/
theorem conjAd_unitri (c : ℂ) :
    (conjAd (unitri (Multiplicative.ofAdd c)) : Module.End ℂ gl2) =
      expAdNilpotent ℂ gl2 (c • E12) := by
  refine LinearMap.ext fun X => ?_
  rw [conjAd_apply, expAd_eq_sum (ad_smul_E12_pow_three c), Matrix.eta_fin_two X]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [unitri, E12, Ring.lie_def, pow_two] <;> ring

/-- The entries of `[[1, t], [0, 1]]` as regular functions of `t`. -/
noncomputable def unitriEntries : Matrix (Fin 2) (Fin 2) (RegularFunctions.additive ℂ).Ring :=
  !![1, RegularFunctions.additiveCoordinate ℂ; 0, 1]

theorem unitriEntries_map (t : Multiplicative ℂ) : unitriEntries.map
    ((RegularFunctions.additive ℂ).eval t) = (Units.coeHom gl2).comp unitri t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitriEntries, unitri, RegularFunctions.additiveCoordinate]

/-- Bernstein's pair `(𝔤𝔩₂, N)`, `N` the upper unitriangular group acting by conjugation,
`𝔫 = ℂ e`. -/
noncomputable def unipotentPair : HarishChandraPair ℂ gl2 (Multiplicative ℂ) :=
  ofMatrix unitriEntries_map fun _ _ h =>
    (RegularFunctions.additiveLieEquiv ℂ).injective (congrFun (congrFun h 0) 1)

/-- The derivative of `[[1, t], [0, 1]]` is `e`. -/
theorem unipotentPair_lieEquiv
    (ξ : HopfAlgebra.PointDerivation ℂ (RegularFunctions.additive ℂ).Ring) :
    (unipotentPair.lieEquiv ξ : gl2) = RegularFunctions.additiveLieEquiv ℂ ξ • E12 := by
  change RegularFunctions.matrixDifferential unitriEntries_map ξ = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unitriEntries, E12, RegularFunctions.additiveLieEquiv_apply,
    HopfAlgebra.PointDerivation.toForm_one]

/-- The Lie algebra of the upper unitriangular group is `ℂ e`.
Catalogue: rt-def-harish-chandra-pair. -/
theorem unipotentPair_lieAlgebra : unipotentPair.lieAlgebra = nLie := by
  ext x
  rw [mem_nLie]
  refine ⟨fun hx => ?_, fun ⟨a, ha⟩ => ?_⟩
  · obtain ⟨ξ, hξ⟩ := unipotentPair.lieEquiv.surjective ⟨x, hx⟩
    exact ⟨_, (unipotentPair_lieEquiv ξ).symm.trans (congrArg Subtype.val hξ)⟩
  · have h := unipotentPair_lieEquiv ((RegularFunctions.additiveLieEquiv ℂ).symm a)
    rw [LieEquiv.apply_symm_apply, ha] at h
    exact h ▸ (unipotentPair.lieEquiv _).2

/-- The adjoint `(𝔤𝔩₂, N)`-module `𝔤𝔩₂`, `N` upper unitriangular: `e` acts nilpotently and
`n = [[1, t], [0, 1]]` acts by conjugation. -/
noncomputable def unipotentAdjointGNModule : unipotentPair.GNModule gl2 :=
  adjointGNModule unipotentPair fun x hx => by
    rw [unipotentPair_lieAlgebra] at hx
    obtain ⟨a, rfl⟩ := mem_nLie.mp hx
    exact ⟨3, ad_smul_E12_pow_three a⟩


section Exponential

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule gl2 V] [LieModule ℂ gl2 V]

/-- The action of `N` on a `(𝔤𝔩₂, N)`-module is algebraic with derivative `e`. -/
theorem isAlgebraic_unipotentPair (M : unipotentPair.GKModule V) :
    (RegularFunctions.additive ℂ).IsAlgebraic M.rep fun ξ =>
      RegularFunctions.additiveLieEquiv ℂ ξ • LieModule.toEnd ℂ gl2 V E12 := by
  have h : (fun ξ => LieModule.toEnd ℂ gl2 V (unipotentPair.lieEquiv ξ)) = fun ξ =>
      RegularFunctions.additiveLieEquiv ℂ ξ • LieModule.toEnd ℂ gl2 V E12 := funext fun ξ =>
    (congrArg _ (unipotentPair_lieEquiv ξ)).trans (map_smul _ _ _)
  exact h ▸ M.isAlgebraic

/-- The group `N` of the matrices `[[1, t], [0, 1]]` acts on a `(𝔤𝔩₂, N)`-module by the
exponential of `t e`. Catches a module whose action of `N` is not the one that integrates the action
of `𝔫`. Catalogue: rt-def-module-2. -/
theorem rep_eq_exp (M : unipotentPair.GKModule V) (t : Multiplicative ℂ) {v : V} {m : ℕ}
    (hm : (LieModule.toEnd ℂ gl2 V E12 ^ m) v = 0) : M.rep t v = ∑ j ∈ Finset.range m,
      (t.toAdd ^ j / (j.factorial : ℂ)) • (LieModule.toEnd ℂ gl2 V E12 ^ j) v := by
  have h := (isAlgebraic_unipotentPair M).apply_eq_sum_additive t (v := v) (m := m)
  simp only [LieEquiv.apply_symm_apply, one_smul] at h
  exact h hm

/-- For unipotent `N` the elements of `𝔫` act locally nilpotently on every `(𝔤, N)`-module: here for
the upper unitriangular matrices. Catalogue: rt-def-module-2. -/
theorem exists_gnModule (M : unipotentPair.GKModule V) :
    ∃ M' : unipotentPair.GNModule V, M'.toGKModule = M := by
  refine ⟨{ toGKModule := M, locallyNilpotent := fun x hx v => ?_ }, rfl⟩
  rw [unipotentPair_lieAlgebra] at hx
  obtain ⟨a, rfl⟩ := mem_nLie.mp hx
  obtain ⟨m, hm, -⟩ := (isAlgebraic_unipotentPair M).exists_apply_eq_sum_additive v
  simp only [LieEquiv.apply_symm_apply, one_smul] at hm
  exact ⟨m, by rw [map_smul, smul_pow, LinearMap.smul_apply, hm, smul_zero]⟩

theorem exists_ad_E12_pow_apply (x : gl2) : ∃ m : ℕ, (ad ℂ gl2 E12 ^ m) x = 0 :=
  ⟨3, by rw [ad_E12_pow_three, LinearMap.zero_apply]⟩

/-- The adjoint action of `N` on `𝔤𝔩₂` is the exponential of `t ad e`.
Catalogue: rt-def-harish-chandra-pair. -/
theorem unipotentPair_Ad (κ : Multiplicative ℂ) (x : gl2) :
    (unipotentPair.Ad κ : Module.End ℂ gl2) x =
      RegularFunctions.expRepresentation (ad ℂ gl2 E12) exists_ad_E12_pow_apply κ x := by
  have h : (ad ℂ gl2 E12 ^ 3) x = 0 := by rw [ad_E12_pow_three, LinearMap.zero_apply]
  exact (rep_eq_exp (adjointModule unipotentPair) κ h).trans
    (RegularFunctions.expRepresentation_apply exists_ad_E12_pow_apply κ h).symm

/-- Test (`M_w`, `L_w` are `(𝔤, N)`-modules): every `𝔤𝔩₂`-module on which `e` acts locally
nilpotently is a `(𝔤𝔩₂, N)`-module, with `[[1, t], [0, 1]]` acting by the exponential of `t e`.
Catches a `GNModule` that excludes genuine unipotent modules. Catalogue: rt-def-module-2. -/
theorem test_gnModule (he : ∀ v : V, ∃ m : ℕ, (LieModule.toEnd ℂ gl2 V E12 ^ m) v = 0) :
    Nonempty (unipotentPair.GNModule V) := by
  have h := RegularFunctions.isAlgebraic_expRepresentation he
  have hV : (fun ξ => LieModule.toEnd ℂ gl2 V (unipotentPair.lieEquiv ξ)) = fun ξ =>
      RegularFunctions.additiveLieEquiv ℂ ξ • LieModule.toEnd ℂ gl2 V E12 := funext fun ξ =>
    (congrArg _ (unipotentPair_lieEquiv ξ)).trans (map_smul _ _ _)
  obtain ⟨M, -⟩ := exists_gnModule (V := V)
    { rep := RegularFunctions.expRepresentation _ he
      locallyFinite := h.locallyFinite
      hasDerivative := (hV ▸ h : unipotentPair.regular.IsAlgebraic _ _).hasDerivative
      rep_lie := fun κ x v => by
        rw [unipotentPair_Ad]
        have hV := RegularFunctions.exists_smul_pow_apply_eq_zero he κ.toAdd
        refine Module.End.bilin_locExp
          (RegularFunctions.exists_smul_pow_apply_eq_zero exists_ad_E12_pow_apply _) hV hV
          (LieModule.toEnd ℂ gl2 V).toLinearMap (fun a v => ?_) x v
        change κ.toAdd • ⁅E12, ⁅a, v⁆⁆ = ⁅κ.toAdd • ⁅E12, a⁆, v⁆ + ⁅a, κ.toAdd • ⁅E12, v⁆⁆
        rw [leibniz_lie, smul_add, smul_lie, lie_smul] }
  exact ⟨M⟩

end Exponential

/-- Non-instance: the standard representation of `O(2)` on the plane is no `(𝔤𝔩₂, O(2))`-module if
`𝔤𝔩₂` acts by zero, although the two actions are compatible: the derivative of the rotations is
not zero. Catches a module whose action of `𝔨` is not the derivative of the action of `K`.
Catalogue: rt-not-harish-chandra-pair. -/
theorem not_exists_gkModule_rotation {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule gl2 V]
    [LieModule ℂ gl2 V] [LieModule.IsTrivial gl2 V] (e : V ≃ₗ[ℂ] (Fin 2 → ℂ)) :
    ¬ ∃ M : gl2O2.GKModule V, ∀ κ v,
      e (M.rep κ v) = RegularFunctions.orthogonalMatrix ℂ (Fin 2) κ *ᵥ e v := by
  rintro ⟨M, hM⟩
  let c := RegularFunctions.orthogonalMatrix ℂ (Fin 2)
  let ρ : Representation ℂ (orthogonalGroup (Fin 2) ℝ) (Fin 2 → ℂ) :=
    { toFun κ := (c κ).mulVecLin
      map_one' := by ext; simp
      map_mul' κ κ' := by ext; simp }
  have hρ := RegularFunctions.isAlgebraic_mulVec
    (RegularFunctions.orthogonalEntries_map ℂ (Fin 2)) ρ fun _ _ => rfl
  obtain ⟨ξ, hξ⟩ := gl2O2.lieEquiv.surjective ⟨_, gl2O2_lieAlgebra.1⟩
  have h := M.isAlgebraic.map_derivative hρ e.toLinearMap hM ξ (e.symm (Pi.single 0 1))
  have hJ : RegularFunctions.matrixDifferential
      (RegularFunctions.orthogonalEntries_map ℂ (Fin 2)) ξ = !![0, -1; 1, 0] :=
    congrArg Subtype.val hξ
  rw [hJ, LieModule.toEnd_apply_apply, trivial_lie_zero, map_zero] at h
  simpa using congrFun h 1

/-- The Weyl element `w = [[0, 1], [1, 0]]` of `GL₂`, its own inverse. -/
def weylUnit : gl2ˣ := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0],
  by ext i j; fin_cases i <;> fin_cases j <;> simp,
  by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- Non-instance: `𝔨 = ℂ e` is not `GL₂`-stable (`w e w⁻¹ = f`), so `GL₂` acting on `𝔤𝔩₂` by
conjugation with `𝔨 = ℂ e` is not a pair. Catches a pair without `Ad(K)`-stability of `𝔨`.
Catalogue: rt-def-harish-chandra-pair. -/
theorem not_exists_pair_conjAd_nLie :
    ¬ ∃ P : HarishChandraPair ℂ gl2 gl2ˣ, P.Ad = conjAd ∧ P.lieAlgebra = nLie := by
  rintro ⟨P, hAd, hP⟩
  have h := P.Ad_mem weylUnit E12 (by rw [hP]; exact mem_nLie.mpr ⟨1, one_smul _ _⟩)
  rw [hP, hAd, conjAd_apply, mem_nLie] at h
  obtain ⟨a, ha⟩ := h
  have := congrFun (congrFun ha 1) 0
  simp [weylUnit, E12] at this

/-- Non-instance: no `(𝔤, N)`-module structure on `𝔤𝔩₂` for Frenkel's pair: `𝔰𝔬₂` does not act
locally nilpotently, as `(ad J)²` is `-4` on `diag(1, -1)`. Catches a `GNModule` without the
local nilpotence of `𝔫`. Catalogue: rt-def-module-2. -/
theorem isEmpty_gnModule_gl2O2 : IsEmpty (gl2O2.GNModule gl2) := by
  refine ⟨fun M => ?_⟩
  set J : gl2 := !![0, -1; 1, 0]
  set v : gl2 := !![1, 0; 0, -1]
  obtain ⟨m, hm⟩ := M.locallyNilpotent J gl2O2_lieAlgebra.1 v
  change (ad ℂ gl2 J ^ m) v = 0 at hm
  have hD : (ad ℂ gl2 J * ad ℂ gl2 J) v = (-4 : ℂ) • v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, v, Ring.lie_def] <;> norm_num
  have hpow : ∀ n : ℕ, (ad ℂ gl2 J ^ (2 * n)) v = (-4 : ℂ) ^ n • v := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, pow_add, pow_two, Module.End.mul_apply, hD, map_smul, ih, smul_smul,
        pow_succ']
  have h0 := hpow m
  rw [two_mul, pow_add, Module.End.mul_apply, hm, map_zero] at h0
  have := congrFun (congrFun h0 0) 0
  simp [v] at this
  exact pow_ne_zero m (by norm_num : (-4 : ℂ) ≠ 0) this.symm


end GL2

section CoordinateRing

open HopfAlgebra

universe u w

/-- Agreement with `HopfAlgebra.HarishChandraPair`, where the group is given by its coordinate ring:
for an algebraic group and a finite-dimensional Lie algebra a pair is a pair of that kind, with the
same action on `𝔤`, the same map `Lie K → 𝔤` and the same modules.
Catalogue: rt-def-harish-chandra-pair. -/
theorem exists_hopfAlgebra_harishChandraPair {k K : Type u} {g : Type w} [Field k] [LieRing g]
    [LieAlgebra k g] [FiniteDimensional k g] [Group K] (P : LieAlgebra.HarishChandraPair k g K)
    [Algebra.FiniteType k P.regular.Ring] :
    ∃ Q : HopfAlgebra.HarishChandraPair k P.regular.Ring g,
      (∀ κ, Q.ad.reynolds (P.regular.eval κ).toLinearMap = P.Ad κ) ∧
      (∀ ξ, Q.ι ((epsDerivations.equivPointDerivation k P.regular.Ring).symm ξ) = P.lieEquiv ξ) ∧
      ∀ {V : Type w} [AddCommGroup V] [Module k V] [LieRingModule g V] [LieModule k g V]
        (ρ : K → Module.End k V), (∃ M : P.GKModule V, ∀ κ, M.rep κ = ρ κ) ↔
          ∃ M : Q.ModuleStr V, ∀ κ, M.coact.reynolds (P.regular.eval κ).toLinearMap = ρ κ :=
  ⟨ComplementaryLemmas.HarishChandraPair.toHopf P, ComplementaryLemmas.HarishChandraPair.reynolds_toHopf P,
    fun _ => rfl, ComplementaryLemmas.HarishChandraPair.exists_gkModule_iff P⟩

end CoordinateRing

end ComplementaryLemmas.HarishChandraPairSanity
