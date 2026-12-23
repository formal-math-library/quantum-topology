import Canon.RepresentationTheory.FiniteGroup.Character.Degree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section

open scoped Pointwise TensorProduct

universe u

namespace Representation.DegreeSanity

open Representation

section Helpers

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- A `1`-dimensional representation is irreducible. -/
theorem isIrreducible_of_finrank_eq_one (ρ : Representation k G V)
    (h : Module.finrank k V = 1) : ρ.IsIrreducible := by
  have : IsSimpleOrder (Submodule k V) := is_simple_module_of_finrank_eq_one h
  have : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥, ⊤, fun e => bot_ne_top (α := Submodule k V)
    (congrArg Subrepresentation.toSubmodule e)⟩⟩
  refine ⟨fun S => ?_⟩
  rcases eq_bot_or_eq_top S.toSubmodule with h' | h'
  · exact Or.inl (Subrepresentation.toSubmodule_injective h')
  · exact Or.inr (Subrepresentation.toSubmodule_injective h')

/-- The character of the trivial representation on `k` is the constant function `1`. -/
theorem character_trivial_self : (trivial k G k).character = fun _ => 1 := by
  funext g
  show LinearMap.trace k k 1 = 1
  rw [LinearMap.trace_one, Module.finrank_self, Nat.cast_one]

/-- Over `ℂ`, a finite-dimensional representation with character `0` is the zero space. -/
theorem eq_zero_of_character_eq_zero {H W : Type*} [Group H] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (σ : Representation ℂ H W) (h : σ.character = 0) (w : W) : w = 0 := by
  have h1 := congrFun h 1
  rw [char_one, Pi.zero_apply, Nat.cast_eq_zero] at h1
  exact finrank_zero_iff_forall_zero.mp h1 w

/-- The representation on `W` carried from `ρ` by a linear isomorphism `ε : V ≃ W`. -/
def transport {W : Type*} [AddCommGroup W] [Module k W] (ε : V ≃ₗ[k] W)
    (ρ : Representation k G V) : Representation k G W where
  toFun g := ε.toLinearMap ∘ₗ ρ g ∘ₗ ε.symm.toLinearMap
  map_one' := by ext w; simp
  map_mul' g h := by ext w; simp

/-- `ε` is an isomorphism from `ρ` to its transport along `ε`. -/
def transportEquiv {W : Type*} [AddCommGroup W] [Module k W] (ε : V ≃ₗ[k] W)
    (ρ : Representation k G V) : ρ.Equiv (transport ε ρ) :=
  Equiv.mk ε fun g => by ext v; simp [transport]

/-- The linear map `k[G] ⊗ V → V`, `x ⊗ v ↦ ρ(x⁻¹) v`. -/
def topAux (ρ : Representation k G V) : MonoidAlgebra k G ⊗[k] V →ₗ[k] V :=
  TensorProduct.lift ((Finsupp.linearCombination k fun x : G => ρ x⁻¹) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)

/-- `topAux` on a pure tensor. -/
theorem topAux_tmul (ρ : Representation k G V) (x : G) (a : k) (v : V) :
    topAux ρ (MonoidAlgebra.single x a ⊗ₜ v) = a • ρ x⁻¹ v := by
  simp [topAux, MonoidAlgebra.coeff_single]

/-- The map `Ind_G^G (ρ) → V`, `⟦x ⊗ v⟧ ↦ ρ(x⁻¹) v`, induced on coinvariants. -/
def topLift (ρ : Representation k G V) :
    IndV (⊤ : Subgroup G).subtype (ρ.comp (⊤ : Subgroup G).subtype) →ₗ[k] V :=
  Coinvariants.lift _ (topAux ρ) fun s => by
    ext x v
    simp [topAux_tmul, tprod_apply, mul_inv_rev, Representation.inv_self_apply]

/-- `topLift` on a generator. -/
theorem topLift_mk (ρ : Representation k G V) (h : G) (v : V) :
    topLift ρ (IndV.mk _ _ h v) = ρ h⁻¹ v := by
  simp [topLift, IndV.mk, topAux_tmul]

/-- In `Ind_G^G (ρ)`, `⟦1 ⊗ ρ(h⁻¹) v⟧ = ⟦h ⊗ v⟧`. -/
theorem mk_one_eq (ρ : Representation k G V) (h : G) (v : V) :
    IndV.mk (⊤ : Subgroup G).subtype (ρ.comp (⊤ : Subgroup G).subtype) 1 (ρ h⁻¹ v) =
      IndV.mk (⊤ : Subgroup G).subtype (ρ.comp (⊤ : Subgroup G).subtype) h v := by
  have e := Coinvariants.mk_self_apply
    (tprod ((leftRegular k G).comp (⊤ : Subgroup G).subtype) (ρ.comp (⊤ : Subgroup G).subtype))
    (⟨h⁻¹, Subgroup.mem_top _⟩ : (⊤ : Subgroup G)) (MonoidAlgebra.single h (1 : k) ⊗ₜ v)
  simp only [tprod_apply, TensorProduct.map_tmul, MonoidHom.coe_comp, Function.comp_apply,
    Subgroup.coe_subtype, ofMulAction_single, smul_eq_mul, inv_mul_cancel] at e
  exact e

/-- Induction along `⊤ ≤ G` does nothing: `Ind_G^G (ρ) ≅ ρ`. -/
def topEquiv (ρ : Representation k G V) :
    (ind (⊤ : Subgroup G).subtype (ρ.comp (⊤ : Subgroup G).subtype)).Equiv ρ :=
  Equiv.mk (LinearEquiv.ofLinearMap (topLift ρ) (IndV.mk _ _ 1)
      (LinearMap.ext fun v => (topLift_mk ρ 1 v).trans
        (by rw [inv_one, map_one, Module.End.one_apply, LinearMap.id_apply]))
      (IndV.hom_ext _ _ fun h => LinearMap.ext fun v =>
        (congrArg (IndV.mk _ _ 1) (topLift_mk ρ h v)).trans (mk_one_eq ρ h v)))
    fun g => IndV.hom_ext _ _ fun h => LinearMap.ext fun v => by
      show topLift ρ (ind (⊤ : Subgroup G).subtype (ρ.comp (⊤ : Subgroup G).subtype) g
          (IndV.mk _ _ h v)) = ρ g (topLift ρ (IndV.mk _ _ h v))
      rw [ind_mk, topLift_mk, topLift_mk, mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]

end Helpers

section UnitHelpers

variable (k : Type u) [Field k]

/-- The functional `k[Unit] ⊗ k → k`, `x ⊗ c ↦ x(1) c`. -/
def evalOne : MonoidAlgebra k Unit ⊗[k] k →ₗ[k] k :=
  _root_.TensorProduct.lid k k ∘ₗ LinearMap.rTensor k
    (Finsupp.lapply (1 : Unit) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)

/-- Over the trivial group every element of a subgroup acts as the identity on `k[Unit] ⊗ k`,
so `evalOne` descends to the induced module. -/
def indFunctional (H : Subgroup Unit) (σ : Representation k H k) : IndV H.subtype σ →ₗ[k] k :=
  Coinvariants.lift _ (evalOne k) fun h => by
    rw [Subsingleton.elim h 1, map_one]; rfl

/-- `indFunctional` on a generator. -/
theorem indFunctional_mk (H : Subgroup Unit) (σ : Representation k H k) (c : k) :
    indFunctional k H σ (IndV.mk H.subtype σ 1 c) = c := by
  simp [indFunctional, evalOne, IndV.mk, MonoidAlgebra.coeff_single]

/-- The induced module along a subgroup of the trivial group is a line. -/
def indEquivSelf (H : Subgroup Unit) (σ : Representation k H k) : IndV H.subtype σ ≃ₗ[k] k :=
  LinearEquiv.ofLinearMap (indFunctional k H σ) (IndV.mk H.subtype σ 1)
    (LinearMap.ext_ring (indFunctional_mk k H σ 1))
    (by
      apply IndV.hom_ext
      intro h
      rw [Subsingleton.elim h 1]
      refine LinearMap.ext_ring ?_
      show IndV.mk H.subtype σ 1 (indFunctional k H σ (IndV.mk H.subtype σ 1 1)) =
        IndV.mk H.subtype σ 1 1
      rw [indFunctional_mk])

end UnitHelpers

/-- `χ(1) = dim V`; the trivial representation on `ℚ³` has `χ(1) = 3`. -/
theorem character_trivial_fin_three (G : Type*) [Group G] :
    (trivial ℚ G (Fin 3 → ℚ)).character 1 = 3 := by
  rw [char_one, Module.finrank_fin_fun]
  simp

/-- The character of the trivial representation on `k` has degree `1`, and `χ(1) = 1`. -/
theorem degree_trivial_self (k G : Type*) [Field k] [Group G] :
    Module.finrank k k = 1 ∧ (trivial k G k).character 1 = 1 :=
  ⟨Module.finrank_self k, by rw [char_one, Module.finrank_self, Nat.cast_one]⟩

/-- Degenerate: the zero representation (the trivial representation on `Fin 0 → k`) has
character `0`. -/
theorem character_trivial_fin_zero (k G : Type*) [Field k] [Group G] :
    (trivial k G (Fin 0 → k)).character = 0 := by
  funext g
  show LinearMap.trace k (Fin 0 → k) 1 = 0
  rw [LinearMap.trace_one, Module.finrank_fin_fun, Nat.cast_zero]

/-- Degenerate: the zero space has degree `0`, and its character is `0` at `1`. -/
theorem degree_trivial_fin_zero (k G : Type*) [Field k] [Group G] :
    Module.finrank k (Fin 0 → k) = 0 ∧ (trivial k G (Fin 0 → k)).character 1 = 0 :=
  ⟨Module.finrank_fin_fun k, by rw [char_one, Module.finrank_fin_fun, Nat.cast_zero]⟩

section Irr

variable {k : Type u} [Field k] {G : Type*} [Group G]

/-- The trivial character `1_G` is irreducible. -/
theorem one_mem_irr : (fun _ => 1 : G → k) ∈ irr k G :=
  ⟨k, inferInstance, inferInstance, inferInstance, trivial k G k,
    isIrreducible_of_finrank_eq_one _ (Module.finrank_self k), character_trivial_self⟩

/-- The zero function is not an irreducible character over `ℂ` (the zero space is not
irreducible). -/
theorem zero_not_mem_irr : (0 : G → ℂ) ∉ irr ℂ G := by
  rintro ⟨V, _, _, _, ρ, hρ, hχ⟩
  have := hρ
  have h0 := eq_zero_of_character_eq_zero ρ hχ
  exact bot_ne_top (α := Subrepresentation ρ) (Subrepresentation.toSubmodule_injective
    (Submodule.ext fun v => by simp [h0 v]))

/-- `Irr(N | 0) = ∅` over `ℂ`: the zero character has no irreducible constituents. -/
theorem irrUnder_zero (N : Subgroup G) : irrUnder ℂ N 0 = ∅ := by
  ext θ
  refine ⟨fun ⟨V, W, _, _, _, _, _, _, ρ, σ, hχ, _, _, f, hf⟩ => ?_, fun h => h.elim⟩
  have h0 := eq_zero_of_character_eq_zero ρ hχ
  exact (hf (IntertwiningMap.ext (LinearMap.ext fun w => (h0 _).trans (h0 _).symm))).elim

/-- `1_{⊥} ∈ Irr(⊥ | χ)` for the character `χ` of any nonzero representation: restricted to the
trivial subgroup, every nonzero representation contains the trivial one. -/
theorem one_mem_irrUnder_bot {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) {v : V} (hv : v ≠ 0) :
    (fun _ => 1 : (⊥ : Subgroup G) → k) ∈ irrUnder k ⊥ ρ.character := by
  refine ⟨V, k, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ρ, trivial k (⊥ : Subgroup G) k, rfl,
    isIrreducible_of_finrank_eq_one _ (Module.finrank_self k), character_trivial_self,
    ⟨LinearMap.toSpanSingleton k V v, fun x => ?_⟩, fun h => hv ?_⟩
  · have hx : (x : G) = 1 := Subgroup.mem_bot.mp x.2
    refine LinearMap.ext fun c => ?_
    show LinearMap.toSpanSingleton k V v c = ρ (x : G) (LinearMap.toSpanSingleton k V v c)
    rw [hx, map_one, Module.End.one_apply]
  · have := congrArg (fun F : IntertwiningMap (trivial k (⊥ : Subgroup G) k)
      (ρ.comp (⊥ : Subgroup G).subtype) => F.toLinearMap 1) h
    change LinearMap.toSpanSingleton k V v 1 = 0 at this
    rwa [LinearMap.toSpanSingleton_apply, one_smul] at this

/-- `Irr(G | 0) = ∅` over `ℂ`: the zero character induces the zero representation. -/
theorem irrOver_zero (H : Subgroup G) : irrOver ℂ H 0 = ∅ := by
  ext χ
  refine ⟨fun ⟨V, W, _, _, _, _, _, _, ρ, σ, _, _, hψ, f, hf⟩ => ?_, fun h => h.elim⟩
  have h0 := eq_zero_of_character_eq_zero σ hψ
  have hI : ∀ y : IndV H.subtype σ, y = 0 := by
    intro y
    obtain ⟨t, rfl⟩ := Coinvariants.mk_surjective (ρ := _) y
    have ht : t = 0 := by
      induction t using TensorProduct.induction_on with
      | zero => rfl
      | tmul a w => rw [h0 w, TensorProduct.tmul_zero]
      | add x y hx hy => rw [hx, hy, add_zero]
    rw [ht, map_zero]
  exact (hf (IntertwiningMap.ext (LinearMap.ext fun v => (hI _).trans (hI _).symm))).elim

/-- `Irr(G | ∅) = ∅`: the union over the empty set of characters is empty. -/
theorem irrOverSet_empty (H : Subgroup G) : irrOverSet k H ∅ = ∅ := by
  simp [irrOverSet]

/-- `1_G ∈ Irr(G | 1_G)` for `H = G`: the trivial representation maps isomorphically onto its
induction along `⊤ ↪ G` (`topEquiv`). -/
theorem one_mem_irrOver_top : (fun _ => 1 : G → k) ∈ irrOver k ⊤ (fun _ => 1) :=
  ⟨k, k, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, trivial k G k, (trivial k G k).comp (⊤ : Subgroup G).subtype,
    isIrreducible_of_finrank_eq_one _ (Module.finrank_self k), character_trivial_self,
    character_trivial_self, (topEquiv (trivial k G k)).symm.toIntertwiningMap, fun h => by
      have := congrArg (fun F => (topEquiv (trivial k G k)).toIntertwiningMap.toLinearMap
        (F.toLinearMap (1 : k))) h
      simp at this⟩

/-- `1_G ∈ Irr(G | {1_G})` for `H = G`, from `one_mem_irrOver_top`. -/
theorem one_mem_irrOverSet_top : (fun _ => 1 : G → k) ∈ irrOverSet k ⊤ {fun _ => 1} :=
  Set.mem_biUnion (Set.mem_singleton _) one_mem_irrOver_top

/-- The stabiliser `A_{P,χ}` lies in `A_P`. -/
theorem charStabilizer_le (A : Type*) [Group A] [MulDistribMulAction A G] (P H : Subgroup G)
    (χ : H → k) : charStabilizer k A P H χ ≤ MulAction.stabilizer A P :=
  inf_le_left.trans inf_le_left

/-- For `G` acting on itself by conjugation, every character of `G` (seen on `H = ⊤`) is fixed,
with `P = ⊤`: characters are class functions. -/
theorem conjAct_mem_charStabilizer {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (g : ConjAct G) :
    g ∈ charStabilizer k (ConjAct G) ⊤ ⊤ (fun x : (⊤ : Subgroup G) => ρ.character x) := by
  simp only [charStabilizer, Subgroup.mem_inf, MulAction.mem_stabilizer_iff]
  refine ⟨⟨Subgroup.normal_top.conjAct g, Subgroup.normal_top.conjAct g⟩, funext fun x => ?_⟩
  refine (dif_pos (Subgroup.mem_top (g⁻¹ • x))).trans ?_
  refine (ρ.char_conj x (ConjAct.ofConjAct g⁻¹)).trans ?_
  rw [dif_pos (Subgroup.mem_top x)]

/-- For `H` stable under `A_P`, `a ∈ A_{P,χ}` iff `a ∈ A_P` and `χ(a⁻¹ • h) = χ(h)` for `h ∈ H`:
the extension of `χ` by zero to `G` encodes `χ`. -/
theorem mem_charStabilizer_iff {A : Type*} [Group A] [MulDistribMulAction A G] (P H : Subgroup G)
    (hH : ∀ a ∈ MulAction.stabilizer A P, a • H = H) (χ : H → k) (a : A) :
    a ∈ charStabilizer k A P H χ ↔ a ∈ MulAction.stabilizer A P ∧
      ∀ (h : G) (hh : h ∈ H) (hh' : a⁻¹ • h ∈ H), χ ⟨a⁻¹ • h, hh'⟩ = χ ⟨h, hh⟩ := by
  classical
  let _ : MulAction A (G → k) := arrowAction
  simp only [charStabilizer, Subgroup.mem_inf, MulAction.mem_stabilizer_iff]
  constructor
  · rintro ⟨⟨hP, -⟩, hχ⟩
    refine ⟨hP, fun h hh hh' => ?_⟩
    have e := congrFun hχ h
    change (if h' : a⁻¹ • h ∈ H then χ ⟨a⁻¹ • h, h'⟩ else 0) =
      (if h' : h ∈ H then χ ⟨h, h'⟩ else 0) at e
    rwa [dif_pos hh', dif_pos hh] at e
  · rintro ⟨hP, hχ⟩
    have hP' : a⁻¹ • P = P := by rw [← hP, inv_smul_smul, hP]
    have hHa : a • H = H := hH a hP
    have hHi : a⁻¹ • H = H := hH a⁻¹ hP'
    refine ⟨⟨hP, hHa⟩, funext fun g => ?_⟩
    change (if h' : a⁻¹ • g ∈ H then χ ⟨a⁻¹ • g, h'⟩ else 0) =
      (if h' : g ∈ H then χ ⟨g, h'⟩ else 0)
    by_cases hg : g ∈ H
    · have hg' : a⁻¹ • g ∈ H := hHi ▸ Subgroup.smul_mem_pointwise_smul g a⁻¹ H hg
      rw [dif_pos hg', dif_pos hg, hχ g hg hg']
    · have hg' : a⁻¹ • g ∉ H := fun h' => hg <| by
        have e := Subgroup.smul_mem_pointwise_smul _ a H h'
        rwa [smul_inv_smul, hHa] at e
      rw [dif_neg hg', dif_neg hg]

end Irr

section Degrees

variable {k : Type u} [Field k] {G : Type*} [Group G]

/-- The trivial character lies in `Irr_ℓ'(G)` for every `ℓ`. -/
theorem one_mem_irrDegreeCoprime (ℓ : ℕ) : (fun _ => 1 : G → k) ∈ irrDegreeCoprime k G ℓ :=
  ⟨k, inferInstance, inferInstance, inferInstance, trivial k G k,
    isIrreducible_of_finrank_eq_one _ (Module.finrank_self k), character_trivial_self,
    by rw [Module.finrank_self]; exact Nat.coprime_one_left ℓ⟩

/-- Over `ℂ`, `χ ∈ Irr_ℓ'(G)` iff `χ ∈ Irr(G)` and `χ(1)` is a natural number prime to `ℓ`. -/
theorem mem_irrDegreeCoprime_iff (χ : G → ℂ) (ℓ : ℕ) :
    χ ∈ irrDegreeCoprime ℂ G ℓ ↔ χ ∈ irr ℂ G ∧ ∃ n : ℕ, χ 1 = n ∧ n.Coprime ℓ := by
  constructor
  · rintro ⟨V, i₁, i₂, i₃, ρ, hρ, rfl, hc⟩
    exact ⟨⟨V, i₁, i₂, i₃, ρ, hρ, rfl⟩, _, char_one ρ, hc⟩
  · rintro ⟨⟨V, i₁, i₂, i₃, ρ, hρ, rfl⟩, n, hn, hc⟩
    refine ⟨V, i₁, i₂, i₃, ρ, hρ, rfl, ?_⟩
    rw [char_one, Nat.cast_inj] at hn
    rwa [hn]

/-- For `G` abelian every complex irreducible character is linear, so `Irr_ℓ'(G) = Irr(G)`. -/
theorem irrDegreeCoprime_eq_irr_of_comm (G : Type*) [CommGroup G] (ℓ : ℕ) :
    irrDegreeCoprime ℂ G ℓ = irr ℂ G := by
  ext χ
  constructor
  · rintro ⟨V, i₁, i₂, i₃, ρ, hρ, hχ, -⟩
    exact ⟨V, i₁, i₂, i₃, ρ, hρ, hχ⟩
  · rintro ⟨V, i₁, i₂, i₃, ρ, hρ, hχ⟩
    have := hρ
    refine ⟨V, i₁, i₂, i₃, ρ, hρ, hχ, ?_⟩
    rw [IsIrreducible.finrank_eq_one_of_isMulCommutative ρ]
    exact Nat.coprime_one_left ℓ

/-- For `G` abelian, `m₂(G) = |Irr(G)|`. -/
theorem numOddDegreeIrr_of_comm (G : Type*) [CommGroup G] :
    numOddDegreeIrr G = Nat.card (irr ℂ G) := by
  rw [numOddDegreeIrr, irrDegreeCoprime_eq_irr_of_comm]

/-- `m₂(1) = 1`: the trivial group has exactly one irreducible character, of degree `1`. -/
theorem numOddDegreeIrr_unit : numOddDegreeIrr Unit = 1 := by
  rw [numOddDegreeIrr_of_comm]
  have h : irr ℂ Unit = {fun _ => 1} := by
    ext χ
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨V, i₁, i₂, i₃, ρ, hρ, rfl⟩
      have := hρ
      funext x
      show ρ.character 1 = 1
      rw [char_one, IsIrreducible.finrank_eq_one_of_isMulCommutative ρ, Nat.cast_one]
    · rintro rfl
      exact one_mem_irr
  rw [h, Nat.card_unique]

end Degrees

section Monomial

variable {k G : Type*} [Field k] [Group G]

/-- Every representation on `k` itself (every `1`-dimensional representation, in standard form)
is monomial, induced from `H = G`. -/
theorem isMonomial_of_self (ρ : Representation k G k) : ρ.IsMonomial :=
  ⟨⊤, ρ.comp (⊤ : Subgroup G).subtype, ⟨(topEquiv ρ).symm⟩⟩

/-- An induced representation `U↑G_H` with `U` on `k` is monomial. -/
theorem isMonomial_ind (H : Subgroup G) (σ : Representation k H k) :
    (ind H.subtype σ).IsMonomial :=
  ⟨H, σ, ⟨Equiv.refl _⟩⟩

/-- Abelian groups are M-groups (a special case of a more general result). Every irreducible
complex representation of an abelian group is one-dimensional, so it is monomial, induced from
the whole group. -/
theorem isMGroup_of_comm (G : Type*) [CommGroup G] : IsMGroup G := by
  intro V _ _ _ ρ hρ
  have := hρ
  have h1 : Module.finrank ℂ V = 1 := IsIrreducible.finrank_eq_one_of_isMulCommutative ρ
  let ε : V ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq V ℂ (h1.trans (Module.finrank_self ℂ).symm)
  exact ⟨⊤, (transport ε ρ).comp (⊤ : Subgroup G).subtype,
    ⟨(transportEquiv ε ρ).trans (topEquiv (transport ε ρ)).symm⟩⟩

end Monomial

section MonomialUnit

/-- Non-instance: the zero representation (of the trivial group, on `Fin 0 → k`) is not monomial,
since every induced representation `U↑G_H` with `U` on `k` is nonzero. -/
theorem not_isMonomial_zero (k : Type u) [Field k] :
    ¬ (trivial k Unit (Fin 0 → k)).IsMonomial := by
  rintro ⟨H, σ, ⟨e⟩⟩
  have h := indFunctional_mk k H σ 1
  have h0 : IndV.mk H.subtype σ 1 (1 : k) = 0 := by
    rw [← e.toLinearEquiv.apply_symm_apply (IndV.mk H.subtype σ 1 1),
      Subsingleton.elim (e.toLinearEquiv.symm _) 0, map_zero]
  rw [h0, map_zero] at h
  exact zero_ne_one h

/-- The trivial representation of the trivial group on `k` is monomial, with the isomorphism to
`U↑G_H` built from the line `Ind_H^1 (k) ≅ k` rather than from the definition. -/
theorem isMonomial_trivial_unit (k : Type u) [Field k] : (trivial k Unit k).IsMonomial :=
  ⟨⊤, trivial k _ k, ⟨Representation.Equiv.mk (indEquivSelf k ⊤ _).symm
    fun g => by rw [Subsingleton.elim g 1, map_one, map_one]; rfl⟩⟩

/-- Degenerate: the trivial group is an M-group. -/
theorem isMGroup_unit : IsMGroup Unit := by
  intro V _ _ _ ρ hρ
  have := hρ
  have h : Module.finrank ℂ V = 1 := IsIrreducible.finrank_eq_one_of_isMulCommutative ρ
  have eV : V ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq V ℂ (by rw [h, Module.finrank_self])
  exact ⟨⊤, trivial ℂ _ ℂ, ⟨Representation.Equiv.mk (eV.trans (indEquivSelf ℂ ⊤ _).symm)
    fun g => by rw [Subsingleton.elim g 1, map_one, map_one]; rfl⟩⟩

end MonomialUnit

section Groups

/-- A group which is a `p`-group or of order prime to `p` is `p`-solvable, with the chain
`1 ⊴ G` of length one. -/
theorem isPSolvable_of_one_step {p : ℕ} {G : Type*} [Group G]
    (h : IsPGroup p G ∨ (Nat.card G).Coprime p) : IsPSolvable p G := by
  refine ⟨1, fun i => if i = 0 then ⊤ else ⊥, rfl, rfl, fun i hi => ?_⟩
  obtain rfl : i = 0 := by omega
  have hN : ((⊥ : Subgroup G).subgroupOf ⊤).Normal := by
    rw [Subgroup.bot_subgroupOf]; infer_instance
  show (⊥ : Subgroup G) ≤ ⊤ ∧ ∃ _ : ((⊥ : Subgroup G).subgroupOf ⊤).Normal,
      IsPGroup p (↥(⊤ : Subgroup G) ⧸ (⊥ : Subgroup G).subgroupOf ⊤) ∨
        (Nat.card (↥(⊤ : Subgroup G) ⧸ (⊥ : Subgroup G).subgroupOf ⊤)).Coprime p
  refine ⟨bot_le, hN, ?_⟩
  rcases h with h | h
  · exact Or.inl ((h.to_subgroup ⊤).to_quotient _)
  · refine Or.inr ?_
    rw [Subgroup.bot_subgroupOf]
    change ((⊥ : Subgroup (⊤ : Subgroup G)).index).Coprime p
    rwa [Subgroup.index_bot, Subgroup.card_top]

/-- Every `p`-group is `p`-solvable. -/
theorem isPSolvable_of_isPGroup {p : ℕ} {G : Type*} [Group G] (h : IsPGroup p G) :
    IsPSolvable p G :=
  isPSolvable_of_one_step (Or.inl h)

/-- Every group of order prime to `p` is `p`-solvable. -/
theorem isPSolvable_of_coprime {p : ℕ} {G : Type*} [Group G] (h : (Nat.card G).Coprime p) :
    IsPSolvable p G :=
  isPSolvable_of_one_step (Or.inr h)

/-- Non-instance: `ℤ` is not `p`-solvable for `p` prime. The last nonzero term `Hᵢ` of a chain
gives a factor `Hᵢ/1` that is neither a `p`-group (it is torsion-free) nor of order prime to `p`
(it is infinite, so its `Nat.card` is `0`). -/
theorem not_isPSolvable_multiplicative_int (p : ℕ) [hp : Fact p.Prime] :
    ¬ IsPSolvable p (Multiplicative ℤ) := by
  rintro ⟨n, H, h0, hn, hstep⟩
  classical
  have hex : ∃ j, H j = ⊥ := ⟨n, hn⟩
  have hj0 : Nat.find hex ≠ 0 := fun e => by
    have := Nat.find_spec hex
    rw [e, h0] at this
    exact top_ne_bot this
  have hjn : Nat.find hex ≤ n := Nat.find_min' hex hn
  obtain ⟨i, hi⟩ : ∃ i, i + 1 = Nat.find hex := ⟨Nat.find hex - 1, by omega⟩
  have hbot : H (i + 1) = ⊥ := hi ▸ Nat.find_spec hex
  have hne : H i ≠ ⊥ := Nat.find_min hex (by omega)
  obtain ⟨x, hx⟩ := (Subgroup.ne_bot_iff_exists_ne_one).mp hne
  obtain ⟨-, hN, hor⟩ := hstep i (by omega)
  obtain ⟨m, hm, hxm⟩ : ∃ m, 0 < m ∧
      (QuotientGroup.mk x : H i ⧸ (H (i + 1)).subgroupOf (H i)) ^ m = 1 := by
    rcases hor with hpg | hcop
    · obtain ⟨e, he⟩ := hpg (QuotientGroup.mk x)
      exact ⟨p ^ e, pow_pos hp.out.pos e, he⟩
    · have hc : Nat.card (H i ⧸ (H (i + 1)).subgroupOf (H i)) ≠ 0 := fun e => by
        rw [e, Nat.coprime_zero_left] at hcop
        exact hp.out.ne_one hcop
      have := Nat.finite_of_card_ne_zero hc
      exact isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite _)
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, hbot,
    Subgroup.mem_bot] at hxm
  have h1 : ((x : Multiplicative ℤ) ^ m) = 1 := by rwa [Subgroup.coe_pow] at hxm
  have h2 := congrArg Multiplicative.toAdd h1
  rw [toAdd_pow, toAdd_one, smul_eq_zero] at h2
  rcases h2 with h2 | h2
  · omega
  · exact hx (Subtype.ext (congrArg Multiplicative.ofAdd h2))

/-- In a finite non-abelian `p`-group, `Z(G)` is properly contained in `Z₂(G)`. -/
theorem center_lt_upperCentralSeries_two {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) (hnc : ∃ a b : G, a * b ≠ b * a) :
    Subgroup.center G < Subgroup.upperCentralSeries G 2 := by
  rw [← Subgroup.upperCentralSeries_one]
  refine lt_of_le_of_ne (Subgroup.upperCentralSeries_mono (G := G) (by norm_num)) fun h => ?_
  have hall : ∀ n, Subgroup.upperCentralSeries G (n + 1) = Subgroup.upperCentralSeries G 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      ext x
      rw [Subgroup.mem_upperCentralSeries_succ_iff, ih,
        ← Subgroup.mem_upperCentralSeries_succ_iff]
      exact SetLike.ext_iff.mp h.symm x
  obtain ⟨n, hn⟩ := (hG.isNilpotent).nilpotent'
  have htop : ⊤ ≤ Subgroup.upperCentralSeries G 1 :=
    hn ▸ (Subgroup.upperCentralSeries_mono (G := G) (Nat.le_succ n)).trans (hall n).le
  rw [Subgroup.upperCentralSeries_one] at htop
  obtain ⟨a, b, hab⟩ := hnc
  exact hab (Subgroup.mem_center_iff.mp (htop (Subgroup.mem_top a)) b).symm

/-- Degenerate: `Z₂(G) = G` for `G` commutative. -/
theorem upperCentralSeries_two_of_comm (G : Type*) [CommGroup G] :
    Subgroup.upperCentralSeries G 2 = ⊤ :=
  eq_top_iff.2 fun x _ => Subgroup.mem_upperCentralSeries_succ_iff.2 fun y => by
    rw [commutatorElement_eq_one_iff_mul_comm.2 (mul_comm x y)]
    exact one_mem _

/-- `O_p(G) = G` when `G` is a `p`-group. -/
theorem pCore_eq_top_of_isPGroup {p : ℕ} {G : Type*} [Group G] (hG : IsPGroup p G) :
    Subgroup.pCore p G = ⊤ :=
  top_le_iff.mp (le_sSup (s := {N : Subgroup G | N.Normal ∧ IsPGroup p N})
    (And.intro inferInstance (hG.to_subgroup ⊤)))

/-- `O_p(G) = 1` when `G` has no nontrivial normal `p`-subgroup. -/
theorem pCore_eq_bot {p : ℕ} {G : Type*} [Group G]
    (h : ∀ N : Subgroup G, N.Normal → IsPGroup p N → N = ⊥) : Subgroup.pCore p G = ⊥ :=
  sSup_eq_bot.mpr fun N hN => h N hN.1 hN.2

/-- `O_p(G)` is itself a `p`-group: it lies in every Sylow `p`-subgroup. -/
theorem isPGroup_pCore (p : ℕ) (G : Type*) [Group G] [Finite G] :
    IsPGroup p (Subgroup.pCore p G) := by
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  refine P.isPGroup'.to_le (sSup_le fun N hN => ?_)
  have := hN.1
  exact hN.2.le_sylow_of_normal P

end Groups

end Representation.DegreeSanity
