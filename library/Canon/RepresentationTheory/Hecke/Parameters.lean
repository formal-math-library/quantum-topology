import Canon.GroupTheory.Coxeter.Graph
import Canon.RepresentationTheory.Hecke.Basic
import Canon.RepresentationTheory.Hecke.KazhdanLusztig.Basis
import Canon.RepresentationTheory.Hecke.Trace
import Canon.RepresentationTheory.Hecke.WeightFunction
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Algebra.Group.Basic

noncomputable section

open LaurentPolynomial Pointwise

variable (k Γ : Type*) {X : Type*} [DecidableEq X] (E : X → Type*) [Field k] [Group Γ]
  [MulAction Γ X] [∀ x, AddCommGroup (E x)] [∀ x, Module k (E x)]

/-- A `Γ`-equivariant vector bundle `E` over a discrete `Γ`-set `X`: a representation of `Γ` on
`⊕_{x ∈ X} E_x` mapping each fibre `E_x` into `E_{gx}`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.1, p. 3.
Catalogue: rt-def-hecke-algebra-3. -/
structure DiscreteEquivariantBundle where
  /-- The action of `Γ` on `⊕_{x ∈ X} E_x`. -/
  ρ : Representation k Γ (Π₀ x, E x)
  /-- `g` maps `E_x` into `E_{gx}`. -/
  apply_single_eq_zero : ∀ g x (v : E x) y, y ≠ g • x → ρ g (DFinsupp.single x v) y = 0

/-- The data `(Γ, X, E, U)` on which `^wφ` is built: a transitive `Γ`-set `X` (standing for
`𝒫^F`), an equivariant bundle `E`, and normal subgroups `U_x` of the stabilisers (standing for
`U_P^F`), `U_{gx} = gU_xg⁻¹`, acting trivially on `E_x`. No Lie-type or cuspidality condition.
See more: Lusztig, *Hecke algebras with unequal parameters*, §27.2, p. 124.
Catalogue: rt-con-element-w-h-f-fixed-w. -/
structure ParabolicHeckeDatum extends DiscreteEquivariantBundle k Γ E where
  /-- `Γ` acts transitively on `X`. -/
  pretransitive : MulAction.IsPretransitive Γ X
  /-- The radical `U_x`. -/
  radical : X → Subgroup Γ
  radical_le : ∀ x, radical x ≤ MulAction.stabilizer Γ x
  radical_normal : ∀ x, ((radical x).subgroupOf (MulAction.stabilizer Γ x)).Normal
  radical_smul : ∀ (g : Γ) x, radical (g • x) = MulAut.conj g • radical x
  radical_trivial : ∀ x, ∀ u ∈ radical x, ∀ v : E x, ρ u (DFinsupp.single x v) = DFinsupp.single x v

/-- The finite setting of §27.1: a `ParabolicHeckeDatum` with `Γ` finite (the Lie-type datum
`H(G^F, 𝒫^F, E)` of §0.3 adds a unipotent cuspidal condition that is not a field here).
See more: Lusztig, *Hecke algebras with unequal parameters*, §27.2, p. 124.
Catalogue: rt-con-element-w-h-f-fixed-w. -/
structure FiniteHeckeDatum extends ParabolicHeckeDatum k Γ E where
  finite : Finite Γ

/-- The setting of §27.14: a `ParabolicHeckeDatum` over a topological group whose stabilisers are
open and compact and whose radicals are open (the parahoric datum of §0.6 adds a unipotent
cuspidal condition that is not a field here).
See more: Lusztig, *Hecke algebras with unequal parameters*, §27.14, p. 130.
Catalogue: rt-con-extension-realization-27-1-27-13-setup-0-6. -/
structure OpenCompactHeckeDatum [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    extends ParabolicHeckeDatum k Γ E where
  isOpen_stabilizer : ∀ x : X, IsOpen (MulAction.stabilizer Γ x : Set Γ)
  isCompact_stabilizer : ∀ x : X, IsCompact (MulAction.stabilizer Γ x : Set Γ)
  isOpen_radical : ∀ x : X, IsOpen (radical x : Set Γ)

variable {k Γ E}

namespace DiscreteEquivariantBundle

variable (D : DiscreteEquivariantBundle k Γ E)

/-- The Hecke algebra `H(Γ, X, E) = End_Γ(⊕_{x ∈ X} E_x)`: the endomorphisms commuting with `Γ`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.1, p. 3.
Catalogue: rt-def-hecke-algebra-3. -/
def heckeAlgebra : Subalgebra k (Module.End k (Π₀ x, E x)) :=
  Subalgebra.centralizer k (Set.range D.ρ)

/-- The trace map `κ`: `κ(φ)(x, x', g) = tr(E_x --g--> E_{x'} --φ^{x'}_x--> E_x)` (0 if `gx ≠ x'`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §27.7, p. 126.
Catalogue: rt-con-trace-map-h-b. -/
def traceMap (φ : Module.End k (Π₀ x, E x)) (x x' : X) (g : Γ) : k :=
  LinearMap.trace k (E x) (DFinsupp.lapply x ∘ₗ φ ∘ₗ DFinsupp.lsingle x' ∘ₗ
    DFinsupp.lapply x' ∘ₗ D.ρ g ∘ₗ DFinsupp.lsingle x)

end DiscreteEquivariantBundle

namespace ParabolicHeckeDatum

variable (D : ParabolicHeckeDatum k Γ E)

/-- The space `B` of §27.14: functions `f : Y₀ → k` whose support `{(x, x') | ∃ g, f ≠ 0}` lies in
finitely many `Γ`-orbits on `X × X` (the convolution is 27.7(a)). A function on `Y₀` (§27.7: the
triples `(x, x', gU_x)` with `gx = x'`) is read on `X × X × Γ`: `f(x, x', g) = 0` unless `gx = x'`,
and `f(x, x', gu) = f(x, x', g)` for `u ∈ U_x`. Not claimed: the source's orbits are `G`-orbits on
`𝒫 × 𝒫` (there is no `G` here); these are `Γ`-orbits on `X × X`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §27.14, p. 130; `Y₀`, `B`: §27.7, p. 126.
Catalogue: rt-con-extension-realization-27-1-27-13-setup-0-6. -/
def finiteOrbitFunctions : Submodule k (X → X → Γ → k) where
  carrier := {f | (∀ x x' g, g • x ≠ x' → f x x' g = 0) ∧
    (∀ x x' g, ∀ u ∈ D.radical x, f x x' (g * u) = f x x' g) ∧
    ∃ s : Finset (X × X), ∀ x x' g, f x x' g ≠ 0 → ∃ p ∈ s, (x, x') ∈ MulAction.orbit Γ p}
  zero_mem' := ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, ∅, fun _ _ _ h ↦ absurd rfl h⟩
  add_mem' := fun {f f'} ⟨h0, hu, s, hs⟩ ⟨h0', hu', s', hs'⟩ ↦ by
    classical
    refine ⟨fun x x' g h ↦ ?_, fun x x' g u hu'' ↦ ?_, s ∪ s', fun x x' g h ↦ ?_⟩
    · simp only [Pi.add_apply, h0 x x' g h, h0' x x' g h, add_zero]
    · simp only [Pi.add_apply, hu x x' g u hu'', hu' x x' g u hu'']
    · exact if hf : f x x' g = 0 then
        (hs' x x' g (by simpa [hf] using h)).imp fun _ ⟨hp, ho⟩ ↦ ⟨Finset.mem_union_right _ hp, ho⟩
        else (hs x x' g hf).imp fun _ ⟨hp, ho⟩ ↦ ⟨Finset.mem_union_left _ hp, ho⟩
  smul_mem' c f := fun ⟨h0, hu, s, hs⟩ ↦
    ⟨fun x x' g h ↦ by simp only [Pi.smul_apply, h0 x x' g h, smul_zero],
      fun x x' g u hu' ↦ by simp only [Pi.smul_apply, hu x x' g u hu'],
      s, fun x x' g h ↦ hs x x' g fun h' ↦ h (by simp [h'])⟩

open Classical in
/-- Auxiliary: the template of `^wφ` with free `O` and `α` (`heckeOrbitElement` ties them):
supported on `O ⊆ X × X`, with `(x₁, x₂)`-block `E_{x₂} --g₂⁻¹--> E_{x₀} --α(g₁, g₂)--> E_{x₀}
--g₁--> E_{x₁}` (`g_i x₀ = x_i` chosen), `0` off `O`. For untied `O`, `α` it need not lie in `H`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §27.2, p. 124 (auxiliary; the printed
notion is `heckeOrbitElement`).
Catalogue: rt-con-element-w-h-f-fixed-w. -/
def orbitElement [Fintype X] (x₀ : X) (O : Set (X × X)) (α : Γ → Γ → Module.End k (E x₀)) :
    Module.End k (Π₀ x, E x) :=
  let g := fun x ↦ (D.pretransitive.exists_smul_eq x₀ x).choose
  ∑ p ∈ Finset.univ.filter (· ∈ O), DFinsupp.lsingle p.1 ∘ₗ DFinsupp.lapply p.1 ∘ₗ D.ρ (g p.1) ∘ₗ
    DFinsupp.lsingle x₀ ∘ₗ α (g p.1) (g p.2) ∘ₗ DFinsupp.lapply x₀ ∘ₗ D.ρ (g p.2)⁻¹ ∘ₗ
      DFinsupp.lsingle p.2 ∘ₗ DFinsupp.lapply p.2

/-- The ties on the data of `^wφ` (§27.2): `O` is one `Γ`-orbit on `X × X`; `α` is `Γ`-invariant,
`α(hg₁, hg₂) = α(g₁, g₂)`; and for `p₁, p₂` in the stabiliser of `x₀`,
`α(g₁p₁, g₂p₂) = p₁⁻¹ ∘ α(g₁, g₂) ∘ p₂` on `E_{x₀}`. They make the block of `^wφ` independent of
the chosen `g₁, g₂`. Not claimed: that `O` is a good orbit `O_w` (`F(w) = w`) or that `α` is
`ι(α_{g₁,g₂})` of §27.1 (there is no `w` or `ι` here); `α ≡ 0` meets the ties.
See more: Lusztig, *Hecke algebras with unequal parameters*, §27.2, p. 124.
Catalogue: rt-con-element-w-h-f-fixed-w. -/
structure IsOrbitDatum (x₀ : X) (O : Set (X × X)) (α : Γ → Γ → Module.End k (E x₀)) : Prop where
  /-- `O` is a `Γ`-orbit on `X × X`. -/
  isOrbit : ∃ p : X × X, O = MulAction.orbit Γ p
  /-- `α(hg₁, hg₂) = α(g₁, g₂)`. -/
  mul_left : ∀ h g₁ g₂, α (h * g₁) (h * g₂) = α g₁ g₂
  /-- `α(g₁p₁, g₂p₂) = p₁⁻¹ ∘ α(g₁, g₂) ∘ p₂` for `p₁, p₂` fixing `x₀`. -/
  mul_stabilizer : ∀ g₁ g₂, ∀ p₁ ∈ MulAction.stabilizer Γ x₀, ∀ p₂ ∈ MulAction.stabilizer Γ x₀,
    α (g₁ * p₁) (g₂ * p₂) = (DFinsupp.lapply x₀ ∘ₗ D.ρ p₁⁻¹ ∘ₗ DFinsupp.lsingle x₀) ∘ₗ
      α g₁ g₂ ∘ₗ (DFinsupp.lapply x₀ ∘ₗ D.ρ p₂ ∘ₗ DFinsupp.lsingle x₀)

/-- `^wφ ∈ H` (§27.2) on tied data: `O` a `Γ`-orbit on `X × X` (standing for `O_w`), `α` (standing
for `ι(α_{g₁,g₂})`) meeting `IsOrbitDatum`; the `(x₁, x₂)`-block is `E_{x₂} --g₂⁻¹--> E_{x₀}
--α(g₁, g₂)--> E_{x₀} --g₁--> E_{x₁}` for `(x₁, x₂) ∈ O`, `g_i x₀ = x_i`, and `0` off `O`.
Not claimed: `O = O_w`, `α = ι(α_{g₁,g₂})` (`α ≡ 0` is allowed, giving `0`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §27.2, p. 124.
Catalogue: rt-con-element-w-h-f-fixed-w. -/
def heckeOrbitElement [Fintype X] (x₀ : X) (O : Set (X × X)) (α : Γ → Γ → Module.End k (E x₀))
    (_h : D.IsOrbitDatum x₀ O α) : Module.End k (Π₀ x, E x) :=
  D.orbitElement x₀ O α

/-- Auxiliary scheme κ((sqrtq ^ n)⁻¹ • orbitElement x₀ O α); it is NOT Lusztig's f_w. §27.9
(p. 127) fixes all four arguments by w ∈ 𝒲^u and the setting of §0.3/§27.1: sqrtq ^ 2 = q,
n = l(w), O = O_w, α g₁ g₂ = ι₀(α_{g₁,g₂}). Here they are free and unrelated, and f_w is the value
at those arguments only. For other α the value may depend on the chosen g_i. At sqrtq = 0 with
n ≥ 1 the scalar is 0⁻¹ = 0, so the function is 0; at n = 0 the scalar is 1. The domain is
X × X × Γ, not Y₀.
With `O` the good orbit `O_w`, `α = ι₀(α_{g₁,g₂})`, `sqrtq = √q` and `n = ℓ(w)` it would be `f_w`
of §27.9; none of these is tied here (there is no `w`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §27.9, p. 127.
Catalogue: rt-con-functions-f-w-y. -/
def orbitTraceFunction [Fintype X] (sqrtq : k) (n : ℕ) (x₀ : X) (O : Set (X × X))
    (α : Γ → Γ → Module.End k (E x₀)) : X → X → Γ → k :=
  D.traceMap ((sqrtq ^ n)⁻¹ • D.orbitElement x₀ O α)

end ParabolicHeckeDatum

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The parameter `v_s = v^{L(s)} ∈ A = ℤ[v, v⁻¹]` (`v = T 1`) of a simple reflection `s`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §3.1, unnumbered, p. 22.
Catalogue: rt-not-ring-parameters-v-s. -/
def weightParameter (L : W → ℤ) (i : B) : ℤ[T;T⁻¹] := T (L (cs.simple i))

/-- Auxiliary: the generic Iwahori–Hecke algebra `H(W, L)` over `A` of any Coxeter system and any
`L : W → ℤ` constant on conjugate simple reflections, with Lusztig's parameters
`HeckeParameters.lusztig`: `(T_s − v_s)(T_s + v_s⁻¹) = 0`. Not claimed: `H(W, J, E)` of §26.1,
which takes `W = 𝒲^u` of §25.1 and the weight `L` of §25.2 (`> 0` on the generators); neither is
built here.
See more: Lusztig, *Hecke algebras with unequal parameters*, §26.1, unnumbered, p. 123 (auxiliary; the printed notion is `H(W, J, E)`, not built here).
Catalogue: rt-con-iwahori-hecke-algebra-h-attached-u-l. -/
def weightedHeckeAlgebra (L : W → ℤ)
    (hL : ∀ i j, Odd (M i j) → L (cs.simple i) = L (cs.simple j)) :=
  cs.iwahoriHeckeAlgebra (.lusztig (fun i ↦ L (cs.simple i)) hL)

/-- `Ω^u = {a ∈ Ω | ua = au}` for a group `Ω` of automorphisms of `W`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §26.1, unnumbered, p. 123.
Catalogue: rt-con-group-u-j-semidirect-product-algebra-h-u-j. -/
def autCentralizer (Ω : Subgroup (MulAut W)) (u : MulAut W) : Subgroup (MulAut W) :=
  Ω ⊓ Subgroup.centralizer {u}

/-- `Ω^{u,J} = {a ∈ Ω^u | a(J) = J}`, `J` a set of simple reflections.
See more: Lusztig, *Hecke algebras with unequal parameters*, §26.1, unnumbered, p. 123.
Catalogue: rt-con-group-u-j-semidirect-product-algebra-h-u-j. -/
def autStabilizer (Ω : Subgroup (MulAut W)) (u : MulAut W) (J : Set B) : Subgroup (MulAut W) :=
  autCentralizer Ω u ⊓ MulAction.stabilizer (MulAut W) (cs.simple '' J)

variable {R : Type*} [CommRing R] (p : M.HeckeParameters R) {Ω : Type*} [Group Ω]
  (σ : Ω →* MulAut W)

/-- A group `Ω` acts on `H` through `σ : Ω →* Aut(W)` by conjugation, `a · h = P_{σ a} h P_{σ a}⁻¹`
with `P_b : δ_w ↦ δ_{b(w)}` on `R[W]` (so `a · T_s = T_{σ a (s)}`), when every `σ a` maps simple
reflections to simple reflections and preserves the parameters (`hΩ`). `σ` need not be injective:
Lusztig's `Ω^{u,J} ⊆ Aut` of the affine `W` acts on `H(𝒲^u)` through restriction to `𝒲^u`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §26.1, unnumbered, p. 123.
Catalogue: rt-con-group-u-j-semidirect-product-algebra-h-u-j. -/
@[instance_reducible]
def heckeAutAction
    (hΩ : ∀ a i, ∃ j, σ a (cs.simple i) = cs.simple j ∧ p.a j = p.a i ∧ p.b j = p.b i) :
    MulSemiringAction Ω (cs.iwahoriHeckeAlgebra p) :=
  let P : MulAut W → Module.End R (W →₀ R) := fun a ↦ Finsupp.lmapDomain R R a
  have hP : ∀ a b, P (a * b) = P a * P b := fun a b ↦
    Finsupp.lhom_ext fun w r ↦ by simp [P, Finsupp.mapDomain_single]
  have hP1 : P 1 = 1 := Finsupp.lhom_ext fun w r ↦ by simp [P]
  have hPinv : ∀ a, P a * P a⁻¹ = 1 := fun a ↦ by rw [← hP, mul_inv_cancel, hP1]
  have hPinv' : ∀ a, P a⁻¹ * P a = 1 := fun a ↦ by rw [← hP, inv_mul_cancel, hP1]
  have hword : ∀ a : Ω, ∀ ω : List B, ∃ ω' : List B, ω'.length = ω.length ∧
      σ a (cs.wordProd ω) = cs.wordProd ω' := by
    intro a ω
    induction ω with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons i ω ih =>
      obtain ⟨ω', hl, hω'⟩ := ih
      obtain ⟨j, hj, -⟩ := hΩ a i
      exact ⟨j :: ω', by simp [hl], by rw [wordProd_cons, map_mul, hj, hω', wordProd_cons]⟩
  have hle : ∀ a : Ω, ∀ w, cs.length (σ a w) ≤ cs.length w := by
    intro a w
    obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
    obtain ⟨ω', hl, hω'⟩ := hword a ω
    rw [hω', hω.eq, ← hl]
    exact cs.length_wordProd_le ω'
  have hlen : ∀ a : Ω, ∀ w, cs.length (σ a w) = cs.length w := fun a w ↦
    le_antisymm (hle a w) (by simpa using hle a⁻¹ (σ a w))
  have hgen : ∀ a : Ω, ∀ i j, σ a (cs.simple i) = cs.simple j → p.a j = p.a i → p.b j = p.b i →
      P (σ a) * cs.iwahoriHeckeOperator p i * P (σ a)⁻¹ = cs.iwahoriHeckeOperator p j := by
    intro a i j hj haj hbj
    refine Finsupp.lhom_ext fun w r ↦ ?_
    have hw : σ a (cs.simple i * (σ a)⁻¹ w) = cs.simple j * w := by
      rw [map_mul, hj, MulAut.apply_inv_self]
    have hd : cs.IsLeftDescent ((σ a)⁻¹ w) i ↔ cs.IsLeftDescent w j := by
      unfold IsLeftDescent
      rw [← hlen a (cs.simple i * (σ a)⁻¹ w), ← hlen a ((σ a)⁻¹ w), hw, MulAut.apply_inv_self]
    simp only [Module.End.mul_apply, P, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      iwahoriHeckeOperator, map_smul, Finsupp.linearCombination_single]
    by_cases hwj : cs.IsLeftDescent w j
    · rw [if_pos (hd.mpr hwj), if_pos hwj]
      simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single, hj, haj, hbj]
    · rw [if_neg (mt hd.mp hwj), if_neg hwj]
      simp [Finsupp.mapDomain_single, hj]
  have hmem : ∀ a : Ω, ∀ h ∈ cs.iwahoriHeckeAlgebra p,
      P (σ a) * h * P (σ a)⁻¹ ∈ cs.iwahoriHeckeAlgebra p := by
    intro a h hh
    induction hh using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, hj, haj, hbj⟩ := hΩ a i
      rw [hgen a i j hj haj hbj]
      exact Algebra.subset_adjoin ⟨j, rfl⟩
    | algebraMap r =>
      rw [← Algebra.commutes, mul_assoc, hPinv, mul_one]
      exact Subalgebra.algebraMap_mem _ r
    | add x y _ _ hx hy =>
      rw [mul_add, add_mul]
      exact add_mem hx hy
    | mul x y _ _ hx hy =>
      have e : P (σ a) * (x * y) * P (σ a)⁻¹ =
          P (σ a) * x * P (σ a)⁻¹ * (P (σ a) * y * P (σ a)⁻¹) := by
        simp only [mul_assoc, ← mul_assoc (P (σ a)⁻¹) (P (σ a)), hPinv', one_mul]
      rw [e]
      exact mul_mem hx hy
  { smul := fun a h ↦ ⟨P (σ a) * h * P (σ a)⁻¹, hmem a h h.2⟩
    one_smul := fun h ↦ Subtype.ext (by
      change P (σ 1) * h * P (σ 1)⁻¹ = h
      rw [map_one, inv_one, hP1, one_mul, mul_one])
    mul_smul := fun a b h ↦ Subtype.ext (by
      change P (σ (a * b)) * h * P (σ (a * b))⁻¹ =
        P (σ a) * (P (σ b) * h * P (σ b)⁻¹) * P (σ a)⁻¹
      rw [map_mul, mul_inv_rev, hP, hP]
      simp only [mul_assoc])
    smul_zero := fun a ↦ Subtype.ext (by
      change P (σ a) * 0 * P (σ a)⁻¹ = 0
      rw [mul_zero, zero_mul])
    smul_add := fun a x y ↦ Subtype.ext (by
      change P (σ a) * (x + y) * P (σ a)⁻¹ = P (σ a) * x * P (σ a)⁻¹ + P (σ a) * y * P (σ a)⁻¹
      rw [mul_add, add_mul])
    smul_one := fun a ↦ Subtype.ext (by
      change P (σ a) * 1 * P (σ a)⁻¹ = 1
      rw [mul_one, hPinv])
    smul_mul := fun a x y ↦ Subtype.ext (by
      change P (σ a) * (x * y) * P (σ a)⁻¹ =
        P (σ a) * x * P (σ a)⁻¹ * (P (σ a) * y * P (σ a)⁻¹)
      simp only [mul_assoc, ← mul_assoc (P (σ a)⁻¹) (P (σ a)), hPinv', one_mul]) }

/-- The semidirect product `H ⊗_R R[Ω]` (`Ω = Ω^{u,J}`, `σ` the restriction to `𝒲^u`): Mathlib's
skew group algebra `SkewMonoidAlgebra H Ω` for the conjugation action `heckeAutAction`, with product
`(h ⊗ a)(h' ⊗ b) = h (a · h') ⊗ ab`, i.e. `(T_w ⊗ a)(T_{w'} ⊗ b) = T_w T_{σ a (w')} ⊗ ab`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §26.1, unnumbered, p. 123.
Catalogue: rt-con-group-u-j-semidirect-product-algebra-h-u-j. -/
def semidirectHeckeAlgebra
    (_hΩ : ∀ a i, ∃ j, σ a (cs.simple i) = cs.simple j ∧ p.a j = p.a i ∧ p.b j = p.b i) :
    Type _ :=
  SkewMonoidAlgebra (cs.iwahoriHeckeAlgebra p) Ω

/-- The ring structure of `H ⋊ R[Ω]` (`SkewMonoidAlgebra`'s, for `heckeAutAction`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §26.1, unnumbered, p. 123.
Catalogue: rt-con-group-u-j-semidirect-product-algebra-h-u-j. -/
instance (hΩ : ∀ a i, ∃ j, σ a (cs.simple i) = cs.simple j ∧ p.a j = p.a i ∧ p.b j = p.b i) :
    Ring (cs.semidirectHeckeAlgebra p σ hΩ) :=
  letI := cs.heckeAutAction p σ hΩ
  by delta semidirectHeckeAlgebra; infer_instance

/-- The `R`-algebra structure of `H ⋊ R[Ω]` (`SkewMonoidAlgebra`'s, for `heckeAutAction`; `P_{σ a}`
is `R`-linear, so `Ω` commutes with `R` on `H`): `r • (h ⊗ a) = (r • h) ⊗ a`, `r ↦ r ⊗ 1`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §26.1, unnumbered, p. 123.
Catalogue: rt-con-group-u-j-semidirect-product-algebra-h-u-j. -/
instance (hΩ : ∀ a i, ∃ j, σ a (cs.simple i) = cs.simple j ∧ p.a j = p.a i ∧ p.b j = p.b i) :
    Algebra R (cs.semidirectHeckeAlgebra p σ hΩ) :=
  letI := cs.heckeAutAction p σ hΩ
  letI : SMulCommClass Ω R (cs.iwahoriHeckeAlgebra p) := ⟨fun a r h ↦ Subtype.ext (by
    change _ * (r • (h : Module.End R (W →₀ R))) * _ = r • (_ * (h : Module.End R (W →₀ R)) * _)
    rw [mul_smul_comm, smul_mul_assoc])⟩
  by delta semidirectHeckeAlgebra; infer_instance

/-- The form `(h, h') = ε(a(h) h')` on `H`, `a = heckeIndexInversion` the anti-involution with
`a(v) = v`, `a(H_x) = H_{x⁻¹}`, `ε` the standard trace.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.2, unnumbered, p. 15.
Catalogue: rt-def-bilinear-form-hecke-algebra. -/
def heckeForm : cs.heckeAlgebra →ₗ[ℤ[T;T⁻¹]] cs.heckeAlgebra →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
  ((LinearMap.mul ℤ[T;T⁻¹] cs.heckeAlgebra).comp
    ((MulOpposite.opLinearEquiv ℤ[T;T⁻¹]).symm.toLinearMap ∘ₗ
      cs.heckeIndexInversion.toAlgHom.toLinearMap)).compr₂ cs.heckeTrace

end CoxeterSystem
