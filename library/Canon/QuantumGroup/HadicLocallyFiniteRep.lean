/-
Locally finite representations of the h-adic quantum group of a reductive datum.
-/
import Canon.QuantumGroup.HadicWeightRep

/-!
# The category `Rep_ħ G` of locally finite representations of the h-adic quantum group

Let `𝔥` be a complex vector space of finite dimension, the Lie algebra of a maximal torus `T`
of a connected reductive group `G`, let `Λ` be a group of linear forms on `𝔥`, the character
lattice of `T`, let `B` be a symmetric bilinear form on the dual of `𝔥` and let `α i` be the simple
roots, with `a i j = 2 (α i, α j) / (α i, α i)` the Cartan matrix (`QuantumGroup.IsCartanForm`).
The ring of scalars is the ring `ℂ⟦X⟧` of formal power series in `ħ = X`, and `q = exp ħ`.

A module over the Drinfeld–Jimbo quantum group `U_ħ(𝔤)` of these data is given by the action of
`𝔥` and of the generators `E i`, `F i`.  It is locally finite when it is the union of submodules
`N`, stable under these operators, such that

* `N` is free of finite rank over `ℂ⟦X⟧`;
* the relations of `U_ħ(𝔤)` hold on `N`, where the relation
  `(q_i - q_i⁻¹) [E i, F j] = δ_ij (K_i - K_i⁻¹)` with `K_i = exp (ħ h_i)` is read modulo every
  power of `ħ`, the exponential being replaced by its truncations;
* the reduction of `N` modulo `ħ`, a module over the Lie algebra `𝔤`, integrates to `G`: the
  elements of `𝔥` act on it diagonally with weights in `Λ`.

The locally finite modules and the linear maps that commute with the action form the category
`Rep_ħ G`, the formal counterpart of the category `Rep_q G`.

## Main definitions

* `QuantumGroup.HadicLocallyFiniteRep.IsFiniteSubmodule`: the submodules `N` above.
* `QuantumGroup.HadicLocallyFiniteRep Λ B α`: the locally finite modules.
* `QuantumGroup.HadicLocallyFiniteRep.Hom`: the linear maps that commute with the action.
* `QuantumGroup.HadicLocallyFiniteRep.category`: the category `Rep_ħ G`.
-/

open PowerSeries CategoryTheory

noncomputable section

namespace QuantumGroup

namespace HadicLocallyFiniteRep

open HadicWeightRep

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} {M : Type*} [AddCommGroup M]
  [Module ℂ⟦X⟧ M]

/-- The unit `q_μ = q ^ ((μ, μ) / 2)` of the ring `ℂ⟦X⟧`, for a linear form `μ` on `𝔥` and the
form `(μ, μ) = B μ μ`: for a simple root `α i` it is `q_i`. -/
def qRoot (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)) (μ : Module.Dual ℂ 𝔥) : ℂ⟦X⟧ˣ :=
  hadicPow (B μ μ / 2)

/-- The Cartan number `a_μν = 2 (μ, ν) / (μ, μ)` of two linear forms `μ`, `ν` on `𝔥` for the
form `B`, with its symmetric pairing `(μ, ν)`: for two simple roots `α i`, `α j` it is the
entry `a_ij` of the Cartan matrix.  It is used for `(μ, μ) ≠ 0` only. -/
def cartanNumber (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)) (μ ν : Module.Dual ℂ 𝔥) : ℂ :=
  2 * pairing B μ ν / B μ μ

/-- The truncation `∑_{m < n} (ħ^m / m!) A^m` of the exponential `exp (ħ A)` of an operator `A`
on a module over the ring `ℂ⟦X⟧` of formal power series in `ħ = X`: it is `exp (ħ A)` modulo
`ħ^n`. -/
def expTrunc (n : ℕ) (A : Module.End ℂ⟦X⟧ M) : Module.End ℂ⟦X⟧ M :=
  ∑ m ∈ Finset.range n, (C ((m.factorial : ℂ)⁻¹) * X ^ m) • A ^ m

/-- The vectors of a submodule `N` that have the weight `l` modulo `ħ`: the `v` in `N` with
`H x v - l x • v` in `ħ N` for all `x` in `𝔥`.  They form a submodule, which contains `ħ N`
when `N` is stable under the operators `H x`; its image in `N / ħ N` is the weight space of
weight `l` of the reduction of `N` modulo `ħ`. -/
def residualWeightSpace (H : 𝔥 → Module.End ℂ⟦X⟧ M) (N : Submodule ℂ⟦X⟧ M)
    (l : Module.Dual ℂ 𝔥) : Submodule ℂ⟦X⟧ M where
  carrier := {v | v ∈ N ∧ ∀ x, ∃ w ∈ N, H x v - C (l x) • v = (X : ℂ⟦X⟧) • w}
  add_mem' := by
    rintro v v' ⟨hv, h⟩ ⟨hv', h'⟩
    refine ⟨N.add_mem hv hv', fun x => ?_⟩
    obtain ⟨w, hw, e⟩ := h x
    obtain ⟨w', hw', e'⟩ := h' x
    exact ⟨w + w', N.add_mem hw hw', by rw [map_add, smul_add, smul_add, ← e, ← e']; abel⟩
  zero_mem' := ⟨N.zero_mem, fun x => ⟨0, N.zero_mem, by rw [map_zero, smul_zero, smul_zero,
    sub_zero]⟩⟩
  smul_mem' := by
    rintro c v ⟨hv, h⟩
    refine ⟨N.smul_mem c hv, fun x => ?_⟩
    obtain ⟨w, hw, e⟩ := h x
    exact ⟨c • w, N.smul_mem c hw, by rw [map_smul, smul_comm _ c, ← smul_sub, e, smul_comm]⟩

/-- A submodule `N` of a module over `ℂ⟦X⟧` with operators `H x` for `x` in `𝔥`, and `E i`,
`F i` for each simple root, is a **finite-rank submodule over the h-adic quantum group**
`U_ħ(𝔤)` whose reduction modulo `ħ` integrates to the group, when

* `N` is free of finite rank over `ℂ⟦X⟧` and stable under the operators;
* on `N` the operators `H x` are additive and linear in `x` and commute with each other,
  `[H x, E i] = α i x • E i` and `[H x, F i] = -α i x • F i`;
* for the element `h` of `𝔥` with `l h = (l, α i)` for all linear forms `l`, so that
  `K_i = exp (ħ H h)`, and for every `n`, on `N` the operator
  `(q_i - q_i⁻¹) [E i, F j] - δ_ij (K_i - K_i⁻¹)` takes its values in `ħ^n N`, where
  `K_i` and `K_i⁻¹` are replaced by the truncations of the exponentials of `ħ H h` and
  `-ħ H h`, and `q_i = q ^ ((α i, α i) / 2)` (`qRoot`);
* the quantum Serre relations hold on `N` for `E i`, `E j` and for `F i`, `F j`, `i ≠ j`, at
  `q_i` with exponent `1 - a_ij`, where `a_ij = 2 (α i, α j) / (α i, α i)` (`cartanNumber`);
* `N` is spanned by its vectors that have a weight `l` in `Λ` modulo `ħ`: on `N / ħ N` the
  elements of `𝔥` act diagonally with weights in `Λ`. -/
def IsFiniteSubmodule [DecidableEq ι] (Λ : AddSubgroup (Module.Dual ℂ 𝔥))
    (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)) (α : ι → Module.Dual ℂ 𝔥)
    (H : 𝔥 → Module.End ℂ⟦X⟧ M) (E F : ι → Module.End ℂ⟦X⟧ M) (N : Submodule ℂ⟦X⟧ M) : Prop :=
  Module.Free ℂ⟦X⟧ N ∧ Module.Finite ℂ⟦X⟧ N ∧
    (∀ v ∈ N, (∀ x, H x v ∈ N) ∧ (∀ i, E i v ∈ N) ∧ ∀ i, F i v ∈ N) ∧
    (∀ v ∈ N, (∀ x y, H (x + y) v = H x v + H y v) ∧
      (∀ (c : ℂ) x, H (c • x) v = C c • H x v) ∧ ∀ x y, H x (H y v) = H y (H x v)) ∧
    (∀ v ∈ N, ∀ x i, H x (E i v) - E i (H x v) = C (α i x) • E i v ∧
      H x (F i v) - F i (H x v) = -(C (α i x) • F i v)) ∧
    (∀ v ∈ N, ∀ i j, ∀ h : 𝔥, (∀ l, l h = pairing B l (α i)) → ∀ n : ℕ, ∃ w ∈ N,
      ((qRoot B (α i) : ℂ⟦X⟧) - (↑(qRoot B (α i))⁻¹ : ℂ⟦X⟧)) • (E i (F j v) - F j (E i v)) -
        (if i = j then expTrunc n (H h) v - expTrunc n (-H h) v else 0) =
      (X : ℂ⟦X⟧) ^ n • w) ∧
    (∀ v ∈ N, ∀ i j, i ≠ j → ∀ n : ℕ, B (α i) (α i) ≠ 0 →
      (n : ℂ) = 1 - cartanNumber B (α i) (α j) →
        qSerre ℂ⟦X⟧ (qRoot B (α i)) n (E i) (E j) v = 0 ∧
          qSerre ℂ⟦X⟧ (qRoot B (α i)) n (F i) (F j) v = 0) ∧
    ∀ v ∈ N, v ∈ ⨆ l : Λ, residualWeightSpace H N l

end HadicLocallyFiniteRep

/-- A locally finite module over the h-adic quantum group `U_ħ(𝔤)`: a module `M` over the ring
`ℂ⟦X⟧` of formal power series in `ħ = X` with operators `H x` for `x` in `𝔥`, and `E i`, `F i`
for each simple root, such that every vector of `M` lies in a submodule `N`, stable under the
operators, which is free of finite rank over `ℂ⟦X⟧`, on which the relations of `U_ħ(𝔤)` hold,
and whose reduction modulo `ħ` is spanned by weight vectors of `𝔥` with weights in `Λ`
(`QuantumGroup.HadicLocallyFiniteRep.IsFiniteSubmodule`).  The data `Λ`, `B`, `α` are the allowed
weights, the invariant form and the simple roots of a Cartan matrix (`QuantumGroup.IsCartanForm`). -/
structure HadicLocallyFiniteRep {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] [Module.Finite ℂ 𝔥]
    {ι : Type*} [DecidableEq ι] (Λ : AddSubgroup (Module.Dual ℂ 𝔥))
    (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)) (α : ι → Module.Dual ℂ 𝔥)
    [IsCartanForm B α] where
  /-- The underlying module over `ℂ⟦X⟧`. -/
  M : Type
  [addCommGroup : AddCommGroup M]
  [module : Module ℂ⟦X⟧ M]
  /-- The action of the elements of `𝔥`. -/
  H : 𝔥 → Module.End ℂ⟦X⟧ M
  /-- The action of the generators `E i`. -/
  E : ι → Module.End ℂ⟦X⟧ M
  /-- The action of the generators `F i`. -/
  F : ι → Module.End ℂ⟦X⟧ M
  /-- Every vector lies in a finite-rank submodule over `U_ħ(𝔤)` whose reduction modulo `ħ`
  integrates to the group. -/
  exists_isFiniteSubmodule : ∀ v : M, ∃ N : Submodule ℂ⟦X⟧ M,
    v ∈ N ∧ HadicLocallyFiniteRep.IsFiniteSubmodule Λ B α H E F N

namespace HadicLocallyFiniteRep

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] [Module.Finite ℂ 𝔥] {ι : Type*}
  [DecidableEq ι] {Λ : AddSubgroup (Module.Dual ℂ 𝔥)}
  {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)} {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α]

instance instAddCommGroup (M : HadicLocallyFiniteRep Λ B α) : AddCommGroup M.M :=
  M.addCommGroup

instance instModule (M : HadicLocallyFiniteRep Λ B α) : Module ℂ⟦X⟧ M.M :=
  M.module

/-- A morphism of locally finite modules over the h-adic quantum group: a linear map over
`ℂ⟦X⟧` that commutes with the operators `H x`, `E i` and `F i`. -/
@[ext]
structure Hom (M N : HadicLocallyFiniteRep Λ B α) where
  /-- The underlying linear map. -/
  hom : M.M →ₗ[ℂ⟦X⟧] N.M
  comm_H : ∀ x, hom ∘ₗ M.H x = N.H x ∘ₗ hom
  comm_E : ∀ i, hom ∘ₗ M.E i = N.E i ∘ₗ hom
  comm_F : ∀ i, hom ∘ₗ M.F i = N.F i ∘ₗ hom

/-- The category **`Rep_ħ G`** of locally finite modules over the h-adic quantum group
`U_ħ(𝔤)`, the formal counterpart of the category `Rep_q G`.  Here `𝔥` is a complex vector
space of finite dimension, and `Λ`, `B`, `α i` are a group of linear forms on `𝔥`, a bilinear
form on the dual of `𝔥` and linear forms on `𝔥` that are the allowed weights, the form and the
simple roots of a Cartan matrix (`QuantumGroup.IsCartanForm`): for a connected reductive group `G` with a
maximal torus `T` these are the Lie algebra of `T`, on which the Cartan part of `U_ħ(𝔤)` is
built, the character lattice `X*(T)`, the form induced by an invariant form and the simple
roots.  The ring of scalars is the ring `ℂ⟦X⟧` of formal power series in `ħ = X`.

An object is a module `M` over `ℂ⟦X⟧` with operators `H x` for `x` in `𝔥`, and `E i`, `F i` for
each simple root, the action of the generators of `U_ħ(𝔤)`, that is locally finite: `M` is the
union of submodules `N`, stable under these operators, which are free of finite rank over
`ℂ⟦X⟧`, on which the relations of `U_ħ(𝔤)` hold, and whose reduction `N / ħ N`, a module over
the Lie algebra `𝔤`, integrates to `G`: the elements of `𝔥` act on it diagonally with weights
in `Λ` (`QuantumGroup.HadicLocallyFiniteRep.IsFiniteSubmodule`).  A morphism from `M` to `N` is
a linear map over `ℂ⟦X⟧` that commutes with the operators `H x`, `E i` and `F i`; morphisms are
composed as maps.

See more: bzbj-integrating-quantum-groups p.50
See more: bzbj-integrating-quantum-groups p.50
Convention: a module over `U_ħ(𝔤)` is given by the operators of `𝔥`, `E_i`, `F_i`; `q = exp X`; the relation with `K_i = exp (ħ h_i)` is read modulo every power of `ħ`, through truncated exponentials; a reduction modulo `ħ` integrates to `G` when `𝔥` acts on it diagonally with weights in `Λ`. -/
@[instance_reducible]
def category : Category (HadicLocallyFiniteRep Λ B α) where
  Hom M N := Hom M N
  id M := ⟨LinearMap.id, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  comp f g := ⟨g.hom ∘ₗ f.hom,
    fun x => by rw [LinearMap.comp_assoc, f.comm_H, ← LinearMap.comp_assoc, g.comm_H,
      LinearMap.comp_assoc],
    fun i => by rw [LinearMap.comp_assoc, f.comm_E, ← LinearMap.comp_assoc, g.comm_E,
      LinearMap.comp_assoc],
    fun i => by rw [LinearMap.comp_assoc, f.comm_F, ← LinearMap.comp_assoc, g.comm_F,
      LinearMap.comp_assoc]⟩

instance instCategory : Category (HadicLocallyFiniteRep Λ B α) :=
  category

end HadicLocallyFiniteRep

end QuantumGroup
