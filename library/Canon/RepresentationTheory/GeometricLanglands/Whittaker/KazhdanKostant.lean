import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Product
import Canon.RepresentationTheory.HarishChandraModule.Profinite
import Mathlib.Algebra.DirectSum.Module

noncomputable section

open HopfAlgebra

/-- An action of `𝔾ₘ` on an affine group `K` by automorphisms: for every regular function `f` on `K`
the function `f (t · κ)` is a finite sum of products `tⁿ g (κ)` with regular functions `g`.
See more: Raskin, W-algebras and Whittaker categories, §A.33, unnumbered.
Catalogue: rt-con-kazhdan-kostant-filtration. -/
structure ComplementaryLemmas.RegularFunctions.GmAction {k K : Type*} [Field k] [Group K]
    (S : ComplementaryLemmas.RegularFunctions k K) where
  /-- The automorphism of `K` that `t ∈ 𝔾ₘ` gives. -/
  toHom : kˣ →* MulAut K
  /-- The action is algebraic. -/
  exists_eq_sum : ∀ f ∈ S.toSubalgebra, ∃ (N : ℕ) (n : Fin N → ℤ) (g : Fin N → S.toSubalgebra),
    ∀ t κ, f (toHom t κ) = ∑ i, ((t ^ n i : kˣ) : k) * (g i : K → k) κ

namespace ComplementaryLemmas.RegularFunctions.GmAction

variable {k K : Type*} [Field k] [Group K] {S : ComplementaryLemmas.RegularFunctions k K} (A : S.GmAction)

/-- Every `t ∈ 𝔾ₘ` acts on `K` by an automorphism of affine groups. -/
theorem comp_mem (t : kˣ) (f : K → k) (hf : f ∈ S.toSubalgebra) :
    (fun κ ↦ f ((A.toHom t).toMonoidHom κ)) ∈ S.toSubalgebra := by
  obtain ⟨N, n, g, h⟩ := A.exists_eq_sum f hf
  have e : (fun κ ↦ f ((A.toHom t).toMonoidHom κ)) =
      ∑ i, ((t ^ n i : kˣ) : k) • (g i : K → k) := funext fun κ ↦ by
    rw [Finset.sum_apply]
    exact h t κ
  rw [e]
  exact sum_mem fun i _ ↦ S.toSubalgebra.smul_mem (g i).2 _

/-- The action of `t ∈ 𝔾ₘ` on the Lie algebra of `K`. -/
def onLie (t : kˣ) : PointDerivation k S.Ring →ₗ⁅k⁆ PointDerivation k S.Ring :=
  differential (A.toHom t).toMonoidHom (A.comp_mem t)

end ComplementaryLemmas.RegularFunctions.GmAction

namespace LieAlgebra

namespace ProfiniteHarishChandraDatum

variable {k h : Type*} [Field k] [Infinite k] [LieRing h] [LieAlgebra k h] {K ι : Type*} [Group K]
  [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] (D : ProfiniteHarishChandraDatum k h K ι)

/-- The datum of §A.33 on a profinite Harish-Chandra datum `(h, K)`: compatible `𝔾ₘ`-actions on
`h` (by Lie automorphisms preserving every `h_i`, locally finite on `h/h_i`: its weight vectors
span) and on `K` (preserving every `K_i`), and a character `ψ : K → 𝔾ₐ` of affine groups that is
equivariant for inverse homotheties, `ψ(t · κ) = t⁻¹ ψ(κ)`. The actions are compatible when `Ad` is
equivariant and `𝔾ₘ` acts on the Lie algebra `𝔨 ≤ h` of `K` through its action on `K`. The field `k`
is infinite: the `𝔾ₘ`-actions are read on `k`-points, and only over an infinite field do the
functions `t ↦ tᵐ` on `kˣ` separate the weights `m` (over `ZMod 2` every weight law is vacuous).
See more: Raskin, W-algebras and Whittaker categories, §A.33, unnumbered.
Catalogue: rt-con-kazhdan-kostant-filtration. -/
structure KazhdanKostantDatum [Infinite k] where
  /-- The action of `t ∈ 𝔾ₘ` on `h`. -/
  act : kˣ →* (Module.End k h)ˣ
  act_lie : ∀ t (x y : h), (act t : Module.End k h) ⁅x, y⁆ =
    ⁅(act t : Module.End k h) x, (act t : Module.End k h) y⁆
  /-- The weight space `h(m)`. -/
  weight : ℤ → Submodule k h
  act_of_mem_weight : ∀ t m, ∀ x ∈ weight m, (act t : Module.End k h) x = ((t ^ m : kˣ) : k) • x
  act_mem_ideal : ∀ i t, ∀ x ∈ D.profinite.ideal i, (act t : Module.End k h) x ∈ D.profinite.ideal i
  /-- `𝔾ₘ` acts locally finitely on `h/h_i`: the weight vectors span it. -/
  iSup_weight_sup_ideal : ∀ i, (⨆ m, weight m) ⊔ (D.profinite.ideal i : Submodule k h) = ⊤
  /-- The action of `𝔾ₘ` on `K`. -/
  actK : D.pair.regular.GmAction
  actK_mem_subgroup : ∀ i t, ∀ κ ∈ D.subgroup i, actK.toHom t κ ∈ D.subgroup i
  act_Ad : ∀ t κ (x : h), (act t : Module.End k h) ((D.pair.Ad κ : Module.End k h) x) =
    (D.pair.Ad (actK.toHom t κ) : Module.End k h) ((act t : Module.End k h) x)
  /-- On the Lie algebra of `K` the two actions of `𝔾ₘ` agree. -/
  act_lieEquiv : ∀ t ξ, (act t : Module.End k h) (D.pair.lieEquiv ξ) =
    D.pair.lieEquiv (actK.onLie t ξ)
  /-- The character `ψ : K → 𝔾ₐ`. -/
  psi : K →* Multiplicative k
  /-- `ψ` is a regular function. -/
  psi_mem : (fun κ ↦ (psi κ).toAdd) ∈ D.pair.regular.toSubalgebra
  /-- `ψ` is equivariant for the inverse homotheties of `𝔾ₐ`. -/
  psi_actK : ∀ t κ, (psi (actK.toHom t κ)).toAdd = ((t⁻¹ : kˣ) : k) * (psi κ).toAdd

namespace KazhdanKostantDatum

variable {D} (E : D.KazhdanKostantDatum) (V : Type*) [AddCommGroup V] [Module k V]
  [LieRingModule h V] [LieModule k h V]

/-- The derivative `ψ : 𝔨 → k` at the unit of the character `ψ : K → 𝔾ₐ`.
See more: Raskin, W-algebras and Whittaker categories, §A.33, unnumbered.
Catalogue: rt-con-kazhdan-kostant-filtration. -/
def _root_.ComplementaryLemmas.KazhdanKostant.lieCharacter :
    PointDerivation k D.pair.regular.Ring →ₗ[k] k :=
  (PointDerivation.toForm k D.pair.regular.Ring).flip (D.pair.regular.toRing _ E.psi_mem)

/-- A weakly `K`-equivariant filtered `h`-module with its weak `𝔾ₘ`-equivariance: an object of
`Fil^{PBW} h-mod^{K,w}` (read on objects), from which a module twisted by `ψ` is made.

The group `K` acts algebraically on `V`, compatibly with `h` and keeping the filtration. The
equivariance is weak: the derivative of this action need not be the action of `𝔨 ≤ h`. The action of
`𝔾ₘ` is given by a grading `V = ⊕ V(n)` (`t` acts on `V(n)` by `tⁿ`), it is compatible with the
actions of `h` and `K`, and the filtration is by graded subspaces. The object of `h-mod^{K,ψ}` that
`V` defines is its quotient by `ComplementaryLemmas.KazhdanKostant.relations`.
See more: Raskin, W-algebras and Whittaker categories, §A.33, unnumbered.
Catalogue: rt-con-kazhdan-kostant-filtration. -/
structure GradedModule [LieModule k h V] extends ComplementaryLemmas.FilteredLieModule k h V where
  /-- The action of `K` on `V`. -/
  rep : Representation k K V
  /-- The derivative of the action of `K`. -/
  derivative : PointDerivation k D.pair.regular.Ring → Module.End k V
  /-- The action of `K` is algebraic. -/
  isAlgebraic : D.pair.regular.IsAlgebraic rep derivative
  /-- `κ (x v) = (Ad κ x)(κ v)`. -/
  rep_lie : ∀ κ (x : h) (v : V), rep κ ⁅x, v⁆ = ⁅(D.pair.Ad κ : Module.End k h) x, rep κ v⁆
  /-- `K` preserves each `F_p V`. -/
  rep_mem : ∀ (κ : K) (p : ℤ), filt p ≤ (filt p).comap (rep κ)
  /-- Every vector is killed by some `h_i` and fixed by `K_i`. -/
  discrete : ∀ v : V, ∃ i, (∀ x ∈ D.profinite.ideal i, ⁅x, v⁆ = 0) ∧ ∀ κ ∈ D.subgroup i, rep κ v = v
  /-- The action of `t ∈ 𝔾ₘ` on `V`. -/
  gm : Representation k kˣ V
  /-- The weight space `V(n)`. -/
  grading : ℤ → Submodule k V
  isInternal : DirectSum.IsInternal grading
  gm_of_mem : ∀ t n, ∀ v ∈ grading n, gm t v = ((t ^ n : kˣ) : k) • v
  /-- `t · (x v) = (t · x)(t · v)`. -/
  gm_lie : ∀ t (x : h) (v : V), gm t ⁅x, v⁆ = ⁅(E.act t : Module.End k h) x, gm t v⁆
  /-- `t · (κ v) = (t · κ)(t · v)`. -/
  gm_rep : ∀ t κ (v : V), gm t (rep κ v) = rep (E.actK.toHom t κ) (gm t v)
  /-- The filtration is by graded subspaces. -/
  filt_le : ∀ p, filt p ≤ ⨆ n, filt p ⊓ grading n

variable {E V}

/-- The relations of the module twisted by `ψ`: on the quotient of `V` by them an element `ξ` of the
Lie algebra `𝔨 ≤ h` of `K` acts by the derivative of the action of `K` plus the number `ψ(ξ)`, and
it is the largest quotient of the `h`-module `V` with this property.
See more: Raskin, W-algebras and Whittaker categories, §A.33, unnumbered.
Catalogue: rt-con-kazhdan-kostant-filtration. -/
def _root_.ComplementaryLemmas.KazhdanKostant.relations (M : E.GradedModule V) : LieSubmodule k h V :=
  LieSubmodule.lieSpan k h {w | ∃ ξ v, w = ⁅(D.pair.lieEquiv ξ : h), v⁆ -
    (M.derivative ξ v + ComplementaryLemmas.KazhdanKostant.lieCharacter E ξ • v)}

open ComplementaryLemmas.KazhdanKostant

/-- The Kazhdan–Kostant filtration on the module `V_ψ = V ⧸ relations M` twisted by `ψ`: the image
of `⊕_n F_{p-n} V ∩ V(n)`, so a vector of PBW degree `d` and weight `n` gives one of KK degree `d + n`
(the twist along `Γ`). An element `ξ ∈ 𝔨` of weight `-1` acts on the graded pieces by the number
`ψ(ξ)`.
See more: Raskin, W-algebras and Whittaker categories, §A.33, unnumbered.
Catalogue: rt-con-kazhdan-kostant-filtration. -/
def GradedModule.kkFiltration (M : E.GradedModule V) (p : ℤ) : Submodule k (V ⧸ relations M) :=
  (⨆ n, M.filt (p - n) ⊓ M.grading n).map (LieSubmodule.Quotient.mk' (relations M)).toLinearMap

/-- The PBW/KK bifiltration on the module `V_ψ = V ⧸ relations M` twisted by `ψ`: the image of
`⊕_n F_a V ∩ F_{b-n} V ∩ V(n)`, so a vector of PBW degree `d` and weight `n` gives one of bidegree
`(d, d + n)`.
See more: Raskin, W-algebras and Whittaker categories, §A.33, unnumbered.
Catalogue: rt-con-kazhdan-kostant-filtration. -/
def GradedModule.bifiltration (M : E.GradedModule V) (a b : ℤ) : Submodule k (V ⧸ relations M) :=
  (⨆ n, M.filt a ⊓ M.filt (b - n) ⊓ M.grading n).map
    (LieSubmodule.Quotient.mk' (relations M)).toLinearMap

end KazhdanKostantDatum

end ProfiniteHarishChandraDatum

variable (k V : Type*) [Field k] [AddCommGroup V] [Module k V]

/-- An object of `Fil^{PBW} C^{𝔾ₐ,w}` with its weak `𝔾ₘ`-equivariance, read on objects: a graded
filtered vector space with the action of `O(A¹_Lie) = k[x]`, `x ∈ Lie 𝔾ₐ` of weight `-1` (inverse
homotheties) and PBW degree `1`, the filtration being by graded subspaces.
See more: Raskin, W-algebras and Whittaker categories, §A.25.
Catalogue: rt-con-bifiltration-whittaker-coinvariants-ga-category-inducing-pbw. -/
structure FilteredWeakGaModule where
  /-- The action of `x ∈ Lie 𝔾ₐ`, the coordinate of `A¹_Lie`. -/
  lie : Module.End k V
  /-- The weight space `V(n)`. -/
  grading : ℤ → Submodule k V
  isInternal : DirectSum.IsInternal grading
  /-- The PBW filtration. -/
  filt : ℤ → Submodule k V
  mono : Monotone filt
  filt_le : ∀ p, filt p ≤ ⨆ n, filt p ⊓ grading n
  /-- `x` has weight `-1`. -/
  lie_mem_grading : ∀ n, ∀ v ∈ grading n, lie v ∈ grading (n - 1)
  /-- `x` has PBW degree `1`. -/
  lie_mem_filt : ∀ p, ∀ v ∈ filt p, lie v ∈ filt (p + 1)

namespace FilteredWeakGaModule

variable {k V}

/-- The kernel `(x - ψ(x))V = (x - 1)V` of `V → V_{𝔾ₐ,ψ}`, the heart of the fibre of `C^{𝔾ₐ,w}` at
`ψ`: the Whittaker coinvariants are `V ⧸ M.whittakerKernel`.
See more: Raskin, W-algebras and Whittaker categories, §A.25.
Catalogue: rt-con-bifiltration-whittaker-coinvariants-ga-category-inducing-pbw. -/
def whittakerKernel (M : FilteredWeakGaModule k V) : Submodule k V :=
  LinearMap.range (M.lie - 1)

/-- The bifiltration `BiFil C^{𝔾ₐ,ψ}` on the Whittaker coinvariants `V/(x - 1)V`: the image of the
bifiltration `F_{a,b} V = ⊕_n F_a V ∩ F_{b-n} V ∩ V(n)` of `C^{𝔾ₐ,w}` (restriction along `Δ`).
See more: Raskin, W-algebras and Whittaker categories, §A.25.
Catalogue: rt-con-bifiltration-whittaker-coinvariants-ga-category-inducing-pbw. -/
def whittakerBifiltration (M : FilteredWeakGaModule k V) (a b : ℤ) :
    Submodule k (V ⧸ M.whittakerKernel) :=
  (⨆ n, M.filt a ⊓ M.filt (b - n) ⊓ M.grading n).map M.whittakerKernel.mkQ

end FilteredWeakGaModule

end LieAlgebra
