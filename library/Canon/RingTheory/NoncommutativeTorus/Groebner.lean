import Canon.RingTheory.NoncommutativeTorus.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Order.PiLex
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

universe u

namespace Pi

variable {ι α : Type*} {n : ℕ}

/-- The word `(k e₁, …, k eₙ)` of a weight `k : ι → α` read along an indexing `I : ι ≃ Fin n`
(`eᵢ = I⁻¹ i`), in `Lex (Fin n → α)`; `≺_I` is the pullback of the lexicographic order along it.
See more: Korinman, Unicity for representations of reduced stated skein algebras, §5.1, unnumbered.
Catalogue: qt-not-lexicographic-order. -/
def indexedLex (I : ι ≃ Fin n) (k : ι → α) : Lex (Fin n → α) := toLex (k ∘ I.symm)

/-- The lexicographic total order `≺_I` on `ι → α` determined by an indexing `I : ι ≃ Fin n`:
`k ≺_I k'` iff for some `i`, `k eⱼ = k' eⱼ` for all `j < i` and `k eᵢ < k' eᵢ`. On Korinman's
lattice `K_Δ ⊆ ℤ^{E(Δ)}` of balanced weights it restricts to the order `≺_I` on `K_Δ`.
See more: Korinman, Unicity for representations of reduced stated skein algebras, §5.1, unnumbered.
Catalogue: qt-not-lexicographic-order. -/
@[instance_reducible]
noncomputable def indexedLexOrder [LinearOrder α] (I : ι ≃ Fin n) : LinearOrder (ι → α) :=
  LinearOrder.lift' (indexedLex I) fun k k' h => funext fun e => by
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
      congrFun (toLex.injective h) (I e)

/-- The extension of `≺_I` to `(ι → α) ∪ {−∞}`, with `−∞ = ⊥ ≺_I k` for every `k`.
See more: Korinman, Unicity for representations of reduced stated skein algebras, §5.1, unnumbered.
Catalogue: qt-not-lexicographic-order. -/
@[instance_reducible]
noncomputable def indexedLexOrderWithBot [LinearOrder α] (I : ι ≃ Fin n) :
    LinearOrder (WithBot (ι → α)) :=
  LinearOrder.lift' (WithBot.map (indexedLex I)) <| WithBot.map_injective fun k k' h =>
    funext fun e => by
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
        congrFun (toLex.injective h) (I e)

end Pi

namespace QuantumTorus

variable {k : Type u} [CommRing k] (t : kˣ)

/-- The unit `δ_x ↦ w(x) δ_{x+a}` of `End_k(k[ℤ²])` (inverse `δ_x ↦ w(x-a)⁻¹ δ_{x-a}`), the
building block of the regular representation of the noncommutative torus.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered.
Catalogue: qt-def-lexicographic-monomial-order-and-leading-term. -/
noncomputable def regShift (a : ℤ × ℤ) (w : ℤ × ℤ → kˣ) : (Module.End k (ℤ × ℤ →₀ k))ˣ where
  val := Finsupp.linearCombination k fun x => Finsupp.single (x + a) (w x : k)
  inv := Finsupp.linearCombination k fun x => Finsupp.single (x - a) (((w (x - a))⁻¹ : kˣ) : k)
  val_inv := Finsupp.lhom_ext fun x c => by
    simp only [Module.End.mul_apply, Finsupp.linearCombination_single, Finsupp.smul_single,
      smul_eq_mul, sub_add_cancel, Units.inv_mul_cancel_right, Module.End.one_apply]
  inv_val := Finsupp.lhom_ext fun x c => by
    simp only [Module.End.mul_apply, Finsupp.linearCombination_single, Finsupp.smul_single,
      smul_eq_mul, add_sub_cancel_right, Units.mul_inv_cancel_right, Module.End.one_apply]

/-- The regular representation of `C_t[l^{±1}, m^{±1}]` on `k[ℤ²]`:
`l δ_{(r,s)} = t^s δ_{(r+1,s)}`, `m δ_{(r,s)} = t^{-r} δ_{(r,s+1)}`, so `e_{p,q} δ_0 = δ_{(p,q)}`.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered.
Catalogue: qt-def-lexicographic-monomial-order-and-leading-term. -/
noncomputable def regRep : QuantumTorus k t →ₐ[k] Module.End k (ℤ × ℤ →₀ k) := by
  refine lift (A := Module.End k (ℤ × ℤ →₀ k)) t (regShift (1, 0) fun x : ℤ × ℤ => t ^ x.2)
    (regShift (0, 1) fun x : ℤ × ℤ => t ^ (-x.1)) ?_
  refine Finsupp.lhom_ext fun x c => ?_
  have key : t ^ (-x.1) * t ^ (x.2 + 1) = t ^ 2 * (t ^ x.2 * t ^ (-(x.1 + 1))) := by group
  have key' := congrArg (fun u : kˣ => (u : k)) key
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, zpow_neg] at key'
  simp only [regShift, Prod.snd_sub, sub_zero, zpow_neg, Prod.fst_sub, inv_inv,
    Module.End.mul_apply, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul,
    add_assoc, Prod.mk_add_mk, zero_add, add_zero, Prod.snd_add, commScalar,
    Units.val_pow_eq_pow_val, LinearMap.smul_apply, Prod.fst_add]
  congr 1
  linear_combination c * key'

/-- The coefficients `α_{p,q}` of `f = Σ α_{p,q} e_{p,q}` in Rieffel's basis `e_{p,q}`, read off
as the vector `f · δ_{(0,0)}` of the regular representation.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered.
Catalogue: qt-def-lexicographic-monomial-order-and-leading-term. -/
noncomputable def coeff (f : QuantumTorus k t) : ℤ × ℤ →₀ k :=
  regRep t f (Finsupp.single 0 1)

/-- The power product (monomial) `l^p m^q` of the quantum plane `C_t[l, m]`, for `(p, q) ∈ ℕ²`.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered.
Catalogue: qt-def-lexicographic-monomial-order-and-leading-term. -/
noncomputable def monomial (e : ℕ × ℕ) : quantumPlane t :=
  ⟨(l t : QuantumTorus k t) ^ e.1 * (m t : QuantumTorus k t) ^ e.2,
    mul_mem (pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) _)
      (pow_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))) _)⟩

/-- The coefficients `α_{p,q}`, `(p, q) ∈ ℕ²`, of an element `f = Σ α_{p,q} e_{p,q}` of `C_t[l, m]`.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered.
Catalogue: qt-def-lexicographic-monomial-order-and-leading-term. -/
noncomputable def planeCoeff (f : quantumPlane t) : ℕ × ℕ →₀ k :=
  Finsupp.comapDomain (fun e : ℕ × ℕ => ((e.1 : ℤ), (e.2 : ℤ))) (coeff t f)
    fun a _ b _ h => by simpa only [Prod.ext_iff, Nat.cast_inj] using h

/-- The exponent `(p, q)` of the leading power product `l^p m^q` of `f ∈ C_t[l, m]`: the largest
`(p, q)` with `α_{p,q} ≠ 0` for the lexicographic order (`l^p m^q < l^r m^s` iff `p < r`, or `p = r`
and `q < s`); it is `⊥` exactly when `f = 0`.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered.
Catalogue: qt-def-lexicographic-monomial-order-and-leading-term. -/
noncomputable def leadingExp (f : quantumPlane t) : WithBot (ℕ ×ₗ ℕ) :=
  ((planeCoeff t f).support.map toLex.toEmbedding).max

/-- The leading coefficient `α_{p,q}` of `f ∈ C_t[l, m]` (`0` for `f = 0`).
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered.
Catalogue: qt-def-lexicographic-monomial-order-and-leading-term. -/
noncomputable def leadingCoeff (f : quantumPlane t) : k :=
  planeCoeff t f (ofLex ((leadingExp t f).unbotD (toLex (0, 0))))

/-- The leading term `lt(f) = α_{p,q} e_{p,q} = α_{p,q} t^{-pq} l^p m^q` of `f ∈ C_t[l, m]`, the
term of `f` at its leading power product (`0` for `f = 0`). This differs from the source,
which prints `lt(f) = α_{p,q} l^p m^q`; the value here is the printed one times the unit
`t^{-pq}`.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered.
Catalogue: qt-def-lexicographic-monomial-order-and-leading-term. -/
noncomputable def leadingTerm (f : quantumPlane t) : quantumPlane t :=
  let e := ofLex ((leadingExp t f).unbotD (toLex (0, 0)))
  (leadingCoeff t f * ((t ^ (-((e.1 * e.2 : ℕ) : ℤ)) : kˣ) : k)) • monomial t e

/-- `G` is a Gröbner basis of the left ideal `I` of `C_t[l, m]`: `G ⊆ I` and the left ideal
generated by the leading terms of `G` equals the one generated by the leading terms of `I`.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered.
Catalogue: qt-def-gr-bner-basis. -/
def IsGroebnerBasis (I : Ideal (quantumPlane t)) (G : Set (quantumPlane t)) : Prop :=
  G ⊆ I ∧ Ideal.span (leadingTerm t '' G) = Ideal.span (leadingTerm t '' (I : Set (quantumPlane t)))

/-- A Gröbner basis `G` of `I` is minimal if no two distinct members have the same leading power
product. This is the condition in the source. Other texts also forbid that the leading power product
of one member divides that of another, so `{1, l}` is minimal here but not there. A reduced basis,
the only kind that the source calls minimal, meets both conditions.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered.
Catalogue: qt-def-minimal-gr-bner-basis. -/
def IsMinimalGroebnerBasis (I : Ideal (quantumPlane t)) (G : Set (quantumPlane t)) : Prop :=
  IsGroebnerBasis t I G ∧ G.Pairwise fun f g => leadingExp t f ≠ leadingExp t g

/-- A Gröbner basis `G` of `I` is reduced if no power product `l^{e₁} m^{e₂}` occurring in a member
`f` is divisible by the leading power product `l^{d₁} m^{d₂}` of another member `g` (`d ≤ e`).
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered.
Catalogue: qt-def-reduced-gr-bner-basis. -/
def IsReducedGroebnerBasis (I : Ideal (quantumPlane t)) (G : Set (quantumPlane t)) : Prop :=
  IsGroebnerBasis t I G ∧ G.Pairwise fun f g =>
    ∀ e ∈ (planeCoeff t f).support, ∀ d : ℕ × ℕ, leadingExp t g = ↑(toLex d) → ¬ d ≤ e

end QuantumTorus
