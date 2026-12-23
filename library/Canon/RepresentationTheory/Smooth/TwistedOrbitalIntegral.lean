import Canon.Algebra.Group.Isomorphism
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Data.List.OfFn

namespace Subgroup

variable {G : Type*} [Group G]

/-- The `σ`-twisted centraliser `C_γσ = {g ∈ G : σ(g)⁻¹ γ g = γ}` of `γ ∈ G` for an automorphism
`σ` of `G`, i.e. the `g` with `σ(g) = γ g γ⁻¹`: the equaliser of `σ` and conjugation by `γ`.
For `σ = id` it is the centraliser of `γ`.
See more: getz-hahn, §12.12, unnumbered (p. 72, prose, 'The simple twisted trace formula').
Catalogue: nt-def-twisted-centralizer. -/
def twistedCentralizer (σ : MulAut G) (γ : G) : Subgroup G :=
  MonoidHom.eqLocus σ.toMonoidHom (MulAut.conj γ).toMonoidHom

end Subgroup

namespace MulAut

variable {G : Type*} [Group G]

/-- A `Θ`-twisted `p`-cycle: a tuple `(g_0, …, g_{p-1}) ∈ G^p` with
`g_0 Θ(g_1) ⋯ Θ^{p-1}(g_{p-1}) = 1`. The type of these is the space `X`.
See more: fargues-scholze-geometrization, p. 302, prose (Theorem VIII.5.15 proof), restated
generally in Lemma VIII.5.16.
Catalogue: nt-con-space-of-twisted-p-cycles-with-its-g-and-cyclic-p-actions. -/
@[ext]
structure TwistedCycle (Θ : MulAut G) (p : ℕ) where
  /-- The tuple `(g_0, …, g_{p-1})`. -/
  toFun : Fin p → G
  /-- `g_0 Θ(g_1) ⋯ Θ^{p-1}(g_{p-1}) = 1`, the product taken in this order. -/
  prod_eq_one : (List.ofFn fun i : Fin p => (Θ ^ (i : ℕ)) (toFun i)).prod = 1

namespace TwistedCycle

variable {Θ : MulAut G} {p : ℕ}

/-- The action of `G` on `X` by simultaneous `Θ`-twisted conjugation,
`x · (g_i)_i = (x g_i Θ(x)⁻¹)_i`; it preserves `X` because `Θ^p = 1`.
See more: fargues-scholze-geometrization, p. 302, prose (Theorem VIII.5.15 proof), restated
generally in Lemma VIII.5.16.
Catalogue: nt-con-space-of-twisted-p-cycles-with-its-g-and-cyclic-p-actions. -/
instance instMulAction [Fact (Θ ^ p = 1)] : MulAction G (TwistedCycle Θ p) where
  smul x g := ⟨fun i => x * g.toFun i * (Θ x)⁻¹, by
    have key : ∀ (n : ℕ) (f : Fin n → G),
        (List.ofFn fun i : Fin n => (Θ ^ (i : ℕ)) (x * f i * (Θ x)⁻¹)).prod =
          x * (List.ofFn fun i : Fin n => (Θ ^ (i : ℕ)) (f i)).prod * ((Θ ^ n) x)⁻¹ := by
      intro n
      induction n with
      | zero =>
        intro f
        simp only [map_mul, map_inv, List.ofFn_zero, List.prod_nil, mul_one, pow_zero,
          MulAut.one_apply, mul_inv_cancel]
      | succ n ih =>
        intro f
        simp only [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_cons,
          List.prod_nil, mul_one, Fin.val_castSucc, Fin.val_last, ih]
        simp only [map_mul, map_inv, pow_succ, MulAut.mul_apply, mul_assoc, inv_mul_cancel_left]
    have hΘ : Θ ^ p = 1 := Fact.out
    simp only [key, g.prod_eq_one, hΘ, MulAut.one_apply, mul_one, mul_inv_cancel]⟩
  one_smul g := TwistedCycle.ext <| funext fun i => by
    show 1 * g.toFun i * (Θ 1)⁻¹ = g.toFun i
    simp only [one_mul, map_one, inv_one, mul_one]
  mul_smul x y g := TwistedCycle.ext <| funext fun i => by
    show x * y * g.toFun i * (Θ (x * y))⁻¹ = x * (y * g.toFun i * (Θ y)⁻¹) * (Θ x)⁻¹
    simp only [mul_assoc, map_mul, mul_inv_rev]

/-- The group `P = ℤ/pℤ` acting on `X = TwistedCycle Θ p` by cyclic permutation: a one-field
wrapper of `Multiplicative (Fin p)`, in the pattern of `MulOpposite` and `ConjAct`. `P` acts on `X`
through this type, never through `Multiplicative (Fin p)`, so the `P`-action and the `G`-action are
not two instances of one class on one type; indexing by `Θ` keeps `G` itself from being `P`.
See more: fargues-scholze-geometrization, p. 302, prose (Theorem VIII.5.15 proof), restated
generally in Lemma VIII.5.16.
Catalogue: nt-con-space-of-twisted-p-cycles-with-its-g-and-cyclic-p-actions. -/
structure Rotation (Θ : MulAut G) (p : ℕ) where
  /-- The element of `P` with the given underlying element of `Multiplicative (Fin p)`. -/
  ofMultiplicative ::
  /-- The underlying element of `Multiplicative (Fin p)`. -/
  toMultiplicative : Multiplicative (Fin p)

/-- `P = ℤ/pℤ` is a commutative group (`p ≠ 0`), with the group law of `Multiplicative (Fin p)`.
See more: fargues-scholze-geometrization, p. 302, prose (Theorem VIII.5.15 proof), restated
generally in Lemma VIII.5.16.
Catalogue: nt-con-space-of-twisted-p-cycles-with-its-g-and-cyclic-p-actions. -/
instance Rotation.instCommGroup [NeZero p] : CommGroup (Rotation Θ p) :=
  Equiv.commGroup ⟨Rotation.toMultiplicative, Rotation.ofMultiplicative, fun _ => rfl, fun _ => rfl⟩

/-- The action of `P = ℤ/pℤ` (`Rotation Θ p`, `p ≠ 0`) on `X` by cyclic permutation:
`k` sends `(g_i)_i` to `(g_{i+k})_i`, so the generator sends `(g_0, …, g_{p-1})` to
`(g_1, …, g_{p-1}, g_0)`; it preserves `X` because `Θ^p = 1`.
See more: fargues-scholze-geometrization, p. 302, prose (Theorem VIII.5.15 proof), restated
generally in Lemma VIII.5.16.
Catalogue: nt-con-space-of-twisted-p-cycles-with-its-g-and-cyclic-p-actions. -/
instance instMulActionCyclic [NeZero p] [Fact (Θ ^ p = 1)] :
    MulAction (Rotation Θ p) (TwistedCycle Θ p) where
  smul k g := ⟨fun i => g.toFun (i + Multiplicative.toAdd k.toMultiplicative), by
    have hΘ : Θ ^ p = 1 := Fact.out
    obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne p)
    have one : ∀ f : Fin (n + 1) → G, (List.ofFn fun i => (Θ ^ (i : ℕ)) (f i)).prod = 1 →
        (List.ofFn fun i : Fin (n + 1) => (Θ ^ (i : ℕ)) (f (i + 1))).prod = 1 := by
      intro f hf
      have h0 : (List.ofFn fun i => (Θ ^ (i : ℕ)) (f i)).prod =
          f 0 * Θ (List.ofFn fun i : Fin n => (Θ ^ (i : ℕ)) (f i.succ)).prod := by
        simp only [List.ofFn_succ, List.prod_cons, Fin.val_zero, pow_zero, MulAut.one_apply,
          Fin.val_succ, pow_succ', MulAut.mul_apply, map_list_prod, List.map_ofFn,
          Function.comp_def]
      have h1 : (List.ofFn fun i : Fin (n + 1) => (Θ ^ (i : ℕ)) (f (i + 1))).prod =
          (List.ofFn fun i : Fin n => (Θ ^ (i : ℕ)) (f i.succ)).prod * (Θ ^ n) (f 0) := by
        simp only [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_cons,
          List.prod_nil, mul_one, Fin.val_castSucc, Fin.val_last, Fin.coeSucc_eq_succ,
          Fin.last_add_one]
      rw [h0] at hf
      have h2 := congrArg (Θ ^ n) hf
      rw [map_mul, map_one, ← MulAut.mul_apply, ← pow_succ, hΘ, MulAut.one_apply] at h2
      rw [h1]
      exact mul_eq_one_comm.mp h2
    have all : ∀ k : Fin (n + 1), ∀ f : Fin (n + 1) → G,
        (List.ofFn fun i => (Θ ^ (i : ℕ)) (f i)).prod = 1 →
        (List.ofFn fun i : Fin (n + 1) => (Θ ^ (i : ℕ)) (f (i + k))).prod = 1 := by
      intro k
      induction k using Fin.induction with
      | zero => intro f hf; simpa only [add_zero] using hf
      | succ j ih =>
        intro f hf
        simpa only [← Fin.coeSucc_eq_succ, ← add_assoc] using ih (fun i => f (i + 1)) (one f hf)
    exact all _ _ g.prod_eq_one⟩
  one_smul g := TwistedCycle.ext <| funext fun i => by
    show g.toFun (i + Multiplicative.toAdd 1) = g.toFun i
    simp only [toAdd_one, add_zero]
  mul_smul k l g := TwistedCycle.ext <| funext fun i => by
    show g.toFun (i + Multiplicative.toAdd (k.toMultiplicative * l.toMultiplicative)) =
      g.toFun (i + Multiplicative.toAdd k.toMultiplicative +
        Multiplicative.toAdd l.toMultiplicative)
    rw [toAdd_mul, add_assoc]

/-- The cyclic `P`-action on `X` is `G`-equivariant: it commutes with twisted conjugation.
See more: fargues-scholze-geometrization, p. 302, prose (Theorem VIII.5.15 proof), restated
generally in Lemma VIII.5.16.
Catalogue: nt-con-space-of-twisted-p-cycles-with-its-g-and-cyclic-p-actions. -/
instance instSMulCommClass [NeZero p] [Fact (Θ ^ p = 1)] :
    SMulCommClass G (Rotation Θ p) (TwistedCycle Θ p) where
  smul_comm _ _ _ := rfl

end TwistedCycle

end MulAut
