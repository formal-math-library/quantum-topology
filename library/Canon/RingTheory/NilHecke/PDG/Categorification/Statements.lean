/-
The p-DG nilHecke algebras categorify the positive half of small quantum sl₂: statement.
-/
import Canon.Algebra.PDG.GrothendieckGroup
import Canon.Algebra.PDG.Induction
import Canon.Algebra.SmallQuantumGroup
import Canon.Algebra.TwistedBialgebraIso
import Canon.RingTheory.NilHecke.PDG.Categorification

/-!
# The p-DG nilHecke algebras categorify `u⁺_O(sl₂)`

The Grothendieck groups of the compact derived categories of the p-DG nilHecke algebras, with
induction and twisted restriction, form the twisted bialgebra `u⁺_O` over `O_p`.
-/

open CategoryTheory PDG
open scoped TensorProduct DirectSum

namespace NilHecke

universe u

/-- **p-DG nilHecke algebras categorify small quantum `sl₂`.**  Let `k` be a field of
characteristic `p` and `a = ±1`.  There are

* the p-DG algebras `(NH_n, ∂_a)`, the juxtapositions `NH_n ⊗ NH_m → NH_{n+m}` and the polynomial
  modules `P⁺_n`, compact for `n < p`;
* structures of `O_p`-modules on the groups `K₀`, `q` shifting the grading by one, for which the
  external product gives `K₀(NH_n) ⊗ K₀(NH_m) ≅ K₀(NH_n ⊗ NH_m)`;
* the induction functor and the twisted restriction, a left derived functor,
  both preserving compact objects, the latter sending `P⁺_{n+m}` to `P⁺_n ⊠ P⁺_m` with degrees
  lowered by `n m` when `n + m < p`;
* products and coproducts on `⊕ K₀(NH_n)`, given in each degree by induction and by twisted
  restriction, and an isomorphism `Φ : ⊕ K₀(NH_n) ≅ u⁺_O` of twisted bialgebras over `O_p` for
  them, with unit `[P⁺_0]`, that sends `[P⁺_n]` to `E^(n)`; so `K₀(NH_n)` is free on `[P⁺_n]` for
  `n < p` and zero otherwise. In particular `Δ` sends `E^(r) E^(s)` to the twisted product of
  `Δ E^(r)` and `Δ E^(s)`, written out on divided powers.

In `u⁺_O` the multiples of `E^(n)` have degree `n`, and products on tensors are twisted by
`q^(-2 |x₂| |y₁|)`. The page prints the exponent `|x₂| |y₁|`, which does not fit its own formula
`Δ E^(n) = ∑ q^(-t (n-t)) E^(t) ⊗ E^(n-t)` at `n = 2`.

Catalogue: qt-thm-w-khovanovqi-p-dg-nilhecke-algebras-categorify-the

First proved or stated (we believe): Khovanov, Qi (2012), An approach to categorification of some small quantum groups.
See more: khovanov-qi-approach-categorification-some p.56

Convention: strands are numbered from `0`; `q` times the class of `M` is that of `M{1}`, with `(M{1})_i = M_{i-1}`; the twist on tensors is `q^(-2|x₂||y₁|)`, the one fitting the cited `Δ`; for `a = -1` the coefficients of `P⁺_n` and of the twist are those of `a = 1` read from right to left. -/
theorem pdg_nilHecke_categorifies_smallQuantumPlus (k : Type u) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (a : k) (α : (n : ℕ) → Fin n → k)
    (β : (n m : ℕ) → Fin (n + m) → k)
    (h : (a = 1 ∧ (∀ n (i : Fin n), α n i = ((i : ℕ) : k) + 1 - (n : k)) ∧
          ∀ n m (i : Fin (n + m)), β n m i = if (i : ℕ) < n then (m : k) else 0) ∨
        (a = -1 ∧ (∀ n (i : Fin n), α n i = -((i : ℕ) : k)) ∧
          ∀ n m (i : Fin (n + m)), β n m i = if (i : ℕ) < n then 0 else (n : k))) :
    ∃ (A : ℕ → Alg k p 2) (φ : ∀ n, StrandAlgebra k n ≃ₐ[k] (A n).carrier),
      (∀ n, IsNilHeckePDG a (A n) (φ n)) ∧
      ∃ (ι : ∀ n m, AlgHom (Alg.tensor (A n) (A m)) (A (n + m)))
        (hι : ∀ n m, IsTwist (ι n m)
          (φ (n + m) (∑ i, β n m i • dot k i)))
        (P : ∀ n, Mod (A n)) (hP : ∀ n, n < p → IsCompact.{u} (toDerived (P n)))
        (e : ∀ n, (P n).carrier ≃ₗ[k] MvPolynomial (Fin n) k),
        (∀ n m, IsJuxtaposition (φ n) (φ m) (φ (n + m)) (ι n m)) ∧
        (∀ n, IsPolynomialModule (φ n) (α n) (P n) (e n)) ∧
        ∃ (_ : ∀ n, _root_.Module (SmallQuantumRing p) (GrothendieckGroup (A n)))
          (_ : ∀ n m,
            _root_.Module (SmallQuantumRing p) (GrothendieckGroup (Alg.tensor (A n) (A m)))),
          (∀ n (M : Mod (A n)) (hM : IsCompact.{u} (toDerived M)),
            ∃ hM' : IsCompact.{u} (toDerived (M.shift 1)),
              (SmallQuantumRing.q p : SmallQuantumRing p) • GrothendieckGroup.of (toDerived M) hM =
                GrothendieckGroup.of (toDerived (M.shift 1)) hM') ∧
          (∀ n m (M : Mod (Alg.tensor (A n) (A m))) (hM : IsCompact.{u} (toDerived M)),
            ∃ hM' : IsCompact.{u} (toDerived (M.shift 1)),
              (SmallQuantumRing.q p : SmallQuantumRing p) • GrothendieckGroup.of (toDerived M) hM =
                GrothendieckGroup.of (toDerived (M.shift 1)) hM') ∧
          ∃ (Φ : (⨁ n, GrothendieckGroup (A n)) ≃ₗ[SmallQuantumRing p] SmallQuantumPlus p)
            (box : ∀ n m,
              GrothendieckGroup (A n) ⊗[SmallQuantumRing p] GrothendieckGroup (A m)
                ≃ₗ[SmallQuantumRing p] GrothendieckGroup (Alg.tensor (A n) (A m)))
            (ind : ∀ n m, GrothendieckGroup (A n) →ₗ[SmallQuantumRing p]
              GrothendieckGroup (A m) →ₗ[SmallQuantumRing p] GrothendieckGroup (A (n + m)))
            (res : ∀ n m, GrothendieckGroup (A (n + m)) →ₗ[SmallQuantumRing p]
              GrothendieckGroup (A n) ⊗[SmallQuantumRing p] GrothendieckGroup (A m)),
            (∃ _ : GradedAlgebra fun n =>
                Submodule.span (SmallQuantumRing p) {SmallQuantumPlus.dividedPower p n},
              IsTwistedBialgebraIso (SmallQuantumRing.q p ^ 2)
                ((AddMonoidHom.mul (R := ℕ)).compr₂ (Nat.castAddMonoidHom ℤ))
                (fun n => Submodule.span (SmallQuantumRing p) {SmallQuantumPlus.dividedPower p n})
                (SmallQuantumPlus.comul p)
                (GrothendieckGroup.of (toDerived (P 0)) (hP 0 (Fact.out : p.Prime).pos))
                ind res Φ) ∧
            (∀ r s, r < p → s < p →
              SmallQuantumPlus.comul p
                  (SmallQuantumPlus.dividedPower p r * SmallQuantumPlus.dividedPower p s) =
                ∑ i ∈ Finset.antidiagonal r, ∑ j ∈ Finset.antidiagonal s,
                  ((SmallQuantumRing.q p ^ (-((i.1 * i.2 + j.1 * j.2 + 2 * i.2 * j.1 : ℕ) : ℤ)) :
                      (SmallQuantumRing p)ˣ) : SmallQuantumRing p) •
                    ((SmallQuantumPlus.dividedPower p i.1 * SmallQuantumPlus.dividedPower p j.1)
                      ⊗ₜ[SmallQuantumRing p]
                        (SmallQuantumPlus.dividedPower p i.2 *
                          SmallQuantumPlus.dividedPower p j.2))) ∧
            (∀ n (hn : n < p), Function.Bijective fun r : SmallQuantumRing p =>
              r • GrothendieckGroup.of (toDerived (P n)) (hP n hn)) ∧
            (∀ n, p ≤ n → Subsingleton (GrothendieckGroup (A n))) ∧
            (∀ n (hn : n < p),
              Φ (DirectSum.lof (SmallQuantumRing p) ℕ (fun r => GrothendieckGroup (A r)) n
                  (GrothendieckGroup.of (toDerived (P n)) (hP n hn))) =
                SmallQuantumPlus.dividedPower p n) ∧
            ∀ n m,
              (∀ (M : Mod (A n)) (hM : IsCompact.{u} (toDerived M)) (N : Mod (A m))
                  (hN : IsCompact.{u} (toDerived N)),
                ∃ hMN : IsCompact.{u} (toDerived (M.box N)),
                  box n m (GrothendieckGroup.of (toDerived M) hM ⊗ₜ[SmallQuantumRing p]
                      GrothendieckGroup.of (toDerived N) hN) =
                    GrothendieckGroup.of (toDerived (M.box N)) hMN) ∧
              (∃ (Ind : DerivedCategory (Alg.tensor (A n) (A m)) ⥤ DerivedCategory (A (n + m)))
                  (_ : IsInduction (ι n m) Ind)
                  (hInd : ∀ X, IsCompact.{u} X → IsCompact.{u} (Ind.obj X)),
                ∀ (M : Mod (A n)) (hM : IsCompact.{u} (toDerived M)) (N : Mod (A m))
                  (hN : IsCompact.{u} (toDerived N))
                  (hMN : IsCompact.{u} (toDerived (M.box N))),
                  ind n m (GrothendieckGroup.of (toDerived M) hM)
                      (GrothendieckGroup.of (toDerived N) hN) =
                    GrothendieckGroup.of (Ind.obj (toDerived (M.box N))) (hInd _ hMN)) ∧
              ∃ (XRes : DerivedCategory (A (n + m)) ⥤ DerivedCategory (Alg.tensor (A n) (A m)))
                  (hXRes : ∀ X, IsCompact.{u} X → IsCompact.{u} (XRes.obj X)),
                IsDerivedTwistedRestriction (ι n m) (hι n m) XRes ∧
                (n + m < p → Nonempty (XRes.obj (toDerived (P (n + m))) ≅
                  toDerived (((P n).box (P m)).shift (-((n * m : ℕ) : ℤ))))) ∧
                ∀ (M : Mod (A (n + m))) (hM : IsCompact.{u} (toDerived M)),
                  box n m (res n m (GrothendieckGroup.of (toDerived M) hM)) =
                    GrothendieckGroup.of (XRes.obj (toDerived M)) (hXRes _ hM) :=
  sorry

end NilHecke
