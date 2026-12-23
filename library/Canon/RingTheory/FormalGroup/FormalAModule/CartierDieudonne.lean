import Canon.RingTheory.FormalGroup.FormalAModule.InfiniteDimensional
import Canon.RingTheory.FormalGroup.FormalAModule.Twisted
import Canon.RingTheory.FormalGroup.FormalAModule.DieudonneManin
import Mathlib.Algebra.Group.Hom.End
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.WittVector.Frobenius

noncomputable section

universe u v w

open CategoryTheory

namespace RamifiedWittVectorFunctor

variable {A : Type u} [CommRing A] {π : A} {q : ℕ}

/-- The ramified Artin–Hasse exponential `η_A : W^π_∞(-) → W^π_∞(W^π_∞(-))`: a functorial
homomorphism of `A`-algebras whose `i`-th ghost component `w^A_i : W^π_∞(W^π_∞(B)) → W^π_∞(B)`
is the `i`-th iterate of the Frobenius `f_π` of `W^π_∞(B)`, for every `i ≥ 0`.
See more: Hazewinkel, Formal Groups and Applications, (18.6.13).
Catalogue: ht-con-artin-hasse-exponential-3. -/
structure ArtinHasseExp (W : RamifiedWittVectorFunctor.{u, v} A π q) where
  /-- The natural transformation `η_A`, whose components are `A`-algebra maps. -/
  toNatTrans : W.toFunctor ⟶ W.toFunctor ⋙ W.toFunctor
  /-- `w^A_i ∘ η_A = f_π^i`. -/
  ghost_app (i : ℕ) (B : CommAlgCat.{v} A) (x : W.toFunctor.obj B) :
    W.ghost i (W.toFunctor.obj B) ((toNatTrans.app B).hom x) = (W.frobenius.app B).hom^[i] x

end RamifiedWittVectorFunctor

open MvPolynomial in
/-- A reduced `Cart_A(B)`-module: an abelian group `M` with additive operators `V = V_q`,
`F = f_π` and `⟨b⟩` (`b ∈ B`) satisfying the calculation rules of `Cart_A(B)`:
`⟨bc⟩ = ⟨b⟩⟨c⟩`, `⟨1⟩ = 1`, `⟨0⟩ = 0`, `F⟨b⟩ = ⟨b^q⟩F`, `⟨b⟩V = V⟨b^q⟩`,
`FV = [π] = Σ_n Vⁿ⟨ℓ_n(π)⟩Fⁿ` and `⟨b⟩ + ⟨c⟩ = Σ_n Vⁿ⟨Γ_n(b, c)⟩Fⁿ` (29.3.7), such that `V`
is injective, `M` is Hausdorff and complete for the filtration `VⁿM` (the sums converge in it),
and `M/VM` is a free `B`-module of finite rank (the conditions of (29.5.1)). Here `ℓ_n(π) ∈ A` and
`Γ_n ∈ A[Z_1, Z_2]` are any families with `w^A_n(ℓ_0(π), …, ℓ_n(π)) = π` and
`w^A_n(Γ_0, …, Γ_n) = Z_1^{qⁿ} + Z_2^{qⁿ}` for all `n`.
See more: Hazewinkel, Formal Groups and Applications, Remark (29.5.4).
Catalogue: ht-def-reduced-carta-b-module. -/
structure ReducedCartierModule (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
    (π : A) (q : ℕ) (M : Type w) [AddCommGroup M] where
  /-- The Verschiebung `V_q`. -/
  verschiebung : AddMonoid.End M
  /-- The Frobenius `f_π`. -/
  frobenius : AddMonoid.End M
  /-- The operators `⟨b⟩`, multiplicative in `b`, with `⟨1⟩ = 1` and `⟨0⟩ = 0`. -/
  teichmuller : B →*₀ AddMonoid.End M
  /-- `f_π⟨b⟩ = ⟨b^q⟩f_π`. -/
  frobenius_teichmuller (b : B) : frobenius * teichmuller b = teichmuller (b ^ q) * frobenius
  /-- `⟨b⟩V_q = V_q⟨b^q⟩`. -/
  teichmuller_verschiebung (b : B) :
    teichmuller b * verschiebung = verschiebung * teichmuller (b ^ q)
  /-- `f_π V_q = [π] = Σ_n V_qⁿ⟨ℓ_n(π)⟩f_πⁿ`, modulo `V_q^N M` for every `N`. -/
  frobenius_verschiebung (ℓ : ℕ → A)
    (hℓ : ∀ n, aeval ℓ (RamifiedWittVector.ghostPolynomial π q n) = π) (x : M) (N : ℕ) :
    ∃ y, (verschiebung ^ N) y = frobenius (verschiebung x) -
      ∑ n ∈ Finset.range N,
        (verschiebung ^ n) (teichmuller (algebraMap A B (ℓ n)) ((frobenius ^ n) x))
  /-- `⟨b⟩ + ⟨c⟩ = Σ_n V_qⁿ⟨Γ_n(b, c)⟩f_πⁿ`, modulo `V_q^N M` for every `N`. -/
  teichmuller_add (Γ : ℕ → MvPolynomial (Fin 2) A)
    (hΓ : ∀ n, aeval Γ (RamifiedWittVector.ghostPolynomial π q n) = X 0 ^ q ^ n + X 1 ^ q ^ n)
    (b c : B) (x : M) (N : ℕ) :
    ∃ y, (verschiebung ^ N) y = teichmuller b x + teichmuller c x -
      ∑ n ∈ Finset.range N,
        (verschiebung ^ n) (teichmuller (aeval ![b, c] (Γ n)) ((frobenius ^ n) x))
  /-- `V_q` is injective. -/
  verschiebung_injective : Function.Injective verschiebung
  /-- Hausdorff: `⋂_n V_qⁿ M = 0`. -/
  separated (x : M) (hx : ∀ n, ∃ y, (verschiebung ^ n) y = x) : x = 0
  /-- Complete: a sequence with `s_{n+1} - s_n ∈ V_qⁿ M` has a limit `x`, `x - s_n ∈ V_qⁿ M`. -/
  complete (s : ℕ → M) (hs : ∀ n, ∃ y, (verschiebung ^ n) y = s (n + 1) - s n) :
    ∃ x, ∀ n, ∃ y, (verschiebung ^ n) y = x - s n
  /-- `M/V_q M` is free of finite rank over `B`, acting by `⟨b⟩`: the classes of some
  `e_1, …, e_h` form a `B`-basis. -/
  exists_basis : ∃ (h : ℕ) (e : Fin h → M),
    (∀ x, ∃ (b : Fin h → B) (y : M), verschiebung y = x - ∑ i, teichmuller (b i) (e i)) ∧
    ∀ b : Fin h → B, (∃ y, verschiebung y = ∑ i, teichmuller (b i) (e i)) → b = 0

namespace WittVector

/-- The setting of a classical Dieudonné module: `k` a perfect field of characteristic `p`,
`A = W_{p^∞}(k)` with Frobenius automorphism `σ`, and a free `A`-module `M` of finite rank `h`
with a `σ`-semilinear endomorphism `τ : M → M`, `τ(am) = σ(a)τ(m)`, `τ` additive. The source's
definition continues beyond the pair `(M, τ)`; nothing further is recorded.
See more: Hazewinkel, Formal Groups and Applications, (26.5.1) The setting.
Catalogue: ht-con-dieudonn-module. -/
structure DieudonneSetting (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p]
    [PerfectRing k p] (h : ℕ) (M : Type v) [AddCommGroup M] [Module (WittVector p k) M] where
  /-- The `σ`-semilinear endomorphism `τ`. -/
  τ : M →ₛₗ[(WittVector.frobenius : WittVector p k →+* WittVector p k)] M
  /-- `M` is free of rank `h` over `W(k)`. -/
  exists_basis : Nonempty (Module.Basis (Fin h) (WittVector p k) M)

end WittVector
