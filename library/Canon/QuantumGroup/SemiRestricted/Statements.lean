/-
The weight modules of the unrolled quantum group of `sl(2)` form a relative spherical category.
-/
import Canon.CategoryTheory.Monoidal.Fusion.SphericalStructure
import Canon.QuantumGroup.UnrolledBraiding
import Canon.QuantumGroup.UnrolledPivotal
import Canon.QuantumGroup.UnrolledSimple
import Canon.RelativeModular.Spherical
import Canon.RelativeModular.Spherical.Periodic
import Canon.RelativeModular.UnrolledSl2.Generator

/-!
# The relative spherical category of the unrolled quantum group of `sl(2)`

Statement of the theorem of Costantino, Geer and Patureau-Mirand that the weight modules of the
unrolled quantum group of `sl(2)` at `q = exp (π i / r)` form a relative spherical category.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory RelativeModular
open scoped TensorProduct

namespace QuantumGroup

namespace UnrolledSl2

/-- Let `r ≥ 2`, `q = exp (π i / r)`, `G = ℂ / 2ℤ` and `X = ℤ / 2ℤ`. The category of weight modules
of the unrolled quantum group of `sl(2)` at `q` on which `E ^ r` and `F ^ r` vanish, pivotal through
`K ^ (1 - r)`, is `X`-relative `G`-spherical for the classes of modules with all weights in a class
modulo `2`, with the simple modules `V_α`, `α ∉ ℤ`, the constant weight `b = r⁻²` and, for
translations, the modules `ε^t` on which `E`, `F` act by `0`, `K` by `1` and `H` by `2 r t`, objects
of the centre by the braiding of the R-matrix:

* the generators `E`, `F`, `K`, `K⁻¹` and `H` of the algebra satisfy `H K = K H`, `K E = q ^ 2 E K`,
  `K F = q ^ (-2) F K`, `[H, E] = 2 E`, `[H, F] = -2 F` and `[E, F] = (K - K⁻¹) / (q - q⁻¹)`; their
  coproducts are `1 ⊗ E + E ⊗ K`, `K⁻¹ ⊗ F + F ⊗ 1`, `K ⊗ K`, `K⁻¹ ⊗ K⁻¹` and `H ⊗ 1 + 1 ⊗ H`;
  `E ^ r` and `F ^ r` vanish on the modules, and `K` acts on the basis of `V_α` by
  `K v_i = q ^ (α + r - 1 - 2 i) v_i`; the power `K ^ r` of the generator `K` is central and
  group-like;
* every module is a direct sum of homogeneous ones, and `V_α` has degree `α + r - 1`;
* the isomorphism class of `V_α` determines `α`;
* the modified dimension is `d (V_α) = (-1) ^ (r - 1) r {α} / {r α}` for `α ∉ ℤ`; on all simple
  modules of the degrees outside `X` it has no zeros, is invariant under isomorphisms and duality,
  and is ambidextrous: if an endomorphism of `V ⊗ W` has the partial trace `a` on `V` and `b` on
  `W`, then `d V * a = d W * b`;
* the simple modules of a degree `g ∉ X` are the `V_α` with `α + r - 1 ∈ g`, and then `α ∉ ℤ`;
* `ε^t ⊗ V_α` is `V_(α + 2 r t)`, so that the modules `V_(α + 2 i)`, `i < r`, represent the orbits
  of the simple modules of the degree of `V_α`.

Catalogue: qt-thm-w-weight-modules-over-unrolled-quantum-sl-2-at-a-r
First proved or stated (we believe): Geer, Patureau-Mirand, Turaev (2009), Modified 6j-symbols and 3-manifold invariants; Costantino, Geer, Patureau-Mirand (2012), Quantum invariants of 3-manifolds via link surgery presentations and non-semi-simple categories. -/
theorem isRelativeSpherical_weightModule (r : ℕ) [NeZero r] (hr : 2 ≤ r) :
    let X : Set (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ _)
    let E : UnrolledSl2 ℂ (rootQ r) := unrolledGenerator 0
    let F : UnrolledSl2 ℂ (rootQ r) := unrolledGenerator 1
    let K : UnrolledSl2 ℂ (rootQ r) := unrolledGenerator 2
    let K' : UnrolledSl2 ℂ (rootQ r) := unrolledGenerator 3
    let H : UnrolledSl2 ℂ (rootQ r) := unrolledGenerator 4
    let ψ : DoubleDualIso (WeightModuleB r) :=
      ⟨PivotalCategoryB.pivotalIso, PivotalCategoryB.pivotalIso_naturality⟩
    (Algebra.adjoin ℂ {E, F, K, K', H} = ⊤ ∧ K * K' = 1 ∧ K' * K = 1 ∧ H * K = K * H ∧
      K * E = CGP.qPow r 2 • (E * K) ∧ K * F = CGP.qPow r (-2) • (F * K) ∧
      H * E - E * H = (2 : ℂ) • E ∧ H * F - F * H = (-2 : ℂ) • F ∧
      E * F - F * E = (CGP.qBrace r 1)⁻¹ • (K - K') ∧
      Coalgebra.comul (R := ℂ) E = 1 ⊗ₜ E + E ⊗ₜ K ∧
      Coalgebra.comul (R := ℂ) F = K' ⊗ₜ F + F ⊗ₜ 1 ∧ IsGroupLikeElem ℂ K ∧ IsGroupLikeElem ℂ K' ∧
      Coalgebra.comul (R := ℂ) H = H ⊗ₜ 1 + 1 ⊗ₜ H ∧
      (∀ V : WeightModuleB r, V.obj.ρ E ^ r = 0 ∧ V.obj.ρ F ^ r = 0) ∧
      (∀ (α : ℂ) (i : Fin r), (typicalModule r α).obj.ρ K (Pi.single i 1) =
        CGP.qPow r (α + r - 1 - 2 * (i : ℕ)) • (Pi.single i 1 : Fin r → ℂ)) ∧
      (∀ x, K ^ r * x = x * K ^ r) ∧ IsGroupLikeElem ℂ (K ^ r)) ∧
    (∀ V : WeightModuleB r, ∃ (n : ℕ) (g : Fin n → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (W : Fin n → WeightModuleB r) (b : Bicone W),
        b.pt = V ∧ Nonempty b.IsBilimit ∧ ∀ i, WeightModuleB.hasDegree r (g i) (W i)) ∧
    (∀ α : ℂ, WeightModuleB.hasDegree r ((α + r - 1 : ℂ) : ℂ ⧸ _) (typicalModule r α)) ∧
    (∀ α β : ℂ, Nonempty (typicalModule r α ≅ typicalModule r β) → α = β) ∧
    (∃ (D : FurtherTheory.BasicData ℂ fun α : {α : ℂ // ∀ n : ℤ, α ≠ n} => typicalModule r α)
      (d : WeightModuleB r → ℂ),
      IsPeriodicRelativeSpherical D (WeightModuleB.hasDegree r) X
          (.ofObj fun t : ℤ => (Center.ofBraided (WeightModuleB r)).obj (oneDimModule r (2 * t)))
          d (fun _ => ((r : ℂ) ^ 2)⁻¹) ∧
        (∀ α : ℂ, (∀ n : ℤ, α ≠ n) →
          d (typicalModule r α) =
            (-1) ^ (r - 1) * r * CGP.qBrace r α / CGP.qBrace r (r * α)) ∧
        ∀ V W : WeightModuleB r, IsGenericSimple ℂ (WeightModuleB.hasDegree r) X V →
          IsGenericSimple ℂ (WeightModuleB.hasDegree r) X W →
            d V ≠ 0 ∧ (Nonempty (V ≅ W) → d V = d W) ∧ d (Vᘁ : WeightModuleB r) = d V ∧
              ∀ (f : V ⊗ W ⟶ V ⊗ W) (a b : ℂ),
                ψ.partialTracePlus f = a • 𝟙 V → ψ.partialTraceMinus f = b • 𝟙 W →
                  d V * a = d W * b) ∧
    (∀ g, g ∉ X → ∀ V : WeightModuleB r, WeightModuleB.hasDegree r g V →
      (ModifiedTrace.IsSimple ℂ V ↔ Simple V) ∧
        (Simple V ↔ ∃ α : ℂ, (∀ n : ℤ, α ≠ n) ∧ ((α + r - 1 : ℂ) : ℂ ⧸ _) = g ∧
          Nonempty (V ≅ typicalModule r α))) ∧
    (∀ (t : ℤ) (α : ℂ),
      Nonempty (oneDimModule r (2 * t) ⊗ typicalModule r α ≅ typicalModule r (α + 2 * r * t))) ∧
    ∀ α γ : ℂ, ((γ + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = (α + r - 1 : ℂ) →
      ∃! i : Fin r, ∃ t : ℤ, Nonempty
        (typicalModule r γ ≅ oneDimModule r (2 * t) ⊗ typicalModule r (α + 2 * (i : ℕ))) :=
  sorry

end UnrolledSl2

end QuantumGroup
