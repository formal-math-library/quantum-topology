import Canon.WFoam.Compatible.Map
import Canon.WFoam.ExpansionAut
import Canon.WFoam.HorizontalAssociator
import Canon.KashiwaraVergne.SolutionPair

/-!
# Expansions of w-tangled foams compatible with an expansion of knotted trivalent graphs

The theorem of Bar-Natan and Dancso that a homomorphic expansion of the signed knotted
trivalent graphs whose associator is a horizontal chord associator, with the standard value on
the noose, extends to the orientable w-tangled foams, and that the compatible expansions of
the foams correspond to the Kashiwara–Vergne solutions that satisfy the twist equation and
the associator equation.
-/

namespace WFoamB

/-- **Expansions of orientable w-tangled foams compatible with an expansion of knotted
trivalent graphs** (Bar-Natan–Dancso, Theorem 4.27), over a field `K` of characteristic zero.
There is a bijection `e`, that of Theorem 4.23, between the group-like v-small homomorphic
expansions `Z` of the orientable w-tangled foams `wTFᵒ` and the solutions `(F, a)`, `F = exp u`, of
the generalized Kashiwara–Vergne equations (11), with `F` the tangential automorphism attached to
`Z` (`WFoamB.IsExpansionAut`) and `a` the Duflo function of `F`, such that the following holds. Let
`Zᵘ : sKTG → 𝒜ᵘ` be a homomorphic expansion of the signed knotted trivalent graphs whose value on
the right associator is a horizontal chord associator `Φ` on three strands and whose value on the
noose is `e^{-c/4} ν^{1/2}`, for the single chord `c` and the Kontsevich invariant `ν` of the
unknot.

1. There is a homomorphic expansion `Zʷ : wTFᵒ → 𝒜ˢʷ` with `Zʷ ∘ a = α ∘ Zᵘ`, for the map `a` of
   `WFoamB.foamMap`.
2. The expansions `Z` with `Z ∘ a = α ∘ Zᵘ` correspond under `e` exactly to the solutions that also
   satisfy the twist equation (17) and the associator equation (19) for `Φ`.

This is the claim as we formalise it, and its negation is proved in
`Canon/Lemmas/FurtherProofs/Refutations/CompatibleFoamExpansions.lean`: Theorem 4.23 holds only
for fewer operations, and part 2 only for solutions normalised in degree one. The theorem with both
corrections is `FurtherProofs.exists_compatible_expansion_normalised`.

The claim is stated through the bijection of Theorem 4.23. For the text that is followed, and for
what its negation rests on, see `WFoamB.expansions_wTFo_equiv_solutions`.

Catalogue: qt-thm-newst-013
See more: bar-natan-dancso-w-knotted-ii p.52
See more: bar-natan-dancso-w-knotted-ii p.55
-/
theorem exists_compatible_expansion (K : Type*) [Field K] [CharZero K] :
    ∃ e : {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m //
          IsHomomorphicExpansionO K Z ∧ (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧
            ArrowSpace.IsVSmall K true Z} ≃
        {p : KV.tder K 2 × PowerSeries K // KV.IsSolutionPair p.1 p.2},
      (∀ Z, IsExpansionAut K true Z.1 (e Z).1.1) ∧
        ∀ Zu : ∀ α : sKTGSig.1, sKTG.Obj α → (Au K).Obj α, IsHomomorphicExpansionU K Zu →
          ∀ Φ : KV.Ass K (Fin 3), IsHorizontalChordAssociator Φ →
            IsHorizontalSeries K
              (Zu (Sigma.fst (α := sKTGSig.1) (β := sKTG.Obj) sKTG.rightAssociator)
                (Sigma.snd (α := sKTGSig.1) (β := sKTG.Obj) sKTG.rightAssociator)) Φ →
              IsNooseValue K Zu →
                (∃ Zw : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
                    IsHomomorphicExpansionO K Zw ∧ IsSquareCompatible K Zu Zw) ∧
                  ∀ Z, IsSquareCompatible K Zu Z.1 ↔
                    IsTwistSolution (e Z).1.1 ∧ IsAssociatorSolution Φ (e Z).1.1 :=
  sorry

end WFoamB
