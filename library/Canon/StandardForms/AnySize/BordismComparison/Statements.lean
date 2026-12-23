import Canon.Bordism.Higher.BordGamma
import Canon.Bordism.Higher.Comparison
import Canon.Bordism.Unoriented.Monoidal
import Canon.HigherCat.HoMonoidal
import Canon.StandardForms.AnySize.BordismComparison

/-!
# A fully extended field theory restricts to an ordinary one, targets of any size

A fully extended unoriented field theory of dimension `n` gives, by looping `n - 1` times at the
empty bordism and passing to homotopy categories, an ordinary field theory of dimension `n`. Here
the target of the theory may lie in any universe. The bordisms are small and are lifted to the
universe of the target, level by level.
-/

universe w

open CategoryTheory CobordismLurie HigherBord HigherCat Opposite Simplicial

namespace StandardForms.AnySize

/-- **A fully extended field theory restricts to an ordinary one** (Calaque–Scheimbauer), **for
targets of any size.** Let `n = 1 + k ≥ 1`. There are a bordism `(∞, 1)`-category and a bordism
`(∞, n)`-category of unoriented `n`-dimensional bordisms. Let `A` and `B` be such bordism
categories, and loop `B` `k` times at the image `b` of the empty bordism; `A` is not looped, which
is written as its `0`-fold looping at the image `a` of the empty bordism. `A` and the looping of
`B` are symmetric monoidal Segal spaces, and symmetric monoidal structures read off them exist on
their homotopy categories. There are

* a functor `E` from the unoriented bordism category of closed `k`-manifolds to the homotopy
  category of `A`, which sends closed manifolds and classes of bordisms to their embedded copies,
  is an equivalence of categories and is symmetric monoidal for every structure read off `A`, and
* a functor `G` from the homotopy category of `A` to that of the looping of `B`, symmetric
  monoidal for all structures read off the two, such that the composite of `E` and `G` sends
  closed manifolds and classes of bordisms to their embedded copies, regarded as `k`-morphisms
  and `n`-morphisms from the empty bordism to itself,

with the following property. Let `C` be a symmetric monoidal complete `n`-fold Segal space, of
whatever universe, and let `Z` be a fully extended field theory with values in `C`: a map of
`Γ`-objects to `C` from `B`, lifted to the universe of `C`. Then the `k`-fold looping of `C` at the
image of the lift of `b` is a symmetric monoidal Segal space, structures read off it exist, and for
each of them the composite of `E`, `G` and the functor that the looping of `Z` induces on homotopy
categories is a symmetric monoidal functor: an ordinary field theory of dimension `n`.

Catalogue: qt-thm-w-std-anysize-bordism-comparison-braided

See more: calaque-scheimbauer-infinity-n-cobordisms p.72
Convention: structures on homotopy categories: any that InducedComparisons reads off the Γ-object, one exists; n = 1 + k; bordism categories: any terms of BordGamma, both exist; monoidal functors: maps of Γ-objects; E, G: fixed on embedded bordisms; bordisms: small, lifted to the universe of C. -/
theorem bordism_comparison_braided (k : ℕ) :
    Nonempty (BordGamma (1 + k) (1 + 0)) ∧ Nonempty (BordGamma (1 + k) (1 + k)) ∧
    ∀ (A : BordGamma (1 + k) (1 + 0)) (a : (A.obj.obj (0 : ℕ)).Obj)
      (ha : ((A.incl.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
        (PBordGamma.empty (1 + k) (1 + 0) 0) = a)
      (B : BordGamma (1 + k) (1 + k)) (b : (B.obj.obj (0 : ℕ)).Obj)
      (hb : ((B.incl.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
        (PBordGamma.empty (1 + k) (1 + k) 0) = b),
      IsSymmetricMonoidal (loopGamma 0 A.obj a) ∧
      (∃ (_ : MonoidalCategory (hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ))))
          (_ : SymmetricCategory (hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)))),
        Nonempty (InducedComparisons (loopGamma 0 A.obj a))) ∧
      IsSymmetricMonoidal (loopGamma k B.obj b) ∧
      (∃ (_ : MonoidalCategory (hoCat ((loopGamma k B.obj b).obj (1 : ℕ))))
          (_ : SymmetricCategory (hoCat ((loopGamma k B.obj b).obj (1 : ℕ)))),
        Nonempty (InducedComparisons (loopGamma k B.obj b))) ∧
      ∃ (E : Unoriented.BordismB.ClosedManifold k ⥤ hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)))
        (G : hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)) ⥤
          hoCat ((loopGamma k B.obj b).obj (1 : ℕ))),
        IsBordismEquivalence A ha E ∧ E.IsEquivalence ∧
        IsBordismComparison A ha B hb E G ∧
        (∀ [MonoidalCategory (hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)))]
            [SymmetricCategory (hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)))],
          Nonempty (InducedComparisons (loopGamma 0 A.obj a)) →
            Nonempty E.Braided ∧
            ∀ [MonoidalCategory (hoCat ((loopGamma k B.obj b).obj (1 : ℕ)))]
                [SymmetricCategory (hoCat ((loopGamma k B.obj b).obj (1 : ℕ)))],
              Nonempty (InducedComparisons (loopGamma k B.obj b)) → Nonempty G.Braided) ∧
        ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + k)), IsSymmetricMonoidal C →
          (∀ m : SegalGamma, IsCompleteNFoldSegal (C.obj m)) →
          ∀ (Z : liftGamma.{w} B.obj ⟶ C) (c : (C.obj (0 : ℕ)).Obj)
            (hc : ((Z.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) (ULift.up b) = c),
            IsSymmetricMonoidal (loopGamma k C c) ∧
            (∃ (_ : MonoidalCategory (hoCat ((loopGamma k C c).obj (1 : ℕ))))
                (_ : SymmetricCategory (hoCat ((loopGamma k C c).obj (1 : ℕ)))),
              Nonempty (InducedComparisons (loopGamma k C c))) ∧
            ∀ [MonoidalCategory (hoCat ((loopGamma k C c).obj (1 : ℕ)))]
                [SymmetricCategory (hoCat ((loopGamma k C c).obj (1 : ℕ)))],
              Nonempty (InducedComparisons (loopGamma k C c)) →
                Nonempty (E ⋙ G ⋙
                  liftedHoCatMap ((liftedLoopGammaMap k Z hc).app (1 : ℕ))).Braided :=
  sorry

end StandardForms.AnySize
