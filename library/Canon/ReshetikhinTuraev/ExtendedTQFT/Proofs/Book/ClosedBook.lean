/-
The closed 2-cell of an open book with planar page as the class of a 3-manifold.
-/
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.Doubled
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.PageFold

/-!
# The closed 2-cell of an open book

In the bicategory of bordisms the closed 2-cell of an open book with planar page is the class of
every connected 3-manifold which is the page times the interval, with the two ends glued by the
monodromy and the segments over the boundary collapsed.

## Main results

* `PlanarBook.closed_eq_mk`
-/

open CategoryTheory CategoryTheory.Bicategory
open Set Function BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open BordismPresentation BordismPresentation.Model BordismPresentation.Fold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.PlanarBook

/-- The time reversal of a fold is a cofold. -/
theorem IsFold.exists_isCofoldMap {m : ℕ} {M N : ClosedOrientedManifold m} {S : BordismB M N}
    {S' : BordismB N M} {a : Class (BordismB.cylinder M) (glue S S')} (ha : IsFold a) :
    ∃ (r : S'.carrier ≃ₜ S.carrier) (W : _) (q : _),
      Class.mk W = classTimeReverse a ∧ IsCofoldMap r W q := by
  obtain ⟨r, hi, ho, W, q, rfl, hq⟩ := ha
  exact ⟨r.symm, timeReverse W, _, rfl, hq.timeReverse r hi ho⟩

/-- The mapping cylinder of an isomorphism next to two identities. -/
theorem hglue_id_ofDiffeo_id {m : ℕ} {M N P Q : ClosedOrientedManifold m} (S : BordismB M N)
    {T : BordismB N P} (L : CollarDiffeo T T) (U : BordismB P Q) :
    Class.hglue (Class.id S) (Class.hglue (Class.ofDiffeo L) (Class.id U)) =
      Class.ofDiffeo (glueDiffeo (CollarDiffeo.refl S) (glueDiffeo L (CollarDiffeo.refl U))) := by
  rw [← Class.ofDiffeo_refl, ← Class.ofDiffeo_refl, Class.hglue_ofDiffeo, Class.hglue_ofDiffeo]

/-- **The closed 2-cell of an open book** whose monodromy is the mapping cylinder of `L` is the
class of the page times the interval, with the two ends glued by `L` and the segments over the
boundary collapsed; the page is the product of the factors followed by the disc. -/
theorem closed_eq_mk {I : BuildInput} (hI : I.IsCircleInput) {n : ℕ}
    (L : CollarDiffeo (product I.data (n + 1)) (product I.data (n + 1)))
    (X : TwoBordism (BordismB.cylinder (.empty 1)) (BordismB.cylinder (.empty 1)))
    [ConnectedSpace X.carrier]
    {Φ : Icc (0 : ℝ) 1 × (glue (product I.data (n + 1)) I.data.counit).carrier → X.carrier}
    (hΦ : Continuous Φ) (hΦs : Surjective Φ)
    (hΦe : IsDoubledMap (glueDiffeo L (CollarDiffeo.refl I.data.counit)) Φ)
    {p₀ : (glue (product I.data (n + 1)) I.data.counit).carrier}
    (hp₀ : p₀ ∉ range (glue (product I.data (n + 1)) I.data.counit).inCollar)
    (hloc : ∀ s, s ≠ left → s ≠ right →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ 2)) ((𝓡∂ 1).prod (𝓡∂ 2)) ∞ Φ (s, p₀) ∧
        ((Manifold.Orientation.icc 0 1).prod
          (glue (product I.data (n + 1)) I.data.counit).orientation).PreservesAt
            (-X.orientation) Φ (s, p₀)) :
    closed I.data (Class.ofDiffeo L) = Class.mk X := by
  have : Nonempty (power I.data (n + 1)).as.carrier := ⟨.inl (1 : Circle)⟩
  obtain ⟨r, W, q, hW, hq⟩ := (isFold_pageUnit hI n).exists_isCofoldMap
  have hu : cellReverse (pageCounit I.data (n + 1)) = pageUnit I.data (n + 1) :=
    rev_pageCounit (I.isReversedData hI.rev_assoc hI.rev_twist) (cellReverse_cellReverse I.nu) _
  have hv : pageCounit I.data (n + 1) = Class.mk W := by
    rw [hW, ← hu]
    exact (cellReverse_cellReverse _).symm
  refine (closed_eq I.data (Class.ofDiffeo L)).trans (Eq.trans ?_ (doubled_eq_mk r.surjective hq
    (glueDiffeo L (CollarDiffeo.refl I.data.counit)) X hΦ hΦs hΦe hp₀ hloc))
  rw [← hu, hv]
  exact congrArg (fun c => Class.vcomp (classTimeReverse (Class.mk W)) (Class.vcomp c (Class.mk W)))
    (hglue_id_ofDiffeo_id _ L _)

end FurtherProofs.PlanarBook
