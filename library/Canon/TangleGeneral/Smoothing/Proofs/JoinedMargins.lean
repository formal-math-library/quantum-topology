import Canon.TangleGeneral.Smoothing.Proofs.SmoothMargins

/-!
# Margins pulled back and joined

Margins pull back along maps of simplicial sets, a map which takes allowed values to allowed
values gives one of the simplices with choices, and two margins of positive values closed
downwards combine, as the smaller of two allowed values is allowed by both.

## Main definitions

* `TangleGeneral.SmoothMargins.comap`: margins pulled back.
* `TangleGeneral.SmoothMargins.markedMap`: maps of simplices with choices.
* `TangleGeneral.SmoothMargins.andBelow`: margins closed downwards combined.
-/

open CategoryTheory Set HigherBord

noncomputable section

namespace TangleGeneral.SmoothMargins

variable {K K' : SSet.{0}} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Margins pulled back** along a map. -/
def comap (R : SmoothMargins K X) (f : K' ⟶ K) : SmoothMargins K' X where
  Allows L x s r := R.Allows (f.app L x) s r
  map_iff L L' a x s r := by
    rw [NatTrans.naturality_apply]
    exact R.map_iff a (f.app L x) s r
  isOpen _ x := R.isOpen (f.app _ x)
  convex _ x s := R.convex (f.app _ x) s
  exists_allows _ x s := R.exists_allows (f.app _ x) s

/-- **Maps of simplices with choices**: a map which takes allowed values to allowed values. -/
def markedMap (R' : SmoothMargins K' X) (R : SmoothMargins K X) (f : K' ⟶ K)
    (h : ∀ ⦃L⦄ (x : K'.obj L) s r, R'.Allows x s r → R.Allows (f.app L x) s r) :
    R'.marked ⟶ R.marked where
  app L := ↾fun z ↦ ⟨(f.app L z.1.1, z.1.2), z.2.1, fun s ↦ h z.1.1 s _ (z.2.2 s)⟩
  naturality L L' a := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    change (⟨(f.app L' (K'.map a z.1.1), _), _⟩ : R.marked.obj L') =
      R.marked.map a (⟨(f.app L z.1.1, z.1.2), _⟩ : R.marked.obj L)
    refine Subtype.ext (Prod.ext ?_ rfl)
    exact NatTrans.naturality_apply f a z.1.1

/-- **Two margins of positive values closed downwards combined.** -/
def andBelow (R R' : SmoothMargins K ℝ)
    (hR₀ : ∀ ⦃L⦄ (x : K.obj L) s r, R.Allows x s r → 0 < r)
    (hR : ∀ ⦃L⦄ (x : K.obj L) s r r', R.Allows x s r → 0 < r' → r' ≤ r → R.Allows x s r')
    (hR₀' : ∀ ⦃L⦄ (x : K.obj L) s r, R'.Allows x s r → 0 < r)
    (hR' : ∀ ⦃L⦄ (x : K.obj L) s r r', R'.Allows x s r → 0 < r' → r' ≤ r → R'.Allows x s r') :
    SmoothMargins K ℝ where
  Allows _ x s r := R.Allows x s r ∧ R'.Allows x s r
  map_iff _ _ f x s r := and_congr (R.map_iff f x s r) (R'.map_iff f x s r)
  isOpen _ x := (R.isOpen x).inter (R'.isOpen x)
  convex _ x s := (R.convex x s).inter (R'.convex x s)
  exists_allows _ x s := by
    obtain ⟨r, hr⟩ := R.exists_allows x s
    obtain ⟨r', hr'⟩ := R'.exists_allows x s
    have h := lt_min (hR₀ x s r hr) (hR₀' x s r' hr')
    exact ⟨min r r', hR x s r _ hr h (min_le_left r r'), hR' x s r' _ hr' h (min_le_right r r')⟩

end TangleGeneral.SmoothMargins

end
