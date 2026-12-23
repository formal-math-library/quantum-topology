import Canon.Lemmas.AlgebraicGeometry.PuncturedPlane
import Canon.Lemmas.StatementNotions.AmpleLineBundle.Basic

/-!
# Tests of ample line bundles

On a projective scheme the sheaves `𝒪(m)` with `m > 0` are ample; on the projective line `𝒪` and the
duals of the `𝒪(m)` are not, and the zero sheaf never is. On an affine scheme all line bundles are
ample. Ampleness passes to isomorphic sheaves, and between a line bundle and its positive powers.
-/

namespace StatementNotions.AmpleLineBundleSanity

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry Scheme.Modules

variable {X : Scheme.{u}} {L M : X.Modules}

/-- A line bundle on a quasi-compact scheme is ample if it has itself enough sections with affine
non-vanishing sets. -/
theorem isAmple_of_sections [CompactSpace X] (hL : L.IsInvertible)
    (h : ∀ x : X, ∃ s : Γ(L, ⊤), x ∈ nonvanishingLocus L s ∧ IsAffineOpen (nonvanishingLocus L s)) :
    IsAmple L :=
  StatementNotions.isAmple_of_sections hL h

/-- A sheaf isomorphic to an ample one is ample. -/
theorem isAmple_of_iso (hL : IsAmple L) (e : L ≅ M) : IsAmple M :=
  StatementNotions.isAmple_of_iso hL e

/-- On an affine scheme every line bundle is ample. -/
theorem isAmple_of_isAffine [IsAffine X] (hL : L.IsInvertible) : IsAmple L :=
  StatementNotions.isAmple_of_isAffine hL

/-- A line bundle is ample exactly when one of its positive powers is. -/
theorem isAmple_tensorPower_iff (hL : L.IsInvertible) {k : ℕ} (hk : 0 < k) :
    IsAmple (tensorPower L k) ↔ IsAmple L :=
  StatementNotions.isAmple_tensorPower_iff hL hk

/-- **On a projective scheme the sheaf `𝒪(m)` is ample for `m > 0`.** -/
theorem isAmple_twist {A : Type u} [CommRing A] {t : X ⟶ Spec (.of A)}
    (D : ProjectiveChartData t) {m : ℕ} (hm : 0 < m) : IsAmple (D.twist m) :=
  StatementNotions.isAmple_twist D hm

/-- On projective space `𝒪(1)` is ample. -/
theorem isAmple_projectiveSpace (n : ℕ) (A : Type) [CommRing A] :
    IsAmple ((projectiveSpaceChartData n A).twist 1) :=
  isAmple_twist _ one_pos

/-- If the functions of `X` form a field and both `L` and its dual are ample, then `X` is
affine. -/
theorem isAffine_of_isAmple_dual [Nonempty X] (hX : IsField Γ(X, ⊤)) (hL : IsAmple L)
    (hL' : IsAmple (dual L)) : IsAffine X :=
  StatementNotions.isAffine_of_isAmple_dual hX hL hL'

/-- The zero sheaf on a non-empty scheme is not ample, as an ample sheaf is invertible. -/
theorem not_isAmple_of_isZero [Nonempty X] (h : Limits.IsZero L) : ¬ IsAmple L := fun hL => by
  obtain ⟨U, hx, e, he⟩ := hL.1.exists_isGenerator (Classical.arbitrary X)
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  have hs (s : Γ(L, U)) : s = 0 := congr(($(h.eq_of_src (𝟙 L) 0)).app U s)
  exact one_ne_zero ((he U le_rfl).1 ((hs _).trans (hs _).symm) : (1 : Γ(X, U)) = 0)

/-- **The structure sheaf of the projective line is not ample.** -/
theorem not_isAmple_structureModule (k : Type) [Field k] :
    ¬ IsAmple (structureModule (projectiveLine k).left) :=
  StatementNotions.not_isAmple_structureModule k

/-- **On the projective line the dual of `𝒪(m)` is not ample for `m > 0`.** -/
theorem not_isAmple_dual_twist (k : Type) [Field k] {m : ℕ} (hm : 0 < m) :
    ¬ IsAmple (dual ((projectiveSpaceChartData 1 k).twist m)) :=
  StatementNotions.not_isAmple_dual_twist k hm

/-- The structure sheaf of infinitely many copies of `Spec ℤ` is not ample, as this scheme is not
quasi-compact. -/
theorem not_isAmple_countableCopiesSpecInt : ¬ IsAmple (structureModule countableCopiesSpecInt) :=
  fun h => not_compactSpace_countableCopiesSpecInt h.2.1

end StatementNotions.AmpleLineBundleSanity
