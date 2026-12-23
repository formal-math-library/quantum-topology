import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Reduction
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.SplitDiagram
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SlideExistence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.UnifiedDetermined
import Canon.Other.Proofs.QuantumInvariant.UnifiedWRT

/-!
# The unified invariant of a homology sphere, from the calculus of surgery

A presentation of an integral homology sphere becomes, by slides and blow-ups that keep `τ_ζ` at
every root at once, an algebraically split link with framings `±1`, and such a link has an element
of the Habiro ring with all its values. Where the values of the manifold are single this element is
the unified invariant, and it depends only on the oriented homeomorphism type.

## Main results

* `Canon.ClosedOrientedManifold.exists_isWRTInvariant_eval`
* `Canon.ClosedOrientedManifold.exists_isUnifiedWRTInvariant_of_singleValued`
* `Canon.ClosedOrientedManifold.exists_unifiedWRTInvariant_of_singleValued`
-/

noncomputable section

namespace Canon.ClosedOrientedManifold

/-- One element of the Habiro ring gives a value of a presented homology sphere at every root. -/
theorem exists_isWRTInvariant_eval (M : ClosedOrientedManifold 3)
    (hM : IsIntegralHomologySphere M.carrier) (hex : ∃ L, M.IsPresentedBy L) :
    ∃ J : HabiroRing ℤ, ∀ (r : ℕ) (hr : 0 < r) (z : ℂˣ)
      (hz : IsPrimitiveRoot (z : ℂ) (4 * r)),
        M.IsWRTInvariant r z (HabiroRing.eval ((z : ℂ) ^ 4) (isOfFinOrder_pow_four hr hz) J) := by
  obtain ⟨L, hL⟩ := hex
  obtain ⟨L', g, hLL', hg, hm⟩ :=
    SpatialFramedLink.exists_split_isWRTValue_iff (fun L _ _ hij => L.exists_slide hij)
      (hL.isUnit_det hM)
  obtain ⟨J, hJ⟩ := L'.exists_habiroRing_isWRTValue_iff_of_diagonal (fun i => (hg i).unit)
    (by simpa using hm)
  refine ⟨J, fun r hr z hz => ⟨⟨hr, hz⟩, L, hL, ?_⟩⟩
  have hval : L'.IsWRTValue r z (HabiroRing.eval ((z : ℂ) ^ 4) (isOfFinOrder_pow_four hr hz) J) :=
    (hJ r z hr hz _ _).2 rfl
  by_cases h1 : r = 1
  · rw [if_pos h1]
    obtain ⟨D, -, hD⟩ := hval
    rw [hD, LinkDiagram.wrtValue, if_pos h1]
  · rw [if_neg h1]
    exact (hLL' r hr z hz _).2 hval

/-- A presented homology sphere whose invariants are single-valued has a unified invariant. -/
theorem exists_isUnifiedWRTInvariant_of_singleValued (M : ClosedOrientedManifold 3)
    (hM : IsIntegralHomologySphere M.carrier) (hex : ∃ L, M.IsPresentedBy L)
    (huniq : ∀ r z x y, M.IsWRTInvariant r z x → M.IsWRTInvariant r z y → x = y) :
    ∃ J : HabiroRing ℤ, M.IsUnifiedWRTInvariant hM J := by
  obtain ⟨J, hJ⟩ := exists_isWRTInvariant_eval M hM hex
  exact ⟨J, fun r hr z hz x =>
    ⟨fun hx => huniq r z _ _ hx (hJ r hr z hz), fun hx => hx ▸ hJ r hr z hz⟩⟩

/-- Where every homology sphere is presented by surgery and has single invariants, the unified
invariant is a function of the oriented homeomorphism type. -/
theorem exists_unifiedWRTInvariant_of_singleValued
    (hex : ∀ M : ClosedOrientedManifold 3,
      IsIntegralHomologySphere M.carrier → ∃ L, M.IsPresentedBy L)
    (huniq : ∀ M : ClosedOrientedManifold 3, IsIntegralHomologySphere M.carrier →
      ∀ r z x y, M.IsWRTInvariant r z x → M.IsWRTInvariant r z y → x = y) :
    ∃ J : ClosedOrientedManifold 3 → HabiroRing ℤ,
      (∀ M N : ClosedOrientedManifold 3, IsIntegralHomologySphere M.carrier →
        AreOrientedHomeomorphic M.orientation N.orientation → J M = J N) ∧
      ∀ M : ClosedOrientedManifold 3, IsIntegralHomologySphere M.carrier →
        ∀ (r : ℕ) (hr : 0 < r) (ζ₄ : ℂˣ) (h : IsPrimitiveRoot (ζ₄ : ℂ) (4 * r)) (x : ℂ),
          M.IsWRTInvariant r ζ₄ x ↔ x = HabiroRing.eval ((ζ₄ : ℂ) ^ 4)
            (isOfFinOrder_pow_four hr h) (J M) := by
  classical
  let P : ClosedOrientedManifold 3 → HabiroRing ℤ → Prop := fun M J =>
    InterpolatesAtRootsOfUnity J M.IsWRTInvariant
  have hJ : ∀ M : ClosedOrientedManifold 3, IsIntegralHomologySphere M.carrier → ∃ J, P M J :=
    fun M hM => exists_isUnifiedWRTInvariant_of_singleValued M hM (hex M hM)
      (huniq M hM)
  let J : ClosedOrientedManifold 3 → HabiroRing ℤ := fun M =>
    if h : ∃ J, P M J then h.choose else 0
  have hJspec : ∀ M, IsIntegralHomologySphere M.carrier → P M (J M) := fun M hM => by
    simp only [J, dif_pos (hJ M hM)]
    exact (hJ M hM).choose_spec
  refine ⟨J, fun M N hM h => ?_, fun M hM => hJspec M hM⟩
  have hPN : ∀ K, P M K ↔ P N K := fun K => by
    have key : ∀ {A B : ClosedOrientedManifold 3},
        AreOrientedHomeomorphic A.orientation B.orientation → ∀ r z x,
          A.IsWRTInvariant r z x → B.IsWRTInvariant r z x :=
      fun h r z x ⟨hg, L, ⟨Q, hQ, hQA⟩, hx⟩ => ⟨hg, L, ⟨Q, hQ, hQA.trans h⟩, hx⟩
    exact forall_congr' fun r => forall_congr' fun hr => forall_congr' fun z =>
      forall_congr' fun hz => forall_congr' fun x =>
        iff_congr ⟨key h r z x, key h.symm r z x⟩ .rfl
  simp only [J]
  rw [dif_pos (hJ M hM), dif_pos ((hJ M hM).imp fun K => (hPN K).1)]
  exact IsUnifiedWRTInvariant.eq (hM := hM) (hJ M hM).choose_spec
    ((hPN _).2 ((hJ M hM).imp fun K => (hPN K).1).choose_spec)

end Canon.ClosedOrientedManifold

end
