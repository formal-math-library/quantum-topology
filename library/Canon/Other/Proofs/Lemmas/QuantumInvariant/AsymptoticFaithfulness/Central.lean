import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRigidity.TwistCentraliser
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.Global
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Exchange
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.PresentationFactors

/-!
# Central classes fix every character

A central mapping class commutes up to conjugation, on the fundamental group, with everything
that diffeomorphisms induce. Carried to the standard surface these include the twists along the
circles round consecutive holes, the twists of tuples, and maps exchanging each loop round a hole
for the loop across it; so the class fixes every character.

## Main results

* `Canon.QuantumRep.isCharacterFixing_of_mem_center`
-/

noncomputable section

open scoped Manifold ContDiff MatrixGroups

namespace Canon

open CharacterVariety.CharacterRigidity CharacterVariety.HandlebodyDensity

/-- Induced endomorphisms are carried along a map between two self-maps. -/
theorem IsLoopInducedBy.of_semiconj {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {h : C(X, Y)} {f : C(X, X)} {f' : C(Y, Y)} (hc : h.comp f = f'.comp h)
    {θ : FundamentalGroup X x →* FundamentalGroup X x} (hθ : IsLoopInducedBy f θ)
    {η : FundamentalGroup Y (h x) →* FundamentalGroup Y (h x)}
    (hsurj : Function.Surjective (FundamentalGroup.map h x))
    (hη : ∀ b, η (FundamentalGroup.map h x b) = FundamentalGroup.map h x (θ b)) :
    IsLoopInducedBy f' η := by
  obtain ⟨p, hp⟩ := hθ
  have key : ∀ k : C(X, Y), k = f'.comp h → ∀ q : Path (k x) (h x),
      ∃ q' : Path (f' (h x)) (h x), ∀ b,
        FundamentalGroup.fundamentalGroupMulEquivOfPath q (FundamentalGroup.map k x b) =
          FundamentalGroup.fundamentalGroupMulEquivOfPath q'
            (FundamentalGroup.map f' (h x) (FundamentalGroup.map h x b)) := by
    rintro k rfl q
    exact ⟨q, fun b => by rw [fundamentalGroup_map_comp]⟩
  obtain ⟨q, hq⟩ := key (h.comp f) hc (p.map h.continuous)
  refine ⟨q, fun a => ?_⟩
  obtain ⟨b, rfl⟩ := hsurj a
  rw [hη, hp, map_equivOfPath, ← hq, fundamentalGroup_map_comp]

namespace StandardSurface

open HandlebodyProfile

variable {g : ℕ}

/-- A diffeomorphism fixing the base point induces its action on loops. -/
theorem isLoopInducedBy_loopAction (φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g)
    (h : φ (base g) = base g) : IsLoopInducedBy ⟨φ, φ.continuous⟩ (loopAction φ h) :=
  isLoopInducedBy_mapOfEq _ h

variable (g) in
/-- The images of the loops and arcs of the standard surface group in the fundamental group of the
standard surface. -/
def presentedTuple : Tuple (FundamentalGroup (Surface g) (base g)) :=
  (universalTuple g).map (presentation g)

/-- They are the loops. -/
theorem presentedTuple_apply {k : ℕ} (hk : k < g) :
    (presentedTuple g).x k = (loops g).x k ∧ (presentedTuple g).s k = (loops g).s k :=
  ⟨(universalTuple_map (loops g) relation_loops).1 k hk,
    (universalTuple_map (loops g) relation_loops).2 k hk⟩

/-- The twist along the circle round consecutive holes acts as an interval twist of the loops. -/
theorem isIntervalTwist_loopAction_twist {i j : ℕ} (h : i < j) (hj : j ≤ g) :
    IsIntervalTwist g (presentedTuple g) i j
      (loopAction (twist g h hj 1) (twist_base h hj 1)) := by
  intro k hk
  have hC : suffixProd j (presentedTuple g).x i = crossing g (true, true) (false, true) i *
      (crossing g (true, true) (false, true) j)⁻¹ := by
    rw [suffixProd, prefixProd_congr (y := (loops g).x) fun l hl =>
        (presentedTuple_apply (hl.trans_le (h.le.trans hj))).1,
      prefixProd_congr (y := (loops g).x) fun l hl => (presentedTuple_apply (hl.trans_le hj)).1,
      prefixProd_upperLoop, prefixProd_upperLoop, inv_inv]
  obtain ⟨hA, hF⟩ := mapOfEq_twist_loops h hj 1 k
  obtain ⟨hA', -⟩ := mapOfEq_twist_loops h hj 1 (k + 1)
  rw [(presentedTuple_apply hk).1, (presentedTuple_apply hk).2, hC]
  simp only [loopAction, loops, upperLoop, arcLoop, map_mul, map_inv, hA, hA', hF]
  constructor
  · by_cases h1 : i ≤ k ∧ k < j
    · rw [if_pos h1, if_pos h1]
      by_cases h2 : k + 1 < j
      · rw [if_pos ⟨by omega, h2⟩]
        group
      · obtain rfl : j = k + 1 := by omega
        rw [if_neg fun e => h2 e.2]
        group
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : i = k + 1
      · subst h2
        rw [if_pos ⟨le_rfl, h⟩]
        group
      · rw [if_neg fun e => h1 ⟨by omega, by omega⟩]
  · by_cases h1 : i ≤ k ∧ k < j
    · rw [if_pos h1, if_pos h1]
      group
    · rw [if_neg h1, if_neg h1]
      group

end StandardSurface

namespace QuantumRep

open StandardSurface HandlebodyProfile

variable {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier]

omit [ConnectedSpace S.carrier] in
/-- Endomorphisms induced by a central class commute up to conjugation with all induced ones. -/
theorem commutesUpToConj_of_mem_center
    {φ ψ : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)}
    (hc : MappingClassGroup.mk S.orientation ∅ φ ∈
      Subgroup.center (MappingClassGroup S.orientation (∅ : Set S.carrier)))
    {x : S.carrier} {θ η : FundamentalGroup S.carrier x →* FundamentalGroup S.carrier x}
    (hθ : IsLoopInducedBy (markedMap φ) θ) (hη : IsLoopInducedBy (markedMap ψ) η) :
    CommutesUpToConj θ η := by
  have hhom : (markedMap (φ * ψ)).Homotopic (markedMap (ψ * φ)) := homotopic_of_mk_eq (by
    rw [map_mul, map_mul]
    exact (Subgroup.mem_center_iff.1 hc _).symm)
  obtain ⟨v, hv⟩ :=
    (show IsLoopInducedBy (markedMap (φ * ψ)) (θ.comp η) from hθ.comp hη).exists_conj
      ((show IsLoopInducedBy (markedMap (ψ * φ)) (η.comp θ) from hη.comp hθ).of_homotopic hhom)
  exact fun w => isConj_iff.2 ⟨v, (hv w).symm⟩

omit [ConnectedSpace S.carrier] in
/-- A diffeomorphism of the standard surface and an endomorphism it induces are carried to a
surface diffeomorphic to it. -/
theorem exists_induced_of_standard {g : ℕ}
    (e : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Surface g)
    (he : IsOrientationPreserving S.orientation (StandardCollar.orientation g) e)
    (E : FundamentalGroup (Surface g) (base g) ≃*
      FundamentalGroup S.carrier (e.symm (base g)))
    (hE : ∀ a, E a = FundamentalGroup.map ⟨e.symm, e.symm.continuous⟩ (base g) a)
    (φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g)
    (hφ : IsOrientationPreserving (StandardCollar.orientation g) (StandardCollar.orientation g) φ)
    {θ : FundamentalGroup (Surface g) (base g) →* FundamentalGroup (Surface g) (base g)}
    (hθ : IsLoopInducedBy ⟨φ, φ.continuous⟩ θ) :
    ∃ (ψ : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier))
      (η : FundamentalGroup S.carrier (e.symm (base g)) →*
        FundamentalGroup S.carrier (e.symm (base g))),
      IsLoopInducedBy (markedMap ψ) η ∧ ∀ a, η (E a) = E (θ a) := by
  let Φ : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier := (e.trans φ).trans e.symm
  have hΦ : IsOrientationPreserving S.orientation S.orientation Φ :=
    he.symm_diffeomorph.comp (hφ.comp he (φ.mdifferentiable (by simp))
      (e.mdifferentiable (by simp))) (e.symm.mdifferentiable (by simp))
      ((e.trans φ).mdifferentiable (by simp))
  refine ⟨⟨Φ.toHomeomorph, ⟨Φ.contMDiff, Φ.symm.contMDiff⟩, hΦ, Set.image_empty _⟩,
    (E.toMonoidHom.comp θ).comp E.symm.toMonoidHom, ?_, fun a => by simp⟩
  refine IsLoopInducedBy.of_semiconj (h := ⟨e.symm, e.symm.continuous⟩)
    (ContinuousMap.ext fun a => ?_) hθ (fun a => ?_) fun b => ?_
  · show e.symm (φ a) = e.symm (φ (e (e.symm a)))
    rw [e.apply_symm_apply]
  · exact ⟨E.symm a, by rw [← hE, E.apply_symm_apply]⟩
  · rw [← hE, ← hE]
    simp

/-- On a closed surface of genus at least two central classes fix every character. -/
theorem isCharacterFixing_of_mem_center {g : ℕ} (h2 : 2 ≤ g)
    (hg : IsSurfaceOfType g 0 S.carrier)
    {h : MappingClassGroup S.orientation (∅ : Set S.carrier)}
    (hh : h ∈ Subgroup.center (MappingClassGroup S.orientation (∅ : Set S.carrier))) :
    IsCharacterFixing h := by
  obtain ⟨e, he⟩ : ∃ e : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Surface g,
      IsOrientationPreserving S.orientation (StandardCollar.orientation g) e :=
    exists_diffeomorph_of_isSurfaceOfType S hg
  obtain ⟨φ, rfl⟩ := MappingClassGroup.mk_surjective _ _ h
  have hbij : Function.Bijective
      (FundamentalGroup.map (⟨e.symm, e.symm.continuous⟩ : C(Surface g, S.carrier)) (base g)) :=
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv
      e.symm.toHomeomorph.toHomotopyEquiv).fullyFaithfulFunctor.map_bijective _ _
  let E : FundamentalGroup (Surface g) (base g) ≃*
      FundamentalGroup S.carrier (e.symm (base g)) := MulEquiv.ofBijective _ hbij
  obtain ⟨θ, hθ⟩ := exists_isLoopInducedBy φ (e.symm (base g))
  obtain ⟨β, hβ⟩ := exists_isLoopInducedBy φ⁻¹ (e.symm (base g))
  have hcomm : ∀ (ψ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g),
      IsOrientationPreserving (StandardCollar.orientation g) (StandardCollar.orientation g) ψ →
      ∀ {ϑ}, IsLoopInducedBy ⟨ψ, ψ.continuous⟩ ϑ →
        ∃ η, CommutesUpToConj θ η ∧ ∀ a, η (E a) = E (ϑ a) := fun ψ hψ {ϑ} hϑ => by
    obtain ⟨ψ', η, hη, hEη⟩ := exists_induced_of_standard e he E (fun _ => rfl) ψ hψ hϑ
    exact ⟨η, commutesUpToConj_of_mem_center hh hθ hη, hEη⟩
  have hop : ∀ (ψ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g), ⇑ψ =ᶠ[nhds (base g)] id →
      IsOrientationPreserving (StandardCollar.orientation g) (StandardCollar.orientation g) ψ :=
    fun ψ hψ => isOrientationPreserving_of_eventuallyEq_id _ ψ hψ
  refine isCharacterFixing_of_isLoopInducedBy hθ (fixesCharacters_of_commutesUpToConj h2
    (q := E.toMonoidHom.comp (presentation g)) (E.surjective.comp presentation_surjective)
    (fun σ => ?_) (β := β) (fun w => ?_) (fun i j hij hj => ?_) (fun i hi => ?_) fun τ hτ => ?_)
  · obtain ⟨σ', hσ'⟩ := exists_comp_presentation σ
    exact ⟨σ'.comp E.symm.toMonoidHom, by rw [← hσ']; ext a; simp⟩
  · obtain ⟨v, hv⟩ := (show IsLoopInducedBy (markedMap (φ⁻¹ * φ)) (β.comp θ) from
      hβ.comp hθ).exists_conj (isLoopInducedBy_id.of_homotopic (f := markedMap (φ⁻¹ * φ)) (by
        rw [show ContinuousMap.id S.carrier = markedMap (1 : markedDiffeomorphismGroup
          S.orientation (∅ : Set S.carrier)) from rfl]
        exact homotopic_of_mk_eq (by simp)))
    exact isConj_iff.2 ⟨v, (hv w).symm⟩
  · obtain ⟨η, hη, hEη⟩ := hcomm _ (hop _ (twist_eventuallyEq_id hij hj 1))
      (isLoopInducedBy_loopAction _ (twist_base hij hj 1))
    refine ⟨η, hη, fun k hk => ?_⟩
    obtain ⟨hx, hs⟩ := isIntervalTwist_loopAction_twist hij hj k hk
    set C := suffixProd j ((universalTuple g).map (E.toMonoidHom.comp (presentation g))).x i
    have hC : C = E (suffixProd j (presentedTuple g).x i) :=
      (map_suffixProd E.toMonoidHom _ _ _).symm
    show η (E ((presentedTuple g).x k)) =
        (if _ then C⁻¹ * E ((presentedTuple g).x k) * C else E ((presentedTuple g).x k)) ∧
      η (E ((presentedTuple g).s k)) =
        if _ then E ((presentedTuple g).s k) * C else E ((presentedTuple g).s k)
    rw [hEη, hEη, hx, hs, hC, apply_ite E, apply_ite E, map_mul, map_mul, map_mul, map_inv]
    exact ⟨rfl, rfl⟩
  · obtain ⟨ψ, hb, hψ, hx⟩ := exists_diffeomorph_exchange hi
    obtain ⟨η, hη, hEη⟩ := hcomm ψ (hop ψ hψ) (isLoopInducedBy_loopAction ψ hb)
    refine ⟨η, hη, Or.inr ?_⟩
    show IsConj (η (E ((presentedTuple g).x i))) (E ((presentedTuple g).s i))⁻¹
    rw [(presentedTuple_apply hi).1, (presentedTuple_apply hi).2, hEη, hx, map_inv]
  · obtain ⟨ψ, hb, hψ, hk⟩ := exists_diffeomorph_twist hτ
    obtain ⟨η, hη, hEη⟩ := hcomm ψ (hop ψ hψ) (isLoopInducedBy_loopAction ψ hb)
    refine ⟨η, hη, fun k hkg => ?_⟩
    have hc := Twist.self_congr hτ (P := presentedTuple g) (P' := loops g)
      (fun l hl => (presentedTuple_apply hl).1) fun l hl => (presentedTuple_apply hl).2
    show η (E ((presentedTuple g).x k)) =
        (τ.self g ((presentedTuple g).map E.toMonoidHom)).x k ∧
      η (E ((presentedTuple g).s k)) =
        (τ.self g ((presentedTuple g).map E.toMonoidHom)).s k
    rw [Twist.self_map, hEη, hEη, (presentedTuple_apply hkg).1, (presentedTuple_apply hkg).2,
      (hk k hkg).1, (hk k hkg).2, ← hc.1 k hkg, ← hc.2 k hkg]
    exact ⟨rfl, rfl⟩

end QuantumRep

end Canon

end
