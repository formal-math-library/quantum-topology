/-
Tests of stable diffeomorphism of links in thickened surfaces.
-/
import Canon.Virtual.StableDiffeomorphism
import Canon.Virtual.StableEquivalence.Sanity
import Canon.Manifold.DiffeomorphicPairs.Sanity
import Canon.Lemmas.Virtual.FlipPairs
import Canon.Lemmas.Virtual.SmoothIsotopyExtension
import Canon.Lemmas.Virtual.UnorientedMoves

/-!
# Tests for stable diffeomorphism of links in thickened surfaces

* The oriented relation is an equivalence relation containing isotopy and the diffeomorphisms of
  product form, and it implies diffeomorphism of pairs.
* Stable equivalence implies stable diffeomorphism, which is exactly stable equivalence with the
  diffeomorphisms of pairs added; the turned-over torus shows that it is coarser.
* The sphere with two circles is stably diffeomorphic to two spheres with one circle each, and
  not diffeomorphic.
* Turning the thickened torus over is allowed also for oriented links.
* The number of components is an invariant, and the directions of the components count.
* The relation of links as subsets is the one of oriented links after reversals of components.
-/

noncomputable section

namespace Virtual.SurfaceLink

open scoped Manifold ContDiff
open Manifold.Orientation

variable {P Q R : SurfaceLink}

/-- Every oriented link is diffeomorphic to itself. -/
theorem isOrientedDiffeomorphic_refl (P : SurfaceLink) : IsOrientedDiffeomorphic P P :=
  ⟨Diffeomorph.refl _ _ ∞, Equiv.refl _, preserves_diffeomorph_refl _, fun _ _ => rfl⟩

/-- Diffeomorphism of oriented links is symmetric. -/
theorem IsOrientedDiffeomorphic.symm (h : IsOrientedDiffeomorphic P Q) :
    IsOrientedDiffeomorphic Q P := by
  obtain ⟨Φ, σ, hΦ, hl⟩ := h
  refine ⟨Φ.symm, σ.symm, hΦ.diffeomorph_symm, fun i t => ?_⟩
  rw [← Φ.symm_apply_apply (P.link (σ.symm i) t), hl, σ.apply_symm_apply]

/-- Diffeomorphism of oriented links is transitive. -/
theorem IsOrientedDiffeomorphic.trans (h : IsOrientedDiffeomorphic P Q)
    (h' : IsOrientedDiffeomorphic Q R) : IsOrientedDiffeomorphic P R := by
  obtain ⟨Φ, σ, hΦ, hl⟩ := h
  obtain ⟨Φ', σ', hΦ', hl'⟩ := h'
  refine ⟨Φ.trans Φ', σ.trans σ', hΦ.diffeomorph_trans hΦ', fun i t => ?_⟩
  rw [Diffeomorph.coe_trans, Function.comp_apply, hl, hl']
  rfl

/-- A diffeomorphism of product form is one of oriented links. -/
theorem IsProductIsomorphic.isOrientedDiffeomorphic (h : IsProductIsomorphic P Q) :
    IsOrientedDiffeomorphic P Q := by
  obtain ⟨f, hn, hf, hl⟩ := h
  exact ⟨f.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞), finCongr hn,
    hf.prodMap (preserves_diffeomorph_refl _) (f.mdifferentiable (by simp)) mdifferentiable_id,
    fun i t => (hl i t).symm⟩

/-- Isotopic oriented links are diffeomorphic: the isotopy extends to the thickened surface. -/
theorem IsIsotopic.isOrientedDiffeomorphic (h : IsIsotopic P Q) :
    IsOrientedDiffeomorphic P Q := by
  obtain ⟨L, h₁, h₂, ⟨σ, he⟩, rfl⟩ := h
  obtain ⟨ψ, hψ, hψ0, hψ1, -⟩ :=
    Knot.Link.exists_ambient_isotopy_of_isotopicB (L := P.link.reindex σ)
      (fun i t => P.mem_interior (σ i) t) h₁ he
  refine ⟨ψ 1, σ.symm, preserves_of_isotopy P ψ hψ hψ0 1, fun i t => ?_⟩
  have h := hψ1 (σ.symm i) t
  rwa [show (P.link.reindex σ) (σ.symm i) = P.link i from
    congrArg P.link.toFun (σ.apply_symm_apply i)] at h

/-- Forgetting the directions leaves a diffeomorphism of pairs. -/
theorem IsOrientedDiffeomorphic.diffeomorphicPairs (h : IsOrientedDiffeomorphic P Q) :
    (P.orientation.prod (icc 0 1)).DiffeomorphicPairs (Q.orientation.prod (icc 0 1))
      P.link.carrier Q.link.carrier := by
  obtain ⟨Φ, σ, hΦ, hl⟩ := h
  refine ⟨Φ, hΦ, Set.ext fun x => ⟨?_, fun hx => ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hy
    exact Knot.Link.mem_carrier.2 ⟨σ i, t, (hl i t).symm⟩
  · obtain ⟨j, t, rfl⟩ := Knot.Link.mem_carrier.1 hx
    exact ⟨P.link (σ.symm j) t, Knot.Link.mem_carrier.2 ⟨_, _, rfl⟩, by
      rw [hl, σ.apply_symm_apply]⟩

/-- The number of components is an invariant of diffeomorphism of oriented links. -/
theorem IsOrientedDiffeomorphic.n_eq (h : IsOrientedDiffeomorphic P Q) : P.n = Q.n := by
  obtain ⟨-, σ, -⟩ := h
  simpa using Fintype.card_congr σ

/-- Stable equivalence implies stable diffeomorphism. -/
theorem StablyEquivalent.stablyDiffeomorphic (h : StablyEquivalent P Q) :
    StablyDiffeomorphic P Q :=
  h.mono fun _ _ h => h.imp_left fun ⟨Φ, hΦ, _, hl⟩ => ⟨Φ, hΦ, hl⟩

/-- Stable equivalence of oriented links implies their stable diffeomorphism. -/
theorem OrientedStablyEquivalent.orientedStablyDiffeomorphic (h : OrientedStablyEquivalent P Q) :
    OrientedStablyDiffeomorphic P Q :=
  h.mono fun _ _ h => h.imp_right (Or.imp_left fun h => h.isOrientedDiffeomorphic)

/-- Stable diffeomorphism is stable equivalence with the diffeomorphisms of pairs added. -/
theorem stablyDiffeomorphic_iff : StablyDiffeomorphic P Q ↔
    Relation.EqvGen (fun A B : SurfaceLink => A.StablyEquivalent B ∨
      (A.orientation.prod (icc 0 1)).DiffeomorphicPairs (B.orientation.prod (icc 0 1))
        A.link.carrier B.link.carrier) P Q := by
  constructor
  · intro h
    exact h.mono fun _ _ h => h.symm.imp_left fun h => .rel _ _ (Or.inr h)
  · intro h
    induction h with
    | rel A B h => exact h.elim (fun h => h.stablyDiffeomorphic) fun h => .rel _ _ (Or.inl h)
    | refl A => exact .refl A
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Forgetting the directions, oriented stable diffeomorphism is stable diffeomorphism. -/
theorem OrientedStablyDiffeomorphic.stablyDiffeomorphic (h : OrientedStablyDiffeomorphic P Q) :
    StablyDiffeomorphic P Q :=
  h.mono fun _ _ h => by
    rcases h with h | h | h
    · exact Or.inl h.isOrientedDiffeomorphic.diffeomorphicPairs
    · exact Or.inl h.diffeomorphicPairs
    · exact Or.inr (isDestabilisation_of_isVerticalDestabilisation h)

/-- Reversals of components can be carried along an oriented stable diffeomorphism, in both
directions. -/
theorem OrientedStablyDiffeomorphic.exists_reorient (h : OrientedStablyDiffeomorphic P Q) :
    (∀ ε, ∃ ε', OrientedStablyDiffeomorphic (P.reorient ε) (Q.reorient ε')) ∧
      ∀ ε', ∃ ε, OrientedStablyDiffeomorphic (P.reorient ε) (Q.reorient ε') := by
  induction h with
  | rel P Q h =>
    obtain ⟨τ, hτ⟩ : ∃ τ : Fin Q.n ≃ Fin P.n, ∀ ε : Fin P.n → Bool,
        OrientedStablyDiffeomorphic (P.reorient ε) (Q.reorient (ε ∘ τ)) := by
      rcases h with h | ⟨Φ, σ, hΦ, hl⟩ | h
      · obtain ⟨τ, hτ⟩ := h.exists_reorient
        exact ⟨τ, fun ε => .rel _ _ (.inl (hτ ε))⟩
      · have key (ε : Fin P.n → Bool) (i : Fin P.n) (t : ℝ) :
            Φ (P.link i (Knot.Link.flip (ε i) t)) =
              Q.link (σ i) (Knot.Link.flip (ε (σ.symm (σ i))) t) := by
          rw [hl, σ.symm_apply_apply]
        exact ⟨σ.symm, fun ε => .rel _ _ (.inr (.inl ⟨Φ, σ, hΦ, key ε⟩))⟩
      · obtain ⟨-, -, hn, -⟩ := id h
        exact ⟨finCongr hn.symm, fun ε => .rel _ _ (.inr (.inr (h.reorient hn ε)))⟩
    refine ⟨fun ε => ⟨_, hτ ε⟩, fun ε' => ⟨ε' ∘ τ.symm, ?_⟩⟩
    simpa [Function.comp_def] using hτ (ε' ∘ τ.symm)
  | refl P => exact ⟨fun ε => ⟨ε, .refl _⟩, fun ε => ⟨ε, .refl _⟩⟩
  | symm P Q _ ih =>
    exact ⟨fun ε => (ih.2 ε).imp fun _ h => .symm _ _ h,
      fun ε' => (ih.1 ε').imp fun _ h => .symm _ _ h⟩
  | trans P Q R _ _ ih ih' =>
    refine ⟨fun ε => ?_, fun ε' => ?_⟩
    · obtain ⟨δ, h⟩ := ih.1 ε
      exact (ih'.1 δ).imp fun _ h' => .trans _ _ _ h h'
    · obtain ⟨δ, h'⟩ := ih'.2 ε'
      exact (ih.2 δ).imp fun _ h => .trans _ _ _ h h'

/-- **The relation of links without directions**: links in thickened surfaces are stably
diffeomorphic as subsets exactly when they are so as oriented links after the reversal of some
components of the first. -/
theorem stablyDiffeomorphic_iff_exists_reorient :
    StablyDiffeomorphic P Q ↔ ∃ ε, OrientedStablyDiffeomorphic (P.reorient ε) Q := by
  have htrans : ∀ {A B C : SurfaceLink}, (∃ ε, OrientedStablyDiffeomorphic (A.reorient ε) B) →
      (∃ ε, OrientedStablyDiffeomorphic (B.reorient ε) C) →
      ∃ ε, OrientedStablyDiffeomorphic (A.reorient ε) C := by
    rintro A B C ⟨ε, h⟩ ⟨δ, h'⟩
    obtain ⟨δ', h''⟩ := h.exists_reorient.2 δ
    exact ⟨fun i => xor (ε i) (δ' i), .trans _ _ _ (reorient_reorient A ε δ' ▸ h'') h'⟩
  constructor
  · intro h
    induction h with
    | rel A B h =>
      rcases h with ⟨Φ, hΦ, hl⟩ | h
      · have hK : (A.link.mapDiffeo Φ).carrier = B.link.carrier :=
          (Knot.Link.carrier_mapDiffeo _ _).trans hl
        obtain ⟨ε, hε⟩ := exists_reorient_of_carrier_eq B _ hK
        refine htrans ⟨fun _ => false, ?_⟩ ⟨ε, hε.orientedStablyDiffeomorphic⟩
        exact .rel _ _ (.inr (.inl ⟨Φ, Equiv.refl _, hΦ, fun _ _ => rfl⟩))
      · obtain ⟨A', B', hA, hB, ε, hU⟩ := h.exists_isVerticalDestabilisation_reorient
        exact htrans ⟨fun _ => false, .trans _ _ _ (.rel _ _ (.inl hA)) (.rel _ _ (.inr (.inr hB)))⟩
          ⟨ε, hU.orientedStablyDiffeomorphic⟩
    | refl A => exact ⟨fun _ => false, .refl A⟩
    | symm A B _ ih =>
      obtain ⟨ε, h⟩ := ih
      obtain ⟨ε', h'⟩ := h.exists_reorient.1 ε
      rw [reorient_reorient_self] at h'
      exact ⟨ε', .symm _ _ h'⟩
    | trans A B C _ _ ih ih' => exact htrans ih ih'
  · rintro ⟨ε, h⟩
    exact .trans _ _ _ (StablyEquivalent.stablyDiffeomorphic (.rel _ _ (.inl
      (isIsomorphic_reorient P ε)))) h.stablyDiffeomorphic

/-- The number of components is an invariant of stable diffeomorphism. -/
theorem StablyDiffeomorphic.n_eq (h : StablyDiffeomorphic P Q) : P.n = Q.n := by
  induction h with
  | rel A B h =>
    rcases h with ⟨Φ, -, hΦ⟩ | h
    · refine numComponents_eq_of_carrier_equiv A.link B.link Φ Φ.symm Φ.continuous.continuousOn
        Φ.symm.continuous.continuousOn (fun x hx => hΦ ▸ ⟨x, hx, rfl⟩) (fun y hy => ?_)
        (fun x _ => Φ.symm_apply_apply x) fun y _ => Φ.apply_symm_apply y
      rw [← hΦ] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rwa [Φ.symm_apply_apply]
    · exact h.n_eq
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A knot is not stably diffeomorphic to a link of two circles. -/
theorem not_stablyDiffeomorphic_circlePair :
    ¬ StablyDiffeomorphic (sphereKnot (1 / 2) (by norm_num)) (sphereCircles (1 / 2) (by norm_num)) :=
  fun h => absurd h.n_eq (show (1 : ℕ) ≠ 2 by decide)

/-- Nor is it so as an oriented link. -/
theorem not_orientedStablyDiffeomorphic_circlePair :
    ¬ OrientedStablyDiffeomorphic (sphereKnot (1 / 2) (by norm_num))
      (sphereCircles (1 / 2) (by norm_num)) :=
  fun h => not_stablyDiffeomorphic_circlePair h.stablyDiffeomorphic

/-- Example: the rotation of the sphere carries the oriented knot onto the turned one. -/
theorem isOrientedDiffeomorphic_sphereKnot_turned (a : ℝ) (ha : 0 < a ∧ a < 1) :
    IsOrientedDiffeomorphic (sphereKnot a ha) (sphereKnotTurned a ha) :=
  (isProductIsomorphic_sphereKnot_turned a ha).isOrientedDiffeomorphic

/-- Destabilisation counts: two circles on the sphere and one circle on each of two spheres are
stably diffeomorphic, also as oriented links, although the thickened surfaces are not
homeomorphic. -/
theorem stablyDiffeomorphic_circlesPair (ha : 0 < (Witnesses.half : ℝ) ∧ (Witnesses.half : ℝ) < 1) :
    StablyDiffeomorphic (Witnesses.circlesPair Witnesses.half ha)
        (Witnesses.twoSpheresPair Witnesses.half ha) ∧
      OrientedStablyDiffeomorphic (Witnesses.circlesPair Witnesses.half ha)
        (Witnesses.twoSpheresPair Witnesses.half ha) :=
  ⟨stablyEquivalent_circlesPair.stablyDiffeomorphic,
    orientedStablyEquivalent_circlesPair.orientedStablyDiffeomorphic⟩

open Virtual.Witnesses in
/-- Turning the thickened torus over is allowed: stable diffeomorphism is coarser than stable
equivalence. -/
theorem stablyDiffeomorphic_not_stablyEquivalent :
    StablyDiffeomorphic flippedMeridiansPair twoMeridiansPair ∧
      ¬ StablyEquivalent flippedMeridiansPair twoMeridiansPair :=
  ⟨.symm _ _ (.rel _ _ (Or.inl diffeomorphicPairs_twoMeridians_turnedOver.1)),
    diffeomorphicPairs_twoMeridians_turnedOver.2⟩

open Virtual.Witnesses in
/-- Turning over is allowed also for oriented links: the turned thickened torus gives diffeomorphic
oriented links which no moves of product form relate. -/
theorem isOrientedDiffeomorphic_turnedOver :
    IsOrientedDiffeomorphic twoMeridiansPair flippedMeridiansPair ∧
      ¬ OrientedStablyEquivalent flippedMeridiansPair twoMeridiansPair :=
  ⟨⟨torusTurnOver, Equiv.refl _, preserves_torusTurnOver, fun _ _ => rfl⟩,
    fun h => not_stablyEquivalent_flippedMeridiansPair h.stablyEquivalent⟩

/-- On the thickened torus circles parallel to the meridian below the longitude and at one level
are not coherently over-linked, whatever their directions. -/
theorem not_isCoherentlyOverLinked_of_meridians_under_longitude
    {L : Fin 3 → ℝ → (Circle × Circle) × unitInterval} {a b : unitInterval} (hab : b < a)
    {ε : Bool} (h₀ : ∀ t, L 0 t = ((1, Circle.exp t), a))
    (h₁ : ∀ t, L 1 t = ((Circle.exp t, 1), b))
    (h₂ : ∀ t, L 2 t = ((Circle.exp (if ε then -t else t), -1), b)) :
    ¬ Virtual.IsCoherentlyOverLinked L := by
  rintro ⟨i, f, hf, hf0, hf1, hw⟩
  have key : ∀ (j : Fin 3) (g : ℝ → Circle) (c : Circle), j ≠ i → Continuous g →
      Function.Periodic g (2 * Real.pi) → (∀ t, L j t = ((g t, c), b)) →
      (∀ t t' (s : unitInterval), s ≤ b → L i t' ≠ ((g t, c), s)) → False := by
    intro j g c hj hg hper hL hmiss
    have hγ : L j = fun t => ((g t, c), b) := funext hL
    have h0 : WindsAlong f (L j) 0 :=
      windsAlong_zero_of_lowered (A := Set.range (L i)) hf hf0 hf1
        (hγ ▸ (hg.prodMk continuous_const).prodMk continuous_const)
        (fun t => by rw [hL, hL, hper]) fun t s hs ⟨t', ht'⟩ => by
          rw [hL] at hs ht'
          exact hmiss t t' s hs ht'
    exact absurd ((hw j hj).unique h0) one_ne_zero
  have hexp : Function.Periodic (fun t : ℝ => Circle.exp t) (2 * Real.pi) := fun t => by
    show Circle.exp (t + 2 * Real.pi) = _
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hne : (-1 : Circle) ≠ 1 := fun e => by
    have := congrArg (fun z : Circle => (z : ℂ)) e
    norm_num at this
  fin_cases i
  · exact key 1 Circle.exp 1 (by decide) Circle.exp.continuous hexp h₁ fun t t' s hs e =>
      not_le.2 hab (le_of_eq_of_le (congrArg Prod.snd ((h₀ t').symm.trans e)) hs)
  · refine key 2 (fun t => Circle.exp (if ε then -t else t)) (-1) (by decide) ?_ ?_ h₂
      fun t t' s _ e => hne (congrArg (fun p => p.1.2) ((h₁ t').symm.trans e)).symm
    · cases ε <;> simp <;> fun_prop
    · intro t
      cases ε
      · exact hexp t
      · simp [Circle.exp_add, Circle.exp_neg]
  · exact key 1 Circle.exp 1 (by decide) Circle.exp.continuous hexp h₁ fun t t' s _ e =>
      hne (congrArg (fun p => p.1.2) ((h₂ t').symm.trans e))

open Virtual.Witnesses in
/-- The directions of the components count: no orientation-preserving diffeomorphism of the
thickened torus, even one which turns it over, carries the two parallel circles over the
longitude onto the same circles with one run backwards, direction included. -/
theorem not_isOrientedDiffeomorphic_reversed :
    ¬ IsOrientedDiffeomorphic twoMeridiansPair twoMeridiansPairReversed := by
  rintro ⟨Φ, σ, -, hl⟩
  set U := {x : twoMeridiansPair.S | (Φ (x, 0)).2 = 1} with hU
  have : PreconnectedSpace twoMeridiansPair.S :=
    inferInstanceAs (PreconnectedSpace (Circle × Circle))
  have hends := fun p => snd_diffeomorph_mem_iff Φ p
  have hne := fun x => snd_apply_zero_ne_snd_apply_one Φ x
  rcases isClopen_iff.1 (isClopen_setOf_snd_eq_one Φ (Or.inl rfl)) with h | h
  · have h0 : ∀ x, (Φ (x, 0)).2 = 0 := fun x => ((hends (x, 0)).2 (Or.inl rfl)).resolve_right
      fun e => Set.eq_empty_iff_forall_notMem.1 h x e
    refine not_isCoherentlyOverLinked_twoMeridiansPairReversed
      ((isCoherentlyOverLinked_iff_of_homeomorph Φ.toHomeomorph (fun p => ⟨fun e => ?_, fun e => ?_⟩)
        σ.symm fun j t => ?_).1 isCoherentlyOverLinked_twoMeridiansPair)
    · refine ((hends p).1 (Or.inl e)).resolve_right fun e1 => hne p.1 ?_
      rw [h0, ← e1]
      exact e.symm
    · rw [show p = (p.1, 0) from Prod.ext rfl e]
      exact h0 p.1
    · show twoMeridiansPairReversed.link j t = Φ (twoMeridiansPair.link (σ.symm j) t)
      rw [hl, σ.apply_symm_apply]
  · have h0 : ∀ x, (Φ (x, 0)).2 = 1 := fun x => Set.eq_univ_iff_forall.1 h x
    let Ψ := Φ.toHomeomorph.trans
      ((Homeomorph.refl (Circle × Circle)).prodCongr unitInterval.symmHomeomorph)
    refine not_isCoherentlyOverLinked_of_meridians_under_longitude (ε := true)
      (L := fun j t => ((twoMeridiansPairReversed.link j t).1,
        unitInterval.symm (twoMeridiansPairReversed.link j t).2))
      (a := unitInterval.symm third) (b := unitInterval.symm twoThirds)
      ?_ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      ((isCoherentlyOverLinked_iff_of_homeomorph Ψ (fun p => ⟨fun e => ?_, fun e => ?_⟩)
        σ.symm fun j t => ?_).1 isCoherentlyOverLinked_twoMeridiansPair)
    · exact Subtype.coe_lt_coe.1 (by simp [third, twoThirds]; norm_num)
    · have e₂ : unitInterval.symm (Φ p).2 = 0 := e
      have e' : (Φ p).2 = 1 := by
        rw [← unitInterval.symm_symm (Φ p).2, e₂, unitInterval.symm_zero]
      refine ((hends p).1 (Or.inr e')).resolve_right fun e1 => hne p.1 ?_
      rw [h0, show (p.1, (1 : unitInterval)) = p from Prod.ext rfl e1.symm]
      exact e'.symm
    · show unitInterval.symm (Φ p).2 = 0
      rw [show p = (p.1, 0) from Prod.ext rfl e, h0, unitInterval.symm_one]
    · show _ = ((Φ (twoMeridiansPair.link (σ.symm j) t)).1,
        unitInterval.symm (Φ (twoMeridiansPair.link (σ.symm j) t)).2)
      rw [hl, σ.apply_symm_apply]
      rfl

end Virtual.SurfaceLink

end
