import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.Assembly
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PointedStandard
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Handle.WordMoves
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.ForgetTransport
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.InfiniteFamily
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.WordSlide.Conjugate
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.WordSlide.Irreducible
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.AMU
import Canon.Other.Proofs.Manifold.Surface
import Canon.Other.Proofs.Manifold.Surface.PseudoAnosov

/-!
# Proofs of instances of the AMU property

The proof of the theorem of Andersen, Masbaum and Ueno on `M(0, 4)`, and that of infinitely many
independent examples in higher genus.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.QuantumRep

open HandlebodyProfile RegularFunction StandardSurface MarkedTransport

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]

/-- On the four-punctured sphere every pseudo-Anosov class has the AMU property.

Route: the classification of the mapping classes of the four-punctured sphere through twist words
and two by two matrices is `FourPuncturedSphere.exists_mk_eq_twistHom` with
`FourPuncturedSphere.IsPlaneChart.hasPeriodicCurve`, so a power of a pseudo-Anosov class is a word
that is not parabolic (`FourPuncturedSphere.exists_twist_word`). The quantum representation on the
two-dimensional space of colour one is `FourPuncturedSphere.exists_pictureFunctional_twist`, on
the picture functional, which factors through the coloured operators by
`FourPuncturedSphere.map_eq_zero_pictureFunctional`. That it has infinite projective order at all
large levels is `TwistMonodromy.exists_forall_pow_ne_smul`: some conjugate root is near the limit
at which the monodromy is hyperbolic. Departures: the space of conformal blocks and its curve
basis are replaced by the matrix of brackets with the two closed states
(`FourPuncturedSphere.isUnit_pictureFunctional_one`), and at odd levels colour `r - 3` stands for
colour one (`FourPuncturedSphere.meridianEigenvalue_sub_three`). -/
theorem satisfiesAMU_of_fourPuncturedSphere_proved (o : ManifoldOrientation (𝓡 2) M)
    (hM : IsSurfaceOfType 0 0 M) (P : Finset M) (hP : P.card = 4)
    (φ : MappingClassGroup o (P : Set M)) (hφ : IsPseudoAnosov φ) :
    HasInfiniteOrderAtLargeSUTwoLevels φ ∧ HasInfiniteOrderAtLargeSOThreeLevels φ := by
  have := hM.compactSpace
  exact FourPuncturedSphere.satisfiesAMU_of_forall_isTwistFunctional o hM P hP φ hφ
    ⟨4, fun _ hr _ hA _ hψ hor => FourPuncturedSphere.exists_isTwistFunctional hA hr hψ hor⟩

/-- Infinitely many pseudo-Anosov classes, no two with conjugate non-zero powers, satisfy the AMU
conjecture in the SO(3) theory.

Route: on the standard surface the classes are twist words in the single handles followed by a
push of the marked points round all the holes (`StandardSurface.wordSlide`), with turns from
`familyTurns`. No curve is periodic and the order is infinite by their action on based arcs and on
homology (`StandardSurface.isPseudoAnosov_wordSlide`). With all points of colour zero, where the
points may be forgotten (`satisfiesSOThreeAMU_classEquiv_of_forget`), the image has infinite
order, since the word moves the operators of a punctured torus in the first handle
(`QuantumRep.exists_forall_handleWord_moves`, through the two-dimensional blocks of
`TwistMonodromy.exists_forall_turn_iterate_ne`). No two powers are conjugate, by the sets of
traces on homology (`StandardSurface.range_eq_of_isConj`). The classification of surfaces carries
the family to any surface of genus `g` (`exists_diffeomorph_standardSurface_image_eq`).
Departures: Detcherry and Kalfagianni deduce the theorem from the exponential growth of
Turaev–Viro invariants of fibred link complements; here there is neither a three-manifold
invariant nor a hyperbolic structure, the examples are explicit words, and irreducibility is the
absence of periodic curves, as in the definition. -/
theorem exists_infinite_satisfiesAMU_proved (o : ManifoldOrientation (𝓡 2) M) (g : ℕ)
    (hM : IsSurfaceOfType g 0 M) (P : Finset M)
    (hgn : (P.card = 2 ∧ 3 ≤ g) ∨ (3 ≤ P.card ∧ P.card ≤ g)) :
    ∃ S : Set (MappingClassGroup o (P : Set M)), S.Infinite ∧
      (∀ φ ∈ S, IsPseudoAnosov φ ∧ HasInfiniteOrderAtLargeSOThreeLevels φ) ∧
      S.Pairwise fun φ ψ => ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → ¬ IsConj (φ ^ a) (ψ ^ b) := by
  have hg : 2 ≤ g := by omega
  set n := P.card
  obtain ⟨Θ, hΘ, hP⟩ := exists_diffeomorph_standardSurface_image_eq o hM
    (Q := slidePoints (g := g) (by omega) n) (card_slidePoints _ n).symm
  set e := classEquiv Θ hΘ hP
  let Φ : ℕ → MappingClassGroup o (P : Set M) := fun t =>
    e (MappingClassGroup.mk _ _ (wordSlide hg n (familyTurns g t)))
  have hle : ∀ t, ∀ j < g, familyTurns g t 0 ≤ familyTurns g t j := fun t j _ => by
    simp only [familyTurns, Nat.cast_le]; omega
  have hconj : ∀ t s a b, a ≠ (0 : ℤ) → b ≠ (0 : ℤ) → IsConj (Φ t ^ a) (Φ s ^ b) → t = s :=
    fun t s a b ha hb h => by
      have h' := e.symm.toMonoidHom.map_isConj h
      simp only [Φ, MulEquiv.coe_toMonoidHom, map_zpow, MulEquiv.symm_apply_apply] at h'
      exact eq_of_range_familyTurns hg (range_eq_of_isConj hg (by omega) (by simp [familyTurns])
        (by simp [familyTurns]) (hle t) (hle s) ha hb h')
  refine ⟨range Φ, infinite_range_of_injective fun t s h => hconj t s 1 1 one_ne_zero one_ne_zero
    (by rw [h]), ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    refine ⟨isPseudoAnosov_classEquiv Θ hΘ hP (isPseudoAnosov_wordSlide hg
        (n := n) (by omega) (by omega)
      (fun j _ => lt_familyTurns g t j) (familyTurns_injective g t).injOn), ?_⟩
    obtain ⟨r₀, hr⟩ := exists_forall_handleWord_moves hg (familyTurns g t)
      (by simp only [familyTurns]; omega)
    refine satisfiesSOThreeAMU_classEquiv_of_forget Θ hΘ hP ⟨r₀, fun r hr₀ hodd A hA N hN => ?_⟩
    rw [forgetPointsClass_wordSlide]
    exact hr r hr₀ hodd A hA _ (fun q hq => by
      obtain ⟨i, -, rfl⟩ := mem_slidePoints.1 hq
      exact two_le_slidePoint hg n i) (unmarkedWord _) rfl N hN
  · rintro _ ⟨t, rfl⟩ _ ⟨s, rfl⟩ hne a b ha hb h
    exact hne (congrArg Φ (hconj t s a b ha hb h))


end Canon.QuantumRep

end
