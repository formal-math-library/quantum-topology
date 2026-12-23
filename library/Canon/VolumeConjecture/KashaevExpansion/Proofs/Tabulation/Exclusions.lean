import Canon.Bridge.Proofs.Hyperbolic.ComplementHomeomorph
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Lemmas.Knot.Isotopy
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.KnotGroup
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.Wirtinger
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Code
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.HyperbolicPrime

/-!
# The closed two-braids with three, five and seven crossings are not hyperbolic

When the under-passing arcs of a diagram run from the upper arc of the crossing before to that of
the crossing after, in one cyclic order of the crossings, the product `Δ` of two successive upper
arcs does not depend on the place, and conjugation by `Δ` moves every arc two crossings on.  So a
power of `Δ` is central in the Wirtinger group and has a nonzero degree.

* `VolumeConjecture.Expansion.exists_central_wirtingerGroup`: the central element.
* `VolumeConjecture.Expansion.SignedWord.excludedWords`: the words of the closed two-braids.
* `VolumeConjecture.Expansion.SignedWord.IsCodeOf.not_isHyperbolic_of_mem_excludedWords`: their
  knots are not hyperbolic.
-/

noncomputable section

open scoped Manifold

namespace VolumeConjecture.Expansion

/-- The Wirtinger group of a diagram that is built like a closed two-braid has a central element
other than the identity. -/
theorem exists_central_wirtingerGroup {D : Canon.LinkDiagram} (hfree : D.numFreeCircles = 0)
    (c₀ : Fin D.numCrossings) (σ : Fin D.numCrossings → Fin D.numCrossings) (s : Bool)
    (hper : σ^[D.numCrossings] c₀ = c₀)
    (h : ∀ c, D.isPositive c = s ∧
      ((D.edge (σ c, bif s then 0 else 2)).1 = c ∧
        (D.edge (σ c, bif s then 0 else 2)).2.val % 2 = 1) ∧
      ((D.edge (σ c, bif s then 2 else 0)).1 = σ (σ c) ∧
        (D.edge (σ c, bif s then 2 else 0)).2.val % 2 = 1) ∧
      ∃ j : Fin D.numCrossings, σ^[j.val] c₀ = c) :
    ∃ z : D.WirtingerGroup, z ≠ 1 ∧ ∀ g, Commute g z := by
  have hw := D.isWirtingerLabelling_arcGen
  set x : Fin D.numCrossings → D.WirtingerGroup := fun c => D.arcGen (c, 1) with hx
  have hu : ∀ y : Fin D.numCrossings × Fin 4, y.2.val % 2 = 1 → D.arcGen y = x y.1 := by
    rintro ⟨c, a⟩ ha
    fin_cases a
    · simp at ha
    · rfl
    · simp at ha
    · exact (hw.upper c).symm
  have hslot : ∀ c, D.arcGen (σ c, bif s then 0 else 2) = x c ∧
      D.arcGen (σ c, bif s then 2 else 0) = x (σ (σ c)) := fun c => by
    obtain ⟨-, ⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := h c
    exact ⟨by rw [← hw.edge, hu _ h2, h1], by rw [← hw.edge, hu _ h4, h3]⟩
  have hrel : ∀ c, x (σ (σ c)) = x (σ c) * x c * (x (σ c))⁻¹ := fun c => by
    have hl := hw.lower (σ c)
    rw [(h (σ c)).1] at hl
    obtain ⟨h1, h2⟩ := hslot c
    cases s
    · simp only [cond_false] at h1 h2
      rw [if_neg Bool.false_ne_true, h1, h2] at hl
      rw [hl]
      show _ = x (σ c) * ((x (σ c))⁻¹ * x (σ (σ c)) * x (σ c)) * (x (σ c))⁻¹
      group
    · simp only [cond_true] at h1 h2
      rw [if_pos rfl, h1, h2] at hl
      exact hl
  set Δ := x (σ c₀) * x c₀ with hΔ
  have hconst : ∀ c, x (σ c) * x c = Δ := fun c => by
    obtain ⟨-, -, -, j, rfl⟩ := h c
    induction j.val with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', hrel, inv_mul_cancel_right]
      exact ih
  have hmove : ∀ m c, SemiconjBy (Δ ^ m) (x c) (x (σ^[2 * m] c)) := fun m => by
    induction m with
    | zero => exact fun c => by simp
    | succ m ih =>
      intro c
      have h1 : SemiconjBy Δ (x (σ^[2 * m] c)) (x (σ (σ (σ^[2 * m] c)))) := by
        rw [SemiconjBy, ← hconst (σ^[2 * m] c), hrel]
        group
      rw [pow_succ', show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      exact h1.mul_left (ih c)
  have hcycle : ∀ c, σ^[2 * D.numCrossings] c = c := fun c => by
    obtain ⟨-, -, -, j, rfl⟩ := h c
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, two_mul,
      Function.iterate_add_apply, hper, hper]
  set z := Δ ^ D.numCrossings with hz
  refine ⟨z, fun h1 => ?_, fun g => ?_⟩
  · have h2 := congrArg D.wirtingerDegree h1
    rw [hz, map_pow, hΔ, map_mul, hx, D.wirtingerDegree_arcGen, D.wirtingerDegree_arcGen,
      ← ofAdd_add, ← ofAdd_nsmul] at h2
    have h3 := congrArg Multiplicative.toAdd (h2.trans D.wirtingerDegree.map_one)
    have := c₀.pos
    simp at h3
    omega
  · have hgen : ∀ c, Commute z (x c) := fun c => by
      have h1 := hmove D.numCrossings c
      rwa [hcycle] at h1
    have harc : ∀ y, Commute z (D.arcGen y) := by
      rintro ⟨c, a⟩
      obtain ⟨c', rfl⟩ : ∃ c', σ c' = c := by
        obtain ⟨-, -, -, ⟨_ | j, hj⟩, hc⟩ := h c
        · obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero hj.ne'
          refine ⟨σ^[m] c₀, ?_⟩
          show σ (σ^[m] c₀) = c
          rw [← Function.iterate_succ_apply' σ m c₀, Nat.succ_eq_add_one, ← hm, hper]
          exact hc
        · exact ⟨σ^[j] c₀, (Function.iterate_succ_apply' σ j c₀).symm.trans hc⟩
      obtain ⟨h1, h2⟩ := hslot c'
      have h0 := hgen c'
      have h4 := hgen (σ (σ c'))
      fin_cases a
      · cases s <;> simp only [cond_true, cond_false] at h1 h2
        · exact h2 ▸ h4
        · exact h1 ▸ h0
      · exact hgen (σ c')
      · cases s <;> simp only [cond_true, cond_false] at h1 h2
        · exact h1 ▸ h0
        · exact h2 ▸ h4
      · exact (hu (σ c', 3) (by simp)) ▸ hgen (σ c')
    have key : (MulAut.conj z).toMonoidHom = MonoidHom.id D.WirtingerGroup := by
      refine Canon.LinkDiagram.WirtingerGroup.hom_ext (fun y => ?_) fun k => ?_
      · show z * D.arcGen y * z⁻¹ = D.arcGen y
        rw [(harc y).eq, mul_inv_cancel_right]
      · exact Fin.elim0 (Fin.cast hfree k)
    exact (mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun key g)).symm

namespace SignedWord

/-- A word of a closed two-braid with `k` crossings: it starts with an upper visit if `b`, and
`s` is the sign of all crossings. -/
def twoStrandWord (k : ℕ) (b s : Bool) : SignedWord where
  word := (List.range (2 * k)).map fun i => 2 * (i % k) + (i + bif b then 1 else 0) % 2
  signs := List.replicate k s

/-- The words of the closed two-braids with three, five and seven crossings. -/
def excludedWords : List SignedWord :=
  [3, 5, 7].flatMap fun k =>
    [twoStrandWord k false false, twoStrandWord k false true, twoStrandWord k true false,
      twoStrandWord k true true]

variable {W : SignedWord}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A knot whose word has a central element other than the identity in the Wirtinger group is
not hyperbolic. -/
theorem IsCodeOf.not_isHyperbolic_of_central (hW : W.IsCodeOf K)
    (h : ∃ z : W.diagram.WirtingerGroup, z ≠ 1 ∧ ∀ g, Commute g z) : ¬ K.IsHyperbolic := by
  obtain ⟨-, L, hrep, hiso⟩ := hW
  obtain ⟨e⟩ : Nonempty (↥L.toSphere.complement ≃ₜ ↥K.complement) := by
    rcases hiso with h' | h'
    · exact h'.nonempty_homeomorph_complement
    · obtain ⟨e⟩ := h'.nonempty_homeomorph_complement
      refine ⟨(Homeomorph.setCongr ?_).trans e⟩
      ext x
      simp [Knot.Link.complement, Knot.Link.reverse, Knot.Link.carrier_reorient]
  intro hK
  refine Expansion.not_isHyperbolic_of_central (fun x => ?_)
    (isHyperbolic_of_homeomorph e.symm hK)
  have key : ∀ S : Set Canon.SphereThree, S = L.toPeriodOne.sphereImage → ∀ y : ↥Sᶜ,
      ∃ z : FundamentalGroup ↥Sᶜ y, z ≠ 1 ∧ ∀ g, Commute g z := by
    rintro S rfl y
    obtain ⟨E⟩ := hrep.nonempty_wirtingerGroup_mulEquiv y
    obtain ⟨z, hz, hzc⟩ := h
    exact ⟨E.symm z, fun h1 => hz (E.symm.injective (h1.trans E.symm.map_one.symm)),
      fun g => Commute.of_map E.injective (by simpa using hzc (E g))⟩
  exact key _ L.sphereImage_toPeriodOne.symm x

/-- **The knots of the excluded words are not hyperbolic.** -/
theorem IsCodeOf.not_isHyperbolic_of_mem_excludedWords (hW : W.IsCodeOf K)
    (h : W ∈ excludedWords) : ¬ K.IsHyperbolic := by
  have check : ∀ V ∈ excludedWords, V.diagram.numFreeCircles = 0 ∧
      let n := V.diagram.numCrossings
      let s := V.signs.getD 0 false
      let σ : Fin n → Fin n := fun c =>
        ⟨(c.val + bif s then 1 else n - 1) % n, Nat.mod_lt _ c.pos⟩
      ∃ c₀ : Fin n, σ^[n] c₀ = c₀ ∧ ∀ c, V.diagram.isPositive c = s ∧
        ((V.diagram.edge (σ c, bif s then 0 else 2)).1 = c ∧
          (V.diagram.edge (σ c, bif s then 0 else 2)).2.val % 2 = 1) ∧
        ((V.diagram.edge (σ c, bif s then 2 else 0)).1 = σ (σ c) ∧
          (V.diagram.edge (σ c, bif s then 2 else 0)).2.val % 2 = 1) ∧
        ∃ j : Fin n, σ^[j.val] c₀ = c := by
    decide +kernel
  obtain ⟨hfree, c₀, hper, hall⟩ := check W h
  exact hW.not_isHyperbolic_of_central (exists_central_wirtingerGroup hfree c₀ _ _ hper hall)

end SignedWord

end VolumeConjecture.Expansion
