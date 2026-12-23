/-
Tests for `Canon.Published2.Braid.CommutatorMove`: knot types modulo pure braid commutators.
-/
import Canon.Knot.GammaEquivalence.Sanity
import Canon.Published2.Braid.CommutatorMove
import Canon.Published3.Braid.ClosureGamma

/-!
# Tests for knot types modulo pure braid commutators

* The theorem of Stanford that the source quotes: two knot types have the same class of depth `k`
  exactly when the Vassiliev invariants of order at most `k` do not tell them apart.
* The relation is an equivalence relation, it is γ_{k+1}-equivalence of the library, and connected
  sums make the set of classes an abelian group.
* Values: there is one class for `k = 0` and for `k = 1`, while the trefoil and the trivial knot
  have different classes for `k ≥ 2`, and the two trefoils for `k ≥ 3`.
-/

namespace Published2.Braid.CommutatorMoveSanity

open scoped Manifold

open _root_.Braid

/-- The knots in `ℝ³`, as periodic curves. -/
abbrev Curve : Type :=
  Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1

/-- A link isotopic to a closure of a braid is a closure of it. -/
theorem isClosure_congr {n : ℕ} {β : BraidGroup n} {L L' : Curve} (h : IsClosure β L)
    (e : L.knotType = L'.knotType) : IsClosure β L' :=
  h.of_isotopic (Knot.Link.knotType_eq_iff.1 e)

/-- **γ-equivalence.** The types of two knots differ by a pure braid commutator of depth `k` exactly
when the knots are γ_{k+1}-equivalent, a relation defined with another closure of braids. -/
theorem isCommutatorMove_knotType_iff {k : ℕ} {L₁ L₂ : Curve} :
    IsCommutatorMove k L₁.knotType L₂.knotType ↔ Knot.IsGammaEquivalent (k + 1) L₁ L₂ := by
  refine Iff.trans ?_ (iff_of_eq (congrFun (congrFun
    (gammaEquivalent_eq_closureGammaRel k.succ_pos) L₁) L₂)).symm
  constructor
  · rintro ⟨n, β, c, L₁', L₂', hc, h₁, h₂, e₁, e₂⟩
    refine ⟨n, β, β * c * β⁻¹, (lowerCentralSeries_pureBraidGroup_normal n k).conj_mem c hc β,
      isClosure_congr h₁ e₁, ?_⟩
    rw [inv_mul_cancel_right]
    exact isClosure_congr h₂ e₂
  · rintro ⟨n, β, p, hp, h₁, h₂⟩
    refine ⟨n, β, β⁻¹ * p * β, L₁, L₂, ?_, h₁, ?_, rfl, rfl⟩
    · simpa using (lowerCentralSeries_pureBraidGroup_normal n k).conj_mem p hp β⁻¹
    · rwa [mul_assoc, mul_inv_cancel_left]

/-- The same relation between the knots themselves is `Published3.Braid.ClosureGammaEquivalent`. -/
theorem isCommutatorMove_knotType_iff_closureGammaEquivalent {k : ℕ} {L₁ L₂ : Curve} :
    IsCommutatorMove k L₁.knotType L₂.knotType ↔
      Published3.Braid.ClosureGammaEquivalent k L₁ L₂ :=
  isCommutatorMove_knotType_iff.trans
    (iff_of_eq (congrFun (congrFun (gammaEquivalent_eq_closureGammaRel k.succ_pos) L₁) L₂))

/-- The relation is an equivalence relation. -/
theorem equivalence_isCommutatorMove (k : ℕ) : Equivalence (IsCommutatorMove k) := by
  have H := Knot.GammaEquivalenceSanity.equivalence_isGammaEquivalent k.succ_pos
  refine ⟨fun K => ?_, fun {K₁ K₂} h => ?_, fun {K₁ K₂ K₃} h h' => ?_⟩
  · obtain ⟨L, rfl⟩ := Knot.Link.knotType_surjective K
    exact isCommutatorMove_knotType_iff.2 (H.refl L)
  · obtain ⟨L₁, rfl⟩ := Knot.Link.knotType_surjective K₁
    obtain ⟨L₂, rfl⟩ := Knot.Link.knotType_surjective K₂
    exact isCommutatorMove_knotType_iff.2 (H.symm (isCommutatorMove_knotType_iff.1 h))
  · obtain ⟨L₁, rfl⟩ := Knot.Link.knotType_surjective K₁
    obtain ⟨L₂, rfl⟩ := Knot.Link.knotType_surjective K₂
    obtain ⟨L₃, rfl⟩ := Knot.Link.knotType_surjective K₃
    exact isCommutatorMove_knotType_iff.2 (H.trans (isCommutatorMove_knotType_iff.1 h)
      (isCommutatorMove_knotType_iff.1 h'))

/-- Two knot types have the same class exactly when they differ by a pure braid commutator. -/
theorem ofType_eq_ofType_iff {k : ℕ} {K₁ K₂ : KnotType} :
    CommutatorClass.ofType k K₁ = CommutatorClass.ofType k K₂ ↔ IsCommutatorMove k K₁ K₂ :=
  ⟨fun h => (equivalence_isCommutatorMove k).eqvGen_iff.1 (Quot.eqvGen_exact h), Quot.sound⟩

/-- **The theorem of Stanford** quoted by the source: two knot types have the same class of depth
`k` exactly when the Vassiliev invariants of order at most `k` do not tell them apart. -/
theorem ofType_eq_ofType_iff_nEquivalent {k : ℕ} {K₁ K₂ : KnotType} :
    CommutatorClass.ofType k K₁ = CommutatorClass.ofType k K₂ ↔ Vassiliev.NEquivalent k K₁ K₂ := by
  obtain ⟨L₁, rfl⟩ := Knot.Link.knotType_surjective K₁
  obtain ⟨L₂, rfl⟩ := Knot.Link.knotType_surjective K₂
  rw [ofType_eq_ofType_iff, isCommutatorMove_knotType_iff,
    Knot.GammaEquivalenceSanity.isGammaEquivalent_succ_iff_nEquivalent]

/-- Every class is the class of a knot type. -/
theorem ofType_surjective (k : ℕ) : Function.Surjective (CommutatorClass.ofType k) :=
  Quot.mk_surjective

/-- There is one class of depth `1`, and so of depth `0`. -/
theorem isCommutatorMove_one (K₁ K₂ : KnotType) : IsCommutatorMove 1 K₁ K₂ := by
  obtain ⟨L₁, rfl⟩ := Knot.Link.knotType_surjective K₁
  obtain ⟨L₂, rfl⟩ := Knot.Link.knotType_surjective K₂
  exact isCommutatorMove_knotType_iff.2 (Knot.GammaEquivalenceSanity.isGammaEquivalent_two L₁ L₂)

/-- The relation gets finer when the depth grows. -/
theorem isCommutatorMove_of_le {j k : ℕ} (hjk : j ≤ k) {K₁ K₂ : KnotType}
    (h : IsCommutatorMove k K₁ K₂) : IsCommutatorMove j K₁ K₂ := by
  obtain ⟨n, β, c, L₁, L₂, hc, h'⟩ := h
  exact ⟨n, β, c, L₁, L₂, Subgroup.lowerCentralSeries_antitone _ hjk hc, h'⟩

/-- **Two classes.** The trivial knot and the left-handed trefoil have different classes of every
depth from `2` on. -/
theorem ofType_unknot_ne_ofType_leftTrefoil {k : ℕ} (hk : 2 ≤ k) :
    CommutatorClass.ofType k Knot.unknot.knotType ≠
      CommutatorClass.ofType k Knot.leftTrefoil.knotType := fun h =>
  Knot.GammaEquivalenceSanity.not_isGammaEquivalent_unknot_leftTrefoil (by omega)
    (isCommutatorMove_knotType_iff.1 (ofType_eq_ofType_iff.1 h))

/-- The two trefoils have different classes of every depth from `3` on. -/
theorem ofType_leftTrefoil_ne_ofType_rightTrefoil {k : ℕ} (hk : 3 ≤ k) :
    CommutatorClass.ofType k Knot.leftTrefoil.knotType ≠
      CommutatorClass.ofType k Knot.rightTrefoil.knotType := fun h =>
  Knot.GammaEquivalenceSanity.not_isGammaEquivalent_leftTrefoil_rightTrefoil (by omega)
    (isCommutatorMove_knotType_iff.1 (ofType_eq_ofType_iff.1 h))

/-- **The group of the classes.** The connected sum of knots makes the set of classes of depth `k`
an abelian group. -/
theorem exists_commGroup (k : ℕ) :
    ∃ G : CommGroup (CommutatorClass k), ∀ K₁ K₂ K : KnotType, KnotType.IsConnectedSum K₁ K₂ K →
      G.mul (CommutatorClass.ofType k K₁) (CommutatorClass.ofType k K₂) =
        CommutatorClass.ofType k K := by
  obtain ⟨G, hG⟩ := Knot.GammaEquivalenceSanity.exists_commGroup_quot_isGammaEquivalent k.succ_pos
  let f : Quot (Knot.IsGammaEquivalent (k + 1)) → CommutatorClass k :=
    Quot.lift (fun L => CommutatorClass.ofType k L.knotType) fun L L' h =>
      Quot.sound (isCommutatorMove_knotType_iff.2 h)
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨L⟩ ⟨L'⟩ h
      exact Quot.sound (isCommutatorMove_knotType_iff.1 (ofType_eq_ofType_iff.1 h))
    · intro x
      obtain ⟨K, rfl⟩ := ofType_surjective k x
      obtain ⟨L, rfl⟩ := Knot.Link.knotType_surjective K
      exact ⟨Quot.mk _ L, rfl⟩
  let e := (Equiv.ofBijective f hf).symm
  refine ⟨e.commGroup, fun K₁ K₂ K h => ?_⟩
  obtain ⟨L₁, rfl⟩ := Knot.Link.knotType_surjective K₁
  obtain ⟨L₂, rfl⟩ := Knot.Link.knotType_surjective K₂
  obtain ⟨L, hL, h'⟩ := hG L₁ L₂
  have e₁ : ∀ L : Curve, e (CommutatorClass.ofType k L.knotType) = Quot.mk _ L := fun L =>
    (Equiv.ofBijective f hf).symm_apply_apply (Quot.mk _ L)
  obtain rfl : L.knotType = K := KnotType.IsConnectedSum.unique
    (KnotType.isConnectedSum_knotType_iff.2 hL) h
  exact e.injective ((e.apply_symm_apply _).trans
    ((congrArg₂ Mul.mul (e₁ L₁) (e₁ L₂)).trans (h'.trans (e₁ L).symm)))

end Published2.Braid.CommutatorMoveSanity
