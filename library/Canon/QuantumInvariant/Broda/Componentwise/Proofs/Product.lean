import Canon.Lemmas.Manifold.SignatureComponents
import Canon.Lemmas.Topology.OpensConnectedClosed
import Canon.QuantumInvariant.Broda.Componentwise

/-!
# The product over the components is a power of the central charge

If on every component of a closed oriented 4-manifold the only generalized Broda invariant is
`y` to the power of the signature of the component, then the only invariant of the manifold is
`y` to the power of its signature, as the signature is additive over the components.

## Main results

* `Broda.isComponentwiseInvariant_iff_eq_zpow`.
-/

universe w v u

open CategoryTheory MonoidalCategory TopologicalSpace

namespace Broda

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} {x y : k}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold J 1 W]
  [T2Space W] [CompactSpace W] [BoundarylessManifold J W] [LocallyConnectedSpace W]
  {o : Manifold.Orientation J W}

/-- If the invariants of every component are the power of `y` by its signature, the
componentwise invariant of a closed oriented 4-manifold is the power of `y` by its signature. -/
theorem isComponentwiseInvariant_iff_eq_zpow (h4 : TensorCat.IsFourConformed k θ)
    (hx : x ^ 2 = TensorCat.hopfValue k θ) (hy : y ≠ 0) (hE : Module.finrank ℝ E = 4)
    (H₁ : ∀ U : Opens W, IsConnected (U : Set W) → IsClosed (U : Set W) →
      ∀ t : ℤ, Manifold.IsSignature 1 (o.restrictOpens U) t →
        ∀ z : k, IsInvariant k θ x U (o.restrictOpens U) z ↔ z = y ^ t)
    {s : ℤ} (hs : Manifold.IsSignature 1 o s) (z : k) :
    IsComponentwiseInvariant k θ x W o z ↔ z = y ^ s := by
  classical
  let S : Set (Opens W) := {U | IsConnected (U : Set W) ∧ IsClosed (U : Set W)}
  have hdisj : ∀ U ∈ S, ∀ V ∈ S, U ≠ V → Disjoint (U : Set W) (V : Set W) := by
    intro U hU V hV hne
    refine Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 fun ⟨p, hp⟩ => hne ?_)
    exact SetLike.coe_injective (Set.Subset.antisymm
      (hU.1.isPreconnected.subset_isClopen ⟨hV.2, V.isOpen⟩ ⟨p, hp⟩)
      (hV.1.isPreconnected.subset_isClopen ⟨hU.2, U.isOpen⟩ ⟨p, hp.2, hp.1⟩))
  have hcov : ∀ p : W, ∃ U ∈ S, p ∈ U := fun p => by
    obtain ⟨U, hp, hU⟩ := Opens.exists_isConnected_isClosed_mem p
    exact ⟨U, hU, hp⟩
  have hfin : S.Finite := by
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun U : S => (U.1 : Set W))
      (fun U => U.1.isOpen) fun p _ => by
        obtain ⟨U, hU, hp⟩ := hcov p
        exact Set.mem_iUnion.2 ⟨⟨U, hU⟩, hp⟩
    refine (F.finite_toSet.image Subtype.val).subset fun U hU => ?_
    obtain ⟨p, hp⟩ := hU.1.nonempty
    obtain ⟨V, hV, hpV⟩ := Set.mem_iUnion₂.1 (hF (Set.mem_univ p))
    refine ⟨V, hV, ?_⟩
    by_contra hne
    exact Set.disjoint_left.1 (hdisj _ V.2 _ hU hne) hpV hp
  have : ∀ U : S, CompactSpace U.1 := fun U => isCompact_iff_compactSpace.1 U.2.2.isCompact
  choose t ht using fun U : S =>
    (Manifold.existsUnique_isSignature (k := 1) (J := J) (W := U.1) hE (o.restrictOpens U.1)).exists
  have : Fintype S := hfin.fintype
  have hsum : s = ∑ U : S, t U :=
    hs.eq_sum_restrictOpens (fun U : S => U.1)
      (fun U V hne => hdisj _ U.2 _ V.2 (Subtype.coe_injective.ne hne))
      (fun p => by
        obtain ⟨U, hU, hp⟩ := hcov p
        exact ⟨⟨U, hU⟩, hp⟩) ht
  have hprod : y ^ s = ∏ U : S, y ^ t U := by
    rw [hsum]
    induction (Finset.univ : Finset S) using Finset.induction_on with
    | empty => simp
    | insert U F hU ih => rw [Finset.sum_insert hU, Finset.prod_insert hU, zpow_add₀ hy, ih]
  constructor
  · rintro ⟨-, -, F, v, hF, hv, rfl⟩
    rw [hprod, Finset.prod_subtype F hF]
    exact Finset.prod_congr rfl fun U _ =>
      (H₁ U.1 U.2.1 U.2.2 (t U) (ht U) _).1 (hv U.1 ((hF U.1).2 U.2))
  · rintro rfl
    refine ⟨h4, hx, hfin.toFinset, fun U => if h : U ∈ S then y ^ t ⟨U, h⟩ else 0,
      fun U => hfin.mem_toFinset, fun U hU => ?_, ?_⟩
    · have hU' : U ∈ S := hfin.mem_toFinset.1 hU
      exact (H₁ U hU'.1 hU'.2 _ (ht ⟨U, hU'⟩) _).2 (dif_pos hU')
    · rw [hprod, Finset.prod_subtype hfin.toFinset fun U => hfin.mem_toFinset]
      exact Finset.prod_congr rfl fun U _ => by rw [dif_pos U.2]

end Broda
