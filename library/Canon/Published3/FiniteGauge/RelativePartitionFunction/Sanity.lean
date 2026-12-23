import Canon.FiniteGauge.IsoClassMeasure
import Canon.FiniteGauge.RelativeBundle.Sanity
import Canon.Published3.FiniteGauge.RelativePartitionFunction

/-!
# Tests for the relative partition function

For an empty boundary it is the partition function, on a collar it is one, it depends only on the
class of the boundary value, and its integral over the boundary values is the partition function.
-/

namespace Published3.FiniteGauge.RelativePartitionFunctionSanity

open CategoryTheory _root_.FiniteGauge PrincipalBundleB

universe u v

variable {Γ : Type v} [Group Γ] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- With an empty boundary the value is the partition function. -/
theorem relativePartitionFunction_of_isEmpty [IsEmpty Y] (f : C(Y, X)) (Q : PrincipalBundleB Γ Y) :
    relativePartitionFunction f Q = partitionFunction Γ X := by
  obtain ⟨e, he⟩ := RelativeBundle.exists_isoClass_equiv_of_isEmpty (ι := f) (Q := Q)
  refine finsum_eq_of_bijective e e.bijective fun c => ?_
  obtain ⟨φ, -⟩ := RelativeBundle.exists_aut_mulEquiv_of_isEmpty c.out
  have h : e c = Quotient.mk _ c.out.left.of := by rw [← he, Quotient.out_eq]
  rw [h, Nat.card_congr φ.toEquiv]
  rfl

/-- The value depends only on the isomorphism class of the boundary value. -/
theorem relativePartitionFunction_eq_of_iso (f : C(Y, X)) {Q Q' : PrincipalBundleB Γ Y}
    (ψ : Q' ≅ Q) : relativePartitionFunction f Q' = relativePartitionFunction f Q := by
  obtain ⟨E, -, hE⟩ := RelativeBundle.exists_equivalence_of_iso (ι := f) ψ
  let r : Quotient (isIsomorphicSetoid (RelativeBundle f Q')) →
      Quotient (isIsomorphicSetoid (RelativeBundle f Q)) :=
    Quotient.map E.functor.obj fun a b h => h.map fun i => E.functor.mapIso i
  refine finsum_eq_of_bijective r ⟨fun c d h => ?_, fun d => ?_⟩ fun c => ?_
  · induction c using Quotient.inductionOn
    induction d using Quotient.inductionOn
    obtain ⟨i⟩ := Quotient.exact h
    exact Quotient.sound ⟨E.functor.preimageIso i⟩
  · induction d using Quotient.inductionOn with | h b =>
    exact ⟨Quotient.mk _ (E.inverse.obj b), Quotient.sound ⟨E.counitIso.app b⟩⟩
  · obtain ⟨i⟩ : IsIsomorphic (E.functor.obj c.out) (r c).out := Quotient.exact
      (show Quotient.mk _ (E.functor.obj c.out) = Quotient.mk _ (r c).out by
        rw [Quotient.out_eq]
        exact congrArg r (Quotient.out_eq c))
    obtain ⟨φ⟩ := hE c.out
    rw [Nat.card_congr (φ.toEquiv.trans i.conjAut.toEquiv)]

/-- If there is exactly one morphism between any two bundles with the boundary value, the value is
one. -/
theorem relativePartitionFunction_eq_one {f : C(Y, X)} {Q : PrincipalBundleB Γ Y}
    (h : Nonempty (RelativeBundle f Q))
    (h' : ∀ a b : RelativeBundle f Q, Nonempty (Unique (a ⟶ b))) :
    relativePartitionFunction f Q = 1 := by
  obtain ⟨a⟩ := h
  have hu : ∀ b c : RelativeBundle f Q, IsIsomorphic b c := fun b c => by
    obtain ⟨u⟩ := h' b c
    obtain ⟨v⟩ := h' c b
    obtain ⟨s⟩ := h' b b
    obtain ⟨t⟩ := h' c c
    exact ⟨⟨default, default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  let U : Unique (Quotient (isIsomorphicSetoid (RelativeBundle f Q))) :=
    { default := Quotient.mk _ a
      uniq := fun c => by
        induction c using Quotient.inductionOn with | h b => exact Quotient.sound (hu b a) }
  have : Subsingleton (Aut (default : Quotient (isIsomorphicSetoid (RelativeBundle f Q))).out) := by
    obtain ⟨u⟩ := h' (default : Quotient (isIsomorphicSetoid (RelativeBundle f Q))).out
      (default : Quotient (isIsomorphicSetoid (RelativeBundle f Q))).out
    exact ⟨fun α β => Iso.ext (Subsingleton.elim _ _)⟩
  rw [relativePartitionFunction, finsum_unique, Nat.card_unique, Nat.cast_one, one_div_one]

/-- When everything is boundary the value is one. -/
theorem relativePartitionFunction_id (Q : PrincipalBundleB Γ X) :
    relativePartitionFunction (ContinuousMap.id X) Q = 1 :=
  relativePartitionFunction_eq_one (RelativeBundle.nonempty_unique_hom_id Q).1
    (RelativeBundle.nonempty_unique_hom_id Q).2

/-- On an interval with one end point fixed the value is one: a bundle has no automorphisms that are
trivial at the end point. -/
theorem relativePartitionFunction_interval (Q : PrincipalBundleB Γ BordismB.point.carrier) :
    relativePartitionFunction BordismB.interval.outEnd Q = 1 :=
  relativePartitionFunction_eq_one (RelativeBundle.nonempty_interval Q)
    RelativeBundle.nonempty_unique_hom_interval

private theorem finsum_subtype_eq_sum {α : Type*} [Fintype α] {p q : α → Prop} [DecidablePred q]
    (h : ∀ a, q a ↔ p a) (g : α → ℚ) : ∑ᶠ c : {c // p c}, g c = ∑ c with q c, g c := by
  have := Fintype.ofFinite {c // p c}
  rw [finsum_eq_sum_of_fintype]
  exact (Finset.sum_subtype _ (fun c => (Finset.mem_filter_univ c).trans (h c)) g).symm

/-- The integral over the boundary values, for the measure that gives a bundle the inverse of the
order of its automorphism group, is the partition function. -/
theorem partitionFunction_eq_finsum [Finite Γ] [Finite (ConnectedComponents X)]
    [Finite (ConnectedComponents Y)]
    [Finite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)))]
    [Finite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y)))] (f : C(Y, X)) :
    partitionFunction Γ X = ∑ᶠ q : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y)),
      isoClassMeasure q * relativePartitionFunction f q.out := by
  classical
  have hR : ∀ Q : PrincipalBundleB Γ Y,
      Finite (Quotient (isIsomorphicSetoid (RelativeBundle f Q))) := fun Q =>
    have := finite_isoClass_costructuredArrow f Q
    CostructuredArrow.finite_isoClass_core (pullbackFunctor Γ f) Q
  have := Fintype.ofFinite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)))
  have := Fintype.ofFinite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y)))
  have := fun Q : PrincipalBundleB Γ Y =>
    Fintype.ofFinite (Quotient (isIsomorphicSetoid (RelativeBundle f Q)))
  have hY : ∀ q : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y)),
      isoClassMeasure q = (Nat.card (Aut q.out) : ℚ)⁻¹ := fun q => by
    conv_lhs => rw [← Quotient.out_eq q]
    exact one_div _
  have hX : partitionFunction Γ X = ∑ p : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)),
      (Nat.card (Aut p.out) : ℚ)⁻¹ := by
    rw [partitionFunction, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun p _ => ?_
    conv_lhs => rw [← Quotient.out_eq p]
    exact one_div _
  rw [hX, finsum_eq_sum_of_fintype]
  simp only [relativePartitionFunction, finsum_eq_sum_of_fintype, one_div, hY]
  let π (Q : PrincipalBundleB Γ Y) (c : Quotient (isIsomorphicSetoid (RelativeBundle f Q))) :=
    Quotient.mk (isIsomorphicSetoid (PrincipalBundleB Γ X)) c.out.left.of
  have h1 : ∀ q : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y)),
      ∑ c : Quotient (isIsomorphicSetoid (RelativeBundle f q.out)), (Nat.card (Aut c.out) : ℚ)⁻¹ =
        ∑ p, ∑ c with π q.out c = p, (Nat.card (Aut c.out) : ℚ)⁻¹ := fun q =>
    (Finset.sum_fiberwise _ _ _).symm
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp : ∀ P : PrincipalBundleB Γ X, Quotient.mk _ P = p ↔ Nonempty (P ≅ p.out) := fun P => by
    conv_lhs => rw [← Quotient.out_eq p]
    exact Quotient.eq
  obtain ⟨θ⟩ : IsIsomorphic (Quotient.mk (isIsomorphicSetoid (PrincipalBundleB Γ Y))
      (p.out.pullback f)).out (p.out.pullback f) := Quotient.mk_out (s := isIsomorphicSetoid _) _
  rw [Finset.sum_eq_single (Quotient.mk _ (p.out.pullback f))]
  · generalize (Quotient.mk (isIsomorphicSetoid (PrincipalBundleB Γ Y)) (p.out.pullback f)).out = Q
      at θ ⊢
    obtain ⟨a, ha⟩ : ∃ a : RelativeBundle f Q, a.left.of = p.out :=
      ⟨CostructuredArrow.mkCore (pullbackFunctor Γ f) θ.symm, rfl⟩
    have := finite_aut a.left.of
    have := finite_aut Q
    rw [← ha, RelativeBundle.inv_card_aut_eq_finsum_mul a, mul_comm, ← Finset.mul_sum]
    refine congrArg _ (finsum_subtype_eq_sum (fun c => ?_)
      fun c : Quotient (isIsomorphicSetoid (RelativeBundle f Q)) => (Nat.card (Aut c.out) : ℚ)⁻¹)
    rw [ha]
    exact hp _
  · intro q _ hq
    refine Finset.sum_eq_zero fun c hc => absurd ?_ hq
    obtain ⟨i⟩ := (hp _).1 (Finset.mem_filter.1 hc).2
    rw [← Quotient.out_eq q]
    exact Quotient.sound ⟨c.out.hom.iso.symm ≪≫ (pullbackFunctor Γ f).mapIso i⟩
  · exact fun h => absurd (Finset.mem_univ _) h

end Published3.FiniteGauge.RelativePartitionFunctionSanity
