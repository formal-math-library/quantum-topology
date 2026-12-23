/-
Tests for the extension of a surface group read in the punctured surface.
-/
import Canon.Surface.PuncturedExtension
import Canon.Geometry.Manifold.FlatConnection.SUnModuli.Sanity
import Canon.Lemmas.Surface.PunctureLoop
import Canon.Lemmas.Surface.PunctureMarking
import Canon.Lemmas.Surface.PuncturedFlatTorus

/-!
# Tests for `Surface.PuncturedExtension`

It is a central extension of the fundamental group: the loops that die in the surface become
central, and they become the powers of the loop round the puncture.  In every positive genus it is
the standard extension, over the isomorphism of the fundamental group with the surface group, and
the loop round the puncture has infinite order.  So it is neither that group nor abelian.
-/

namespace Surface.PuncturedExtension.Sanity

open FlatConnection PunctureMarking

variable {S : Type*} [TopologicalSpace S] {p : S} {q : ({p}ᶜ : Set S)}

/-- The loops that are null-homotopic in the surface become central. -/
theorem mk_mem_center {z : FundamentalGroup.Concat ({p}ᶜ : Set S) q}
    (hz : z ∈ punctureKernel p q) :
    (QuotientGroup.mk z : PuncturedExtension p q) ∈ Subgroup.center _ := by
  rw [Subgroup.mem_center_iff]
  intro x
  induction x using QuotientGroup.induction_on with
  | H y =>
    rw [← commutatorElement_eq_one_iff_mul_comm, commutatorElement_def, ← QuotientGroup.mk_inv,
      ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff, ← commutatorElement_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) hz

/-- The loops that die in the surface become the powers of the class of the circle bounding a
disc round the puncture. -/
theorem mk_mem_zpowers [T2Space S] [PathConnectedSpace ({p}ᶜ : Set S)]
    {D : EuclideanSpace ℝ (Fin 2) → S} (hD : Topology.IsOpenEmbedding D) (h0 : D 0 = p)
    (c : C(Circle, ({p}ᶜ : Set S))) (hc : ∀ z, (c z : S) = D (circlePlane z))
    (δ : Path (c 1) q) {z : FundamentalGroup.Concat ({p}ᶜ : Set S) q}
    (hz : z ∈ punctureKernel p q) :
    (QuotientGroup.mk z : PuncturedExtension p q) ∈
      Subgroup.zpowers (QuotientGroup.mk (loopClass c δ) : PuncturedExtension p q) := by
  have hK := punctureKernel_eq_normalClosure hD h0 c hc δ
  have hl : loopClass c δ ∈ punctureKernel p q := hK ▸ Subgroup.subset_normalClosure rfl
  set w : PuncturedExtension p q := QuotientGroup.mk (loopClass c δ) with hw
  have : (Subgroup.zpowers w).Normal := ⟨fun n hn x => by
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
    rw [Subgroup.mem_center_iff.1 (Subgroup.zpow_mem _ (mk_mem_center hl) i) x,
      mul_inv_cancel_right]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers w) i⟩
  rw [hK] at hz
  exact Subgroup.normalClosure_le_normal
    (N := (Subgroup.zpowers w).comap (QuotientGroup.mk' _))
    (Set.singleton_subset_iff.2 (Subgroup.mem_zpowers w)) hz

variable {g : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- In every positive genus it is the standard extension. -/
theorem exists_standard (hg : 0 < g) (hS : IsOfType S g 0 0) :
    ∃ (μ : PuncturedExtension p q ≃* SurfaceGroupExtension g) (m : _), LiesOver μ m :=
  exists_liesOver hg hS p q

/-- In every positive genus the class of the circle bounding a disc round the puncture has infinite
order, so the loops that die in the surface become an infinite cyclic group. -/
theorem orderOf_loopClass (hg : 0 < g) (hS : IsOfType S g 0 0) [T2Space S]
    [PathConnectedSpace ({p}ᶜ : Set S)]
    {D : EuclideanSpace ℝ (Fin 2) → S} (hD : Topology.IsOpenEmbedding D) (h0 : D 0 = p)
    (c : C(Circle, ({p}ᶜ : Set S))) (hc : ∀ z, (c z : S) = D (circlePlane z))
    (δ : Path (c 1) q) :
    orderOf (QuotientGroup.mk (loopClass c δ) : PuncturedExtension p q) = 0 := by
  obtain ⟨μ, m, h⟩ := exists_liesOver hg hS p q
  obtain ⟨x, hx⟩ := μ.surjective (SurfaceGroupExtension.centre g)
  induction x using QuotientGroup.induction_on with
  | H y =>
    have hy : y ∈ punctureKernel p q := mem_punctureKernel.2 <| m.injective <|
      (h y).symm.trans <| (congrArg _ hx).trans <|
        (FlatConnection.SUnModuli.Sanity.toSurfaceGroup_centre g).trans (map_one m).symm
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (mk_mem_zpowers hD h0 c hc δ hy)
    refine orderOf_eq_zero_iff.2 fun hfin => ?_
    refine orderOf_eq_zero_iff.1 (FlatConnection.SUnModuli.Sanity.orderOf_centre hg) ?_
    rw [← hx, ← hk]
    exact μ.toMonoidHom.isOfFinOrder hfin.zpow

/-- On the torus the commutator of the two loops is not trivial, so the extension is not abelian,
and so not the fundamental group of the torus. -/
theorem exists_not_commute :
    ∃ a b : PuncturedExtension PuncturedFlatTorus.puncture
      PuncturedFlatTorus.baseOff, a * b ≠ b * a := by
  obtain ⟨μ, -, -⟩ := exists_liesOver one_pos flatTorusClosedOriented.isOfType
    PuncturedFlatTorus.puncture PuncturedFlatTorus.baseOff
  by_contra hc
  push Not at hc
  have h : ∀ x y : SurfaceGroupExtension 1, x * y = y * x := fun x y => by
    have := congrArg μ (hc (μ.symm x) (μ.symm y))
    simpa using this
  apply FlatConnection.SUnModuli.Sanity.centre_one_ne_one
  rw [← freeToExtension_word 1]
  simp only [surfaceWord, List.finRange_succ, List.finRange_zero, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, freeToExtension,
    FreeGroup.lift_mk, List.prod_cons, List.prod_nil, mul_one, cond]
  rw [← mul_assoc, h (PresentedGroup.of (some (0, 0))) (PresentedGroup.of (some (0, 1)))]
  group

end Surface.PuncturedExtension.Sanity
