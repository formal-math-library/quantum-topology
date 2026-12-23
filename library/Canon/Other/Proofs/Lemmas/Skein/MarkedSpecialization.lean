import Canon.Other.Proofs.Lemmas.Skein.MarkedDiagram
import Canon.Other.Proofs.Skein.Marked.ClassicalAlgebra
import Canon.Other.Proofs.Skein.Marked.MullerAlgebra

/-!
# Forgetting crossing data

A homotopy of links is an isotopy of the underlying diagrams. Hence, over a ring in which `v`
becomes one, forgetting the crossing data maps the Muller algebra to the classical skein algebra.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- Renumbering the curves of a diagram gives a transverse multicurve. -/
lemma CurveDiagram.isTransverse_reindex (D : CurveDiagram S) {n : ℕ}
    (e : Fin n ≃ Fin D.numCurves) {isArc : Fin n → Bool} (h : ∀ i, D.isArc (e i) = isArc i) :
    IsTransverseMulticurve S isArc fun i => D.curve (e i) := by
  obtain rfl : (fun i => D.isArc (e i)) = isArc := funext h
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := D.isTransverse
  refine ⟨fun i => h₁ (e i), fun i => h₂ (e i), fun i => h₃ (e i), fun i => h₄ (e i),
    fun i => h₅ (e i), fun i j s hs t ht hst hne => h₆ (e i) (e j) s hs t ht hst ?_,
    fun i j k r hr s hs t ht hrs hst => ?_,
    fun i j hi hj a b hab hne => h₈ (e i) (e j) hi hj a b hab ?_⟩
  · exact fun h' => hne ⟨e.injective h'.1, h'.2⟩
  · simpa [e.injective.eq_iff] using h₇ (e i) (e j) (e k) r hr s hs t ht hrs hst
  · exact fun h' => hne ⟨e.injective h'.1, h'.2⟩

/-- Homotopic links have isotopic diagrams. -/
lemma Link.IsHomotopic.isIsotopic {L L' : Link S} (h : L.IsHomotopic L') :
    L.toCurveDiagram.IsIsotopic L'.toCurveDiagram := by
  induction h with
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  | rel L L' hs =>
    obtain ⟨Φ, e, hA, hC, -, -, h0, -, h1, -⟩ := hs
    refine .rel _ _ ⟨fun i s => (Φ s).curve (e s i),
      ⟨hC, fun s => (Φ s).toCurveDiagram.isTransverse_reindex (e s) (hA s), h0⟩, ?_⟩
    refine Eq.trans ?_ h1
    rw [CurveDiagram.image]
    refine Eq.trans (iUnion_congr fun i => ?_) ((e 1).surjective.iUnion_comp _)
    show _ = (Φ 1).component (e 1 i)
    rw [CurveDiagram.component, hA 1 i]

namespace ClassicalSkeinAlgebra

open MvPolynomial

/-- Each relation holds in the classical skein algebra. -/
lemma mk_relation {p : MvPolynomial (CurveDiagram S) ℤ} (h : p ∈ classicalSkeinRelations S) :
    Ideal.Quotient.mk (Ideal.span (classicalSkeinRelations S)) p = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span h)

end ClassicalSkeinAlgebra

namespace MullerAlgebra

open MvPolynomial in
/-- If `χ` sends `v` to one, forgetting the crossing data extends `χ` to the Muller algebra. -/
theorem exists_forget (S : MarkedSurface) {R : Type*} [CommRing R] (v : Rˣ) (χ : R →+* ℤ)
    (hv : χ v = 1) :
    ∃ ψ : MullerAlgebra S R v →+* ClassicalSkeinAlgebra S,
      (∀ r, ψ (algebraMap R _ r) = (χ r : ℤ)) ∧
        ∀ L, ψ (mk R v L) = ClassicalSkeinAlgebra.mk L.toCurveDiagram := by
  let _ : Algebra R (ClassicalSkeinAlgebra S) := ((Int.castRingHom _).comp χ).toAlgebra
  have halg : ∀ r, algebraMap R (ClassicalSkeinAlgebra S) r = (χ r : ℤ) := fun _ => rfl
  have hz : ∀ n : ℤ, algebraMap R (ClassicalSkeinAlgebra S) ((v ^ n : Rˣ) : R) = 1 := by
    intro n
    have h1 : Units.map (χ : R →* ℤ) v = 1 := Units.ext hv
    have h2 := congrArg (fun u : ℤˣ => (u : ℤ)) (map_zpow (Units.map (χ : R →* ℤ)) v n)
    simp only [h1, one_zpow, Units.val_one, Units.coe_map, MonoidHom.coe_coe] at h2
    rw [halg, h2, Int.cast_one]
  let g : FreeAlgebra R (Link S) →ₐ[R] ClassicalSkeinAlgebra S :=
    FreeAlgebra.lift R fun L => ClassicalSkeinAlgebra.mk L.toCurveDiagram
  have hg : ∀ L, g (FreeAlgebra.ι R L) = Ideal.Quotient.mk _ (X L.toCurveDiagram) :=
    fun L => FreeAlgebra.lift_ι_apply _ L
  have hq : ∀ {D D' : CurveDiagram S}, D.IsIsotopic D' →
      Ideal.Quotient.mk (Ideal.span (classicalSkeinRelations S)) (X D) =
        Ideal.Quotient.mk _ (X D') := fun h => by
    have h' := ClassicalSkeinAlgebra.mk_relation (.inl ⟨_, _, h, rfl⟩)
    rwa [map_sub, sub_eq_zero] at h'
  have hr : ∀ a b, mullerRelation S R v a b → g a = g b := by
    rintro a b (⟨L, L', h, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨X', Y, L, h, rfl, rfl⟩ |
      ⟨L, L', h, rfl, rfl⟩ | ⟨L, LA, LB, ⟨φ, h, -⟩, rfl, rfl⟩ | ⟨L, L', h, rfl, rfl⟩ |
      ⟨L, h, rfl, rfl⟩)
    · rw [hg, hg]
      exact hq h.isIsotopic
    · rw [hg, map_one]
      have h' := ClassicalSkeinAlgebra.mk_relation (S := S) (.inr (.inl rfl))
      rwa [map_sub, map_one, sub_eq_zero] at h'
    · rw [map_mul, hg, hg, hg, ← map_mul, ← sub_eq_zero, ← map_sub]
      exact ClassicalSkeinAlgebra.mk_relation (.inr (.inr (.inl ⟨_, _, _, h.1, rfl⟩)))
    · rw [map_smul, hg, hg, Algebra.smul_def, hz, one_mul]
      exact hq (.of_image_eq h.1)
    · rw [map_add, map_smul, map_smul, hg, hg, hg]
      simp only [Algebra.smul_def, hz, one_mul]
      rw [← map_add, ← sub_eq_zero, ← map_sub, ← sub_sub]
      exact ClassicalSkeinAlgebra.mk_relation
        (.inr (.inr (.inr (.inl ⟨φ, _, _, _, h, rfl⟩))))
    · rw [map_smul, hg, hg, Algebra.smul_def, map_sub, map_neg, hz, hz]
      have h' := ClassicalSkeinAlgebra.mk_relation
        (.inr (.inr (.inr (.inr (.inl ⟨_, _, h.1, rfl⟩)))))
      rw [map_add, map_mul, map_ofNat] at h'
      linear_combination h'
    · rw [hg, map_zero]
      exact ClassicalSkeinAlgebra.mk_relation
        (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, h, rfl⟩))))))
  refine ⟨(RingQuot.liftAlgHom R ⟨g, fun a b h => hr a b h⟩).toRingHom, fun r => ?_, fun L => ?_⟩
  · exact (AlgHom.commutes (RingQuot.liftAlgHom R ⟨g, fun a b h => hr a b h⟩) r).trans (halg r)
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (hg L)

end MullerAlgebra

end Canon.MarkedSurface
