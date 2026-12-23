import Canon.Other.Proofs.Lemmas.Algebra.MaslovPart
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ClopenPart
import Canon.Other.Proofs.TQFT.CornerBordism.SignatureBordism

/-!
# Interior classes over unions of components

The part of an interior class over a union of components is an interior class, and the interior
form is self-adjoint for taking parts. The supported classes are the parts.
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon

namespace Bordism

variable {X Y : ClosedOrientedManifold 1} (W : Bordism X Y)

/-- The part of an interior class over a union of components. -/
def interiorPart {s : Set W.carrier} (hs : IsClopen s) :
    W.interiorCohomology →ₗ[ℝ] W.interiorCohomology :=
  ((clopenPart hs).comp W.interiorCohomology.subtype).codRestrict _ fun u ↦ by
    show RealFirstCohomology.map W.boundaryInclusion (clopenPart hs u.1) = 0
    rw [map_clopenPart, show RealFirstCohomology.map W.boundaryInclusion u.1 = 0 from u.2,
      map_zero]

variable {W} {s t : Set W.carrier}

@[simp] theorem coe_interiorPart (hs : IsClopen s) (u : W.interiorCohomology) :
    (W.interiorPart hs u : RealFirstCohomology W.carrier) =
      clopenPart hs (u : RealFirstCohomology W.carrier) :=
  rfl

theorem interiorPart_interiorPart (hs : IsClopen s) (ht : IsClopen t) (u : W.interiorCohomology) :
    W.interiorPart hs (W.interiorPart ht u) = W.interiorPart (hs.inter ht) u :=
  Subtype.ext (clopenPart_clopenPart hs ht u.1)

theorem interiorPart_congr (hs : IsClopen s) (ht : IsClopen t) (e : s = t) :
    W.interiorPart hs = W.interiorPart ht := by
  subst e
  rfl

/-- The interior form is self-adjoint for taking parts, which are idempotent. -/
theorem isPart_interiorPart (hs : IsClopen s) :
    IsPart (V := W.interiorCohomology) W.interiorCupForm (W.interiorPart hs) := by
  classical
  refine ⟨fun u ↦ ?_, fun u v ↦ ?_⟩
  · rw [interiorPart_interiorPart, interiorPart_congr (hs.inter hs) hs (inter_self s)]
  let cut : (SingularSimplex W.carrier 1 → ℝ) → SingularSimplex W.carrier 1 → ℝ := fun a σ ↦
    if σ (simplexVertex (Fin.last 1)) ∈ s then a σ else 0
  have hrep : ∀ {u : W.interiorCohomology} {a : SingularSimplex W.carrier 1 → ℝ},
      (u : RealFirstCohomology W.carrier).IsRepresentedBy a →
        (W.interiorPart hs u : RealFirstCohomology W.carrier).IsRepresentedBy (cut a) :=
    fun {u a} ha z ↦ by
      rw [coe_interiorPart, clopenPart_cycleClass, ← ha (cyclePart hs z)]
      exact (evalChain_chainPart s a z.1).symm
  have hnull : ∀ {a}, W.IsCollarNull a → W.IsCollarNull (cut a) := fun {a} na σ hσ ↦ by
    simp [cut, na σ hσ]
  have hu := W.isRepresentedBy_interiorCochain u
  have hv := W.isRepresentedBy_interiorCochain v
  have nu := W.isCollarNull_interiorCochain u
  rw [W.interiorCupForm_eq_evalChain W.isClassAway_awayChain (hrep hu) hv (hnull nu),
    W.interiorCupForm_eq_evalChain W.isClassAway_awayChain hu (hrep hv) nu]
  congr 2
  funext σ
  have h : σ.face 2 (simplexVertex (Fin.last 1)) ∈ s ↔
      σ.face 0 (simplexVertex (Fin.last 1)) ∈ s := by
    rcases range_subset_or_of_isClopen hs σ with h | h
    · exact iff_of_true (h ⟨_, rfl⟩) (h ⟨_, rfl⟩)
    · exact iff_of_false (h ⟨_, rfl⟩) (h ⟨_, rfl⟩)
  simp only [realCupCochain, cut]
  by_cases h0 : σ.face 0 (simplexVertex (Fin.last 1)) ∈ s
  · rw [if_pos h0, if_pos (h.2 h0)]
  · rw [if_neg h0, if_neg (h.not.2 h0), zero_mul, mul_zero]

/-- The classes supported on a union of components are the parts over it. -/
theorem supportedClasses_eq_range (hs : IsClopen s) :
    W.supportedClasses s = LinearMap.range (W.interiorPart hs) := by
  ext u
  rw [mem_supportedClasses, (isPart_interiorPart hs).mem_range]
  refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ ?_⟩
  · have e := clopenPart_add_clopenPart_compl hs (u : RealFirstCohomology W.carrier)
    rwa [clopenPart_eq_zero hs.compl h, add_zero] at e
  · rw [← h]
    exact map_compl_clopenPart hs _

/-- The rest of a part is the part over the other components. -/
theorem partRest_interiorPart (hs : IsClopen s) :
    partRest (V := W.interiorCohomology) (W.interiorPart hs) = W.interiorPart hs.compl :=
  LinearMap.ext fun u ↦ Subtype.ext <| by
    have e := clopenPart_add_clopenPart_compl hs (u : RealFirstCohomology W.carrier)
    rw [partRest_apply, Submodule.coe_sub, coe_interiorPart, coe_interiorPart]
    exact sub_eq_iff_eq_add'.2 e.symm

theorem supportedClasses_mono (hs : IsClopen s) (ht : IsClopen t) (h : s ⊆ t) :
    W.supportedClasses s ≤ W.supportedClasses t := by
  rw [supportedClasses_eq_range hs, supportedClasses_eq_range ht]
  intro u hu
  rw [(isPart_interiorPart hs).mem_range] at hu
  rw [(isPart_interiorPart ht).mem_range, ← hu, interiorPart_interiorPart,
    interiorPart_congr (ht.inter hs) hs (inter_eq_right.2 h)]

theorem interiorPart_mem_supportedClasses (hs : IsClopen s) {t : Set W.carrier}
    (ht : IsClopen t) {u : W.interiorCohomology} (hu : u ∈ W.supportedClasses t) :
    W.interiorPart hs u ∈ W.supportedClasses t := by
  rw [supportedClasses_eq_range ht, (isPart_interiorPart ht).mem_range] at hu ⊢
  rw [interiorPart_interiorPart, interiorPart_congr (ht.inter hs) (hs.inter ht) (inter_comm t s),
    ← interiorPart_interiorPart hs ht, hu]

/-- The index on a disjoint union of two unions of components is the sum of the two indices. -/
theorem maslovIndex_supportedClasses_union [FiniteDimensional ℝ W.interiorCohomology]
    {A B C : Submodule ℝ W.interiorCohomology} (hs : IsClopen s) (ht : IsClopen t)
    (hd : Disjoint s t) (hA : ∀ u ∈ A, W.interiorPart hs u ∈ A)
    (hB : ∀ u ∈ B, W.interiorPart hs u ∈ B) (hC : ∀ u ∈ C, W.interiorPart hs u ∈ C) :
    maslovIndex (V := W.interiorCohomology) W.interiorCupForm (A ⊓ W.supportedClasses (s ∪ t))
        (B ⊓ W.supportedClasses (s ∪ t)) (C ⊓ W.supportedClasses (s ∪ t)) =
      maslovIndex (V := W.interiorCohomology) W.interiorCupForm (A ⊓ W.supportedClasses s)
          (B ⊓ W.supportedClasses s) (C ⊓ W.supportedClasses s) +
        maslovIndex (V := W.interiorCohomology) W.interiorCupForm (A ⊓ W.supportedClasses t)
          (B ⊓ W.supportedClasses t) (C ⊓ W.supportedClasses t) := by
  have hst := hs.union ht
  have inv : ∀ {L : Submodule ℝ W.interiorCohomology},
      (∀ u ∈ L, W.interiorPart hs u ∈ L) →
      ∀ u ∈ L ⊓ W.supportedClasses (s ∪ t), W.interiorPart hs u ∈ L ⊓ W.supportedClasses (s ∪ t) :=
    fun {L} hL u hu ↦ ⟨hL u hu.1, interiorPart_mem_supportedClasses hs hst hu.2⟩
  have e₁ : ∀ L : Submodule ℝ W.interiorCohomology,
      L ⊓ W.supportedClasses (s ∪ t) ⊓ LinearMap.range (W.interiorPart hs) =
        L ⊓ W.supportedClasses s := fun L ↦ by
    rw [← supportedClasses_eq_range hs, inf_assoc,
      inf_eq_right.2 (supportedClasses_mono hs hst subset_union_left)]
  have e₂ : ∀ L : Submodule ℝ W.interiorCohomology,
      L ⊓ W.supportedClasses (s ∪ t) ⊓ LinearMap.range
          (partRest (V := W.interiorCohomology) (W.interiorPart hs)) =
        L ⊓ W.supportedClasses t := fun L ↦ by
    rw [partRest_interiorPart hs, ← supportedClasses_eq_range hs.compl, inf_assoc]
    congr 1
    refine le_antisymm (fun u hu ↦ ?_) (le_inf (supportedClasses_mono ht hst subset_union_right)
      (supportedClasses_mono ht hs.compl hd.symm.subset_compl_right))
    rw [Submodule.mem_inf, supportedClasses_eq_range hst, supportedClasses_eq_range hs.compl,
      (isPart_interiorPart hst).mem_range, (isPart_interiorPart hs.compl).mem_range] at hu
    rw [supportedClasses_eq_range ht, (isPart_interiorPart ht).mem_range]
    have e : (s ∪ t) ∩ sᶜ = t := by
      rw [union_inter_distrib_right, inter_compl_self, empty_union,
        inter_eq_left.2 hd.symm.subset_compl_right]
    rw [← interiorPart_congr (hst.inter hs.compl) ht e, ← interiorPart_interiorPart hst
        hs.compl, hu.2,
      hu.1]
  rw [(isPart_interiorPart hs).maslovIndex_eq_add (inv hA) (inv hB) (inv hC), e₁, e₁, e₁, e₂, e₂,
    e₂]

end Bordism

namespace SignatureBordism

variable {X Y : ClosedOrientedManifold 1} (A : SignatureBordism X Y)

/-- The Lagrangian contains the parts of its elements. -/
theorem interiorPart_mem {s : Set A.bordism.carrier} (hs : IsClopen s) :
    ∀ u ∈ A.lagrangian, A.bordism.interiorPart hs u ∈ A.lagrangian := fun u hu ↦ by
  obtain ⟨a, ⟨ha, ha'⟩, b, ⟨-, hb'⟩, rfl⟩ := Submodule.mem_sup.1 (A.le_split s hs hu)
  have hP := Bordism.isPart_interiorPart (W := A.bordism) hs
  rw [SetLike.mem_coe, Bordism.supportedClasses_eq_range hs, hP.mem_range] at ha'
  rw [SetLike.mem_coe, Bordism.supportedClasses_eq_range hs.compl,
    ← Bordism.partRest_interiorPart hs, hP.compl.mem_range, partRest_apply, sub_eq_self] at hb'
  rwa [map_add, ha', hb', add_zero]

end SignatureBordism

end Canon

end
