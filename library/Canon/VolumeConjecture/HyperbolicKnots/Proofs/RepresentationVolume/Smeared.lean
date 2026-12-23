import Canon.Manifold3.GromovNorm.Proofs.Smearing.Domain
import Canon.Manifold3.GromovNorm.Proofs.Smearing.LowerBound
import Canon.Manifold3.GromovNorm.Proofs.Smearing.RegularVolume
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.RepresentationVolume.Balanced

/-!
# Balanced weights of small total

Smearing an almost regular simplex over a hyperbolic manifold of finite volume gives balanced
weights of straight tetrahedra that cover a point exactly once and whose total is almost the volume
of the manifold divided by that of the regular ideal simplex.

## Main results

* `KashaevVolumeConjecture.RepresentationVolume.exists_isBalanced`
-/

noncomputable section

open Finset Hyperbolic Hyperbolic.SiteCells MeasureTheory FurtherNotions.IdealDegree
  Manifold3.GromovThurston Manifold3.Straighten
open Canon.UpperHalfSpace3 (hyperbolicMeasure)
open Hyperbolic.UpperHalfSpace (toOther)

namespace KashaevVolumeConjecture.RepresentationVolume

variable {X : Type*} [TopologicalSpace X]

/-- **Balanced weights of small total**, which cover points of a compact set once. -/
theorem exists_isBalanced (S : CompleteStructure X) (hΓ : S.IsOriented) (hvol : S.volume ≠ ⊤)
    {K : Set X} (hK : IsCompact K) (hne : (interior K).Nonempty) {η : ℝ} (hη : 0 < η)
    (hη' : η < v3) :
    ∃ (T : Finset (Fin 4 → UpperHalfSpace)) (w : (Fin 4 → UpperHalfSpace) → ℝ),
      IsBalanced S K T w ∧ ∑ v ∈ T, |w v| ≤ S.volume.toReal / (v3 - η) ∧
        ∃ᶠ q in ae (volume : Measure UpperHalfSpace), S.proj q ∈ K ∧
          ∑ v ∈ T, w v * (signedCount S (ofPoint ∘ v) q : ℝ) = -1 := by
  classical
  obtain ⟨D, hD, hDv⟩ := exists_isSmearDomain S hΓ hvol
  obtain ⟨C, B, hC, hB, hBne, hBC, hdisj, hKC, hBK⟩ :=
    exists_compact_forall_proj_mem_iff S hK hne
  obtain ⟨x, hx⟩ := exists_lt_straightVolume (ε := η) hη
  obtain ⟨T, w, hnorm, hcancel, hdeg⟩ := exists_degree_one_tuples S.isUniformizingGroup hD hC
    hB.measurableSet hBC hdisj (x := x) (lt_trans (by linarith) hx)
  let e : (Fin 4 → Canon.UpperHalfSpace3) ≃ (Fin 4 → UpperHalfSpace) :=
    Equiv.arrowCongr (Equiv.refl _) toOther.toEquiv.symm
  refine ⟨T.map e.toEmbedding, fun v => w (e.symm v), fun i a ha => ?_, ?_, ?_⟩
  · let ψ : (Fin 3 → Canon.UpperHalfSpace3) →
        MulAction.orbitRel.Quotient S.Γ (Fin 3 → UpperHalfSpace) := fun u =>
      Quotient.mk'' fun l => toOther.symm (u l)
    have hψ : ∀ (u : Fin 3 → Canon.UpperHalfSpace3) (u' : Fin 3 → UpperHalfSpace),
        ψ u = Quotient.mk'' u' ↔ ∃ γ : S.Γ, γ • u' = fun l => toOther.symm (u l) :=
      fun u u' => Quotient.eq''.trans MulAction.orbitRel_apply
    have key := hcancel ψ (fun γ hγ u => ?_) (Quotient.mk'' a) (fun u hu => ?_) i
    · rw [filter_map, sum_map]
      refine Eq.trans (sum_congr (filter_congr fun v _ => ?_) fun v _ => ?_) key
      · exact (hψ _ _).symm
      · exact congrArg w (e.symm_apply_apply v)
    · obtain ⟨δ, hδ, rfl⟩ := Subgroup.mem_map.1 hγ
      refine (hψ _ _).2 ⟨⟨δ, hδ⟩, funext fun l => ?_⟩
      obtain ⟨q, hq⟩ := toOther.surjective (u l)
      show δ (toOther.symm (u l)) = toOther.symm (isometryGroupEquiv δ (u l))
      rw [← hq, isometryGroupEquiv_apply, toOther.symm_apply_apply, toOther.symm_apply_apply]
    · obtain ⟨γ, hγ⟩ := (hψ _ _).1 hu
      obtain ⟨t, ht⟩ := ha
      obtain ⟨δ, hδ, hδC⟩ := (hKC (straightPoint (fun l => toOther.symm (u l)) t)).1 (by
        rw [← hγ]
        refine Eq.subst (motive := (· ∈ K)) ?_ ht
        exact ((congrArg S.proj (straightPoint_isometryEquiv γ.1 a t)).trans
          (S.proj_apply_of_mem γ.2 _)).symm)
      exact ⟨t, δ, hδ, hδC⟩
  · rw [sum_map]
    simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    refine hnorm.trans ?_
    rw [hDv]
    exact div_le_div_of_nonneg_left ENNReal.toReal_nonneg (by linarith) hx.le
  · intro hno
    have hgen := ae_toOther_symm (hno.and (T.eventually_all.2 fun v _ => ae_coverCount_eq S (e v)))
    have hpos : hyperbolicMeasure.restrict B B ≠ 0 := by
      rw [Measure.restrict_apply_self]
      exact (Canon.UpperHalfSpace3.hyperbolicMeasure_pos_of_isOpen hB hBne).ne'
    obtain ⟨y, hyB, hy, hy', hcount⟩ := ((frequently_ae_mem_iff.2 hpos).and_eventually
      (hdeg.and (ae_restrict_of_ae hgen))).exists
    refine hy' ⟨interior_subset (hBK y hyB), ?_⟩
    rw [sum_map, ← hy, ← sum_neg_distrib]
    refine sum_congr rfl fun v hv => ?_
    have h1 : coverCount (otherGroup S.Γ) v y =
        -(signedCount S (ofPoint ∘ e v) (toOther.symm y) : ℝ) := by
      refine Eq.trans ?_ (hcount v hv)
      rw [toOther.apply_symm_apply]
      exact congrArg (coverCount (otherGroup S.Γ) · y)
        (funext fun l => (toOther.apply_symm_apply (v l)).symm)
    rw [h1, mul_neg, neg_neg]
    exact congrArg (w · * _) (e.symm_apply_apply v)

end KashaevVolumeConjecture.RepresentationVolume
