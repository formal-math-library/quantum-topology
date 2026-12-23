/-
The annular grading filters the Khovanov complex, standard form: proof.
-/
import Canon.StandardForms.AnnularFiltration.Statements
import Canon.Lemmas.StandardForms.AnnularFiltration.Directions
import Canon.Lemmas.StandardForms.AnnularFiltration.Graded
import Canon.Lemmas.StandardForms.AnnularFiltration.Signed

/-!
# The annular filtration and its associated graded complex: proof

The differential of any signs does not raise the annular grading, so its part that keeps the
grading is the map induced on the successive quotients of the filtration.  The signs with which
the arc meets one directed circle alternate and end with the sign fixed by the label.
-/

namespace StandardForms.AnnularFiltration

open Diagram KhovanovB Cancellation

variable {A : AnnularPD} {o : A.toPD.Orientation}

/-- The chains of one tridegree are those supported there. -/
theorem mem_annularPiece_iff {i q k : ℤ} {f : EnhancedState A.toPD → ℤ} :
    f ∈ annularPiece ℤ A o i q k ↔
      ∀ x, f x ≠ 0 → x.homologicalDegree o = i ∧ x.quantumDegree o = q ∧ kDegree A x = k :=
  mem_span_basisFun_iff

/-- The parts of one tridegree decompose the chains. -/
theorem isInternal_annularPiece (A : AnnularPD) (o : A.toPD.Orientation) :
    DirectSum.IsInternal fun t : ℤ × ℤ × ℤ => annularPiece ℤ A o t.1 t.2.1 t.2.2 := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ (eq_top_iff.2 ?_)
  · refine iSupIndep_def.2 fun t => Submodule.disjoint_def.2 fun f hf hf' => funext fun x => ?_
    have hsup : (⨆ (s : ℤ × ℤ × ℤ) (_ : s ≠ t), annularPiece ℤ A o s.1 s.2.1 s.2.2) ≤
        Submodule.span ℤ (Pi.basisFun ℤ (EnhancedState A.toPD) ''
          {x | orientedTriDegree A o x ≠ t}) := by
      refine iSup₂_le fun s hs => Submodule.span_mono (Set.image_mono fun y hy h => hs ?_)
      rw [← h]
      obtain ⟨h1, h2, h3⟩ := hy
      simp only [orientedTriDegree, h1, h2, h3]
    by_contra hx
    obtain ⟨h1, h2, h3⟩ := mem_annularPiece_iff.1 hf x hx
    exact (mem_span_basisFun_iff.1 (hsup hf') x hx) (by simp [orientedTriDegree, h1, h2, h3])
  · intro f _
    rw [← (Pi.basisFun ℤ _).sum_repr f]
    exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _
      (Submodule.mem_iSup_of_mem (orientedTriDegree A o y)
        (Submodule.subset_span ⟨y, ⟨rfl, rfl, rfl⟩, rfl⟩))

/-- A chain supported in homological degree `i`, quantum degree `q` and the annular degrees with
the property `P` is a sum of chains of these tridegrees. -/
theorem mem_iSup_annularPiece {i q : ℤ} {P : ℤ → Prop} {f : EnhancedState A.toPD → ℤ}
    (hf : ∀ x, f x ≠ 0 → x.homologicalDegree o = i ∧ x.quantumDegree o = q ∧ P (kDegree A x)) :
    f ∈ ⨆ k, ⨆ (_ : P k), annularPiece ℤ A o i q k := by
  rw [← (Pi.basisFun ℤ _).sum_repr f]
  refine Submodule.sum_mem _ fun y _ => ?_
  rw [Pi.basisFun_repr]
  by_cases hy : f y = 0
  · rw [hy, zero_smul]
    exact zero_mem _
  · obtain ⟨h1, h2, h3⟩ := hf y hy
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (kDegree A y)
      (Submodule.mem_iSup_of_mem h3 (Submodule.subset_span ⟨y, ⟨h1, h2, rfl⟩, rfl⟩)))

/-- The grading-preserving part of the differential is its main part. -/
theorem signedAnnularDifferential_eq_mainPart (σ : A.toPD.State → A.toPD.Crossing → ℤ) :
    signedAnnularDifferential ℤ A σ = mainPart (kDegree A) (signedDifferential ℤ A.toPD σ) := by
  refine LinearMap.pi_ext' fun x => LinearMap.ext_ring (funext fun y => ?_)
  have hs : SupportedIn (kDegree A) (kDegree A x) (Pi.single x (1 : ℤ)) := fun z hz => by
    rcases eq_or_ne z x with rfl | hzx
    · rfl
    · exact absurd (Pi.single_eq_of_ne hzx _) hz
  simp only [LinearMap.comp_apply, LinearMap.coe_single]
  rw [mainPart_of_supportedIn hs, restrictTo_apply, signedAnnularDifferential,
    Matrix.vecMulLinear_apply, Matrix.single_vecMul, one_smul]
  rfl

/-- **The annular grading filters the Khovanov complex, standard form.**

Route: Roberts's lemma that the differential does not increase `k`, which the source cites, is
`KhovanovB.kDegree_le_of_cubeIncidence_ne_zero` through
`StandardForms.AnnularFiltration.signedDifferential_mem`; that `∂₀` is the differential of the
associated graded complex and squares to zero, which the source asserts, is
`StandardForms.AnnularFiltration.gradedEquiv_mainPart` and `mainPart_comp_self`.  The source
defines `k` as an intersection number up to a shift; that the shift is zero is
`StandardForms.AnnularFiltration.intersectionNumber_eq_kDegree`, proved from the two sides of a
circle (`sum_meeting_signs`). -/
theorem signedAnnularDifferential_associatedGraded_proved (A : AnnularPD) (o : A.toPD.Orientation)
    (σ : (Fin A.toPD.numCrossings → Bool) → Fin A.toPD.numCrossings → ℤ)
    (hσ : IsSignAssignment A.toPD σ) :
    let d := signedDifferential ℤ A.toPD σ
    let d₀ := signedAnnularDifferential ℤ A σ
    let C := annularPiece ℤ A o
    let F := annularFiltration ℤ A
    DirectSum.IsInternal (fun t : ℤ × ℤ × ℤ => C t.1 t.2.1 t.2.2) ∧
      d ∘ₗ d = 0 ∧ d₀ ∘ₗ d₀ = 0 ∧
      (∀ i q k, ∀ f ∈ C i q k,
        d f ∈ (⨆ k' ≤ k, C (i + 1) q k') ∧
          d₀ f ∈ C (i + 1) q k ∧
          d f - d₀ f ∈ ⨆ k' < k, C (i + 1) q k') ∧
      (∀ m, ∀ f ∈ F m, d f - d₀ f ∈ F (m - 1)) ∧
      (∃ hd : ∀ m, ∀ f ∈ F m, d f ∈ F m,
        ∃ e : (EnhancedState A.toPD → ℤ) ≃ₗ[ℤ] associatedGraded ℤ A,
          (∀ i q m, ∀ f ∈ C i q m, ∃ hf : f ∈ F m,
            e f = DirectSum.of (fun m => ↥(F m) ⧸ (F (m - 1)).submoduleOf (F m)) m
              (Submodule.Quotient.mk ⟨f, hf⟩)) ∧
          ∀ f, e (d₀ f) = associatedGradedMap ℤ A d hd (e f)) ∧
      ∀ x : EnhancedState A.toPD,
        (∃ r : (Fin A.toPD.numCrossings × ZMod 4) ⊕ (Fin A.toPD.loops × Bool) → Bool,
          IsLabelOrientation A x r) ∧
        ∀ r : (Fin A.toPD.numCrossings × ZMod 4) ⊕ (Fin A.toPD.loops × Bool) → Bool,
          IsLabelOrientation A x r → intersectionNumber A r = kDegree A x := by
  intro d d₀ C F
  have hF : ∀ p f, f ∈ F p ↔ ∀ x, f x ≠ 0 → kDegree A x ≤ p :=
    fun p f => mem_annularFiltration_iff A
  have hd : ∀ p, ∀ f ∈ F p, d f ∈ F p := fun p f hf => signedDifferential_mem ℤ A σ p f hf
  have hd₀ : d₀ = mainPart (kDegree A) d := signedAnnularDifferential_eq_mainPart σ
  have hdd : d ∘ₗ d = 0 := signedDifferential_comp_self ℤ A.toPD σ hσ
  refine ⟨isInternal_annularPiece A o, hdd, ?_, fun i q k f hf => ?_, fun m f hf => ?_,
    ⟨hd, gradedEquiv hF, fun i q m f hf => ?_, fun f => ?_⟩, fun x => ?_⟩
  · rw [hd₀]
    exact mainPart_comp_self hF hd hdd
  · have hf' := mem_annularPiece_iff.1 hf
    have hsupp : SupportedIn (kDegree A) k f := fun x hx => (hf' x hx).2.2
    have hiq : ∀ y, d f y ≠ 0 → y.homologicalDegree o = i + 1 ∧ y.quantumDegree o = q :=
      signedDifferential_degrees ℤ A.toPD o σ fun x hx => ⟨(hf' x hx).1, (hf' x hx).2.1⟩
    have hle := (hF k (d f)).1 (hd k f (mem_of_supportedIn hF hsupp))
    have h0 : ∀ y, d₀ f y = if kDegree A y = k then d f y else 0 := fun y => by
      rw [hd₀, mainPart_of_supportedIn hsupp, restrictTo_apply]
    refine ⟨mem_iSup_annularPiece fun y hy => ⟨(hiq y hy).1, (hiq y hy).2, hle y hy⟩,
      mem_annularPiece_iff.2 fun y hy => ?_, mem_iSup_annularPiece fun y hy => ?_⟩
    · rw [h0] at hy
      split_ifs at hy with hk
      · exact ⟨(hiq y hy).1, (hiq y hy).2, hk⟩
      · exact absurd rfl hy
    · rw [Pi.sub_apply, h0] at hy
      split_ifs at hy with hk
      · exact absurd (sub_self _) hy
      · rw [sub_zero] at hy
        exact ⟨(hiq y hy).1, (hiq y hy).2, lt_of_le_of_ne (hle y hy) hk⟩
  · rw [hd₀]
    exact sub_mainPart_mem hF hd hf
  · have hsupp : SupportedIn (kDegree A) m f := fun x hx => (mem_annularPiece_iff.1 hf x hx).2.2
    exact ⟨mem_of_supportedIn hF hsupp, gradedEquiv_of_supportedIn hF hsupp⟩
  · refine DFinsupp.ext fun m => ?_
    rw [hd₀, gradedEquiv_mainPart hF hd, associatedGradedMap, DirectSum.lmap_apply]
    rfl
  · exact ⟨exists_isLabelOrientation x, fun r hr => intersectionNumber_eq_kDegree hr⟩

end StandardForms.AnnularFiltration
