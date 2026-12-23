/-
The trichotomy for the closed torus.
-/
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Bridge.Proofs.Topology.TorusMeridianExtension
import Canon.Lemmas.Surface.PeripheralLoop
import Canon.Lemmas.Surface.TorusEigenFoliation
import Canon.Lemmas.Surface.TorusMappingClass
import Canon.Lemmas.Surface.TorusType
import Canon.Other.Proofs.Lemmas.Knot.TorusClass
import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath
import Canon.Surface.Basic.Witnesses.TorusNotSphere
import Canon.Surface.NielsenThurstonTypes.Proofs.SmallTypes.StageOrientation
import Canon.Surface.NielsenThurstonTypes
import Canon.Surface.PseudoAnosovClass
import Canon.Surface.Punctured

/-!
# The trichotomy for the torus

A homeomorphism of the torus is homotopic, hence isotopic, to the monomial map of an integer
matrix of determinant `± 1`.  With `d` the determinant and `t` the trace that map has finite order
when `d = 1` and `|t| < 2` or `d = -1` and `t = 0`, keeps a slope curve when `d = 1` and
`|t| = 2`, and stretches the foliations of its eigendirections otherwise.

## Main results

* `Surface.exists_monomialHomeo_isotopicThrough`: the linear model of a homeomorphism.
* `Surface.trichotomy_of_torus`: the trichotomy.
-/

open Set Topology
open scoped Manifold

noncomputable section

namespace Surface

/-- A homeomorphism of a space homeomorphic to the torus is isotopic to a linear one. -/
theorem exists_monomialHomeo_isotopicThrough {S : Type*} [TopologicalSpace S]
    (e : S ≃ₜ Circle × Circle) (φ : S ≃ₜ S) :
    ∃ A : (Matrix (Fin 2) (Fin 2) ℤ)ˣ, Homeomorph.IsotopicThrough ⊤ φ
      ((e.trans (Torus.monomialHomeo A)).trans e.symm) := by
  let cj : (S ≃ₜ S) → C(Circle × Circle, Circle × Circle) := fun f =>
    (((e.symm.trans f).trans e : Circle × Circle ≃ₜ Circle × Circle) : C(_, _))
  have hcj : ∀ f g, cj (f * g) = (cj f).comp (cj g) := fun f g => ContinuousMap.ext fun y => by
    show e (f (g (e.symm y))) = e (f (e.symm (e (g (e.symm y)))))
    rw [e.symm_apply_apply]
  have hcj1 : cj 1 = ContinuousMap.id _ := ContinuousMap.ext fun y => e.apply_symm_apply y
  obtain ⟨A, hA, -⟩ := Torus.exists_homotopic_monomialMap (cj φ)
  obtain ⟨B, hB, -⟩ := Torus.exists_homotopic_monomialMap (cj φ⁻¹)
  have hmul : ∀ {f g : S ≃ₜ S} {P Q : Matrix (Fin 2) (Fin 2) ℤ},
      (cj f).Homotopic (Torus.monomialMap P) → (cj g).Homotopic (Torus.monomialMap Q) →
        f * g = 1 → P * Q = 1 := fun {f g P Q} hf hg h => by
    refine Torus.monomialMap_homotopic_iff.1 ?_
    rw [Torus.monomialMap_mul, Torus.monomialMap_one, ← hcj1, ← h, hcj]
    exact (hf.comp hg).symm
  let u : (Matrix (Fin 2) (Fin 2) ℤ)ˣ :=
    ⟨A, B, hmul hA hB (mul_inv_cancel φ), hmul hB hA (inv_mul_cancel φ)⟩
  let ψ : S ≃ₜ S := (e.trans (Torus.monomialHomeo u)).trans e.symm
  refine ⟨u, ?_⟩
  have hψi : cj ψ⁻¹ = Torus.monomialMap B := ContinuousMap.ext fun y => by
    show e (e.symm ((Torus.monomialHomeo u).symm (e (e.symm y)))) = _
    rw [e.apply_symm_apply, e.apply_symm_apply]
    rfl
  have hhom : (cj (φ * ψ⁻¹)).Homotopic (ContinuousMap.id _) := by
    rw [hcj, hψi, ← Torus.monomialMap_one, ← u.val_inv, Torus.monomialMap_mul]
    exact hA.comp (ContinuousMap.Homotopic.refl _)
  have hid : ((φ * ψ⁻¹ : S ≃ₜ S) : C(S, S)).Homotopic (ContinuousMap.id S) := by
    have := ((ContinuousMap.Homotopic.refl (e.symm : C(Circle × Circle, S))).comp hhom).comp
      (ContinuousMap.Homotopic.refl (e : C(S, Circle × Circle)))
    convert this using 1 <;> ext1 x <;> simp [cj]
  have hT : IsOfType S 1 0 0 := isOfType_of_homeomorph_standard (e.trans torusHomeomorphStandard)
  obtain ⟨q, hq⟩ := Canon.exists_mulEquiv_of_homotopic hid (x := e.symm 1) rfl rfl
  have hiso := hT.isotopicThrough_one_of_conj le_rfl (φ * ψ⁻¹) q 1 fun a => by
    have hm : ∀ F : C(S, S), FundamentalGroup.mapOfEq F (rfl : F (e.symm 1) = F (e.symm 1)) a =
        FundamentalGroup.map F (e.symm 1) a := fun F =>
      (FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)
    have h' := hq a
    rw [hm, hm] at h'
    simp only [map_one, MulAut.one_apply]
    exact h'.trans (Canon.fundamentalGroup_map_id a)
  simpa using hiso.mul (Homeomorph.IsotopicThrough.refl (Subgroup.mem_top ψ))

/-- A linear homeomorphism of the torus whose matrix has determinant one and trace two in
absolute value keeps an essential curve. -/
theorem exists_isEssentialCurve_image_eq {S : Type*} [TopologicalSpace S]
    (e : S ≃ₜ Circle × Circle) (A : (Matrix (Fin 2) (Fin 2) ℤ)ˣ)
    (hdet : (A : Matrix (Fin 2) (Fin 2) ℤ).det = 1)
    (htr : |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| = 2) :
    ∃ C : Set S, IsEssentialCurve C ∧
      ((e.trans (Torus.monomialHomeo A)).trans e.symm) '' C = C := by
  obtain ⟨c, hc, hcc, hcp, himg⟩ :=
    Torus.exists_invariant_curve_of_abs_trace_eq_two A hdet htr
  have hess : IsEssentialCurve c := ⟨hc, fun h => hcc h.isContractibleCurve, hcp⟩
  refine ⟨(Torus.interiorHomeomorph.trans e.symm) '' c, hess.image _, ?_⟩
  have himg' : (Torus.interiorHomeomorph.trans e.symm) '' c = e.symm '' (Subtype.val '' c) := by
    rw [image_image]
    rfl
  rw [himg', image_image]
  conv_rhs => rw [← himg, image_image]
  simp

variable {S Sbar : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] [TopologicalSpace Sbar] {o : Manifold.Orientation (𝓡 2) S}

/-- The trichotomy for the closed torus. -/
theorem trichotomy_of_torus {ι : S → Sbar} (hS : IsPuncturedSurface ι 1 0)
    (f : HomeoMod o (∅ : Set S)) :
    IsPeriodicClass f ∨ IsReducibleClass f ∨ IsPseudoAnosovClass ι f := by
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective f
  have hsurj : Function.Surjective ι := range_eq_univ.1
    (compl_empty_iff.1 ((ncard_eq_zero hS.2.2.1).1 hS.2.2.2))
  obtain ⟨k⟩ := hS.1.nonempty_homeomorph_standard
  let e : S ≃ₜ Circle × Circle :=
    ((hS.2.1.isEmbedding.toHomeomorphOfSurjective hsurj).trans k).trans
      torusHomeomorphStandard.symm
  have := hS.1.t2Space
  have : ConnectedSpace S := e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨A, hA⟩ := exists_monomialHomeo_isotopicThrough e φ.1
  obtain ⟨hψ, hcl⟩ := exists_mem_homeoGroup_of_isotopic φ hA
  set M : Matrix (Fin 2) (Fin 2) ℤ := (A : Matrix (Fin 2) (Fin 2) ℤ)
  set ψ : S ≃ₜ S := (e.trans (Torus.monomialHomeo A)).trans e.symm
  have hψe : ∀ w, e (ψ w) = Torus.monomialMap M (e w) := fun w => e.apply_symm_apply _
  have hper : (∃ m, 1 ≤ m ∧ Torus.monomialHomeo A ^ m = 1) →
      IsPeriodicClass (QuotientGroup.mk φ) := by
    rintro ⟨m, hm, hpow⟩
    have hk : ∀ (i : ℕ) (x : S), e ((ψ ^ i) x) = (Torus.monomialHomeo A ^ i) (e x) := by
      intro i
      induction i with
      | zero => exact fun x => rfl
      | succ i ih =>
        intro x
        rw [pow_succ, pow_succ]
        show e ((ψ ^ i) (ψ x)) = (Torus.monomialHomeo A ^ i) (Torus.monomialHomeo A (e x))
        rw [ih, hψe]
        rfl
    refine ⟨⟨ψ, hψ⟩, hcl, m, hm, Subtype.ext (Homeomorph.ext fun x => e.injective ?_)⟩
    rw [SubgroupClass.coe_pow, hk, hpow]
    rfl
  have hpA : (M.det = 1 ∧ 2 < |M.trace| ∨ M.det = -1 ∧ M.trace ≠ 0) →
      IsPseudoAnosovClass ι (QuotientGroup.mk φ : HomeoMod o (∅ : Set S)) := fun h => by
    obtain ⟨L, c, σ, τ, hL, hc, hLA⟩ := Torus.exists_eigenCoordinates h
    exact ⟨⟨1, 0, hS⟩, ⟨ψ, hψ⟩, hcl,
      Torus.isPseudoAnosovMap_of_eigenCoordinates hS e hL hc hLA hψe⟩
  rcases Int.isUnit_iff.1 ((Matrix.isUnit_iff_isUnit_det M).1 A.isUnit) with hd | hd
  · rcases lt_trichotomy |M.trace| 2 with h | h | h
    · exact .inl (hper ⟨12, by norm_num, Torus.monomialHomeo_pow_twelve A hd h⟩)
    · obtain ⟨C, hC, hCim⟩ := exists_isEssentialCurve_image_eq e A hd h
      refine .inr (.inl ⟨⟨ψ, hψ⟩, hcl, {C}, ⟨singleton_nonempty C, finite_singleton C,
        fun D hD => (mem_singleton_iff.1 hD) ▸ hC, pairwise_singleton _ _⟩, ?_⟩)
      rw [sUnion_singleton]
      exact (congrArg (IsotopicB · C) hCim).mpr (IsotopicB.refl C)
    · exact .inr (.inr (hpA (.inl ⟨hd, h⟩)))
  · by_cases ht : M.trace = 0
    · refine .inl (hper ⟨2, by norm_num, ?_⟩)
      have h2 : A ^ 2 = 1 := Units.ext <| by
        rw [Units.val_pow_eq_pow_val, Units.val_one]
        rw [Matrix.det_fin_two] at hd
        rw [Matrix.trace_fin_two] at ht
        ext i j
        fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, M] at *
        all_goals first
          | linear_combination (M 0 0) * ht - hd
          | linear_combination (M 1 1) * ht - hd
          | linear_combination (M 0 1) * ht
          | linear_combination (M 1 0) * ht
      rw [← map_pow, h2, map_one]
    · exact .inr (.inr (hpA (.inr ⟨hd, ht⟩)))

end Surface

end
