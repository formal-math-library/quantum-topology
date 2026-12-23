/-
Tests for the groups of translations and their cusps.
-/
import Canon.Lemmas.Hyperbolic.CuspShapeModel
import Canon.Lemmas.Hyperbolic.HorotorusDisc
import Canon.Lemmas.Hyperbolic.StructureHausdorff
import Canon.Published2.Cusp.Translations
import Canon.Published3.Hyperbolic.TranslationLattice

/-!
# Tests for translations and cusps

* The group of the translations by `L` is isomorphic to `L`; for two independent numbers it is
  isomorphic to `ℤ × ℤ` and is the group of the model cusp of the library.
* A reflection preserves heights and is no translation.
* The cusp of a lattice is homeomorphic to the product of a torus and `[0, 1)`, its boundary torus
  at `0` being the quotient of the horosphere of height one.
* The points below height one are not in the cusp.
-/

namespace Published2.Cusp.Sanity

open Hyperbolic Hyperbolic.UpperHalfSpace Set Topology

section Groups

/-- The translation by `w` lies in the group exactly when `w` lies in `L`. -/
theorem translation_mem_translations_iff {L : AddSubgroup ℂ} {w : ℂ} :
    translation w ∈ translations L ↔ w ∈ L := by
  refine ⟨fun ⟨w', hw', h⟩ => ?_, fun h => ⟨w, h, fun _ => rfl⟩⟩
  have := congrArg UpperHalfSpace.z (h (UpperHalfSpace.mk 0 1 one_pos))
  simp [shift] at this
  exact this ▸ hw'

/-- Link. The lattice of translations of the cusp at infinity of the group is `L`. -/
theorem translationLattice_translations (L : AddSubgroup ℂ) :
    Published3.Hyperbolic.translationLattice (translations L) 1 = L := by
  ext w
  simp only [Published3.Hyperbolic.translationLattice, one_smul]
  refine Iff.trans ⟨fun ⟨γ, hγ, h⟩ => ?_, fun h => ⟨translation w, h, fun _ => rfl⟩⟩
    translation_mem_translations_iff
  rwa [show translation w = γ from IsometryEquiv.ext fun p => (h p).symm]

/-- The group of the translations by `L` is isomorphic to `L`. -/
theorem exists_mulEquiv (L : AddSubgroup ℂ) : ∃ e : Multiplicative L ≃* translations L,
    ∀ w : L, (e (.ofAdd w) : UpperHalfSpace ≃ᵢ UpperHalfSpace) = translation w := by
  refine ⟨MulEquiv.ofBijective ((translationHom.comp L.subtype.toMultiplicative).codRestrict
    (translations L) fun w => translation_mem_translations_iff.2 w.toAdd.2) ⟨fun a b h => ?_, ?_⟩,
    fun w => rfl⟩
  · have := congrArg UpperHalfSpace.z
      (DFunLike.congr_fun (congrArg Subtype.val h) (UpperHalfSpace.mk 0 1 one_pos))
    exact Multiplicative.toAdd.injective (Subtype.ext (by simpa [translationHom] using this))
  · rintro ⟨γ, w, hw, h⟩
    exact ⟨.ofAdd ⟨w, hw⟩, Subtype.ext (IsometryEquiv.ext fun p => (h p).symm)⟩

/-- Comparison. For two independent numbers this is the group of the model cusp of the library. -/
theorem translations_closure_pair {w₁ w₂ : ℂ} (h : LinearIndependent ℝ ![w₁, w₂]) :
    translations (AddSubgroup.closure {w₁, w₂}) = (cuspModel w₁ w₂ h).Γ := by
  ext γ
  refine Iff.trans ?_ mem_closure_pair_translation_iff.symm
  constructor
  · rintro ⟨w, hw, hγ⟩
    obtain ⟨m, n, rfl⟩ := AddSubgroup.mem_closure_pair.1 hw
    exact ⟨m, n, fun p => by simpa [shift, zsmul_eq_mul] using hγ p⟩
  · rintro ⟨m, n, hγ⟩
    exact ⟨m * w₁ + n * w₂, AddSubgroup.mem_closure_pair.2 ⟨m, n, by simp⟩, hγ⟩

/-- Example. The translations by the Gaussian integers form a group isomorphic to `ℤ × ℤ`. -/
theorem nonempty_mulEquiv_gaussian :
    Nonempty (translations GaussianInt.toComplex.toAddMonoidHom.range ≃*
      Multiplicative (ℤ × ℤ)) := by
  obtain ⟨e, -⟩ := exists_mulEquiv GaussianInt.toComplex.toAddMonoidHom.range
  let f : GaussianInt ≃+ ℤ × ℤ :=
    { toFun := fun z => (z.re, z.im)
      invFun := fun a => ⟨a.1, a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact ⟨e.symm.trans (((AddMonoidHom.ofInjective (f := GaussianInt.toComplex.toAddMonoidHom)
    fun _ _ => GaussianInt.toComplex_inj.1).symm.trans f).toMultiplicative)⟩

/-- Non-example. The reflection in a vertical plane preserves heights and is no translation. -/
theorem reflection_notMem_translations (L : AddSubgroup ℂ) : reflection ∉ translations L := by
  rintro ⟨w, -, h⟩
  have h0 := congrArg UpperHalfSpace.z (h (UpperHalfSpace.mk 0 1 one_pos))
  have h1 := congrArg UpperHalfSpace.z (h (UpperHalfSpace.mk Complex.I 1 one_pos))
  simp [shift] at h0 h1
  rw [← h0] at h1
  exact Complex.I_ne_zero (by linear_combination -h1 / 2)

end Groups

section Quotient

variable {w₁ w₂ : ℂ}

/-- Example. For two independent numbers the cusp is a closed end of the orbit space, the product of
a torus and the half-line `[1, ∞)` of the heights. -/
theorem exists_isClosedEmbedding (h : LinearIndependent ℝ ![w₁, w₂]) :
    ∃ E : (Circle × Circle) × Ici (1 : ℝ) →
        MulAction.orbitRel.Quotient (translations (AddSubgroup.closure {w₁, w₂})) UpperHalfSpace,
      IsClosedEmbedding E ∧ range E = horoballQuotient (AddSubgroup.closure {w₁, w₂}) ∧
        E '' {q | (q.2 : ℝ) = 1} = Quotient.mk _ '' {p : UpperHalfSpace | p.t = 1} := by
  have hΓ := translations_closure_pair h
  let S : CompleteStructure (MulAction.orbitRel.Quotient
      (translations (AddSubgroup.closure {w₁, w₂})) UpperHalfSpace) :=
    { Γ := translations (AddSubgroup.closure {w₁, w₂})
      free := hΓ ▸ (cuspModel w₁ w₂ h).free
      properlyDiscontinuous := hΓ ▸ (cuspModel w₁ w₂ h).properlyDiscontinuous
      homeomorph := Homeomorph.refl _ }
  have hS : S.IsCuspHoroball 1 := by
    have := isCuspHoroball_one_cuspModel w₁ w₂ h
    unfold CompleteStructure.IsCuspHoroball at this ⊢
    rwa [← hΓ] at this
  have := S.t2Space_and_secondCountableTopology.1
  obtain ⟨E, hE, hJ⟩ := S.exists_isClosedEmbedding_of_isCuspHoroball hS
  have hp (p : UpperHalfSpace) : S.proj p = Quotient.mk _ p := rfl
  refine ⟨E, hE, ?_, ?_⟩
  · have h1 := hJ univ
    simp only [mem_univ, ofPred_true, image_univ, one_smul, and_true, image_id'] at h1
    exact h1
  · refine (hJ {1}).trans ?_
    simp only [one_smul, image_id', mem_singleton_iff]
    exact congrArg _ (Set.ext fun p => ⟨fun h => h.2, fun h => ⟨h.ge, h⟩⟩)

/-- The half-line `[1, ∞)` is homeomorphic to the interval `[0, 1)`. -/
theorem exists_homeomorph_Ico :
    ∃ e : Ici (1 : ℝ) ≃ₜ Ico (0 : ℝ) 1, ∀ t, (e t : ℝ) = 1 - (t : ℝ)⁻¹ := by
  have h0 (t : Ici (1 : ℝ)) : 0 < (t : ℝ) := one_pos.trans_le t.2
  have h1 (s : Ico (0 : ℝ) 1) : 0 < 1 - (s : ℝ) := sub_pos.2 s.2.2
  refine ⟨{ toFun := fun t => ⟨1 - (t : ℝ)⁻¹, sub_nonneg.2 (inv_le_one_of_one_le₀ t.2),
              sub_lt_self _ (inv_pos.2 (h0 t))⟩
            invFun := fun s => ⟨(1 - (s : ℝ))⁻¹, (one_le_inv₀ (h1 s)).2 (sub_le_self _ s.2.1)⟩
            left_inv := fun t => Subtype.ext (by simp)
            right_inv := fun s => Subtype.ext (by simp)
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun t => rfl⟩
  · exact (continuous_const.sub (continuous_subtype_val.inv₀ fun t => (h0 t).ne')).subtype_mk _
  · exact ((continuous_const.sub continuous_subtype_val).inv₀ fun s => (h1 s).ne').subtype_mk _

/-- Example. The cusp of a lattice is homeomorphic to the product of a torus and `[0, 1)`, and the
quotient of the horosphere of height one is the torus at `0`. -/
theorem exists_homeomorph_torus (h : LinearIndependent ℝ ![w₁, w₂]) :
    ∃ e : horoballQuotient (AddSubgroup.closure {w₁, w₂}) ≃ₜ (Circle × Circle) × Ico (0 : ℝ) 1,
      ∀ x, ((e x).2 : ℝ) = 0 ↔ ∃ p : UpperHalfSpace, p.t = 1 ∧ Quotient.mk _ p = x.1 := by
  obtain ⟨E, hE, hr, h1⟩ := exists_isClosedEmbedding h
  obtain ⟨f, hf⟩ := exists_homeomorph_Ico
  let e := hE.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
  refine ⟨e.symm.trans ((Homeomorph.refl _).prodCongr f), fun x => ?_⟩
  obtain ⟨q, rfl⟩ := e.surjective x
  have h2 : (((e.symm.trans ((Homeomorph.refl _).prodCongr f)) (e q)).2 : ℝ) = 1 - (q.2 : ℝ)⁻¹ := by
    simp [← hf]
  rw [h2, sub_eq_zero, eq_comm, inv_eq_one]
  exact (hE.injective.mem_set_image (s := {q | (q.2 : ℝ) = 1})).symm.trans (by rw [h1]; rfl)

/-- Non-example. A point below height one is not in the cusp. -/
theorem mk_notMem_horoballQuotient {L : AddSubgroup ℂ} {p : UpperHalfSpace} (hp : p.t < 1) :
    Quotient.mk _ p ∉ horoballQuotient L := by
  rintro ⟨q, hq, h⟩
  obtain ⟨⟨γ, w, _, hγ⟩, hpq⟩ := Quotient.exact h
  have hq1 : q.t = p.t := by
    rw [← hpq]
    exact (congrArg UpperHalfSpace.t (hγ p) :)
  exact hp.not_ge (hq1 ▸ hq)

end Quotient

end Published2.Cusp.Sanity
