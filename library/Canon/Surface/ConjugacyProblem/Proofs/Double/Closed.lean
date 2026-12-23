/-
Conjugacy of mapping classes of a closed listed surface, read in the surface group.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Double.Criterion
import Canon.Surface.ConjugacyProblem.Proofs.Double.Exists
import Canon.Surface.ConjugacyProblem.Proofs.Double.ImageWords
import Canon.Surface.DehnNielsenBaer.Proofs

/-!
# A closed listed surface and its certificate

Without rim the double is the surface itself, so by the theorem of Dehn, Nielsen and Baer two of
its mapping classes are conjugate exactly when the automorphisms read from a certificate are
conjugate up to inner automorphisms, in every positive genus.

* `exists_mulAut_isConj_closed`: conjugacy is seen in the automorphisms of the state.
-/

open Set Topology Manifold3 Homeomorph
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

/-- Conjugacy of mapping classes is pulled back along a homeomorphism. -/
theorem isConj_mk_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {f g : X ≃ₜ X} {f' g' : Y ≃ₜ Y} (hf : ∀ x, f' (e x) = e (f x))
    (hg : ∀ x, g' (e x) = e (g x))
    (h : IsConj (MappingClassGroup.mk f') (MappingClassGroup.mk g')) :
    IsConj (MappingClassGroup.mk f) (MappingClassGroup.mk g) := by
  obtain ⟨q, hq⟩ := isConj_iff.1 h
  obtain ⟨⟨t, ht⟩, rfl⟩ := QuotientGroup.mk'_surjective _ q
  have hback : ∀ {u : X ≃ₜ X} {u' : Y ≃ₜ Y}, (∀ x, u' (e x) = e (u x)) →
      (e.trans u').trans e.symm = u := fun h => Homeomorph.ext fun x => by simp [h]
  have := mk_conj_congr e.symm hq
  simp only [Homeomorph.symm_symm] at this
  rw [hback hf, hback hg] at this
  exact isConj_iff.2 ⟨_, this⟩

/-- Conjugacy of outer classes is conjugacy up to inner automorphisms, read through a marking. -/
theorem isConj_outer_iff_sameOuter {G : ℕ} {H : Type*} [Group H] (μ : SurfaceGroup G ≃* H)
    (a b : MulAut H) :
    IsConj (QuotientGroup.mk a : OuterMulAut H) (QuotientGroup.mk b) ↔
      ∃ θ : MulAut (SurfaceGroup G), SameOuter (θ * MulAut.congr μ.symm a * θ⁻¹)
        (MulAut.congr μ.symm b) := by
  rw [isConj_iff]
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      QuotientGroup.eq] at hq
    obtain ⟨z, hz⟩ := hq
    refine ⟨MulAut.congr μ.symm t, μ.symm ((t * a * t⁻¹) z), ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul,
      show MulAut.conj (μ.symm ((t * a * t⁻¹) z)) =
        MulAut.congr μ.symm (MulAut.conj ((t * a * t⁻¹) z)) from MulEquiv.ext fun x => by
          simp [MulAut.congr], ← map_mul]
    refine congrArg _ ?_
    rw [eq_inv_mul_iff_mul_eq] at hz
    refine hz.symm.trans (MulEquiv.ext fun x => ?_)
    simp
  · rintro ⟨θ, z, hz⟩
    refine ⟨QuotientGroup.mk ((MulAut.congr μ.symm).symm θ), ?_⟩
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    set u := (MulAut.congr μ.symm).symm θ * a * ((MulAut.congr μ.symm).symm θ)⁻¹
    refine ⟨u.symm (μ z), (MulAut.congr μ.symm).injective ?_⟩
    have hu : MulAut.congr μ.symm u = θ * MulAut.congr μ.symm a * θ⁻¹ := by
      simp only [u, map_mul, map_inv, MulEquiv.apply_symm_apply]
    rw [map_mul (MulAut.congr μ.symm), map_inv (MulAut.congr μ.symm), hu, hz, ← hu,
      eq_inv_mul_iff_mul_eq]
    refine MulEquiv.ext fun x => ?_
    simp [MulAut.congr]

variable {c : ℕ × List (List ℕ)} {A : ℕ → GenWord → Bool} {z : DoubleCert}
  {ef eg : List (List ℕ) × List (List ℕ) × List (List ℕ)}
  {f g : tetrahedraSpace c ≃ₜ tetrahedraSpace c}

/-- **Conjugacy of mapping classes of a closed listed surface is seen in the automorphisms of
the state.** -/
theorem exists_mulAut_isConj_closed (hA : IsWordTest A) (hc : IsListedSurface c)
    (hz : checksMarking A c z = true) (hrim : rimPairs c = []) (hG : 1 ≤ z.1.1)
    (hf : PLEncoding.IsEncodingOf c ef f) (hg : PLEncoding.IsEncodingOf c eg g) :
    ∃ φ ψ : MulAut (SurfaceGroup z.1.1),
      Represents ((doubleState c z ef).1.getD 0 []) φ.toMonoidHom ∧
      Represents ((doubleState c z eg).1.getD 0 []) ψ.toMonoidHom ∧
      (IsConj (MappingClassGroup.mk f) (MappingClassGroup.mk g) ↔
        ∃ θ : MulAut (SurfaceGroup z.1.1), SameOuter (θ * φ * θ⁻¹) ψ) := by
  have hD := isOfType_of_checksMarking hA hc hz
  have := pathConnectedSpace_listedDouble hD
  obtain ⟨e, he⟩ := exists_homeomorph_of_rimPairs_eq_nil hrim
  obtain ⟨μ, hμ⟩ := exists_marking hA hz
  let Df := (e.symm.trans f).trans e
  let Dg := (e.symm.trans g).trans e
  obtain ⟨γf, hγf⟩ := exists_mulAut_doubleState hA hz μ hμ hf (F := Df)
    fun k x => by simp [Df, he]
  obtain ⟨γg, hγg⟩ := exists_mulAut_doubleState hA hz μ hμ hg (F := Dg)
    fun k x => by simp [Dg, he]
  refine ⟨MulAut.congr μ.symm (Df.mulAutFundamentalGroup γf),
    MulAut.congr μ.symm (Dg.mulAutFundamentalGroup γg), hγf, hγg, ?_⟩
  rw [← isConj_outer_iff_sameOuter, ← toOuterMulAut_eq_mk, ← toOuterMulAut_eq_mk,
    ← MappingClassGroup.toOuterMulAut_mk, ← MappingClassGroup.toOuterMulAut_mk]
  let T := MulEquiv.ofBijective (MappingClassGroup.toOuterMulAut (basePoint c))
    (Surface.toOuterMulAut_bijective_proved hG hD (basePoint c)).2
  refine Iff.trans ?_ ⟨fun h => MonoidHom.map_isConj T.toMonoidHom h,
    fun h => by
      simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
        MonoidHom.map_isConj T.symm.toMonoidHom (h : IsConj (T _) (T _))⟩
  exact ⟨isConj_mk_of_homeomorph e.symm (fun y => by simp [Df]) (fun y => by simp [Dg]),
    isConj_mk_of_homeomorph e (fun x => by simp [Df]) (fun x => by simp [Dg])⟩

end NormalSurfaces.Conjugacy
