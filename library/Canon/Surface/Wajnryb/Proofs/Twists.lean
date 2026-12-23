/-
Left-handed Dehn twists about the simple closed curves of a closed oriented surface.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Tube
import Canon.Surface.Wajnryb
import Canon.Surface.Wajnryb.Proofs.Twists.Smooth

/-!
# The left-handed Dehn twist about a simple closed curve

Every simple closed curve of a closed oriented surface, smooth or not, has exactly one class of
left-handed Dehn twists; it depends only on the isotopy class of the curve, and conjugation by a
mapping class gives the twist about the image curve.  So a word that names a conjugate of a
generator has the twist about the named curve as its value.

## Main results

* `Surface.IsLeftDehnTwist.conj`
* `Surface.ClosedOriented.exists_isLeftDehnTwist`
* `Surface.IsLeftDehnTwist.eq_of_isotopic`, `Surface.IsLeftDehnTwist.eq`
* `Surface.ClosedOriented.existsUnique_isLeftDehnTwist`
* `Surface.IsNamedConjugate.map_eq`
-/

open Set Function
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface

/-- Conjugation by the class of a homeomorphism carries a left-handed Dehn twist to one about the
image curve. -/
theorem IsLeftDehnTwist.conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold J ∞ S] [T2Space S]
    {o : Manifold.Orientation J S} {c : Set S} {φ : HomeoMod o (∅ : Set S)}
    (h : IsLeftDehnTwist o c φ) (u : homeoGroup o (∅ : Set S)) :
    IsLeftDehnTwist o ((u : S ≃ₜ S) '' c)
      ((QuotientGroup.mk u : HomeoMod o (∅ : Set S)) * φ *
        (QuotientGroup.mk u : HomeoMod o (∅ : Set S))⁻¹) := by
  obtain ⟨k, f, f', c₀, he, hf, hc, rfl⟩ := h
  refine ⟨u * k, f, f', c₀, he, hf, by rw [← hc, image_image]; rfl, ?_⟩
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_rev, mul_assoc]

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}

/-- Every simple closed curve of a closed oriented surface has a left-handed Dehn twist. -/
theorem ClosedOriented.exists_isLeftDehnTwist [CompactSpace S] (Sg : ClosedOriented S g)
    {c : Set S} (hc : IsSimpleClosedCurve c) :
    ∃ φ : HomeoMod Sg.orientation (∅ : Set S), IsLeftDehnTwist Sg.orientation c φ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨x, F, hF, h0, -, h1⟩ :=
    exists_isotopy_image_eq_smooth isClosed_empty hc (disjoint_empty c)
  obtain ⟨e, he, hcore, hp⟩ :=
    x.exists_band Sg.orientation.toOther Canon.Skein.Torus.planeOrientation
  obtain ⟨ψ, hψ⟩ :=
    exists_isDehnTwist_of_band Sg.orientation (P := (∅ : Set S)) he hp (disjoint_empty _)
  have hr : (range fun t : ℝ => e (t, 0)) = x.range := congrArg range (funext hcore)
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective ψ
  refine ⟨_, (⟨F 1, mem_homeoGroup_empty
    (Manifold.Orientation.homeomorphPreserves_of_family hF h0)⟩ :
      homeoGroup Sg.orientation (∅ : Set S))⁻¹, ⟨_, diffeoGroup_le_homeoGroup ∅ (f⁻¹).2⟩, f⁻¹,
    x.range, rfl, ?_, ?_, rfl⟩
  · rwa [IsPositiveDehnTwist, QuotientGroup.mk_inv, inv_inv, ← hr]
  · show (F 1).symm '' x.range = c
    rw [← h1, ← image_comp, Homeomorph.symm_comp_self, image_id]

/-- Left-handed Dehn twists about curves one of which is carried onto the other by an isotopy
are equal. -/
theorem IsLeftDehnTwist.eq_of_isotopic [CompactSpace S] {Sg : ClosedOriented S g} {c c' : Set S}
    {φ φ' : HomeoMod Sg.orientation (∅ : Set S)} (h : IsLeftDehnTwist Sg.orientation c φ)
    (h' : IsLeftDehnTwist Sg.orientation c' φ') (hcc' : IsotopicWithCompactSupport c c') :
    φ = φ' := by
  obtain ⟨G, hG, hG0, -, hG1⟩ := hcc'
  obtain ⟨a, F, f, c₀, hF, hf, hc, rfl⟩ := h
  obtain ⟨a', F', f', c₀', hF', hf', hc', rfl⟩ := h'
  set γ : homeoGroup Sg.orientation (∅ : Set S) :=
    ⟨G 1, mem_homeoGroup_empty (Manifold.Orientation.homeomorphPreserves_of_family hG hG0)⟩
  have hγ : (QuotientGroup.mk γ : HomeoMod Sg.orientation (∅ : Set S)) = 1 :=
    (HomeoMod.mk_eq_mk_of_family (f := (1 : homeoGroup Sg.orientation (∅ : Set S))) (f' := γ) hG
      hG0 fun z => rfl).symm
  -- a homeomorphism carrying the one smooth curve onto the other, and a diffeomorphism
  -- isotopic to it
  set k : homeoGroup Sg.orientation (∅ : Set S) := a'⁻¹ * γ * a with hk
  have hk₀ : (k : S ≃ₜ S) '' c₀ = c₀' := by
    show ((a' : S ≃ₜ S).symm ∘ G 1 ∘ (a : S ≃ₜ S)) '' c₀ = c₀'
    rw [image_comp, image_comp, hc, hG1, ← hc', ← image_comp, Homeomorph.symm_comp_self,
      image_id]
  obtain ⟨u, U, hU, hU0, hU1⟩ := exists_diffeomorph_isotopy (k : S ≃ₜ S)
  have hu : u.toHomeomorph = U 1 * (k : S ≃ₜ S) := Homeomorph.ext fun z => (hU1 z).symm
  have huo : u.toHomeomorph ∈ homeoGroup Sg.orientation (∅ : Set S) := hu ▸ mul_mem
    (mem_homeoGroup_empty (Manifold.Orientation.homeomorphPreserves_of_family hU hU0)) k.2
  have huk : (QuotientGroup.mk k : HomeoMod Sg.orientation (∅ : Set S)) =
      QuotientGroup.mk (⟨_, huo⟩ : homeoGroup Sg.orientation (∅ : Set S)) :=
    HomeoMod.mk_eq_mk_of_family hU hU0 hU1
  set u' : diffeoGroup Sg.orientation (∅ : Set S) :=
    ⟨u.toHomeomorph, mem_diffeoGroup_of_homeomorphPreserves huo.1⟩
  have key := Sg.mk_eq_mk_of_isPositiveDehnTwist (f := u' * f * u'⁻¹) (f' := f')
    (F := ⟨u.toHomeomorph, huo⟩ * F * ⟨u.toHomeomorph, huo⟩⁻¹) (F' := F')
    (by show _ = u.toHomeomorph * (F : S ≃ₜ S) * u.toHomeomorph⁻¹; rw [← hF]; rfl) hF'
    (isPositiveDehnTwist_image hf u') hf'
    (G := fun t => (U 1).symm.trans (U (σ t)))
    (hU.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      ((U 1).symm.continuous.comp continuous_snd)))
    (Homeomorph.ext fun z => by simp)
    (by
      show (fun z => U (σ 1) ((U 1).symm z)) '' (u.toHomeomorph '' c₀) = c₀'
      rw [hu, image_image, ← hk₀]
      exact image_congr fun z _ => by simp [hU0])
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← huk, hk,
    QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hγ] at key
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_mul,
    QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← key]
  group

/-- There is one left-handed Dehn twist about a curve. -/
theorem IsLeftDehnTwist.eq [CompactSpace S] {Sg : ClosedOriented S g} {c : Set S}
    {φ φ' : HomeoMod Sg.orientation (∅ : Set S)} (h : IsLeftDehnTwist Sg.orientation c φ)
    (h' : IsLeftDehnTwist Sg.orientation c φ') : φ = φ' :=
  h.eq_of_isotopic h' (.refl c)

/-- Every simple closed curve of a closed oriented surface has exactly one left-handed Dehn
twist. -/
theorem ClosedOriented.existsUnique_isLeftDehnTwist (Sg : ClosedOriented S g) {c : Set S}
    (hc : IsSimpleClosedCurve c) :
    ∃! φ : HomeoMod Sg.orientation (∅ : Set S), IsLeftDehnTwist Sg.orientation c φ := by
  have : CompactSpace S := Sg.isOfType.compactSpace
  obtain ⟨φ, hφ⟩ := Sg.exists_isLeftDehnTwist hc
  exact ⟨φ, hφ, fun ψ hψ => hψ.eq hφ⟩

/-- A word that names a conjugate of a generator has the twist about the named curve as its
value. -/
theorem IsNamedConjugate.map_eq [CompactSpace S] {Sg : ClosedOriented S g} {ι : Type*}
    {c : ι → Set S} {φ : FreeGroup ι →* HomeoMod Sg.orientation (∅ : Set S)}
    (hφ : ∀ i, IsLeftDehnTwist Sg.orientation (c i) (φ (FreeGroup.of i))) {a : Set S}
    {u : FreeGroup ι} {T : HomeoMod Sg.orientation (∅ : Set S)}
    (hu : IsNamedConjugate Sg.orientation c φ a u) (hT : IsLeftDehnTwist Sg.orientation a T) :
    φ u = T := by
  obtain ⟨w, i, h, rfl, hw, hiso⟩ := hu
  rw [map_mul, map_mul, map_inv, hw]
  exact ((hφ i).conj h).eq_of_isotopic hT hiso

end Surface
