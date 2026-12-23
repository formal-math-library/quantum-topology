import Canon.Topology.Knot.Sphere.OrientedEquivalence
import Canon.Models.SphereQuarterTurn

noncomputable section

open Set
open scoped Manifold

local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
local notation "𝔼⁴" => EuclideanSpace ℝ (Fin 4)

namespace SphereKnot

namespace OrientedChecks

open SphereQuarterTurn

/-- The end `e` of an isotopy of `S³` from the identity through homeomorphisms preserves every
orientation `o`: a positive chart `β` is joined to `e ∘ β` by the tame balls `H_t ∘ β`. -/
theorem spherePreserves_of_homotopicWith (o : ManifoldOrientation (𝓡 3) 𝕊³) (e : 𝕊³ ≃ₜ 𝕊³)
    (φ : C(𝕊³, 𝕊³)) (he : ⇑e = ⇑φ)
    (H : ContinuousMap.HomotopyWith (ContinuousMap.id 𝕊³) φ
      (Canon.Skein.IsAmbientIsotopyStage 𝕊³ ∅)) : SpherePreserves o e := by
  rintro β ⟨β', hβ', hβ⟩
  refine ⟨β', hβ', SkeinCube.isotopicBalls_trans hβ ?_⟩
  obtain ⟨T, hT, hTβ⟩ : IsTameBall 𝕊³ β := by
    obtain ⟨K, hK, -, h1⟩ := hβ
    have h := hK 1
    rwa [show K.curry 1 = β from ContinuousMap.ext fun x => h1 x] at h
  refine ⟨⟨fun p => H (p.1, β p.2),
    H.continuous.comp (continuous_fst.prodMk (β.continuous.comp continuous_snd))⟩,
    fun t => ?_, fun x => H.apply_zero (β x), fun x => ?_⟩
  · obtain ⟨⟨et, het⟩, -⟩ := H.prop' t
    refine ⟨(et : C(𝕊³, 𝕊³)).comp T, et.isEmbedding.comp hT, ContinuousMap.ext fun x => ?_⟩
    have := congrFun het (β x)
    have hb : β x = T (SkeinCube.halfBall x) := by rw [hTβ]; rfl
    show H (t, β x) = et (T (SkeinCube.halfBall x))
    rw [← hb]
    exact this.symm
  · show H (1, β x) = e (β x)
    rw [H.apply_one, he]

/-- The quarter turn `rotH (π/2)`, which is not the identity (`rotH_ne_refl`), preserves
every orientation of `S³`. -/
theorem spherePreserves_rotH (o : ManifoldOrientation (𝓡 3) 𝕊³) :
    SpherePreserves o (rotH (Real.pi / 2)) :=
  spherePreserves_of_homotopicWith o _ _ rfl rotIsotopy

/-- Orientation-preserving homeomorphisms compose. -/
theorem SpherePreserves.trans {o : ManifoldOrientation (𝓡 3) 𝕊³} {h k : 𝕊³ ≃ₜ 𝕊³}
    (hh : SpherePreserves o h) (hk : SpherePreserves o k) : SpherePreserves o (h.trans k) := by
  intro β hβ
  obtain ⟨β', hβ', hβ''⟩ := hk _ (hh β hβ)
  exact ⟨β', hβ', hβ''⟩

/-- Kegel, Remark 2.2 (pdf p. 3), one direction of the equivalence stated there: ambient isotopic
knots are orientedly equivalent, for every orientation `o`. -/
theorem AmbientIsotopic.orientedEquivalent (o : ManifoldOrientation (𝓡 3) 𝕊³)
    {f g : Circle → 𝕊³} (h : Canon.Skein.AmbientIsotopic 𝕊³ ∅ (range f) (range g)) :
    OrientedEquivalent o f g := by
  obtain ⟨φ, ⟨H⟩, hφ⟩ := h
  obtain ⟨⟨e, he⟩, -⟩ := H.prop' 1
  have he' : ⇑e = ⇑φ := funext fun x => (congrFun he x).trans (H.toHomotopy.apply_one x)
  refine ⟨e, spherePreserves_of_homotopicWith o e φ he' H, ?_⟩
  rw [he', hφ]

/-- The two coordinate great circles are orientedly equivalent for every orientation `o`
of `S³`, by the quarter turn. -/
theorem orientedEquivalent_greatCircle_otherCircle (o : ManifoldOrientation (𝓡 3) 𝕊³) :
    OrientedEquivalent o greatCircle otherCircle := by
  refine ⟨rotH (Real.pi / 2), spherePreserves_rotH o, ?_⟩
  rw [← range_comp]
  refine congrArg range (funext fun ζ => Subtype.ext ?_)
  show rotCoords (Real.pi / 2) (greatCircle ζ : 𝔼⁴) = otherCircle ζ
  ext i; fin_cases i <;> simp [rotCoords, greatCircle, otherCircle]

/-- Oriented equivalence is a case of coarse equivalence: forget that `h` preserves `o`. -/
theorem OrientedEquivalent.coarseEquivalent {o : ManifoldOrientation (𝓡 3) 𝕊³}
    {f g : Circle → 𝕊³} (h : OrientedEquivalent o f g) : CoarseEquivalent (range f) (range g) :=
  let ⟨e, _, he⟩ := h
  ⟨e, he⟩

/-- Non-instance: no homeomorphism crushes the great circle to a point
(a constant continuous map would). -/
theorem not_orientedEquivalent_greatCircle_const (o : ManifoldOrientation (𝓡 3) 𝕊³) (p : 𝕊³) :
    ¬ OrientedEquivalent o greatCircle (fun _ => p) := by
  rintro ⟨h, -, hh⟩
  have key : ∀ ζ, h (greatCircle ζ) = p := fun ζ => by
    have : h (greatCircle ζ) ∈ range (fun _ : Circle => p) := by
      rw [← hh]; exact mem_image_of_mem h (mem_range_self ζ)
    obtain ⟨_, e⟩ := this
    exact e.symm
  exact neg_one_ne_one_circle
    (greatCircle_injective (h.injective ((key (-1)).trans (key 1).symm)))

/-- Oriented equivalence is reflexive: the identity preserves every orientation. -/
theorem orientedEquivalent_refl (o : ManifoldOrientation (𝓡 3) 𝕊³) (f : Circle → 𝕊³) :
    OrientedEquivalent o f f :=
  ⟨Homeomorph.refl _, fun _ hβ => hβ, by simp⟩

/-- Oriented equivalence is transitive: orientation-preserving homeomorphisms compose. -/
theorem OrientedEquivalent.trans {o : ManifoldOrientation (𝓡 3) 𝕊³} {f g k : Circle → 𝕊³}
    (h₁ : OrientedEquivalent o f g) (h₂ : OrientedEquivalent o g k) : OrientedEquivalent o f k :=
  let ⟨h, hh, hfg⟩ := h₁
  let ⟨e, he, hgk⟩ := h₂
  ⟨h.trans e, SpherePreserves.trans hh he, by
    show (e ∘ h) '' _ = _
    rw [image_comp, hfg, hgk]⟩

end OrientedChecks

end SphereKnot
