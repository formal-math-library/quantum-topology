/-
Tests for `Canon.Virtual.SurfaceIsotopy`: isotopy of links in a thickened surface.
-/
import Canon.Virtual.SurfaceIsotopy
import Canon.Virtual.SurfaceLink.Sanity
import Canon.Lemmas.Virtual.ExampleIsotopies
import Canon.Lemmas.Virtual.SphereShell
import Canon.Lemmas.Virtual.SurfaceIsotopyExtension
import Canon.Lemmas.Virtual.UnorientedMoves
import Canon.Lemmas.Knot.Reparam

namespace Virtual

namespace SurfaceIsotopy

namespace Sanity

open scoped Manifold ContDiff
open Module Virtual.Witnesses Virtual.SurfaceLink Virtual.SurfaceLink.Sanity

attribute [local instance] fact_finrank_three finrank_real_complex_fact' connectedSpace_S2

/-! ### The relation -/

section General

/-- Replacing the link of a pair by itself gives the pair back. -/
theorem withLink_self (P : SurfaceLink) : P.withLink P.link P.mem_interior P.meets = P := rfl

/-- Replacing the link keeps the oriented surface and the number of components, and installs the
new link. -/
theorem withLink_link (P : SurfaceLink)
    (L : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n)
    (h₁ : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1)
    (h₂ : ∀ x : P.S × unitInterval, ∃ i t, L i t ∈ connectedComponent x) :
    (P.withLink L h₁ h₂).S = P.S ∧ (P.withLink L h₁ h₂).n = P.n ∧
      (P.withLink L h₁ h₂).link = L ∧ (P.withLink L h₁ h₂).orientation = P.orientation :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Over a fixed thickened surface, isotopy of pairs is equivalence of the oriented links. -/
theorem isIsotopic_withLink_iff (P : SurfaceLink)
    (L : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n)
    (h₁ : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1)
    (h₂ : ∀ x : P.S × unitInterval, ∃ i t, L i t ∈ connectedComponent x) :
    P.IsIsotopic (P.withLink L h₁ h₂) ↔ P.link.Equivalent L := by
  constructor
  · rintro ⟨L', h₁', h₂', he, heq⟩
    have hL : L = L' := by
      have h := congr_arg_heq SurfaceLink.link heq
      exact eq_of_heq h
    rw [hL]
    exact he
  · exact fun h => ⟨L, h₁, h₂, h, rfl⟩

/-- Every pair is isotopic to itself. -/
theorem isIsotopic_refl (P : SurfaceLink) : P.IsIsotopic P :=
  ⟨P.link, P.mem_interior, P.meets, Knot.Link.Equivalent.refl _, rfl⟩

/-- Isotopy of pairs is symmetric. -/
theorem isIsotopic_symm {P Q : SurfaceLink} (h : P.IsIsotopic Q) : Q.IsIsotopic P := by
  obtain ⟨L, h₁, h₂, he, rfl⟩ := h
  exact ⟨P.link, P.mem_interior, P.meets, he.symm, rfl⟩

/-- Isotopy of pairs is transitive. -/
theorem isIsotopic_trans {P Q R : SurfaceLink} (h : P.IsIsotopic Q) (h' : Q.IsIsotopic R) :
    P.IsIsotopic R := by
  obtain ⟨L, h₁, h₂, he, rfl⟩ := h
  obtain ⟨L', h₁', h₂', he', rfl⟩ := h'
  exact ⟨L', h₁', h₂', he.trans he', rfl⟩

/-- Isotopic pairs have the same number of components. -/
theorem n_eq_of_isIsotopic {P Q : SurfaceLink} (h : P.IsIsotopic Q) : P.n = Q.n := by
  obtain ⟨L, h₁, h₂, he, rfl⟩ := h
  rfl

/-- Isotopy keeps the orientation of the surface: a link in a thickened surface which is not
empty is not isotopic to the same link in the same surface with the opposite orientation. -/
theorem not_isIsotopic_neg_orientation (P : SurfaceLink) (x : P.S) :
    ¬ P.IsIsotopic { P with orientation := -P.orientation } := by
  rintro ⟨L, h₁, h₂, he, heq⟩
  have ho : -P.orientation = P.orientation :=
    eq_of_heq (congr_arg_heq SurfaceLink.orientation heq)
  exact Module.Ray.ne_neg_self _ (congrArg (fun o => o.toFun x) ho).symm

/-- Relabelling the components of the link gives an isotopic pair: the components of an oriented
link are not numbered. -/
theorem isIsotopic_reindex (P : SurfaceLink) (σ : Equiv.Perm (Fin P.n)) :
    P.IsIsotopic (P.withLink (P.link.reindex σ) (fun i t => P.mem_interior (σ i) t)
      (fun x => by
        obtain ⟨i, t, h⟩ := P.meets x
        exact ⟨σ.symm i, t, by simpa [Knot.Link.reindex, Knot.Link.sublink] using h⟩)) :=
  (isIsotopic_withLink_iff P _ _ _).2 (Knot.Link.equivalent_reindex P.link σ)

/-- The intermediate links of an isotopy may be asked to avoid the boundary of the thickened
surface or not, the relation is the same: two pairs are isotopic if and only if a smooth family
of links which all lie in the interior `S × (0, 1)` joins the first link, with its components
relabelled, to the second. -/
theorem isIsotopic_iff_exists_interior_family {P Q : SurfaceLink} :
    P.IsIsotopic Q ↔ ∃ (σ : Equiv.Perm (Fin P.n))
      (F : ℝ → Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n)
      (h₁ : ∀ u i t, 0 < ((F u i t).2 : ℝ) ∧ ((F u i t).2 : ℝ) < 1)
      (h₂ : ∀ x : P.S × unitInterval, ∃ i t, F 1 i t ∈ connectedComponent x),
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (P.model.prod (𝓡∂ 1)) ∞
          fun p : ℝ × ℝ => F p.1 i p.2) ∧
        F 0 = P.link.reindex σ ∧ Q = P.withLink (F 1) (h₁ 1) h₂ := by
  constructor
  · rintro ⟨L, h₁, h₂, ⟨σ, h⟩, rfl⟩
    obtain ⟨F, hF, h0, h1, hint⟩ :=
      exists_interior_family (fun i t => P.mem_interior (σ i) t) h₁ h
    subst h1
    exact ⟨σ, F, hint, h₂, hF, h0, rfl⟩
  · rintro ⟨σ, F, h₁, h₂, hF, h0, rfl⟩
    exact ⟨F 1, h₁ 1, h₂, ⟨σ, F, hF, h0, rfl⟩, rfl⟩

/-- The orientation of a component is its direction, not its parametrization: if the components
of two pairs in one thickened surface differ by changes of parameter with positive derivative
which commute with the period, the pairs are isotopic. -/
theorem isIsotopic_of_reparam (P : SurfaceLink)
    (L : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n)
    (h₁ : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1)
    (h₂ : ∀ x : P.S × unitInterval, ∃ i t, L i t ∈ connectedComponent x)
    (φ : Fin P.n → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi)
    (h : ∀ i t, L i t = P.link i (φ i t)) : P.IsIsotopic (P.withLink L h₁ h₂) :=
  (isIsotopic_withLink_iff P L h₁ h₂).2
    (Knot.Link.isotopic_of_reparam φ hφ hpos hper h).equivalent

/-- Moving a link by an ambient isotopy gives an isotopic link: if `Φ u` is a smooth family of
diffeomorphisms of the thickened surface which starts at the identity, the link is isotopic to
its image under `Φ 1`. -/
theorem isIsotopic_of_ambient (P : SurfaceLink)
    (Φ : ℝ → (P.S × unitInterval) ≃ₘ⟮P.model.prod (𝓡∂ 1), P.model.prod (𝓡∂ 1)⟯
      (P.S × unitInterval))
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (P.model.prod (𝓡∂ 1))) (P.model.prod (𝓡∂ 1)) ∞
      fun p : ℝ × (P.S × unitInterval) => Φ p.1 p.2)
    (h0 : ∀ x, Φ 0 x = x)
    (L : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n)
    (h₁ : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1)
    (h₂ : ∀ x : P.S × unitInterval, ∃ i t, L i t ∈ connectedComponent x)
    (h : ∀ i t, L i t = Φ 1 (P.link i t)) : P.IsIsotopic (P.withLink L h₁ h₂) := by
  have h' : P.link.IsotopicB L := by
    refine ⟨fun u => P.link.mapDiffeo (Φ u), fun i => ?_, ?_, ?_⟩
    · exact hΦ.comp (contMDiff_fst.prodMk ((P.link.contMDiff i).comp contMDiff_snd))
    · apply Knot.Link.ext
      intro i t
      simp [h0]
    · apply Knot.Link.ext
      intro i t
      simp [h]
  exact (isIsotopic_withLink_iff P L h₁ h₂).2 h'.equivalent

/-- Isotopic links are carried onto each other: a homeomorphism of the thickened surface which
fixes both boundary surfaces pointwise takes the first link, point by point and with its
components relabelled, to the second. -/
theorem exists_homeomorph_of_isIsotopic (P : SurfaceLink)
    (L : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n)
    (h₁ : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1)
    (h₂ : ∀ x : P.S × unitInterval, ∃ i t, L i t ∈ connectedComponent x)
    (h : P.IsIsotopic (P.withLink L h₁ h₂)) :
    ∃ (σ : Equiv.Perm (Fin P.n)) (Φ : P.S × unitInterval ≃ₜ P.S × unitInterval),
      (∀ x, Φ (x, 0) = (x, 0)) ∧ (∀ x, Φ (x, 1) = (x, 1)) ∧
        ∀ i t, Φ (P.link (σ i) t) = L i t :=
  P.exists_perm_homeomorph_of_equivalent L h₁ ((isIsotopic_withLink_iff P L h₁ h₂).1 h)

/-- Isotopy of unoriented links, for which the components carry no direction, is isotopy of
oriented links after the reversal of some components. -/
theorem unorientedEquivalent_iff_exists_isIsotopic (P : SurfaceLink)
    (L : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n)
    (h₁ : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1)
    (h₂ : ∀ x : P.S × unitInterval, ∃ i t, L i t ∈ connectedComponent x) :
    P.link.UnorientedEquivalent L ↔
      ∃ ε : Fin P.n → Bool, (P.reorient ε).IsIsotopic (P.withLink L h₁ h₂) := by
  constructor
  · rintro ⟨σ, ε, h⟩
    rw [Knot.Link.reindex_reorient] at h
    exact ⟨fun i => ε (σ.symm i), L, h₁, h₂, ⟨σ, h⟩, rfl⟩
  · rintro ⟨ε, L', h₁', h₂', ⟨σ, h⟩, heq⟩
    have hL : L = L' := eq_of_heq (congr_arg_heq SurfaceLink.link heq)
    subst hL
    have key : ∀ τ : Equiv.Perm (Fin P.n), ((P.link.reorient ε).reindex τ).IsotopicB L →
        P.link.UnorientedEquivalent L := fun τ hτ => ⟨τ, fun i => ε (τ i), by
      rw [Knot.Link.reindex_reorient]
      simpa using hτ⟩
    exact key σ h

/-- Without directions a link is a subset of the thickened surface.  A smooth ambient isotopy
carries the link of `P`, as a subset, onto the link `L` if and only if the two are isotopic as
oriented links after the reversal of some components. -/
theorem exists_ambient_isotopy_iff_exists_isIsotopic (P : SurfaceLink)
    (L : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n)
    (h₁ : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1)
    (h₂ : ∀ x : P.S × unitInterval, ∃ i t, L i t ∈ connectedComponent x) :
    (∃ Φ : ℝ → (P.S × unitInterval) ≃ₘ⟮P.model.prod (𝓡∂ 1), P.model.prod (𝓡∂ 1)⟯
        (P.S × unitInterval),
      ContMDiff (𝓘(ℝ, ℝ).prod (P.model.prod (𝓡∂ 1))) (P.model.prod (𝓡∂ 1)) ∞
          (fun p : ℝ × (P.S × unitInterval) => Φ p.1 p.2) ∧
        (∀ x, Φ 0 x = x) ∧ Φ 1 '' P.link.carrier = L.carrier) ↔
      ∃ ε : Fin P.n → Bool, (P.reorient ε).IsIsotopic (P.withLink L h₁ h₂) := by
  constructor
  · rintro ⟨Φ, hΦ, h0, h⟩
    have hiso : P.link.IsotopicB (P.link.mapDiffeo (Φ 1)) :=
      ⟨fun u => P.link.mapDiffeo (Φ u),
        fun i => hΦ.comp (contMDiff_fst.prodMk ((P.link.contMDiff i).comp contMDiff_snd)),
        Knot.Link.ext fun i t => by simp [h0], rfl⟩
    obtain ⟨σ, ε, hσ⟩ := Knot.Link.unorientedEquivalent_of_carrier_eq_of_compactSpace
      (P.link.mapDiffeo (Φ 1)) L ((Knot.Link.carrier_mapDiffeo _ _).trans h)
    rw [Knot.Link.reindex_reorient] at hσ
    refine ⟨fun i => ε (σ.symm i), L, h₁, h₂, ⟨σ, ?_⟩, rfl⟩
    exact ((hiso.reorient _).reindex σ).trans hσ
  · rintro ⟨ε, L', h₁', h₂', h, heq⟩
    obtain rfl : L = L' := eq_of_heq (congr_arg_heq SurfaceLink.link heq)
    obtain ⟨Φ, hΦ, h0, h⟩ := exists_ambientIsotopy_carrier P (P.reorient ε).mem_interior h₁ h
    exact ⟨Φ, hΦ, fun x => by rw [h0]; rfl, (Knot.Link.carrier_reorient P.link ε).symm ▸ h⟩

end General

/-! ### Examples -/

section Examples

/-- The unknot in the thickened sphere at level one third. -/
noncomputable def lowUnknotSphere : SurfaceLink :=
  spherePair (unknotS2At third) (unknotS2At_mem_interior third_mem_Ioo)

/-- An isotopy that is not visible on the surface: lowering the unknot in the thickened sphere
from level one half to level one third. -/
theorem isIsotopic_unknotSphere_lowUnknotSphere : unknotSphere.IsIsotopic lowUnknotSphere :=
  ⟨unknotS2At third, unknotS2At_mem_interior third_mem_Ioo, lowUnknotSphere.meets,
    isotopic_unknotS2_unknotS2At_third.equivalent, rfl⟩

/-- The two unknots are different pairs: isotopy is more than equality. -/
theorem unknotSphere_ne_lowUnknotSphere : unknotSphere ≠ lowUnknotSphere := by
  intro h
  have h1 : ∀ P : SurfaceLink, P = lowUnknotSphere →
      ∀ (i : Fin P.n) (t : ℝ), P.height i t = ((third : unitInterval) : ℝ) := by
    rintro P rfl i t
    rfl
  have h2 := h1 unknotSphere h (0 : Fin 1) 0
  have h3 : unknotSphere.height (0 : Fin 1) 0 = ((half : unitInterval) : ℝ) := rfl
  rw [h3] at h2
  norm_num [half, third] at h2

/-- The longitude knot in the thickened torus, at level one half. -/
noncomputable def longitudeTorus : SurfaceLink :=
  torusPair torusLongitudeLink torusLongitudeLink_mem_interior

/-- The meridian knot and the longitude knot of the thickened torus are not isotopic: they wind
differently around the first circle factor. -/
theorem not_isIsotopic_meridianTorus_longitudeTorus :
    ¬ meridianTorus.IsIsotopic longitudeTorus := by
  rintro ⟨L, h₁, h₂, he, heq⟩
  have hL : torusLongitudeLink = L := eq_of_heq (congr_arg_heq SurfaceLink.link heq)
  exact not_equivalent_torusMeridianLink_torusLongitudeLink (hL ▸ he)

/-- On the torus, a simple closed curve which bounds a disc is not isotopic to the meridian, a
simple closed curve which does not: isotopy does not change the surface, and the two curves wind
differently around the first circle factor. -/
theorem not_isIsotopic_smallCircleTorus_meridianTorus :
    ¬ smallCircleTorus.IsIsotopic meridianTorus := by
  rintro ⟨L, h₁, h₂, he, heq⟩
  have hL : torusMeridianLink = L := eq_of_heq (congr_arg_heq SurfaceLink.link heq)
  exact not_equivalent_smallCircleLink_torusMeridianLink (hL ▸ he)

/-- On the torus let `D₁` be the small circle
`t ↦ (exp (i cos t), exp (i sin t))`, which is null-homotopic, and `D₂` the meridian, which is
not.  No continuous map `f` of the torus to itself, in particular no diffeomorphism, carries `D₁`
to a knot which is isotopic to `D₂`: a knot of the thickened torus whose projection is `f ∘ D₁` is
not isotopic to the meridian. -/
theorem not_isIsotopic_map_smallCircle_meridianTorus {f : Circle × Circle → Circle × Circle}
    (hf : Continuous f)
    (L : Knot.Link (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × unitInterval) 1)
    (h₁ : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1)
    (hL : ∀ t, (L 0 t).1 = f (Circle.exp (Real.cos t), Circle.exp (Real.sin t))) :
    ¬ (torusPair L h₁).IsIsotopic meridianTorus := by
  rintro ⟨L', h₁', h₂', he, heq⟩
  have hL' : torusMeridianLink = L' := eq_of_heq (congr_arg_heq SurfaceLink.link heq)
  exact not_equivalent_torusMeridianLink_of_map hf hL (hL' ▸ he).symm

/-- The meridian knot of the thickened torus with the opposite orientation. -/
noncomputable def reversedMeridianTorus : SurfaceLink :=
  torusPair torusMeridianLink.reverse fun i t => torusMeridianLink_mem_interior i (-t)

/-- Isotopy keeps the orientation of the link: the meridian knot is not isotopic to its
reverse. -/
theorem not_isIsotopic_meridianTorus_reversedMeridianTorus :
    ¬ meridianTorus.IsIsotopic reversedMeridianTorus := by
  rintro ⟨L, h₁, h₂, he, heq⟩
  have hL : torusMeridianLink.reverse = L := eq_of_heq (congr_arg_heq SurfaceLink.link heq)
  exact not_equivalent_torusMeridianLink_reverse (hL ▸ he)

/-- The virtual Hopf link with its two components listed in the other order. -/
noncomputable def swappedHopfTorus : SurfaceLink :=
  torusPair (virtualHopf.reindex (Equiv.swap 0 1)) fun i t =>
    virtualHopf_mem_interior (Equiv.swap 0 1 i) t

/-- Isotopy forgets the numbering of the components: the virtual Hopf link is isotopic to itself
with the components exchanged, although no isotopy moves the meridian to the longitude. -/
theorem isIsotopic_virtualHopfTorus_swappedHopfTorus :
    virtualHopfTorus.IsIsotopic swappedHopfTorus :=
  ⟨virtualHopf.reindex (Equiv.swap 0 1),
    fun i t => virtualHopf_mem_interior (Equiv.swap 0 1 i) t, swappedHopfTorus.meets,
    Knot.Link.equivalent_reindex _ _, rfl⟩

/-- The Hopf link in the thickened sphere: the circles `t ↦ (cos t, sin t, 0)` and
`t ↦ (1 + cos t, 0, sin t)` of `ℝ³`, in the polar coordinates around the point `q = (0, 10, 0)`
in which a point `y` with `8 < ‖y - q‖ < 12` is the point
`((y - q) / ‖y - q‖, (‖y - q‖ - 8) / 4)` of the thickened sphere. -/
noncomputable def hopfSphere : SurfaceLink :=
  spherePair hopfS2 hopfS2_mem_interior

/-- Isotopy sees how the components are linked, not only how they wind around the surface: the
Hopf link of the thickened sphere is not isotopic to the two stacked equators.  The Gauss linking
integral of the two components, computed in the shell of `ℝ³` which the thickened sphere is, does
not change under isotopy; it is `-4π` for the Hopf link and `0` for the stacked equators. -/
theorem not_isIsotopic_hopfSphere_stackedSphere : ¬ hopfSphere.IsIsotopic stackedSphere := by
  rintro ⟨L, h₁, h₂, he, heq⟩
  have hL : stackedS2 = L := eq_of_heq (congr_arg_heq SurfaceLink.link heq)
  exact not_equivalent_hopfS2_stackedS2 (hL ▸ he)

/-- General position in an example: the two stacked equators of the thickened sphere, whose
projection is not regular, are isotopic to a link whose projection is regular. -/
theorem exists_isIsotopic_isRegular_stackedSphere :
    ¬ stackedSphere.IsRegular ∧ ∃ Q : SurfaceLink, stackedSphere.IsIsotopic Q ∧ Q.IsRegular :=
  ⟨not_isRegular_stackedSphere, spreadSphere,
    ⟨spreadS2 1, spreadS2_mem_interior 1, spreadSphere.meets,
      isotopic_stackedS2_spreadS2.equivalent, rfl⟩, isRegular_spreadSphere⟩

/-- A great circle of the sphere through `(1, 0, 0)`, turned by the angle `π u` about the first
axis: at `u = 0` the equator, at `u = 1` the equator run backwards. -/
noncomputable def turnedEquatorAux (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos t, Real.cos (Real.pi * u) * Real.sin t, Real.sin (Real.pi * u) * Real.sin t]

/-- The turned great circles lie on the unit sphere. -/
theorem turnedEquatorAux_mem (u t : ℝ) :
    turnedEquatorAux u t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [turnedEquatorAux, Real.norm_eq_abs, sq_abs]
  simp
  nlinarith [Real.sin_sq_add_cos_sq t, Real.sin_sq_add_cos_sq (Real.pi * u)]

/-- The turned great circles depend smoothly on the angle and on the parameter. -/
theorem contDiff_turnedEquatorAux :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => turnedEquatorAux p.1 p.2 := by
  rw [contDiff_euclidean]
  intro k
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.pi * p.1 := contDiff_const.mul contDiff_fst
  fin_cases k
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos p.2
    exact Real.contDiff_cos.comp contDiff_snd
  · simpa [turnedEquatorAux] using
      (Real.contDiff_cos.comp hu).mul (Real.contDiff_sin.comp contDiff_snd)
  · simpa [turnedEquatorAux] using
      (Real.contDiff_sin.comp hu).mul (Real.contDiff_sin.comp contDiff_snd)

/-- A turned great circle as a curve on the sphere. -/
noncomputable def turnedEquator (u t : ℝ) : S2 :=
  ⟨turnedEquatorAux u t, turnedEquatorAux_mem u t⟩

/-- A turned great circle is a smooth curve. -/
theorem contMDiff_turnedEquator (u : ℝ) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (turnedEquator u) :=
  (contDiff_turnedEquatorAux.comp (contDiff_const.prodMk contDiff_id)).contMDiff.codRestrict_sphere _

/-- Two parameters of a turned great circle with the same image differ by a multiple of `2π`. -/
theorem turnedEquator_inj {u s t : ℝ} (h : turnedEquator u s = turnedEquator u t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h' : turnedEquatorAux u s = turnedEquatorAux u t := congrArg Subtype.val h
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h'
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h'
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h'
  simp [turnedEquatorAux] at e0 e1 e2
  refine exists_int_of_cos_eq_of_sin_eq e0 ?_
  have hs := Real.sin_sq_add_cos_sq (Real.pi * u)
  grind

/-- The differential of a turned great circle vanishes nowhere. -/
theorem mfderiv_turnedEquator_ne_zero (u t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (turnedEquator u) t ≠ 0 := by
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj 0)) +
      (Complex.ofRealCLM.comp (Real.cos (Real.pi * u) • EuclideanSpace.proj 1 +
        Real.sin (Real.pi * u) • EuclideanSpace.proj 2)).smulRight Complex.I
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x : S2 => A (x : EuclideanSpace ℝ (Fin 3))) :=
    A.contDiff.contMDiff.comp contMDiff_coe_sphere
  refine mfderiv_ne_zero_of_comp (g := fun x : S2 => A (x : EuclideanSpace ℝ (Fin 3)))
    (I' := 𝓘(ℝ, ℂ)) ((hg.mdifferentiable hn) _)
    (((contMDiff_turnedEquator u).mdifferentiable hn) t) ?_
  have h1 : (fun x : S2 => A (x : EuclideanSpace ℝ (Fin 3))) ∘ turnedEquator u
      = fun s : ℝ => ((1 : ℝ) : ℂ) * Complex.exp (s * Complex.I) := by
    funext s
    have hs := Real.sin_sq_add_cos_sq (Real.pi * u)
    apply Complex.ext <;>
      simp [A, turnedEquator, turnedEquatorAux, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, -Complex.ofReal_cos, -Complex.ofReal_sin]
    grind
  rw [h1]
  refine mfderiv_ne_zero_of_hasDerivAt (hasDerivAt_mul_exp 1 t) ?_
  simp

/-- The turned great circles at level one half, as knots in the thickened sphere. -/
noncomputable def turnedUnknot (u : ℝ) :
    Knot.Link ((𝓡 2).prod (𝓡∂ 1)) (S2 × unitInterval) 1 :=
  shadowLink (fun _ => turnedEquator u) (fun _ _ => half)
    (fun _ => contMDiff_turnedEquator u) (fun _ => contMDiff_const)
    (fun _ t => Subtype.ext (by simp [turnedEquator, turnedEquatorAux])) (fun _ _ => rfl)
    (fun _ t => Or.inl (mfderiv_turnedEquator_ne_zero u t))
    (fun i j _ _ h _ => ⟨Subsingleton.elim i j, turnedEquator_inj h⟩)

/-- The unknot in the thickened sphere with the opposite orientation. -/
noncomputable def reversedUnknotSphere : SurfaceLink :=
  spherePair unknotS2.reverse fun i t => unknotS2_mem_interior i (-t)

/-- A reversed component may still give an isotopic oriented link: a half turn of the sphere
about an axis in the plane of the equator moves the unknot to its reverse.  On the torus the
meridian is not isotopic to its reverse. -/
theorem isIsotopic_unknotSphere_reversedUnknotSphere :
    unknotSphere.IsIsotopic reversedUnknotSphere := by
  have hF : Knot.Link.IsSmoothFamily turnedUnknot := fun i =>
    (Manifold.contMDiff_sphere_prod_of_contDiff contDiff_turnedEquatorAux
      (fun p => turnedEquatorAux_mem p.1 p.2)).prodMk contMDiff_const
  have h := Knot.Link.isotopic_of_isSmoothFamily hF 0 1
  have h0 : turnedUnknot 0 = unknotS2 := by
    apply Knot.Link.ext
    intro i t
    refine Prod.ext (Subtype.ext ?_) rfl
    show turnedEquatorAux 0 t = latitudeAux 1 0 t
    simp [turnedEquatorAux, latitudeAux]
  have h1 : turnedUnknot 1 = unknotS2.reverse := by
    apply Knot.Link.ext
    intro i t
    refine Prod.ext (Subtype.ext ?_) rfl
    show turnedEquatorAux 1 t = latitudeAux 1 0 (-t)
    simp [turnedEquatorAux, latitudeAux]
  rw [h0, h1] at h
  exact ⟨unknotS2.reverse, fun i t => unknotS2_mem_interior i (-t), reversedUnknotSphere.meets,
    h.equivalent, rfl⟩

end Examples

end Sanity

end SurfaceIsotopy

end Virtual
