import Canon.Other.Proofs.Lemmas.Algebra.MaslovIndex
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.InteriorWinding
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ClopenPart
import Canon.Other.Proofs.TQFT.CornerBordism.SignatureBordism

/-!
# Lagrangians of composite surfaces

The classes of a composite surface that restrict into given Lagrangians of the two pieces form a
Lagrangian, and it splits over the components when the given ones do.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

namespace Bordism

variable {X Y Z : ClosedOrientedManifold 1} (W : Bordism X Y) (V : Bordism Y Z)

/-- The interior classes of a composite that restrict into given interior classes of the two
pieces. -/
def gluedClasses (L : Submodule ℝ W.interiorCohomology) (L' : Submodule ℝ V.interiorCohomology) :
    Submodule ℝ (W.comp V).interiorCohomology :=
  ((L.map W.interiorCohomology.subtype).comap (RealFirstCohomology.map (W.compLeft V)) ⊓
    (L'.map V.interiorCohomology.subtype).comap (RealFirstCohomology.map (W.compRight V))).comap
      (W.comp V).interiorCohomology.subtype

variable {W V} {L : Submodule ℝ W.interiorCohomology} {L' : Submodule ℝ V.interiorCohomology}

theorem mem_gluedClasses {u : (W.comp V).interiorCohomology} :
    u ∈ W.gluedClasses V L L' ↔
      (∃ p ∈ L, (p : RealFirstCohomology W.carrier) = RealFirstCohomology.map (W.compLeft V) u.1) ∧
        ∃ q ∈ L', (q : RealFirstCohomology V.carrier) =
          RealFirstCohomology.map (W.compRight V) u.1 := by
  simp [gluedClasses, Submodule.mem_inf]

/-- Interior classes of the two pieces come from an interior class of the composite. -/
theorem exists_glued_interior (p : W.interiorCohomology) (q : V.interiorCohomology) :
    ∃ w : (W.comp V).interiorCohomology,
      RealFirstCohomology.map (W.compLeft V) w.1 = p.1 ∧
        RealFirstCohomology.map (W.compRight V) w.1 = q.1 := by
  obtain ⟨w, el, er⟩ : ∃ w : RealFirstCohomology (W.comp V).carrier,
      RealFirstCohomology.map (W.compLeft V) w = p.1 ∧
        RealFirstCohomology.map (W.compRight V) w = q.1 := by
    obtain ⟨w, hw₁, hw₂⟩ := (W.gluing V).exists_hom_extension p.1 q.1 (FiniteGauge.outInclusion W)
      (FiniteGauge.inInclusion V) (fun _ ↦ rfl) (fun _ ↦ rfl) fun y ↦ by
        have e₁ := DFunLike.congr_fun
          (show RealFirstCohomology.map (FiniteGauge.outInclusion W) p.1 = 0 by
          rw [show FiniteGauge.outInclusion W = W.boundaryInclusion.comp inrMap from rfl,
            ← RealFirstCohomology.map_map,
            show RealFirstCohomology.map W.boundaryInclusion p.1 = 0 from p.2, map_zero]) y
        have e₂ := DFunLike.congr_fun
          (show RealFirstCohomology.map (FiniteGauge.inInclusion V) q.1 = 0 by
          rw [show FiniteGauge.inInclusion V = V.boundaryInclusion.comp inlMap from rfl,
            ← RealFirstCohomology.map_map,
            show RealFirstCohomology.map V.boundaryInclusion q.1 = 0 from q.2, map_zero]) y
        exact e₁.trans e₂.symm
    exact ⟨w, AddMonoidHom.ext hw₁, AddMonoidHom.ext hw₂⟩
  have hw : w ∈ (W.comp V).interiorCohomology := by
    rw [mem_interiorCohomology]
    refine RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap ?_ ?_ <;>
      rw [map_zero, RealFirstCohomology.map_map]
    · rw [show (W.comp V).boundaryInclusion.comp inlMap =
        (W.compLeft V).comp (W.boundaryInclusion.comp inlMap) from rfl,
        ← RealFirstCohomology.map_map, el, ← RealFirstCohomology.map_map,
        show RealFirstCohomology.map W.boundaryInclusion p.1 = 0 from p.2, map_zero]
    · rw [show (W.comp V).boundaryInclusion.comp inrMap =
        (W.compRight V).comp (V.boundaryInclusion.comp inrMap) from rfl,
        ← RealFirstCohomology.map_map, er, ← RealFirstCohomology.map_map,
        show RealFirstCohomology.map V.boundaryInclusion q.1 = 0 from q.2, map_zero]
  exact ⟨⟨w, hw⟩, el, er⟩

open FiniteGauge (inInclusion outInclusion) in
/-- The glued classes of two Lagrangians form a Lagrangian. -/
theorem isLagrangian_gluedClasses
    (hL : IsLagrangian (V := W.interiorCohomology) W.interiorCupForm L)
    (hL' : IsLagrangian (V := V.interiorCohomology) V.interiorCupForm L') :
    IsLagrangian (V := (W.comp V).interiorCohomology) (W.comp V).interiorCupForm
      (W.gluedClasses V L L') := by
  refine le_antisymm (fun v hv ↦ ?_) fun v hv u hu ↦ ?_
  swap
  · obtain ⟨⟨p, hp, ep⟩, p', hp', ep'⟩ := mem_gluedClasses.1 hu
    obtain ⟨⟨q, hq, eq⟩, q', hq', eq'⟩ := mem_gluedClasses.1 hv
    show (W.comp V).interiorCupForm u v = 0
    rw [interiorCupForm_comp W V ep.symm eq.symm ep'.symm eq'.symm, hL.apply_eq_zero hp hq,
      hL'.apply_eq_zero hp' hq', add_zero]
  have hmid := W.map_middle_eq_zero_of_orthogonal V (v := v) fun w h₁ h₂ ↦
    hv w (mem_gluedClasses.2 ⟨⟨0, L.zero_mem, h₁.symm⟩, 0, L'.zero_mem, h₂.symm⟩)
  have hW : RealFirstCohomology.map (W.compLeft V) v.1 ∈ W.interiorCohomology := by
    rw [mem_interiorCohomology, RealFirstCohomology.map_map]
    refine RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap ?_ ?_ <;>
      rw [map_zero, RealFirstCohomology.map_map]
    · rw [show ((W.compLeft V).comp W.boundaryInclusion).comp inlMap =
        (W.comp V).boundaryInclusion.comp inlMap from rfl, ← RealFirstCohomology.map_map,
        show RealFirstCohomology.map (W.comp V).boundaryInclusion v.1 = 0 from v.2, map_zero]
    · exact hmid
  have hV : RealFirstCohomology.map (W.compRight V) v.1 ∈ V.interiorCohomology := by
    rw [mem_interiorCohomology, RealFirstCohomology.map_map]
    refine RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap ?_ ?_ <;>
      rw [map_zero, RealFirstCohomology.map_map]
    · rw [show ((W.compRight V).comp V.boundaryInclusion).comp inlMap =
        (W.compRight V).comp (inInclusion V) from rfl, ← compLeft_outInclusion]
      exact hmid
    · rw [show ((W.compRight V).comp V.boundaryInclusion).comp inrMap =
        (W.comp V).boundaryInclusion.comp inrMap from rfl, ← RealFirstCohomology.map_map,
        show RealFirstCohomology.map (W.comp V).boundaryInclusion v.1 = 0 from v.2, map_zero]
  have hext : ∀ (p : W.interiorCohomology) (q : V.interiorCohomology), p ∈ L → q ∈ L' →
      W.interiorCupForm p ⟨_, hW⟩ + V.interiorCupForm q ⟨_, hV⟩ = 0 := fun p q hp hq ↦ by
    obtain ⟨w, el, er⟩ := exists_glued_interior p q
    have := hv w (mem_gluedClasses.2 ⟨⟨p, hp, el.symm⟩, q, hq, er.symm⟩)
    exact (interiorCupForm_comp W V (u := w) (v := v) (q := ⟨_, hW⟩) (q' := ⟨_, hV⟩)
      el rfl er rfl).symm.trans this
  refine mem_gluedClasses.2 ⟨⟨⟨_, hW⟩, ?_, rfl⟩, ⟨_, hV⟩, ?_, rfl⟩
  · exact hL.le fun p hp ↦ by simpa using hext p 0 hp L'.zero_mem
  · exact hL'.le fun q hq ↦ by simpa using hext 0 q L.zero_mem hq

end Bordism

namespace SignatureBordism

variable {X Y : ClosedOrientedManifold 1} (A : SignatureBordism X Y)

/-- The part over a union of components of a class in the Lagrangian lies in it. -/
theorem exists_clopenPart_mem {s : Set A.bordism.carrier} (hs : IsClopen s)
    {p : A.bordism.interiorCohomology} (hp : p ∈ A.lagrangian) :
    ∃ q ∈ A.lagrangian, (q : RealFirstCohomology A.bordism.carrier) =
      clopenPart hs (p : RealFirstCohomology A.bordism.carrier) := by
  obtain ⟨a, ⟨ha, ha'⟩, b, ⟨-, hb'⟩, rfl⟩ := Submodule.mem_sup.1 (A.le_split s hs hp)
  rw [SetLike.mem_coe, Bordism.mem_supportedClasses] at ha' hb'
  have hbs : ∀ t, t = sᶜᶜ → RealFirstCohomology.map (subtypeInclusion (X := A.bordism.carrier) t)
      (b : RealFirstCohomology A.bordism.carrier) = 0 := by
    rintro _ rfl
    exact hb'
  refine ⟨a, ha, ?_⟩
  rw [Submodule.coe_add, map_add,
    show clopenPart hs (b : RealFirstCohomology A.bordism.carrier) = 0 from
      clopenPart_eq_zero hs (hbs s (compl_compl s).symm), add_zero]
  have h := clopenPart_add_clopenPart_compl hs (a : RealFirstCohomology A.bordism.carrier)
  rw [clopenPart_eq_zero hs.compl ha', add_zero] at h
  exact h.symm

end SignatureBordism

namespace Bordism

variable {X Y Z : ClosedOrientedManifold 1} {W : Bordism X Y} {V : Bordism Y Z}
  {L : Submodule ℝ W.interiorCohomology} {L' : Submodule ℝ V.interiorCohomology}

/-- The glued classes split over unions of components when the given ones do. -/
theorem gluedClasses_le_split
    (hL : ∀ {t : Set W.carrier} (ht : IsClopen t) {p : W.interiorCohomology}, p ∈ L →
      ∃ q ∈ L, (q : RealFirstCohomology W.carrier) =
        clopenPart ht (p : RealFirstCohomology W.carrier))
    (hL' : ∀ {t : Set V.carrier} (ht : IsClopen t) {p : V.interiorCohomology}, p ∈ L' →
      ∃ q ∈ L', (q : RealFirstCohomology V.carrier) =
        clopenPart ht (p : RealFirstCohomology V.carrier))
    {s : Set (W.comp V).carrier} (hs : IsClopen s) :
    W.gluedClasses V L L' ≤ (W.gluedClasses V L L' ⊓ (W.comp V).supportedClasses s) ⊔
      (W.gluedClasses V L L' ⊓ (W.comp V).supportedClasses sᶜ) := by
  intro u hu
  obtain ⟨⟨p, hp, ep⟩, q, hq, eq⟩ := mem_gluedClasses.1 hu
  have key : ∀ t (ht : IsClopen t), ∃ w ∈ W.gluedClasses V L L' ⊓ (W.comp V).supportedClasses t,
      (w : RealFirstCohomology (W.comp V).carrier) = clopenPart ht u.1 := by
    intro t ht
    have hw : clopenPart ht u.1 ∈ (W.comp V).interiorCohomology := by
      rw [mem_interiorCohomology, map_clopenPart,
        show RealFirstCohomology.map (W.comp V).boundaryInclusion u.1 = 0 from u.2, map_zero]
    refine ⟨⟨_, hw⟩, ⟨mem_gluedClasses.2 ?_, map_compl_clopenPart ht _⟩, rfl⟩
    obtain ⟨p', hp', ep'⟩ := hL (ht.preimage (W.compLeft V).continuous) hp
    obtain ⟨q', hq', eq'⟩ := hL' (ht.preimage (W.compRight V).continuous) hq
    exact ⟨⟨p', hp', by rw [ep', ep, map_clopenPart]⟩, q', hq', by rw [eq', eq, map_clopenPart]⟩
  obtain ⟨a, ha, ea⟩ := key s hs
  obtain ⟨b, hb, eb⟩ := key sᶜ hs.compl
  refine Submodule.mem_sup.2 ⟨a, ha, b, hb, Subtype.ext ?_⟩
  rw [Submodule.coe_add, ea, eb, clopenPart_add_clopenPart_compl]

end Bordism

end Canon

end
