import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.GluingMap
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.CollarPush
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.HorizontalAssoc
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.HorizontalReparam
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureReparam
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.UnitIso
import Canon.Other.Proofs.TQFT.CornerBordism.SignatureBordismComp

/-!
# The canonical diffeomorphisms match the Lagrangians

Reassociation, absorption of cylinders and gluing of two diffeomorphisms carry glued classes to
glued classes.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

open Canon.Manifold

variable {X Y Z U : ClosedOrientedManifold 1}

namespace Bordism

variable (W : Bordism X Y) (V : Bordism Y Z)

/-- A class of a composite whose restrictions to the pieces are interior is interior. -/
theorem mem_interiorCohomology_comp {w : RealFirstCohomology (W.comp V).carrier}
    (hl : RealFirstCohomology.map (W.compLeft V) w ∈ W.interiorCohomology)
    (hr : RealFirstCohomology.map (W.compRight V) w ∈ V.interiorCohomology) :
    w ∈ (W.comp V).interiorCohomology := by
  rw [mem_interiorCohomology]
  refine RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap ?_ ?_ <;>
    rw [map_zero, RealFirstCohomology.map_map]
  · rw [show (W.comp V).boundaryInclusion.comp inlMap =
      (W.compLeft V).comp (W.boundaryInclusion.comp inlMap) from rfl,
      ← RealFirstCohomology.map_map, ← RealFirstCohomology.map_map,
      show RealFirstCohomology.map W.boundaryInclusion _ = 0 from hl, map_zero]
  · rw [show (W.comp V).boundaryInclusion.comp inrMap =
      (W.compRight V).comp (V.boundaryInclusion.comp inrMap) from rfl,
      ← RealFirstCohomology.map_map, ← RealFirstCohomology.map_map,
      show RealFirstCohomology.map V.boundaryInclusion _ = 0 from hr, map_zero]

open FiniteGauge (inInclusion outInclusion) in
/-- If the restriction of an interior class to the second piece is interior, so is that to the
first. -/
theorem map_compLeft_mem_interiorCohomology (u : (W.comp V).interiorCohomology)
    (hr : RealFirstCohomology.map (W.compRight V) u.1 ∈ V.interiorCohomology) :
    RealFirstCohomology.map (W.compLeft V) u.1 ∈ W.interiorCohomology := by
  rw [mem_interiorCohomology]
  refine RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap ?_ ?_ <;>
    rw [map_zero, RealFirstCohomology.map_map, RealFirstCohomology.map_map]
  · rw [show ((W.compLeft V).comp (W.boundaryInclusion.comp inlMap)) =
      (W.comp V).boundaryInclusion.comp inlMap from rfl, ← RealFirstCohomology.map_map,
      show RealFirstCohomology.map (W.comp V).boundaryInclusion u.1 = 0 from u.2, map_zero]
  · rw [show (W.compLeft V).comp (W.boundaryInclusion.comp inrMap) =
      (W.compRight V).comp (V.boundaryInclusion.comp inlMap) from compLeft_outInclusion W V,
      ← RealFirstCohomology.map_map, ← RealFirstCohomology.map_map,
      show RealFirstCohomology.map V.boundaryInclusion _ = 0 from hr, map_zero]

open FiniteGauge (inInclusion outInclusion) in
/-- If the restriction of an interior class to the first piece is interior, so is that to the
second. -/
theorem map_compRight_mem_interiorCohomology (u : (W.comp V).interiorCohomology)
    (hl : RealFirstCohomology.map (W.compLeft V) u.1 ∈ W.interiorCohomology) :
    RealFirstCohomology.map (W.compRight V) u.1 ∈ V.interiorCohomology := by
  rw [mem_interiorCohomology]
  refine RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap ?_ ?_ <;>
    rw [map_zero, RealFirstCohomology.map_map, RealFirstCohomology.map_map]
  · rw [show (W.compRight V).comp (V.boundaryInclusion.comp inlMap) =
      (W.compLeft V).comp (W.boundaryInclusion.comp inrMap) from (compLeft_outInclusion W V).symm,
      ← RealFirstCohomology.map_map, ← RealFirstCohomology.map_map,
      show RealFirstCohomology.map W.boundaryInclusion _ = 0 from hl, map_zero]
  · rw [show (W.compRight V).comp (V.boundaryInclusion.comp inrMap) =
      (W.comp V).boundaryInclusion.comp inrMap from rfl, ← RealFirstCohomology.map_map,
      show RealFirstCohomology.map (W.comp V).boundaryInclusion u.1 = 0 from u.2, map_zero]

/-- Restricted to the surface, the classes pulled back along absorbing a cylinder at the source
are the classes. -/
theorem map_compRight_leftUnit (W : Bordism X Y) (w : RealFirstCohomology W.carrier) :
    RealFirstCohomology.map (X.idCylinder.compRight W) (RealFirstCohomology.map
      (⟨(Bordism.Iso.leftUnit W).toDiffeomorph, (Bordism.Iso.leftUnit W).toDiffeomorph.continuous⟩ :
        C((X.idCylinder.comp W).carrier, W.carrier)) w) = w := by
  let φ := Bordism.Iso.leftUnit W
  let R := X.idCylinder.compRight W
  let g : C(W.carrier, W.carrier) :=
    (⟨φ.toDiffeomorph, φ.toDiffeomorph.continuous⟩ :
      C((X.idCylinder.comp W).carrier, W.carrier)).comp R
  have hh : g.Homotopic (ContinuousMap.id W.carrier) := by
    refine homotopic_id_of_collarPush W.isOpenEmbedding_inCollar (f := stretch)
      contDiff_stretch.continuous (a := 5) (fun s hs ↦ stretch_of_ge hs) g (fun x r ↦ ?_)
      fun w hw ↦ Bordism.Iso.leftUnit_inr W fun h ↦ hw (image_subset_range _ _ h)
    have h1 : 1 ≤ stretch (halfLineCoord r) := by
      have := strictMono_stretch.monotone (halfLineCoord_nonneg r)
      rwa [stretch_of_le zero_le_one, zero_add] at this
    refine φ.toDiffeomorph.eq_symm_apply.1 (Eq.symm ?_)
    refine ((X.idCylinder.gluing W).absorbMap_collar₂_of_one_le rfl (y := x)
      (r := halfLineMk (stretch (halfLineCoord r)))
      (by rwa [halfLineCoord_mk, max_eq_left (zero_le_one.trans h1)])).trans ?_
    refine congrArg (fun s ↦ (X.idCylinder.gluing W).inr (W.inCollar (x, s))) ?_
    rw [halfLineCoord_mk, max_eq_left (zero_le_one.trans h1), ← coe_stretchDiffeomorph,
      stretchDiffeomorph.symm_apply_apply, halfLineMk_coord]
  rw [RealFirstCohomology.map_map]
  exact (RealFirstCohomology.map_eq_of_homotopic hh w).trans (RealFirstCohomology.map_id_apply _)

/-- Restricted to the surface, the classes pulled back along absorbing a cylinder at the target
are the classes. -/
theorem map_compLeft_rightUnit (W : Bordism X Y) (w : RealFirstCohomology W.carrier) :
    RealFirstCohomology.map (W.compLeft Y.idCylinder) (RealFirstCohomology.map
      (⟨(Bordism.Iso.rightUnit W).toDiffeomorph,
        (Bordism.Iso.rightUnit W).toDiffeomorph.continuous⟩ :
        C((W.comp Y.idCylinder).carrier, W.carrier)) w) = w := by
  let φ := Bordism.Iso.rightUnit W
  let L := W.compLeft Y.idCylinder
  let g : C(W.carrier, W.carrier) :=
    (⟨φ.toDiffeomorph, φ.toDiffeomorph.continuous⟩ :
      C((W.comp Y.idCylinder).carrier, W.carrier)).comp L
  have hh : g.Homotopic (ContinuousMap.id W.carrier) := by
    refine homotopic_id_of_collarPush W.isOpenEmbedding_outCollar (f := stretch)
      contDiff_stretch.continuous (a := 5) (fun s hs ↦ stretch_of_ge hs) g (fun y r ↦ ?_)
      fun w hw ↦ Bordism.Iso.rightUnit_inl W fun h ↦ hw (image_subset_range _ _ h)
    have h1 : 1 ≤ stretch (halfLineCoord r) := by
      have := strictMono_stretch.monotone (halfLineCoord_nonneg r)
      rwa [stretch_of_le zero_le_one, zero_add] at this
    refine φ.toDiffeomorph.eq_symm_apply.1 (Eq.symm ?_)
    refine ((W.gluing Y.idCylinder).absorbMap_collar₁_of_one_le rfl (y := y)
      (r := halfLineMk (stretch (halfLineCoord r)))
      (by rwa [halfLineCoord_mk, max_eq_left (zero_le_one.trans h1)])).trans ?_
    refine congrArg (fun s ↦ (W.gluing Y.idCylinder).inl (W.outCollar (y, s))) ?_
    rw [halfLineCoord_mk, max_eq_left (zero_le_one.trans h1), ← coe_stretchDiffeomorph,
      stretchDiffeomorph.symm_apply_apply, halfLineMk_coord]
  rw [RealFirstCohomology.map_map]
  exact (RealFirstCohomology.map_eq_of_homotopic hh w).trans (RealFirstCohomology.map_id_apply _)

end Bordism

namespace SignatureCornerBordism

/-- Reassociation matches the Lagrangians. -/
theorem matchesLagrangians_assoc (A : SignatureBordism X Y) (B : SignatureBordism Y Z)
    (C : SignatureBordism Z U) :
    MatchesLagrangians ((A.comp B).comp C) (A.comp (B.comp C))
      (Bordism.Iso.assoc A.bordism B.bordism C.bordism) := fun v ↦ by
  let φ := Bordism.Iso.assoc A.bordism B.bordism C.bordism
  let F : C(((A.bordism.comp B.bordism).comp C.bordism).carrier,
      (A.bordism.comp (B.bordism.comp C.bordism)).carrier) :=
    ⟨φ.toDiffeomorph, φ.toDiffeomorph.continuous⟩
  let L₁ := A.bordism.compLeft B.bordism
  let R₁ := A.bordism.compRight B.bordism
  let L := (A.bordism.comp B.bordism).compLeft C.bordism
  let R := (A.bordism.comp B.bordism).compRight C.bordism
  let L₂ := B.bordism.compLeft C.bordism
  let R₂ := B.bordism.compRight C.bordism
  let L' := A.bordism.compLeft (B.bordism.comp C.bordism)
  let R' := A.bordism.compRight (B.bordism.comp C.bordism)
  let u := RealFirstCohomology.map F v.1
  have ea : RealFirstCohomology.map L₁ (RealFirstCohomology.map L u) =
      RealFirstCohomology.map L' v.1 :=
    (RealFirstCohomology.map_map L L₁ _).trans (RealFirstCohomology.map_map F (L.comp L₁) _)
  have eb : RealFirstCohomology.map R₁ (RealFirstCohomology.map L u) =
      RealFirstCohomology.map L₂ (RealFirstCohomology.map R' v.1) :=
    ((RealFirstCohomology.map_map L R₁ _).trans (RealFirstCohomology.map_map F (L.comp R₁) _)).trans
      (RealFirstCohomology.map_map R' L₂ _).symm
  have ec : RealFirstCohomology.map R u =
      RealFirstCohomology.map R₂ (RealFirstCohomology.map R' v.1) :=
    (RealFirstCohomology.map_map F R _).trans (RealFirstCohomology.map_map R' R₂ _).symm
  show φ.interiorMap v ∈ (A.bordism.comp B.bordism).gluedClasses C.bordism
      (A.bordism.gluedClasses B.bordism A.lagrangian B.lagrangian) C.lagrangian ↔
    v ∈ A.bordism.gluedClasses (B.bordism.comp C.bordism) A.lagrangian
      (B.bordism.gluedClasses C.bordism B.lagrangian C.lagrangian)
  simp only [Bordism.mem_gluedClasses]
  constructor
  · rintro ⟨⟨p, ⟨⟨a, ha, e₁⟩, b, hb, e₂⟩, e⟩, c, hc, e₃⟩
    have eA : a.1 = RealFirstCohomology.map L' v.1 :=
      e₁.trans ((congrArg (RealFirstCohomology.map L₁) e).trans ea)
    have eB : b.1 = RealFirstCohomology.map L₂ (RealFirstCohomology.map R' v.1) :=
      e₂.trans ((congrArg (RealFirstCohomology.map R₁) e).trans eb)
    have eC : c.1 = RealFirstCohomology.map R₂ (RealFirstCohomology.map R' v.1) := e₃.trans ec
    exact ⟨⟨a, ha, eA⟩, ⟨_, A.bordism.map_compRight_mem_interiorCohomology
      (B.bordism.comp C.bordism) v (eA ▸ a.2)⟩, ⟨⟨b, hb, eB⟩, c, hc, eC⟩, rfl⟩
  · rintro ⟨⟨a, ha, eA⟩, w, ⟨⟨b, hb, e₂⟩, c, hc, e₃⟩, e⟩
    have eA' : a.1 = RealFirstCohomology.map L₁ (RealFirstCohomology.map L u) :=
      eA.trans ea.symm
    have eB : b.1 = RealFirstCohomology.map R₁ (RealFirstCohomology.map L u) :=
      e₂.trans ((congrArg (RealFirstCohomology.map L₂) e).trans eb.symm)
    exact ⟨⟨⟨RealFirstCohomology.map L u, A.bordism.mem_interiorCohomology_comp B.bordism
      (eA' ▸ a.2) (eB ▸ b.2)⟩, ⟨⟨a, ha, eA'⟩, b, hb, eB⟩, rfl⟩, c, hc,
      e₃.trans ((congrArg (RealFirstCohomology.map R₂) e).trans ec.symm)⟩

variable {A A' : SignatureBordism X Y} {B B' : SignatureBordism Y Z}

/-- Diffeomorphisms that match the Lagrangians glue to one that does. -/
theorem MatchesLagrangians.comp {φ : Bordism.Iso A.bordism A'.bordism}
    {ψ : Bordism.Iso B.bordism B'.bordism} (hφ : MatchesLagrangians A A' φ)
    (hψ : MatchesLagrangians B B' ψ) :
    MatchesLagrangians (A.comp B) (A'.comp B') (φ.comp ψ) := fun v ↦ by
  let F : C((A.bordism.comp B.bordism).carrier, (A'.bordism.comp B'.bordism).carrier) :=
    ⟨(φ.comp ψ).toDiffeomorph, (φ.comp ψ).toDiffeomorph.continuous⟩
  let f : C(A.bordism.carrier, A'.bordism.carrier) :=
    ⟨φ.toDiffeomorph, φ.toDiffeomorph.continuous⟩
  let g : C(B.bordism.carrier, B'.bordism.carrier) :=
    ⟨ψ.toDiffeomorph, ψ.toDiffeomorph.continuous⟩
  let f' : C(A'.bordism.carrier, A.bordism.carrier) :=
    ⟨φ.symm.toDiffeomorph, φ.symm.toDiffeomorph.continuous⟩
  let g' : C(B'.bordism.carrier, B.bordism.carrier) :=
    ⟨ψ.symm.toDiffeomorph, ψ.symm.toDiffeomorph.continuous⟩
  have el : RealFirstCohomology.map (A.bordism.compLeft B.bordism) (RealFirstCohomology.map F v.1) =
      RealFirstCohomology.map f
        (RealFirstCohomology.map (A'.bordism.compLeft B'.bordism) v.1) :=
    (RealFirstCohomology.map_map F (A.bordism.compLeft B.bordism) _).trans
      (RealFirstCohomology.map_map (A'.bordism.compLeft B'.bordism) f _).symm
  have er : RealFirstCohomology.map (A.bordism.compRight B.bordism)
      (RealFirstCohomology.map F v.1) = RealFirstCohomology.map g
        (RealFirstCohomology.map (A'.bordism.compRight B'.bordism) v.1) :=
    (RealFirstCohomology.map_map F (A.bordism.compRight B.bordism) _).trans
      (RealFirstCohomology.map_map (A'.bordism.compRight B'.bordism) g _).symm
  show (φ.comp ψ).interiorMap v ∈ A.bordism.gluedClasses B.bordism A.lagrangian B.lagrangian ↔
    v ∈ A'.bordism.gluedClasses B'.bordism A'.lagrangian B'.lagrangian
  simp only [Bordism.mem_gluedClasses]
  constructor
  · rintro ⟨⟨p, hp, ep⟩, q, hq, eq⟩
    refine ⟨⟨φ.symm.interiorMap p, (hφ.symm p).2 hp, ?_⟩, ψ.symm.interiorMap q,
      (hψ.symm q).2 hq, ?_⟩
    · show RealFirstCohomology.map f' p.1 = _
      rw [ep.trans el, RealFirstCohomology.map_map]
      exact (congrArg (fun k ↦ RealFirstCohomology.map k _) (ContinuousMap.ext fun x ↦
        φ.toDiffeomorph.apply_symm_apply x)).trans (RealFirstCohomology.map_id_apply _)
    · show RealFirstCohomology.map g' q.1 = _
      rw [eq.trans er, RealFirstCohomology.map_map]
      exact (congrArg (fun k ↦ RealFirstCohomology.map k _) (ContinuousMap.ext fun x ↦
        ψ.toDiffeomorph.apply_symm_apply x)).trans (RealFirstCohomology.map_id_apply _)
  · rintro ⟨⟨p, hp, ep⟩, q, hq, eq⟩
    exact ⟨⟨φ.interiorMap p, (hφ p).2 hp, (congrArg (RealFirstCohomology.map f) ep).trans el.symm⟩,
      ψ.interiorMap q, (hψ q).2 hq, (congrArg (RealFirstCohomology.map g) eq).trans er.symm⟩

/-- Absorbing a cylinder at the source matches the Lagrangians. -/
theorem matchesLagrangians_leftUnit (A : SignatureBordism X Y) :
    MatchesLagrangians ((SignatureBordism.id X).comp A) A
      (Bordism.Iso.leftUnit A.bordism) := fun v ↦ by
  let φ := Bordism.Iso.leftUnit A.bordism
  let R := X.idCylinder.compRight A.bordism
  have eR : RealFirstCohomology.map R (φ.interiorMap v).1 = v.1 :=
    Bordism.map_compRight_leftUnit A.bordism v.1
  show φ.interiorMap v ∈ X.idCylinder.gluedClasses A.bordism (SignatureBordism.id X).lagrangian
    A.lagrangian ↔ v ∈ A.lagrangian
  refine Bordism.mem_gluedClasses.trans
      ⟨fun ⟨_, q, hq, e⟩ ↦ (Subtype.ext (e.trans eR) : q = v) ▸ hq, fun hv ↦ ⟨⟨⟨_,
    X.idCylinder.map_compLeft_mem_interiorCohomology A.bordism (φ.interiorMap v) ?_⟩, trivial,
    rfl⟩, v, hv, eR.symm⟩⟩
  exact eR.symm ▸ v.2

/-- Absorbing a cylinder at the target matches the Lagrangians. -/
theorem matchesLagrangians_rightUnit (A : SignatureBordism X Y) :
    MatchesLagrangians (A.comp (SignatureBordism.id Y)) A
      (Bordism.Iso.rightUnit A.bordism) := fun v ↦ by
  let φ := Bordism.Iso.rightUnit A.bordism
  let L := A.bordism.compLeft Y.idCylinder
  have eL : RealFirstCohomology.map L (φ.interiorMap v).1 = v.1 :=
    Bordism.map_compLeft_rightUnit A.bordism v.1
  show φ.interiorMap v ∈ A.bordism.gluedClasses Y.idCylinder A.lagrangian
    (SignatureBordism.id Y).lagrangian ↔ v ∈ A.lagrangian
  refine Bordism.mem_gluedClasses.trans
      ⟨fun ⟨⟨p, hp, e⟩, _⟩ ↦ (Subtype.ext (e.trans eL) : p = v) ▸ hp, fun hv ↦
    ⟨⟨v, hv, eL.symm⟩, ⟨_, A.bordism.map_compRight_mem_interiorCohomology Y.idCylinder
      (φ.interiorMap v) ?_⟩, trivial, rfl⟩⟩
  exact eL.symm ▸ v.2

end SignatureCornerBordism

end Canon

end
