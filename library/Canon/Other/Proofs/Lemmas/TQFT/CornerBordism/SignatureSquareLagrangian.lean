import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureCoherence
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureSquare
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SumUnitor
import Canon.Other.Proofs.TQFT.CornerBordism.SignatureSum

/-!
# Squares of diffeomorphisms and Lagrangians

The square of a diffeomorphism matches the Lagrangians when the diffeomorphism carries the classes
of one Lagrangian to those of the other. The diffeomorphisms that reassociate, exchange or drop
empty summands of a disjoint union do so.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.SignatureCornerBordism

open Bordism

section Square

variable {X X' Y Y' : ClosedOrientedManifold 1}
  {α : X.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.carrier}
  {hα : IsOrientationPreserving X.orientation Y.orientation α}
  {β : X'.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y'.carrier}
  {hβ : IsOrientationPreserving X'.orientation Y'.orientation β}
  {A : SignatureBordism X X'} {B : SignatureBordism Y Y'}

/-- The underlying map of a diffeomorphism between surfaces with moved ends. -/
abbrev squareMap (Φ : Bordism.Iso (A.bordism.postcomp β hβ) (B.bordism.precomp α hα)) :
    C(A.bordism.carrier, B.bordism.carrier) :=
  ⟨Φ.toDiffeomorph, Φ.toDiffeomorph.continuous⟩

/-- A diffeomorphism carries the classes of the Lagrangians to each other. -/
def CarriesLagrangian (Φ : Bordism.Iso (A.bordism.postcomp β hβ) (B.bordism.precomp α hα)) :
    Prop :=
  ∀ w, (∃ p ∈ A.lagrangian, p.1 = RealFirstCohomology.map (squareMap Φ) w) ↔
    ∃ q ∈ B.lagrangian, q.1 = w

/-- The square of a diffeomorphism that carries the Lagrangians to each other matches those of
the composites with the cylinders. -/
theorem matchesLagrangians_squareDiffeo
    {Φ : Bordism.Iso (A.bordism.postcomp β hβ) (B.bordism.precomp α hα)}
    (h : CarriesLagrangian Φ) :
    MatchesLagrangians (A.comp (SignatureBordism.cylinder β hβ))
      ((SignatureBordism.cylinder α hα).comp B) Φ.squareDiffeo := fun v ↦ by
  let C := Bordism.cylinder α hα
  let D := Bordism.cylinder β hβ
  let Ψ := Φ.squareDiffeo
  let L := A.bordism.compLeft D
  let R := C.compRight B.bordism
  let c := Bordism.Iso.cylinderComp α hα B.bordism
  let c' : C((B.bordism.precomp α hα).carrier, (C.comp B.bordism).carrier) :=
    ⟨c.symm.toDiffeomorph, c.symm.toDiffeomorph.continuous⟩
  let shift : C((C.comp B.bordism).carrier,
      (X.idCylinder.comp (B.bordism.precomp α hα)).carrier) :=
    ⟨(Bordism.Iso.cylinderShift α hα B.bordism).toDiffeomorph.symm,
      (Bordism.Iso.cylinderShift α hα B.bordism).toDiffeomorph.symm.continuous⟩
  let unit : C((X.idCylinder.comp (B.bordism.precomp α hα)).carrier,
      (B.bordism.precomp α hα).carrier) :=
    ⟨(Bordism.Iso.leftUnit (B.bordism.precomp α hα)).toDiffeomorph,
      (Bordism.Iso.leftUnit (B.bordism.precomp α hα)).toDiffeomorph.continuous⟩
  have hs : shift.comp R = X.idCylinder.compRight (B.bordism.precomp α hα) :=
    ContinuousMap.ext fun _ ↦
      (Bordism.Iso.cylinderShift α hα B.bordism).toDiffeomorph.symm_apply_eq.2 rfl
  have hR : ∀ u, RealFirstCohomology.map R (RealFirstCohomology.map (unit.comp shift) u) = u := by
    intro u
    rw [← RealFirstCohomology.map_map, RealFirstCohomology.map_map shift R, hs]
    exact map_compRight_leftUnit _ u
  have hc : RealFirstCohomology.map c' v.1 = RealFirstCohomology.map R v.1 := by
    refine (hR _).symm.trans (congrArg (RealFirstCohomology.map R) ?_)
    refine (RealFirstCohomology.map_map c' (unit.comp shift) v.1).trans ?_
    exact (congrArg (fun k ↦ RealFirstCohomology.map k v.1) (ContinuousMap.ext fun x ↦
      c.toDiffeomorph.symm_apply_apply x)).trans (RealFirstCohomology.map_id_apply _)
  have eL : RealFirstCohomology.map L (Ψ.interiorMap v).1 =
      RealFirstCohomology.map (squareMap Φ) (RealFirstCohomology.map R v.1) := by
    rw [← hc]
    let r : C((A.bordism.comp X'.idCylinder).carrier, A.bordism.carrier) :=
      ⟨(Bordism.Iso.rightUnit A.bordism).toDiffeomorph,
        (Bordism.Iso.rightUnit A.bordism).toDiffeomorph.continuous⟩
    refine Eq.trans (congrArg (RealFirstCohomology.map L) ?_)
      (map_compLeft_rightUnit A.bordism (RealFirstCohomology.map (squareMap Φ)
        (RealFirstCohomology.map c' v.1)))
    exact ((RealFirstCohomology.map_map (squareMap Φ) r _).trans
      (RealFirstCohomology.map_map c' ((squareMap Φ).comp r) v.1)).symm
  show Ψ.interiorMap v ∈ A.bordism.gluedClasses D A.lagrangian
      (SignatureBordism.cylinder β hβ).lagrangian ↔
    v ∈ C.gluedClasses B.bordism (SignatureBordism.cylinder α hα).lagrangian B.lagrangian
  refine mem_gluedClasses.trans (Iff.trans ?_ mem_gluedClasses.symm)
  constructor
  · rintro ⟨⟨p, hp, e⟩, -⟩
    obtain ⟨q, hq, eq⟩ := (h _).1 ⟨p, hp, e.trans eL⟩
    exact ⟨⟨⟨_, C.map_compLeft_mem_interiorCohomology B.bordism v (eq ▸ q.2)⟩, trivial, rfl⟩,
      q, hq, eq⟩
  · rintro ⟨-, q, hq, eq⟩
    obtain ⟨p, hp, e⟩ := (h _).2 ⟨q, hq, eq⟩
    exact ⟨⟨p, hp, e.trans eL.symm⟩, ⟨_, A.bordism.map_compRight_mem_interiorCohomology D
      (Ψ.interiorMap v) ((e.trans eL.symm) ▸ p.2)⟩, trivial, rfl⟩

/-- The inverse of a diffeomorphism that carries the Lagrangians to each other does so. -/
theorem CarriesLagrangian.invertSquare
    {Φ : Bordism.Iso (A.bordism.postcomp β hβ) (B.bordism.precomp α hα)}
    (h : CarriesLagrangian Φ) :
    CarriesLagrangian (A := B) (B := A) (Bordism.Iso.invertSquare Φ) := fun w ↦ by
  have e : RealFirstCohomology.map (squareMap Φ) (RealFirstCohomology.map
      (squareMap (A := B) (B := A) (Bordism.Iso.invertSquare Φ)) w) = w :=
    (RealFirstCohomology.map_map _ _ w).trans ((congrArg (fun k ↦ RealFirstCohomology.map k w)
      (ContinuousMap.ext fun x ↦ Φ.toDiffeomorph.symm_apply_apply x)).trans
        (RealFirstCohomology.map_id_apply _))
  exact (h _).symm.trans (by rw [e])

end Square

variable {X Y X' Y' X'' Y'' U V : ClosedOrientedManifold 1}

/-- The classes of the Lagrangian of a disjoint union are the pairs of classes of the two. -/
theorem exists_mem_sum_lagrangian_iff (A : SignatureBordism X Y) (B : SignatureBordism X' Y')
    (w : RealFirstCohomology (A.bordism.sum B.bordism).carrier) :
    (∃ p ∈ (A.sum B).lagrangian, p.1 = w) ↔
      (∃ p ∈ A.lagrangian, p.1 = RealFirstCohomology.map (A.bordism.sumLeft B.bordism) w) ∧
        ∃ q ∈ B.lagrangian, q.1 = RealFirstCohomology.map (A.bordism.sumRight B.bordism) w := by
  refine ⟨fun ⟨p, ⟨ha, hb⟩, e⟩ ↦ ⟨⟨_, ha, congrArg (RealFirstCohomology.map _) e⟩, _, hb,
    congrArg (RealFirstCohomology.map _) e⟩, ?_⟩
  rintro ⟨⟨a, ha, ea⟩, b, hb, eb⟩
  obtain ⟨p, rfl, rfl⟩ := exists_sum_interior a b
  exact ⟨p, ⟨ha, hb⟩, RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap ea eb⟩

/-- An empty surface has one class, which is in its Lagrangian. -/
theorem exists_mem_lagrangian_of_isEmpty (E : SignatureBordism U V) [IsEmpty E.bordism.carrier]
    (w : RealFirstCohomology E.bordism.carrier) : ∃ p ∈ E.lagrangian, p.1 = w :=
  ⟨0, zero_mem _, Subsingleton.elim _ _⟩

/-- Reassociation carries the Lagrangians of disjoint unions to each other. -/
theorem carriesLagrangian_sumAssoc (A : SignatureBordism X Y) (B : SignatureBordism X' Y')
    (C : SignatureBordism X'' Y'') (hα hα') :
    CarriesLagrangian (A := (A.sum B).sum C) (B := A.sum (B.sum C))
      (Bordism.Iso.sumAssoc A.bordism B.bordism C.bordism hα hα') := fun w ↦ by
  refine (exists_mem_sum_lagrangian_iff (A.sum B) C _).trans (Iff.trans ?_
    (exists_mem_sum_lagrangian_iff A (B.sum C) w).symm)
  refine (and_congr_left' (exists_mem_sum_lagrangian_iff A B _)).trans (and_assoc.trans
    (Iff.trans ?_ (and_congr_right' (exists_mem_sum_lagrangian_iff B C _)).symm))
  refine and_congr ?_ (and_congr ?_ ?_) <;> refine exists_congr fun p ↦ and_congr_right fun _ ↦
      Eq.congr_right ?_
  · exact (congrArg (RealFirstCohomology.map _) (RealFirstCohomology.map_map _ _ w)).trans
      (RealFirstCohomology.map_map _ _ w)
  · exact ((congrArg (RealFirstCohomology.map _) (RealFirstCohomology.map_map _ _ w)).trans
      (RealFirstCohomology.map_map _ _ w)).trans (RealFirstCohomology.map_map
        (A.bordism.sumRight (B.sum C).bordism) (B.bordism.sumLeft C.bordism) w).symm
  · exact (RealFirstCohomology.map_map _ _ w).trans (RealFirstCohomology.map_map
      (A.bordism.sumRight (B.sum C).bordism) (B.bordism.sumRight C.bordism) w).symm

/-- Exchange carries the Lagrangians of disjoint unions to each other. -/
theorem carriesLagrangian_sumComm (A : SignatureBordism X Y) (B : SignatureBordism X' Y')
    (hβ hβ') :
    CarriesLagrangian (A := A.sum B) (B := B.sum A)
      (Bordism.Iso.sumComm A.bordism B.bordism hβ hβ') := fun w ↦ by
  refine (exists_mem_sum_lagrangian_iff A B _).trans (Iff.trans ?_
    (exists_mem_sum_lagrangian_iff B A w).symm)
  refine and_comm.trans (and_congr ?_ ?_) <;>
    refine exists_congr fun p ↦ and_congr_right fun _ ↦ Eq.congr_right ?_ <;>
    exact RealFirstCohomology.map_map _ _ w

variable [IsEmpty U.carrier] [IsEmpty V.carrier]

/-- Dropping an empty summand on the right carries the Lagrangians to each other. -/
theorem carriesLagrangian_sumEmpty (A : SignatureBordism X Y) (E : SignatureBordism U V)
    [IsEmpty E.bordism.carrier] (hr hr') :
    CarriesLagrangian (A := A.sum E) (B := A)
      (Bordism.Iso.sumEmpty A.bordism E.bordism hr hr') := fun w ↦ by
  refine (exists_mem_sum_lagrangian_iff A E _).trans
    ((and_iff_left (exists_mem_lagrangian_of_isEmpty E _)).trans ?_)
  exact iff_of_eq (congrArg (fun x ↦ ∃ p ∈ A.lagrangian, p.1 = x)
    ((RealFirstCohomology.map_map _ _ w).trans (RealFirstCohomology.map_id_apply w)))

/-- Dropping an empty summand on the left carries the Lagrangians to each other. -/
theorem carriesLagrangian_sumEmptyLeft (A : SignatureBordism X Y) (E : SignatureBordism U V)
    [IsEmpty E.bordism.carrier] (hl hl') :
    CarriesLagrangian (A := E.sum A) (B := A)
      (Bordism.Iso.sumEmptyLeft E.bordism A.bordism hl hl') := fun w ↦ by
  refine (exists_mem_sum_lagrangian_iff E A _).trans
    ((and_iff_right (exists_mem_lagrangian_of_isEmpty E _)).trans ?_)
  exact iff_of_eq (congrArg (fun x ↦ ∃ p ∈ A.lagrangian, p.1 = x)
    ((RealFirstCohomology.map_map _ _ w).trans (RealFirstCohomology.map_id_apply w)))

end Canon.SignatureCornerBordism

end
