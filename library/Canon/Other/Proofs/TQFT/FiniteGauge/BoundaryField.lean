import Canon.Other.Proofs.Lemmas.FiniteGauge.Bundle
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Chains
import Canon.Other.Proofs.TQFT.Bordism
import Canon.Other.Proofs.TQFT.FiniteGauge.StateSpace

/-!
# Fields with prescribed boundary values on a bordism

A field of a finite gauge theory on a bordism with prescribed boundary values is a bundle on the
bordism with identifications of its restrictions to the two boundaries with given bundles. The
exponentiated action of such a field compares trivialisations of the two boundary lines, and the
matrix element between the two boundary bundles sums it over the classes of fields.

## Main definitions

* `Canon.FiniteGauge.PrincipalBundle.Map`: a map of bundles over a map of bases;
* `Canon.FiniteGauge.BoundaryField`, with its isomorphisms, classes and their mass;
* `Canon.FiniteGauge.BoundaryField.IsAction`;
* `Canon.FiniteGauge.IsMatrixElement`.
-/

noncomputable section

open scoped Manifold

namespace Canon.FiniteGauge

variable {G : Type} [Group G]

/-- A map of principal bundles over the map `j` of bases: a continuous equivariant map of total
spaces that covers `j`. It amounts to an isomorphism of its source with the pullback of its target
along `j`; over an inclusion it presents the source as the restriction of the target.


-/
structure PrincipalBundle.Map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (Q : PrincipalBundle G Y) (P : PrincipalBundle G X) (j : Y → X) where
  /-- The map of total spaces. -/
  toFun : Q.TotalSpace → P.TotalSpace
  /-- It is continuous. -/
  continuous' : Continuous toFun
  /-- It is equivariant. -/
  map_smul' : ∀ (g : Gᵐᵒᵖ) (q : Q.TotalSpace), toFun (g • q) = g • toFun q
  /-- It covers `j`. -/
  proj_apply' : ∀ q : Q.TotalSpace, P.proj (toFun q) = j (Q.proj q)

instance {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {Q : PrincipalBundle G Y}
    {P : PrincipalBundle G X} {j : Y → X} :
    CoeFun (Q.Map P j) fun _ ↦ Q.TotalSpace → P.TotalSpace :=
  ⟨PrincipalBundle.Map.toFun⟩

variable {d : ℕ} {X Y : ClosedOrientedManifold d}

/-- The inclusion of the incoming manifold as the incoming boundary of a bordism. -/
def inInclusion (W : Bordism X Y) : C(X.carrier, W.carrier) :=
  ⟨fun x ↦ W.inCollar (x, 0),
    W.isOpenEmbedding_inCollar.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- The inclusion of the outgoing manifold as the outgoing boundary of a bordism. -/
def outInclusion (W : Bordism X Y) : C(Y.carrier, W.carrier) :=
  ⟨fun y ↦ W.outCollar (y, 0),
    W.isOpenEmbedding_outCollar.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- A field on a bordism from `X` to `Y` with boundary values `Qin` and `Qout`: a bundle over the
bordism with bundle maps from `Qin` and `Qout` over the inclusions of the incoming and of the
outgoing boundary, that is, with identifications of its two restrictions with `Qin` and `Qout`.


-/
structure BoundaryField (W : Bordism X Y) (Qin : PrincipalBundle G X.carrier)
    (Qout : PrincipalBundle G Y.carrier) where
  /-- The bundle over the bordism. -/
  bundle : PrincipalBundle G W.carrier
  /-- The identification over the incoming boundary. -/
  inMap : Qin.Map bundle (inInclusion W)
  /-- The identification over the outgoing boundary. -/
  outMap : Qout.Map bundle (outInclusion W)

namespace BoundaryField

variable {W : Bordism X Y} {Qin : PrincipalBundle G X.carrier}
  {Qout : PrincipalBundle G Y.carrier}

/-- An isomorphism of fields with the same boundary values: an isomorphism of the bundles over the
bordism that commutes with both boundary identifications.


-/
structure Iso (A B : BoundaryField W Qin Qout) where
  /-- The isomorphism of bundles. -/
  toIso : A.bundle.Iso B.bundle
  /-- It commutes with the incoming identifications. -/
  inMap_comp : ∀ q, toIso (A.inMap q) = B.inMap q
  /-- It commutes with the outgoing identifications. -/
  outMap_comp : ∀ q, toIso (A.outMap q) = B.outMap q

theorem Iso.ext {A B : BoundaryField W Qin Qout} {φ ψ : Iso A B}
    (h : ∀ p, φ.toIso p = ψ.toIso p) : φ = ψ := by
  obtain ⟨φ, _, _⟩ := φ
  obtain ⟨ψ, _, _⟩ := ψ
  obtain rfl : φ = ψ := PrincipalBundle.Iso.ext h
  rfl

theorem Iso.nonempty_symm {A B : BoundaryField W Qin Qout} (φ : Iso A B) : Nonempty (Iso B A) :=
  ⟨⟨φ.toIso.symm,
    fun q ↦ (congrArg φ.toIso.symm (φ.inMap_comp q)).symm.trans
      (φ.toIso.toHomeomorph.symm_apply_apply _),
    fun q ↦ (congrArg φ.toIso.symm (φ.outMap_comp q)).symm.trans
      (φ.toIso.toHomeomorph.symm_apply_apply _)⟩⟩

theorem Iso.nonempty_trans {A B C : BoundaryField W Qin Qout} (φ : Iso A B) (ψ : Iso B C) :
    Nonempty (Iso A C) :=
  ⟨⟨φ.toIso.trans ψ.toIso,
    fun q ↦ (congrArg ψ.toIso (φ.inMap_comp q)).trans (ψ.inMap_comp q),
    fun q ↦ (congrArg ψ.toIso (φ.outMap_comp q)).trans (ψ.outMap_comp q)⟩⟩

theorem equivalence_nonempty_iso :
    Equivalence fun A B : BoundaryField W Qin Qout ↦ Nonempty (Iso A B) :=
  ⟨fun _ ↦ ⟨⟨PrincipalBundle.Iso.refl _, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩,
    fun ⟨φ⟩ ↦ φ.nonempty_symm, fun ⟨φ⟩ ⟨ψ⟩ ↦ φ.nonempty_trans ψ⟩

theorem card_iso_congr {A B : BoundaryField W Qin Qout} (φ : Iso A B) :
    Nat.card (Iso A A) = Nat.card (Iso B B) := by
  obtain ⟨χ, hi, ho⟩ := φ
  exact Nat.card_congr
    { toFun := fun a ↦ ⟨χ.symm.trans (a.toIso.trans χ), fun q ↦ by
        show χ (a.toIso (χ.toHomeomorph.symm (B.inMap q))) = B.inMap q
        rw [← hi q, Homeomorph.symm_apply_apply, a.inMap_comp], fun q ↦ by
        show χ (a.toIso (χ.toHomeomorph.symm (B.outMap q))) = B.outMap q
        rw [← ho q, Homeomorph.symm_apply_apply, a.outMap_comp]⟩
      invFun := fun b ↦ ⟨χ.trans (b.toIso.trans χ.symm), fun q ↦ by
        show χ.toHomeomorph.symm (b.toIso (χ (A.inMap q))) = A.inMap q
        rw [hi q, b.inMap_comp, ← hi q, Homeomorph.symm_apply_apply], fun q ↦ by
        show χ.toHomeomorph.symm (b.toIso (χ (A.outMap q))) = A.outMap q
        rw [ho q, b.outMap_comp, ← ho q, Homeomorph.symm_apply_apply]⟩
      left_inv := fun a ↦ Iso.ext fun p ↦ by
        show χ.toHomeomorph.symm (χ (a.toIso (χ.toHomeomorph.symm (χ p)))) = a.toIso p
        rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
      right_inv := fun b ↦ Iso.ext fun p ↦ by
        show χ (χ.toHomeomorph.symm (b.toIso (χ (χ.toHomeomorph.symm p)))) = b.toIso p
        rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] }

variable (W Qin Qout) in
/-- The isomorphism classes of fields with prescribed boundary values.


-/
def Classes : Type 1 := Quot fun A B : BoundaryField W Qin Qout ↦ Nonempty (Iso A B)

/-- The mass of a class of fields: one over the number of automorphisms, which fix both boundary
identifications, of any member.


-/
def Classes.mass (c : Classes W Qin Qout) : ℚ :=
  Quot.lift (fun A : BoundaryField W Qin Qout ↦ (Nat.card (Iso A A) : ℚ)⁻¹)
    (fun _ _ (h : Nonempty _) ↦ h.elim fun φ ↦ by rw [card_iso_congr φ]) c

/-- The exponentiated action of a field in the trivialisations of the two boundary lines by the
choices `tin` and `tout`: the value of the pulled back cochain on a fundamental chain of the
bordism whose boundary is `(-1) ^ d` times the difference of the outgoing and the incoming cycle,
for a labelling that extends the two given labellings.


-/
def IsAction (A : BoundaryField W Qin Qout) (f : CircleCochain G (d + 1))
    (tin : Qin.LineChoice d X.orientation) (tout : Qout.LineChoice d Y.orientation)
    (u : Circle) : Prop :=
  ∃ (ψ : A.bundle.TotalSpace → G) (c : singularChains W.carrier (d + 1)),
    A.bundle.IsLabelling ψ ∧ (∀ q, ψ (A.inMap q) = tin.label q) ∧
    (∀ q, ψ (A.outMap q) = tout.label q) ∧
    IsFundamentalCycle W.orientation c ∧
    singularBoundary W.carrier d c = (-1 : ℤ) ^ d •
      (pushChain (outInclusion W) d tout.cycle - pushChain (inInclusion W) d tin.cycle) ∧
    u = Additive.toMul (A.bundle.pullbackEval f ψ c)

end BoundaryField

/-- The matrix element of the theory between two boundary bundles, in the trivialisations of their
lines by `tin` and `tout`: the sum over the classes of fields with these boundary values of the
mass times the exponentiated action.


-/
def IsMatrixElement (W : Bordism X Y) (f : CircleCochain G (d + 1))
    {Qin : PrincipalBundle G X.carrier} {Qout : PrincipalBundle G Y.carrier}
    (tin : Qin.LineChoice d X.orientation) (tout : Qout.LineChoice d Y.orientation)
    (z : ℂ) : Prop :=
  ∃ a : BoundaryField.Classes W Qin Qout → Circle,
    (∀ A : BoundaryField W Qin Qout, A.IsAction f tin tout (a (Quot.mk _ A))) ∧
      z = ∑ᶠ q : BoundaryField.Classes W Qin Qout, (q.mass : ℂ) * (a q : ℂ)

end Canon.FiniteGauge

end
