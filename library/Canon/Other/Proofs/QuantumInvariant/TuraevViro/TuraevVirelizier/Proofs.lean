import Canon.Other.Proofs.Lemmas.Category.Center.Induction.LoopsFusion
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.Existence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.DiagramTransport
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Unique
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Components.Surgery
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.ComputesStateSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.Fusion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.SurgeryValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.ChargeOne
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.TuraevVirelizier.Proofs.Centre
import Canon.Other.Proofs.Category.Center.Abelian
import Canon.Other.Proofs.Category.Center.Pivotal
import Canon.Other.Proofs.Category.Fusion.GlobalDim
import Canon.Other.Proofs.Category.Modular.AnomalyRoot
import Canon.Other.Proofs.Category.Ribbon.Pivotal
import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Manifold.Triangulation.Oriented
import Canon.Other.Proofs.QuantumInvariant.RTInvariant.DisjointUnion
import Canon.Other.Proofs.QuantumInvariant.StateSum.BarrettWestbury
import Canon.Other.Proofs.QuantumInvariant.StateSum.FusionCategory

/-!
# Proof: the Reshetikhin–Turaev invariant of the centre is the state sum
-/

open CategoryTheory MonoidalCategory
open scoped Manifold

noncomputable section

namespace Canon

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] (A : Type u)
    [Category.{v} A] [Abelian A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A]
    [MonoidalLinear k A] [RigidCategory A] [PivotalCategory A] [IsSpherical A]
    [IsFusionCategory k A]

/-- For a spherical fusion category `A` of non-zero dimension over an algebraically closed field
the centre is modular of central charge `1` for the root `dim A`, and its Reshetikhin–Turaev
invariant is the state sum of `A` on every oriented triangulation.

Route: not the argument of Turaev and Virelizier by state sums with links and excision, but one by
Heegaard diagrams. A spherical fusion category gives a value of crossing codes invariant under the
moves of diagrams, `fusionValue`, hence one number of every connected manifold,
`CodeValue.Computes.unique`, which rests on the Reidemeister–Singer theorem. The diagram of a
triangulation shows that it is `dim A` times the state sum, `FusionCode.computes_stateSum`. A
diagram is also drawn from surgery on a closed braid, `SurgeryDiagram.exists_surgeryCodeDiagram`;
with the Kirby colour of the centre expanded in induced objects its value is the sum over
colourings of the link, `BraidSurgery.colouringSum_closeUp_eq_categoryValue`, and as the anomaly
is `1` this is `dim A` times the invariant. The centre is modular by Müger's theorem,
`exists_modular_center_centralCharge_one`; several components multiply on both sides,
`IsMultiplicativeReshetikhinTuraevValue.stateSum_eq`. -/
theorem reshetikhinTuraev_center_eq_stateSum_proved (hdim : globalDim k A ≠ 0) :
    haveI : Finite (SimpleClass A) := IsMultifusionCategory.finite_simpleClass (k := k)
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := A)
    ∃ (_ : IsFusionCategory k (DrinfeldCenter A)) (_ : Finite (SimpleClass (DrinfeldCenter A)))
      (R : RibbonCategory (DrinfeldCenter A)),
      letI := R
      (∀ X : DrinfeldCenter A,
          (RibbonCategory.pivotalIso X).hom.f = (PivotalCategory.pivotalIso X.1).hom) ∧
      ∃ (_ : IsModularCategory k (DrinfeldCenter A))
        (hroot : globalDim k A ^ 2 =
          @sphericalDim k _ (DrinfeldCenter A) _ _ _ _ _ _ RibbonCategory.pivotalCategory _
            RibbonCategory.isSpherical),
        anomalyRootOfDimRoot k (DrinfeldCenter A) (globalDim k A) hroot = 1 ∧
        (∀ S : ClosedOrientedManifold 3, Nonempty (S.carrier ≃ₜ SphereThree) → ∀ x,
          IsMultiplicativeReshetikhinTuraevValue k (DrinfeldCenter A) (globalDim k A) S x ↔
            x = (globalDim k A)⁻¹) ∧
        ∀ M : ClosedOrientedManifold 3,
          (∃ x, IsMultiplicativeReshetikhinTuraevValue k (DrinfeldCenter A) (globalDim k A) M x) ∧
          (∃ (n : ℕ) (T : OrientedSingularManifold (Fin n))
            (h : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M.carrier),
              T.IsOrientedTriangulation h M.orientation) ∧
          ∀ x, IsMultiplicativeReshetikhinTuraevValue k (DrinfeldCenter A) (globalDim k A) M x →
            ∀ (n : ℕ) (T : OrientedSingularManifold (Fin n))
              (h : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M.carrier),
              T.IsOrientedTriangulation h M.orientation →
              StateSum.stateSum k T (fun s : SimpleClass A => s.rep)
                (isCompleteSimpleFamily_rep k) = x := by
  classical
  have : Finite (SimpleClass A) := IsMultifusionCategory.finite_simpleClass (k := k)
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := A)
  obtain ⟨hF, hfin, R, hpiv, hM, hroot, hc⟩ := exists_modular_center_centralCharge_one k A hdim
  let _ := R
  let _ : PivotalCategory (DrinfeldCenter A) := RibbonCategory.pivotalCategory
  have : IsSpherical (DrinfeldCenter A) := RibbonCategory.isSpherical
  refine ⟨hF, hfin, R, hpiv, hM, hroot, hc, fun S hS x =>
    IsMultiplicativeReshetikhinTuraevValue.iff_eq_inv_of_homeomorph_sphere hroot hS x,
    fun M => ⟨IsMultiplicativeReshetikhinTuraevValue.exists_value hroot M,
      exists_isOrientedTriangulation M.carrier M.orientation, fun x hx n T h hT => ?_⟩⟩
  refine IsMultiplicativeReshetikhinTuraevValue.stateSum_eq (MonoidHom.id k)
    (fun N y hN hy n T h hT => ?_) hx hT
  set E := fusionValue k A hdim with hE
  have hlow : E.lowerFactor = 1 := rfl
  have hhandle : E.handleFactor = 1 := rfl
  have hup : E.upperFactor = globalDim k A := rfl
  refine mul_left_cancel₀ hdim (CodeValue.Computes.unique (E := E) (M := N) (x := globalDim k A *
    StateSum.stateSum k T _ _) ?_ ?_)
  · -- the triangulation
    have hK : StateSum.familyDimension k (fun s : SimpleClass A => s.rep) = globalDim k A :=
      familyDimension_rep k A
    convert FusionCode.computes_stateSum k (E := E) (isCompleteSimpleFamily_rep k (C := A))
      (hK ▸ hdim) (fun c _ => fusionValue_value k A hdim c) hlow (hup.trans hK.symm)
      hhandle h hT using 2
    exact hK.symm
  · -- the surgery
    obtain ⟨p, w, v, hg, c, hc', N', hp, hv, hcw, hpres, hom, hlab, hnum, hcyc, hover, hunder,
      hconn,
      ⟨D⟩⟩ := SurgeryDiagram.exists_surgeryCodeDiagram N
    subst hcw
    refine CodeValue.Computes.congr ?_ hom.symm
    have := simple_unit k (C := A)
    have : Limits.HasFiniteBiproducts A := Abelian.hasFiniteBiproducts
    have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := DrinfeldCenter A)
    obtain ⟨e₀⟩ := SimpleClass.rep_mk (𝟙_ A)
    have hs := isSplittingFamily_simpleRep k (C := A)
    have hcol := BraidSurgery.colouringSum_closeUp_eq_categoryValue (k := k) hpiv hs e₀
      (DrinfeldCenter.qdim_eq_one_of_iso_unit e₀) (id_nonzero (𝟙_ A))
      (fun s => qdim_ne_zero (k := k) s.rep (id_nonzero _))
      (Fin.pos (hunder 0).choose) w.componentAt hlab.surjective w hv hc'
      (fun a b hab => by
        simpa using (hcyc a.rev b.rev).1 (by
          simp only [Function.comp_apply, Fin.rev_rev]
          exact hab))
      (fun l => (hover l).elim fun t ht => ⟨_, ht, rfl⟩)
      (fun x hx => by
        obtain ⟨⟨a, ha⟩, q⟩ := x
        obtain rfl : a = 0 := hx
        exact hunder q)
      hnum.isComponentLabelled
    obtain ⟨y', hy'⟩ := Modular.exists_isReshetikhinTuraevValue N'.carrier N'.orientation hroot
    convert CodeValue.computes_normalised (E := E) D using 1
    rw [Modular.isReshetikhinTuraevValue_eq_of_areOrientedHomeomorphic hom hy hy',
      hy'.eq_of_centralCharge_one hroot hc hnum.isComponentLabelled hpres hnum.representsFramed]
    erw [hcol]
    rw [MonoidHom.id_apply, CodeValue.normalised, hlow, hhandle, hup, hE, fusionValue_value]
    simp only [one_pow, one_mul, mul_one, add_tsub_cancel_right]
    rw [pow_succ', mul_inv, mul_assoc, mul_inv_cancel_left₀ hdim, inv_mul_eq_div]
    congr 1

end Canon
