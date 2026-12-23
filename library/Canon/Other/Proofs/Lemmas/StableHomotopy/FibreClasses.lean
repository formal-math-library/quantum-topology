import Canon.Other.Proofs.Lemmas.StableHomotopy.ThomBaseConnectivity
import Canon.Other.Proofs.Lemmas.Topology.SphereLoopClasses
import Canon.Other.Proofs.StableHomotopy.HomotopyGroup

/-!
# The bottom classes of a spectrum with a collapsed level

Let a level of a spectrum be a path connected space times a sphere, with the space times the base
point collapsed. Every loop in it of the dimension of the sphere lies over one point up to
homotopy, and over that point it is a power of the identity of the sphere. So the classes of these
loops lie in every subgroup that contains the class of the identity of one fibre.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open Topology.Homotopy LinkHomology

namespace Spectrum

variable {E : Spectrum} {k : ℤ} {B : Type} [TopologicalSpace B] [PathConnectedSpace B] {n N : ℕ}
  {π : C(B × SphereWedge (N + 1) Unit, E.space n)}

/-- The loops of the dimension of the sphere in a collapsed level have their classes in every
subgroup that contains the class of the identity of one fibre. -/
theorem mem_of_isBaseCollapse (hπ : CubeLoop.IsBaseCollapse π (E.base n))
    (h : ((N + 1 : ℕ) : ℤ) = n + k) (b₀ : B) (H : AddSubgroup (E.StableHomotopyGroup k))
    (hH : StableHomotopyGroup.mk (⟨n, N + 1, h, hπ.fibreLoop b₀ (CubeLoop.identityLoop (N + 1))⟩ :
      E.Representative k) ∈ H)
    (f : Ω^ (Fin (N + 1)) (E.space n) (E.base n)) :
    StableHomotopyGroup.mk (⟨n, N + 1, h, f⟩ : E.Representative k) ∈ H := by
  obtain ⟨g, hg⟩ := hπ.exists_homotopic_fibreLoop b₀ f
  let φ : HomotopyGroup.Pi (N + 1) (SphereWedge (N + 1) Unit) SphereWedge.base →*
      Multiplicative (E.StableHomotopyGroup k) :=
    MonoidHom.mk' (fun y => Multiplicative.ofAdd (Quotient.liftOn y
      (fun g => StableHomotopyGroup.mk (⟨n, N + 1, h, hπ.fibreLoop b₀ g⟩ : E.Representative k))
      fun g g' Hg => Quot.sound (Step.homotopic h (Hg.map fun K => K.compContinuousMap
        (π.comp ((ContinuousMap.const _ b₀).prodMk (ContinuousMap.id _))))))) fun a b => by
      induction a using Quotient.inductionOn with
      | _ a =>
        induction b using Quotient.inductionOn with
        | _ b =>
          refine congrArg Multiplicative.ofAdd (Eq.trans ?_
            ((mk_add_mk h (hπ.fibreLoop b₀ b) (hπ.fibreLoop b₀ a)).symm.trans (add_comm _ _)))
          refine (congrArg (fun y => Quotient.liftOn y _ _)
            (HomotopyGroup.mul_spec (i := 0))).trans (congrArg (fun g => StableHomotopyGroup.mk
              (⟨n, N + 1, h, g⟩ : E.Representative k)) (GenLoop.ext _ _ fun y => ?_))
          exact apply_ite (fun w => π (b₀, w)) _ _ _
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.1 (CubeLoop.mem_identityPowers (n := N) g)
  have e := congrArg Multiplicative.toAdd ((map_zpow φ _ z).symm.trans (congrArg φ hz))
  rw [show StableHomotopyGroup.mk (⟨n, N + 1, h, f⟩ : E.Representative k) =
    StableHomotopyGroup.mk ⟨n, N + 1, h, hπ.fibreLoop b₀ g⟩ from
      Quot.sound (Step.homotopic h hg)]
  refine (show _ = StableHomotopyGroup.mk
    (⟨n, N + 1, h, hπ.fibreLoop b₀ g⟩ : E.Representative k) from e) ▸ ?_
  exact H.zsmul_mem hH z

end Spectrum

end StableHomotopy

end Canon

end
