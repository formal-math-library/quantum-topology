import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereZero
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.SphereWedgeDegree

/-!
# The stable degree of a loop of a sphere is its degree in homology

A loop of the `N`-sphere in dimension `N ≥ 2` whose chain is `m` times that of the identity,
modulo the chains missing the centre, represents `m` times the class of the identities of the
spheres in the zeroth stable stem.

## Main statements

* `Canon.StableHomotopy.mk_eq_zsmul_sphereClass`
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open Topology.Homotopy Spectrum CubeLoop LinkHomology

variable {M : ℕ} {f : Ω^ (Fin (M + 2)) (SphereWedge (M + 2) Unit) SphereWedge.base} {m : ℤ}

/-- A loop with the chain of `m` times the identity represents `m` times the class of the
identities. -/
theorem mk_eq_zsmul_sphereClass
    (hm : IsNullAway {centre (M + 2)} (loopChain f - m • loopChain (identityLoop (M + 2)))) :
    (StableHomotopyGroup.mk ⟨M + 2, M + 2, (add_zero _).symm, f⟩ :
        sphereSpectrum.StableHomotopyGroup 0) =
      m • StableHomotopyGroup.mk (sphereRepresentative 0) := by
  obtain ⟨a, ha, hfa⟩ := exists_degree (M := M + 1) f
  have e : a = m := by
    refine sub_eq_zero.1 (eq_zero_of_isNullAway (N := M + 2) ?_)
    have h := hm.sub hfa
    rwa [show ∀ p q r : singularChains (SphereWedge (M + 2) Unit) (M + 2),
      p - q - (p - r) = r - q from fun p q r => by abel, sub_eq_add_neg, ← sub_zsmul] at h
  subst e
  let h : ((M + 2 : ℕ) : ℤ) = (M + 2 : ℕ) + 0 := (add_zero _).symm
  let φ : HomotopyGroup.Pi (M + 2) (sphereSpectrum.space (M + 2)) (sphereSpectrum.base (M + 2)) →*
      Multiplicative (sphereSpectrum.StableHomotopyGroup 0) :=
    MonoidHom.mk' (fun y => Multiplicative.ofAdd (stageClass h y)) fun x y =>
      congrArg Multiplicative.ofAdd (stageClass_mul h x y)
  have e : (StableHomotopyGroup.mk (sphereRepresentative 0) :
      sphereSpectrum.StableHomotopyGroup 0) =
      stageClass h (loopClass (identityLoop (M + 2))) := by
    rw [← StableHomotopyGroup.mk_suspendIter (M + 2) (sphereRepresentative 0),
      suspendIter_sphereRepresentative, Nat.zero_add]
    rfl
  have hφ := congrArg Multiplicative.toAdd
    ((congrArg φ ha).trans (map_zpow φ (loopClass (identityLoop (M + 2))) a))
  exact hφ.trans (congrArg (a • ·) e.symm)

end StableHomotopy

end Canon

end
