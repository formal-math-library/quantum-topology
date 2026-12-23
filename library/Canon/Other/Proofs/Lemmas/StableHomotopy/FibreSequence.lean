import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreBoundary
import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreExact
import Canon.Other.Proofs.Lemmas.StableHomotopy.ReverseLoop
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereYoneda

/-!
# The boundary of a homotopy fibre on stable homotopy

The boundary homomorphism from the stable homotopy of the target one degree up to that of the
fibre is onto when the source is trivial in that degree, and one to one when the source is trivial
one degree up; it kills the image of the source.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace Spectrum

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

variable {E F : Spectrum} (φ : E ⟶ F) (k : ℤ)

/-- The boundary homomorphism of the fibre. -/
def boundaryHom : F.StableHomotopyGroup (k + 1) →+ (homotopyFibre φ).StableHomotopyGroup k :=
  (AddMonoidHom.mk' (stableHomotopyMap (fibreBoundary φ) k) (stableHomotopyMap_add _)).comp
    (AddEquiv.mk' (F.loopHomotopyEquiv k) fun a b => loopHomotopyEquiv_add a b).symm.toAddMonoidHom

/-- The boundary of a loop is its loop in the fibre. -/
theorem boundaryHom_mk {n m : ℕ} (h : (m : ℤ) = n + k)
    (h' : ((m + 1 : ℕ) : ℤ) = n + (k + 1)) (L : Ω^ (Fin (m + 1)) (F.space n) (F.base n)) :
    boundaryHom φ k (.mk ⟨n, m + 1, h', L⟩) = .mk ⟨n, m, h, fibreLoopOfTarget φ L⟩ := by
  have e : (F.loopHomotopyEquiv k).symm (.mk ⟨n, m + 1, h', L⟩) =
      .mk ⟨n, m, h, F.reloop L⟩ :=
    (Equiv.symm_apply_eq _).2 (congrArg StableHomotopyGroup.mk
      (congrArg (fun g => (⟨n, m + 1, h', g⟩ : F.Representative (k + 1))) (deloop_reloop L).symm))
  refine (congrArg (stableHomotopyMap (fibreBoundary φ) k) e).trans ?_
  exact congrArg (fun g => StableHomotopyGroup.mk
    (⟨n, m, h, g⟩ : (homotopyFibre φ).Representative k)) (mapLoop_fibreBoundary_reloop φ L)

/-- The boundary kills the classes that come from the source. -/
theorem boundaryHom_map (c : E.StableHomotopyGroup (k + 1)) :
    boundaryHom φ k (stableHomotopyMap φ (k + 1) c) = 0 := by
  obtain ⟨c, rfl⟩ := (E.loopHomotopyEquiv k).surjective c
  have e : stableHomotopyMap φ (k + 1) (E.loopHomotopyEquiv k c) =
      F.loopHomotopyEquiv k (stableHomotopyMap (loopMap φ) k c) := by
    obtain ⟨a⟩ := c
    rfl
  refine (congrArg (stableHomotopyMap (fibreBoundary φ) k)
    ((congrArg (F.loopHomotopyEquiv k).symm e).trans (Equiv.symm_apply_apply _ _))).trans ?_
  refine ((congrFun (stableHomotopyMap_comp _ _ k) c).symm.trans
    ((inducedMap_Q _ k c).symm.trans ?_))
  rw [Q_loopMap_fibreBoundary, inducedMap_Q]
  obtain ⟨⟨n, m, h, f⟩⟩ := c
  exact (mk_eq_const ⟨0, GenLoop.Homotopic.refl _⟩ h).trans (mk_const_eq h _)

variable {φ k}

/-- When the source is trivial in degree `k`, every class of the fibre there is a boundary. -/
theorem boundaryHom_surjective (hE : Subsingleton (E.StableHomotopyGroup k)) :
    Function.Surjective (boundaryHom φ k) := by
  intro c
  obtain ⟨a⟩ := c
  obtain ⟨j, hj⟩ := isEventuallyNull_of_subsingleton hE (a.map (fibreProjection φ))
  rw [← Representative.map_suspendIter] at hj
  show ∃ x, boundaryHom φ k x = StableHomotopyGroup.mk a
  rw [← StableHomotopyGroup.mk_suspendIter j a]
  generalize a.suspendIter j = b at hj ⊢
  obtain ⟨n, m, h, g⟩ := b
  obtain ⟨L, hL⟩ := exists_homotopic_fibreLoopOfTarget φ g hj
  refine ⟨.mk ⟨n, m + 1, by push_cast; omega, L⟩, (boundaryHom_mk φ k h _ L).trans ?_⟩
  exact (Quot.sound (Step.homotopic h hL)).symm

/-- When the source is trivial in degree `k + 1`, the boundary is one to one. -/
theorem boundaryHom_injective (hE : Subsingleton (E.StableHomotopyGroup (k + 1))) :
    Function.Injective (boundaryHom φ k) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  obtain ⟨N₀, hN⟩ := exists_rep_at c
  have h : (((((N₀ + (-k).toNat : ℕ) : ℤ) + k).toNat + 1 : ℕ) : ℤ) =
      ((N₀ + (-k).toNat : ℕ) : ℤ) + (k + 1) := by push_cast; omega
  obtain ⟨L, rfl⟩ := hN _ _ h (by omega)
  have h₀ : ((((N₀ + (-k).toNat : ℕ) : ℤ) + k).toNat : ℤ) =
      ((N₀ + (-k).toNat : ℕ) : ℤ) + k := by omega
  rw [boundaryHom_mk φ k h₀] at hc
  obtain ⟨j, hj⟩ := (congrArg isNullClass (hc.trans (mk_const_eq h₀ _).symm)).mpr ⟨0, .refl _⟩
  obtain ⟨n', m', h', L', e, e'⟩ := exists_suspendIter_fibreLoopOfTarget φ h₀ L j
  rw [← StableHomotopyGroup.mk_suspendIter j, e']
  rw [e] at hj
  obtain ⟨M, hM⟩ := exists_homotopic_mapLoop_of_null φ L' hj
  have hk : ((m' + 1 : ℕ) : ℤ) = n' + (k + 1) := by push_cast; omega
  refine (Quot.sound (Step.homotopic hk hM)).trans ?_
  refine Eq.trans (b := stableHomotopyMap φ (k + 1) (.mk ⟨n', m' + 1, hk, M⟩)) rfl ?_
  rw [@Subsingleton.elim _ hE (.mk ⟨n', m' + 1, hk, M⟩) 0]
  exact (AddMonoidHom.mk' _ (stableHomotopyMap_add φ)).map_zero

/-- The fibre is trivial in degree `k` when the source is and the map is onto one degree up. -/
theorem subsingleton_homotopyFibre_of_surjective (hE : Subsingleton (E.StableHomotopyGroup k))
    (hφ : Function.Surjective (stableHomotopyMap φ (k + 1))) :
    Subsingleton ((homotopyFibre φ).StableHomotopyGroup k) :=
  subsingleton_of_forall_eq 0 fun d => by
    obtain ⟨c, rfl⟩ := boundaryHom_surjective hE d
    obtain ⟨x, rfl⟩ := hφ c
    exact boundaryHom_map φ k x

end Spectrum

end StableHomotopy

end Canon

end
