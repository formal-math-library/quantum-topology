import Canon.Other.Proofs.Lemmas.StableHomotopy.CellBoundary

/-!
# Cones on all loops of a sphere, stage by stage

Starting from the sphere of dimension `N` the cone on all loops of dimension `N + 1 + i` is attached
to the stage `i`. The classes of the suspension spectrum of a stage that die in the next one come
from a wedge of spheres, so they are killed by the exponent of one stem. Hence a multiple that kills
the class of a loop in a stage gives, with the exponents of the lower stems, a multiple that kills it
in the sphere itself.

## Main statements

* `Canon.StableHomotopy.nsmul_eq_zero_of_cone`
* `Canon.StableHomotopy.exists_nsmul_eq_zero_of_stage`
* `Canon.StableHomotopy.exists_sphereLoop_class`
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Spectrum Topology.Homotopy
open LinkHomology CellWedge

/-- An exponent of a stem kills the matching stable homotopy of a wedge of spheres. -/
theorem nsmul_eq_zero_of_stem {R : Type} {q : ℕ} {k : ℤ} {e : ℕ}
    (he : ∀ c : sphereSpectrum.StableHomotopyGroup (k - q), e • c = 0)
    (c : (suspensionSpectrum (sphereWedge q R) SphereWedge.base).StableHomotopyGroup k) :
    e • c = 0 := by
  refine (wedgeSuspensionEquiv R q k).injective (Eq.trans ?_ (map_zero _).symm)
  rw [map_nsmul]
  obtain ⟨S, hS⟩ := exists_sum_cells (wedgeSuspensionEquiv R q k c)
  rw [← hS, Finset.smul_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [show ∀ x, e • stableHomotopyMap (cellInclusion (fun _ : R => 0) (fun _ => q) r) k x =
      stableHomotopyMap (cellInclusion (fun _ : R => 0) (fun _ => q) r) k (e • x) from
    fun x => (map_nsmul (stableHomotopyHom _ k) e x).symm]
  have h : ∀ x : (wedgeCells Unit q).StableHomotopyGroup k, e • x = 0 := fun x =>
    (cellSphereEquiv q k).injective (by rw [map_nsmul, he, map_zero])
  exact (congrArg (stableHomotopyMap _ k) (h _)).trans (stableHomotopyMap_zero _ k)

/-- What dies in the cone on a wedge of spheres is killed by the exponent of a stem. -/
theorem nsmul_eq_zero_of_cone {R : Type} {q : ℕ} {X : TopCat.{0}} {x₀ : X}
    (φ : C(sphereWedge q R, X)) (hφ : φ SphereWedge.base = x₀) {k : ℤ} {e a : ℕ}
    (he : ∀ c : sphereSpectrum.StableHomotopyGroup (k - q), e • c = 0)
    {c : (suspensionSpectrum X x₀).StableHomotopyGroup k}
    (hc : a • stableHomotopyMap (coneInclusion φ SphereWedge.base x₀) k c = 0) :
    (e * a) • c = 0 := by
  obtain ⟨d, hd⟩ := (exact_suspensionMap_coneInclusion φ hφ k (a • c)).1
    ((map_nsmul (stableHomotopyHom _ k) a c).trans hc)
  rw [mul_nsmul', ← hd, ← show stableHomotopyMap (suspensionMap φ hφ) k (e • d) =
      e • stableHomotopyMap (suspensionMap φ hφ) k d from map_nsmul (stableHomotopyHom _ k) e d,
    nsmul_eq_zero_of_stem he, stableHomotopyMap_zero]

/-- The map of a wedge of spheres by all the loops of one dimension. -/
def loopsAttach (X : TopCat.{0}) (x₀ : X) (p : ℕ) : C(sphereWedge p (Ω^ (Fin p) X x₀), X) where
  toFun := Quot.lift (Sum.elim (fun z => z.1 z.2) fun _ => x₀)
    (by rintro _ _ ⟨z, rfl, rfl, hz⟩; exact z.1.2 z.2 hz)
  continuous_toFun := continuous_quot_lift _
    (Continuous.sumElim (continuous_sigma fun r => r.1.continuous) continuous_const)

/-- The stages: the sphere, then each time the cone on all loops of the next dimension. -/
def loopStage (N : ℕ) : ℕ → Σ X : TopCat.{0}, X
  | 0 => ⟨sphereWedge N Unit, SphereWedge.base⟩
  | i + 1 => ⟨coneSpace (loopsAttach _ (loopStage N i).2 (N + 1 + i)) SphereWedge.base _,
      coneBase (loopsAttach _ (loopStage N i).2 (N + 1 + i)) SphereWedge.base (loopStage N i).2⟩

/-- The attaching map of a stage. -/
abbrev stageAttach (N i : ℕ) :=
  loopsAttach (loopStage N i).1 (loopStage N i).2 (N + 1 + i)

/-- The sphere in a stage. -/
def stageInclusion (N : ℕ) : ∀ i, C(sphereWedge N Unit, (loopStage N i).1)
  | 0 => ContinuousMap.id _
  | i + 1 => (MappingCone.ofTarget (stageAttach N i) SphereWedge.base (loopStage N i).2).comp
      (stageInclusion N i)

theorem stageInclusion_base (N : ℕ) :
    ∀ i, stageInclusion N i SphereWedge.base = (loopStage N i).2
  | 0 => rfl
  | i + 1 => congrArg (MappingCone.ofTarget _ _ _) (stageInclusion_base N i)

/-- A loop of the sphere in a stage. -/
def stageLoop {N : ℕ} (i : ℕ) {M : Type} (f : Ω^ M (sphereWedge N Unit) SphereWedge.base) :
    Ω^ M (loopStage N i).1 (loopStage N i).2 :=
  ⟨(stageInclusion N i).comp f.1,
    fun y hy => (congrArg (stageInclusion N i) (f.2 y hy)).trans (stageInclusion_base N i)⟩

/-- The suspensions of the stages send one to the next. -/
theorem coneInclusion_stageInclusion (N i : ℕ) :
    suspensionMap (stageInclusion N i) (stageInclusion_base N i) ≫
        coneInclusion (stageAttach N i) SphereWedge.base (loopStage N i).2 =
      suspensionMap (stageInclusion N (i + 1)) (stageInclusion_base N (i + 1)) :=
  suspensionMap_comp _ _ _ _

/-- A multiple that kills a class of the sphere in a stage gives, with exponents of the lower
stems, a multiple that kills it. -/
theorem exists_nsmul_eq_zero_of_stage (N : ℕ) (k : ℤ) {ε : ℕ → ℕ} :
    ∀ i, (∀ p < i, ∀ c : sphereSpectrum.StableHomotopyGroup (k - (N + 1 + p : ℕ)), ε p • c = 0) →
      ∀ {e : ℕ} {c : (suspensionSpectrum (sphereWedge N Unit) SphereWedge.base).StableHomotopyGroup k},
        e • stableHomotopyMap (suspensionMap (stageInclusion N i) (stageInclusion_base N i)) k c = 0 →
          ((∏ p ∈ Finset.range i, ε p) * e) • c = 0
  | 0, _, e, c, hc => by
    rw [Finset.range_zero, Finset.prod_empty, one_mul]
    exact (congrArg (e • ·) ((congrArg (fun φ => stableHomotopyMap φ k c)
      (suspensionMap_id (Z := sphereWedge N Unit) (z₀ := SphereWedge.base))).trans
        (congrFun (stableHomotopyMap_id _ k) c))).symm.trans hc
  | i + 1, hε, e, c, hc => by
    have h : e • stableHomotopyMap (coneInclusion (stageAttach N i) SphereWedge.base (loopStage N i).2) k
        (stableHomotopyMap (suspensionMap (stageInclusion N i) (stageInclusion_base N i)) k c) = 0 :=
      (congrArg (e • ·) ((congrFun (stableHomotopyMap_comp _ _ k) c).symm.trans
        (congrArg (fun φ => stableHomotopyMap φ k c) (coneInclusion_stageInclusion N i)))).trans hc
    have := exists_nsmul_eq_zero_of_stage N k i (fun p hp => hε p (Nat.lt_succ_of_lt hp))
      (nsmul_eq_zero_of_cone _ rfl (hε i i.lt_succ_self) h)
    rwa [Finset.prod_range_succ, mul_assoc]

/-- A class of a stem written in another form of its degree. -/
theorem nsmul_mk_eq_zero_congr {k k' : ℤ} (hk : k = k') {n m : ℕ} (h : (m : ℤ) = n + k)
    (h' : (m : ℤ) = n + k') (g : Ω^ (Fin m) (sphereSpectrum.space n) (sphereSpectrum.base n))
    {e : ℕ} (he : e • (StableHomotopyGroup.mk ⟨n, m, h, g⟩ :
      sphereSpectrum.StableHomotopyGroup k) = 0) :
    e • (StableHomotopyGroup.mk ⟨n, m, h', g⟩ : sphereSpectrum.StableHomotopyGroup k') = 0 := by
  subst hk
  exact he

/-- Every class of a stem of positive degree is the class of a loop of a sphere of any large
dimension, and a multiple that kills that loop in the suspension spectrum kills the class. -/
theorem exists_sphereLoop_class {k : ℤ} {j : ℕ} (hk : k = j + 1)
    (c : sphereSpectrum.StableHomotopyGroup k) (N₀ : ℕ) :
    ∃ N, N₀ ≤ N ∧ ∃ f : Ω^ (Fin (N + 1 + j)) (sphereWedge N Unit) SphereWedge.base,
      ∀ e : ℕ, e • suspensionClass f (k := ((N + 1 + j : ℕ) : ℤ)) rfl = 0 → e • c = 0 := by
  obtain ⟨N₁, h₁⟩ := exists_rep_at c
  obtain ⟨N, hN₀, hN₁⟩ : ∃ N, N₀ ≤ N ∧ N₁ ≤ N := ⟨_, le_max_left N₀ N₁, le_max_right N₀ N₁⟩
  obtain ⟨f, hf⟩ := h₁ N (N + 1 + j) (by push_cast; omega) hN₁
  refine ⟨N, hN₀, f, fun e he => hf ▸ ?_⟩
  let k' : ℤ := ((N + 1 + j : ℕ) : ℤ)
  have h := congrArg (cellSphereEquiv N k') (congrArg (wedgeSuspensionEquiv Unit N k') he)
  rw [map_nsmul, map_nsmul, map_zero, map_zero] at h
  have key : cellSphereEquiv N k' (wedgeSuspensionEquiv Unit N k' (suspensionClass f rfl)) =
      StableHomotopyGroup.mk ⟨N, N + 1 + j, by omega, f⟩ := by
    refine congrArg (fun l => StableHomotopyGroup.mk (⟨N, N + 1 + j, by omega, l⟩ :
      sphereSpectrum.Representative (k' - N))) (GenLoop.ext _ _ fun y => ?_)
    show (cellSphereMap N).app 0 ((wedgeSuspensionMap Unit N).app 0 (levelZero _ _ (f y))) = f y
    induction f y using Quot.ind with
    | mk a =>
      rcases a with ⟨r, w⟩ | u
      · refine (cellSphereMap_mk N 0 0 (Nat.zero_add 0) _).trans
          (congrArg (SphereWedge.mk ()) (funext fun i => ?_))
        show Fin.append (fun i : Fin 0 => i.elim0) w (Fin.cast _ (Fin.cast _ i)) = w i
        exact (congrArg _ (Fin.ext (Nat.zero_add _).symm)).trans (Fin.append_right _ w i)
      · rfl
  rw [key] at h
  exact nsmul_mk_eq_zero_congr (by simp only [k']; push_cast; omega) _ _ f h

end StableHomotopy

end Canon

end
