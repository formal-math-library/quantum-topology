import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreCofibre
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereAppend
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereLift
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereShell

/-!
# The family of spheres is the fibre of the quotient map

The lift of the family of spheres to the homotopy fibre of the quotient map, followed by the
comparison of the fibre with the loops of the cone and by the identification of the cone with the
Thom spectrum of the trivial bundle, runs along the sweep and then along the lines. Three
deformations of this loop take it to the suspension in the last coordinate.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory OnePoint Topology
open scoped unitInterval Topology
open Topology.Homotopy

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}

namespace ThomDatum.SphereFibration

variable {D : ThomDatum ι}

/-- A point of the Thom spectrum moved by a deformation of the shell. -/
def shellPoint (j : Fin 3) (p : (I × I) × D.SpherePoint q) : D.SpherePoint (q + 1) :=
  (p.2.1, p.2.2.1.append,
    shellVector (shellRadius j) (shellHeight j) ((p.1, p.2.2.1), p.2.2.2))

/-- The moved points depend continuously on the times and the point. -/
theorem continuous_shellPoint (j : Fin 3) : Continuous (shellPoint (D := D) (q := q) j) := by
  have hf : Continuous fun p : (I × I) × D.SpherePoint q => p.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  refine (continuous_fst.comp continuous_snd).prodMk ((Frame.continuous_append.comp hf).prodMk ?_)
  exact (continuous_shellVector (continuous_shellRadius j) (continuous_shellHeight j)
    (shellRadius_zero j) (3 / 2) (shell_out j)).comp
    (f := fun p : (I × I) × D.SpherePoint q => ((p.1, p.2.2.1), p.2.2.2))
    ((continuous_fst.prodMk hf).prodMk (continuous_snd.comp (continuous_snd.comp continuous_snd)))

variable {S : D.SphereFibration}

/-- A class moved by a deformation of the shell. -/
def shellClass (j : Fin 3) (p : (I × I) × Quotient (S.sphereSetoid q)) :
    Quotient (S.sphereSetoid (q + 1)) :=
  Quotient.lift (fun a => Quotient.mk _ (shellPoint j (p.1, a))) (fun a b h => by
    rcases h with ⟨ha, hb⟩ | ⟨g, hg, rfl⟩
    · exact Quotient.sound (Or.inl
        ⟨congrArg (fun v => shellVector (shellRadius j) (shellHeight j) ((p.1, a.2.1), v)) ha,
          congrArg (fun v => shellVector (shellRadius j) (shellHeight j) ((p.1, b.2.1), v)) hb⟩)
    · exact Quotient.sound (Or.inr ⟨g, hg, (Prod.ext rfl (Prod.ext (Frame.append_smul _ _)
        (shellVector_smul _ _ _ _ _ _)) :
          shellPoint j (p.1, D.smulSpherePoint g a) =
            D.smulSpherePoint g (shellPoint j (p.1, a))).symm⟩)) p.2

/-- The moved classes depend continuously on the times and the class. -/
theorem continuous_shellClass (j : Fin 3) : Continuous (shellClass (S := S) (q := q) j) :=
  isQuotientMap_quotient_mk'.continuous_lift_prod_right (g := shellClass (S := S) j)
    (continuous_quotient_mk'.comp (continuous_shellPoint j))

/-- At the ends of the time and over the base point the moved classes are the base point. -/
theorem shellClass_base (j : Fin 3) (b : I) {t : I} {x : Quotient (S.sphereSetoid q)}
    (h : t = 0 ∨ t = 1 ∨ x = S.sphereSource.base (q + 1)) :
    shellClass j ((b, t), x) = S.sphereThom.base (q + 1) := by
  rcases or_assoc.2 h with ht | rfl
  · induction x using Quotient.inductionOn with
    | _ a => exact Quotient.sound (Or.inl ⟨shellVector_end j b ht _ _, rfl⟩)
  · exact Quotient.sound (Or.inl ⟨rfl, rfl⟩)

/-- The moved classes of a loop depend continuously on the time of the deformation and the
coordinates of the cube. -/
theorem continuous_shellClass_loop (j : Fin 3) {m : ℕ}
    (f : Ω^ (Fin m) (S.sphereSource.space (q + 1)) (S.sphereSource.base (q + 1))) :
    Continuous fun z : I × (Fin (m + 1) → I) =>
      shellClass j ((z.1, σ (z.2 (Fin.last m))), f (Fin.init z.2)) := by
  have hlast : Continuous fun z : I × (Fin (m + 1) → I) => σ (z.2 (Fin.last m)) :=
    unitInterval.continuous_symm.comp ((continuous_apply (Fin.last m)).comp continuous_snd)
  have hinit : Continuous fun z : I × (Fin (m + 1) → I) => Fin.init z.2 :=
    continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_snd
  exact (continuous_shellClass j).comp
    ((continuous_fst.prodMk hlast).prodMk (f.1.continuous.comp hinit))

/-- A loop moved by a deformation at one time, the cube's last coordinate reversed as time. -/
def shellLoop (j : Fin 3) (b : I) {m : ℕ}
    (f : Ω^ (Fin m) (S.sphereSource.space (q + 1)) (S.sphereSource.base (q + 1))) :
    Ω^ (Fin (m + 1)) (S.sphereThom.space (q + 1)) (S.sphereThom.base (q + 1)) :=
  ⟨⟨fun y => shellClass j ((b, σ (y (Fin.last m))), f (Fin.init y)),
    (continuous_shellClass_loop j f).comp (f := fun y => (b, y))
      (continuous_const.prodMk continuous_id)⟩,
    fun y ⟨i, hi⟩ => by
      refine shellClass_base j b ?_
      rcases Fin.eq_castSucc_or_eq_last i with ⟨l, rfl⟩ | rfl
      · exact Or.inr (Or.inr (f.2 _ ⟨l, hi⟩))
      · rcases hi with h | h
        · exact Or.inr (Or.inl (by simp [h]))
        · exact Or.inl (by simp [h])⟩

/-- Each deformation is a homotopy of loops. -/
theorem homotopic_shellLoop (j : Fin 3) {m : ℕ}
    (f : Ω^ (Fin m) (S.sphereSource.space (q + 1)) (S.sphereSource.base (q + 1))) :
    GenLoop.Homotopic (shellLoop j 0 f) (shellLoop j 1 f) :=
  ⟨⟨⟨⟨fun z : I × (Fin (m + 1) → I) =>
      shellClass j ((z.1, σ (z.2 (Fin.last m))), f (Fin.init z.2)),
    continuous_shellClass_loop j f⟩,
    fun _ => rfl, fun _ => rfl⟩,
    fun b y hy => ((shellLoop j b f).2 y hy).trans ((shellLoop j 0 f).2 y hy).symm⟩⟩

/-- Consecutive deformations agree where they meet. -/
theorem shellLoop_meet (j : Fin 2) {m : ℕ}
    (f : Ω^ (Fin m) (S.sphereSource.space (q + 1)) (S.sphereSource.base (q + 1))) :
    shellLoop j.castSucc 1 f = shellLoop j.succ 0 f := by
  refine GenLoop.ext _ _ fun y => ?_
  show shellClass j.castSucc ((1, σ (y (Fin.last m))), f (Fin.init y)) =
    shellClass j.succ ((0, σ (y (Fin.last m))), f (Fin.init y))
  induction (f (Fin.init y) : Quotient (S.sphereSetoid q)) using Quotient.inductionOn with
  | _ a => exact congrArg (Quotient.mk _) (Prod.ext rfl (Prod.ext rfl (shellVector_meet j _ _ _)))

/-- The last deformation ends at the loop with the last coordinate appended. -/
theorem shellLoop_two_one {m : ℕ}
    (f : Ω^ (Fin m) (S.sphereSource.space (q + 1)) (S.sphereSource.base (q + 1))) :
    shellLoop 2 1 f = S.appendLoop f := by
  refine GenLoop.ext _ _ fun y => ?_
  show shellClass 2 ((1, σ (y (Fin.last m))), f (Fin.init y)) =
    S.appendSphereClass (y (Fin.last m), f (Fin.init y))
  induction (f (Fin.init y) : Quotient (S.sphereSetoid q)) using Quotient.inductionOn with
  | _ a =>
    rw [appendSphereClass_mk]
    refine congrArg (Quotient.mk _) (Prod.ext rfl (Prod.ext rfl ?_))
    exact (shellVector_last _ _ _).trans (by rw [unitInterval.symm_symm])

/-- The first deformation begins at a loop homotopic to the appended one. -/
theorem homotopic_shellLoop_appendLoop {m : ℕ}
    (f : Ω^ (Fin m) (S.sphereSource.space (q + 1)) (S.sphereSource.base (q + 1))) :
    GenLoop.Homotopic (shellLoop 0 0 f) (S.appendLoop f) :=
  ((homotopic_shellLoop 0 f).trans ((homotopic_of_eq (shellLoop_meet 0 f)).trans
    ((homotopic_shellLoop 1 f).trans ((homotopic_of_eq (shellLoop_meet 1 f)).trans
      (homotopic_shellLoop 2 f))))).trans (homotopic_of_eq (shellLoop_two_one f))

variable {N' : Subgroup D.K} {hN' : IsClosed (N' : Set D.K)} (hge : N' ≤ S.group)
  (hle : S.group ≤ N')

/-- In the first half of the time the deformations begin with the sweep, in the Thom spectrum. -/
theorem zeroSection_sweepClass {t : I} (ht : (t : ℝ) ≤ 1 / 2) (u : I)
    (hu : (u : ℝ) = 1 - 2 * t) (x : Quotient (S.sphereSetoid q)) :
    zeroClass hge (sweepClass N' hN' hle (u, x)) = shellClass 0 ((0, t), x) := by
  induction x using Quotient.inductionOn with
  | _ a =>
    exact congrArg (Quotient.mk _)
      (Prod.ext rfl (Prod.ext rfl (shellVector_sweep ht u hu _ _).symm))

/-- In the second half they begin with the lines through the collapse. -/
theorem lineClass_sphereClass {t : I} (ht : 1 / 2 ≤ (t : ℝ)) (s : I)
    (hs : (s : ℝ) = 2 * t - 1) (x : Quotient (S.sphereSetoid q)) :
    lineClass (S := S) (s, S.sphereClass x) = shellClass 0 ((0, t), x) := by
  induction x using Quotient.inductionOn with
  | _ a =>
    obtain ⟨h, hh⟩ := S.exists_rotated a
    rw [S.sphereClass_mk hh]
    refine (Quotient.sound (Or.inr ⟨(h : D.K), h.2, Prod.ext rfl (Prod.ext rfl ?_)⟩)).symm
    exact shellVector_line ht s hs S.last (D.ρ (h : D.K)) a.2.1 a.2.2 hh

variable (hD : D.N ≤ N')

/-- The lift, compared with the loops of the Thom spectrum of the trivial bundle, is the loop at
which the first deformation begins. -/
theorem deloop_mapLoop_sphereLift {m : ℕ}
    (f : Ω^ (Fin m) (S.sphereSource.space (q + 1)) (S.sphereSource.base (q + 1))) :
    Spectrum.deloop S.sphereThom (Spectrum.mapLoop
      (((sphereLift N' hN' hle hD ≫ Spectrum.fibreToCofibreLoop _) ≫
        Spectrum.loopMap (coneToThom hge hD)) ≫ S.sphereThom.reverse) f) = shellLoop 0 0 f := by
  refine GenLoop.ext _ _ fun y => ?_
  show (coneToThom (hN' := hN') hge hD).app (q + 1)
      (Spectrum.fibreCofibreLoop (widen (D := D) N' hN' hD)
        ((sphereLift N' hN' hle hD).app (q + 1) (f (Fin.init y))) (σ (y (Fin.last m)))) =
    shellClass 0 ((0, σ (y (Fin.last m))), f (Fin.init y))
  generalize σ (y (Fin.last m)) = t
  generalize f (Fin.init y) = x
  refine (congrArg ((coneToThom (hN' := hN') hge hD).app (q + 1)) (Path.trans_apply _ _ _)).trans ?_
  split_ifs with ht
  · exact zeroSection_sweepClass hge hle ht _
      (unitInterval.coe_symm_eq _) x
  · exact lineClass_sphereClass (not_le.1 ht).le _ rfl x

/-- The lift of the family of spheres to the homotopy fibre of the quotient map is a stable
equivalence. -/
theorem stableEquivalences_sphereLift (hge : N' ≤ S.group) :
    stableEquivalences (sphereLift (S := S) N' hN' hle hD) := by
  intro k
  have hν := Spectrum.fibreToCofibreLoop_mem (widen (D := D) N' hN' hD) k
  have hc := Spectrum.loopMap_mem (stableEquivalences_coneToThom (hN' := hN') hge hD hle) k
  have hr : Function.Bijective (Spectrum.stableHomotopyMap S.sphereThom.reverse k) := by
    have e : ∀ c, Spectrum.stableHomotopyMap S.sphereThom.reverse k
        (Spectrum.stableHomotopyMap S.sphereThom.reverse k c) = c := fun c => by
      rw [← Function.comp_apply (f := Spectrum.stableHomotopyMap _ k),
        ← Spectrum.stableHomotopyMap_comp, Spectrum.reverse_comp_reverse,
        Spectrum.stableHomotopyMap_id, id]
    exact Function.bijective_iff_has_inverse.2 ⟨_, e, e⟩
  have hg := S.stableEquivalences_of_homotopic_appendLoop
    (((sphereLift N' hN' hle hD ≫ Spectrum.fibreToCofibreLoop _) ≫
        Spectrum.loopMap (coneToThom hge hD)) ≫ S.sphereThom.reverse)
    (fun q m f => (homotopic_of_eq (deloop_mapLoop_sphereLift hge hle hD f)).trans
      (homotopic_shellLoop_appendLoop f)) k
  rw [Spectrum.stableHomotopyMap_comp, Spectrum.stableHomotopyMap_comp,
    Spectrum.stableHomotopyMap_comp] at hg
  exact (hν.of_comp_iff' _).1 ((hc.of_comp_iff' _).1 ((hr.of_comp_iff' _).1 hg))

end ThomDatum.SphereFibration

end StableHomotopy

end Canon

end
