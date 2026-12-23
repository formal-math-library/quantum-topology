import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereSpectrum
import Canon.Other.Proofs.Lemmas.StableHomotopy.Shift
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity

/-!
# Maps from spheres realising stable homotopy classes

A class in degree `k ≥ 0` of a spectrum is the image of a class of a sphere of dimension `k` that
begins at some level, and the negative stable stems vanish.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy
open LinkHomology

/-- Loops of dimension less than `n` in the sphere with collapsed cube of dimension `n`, on any
index set with at most one point, are null-homotopic. -/
theorem genLoop_homotopic_const_sphereWedge {m n : ℕ} (h : m < n)
    (p : Ω^ (Fin m) (SphereWedge n Unit) SphereWedge.base) :
    GenLoop.Homotopic p GenLoop.const := by
  let e := sphereWedgeHomeomorphSphere n
  have := Canon.genLoop_homotopic_const (E := EuclideanSpace ℝ (Fin (n + 1))) (N := Fin m)
    (by simpa using h) (c := e SphereWedge.base)
    ⟨⟨fun y => e (p y), e.continuous.comp p.1.continuous⟩, fun y hy => congrArg e (p.2 y hy)⟩
  obtain ⟨H⟩ := this
  exact ⟨⟨⟨⟨fun q => e.symm (H q), e.symm.continuous.comp (map_continuous H)⟩,
    fun y => (congrArg e.symm (H.apply_zero y)).trans (e.symm_apply_apply (p y)),
    fun y => (congrArg e.symm (H.apply_one y)).trans (e.symm_apply_apply SphereWedge.base)⟩,
    fun t y hy => (congrArg e.symm (H.eq_fst t hy)).trans (e.symm_apply_apply (p y))⟩⟩

/-- The sphere spectrum has trivial stable homotopy in negative degrees. -/
theorem subsingleton_sphereSpectrum_of_neg {k : ℤ} (hk : k < 0) :
    Subsingleton (sphereSpectrum.StableHomotopyGroup k) :=
  Spectrum.subsingleton_stableHomotopyGroup fun a => ⟨0, genLoop_homotopic_const_sphereWedge
    (by have := a.dim_eq; omega) a.loop⟩

/-- Moving the labels of a wedge of spheres along a map of the index sets. -/
def relabelWedge (N : ℕ) {X Y : Type} (f : X → Y) : C(SphereWedge N X, SphereWedge N Y) where
  toFun := Quot.lift (Sum.elim (fun z => SphereWedge.mk (f z.1) z.2) fun _ => SphereWedge.base)
    (by rintro _ _ ⟨z, rfl, rfl, hz⟩; exact SphereWedge.mk_eq_base hz)
  continuous_toFun := continuous_quot_lift _ (Continuous.sumElim
    (continuous_sigma fun x => SphereWedge.continuous_mk (f x)) continuous_const)

/-- The suspension coordinate put in front of a point of a sphere that begins at the level `n₀`. -/
def tailStructure (k n₀ n : ℕ) (t : I) :
    SphereWedge (k + n) (PLift (n₀ ≤ n)) → SphereWedge (k + (n + 1)) (PLift (n₀ ≤ n + 1)) :=
  Quot.lift (Sum.elim (fun z => SphereWedge.mk ⟨Nat.le_succ_of_le z.1.down⟩ (Fin.cons t z.2))
    fun _ => SphereWedge.base) <| by
    rintro a b ⟨⟨x, p⟩, rfl, rfl, i, hi⟩
    exact SphereWedge.mk_eq_base ⟨i.succ, by simpa using hi⟩

theorem continuous_tailStructure (k n₀ n : ℕ) :
    Continuous fun q : I × SphereWedge (k + n) (PLift (n₀ ≤ n)) => tailStructure k n₀ n q.1 q.2 := by
  let F : SphereWedge (k + n) (PLift (n₀ ≤ n)) →
      C(I, SphereWedge (k + (n + 1)) (PLift (n₀ ≤ n + 1))) :=
    Quot.lift (Sum.elim
      (fun z => ⟨fun t => SphereWedge.mk ⟨Nat.le_succ_of_le z.1.down⟩ (Fin.cons t z.2),
        (SphereWedge.continuous_mk _).comp (Continuous.finCons continuous_id continuous_const)⟩)
      fun _ => ContinuousMap.const I SphereWedge.base) <| by
    rintro a b ⟨⟨x, p⟩, rfl, rfl, i, hi⟩
    ext t
    exact SphereWedge.mk_eq_base ⟨i.succ, by simpa using hi⟩
  have hF : Continuous F := by
    refine continuous_quot_lift _ (Continuous.sumElim ?_ continuous_const)
    refine continuous_sigma fun x => ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (SphereWedge.continuous_mk (⟨Nat.le_succ_of_le x.down⟩ : PLift (n₀ ≤ n + 1))).comp
      (Continuous.finCons continuous_snd continuous_fst)
  refine ((hF.comp continuous_snd).eval continuous_fst).congr ?_
  rintro ⟨t, x⟩
  induction x using Quot.ind with
  | mk x => rcases x with z | u <;> rfl

/-- The `k`-fold suspension of the sphere spectrum with the levels below `n₀` replaced by points. -/
def tailSphere (k n₀ : ℕ) : Spectrum where
  space n := sphereWedge (k + n) (PLift (n₀ ≤ n))
  base n := SphereWedge.base
  structureMap n := ⟨fun q => tailStructure k n₀ n q.1 q.2, continuous_tailStructure k n₀ n⟩
  structureMap_collapse n t x h := by
    induction x using Quot.ind with
    | mk x =>
      rcases x with ⟨u, p⟩ | u
      · rcases h with h | h | h
        · exact SphereWedge.mk_eq_base ⟨0, Or.inl (by simpa using h)⟩
        · exact SphereWedge.mk_eq_base ⟨0, Or.inr (by simpa using h)⟩
        · exact congrArg (tailStructure k n₀ n t) h
      · rfl

namespace Spectrum

variable {E : Spectrum}

/-- The iterated suspensions of a loop, at every later level. -/
def stageLoop {k n₀ : ℕ} (f : Ω^ (Fin (k + n₀)) (E.space n₀) (E.base n₀)) :
    ∀ n, n₀ ≤ n → Ω^ (Fin (k + n)) (E.space n) (E.base n) :=
  fun _ h => Nat.leRec (motive := fun n _ => Ω^ (Fin (k + n)) (E.space n) (E.base n)) f
    (fun _ _ g => E.suspendLoop g) h

theorem stageLoop_self {k n₀ : ℕ} (f : Ω^ (Fin (k + n₀)) (E.space n₀) (E.base n₀)) :
    stageLoop f n₀ le_rfl = f :=
  Nat.leRec_self _ _

theorem stageLoop_succ {k n₀ n : ℕ} (f : Ω^ (Fin (k + n₀)) (E.space n₀) (E.base n₀))
    (h : n₀ ≤ n) :
    stageLoop f (n + 1) (Nat.le_succ_of_le h) = E.suspendLoop (stageLoop f n h) :=
  Nat.leRec_succ _ _ h

/-- The map from the sphere beginning at the level `n₀` that is given by a loop there. -/
def realisation {k n₀ : ℕ} (f : Ω^ (Fin (k + n₀)) (E.space n₀) (E.base n₀)) :
    tailSphere k n₀ ⟶ E where
  app n := ⟨Quot.lift (Sum.elim (fun z => stageLoop f n z.1.down z.2) fun _ => E.base n)
      (by rintro _ _ ⟨z, rfl, rfl, hz⟩; exact (stageLoop f n z.1.down).2 _ hz),
    continuous_quot_lift _ (Continuous.sumElim
      (continuous_sigma fun x => (stageLoop f n x.down).1.continuous) continuous_const)⟩
  map_base _ := rfl
  comm n t x := by
    induction x using Quot.ind with
    | mk x =>
      rcases x with ⟨⟨h⟩, p⟩ | u
      · change stageLoop f (n + 1) (Nat.le_succ_of_le h) (Fin.cons t p) =
          E.structureMap n (t, stageLoop f n h p)
        rw [stageLoop_succ f h, suspendLoop_apply, Fin.cons_zero, Fin.tail_cons]
      · exact (E.structureMap_collapse n _ _ (Or.inr (Or.inr rfl))).symm

/-- The fundamental class of a sphere that begins at a level. -/
def tailRepresentative (k n₀ : ℕ) : (tailSphere k n₀).Representative k :=
  ⟨n₀, k + n₀, by push_cast; ring,
    ⟨⟨SphereWedge.mk ⟨le_rfl⟩, SphereWedge.continuous_mk _⟩, fun _ hy => SphereWedge.mk_eq_base hy⟩⟩

end Spectrum

end StableHomotopy

end Canon

end
