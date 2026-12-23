import Canon.Other.Proofs.Lemmas.StableHomotopy.EqualClasses
import Canon.Other.Proofs.Lemmas.StableHomotopy.HomotopicMaps
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereRealisation

/-!
# Morphisms from suspended sphere spectra given by loops

A sphere that begins at some level includes in the suspended sphere spectrum by a stable
equivalence. A loop of dimension `k + n` in the space `n` of a spectrum therefore gives a morphism
out of the `k`-fold suspension of the sphere spectrum in the stable homotopy category, which
depends only on the class of the loop.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy
open LinkHomology

/-- The inclusion of a sphere that begins at a level in the suspended sphere spectrum. -/
def tailInclusion (k n : ℕ) : tailSphere k n ⟶ sphereSpectrum.shift k where
  app _ := relabelWedge _ fun _ => ()
  map_base _ := rfl
  comm m t x := by
    induction x using Quot.ind with
    | mk x => rcases x with z | u <;> rfl

/-- The inclusion of a sphere that begins at a level in the one that begins a level earlier. -/
def tailStep (k n : ℕ) : tailSphere k (n + 1) ⟶ tailSphere k n where
  app _ := relabelWedge _ fun h => ⟨(Nat.le_succ n).trans h.down⟩
  map_base _ := rfl
  comm m t x := by
    induction x using Quot.ind with
    | mk x => rcases x with z | u <;> rfl

/-- The inclusions of spheres that begin at levels are compatible. -/
theorem tailStep_comp (k n : ℕ) :
    tailStep k n ≫ tailInclusion k n = tailInclusion k (n + 1) := by
  refine Spectrum.Hom.ext (funext fun m => ContinuousMap.ext fun x => ?_)
  induction x using Quot.ind with
  | mk x => rcases x with z | u <;> rfl

open Spectrum

/-- A map of spectra that has a continuous inverse in every level from some level on is a stable
equivalence. -/
theorem stableEquivalences_of_eventually_inverse {E F : Spectrum} (φ : E ⟶ F) (n₀ : ℕ)
    (ψ : ∀ n, n₀ ≤ n → C(F.space n, E.space n)) (hψ : ∀ n h y, φ.app n (ψ n h y) = y)
    (hφ : ∀ n h x, ψ n h (φ.app n x) = x) : stableEquivalences φ := by
  intro k
  have hbase : ∀ n h, ψ n h (F.base n) = E.base n := fun n h =>
    (congrArg (ψ n h) (φ.map_base n).symm).trans (hφ n h _)
  refine ⟨?_, ?_⟩
  · rintro ⟨a⟩ ⟨b⟩ e
    obtain ⟨i, j, h⟩ := exists_areHomotopic_of_mk_eq
      (a := a.map φ) (b := b.map φ) e
    replace h := h.suspendIter n₀
    rw [← Representative.suspendIter_add, ← Representative.suspendIter_add,
      ← Representative.map_suspendIter, ← Representative.map_suspendIter] at h
    refine ((StableHomotopyGroup.mk_suspendIter (i + n₀) a).symm.trans ?_).trans
      (StableHomotopyGroup.mk_suspendIter (j + n₀) b)
    have hn : n₀ ≤ (a.suspendIter (i + n₀)).index := by
      rw [Representative.index_suspendIter]; omega
    generalize a.suspendIter (i + n₀) = a' at h hn ⊢
    generalize b.suspendIter (j + n₀) = b' at h ⊢
    obtain ⟨n, m, hm, f⟩ := a'
    obtain ⟨n', m', hm', g⟩ := b'
    obtain ⟨n'', m'', hm'', f'', g'', H, ea, eb⟩ := h
    obtain ⟨rfl, ea⟩ := Sigma.mk.inj ea
    obtain ⟨rfl, ea⟩ := Sigma.mk.inj (eq_of_heq ea)
    obtain rfl : mapLoop φ f = f'' := congrArg PSigma.snd (eq_of_heq ea)
    obtain ⟨rfl, eb⟩ := Sigma.mk.inj eb
    obtain ⟨rfl, eb⟩ := Sigma.mk.inj (eq_of_heq eb)
    obtain rfl : mapLoop φ g = g'' := congrArg PSigma.snd (eq_of_heq eb)
    refine Quot.sound (Step.homotopic hm ?_)
    have H' := Nonempty.map (fun K => K.compContinuousMap (ψ _ hn)) H
    refine cast ?_ H'
    congr 2 <;> exact ContinuousMap.ext fun y => hφ _ hn _
  · rintro ⟨a⟩
    have hn : n₀ ≤ (a.suspendIter n₀).index := by
      rw [Representative.index_suspendIter]; omega
    let b := a.suspendIter n₀
    refine ⟨StableHomotopyGroup.mk ⟨b.index, b.dim, b.dim_eq,
      ⟨(ψ b.index hn).comp b.loop.1, fun y hy =>
        (congrArg (ψ b.index hn) (b.loop.2 y hy)).trans (hbase _ _)⟩⟩, ?_⟩
    refine Eq.trans (congrArg StableHomotopyGroup.mk ?_) (StableHomotopyGroup.mk_suspendIter n₀ a)
    exact congrArg (fun g => (⟨b.index, b.dim, b.dim_eq, g⟩ : F.Representative k))
      (GenLoop.ext _ _ fun y => hψ _ _ _)

/-- The inclusion of a sphere that begins at a level is a stable equivalence. -/
theorem tailInclusion_mem (k n : ℕ) : stableEquivalences (tailInclusion k n) :=
  stableEquivalences_of_eventually_inverse _ n
    (fun _ h => relabelWedge _ fun _ => PLift.up h)
    (fun _ _ x => by
      induction x using Quot.ind with
      | mk x => rcases x with ⟨⟨⟩, p⟩ | u <;> rfl)
    fun _ _ x => by
      induction x using Quot.ind with
      | mk x => rcases x with ⟨⟨h'⟩, p⟩ | u <;> rfl

/-- The inclusion of a sphere that begins at a level is invertible in the stable category. -/
instance (k n : ℕ) : IsIso (stableEquivalences.Q.map (tailInclusion k n)) :=
  MorphismProperty.Q_inverts _ _ (tailInclusion_mem k n)

/-- Maps of spectra commute with the suspensions of a loop. -/
theorem mapLoop_stageLoop {E F : Spectrum} (φ : E ⟶ F) {k n₀ : ℕ}
    (f : Ω^ (Fin (k + n₀)) (E.space n₀) (E.base n₀)) :
    ∀ {n} (h : n₀ ≤ n), mapLoop φ (stageLoop f n h) = stageLoop (mapLoop φ f) n h := by
  refine fun {n} h => Nat.le_induction ?_ ?_ n h
  · rw [stageLoop_self, stageLoop_self]
  · intro n hn ih
    refine (congrArg (mapLoop φ) (stageLoop_succ f hn)).trans
      (Eq.trans ?_ (stageLoop_succ _ hn).symm)
    exact (GenLoop.ext _ _ fun _ => φ.comm _ _ _).trans (congrArg F.suspendLoop ih)

/-- The suspensions of a suspended loop are those of the loop. -/
theorem stageLoop_suspendLoop {E : Spectrum} {k n₀ : ℕ}
    (f : Ω^ (Fin (k + n₀)) (E.space n₀) (E.base n₀)) :
    ∀ {n} (h : n₀ + 1 ≤ n), stageLoop (k := k) (n₀ := n₀ + 1) (E.suspendLoop f) n h =
      stageLoop f n ((Nat.le_succ n₀).trans h) := by
  refine fun {n} h => Nat.le_induction ?_ ?_ n h
  · exact (stageLoop_self (k := k) (n₀ := n₀ + 1) (E.suspendLoop f)).trans
      (((stageLoop_succ f le_rfl).trans (congrArg E.suspendLoop (stageLoop_self f))).symm)
  · intro n hn ih
    exact ((stageLoop_succ _ hn).trans (congrArg E.suspendLoop ih)).trans
      (stageLoop_succ f ((Nat.le_succ n₀).trans hn)).symm

/-- The map given by a loop, followed by a map of spectra, is given by the image of the loop. -/
theorem realisation_comp {E F : Spectrum} (φ : E ⟶ F) {k n₀ : ℕ}
    (f : Ω^ (Fin (k + n₀)) (E.space n₀) (E.base n₀)) :
    realisation f ≫ φ = realisation (mapLoop φ f) := by
  refine Spectrum.Hom.ext (funext fun l => ContinuousMap.ext fun x => ?_)
  induction x using Quot.ind with
  | mk x =>
    rcases x with ⟨⟨h⟩, p⟩ | u
    · exact DFunLike.congr_fun (mapLoop_stageLoop φ f h) p
    · exact φ.map_base l

/-- On the sphere that begins one level later the map given by a loop is given by its
suspension. -/
theorem tailStep_realisation {E : Spectrum} {k n₀ : ℕ}
    (f : Ω^ (Fin (k + n₀)) (E.space n₀) (E.base n₀)) :
    tailStep k n₀ ≫ realisation f = realisation (k := k) (n₀ := n₀ + 1) (E.suspendLoop f) := by
  refine Spectrum.Hom.ext (funext fun l => ContinuousMap.ext fun x => ?_)
  induction x using Quot.ind with
  | mk x =>
    rcases x with ⟨⟨h⟩, p⟩ | u
    · exact (DFunLike.congr_fun (stageLoop_suspendLoop f h) p).symm
    · rfl

/-- The morphism of the stable homotopy category given by a loop. -/
def loopMorphism {E : Spectrum} {k n : ℕ} (f : Ω^ (Fin (k + n)) (E.space n) (E.base n)) :
    HomotopyClasses (sphereSpectrum.shift k) E :=
  inv (stableEquivalences.Q.map (tailInclusion k n)) ≫
    stableEquivalences.Q.map (realisation f)

/-- A loop and its suspension give one morphism. -/
theorem loopMorphism_suspendLoop {E : Spectrum} {k n : ℕ}
    (f : Ω^ (Fin (k + n)) (E.space n) (E.base n)) :
    loopMorphism (k := k) (n := n + 1) (E.suspendLoop f) = loopMorphism f := by
  rw [loopMorphism, loopMorphism, IsIso.inv_comp_eq, ← tailStep_comp,
    ← tailStep_realisation, Functor.map_comp, Functor.map_comp, Category.assoc,
    IsIso.hom_inv_id_assoc]

/-- Homotopic loops give one morphism. -/
theorem loopMorphism_homotopic {E : Spectrum} {k n : ℕ}
    {f g : Ω^ (Fin (k + n)) (E.space n) (E.base n)}
    (h : GenLoop.Homotopic f g) : loopMorphism f = loopMorphism g := by
  obtain ⟨K⟩ := h
  let F : Ω^ (Fin (k + n)) (E.paths.space n) (E.paths.base n) :=
    ⟨⟨fun y => (⟨fun s => K (s, y), (map_continuous K).comp
        (continuous_id.prodMk continuous_const)⟩ : C(I, E.space n)),
      ContinuousMap.continuous_of_continuous_uncurry _
        ((map_continuous K).comp (continuous_snd.prodMk continuous_fst))⟩,
      fun y hy => ContinuousMap.ext fun s => (K.eq_fst s hy).trans (f.2 y hy)⟩
  refine congrArg (_ ≫ ·) (Spectrum.Q_map_eq_of_homotopy (realisation F) ?_ ?_)
  · refine (realisation_comp _ F).trans (congrArg realisation (GenLoop.ext _ _ fun y => ?_))
    exact K.apply_zero y
  · refine (realisation_comp _ F).trans (congrArg realisation (GenLoop.ext _ _ fun y => ?_))
    exact K.apply_one y

/-- A representative in degree `k` is a loop of dimension `k` more than its index. -/
def degreeLoop {E : Spectrum} {k : ℕ} (a : E.Representative k) :
    Ω^ (Fin (k + a.index)) (E.space a.index) (E.base a.index) :=
  (show a.dim = k + a.index by have := a.dim_eq; omega) ▸ a.loop

/-- The morphism from the suspended sphere spectrum given by a class. -/
def sphereMorphism (k : ℕ) (E : Spectrum) :
    E.StableHomotopyGroup k → HomotopyClasses (sphereSpectrum.shift k) E :=
  Quot.lift (fun a => loopMorphism (degreeLoop a)) <| by
    rintro a b (⟨n, m, h, f, g, H, rfl, rfl⟩ | rfl)
    · obtain rfl : m = k + n := by omega
      exact loopMorphism_homotopic H
    · obtain ⟨n, m, h, f⟩ := a
      obtain rfl : m = k + n := by omega
      exact (loopMorphism_suspendLoop f).symm

/-- The morphism given by the image of a class is the composite with the map. -/
theorem sphereMorphism_natural (k : ℕ) {E F : Spectrum} (φ : E ⟶ F)
    (c : E.StableHomotopyGroup k) :
    sphereMorphism k F (stableHomotopyMap φ k c) =
      sphereMorphism k E c ≫ stableEquivalences.Q.map φ := by
  obtain ⟨n, m, h, f⟩ := c
  obtain rfl : m = k + n := by omega
  change inv _ ≫ stableEquivalences.Q.map (realisation (mapLoop φ f)) =
    (inv _ ≫ stableEquivalences.Q.map (realisation f)) ≫ _
  rw [Category.assoc, ← Functor.map_comp, realisation_comp]

/-- The identity of the `(k + n)`-sphere, in level `n` of the suspended sphere spectrum. -/
def shiftRepresentative (k n : ℕ) : (sphereSpectrum.shift k).Representative k :=
  ⟨n, k + n, by push_cast; ring,
    ⟨⟨SphereWedge.mk (), SphereWedge.continuous_mk _⟩, fun _ hy => SphereWedge.mk_eq_base hy⟩⟩

/-- The suspension of the identity of a sphere is that of the next sphere. -/
theorem suspend_shiftRepresentative (k n : ℕ) :
    (shiftRepresentative k n).suspend = shiftRepresentative k (n + 1) := by
  refine congrArg (fun g => (⟨n + 1, k + n + 1, by push_cast; ring, g⟩ :
    (sphereSpectrum.shift k).Representative k)) ?_
  exact GenLoop.ext _ _ fun y =>
    congrArg (SphereWedge.mk (X := Unit) ()) (Fin.cons_self_tail y)

/-- The identities of all spheres of a suspended sphere spectrum give one class. -/
theorem mk_shiftRepresentative (k : ℕ) :
    ∀ n, StableHomotopyGroup.mk (shiftRepresentative k n) =
      StableHomotopyGroup.mk (shiftRepresentative k 0)
  | 0 => rfl
  | n + 1 => (congrArg StableHomotopyGroup.mk (suspend_shiftRepresentative k n)).symm.trans
      ((Quot.sound (Step.suspend _)).symm.trans (mk_shiftRepresentative k n))

/-- The class of the identities of the spheres gives the identity morphism. -/
theorem sphereMorphism_shiftRepresentative (k : ℕ) :
    sphereMorphism k (sphereSpectrum.shift k) (.mk (shiftRepresentative k 0)) = 𝟙 _ := by
  let f : Ω^ (Fin (k + 0)) ((sphereSpectrum.shift k).space 0)
      ((sphereSpectrum.shift k).base 0) := (shiftRepresentative k 0).loop
  change inv (stableEquivalences.Q.map (tailInclusion k 0)) ≫
    stableEquivalences.Q.map (realisation f) = _
  rw [IsIso.inv_comp_eq, Category.comp_id]
  refine congrArg _ (Spectrum.Hom.ext (funext fun l => ContinuousMap.ext fun x => ?_))
  have key : ∀ {n} (h : 0 ≤ n), stageLoop f n h = (shiftRepresentative k n).loop := by
    refine fun {n} h => Nat.le_induction ?_ ?_ n h
    · exact stageLoop_self f
    · intro n hn ih
      refine ((stageLoop_succ f hn).trans
        (congrArg (sphereSpectrum.shift k).suspendLoop ih)).trans ?_
      exact GenLoop.ext _ _ fun y =>
        congrArg (SphereWedge.mk (X := Unit) ()) (Fin.cons_self_tail y)
  induction x using Quot.ind with
  | mk x =>
    rcases x with ⟨⟨h⟩, p⟩ | u
    · exact DFunLike.congr_fun (key h) p
    · rfl

namespace Spectrum

/-- A shift by zero places is the spectrum itself. -/
def shiftZeroIso (E : Spectrum) : E.shift 0 ≅ E where
  hom :=
    { app := fun n => E.levelCast (Nat.zero_add n)
      map_base := fun n => E.levelCast_base (Nat.zero_add n)
      comm := fun n => E.levelCast_structureMap (Nat.zero_add n) (Nat.zero_add (n + 1)) }
  inv :=
    { app := fun n => E.levelCast (Nat.zero_add n).symm
      map_base := fun n => E.levelCast_base (Nat.zero_add n).symm
      comm := fun n => E.levelCast_structureMap (Nat.zero_add n).symm (Nat.zero_add (n + 1)).symm }
  hom_inv_id := Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x => by
    exact E.levelCast_levelCast (Nat.zero_add n) _ x)
  inv_hom_id := Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x => by
    exact E.levelCast_levelCast (Nat.zero_add n).symm _ x)

end Spectrum

end StableHomotopy

end Canon

end
