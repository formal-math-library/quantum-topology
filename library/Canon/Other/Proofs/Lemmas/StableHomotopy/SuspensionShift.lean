import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreMap
import Canon.Other.Proofs.Lemmas.StableHomotopy.SuspensionHomotopy
import Canon.Other.Proofs.Lemmas.StableHomotopy.TwistEquiv

/-!
# Suspension spectra of suspended spaces

The suspension spectrum of the smash product of the `d`-sphere with a based space is the suspension
spectrum of the space moved up by `d`, so its stable homotopy is that of the space `d` degrees down.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Spectrum Topology.Homotopy

/-- Two cubes side by side, the first one first. -/
def joinCube {d n : ℕ} (u : Fin n → I) (w : Fin d → I) : Fin (d + n) → I :=
  fun i => Fin.append u w (Fin.cast (Nat.add_comm d n) i)

/-- The first cube of two cubes side by side. -/
def firstCube {d n : ℕ} (v : Fin (d + n) → I) : Fin n → I :=
  fun i => v (Fin.cast (Nat.add_comm n d) (Fin.castAdd d i))

/-- The second cube of two cubes side by side. -/
def secondCube {d n : ℕ} (v : Fin (d + n) → I) : Fin d → I :=
  fun i => v (Fin.cast (Nat.add_comm n d) (Fin.natAdd n i))

theorem firstCube_joinCube {d n : ℕ} (u : Fin n → I) (w : Fin d → I) :
    firstCube (joinCube u w) = u :=
  funext fun i => by simp [firstCube, joinCube]

theorem secondCube_joinCube {d n : ℕ} (u : Fin n → I) (w : Fin d → I) :
    secondCube (joinCube u w) = w :=
  funext fun i => by simp [secondCube, joinCube]

theorem joinCube_firstCube_secondCube {d n : ℕ} (v : Fin (d + n) → I) :
    joinCube (firstCube v) (secondCube v) = v := by
  funext i
  obtain ⟨j, rfl⟩ : ∃ j : Fin (n + d), Fin.cast (Nat.add_comm n d) j = i :=
    ⟨Fin.cast (Nat.add_comm d n) i, by simp⟩
  induction j using Fin.addCases <;> simp [joinCube, firstCube, secondCube]

theorem joinCube_cons {d n : ℕ} (t : I) (u : Fin n → I) (w : Fin d → I) :
    joinCube (Fin.cons t u) w = (Fin.cons t (joinCube u w) : Fin (d + n + 1) → I) := by
  funext i
  induction i using Fin.cases with
  | zero =>
    rw [Fin.cons_zero]
    simp only [joinCube]
    rw [show Fin.cast (Nat.add_comm d (n + 1)) 0 = Fin.castAdd d (0 : Fin (n + 1)) from
      Fin.ext rfl, Fin.append_left, Fin.cons_zero]
  | succ i =>
    rw [Fin.cons_succ]
    simp only [joinCube]
    obtain ⟨j, rfl⟩ : ∃ j : Fin (n + d), Fin.cast (Nat.add_comm n d) j = i :=
      ⟨Fin.cast (Nat.add_comm d n) i, by simp⟩
    induction j using Fin.addCases with
    | left j =>
      rw [show Fin.cast (Nat.add_comm d (n + 1))
          (Fin.cast (Nat.add_comm n d) (Fin.castAdd d j)).succ = Fin.castAdd d j.succ from
        Fin.ext (by simp)]
      simp
    | right j =>
      rw [show Fin.cast (Nat.add_comm d (n + 1))
          (Fin.cast (Nat.add_comm n d) (Fin.natAdd n j)).succ = Fin.natAdd (n + 1) j from
        Fin.ext (by simp; omega)]
      simp

theorem continuous_joinCube (d n : ℕ) :
    Continuous fun p : (Fin n → I) × (Fin d → I) => joinCube p.1 p.2 :=
  continuous_pi fun i => by
    obtain ⟨j, rfl⟩ : ∃ j : Fin (n + d), Fin.cast (Nat.add_comm n d) j = i :=
      ⟨Fin.cast (Nat.add_comm d n) i, by simp⟩
    induction j using Fin.addCases with
    | left j =>
      simpa [joinCube, Function.comp_def] using (continuous_apply j).comp continuous_fst
    | right j =>
      simpa [joinCube, Function.comp_def] using (continuous_apply j).comp continuous_snd

theorem continuous_firstCube (d n : ℕ) :
    Continuous (firstCube : (Fin (d + n) → I) → Fin n → I) :=
  continuous_pi fun _ => continuous_apply _

theorem continuous_secondCube (d n : ℕ) :
    Continuous (secondCube : (Fin (d + n) → I) → Fin d → I) :=
  continuous_pi fun _ => continuous_apply _

/-- Two cubes side by side are on the boundary when one of them is. -/
theorem joinCube_mem_boundary {d n : ℕ} {u : Fin n → I} {w : Fin d → I} :
    joinCube u w ∈ Cube.boundary (Fin (d + n)) ↔
      u ∈ Cube.boundary (Fin n) ∨ w ∈ Cube.boundary (Fin d) := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, rfl⟩ : ∃ j : Fin (n + d), Fin.cast (Nat.add_comm n d) j = i :=
      ⟨Fin.cast (Nat.add_comm d n) i, by simp⟩
    induction j using Fin.addCases with
    | left j => exact .inl ⟨j, by simpa [joinCube] using hi⟩
    | right j => exact .inr ⟨j, by simpa [joinCube] using hi⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨Fin.cast (Nat.add_comm n d) (Fin.castAdd d i), by simpa [joinCube] using hi⟩
    · exact ⟨Fin.cast (Nat.add_comm n d) (Fin.natAdd n i), by simpa [joinCube] using hi⟩

variable (Y : TopCat.{0}) (y₀ : Y) (d : ℕ)

/-- The smash product of the `d`-sphere with a based space, as a space. -/
abbrev sphereSmash : TopCat.{0} := TopCat.of (SuspensionSpace Y y₀ d)

/-- The base point of the smash product of the `d`-sphere with a based space. -/
abbrev sphereSmashBase : sphereSmash Y y₀ d := (suspensionSpectrum Y y₀).base d

/-- A cube and a point of the smash product as a point of a higher smash product. -/
def smashJoin (n : ℕ) (p : (Fin n → I) × sphereSmash Y y₀ d) : SuspensionSpace Y y₀ (d + n) :=
  Quot.lift (fun a => Quot.mk _ (joinCube p.1 a.1, a.2))
    (fun _ _ h => Quot.sound
      ⟨h.1.imp_left fun hb => joinCube_mem_boundary.2 (.inr hb),
        h.2.imp_left fun hb => joinCube_mem_boundary.2 (.inr hb)⟩) p.2

theorem smashJoin_of_isCollapsed {n : ℕ} {p : (Fin n → I) × sphereSmash Y y₀ d}
    (h : IsCollapsed (sphereSmash Y y₀ d) (sphereSmashBase Y y₀ d) n p) :
    smashJoin Y y₀ d n p = (suspensionSpectrum Y y₀).base (d + n) := by
  obtain ⟨u, c⟩ := p
  induction c using Quot.ind with
  | mk a =>
    refine (mk_eq_base_iff Y y₀ (d + n) (joinCube u a.1, a.2)).2 (h.elim
      (fun hu => Or.inl (joinCube_mem_boundary.2 (.inl hu))) fun hc => ?_)
    exact ((mk_eq_base_iff Y y₀ d a).1 hc).imp_left fun hb => joinCube_mem_boundary.2 (.inr hb)

theorem continuous_smashJoin (n : ℕ) : Continuous (smashJoin Y y₀ d n) :=
  isQuotientMap_quot_mk.continuous_lift_prod_right (g := smashJoin Y y₀ d n)
    (continuous_quot_mk.comp (((continuous_joinCube d n).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)))

/-- The suspension spectrum of a smash product with a sphere maps to the moved up suspension
spectrum. -/
def smashShiftMap : suspensionSpectrum (sphereSmash Y y₀ d) (sphereSmashBase Y y₀ d) ⟶
    (suspensionSpectrum Y y₀).shift d where
  app n := ⟨Quot.lift (smashJoin Y y₀ d n) fun _ _ h =>
      (smashJoin_of_isCollapsed Y y₀ d h.1).trans (smashJoin_of_isCollapsed Y y₀ d h.2).symm,
    continuous_quot_lift _ (continuous_smashJoin Y y₀ d n)⟩
  map_base n := smashJoin_of_isCollapsed Y y₀ d
    (p := ((fun _ => 0 : Fin n → I), sphereSmashBase Y y₀ d)) (Or.inr rfl)
  comm n t x := by
    induction x using Quot.ind with
    | mk a =>
      obtain ⟨u, c⟩ := a
      induction c using Quot.ind with
      | mk b =>
        exact congrArg (fun v => (Quot.mk _ (v, b.2) : SuspensionSpace Y y₀ (d + n + 1)))
          (joinCube_cons t u b.1)

/-- A point of a higher smash product split into a cube and a point of the smash product. -/
def smashSplit (n : ℕ) (a : (Fin (d + n) → I) × Y) :
    SuspensionSpace (sphereSmash Y y₀ d) (sphereSmashBase Y y₀ d) n :=
  Quot.mk _ (firstCube a.1, Quot.mk _ (secondCube a.1, a.2))

theorem smashSplit_of_isCollapsed {n : ℕ} {a : (Fin (d + n) → I) × Y}
    (h : IsCollapsed Y y₀ (d + n) a) : smashSplit Y y₀ d n a =
      (suspensionSpectrum (sphereSmash Y y₀ d) (sphereSmashBase Y y₀ d)).base n := by
  refine (mk_eq_base_iff _ _ n _).2 ?_
  rcases h with hv | hy
  · rw [← joinCube_firstCube_secondCube a.1] at hv
    exact (joinCube_mem_boundary.1 hv).imp_right fun hw => (mk_eq_base_iff Y y₀ d _).2 (.inl hw)
  · exact .inr ((mk_eq_base_iff Y y₀ d _).2 (.inr hy))

/-- The suspension spectrum of a smash product with a sphere is the moved up suspension
spectrum. -/
theorem stableEquivalences_smashShiftMap : stableEquivalences (smashShiftMap Y y₀ d) := by
  refine stableEquivalences_of_levelwiseInverse _ (fun n => ⟨Quot.lift (smashSplit Y y₀ d n)
    (fun _ _ h => (smashSplit_of_isCollapsed Y y₀ d h.1).trans
      (smashSplit_of_isCollapsed Y y₀ d h.2).symm),
    continuous_quot_lift _ (continuous_quot_mk.comp
      (((continuous_firstCube d n).comp continuous_fst).prodMk (continuous_quot_mk.comp
        (((continuous_secondCube d n).comp continuous_fst).prodMk continuous_snd))))⟩)
    (fun n x => ?_) fun n x => ?_
  · induction x using Quot.ind with
    | mk a =>
      obtain ⟨u, c⟩ := a
      induction c using Quot.ind with
      | mk b =>
        show smashSplit Y y₀ d n (joinCube u b.1, b.2) = _
        simp only [smashSplit, firstCube_joinCube, secondCube_joinCube]
  · induction x using Quot.ind with
    | mk a =>
      show (Quot.mk _ (joinCube (firstCube a.1) (secondCube a.1), a.2) :
        SuspensionSpace Y y₀ (d + n)) = _
      rw [joinCube_firstCube_secondCube]

/-- The stable homotopy of a smash product with the `d`-sphere is that of the space `d` degrees
down. -/
def sphereSmashEquiv (k : ℤ) :
    (suspensionSpectrum (sphereSmash Y y₀ d) (sphereSmashBase Y y₀ d)).StableHomotopyGroup k ≃+
      (suspensionSpectrum Y y₀).StableHomotopyGroup (k - d) :=
  AddEquiv.ofBijective
    ((AddMonoidHom.mk' ((suspensionSpectrum Y y₀).ofShift d k) ofShift_add).comp
      (stableHomotopyHom (smashShiftMap Y y₀ d) k))
    (((suspensionSpectrum Y y₀).shiftHomotopyEquiv d k).bijective.comp
      (stableEquivalences_smashShiftMap Y y₀ d k))

end StableHomotopy

end Canon

end
