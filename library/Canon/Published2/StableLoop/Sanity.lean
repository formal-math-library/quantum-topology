/-
Tests for stable properties of loops in the spaces of a spectrum.
-/
import Canon.Published2.StableLoop
import Canon.Lemmas.Links2.StableLoop
import Canon.Lemmas.StableHomotopy.Sphere

/-!
# Tests for `Published2.StableLoop`

* For the loops that represent elements of the stages of the colimit `π_n X`, a loop is stably null
  exactly when its class in `π_n X` is trivial, and it lifts stably along `f` exactly when its class
  is in the image of `π_n f`.  Both properties do not change when the loop is suspended.
* The suspensions of the loops `[0, 1]^n → S^n` of the sphere spectrum are the loops of this kind.
* In a spectrum with constant structure maps every loop is stably null, also if it is not
  null-homotopic. The loops `[0, 1]^n → S^n` of the sphere spectrum that collapse the boundary are
  not stably null.
* Along a constant map of spectra only the stably null loops lift.  Along the inclusion of the part
  of a spectrum from some level on all loops lift, also those in lower levels.
-/

namespace Published2.StableLoopSanity

open CategoryTheory StableLoop SequentialSpectrum

universe u

section General

variable {X Y : SequentialSpectrum.{u}} {k m : ℕ}

/-- The first suspension of a loop: the first coordinate is that of the structure map. -/
theorem suspend_one_apply (γ : GenLoop (Fin m) (X.space k) (X.base k))
    (t : Fin (m + 1) → unitInterval) :
    suspend γ 1 t = X.structMap k (t 0, γ fun i => t i.succ) := rfl

/-- A loop is stably null exactly when its suspension is. -/
theorem isNull_suspendLoop_iff (γ : GenLoop (Fin m) (X.space k) (X.base k)) :
    IsNull (X.suspendLoop k m γ) ↔ IsNull γ := by
  have h := suspend_suspendLoop (fun _ _ δ => GenLoop.Homotopic δ GenLoop.const) γ
  constructor
  · exact fun ⟨j, hj⟩ => ⟨j + 1, (h j).1 hj⟩
  · rintro ⟨j, hj⟩
    have h1 := X.suspendLoop_homotopic _ _ hj
    rw [X.suspendLoop_const] at h1
    exact ⟨j, (h j).2 h1⟩

/-- **Stably null loops represent zero.** -/
theorem isNull_iff_homotopyGroupOf_eq_one (n : ℤ) (i : ℕ) (γ : GenLoop (Fin (n.toNat + 2 + i))
    (X.space ((-n).toNat + 2 + i)) (X.base ((-n).toNat + 2 + i))) :
    IsNull γ ↔ X.homotopyGroupOf n i (loopClass γ) = 1 := by
  rw [X.homotopyGroupOf_eq_one_iff]
  have h := bonding_loopClass (fun k m (x : HomotopyGroup (Fin m) (X.space k) (X.base k)) =>
    x = loopClass GenLoop.const) n.toNat ((-n).toNat + 2) i γ
  constructor
  · exact fun ⟨j, hj⟩ => ⟨i + j, Nat.le_add_right i j, (h j).2 (loopClass_eq_iff.2 hj)⟩
  · rintro ⟨l, hl, h1⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hl
    exact ⟨j, loopClass_eq_iff.1 ((h j).1 h1)⟩

/-- A loop lifts stably exactly when its suspension does. -/
theorem lifts_suspendLoop_iff (f : X ⟶ Y) (γ : GenLoop (Fin m) (Y.space k) (Y.base k)) :
    Lifts f (Y.suspendLoop k m γ) ↔ Lifts f γ := by
  have h := suspend_suspendLoop (fun k m γ => ∃ δ : GenLoop (Fin m) (X.space k) (X.base k),
    GenLoop.Homotopic (f.mapLoop k δ) γ) γ
  constructor
  · exact fun ⟨j, hj⟩ => ⟨j + 1, (h j).1 hj⟩
  · rintro ⟨j, δ, hj⟩
    have h1 := Y.suspendLoop_homotopic _ _ hj
    rw [← f.mapLoop_suspendLoop] at h1
    exact ⟨j, (h j).2 ⟨_, h1⟩⟩

/-- **Stable lifting is lifting in the homotopy groups.** -/
theorem lifts_iff_mem_range (f : X ⟶ Y) (n : ℤ) (i : ℕ) (γ : GenLoop (Fin (n.toNat + 2 + i))
    (Y.space ((-n).toNat + 2 + i)) (Y.base ((-n).toNat + 2 + i))) :
    Lifts f γ ↔ Y.homotopyGroupOf n i (loopClass γ) ∈ Set.range (f.homotopyGroupMap n) := by
  have h := bonding_loopClass (fun k m (y : HomotopyGroup (Fin m) (Y.space k) (Y.base k)) =>
    ∃ δ : GenLoop (Fin m) (X.space k) (X.base k), loopClass (f.mapLoop k δ) = y)
    n.toNat ((-n).toNat + 2) i γ
  constructor
  · rintro ⟨j, δ, hj⟩
    obtain ⟨ε, hε⟩ := (h j).2 ⟨δ, loopClass_eq_iff.2 hj⟩
    refine ⟨X.homotopyGroupOf n (i + j) (loopClass ε), ?_⟩
    rw [f.homotopyGroupMap_of, ← Y.homotopyGroupOf_bonding n (Nat.le_add_right i j), ← hε]
    rfl
  · rintro ⟨z, hz⟩
    obtain ⟨p, x, rfl⟩ := X.homotopyGroupOf_surjective n z
    rw [f.homotopyGroupMap_of, homotopyGroupOf_eq_iff] at hz
    obtain ⟨l, hp, hl, h1⟩ := hz
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [← f.mapHomotopyGroup_bonding] at h1
    obtain ⟨δ, hδ⟩ := loopClass_surjective (X.bonding n.toNat ((-n).toNat + 2) p (i + j) hp x)
    obtain ⟨ε, hε⟩ := (h j).1 ⟨δ, by rw [← h1, ← hδ]; rfl⟩
    exact ⟨j, ε, loopClass_eq_iff.1 hε⟩

/-- Along a constant map of spectra only the stably null loops lift stably. -/
theorem lifts_const_iff (f : X ⟶ Y) (hf : ∀ n x, Hom.app f n x = Y.base n)
    (γ : GenLoop (Fin m) (Y.space k) (Y.base k)) : Lifts f γ ↔ IsNull γ := by
  have h : ∀ {k m} (δ : GenLoop (Fin m) (X.space k) (X.base k)), f.mapLoop k δ = GenLoop.const :=
    fun δ => GenLoop.ext _ _ fun _ => hf _ _
  constructor
  · rintro ⟨j, δ, hj⟩
    rw [h] at hj
    exact ⟨j, hj.symm⟩
  · rintro ⟨j, hj⟩
    refine ⟨j, GenLoop.const, ?_⟩
    rw [h]
    exact hj.symm

/-- The image of a loop lifts stably. -/
theorem lifts_mapLoop (f : X ⟶ Y) (δ : GenLoop (Fin m) (X.space k) (X.base k)) :
    Lifts f (f.mapLoop k δ) :=
  ⟨0, δ, .refl _⟩

/-- In a spectrum with constant structure maps every loop is stably null. -/
theorem isNull_of_structMap_eq_base (h : ∀ n p, X.structMap n p = X.base (n + 1))
    (γ : GenLoop (Fin m) (X.space k) (X.base k)) : IsNull γ := by
  have h1 : suspend γ 1 = GenLoop.const := GenLoop.ext _ _ fun _ => h _ _
  exact ⟨1, h1 ▸ .refl _⟩

end General

section Examples

/-- The iterated suspensions of the loop `[0, 1]^n → S^n` of the sphere spectrum are the loops of
the same kind in the higher levels. -/
theorem suspend_sphere (n j : ℕ) :
    suspend (sphereFundamentalLoops.{u}.loop n) j = sphereFundamentalLoops.loop (n + j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact (congrArg (sphereSpectrum.suspendLoop _ _) ih).trans
      (sphereFundamentalLoops.suspendLoop_loop (n + j))

/-- **The loops of the sphere spectrum that collapse the boundary of a cube are not stably null.**
-/
theorem not_isNull_sphere (n : ℕ) : ¬ IsNull (sphereFundamentalLoops.{u}.loop n) := by
  rintro ⟨j, hj⟩
  have h1 := sphereSpectrum.suspendLoop_homotopic _ _ hj
  rw [suspend_sphere, sphereFundamentalLoops.suspendLoop_loop, suspendLoop_const] at h1
  exact sphereFundamentalLoops.loop_not_homotopic_const (Nat.succ_pos _) h1

/-- Along the inclusion of the part of a spectrum from the level `p` on, all loops lift stably. -/
theorem lifts_truncation (A : SequentialSpectrum.{u}) (p : ℕ) {k m : ℕ}
    (γ : GenLoop (Fin m) (A.space k) (A.base k)) : Lifts (A.truncationι p) γ :=
  ⟨p, ⟨⟨fun t => ⟨suspend γ p t, .inl (Nat.le_add_left p k)⟩,
      (suspend γ p).1.continuous.subtype_mk _⟩,
    fun t ht => Subtype.ext ((suspend γ p).2 t ht)⟩, .refl _⟩

/-- Loops can lift stably without lifting: in the sphere spectrum, the point of `S⁰` that is not the
base point lifts stably to the part from level `1` on, whose level `0` is the base point alone. -/
theorem exists_lifts_not_homotopic :
    ∃ γ : GenLoop (Fin 0) (sphereSpectrum.{u}.space 0) (sphereSpectrum.base 0),
      Lifts (sphereSpectrum.truncationι 1) γ ∧ ∀ δ,
        ¬ GenLoop.Homotopic ((sphereSpectrum.truncationι 1).mapLoop 0 δ) γ := by
  refine ⟨sphereFundamentalLoops.loop 0, lifts_truncation _ _ _,
    fun δ h => not_isNull_sphere 0 ⟨0, ?_⟩⟩
  have h1 : (sphereSpectrum.truncationι 1).mapLoop 0 δ = GenLoop.const :=
    GenLoop.ext _ _ fun t => (δ t).2.resolve_left (by decide)
  rw [h1] at h
  exact h.symm

end Examples

end Published2.StableLoopSanity
