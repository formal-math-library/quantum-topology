/-
Tests for `Canon.Published2.JuxtaposeChain`.
-/
import Canon.Published2.JuxtaposeChain
import Canon.FloerAnalysis.Juxtaposition.Sanity

/-!
# Tests for chains of Whitney disks

* Short chains: one class, two classes, and a class followed by its mirror image.
* The brackets do not matter: a chain is also its beginning followed by its last class, and it can
  be cut anywhere.
* Additive assignments: the multiplicity of a chain at a point of the surface is the sum of the
  multiplicities of its classes.
* Example: between the unit circle and the imaginary axis, the chain that goes from `-i` to `i`
  through the right bigon, back through the left one and again through the right one is not the
  class of the right bigon.
-/

namespace Published2.JuxtaposeChainSanity

open Complex Metric Set HeegaardFloer FloerAnalysis FloerAnalysis.JuxtapositionSanity
  Published2.Floer

variable {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X}

/-- A chain of two classes gives their juxtaposition. -/
theorem juxtaposeChain_two {x : Fin 3 → X}
    (φ : ∀ i : Fin 2, WhitneyClass Tα Tβ (x i.castSucc) (x i.succ)) :
    juxtaposeChain φ = juxtapose (φ 0) (φ 1) :=
  rfl

/-- A chain is its beginning followed by its last class. -/
theorem juxtaposeChain_castSucc {n : ℕ} {x : Fin (n + 3) → X}
    (φ : ∀ i : Fin (n + 2), WhitneyClass Tα Tβ (x i.castSucc) (x i.succ)) :
    juxtaposeChain φ =
      juxtapose (juxtaposeChain (x := fun i => x i.castSucc) fun i => φ i.castSucc)
        (φ (Fin.last (n + 1))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine (congrArg (juxtapose (φ 0)) (ih (x := fun i => x i.succ) fun i => φ i.succ)).trans ?_
    exact (juxtapose_assoc (φ 0) _ _).symm

/-- A chain of constant classes gives the constant class. -/
theorem juxtaposeChain_const {p : X} (hp : p ∈ Tα ∩ Tβ) (n : ℕ) :
    juxtaposeChain (n := n) (x := fun _ => p) (fun _ => constClass hp) = constClass hp := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (congrArg (juxtapose (constClass hp)) ih).trans
      (juxtapose_units_inverses hp hp (constClass hp)).1

/-- The multiplicity of a chain is the sum of the multiplicities of its classes. -/
theorem hasClassMultiplicity_juxtaposeChain {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {d : ℕ} {q : (Fin d → S) → X} {a b : Fin d → Set S} {p : S} {n : ℕ} {x : Fin (n + 2) → X}
    {φ : ∀ i : Fin (n + 1),
      WhitneyClass (torus.model q a) (torus.model q b) (x i.castSucc) (x i.succ)}
    {m : Fin (n + 1) → ℤ} (h : ∀ i, HasClassMultiplicity q a b p (φ i) (m i)) :
    HasClassMultiplicity q a b p (juxtaposeChain φ) (∑ i, m i) := by
  induction n with
  | zero => rw [Fin.sum_univ_one]; exact h 0
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact juxtapose_hasClassMultiplicity (h 0) (ih (x := fun i => x i.succ) fun i => h i.succ)

/-- The ends of three bigons between the unit circle and the imaginary axis. -/
noncomputable def ends : Fin 4 → ℂ := ![-I, I, -I, I]

/-- The right bigon, the left one backwards, and the right one again. -/
noncomputable def bigons :
    ∀ i : Fin 3, WhitneyClass (sphere (0 : ℂ) 1) {z : ℂ | z.re = 0} (ends i.castSucc) (ends i.succ)
  | 0 => Quot.mk _ ⟨ModelDisk.rightBigon, isWhitneyDisk_rightBigon⟩
  | 1 => mirrorClass (Quot.mk _ ⟨ModelDisk.leftBigon, isWhitneyDisk_leftBigon⟩)
  | 2 => Quot.mk _ ⟨ModelDisk.rightBigon, isWhitneyDisk_rightBigon⟩

/-- A class that is not changed by a further class and itself has this class as its inverse. -/
theorem juxtapose_eq_constClass {x y : X} (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ)
    {φ : WhitneyClass Tα Tβ x y} {ψ : WhitneyClass Tα Tβ y x}
    (h : juxtapose φ (juxtapose ψ φ) = φ) : juxtapose φ ψ = constClass hx := by
  have h₁ := juxtapose_units_inverses hx hy φ
  calc
    juxtapose φ ψ = juxtapose (juxtapose φ ψ) (juxtapose φ (mirrorClass φ)) := by
      rw [h₁.2.2.1, (juxtapose_units_inverses hx hx _).2.1]
    _ = juxtapose (juxtapose φ (juxtapose ψ φ)) (mirrorClass φ) := by simp only [juxtapose_assoc]
    _ = constClass hx := by rw [h, h₁.2.2.1]

/-- The three bigons in a row are not the right bigon. -/
theorem juxtaposeChain_bigons_ne : juxtaposeChain bigons ≠ bigons 0 := fun h =>
  juxtapose_bigons_ne_const
    (juxtapose_eq_constClass neg_I_mem_sphere_axis I_mem_sphere_axis h)

end Published2.JuxtaposeChainSanity
