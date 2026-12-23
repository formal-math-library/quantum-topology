import Canon.Other.Proofs.Lemmas.Algebra.FGUpToExponent
import Canon.Other.Proofs.Lemmas.StableHomotopy.SuspensionExact
import Canon.Other.Proofs.Lemmas.Topology.BasedDoubleCylinder

/-!
# The Mayer–Vietoris sequence of a double mapping cylinder

The stable homotopy of the two spaces, of their reduced double mapping cylinder and, one degree
down, of the space they are glued along form an exact sequence at the cylinder. So the cylinder is
stably trivial in a degree where the two spaces are and, one degree down, the third is.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Spectrum

variable {A X Y : TopCat.{0}} {a₀ : A} {x₀ : X} {y₀ : Y} {f : C(A, X)} {g : C(A, Y)}

/-- The reduced double mapping cylinder of two based maps, as a space. -/
abbrev doubleCylinderSpace (f : C(A, X)) (g : C(A, Y)) (a₀ : A) (x₀ : X) : TopCat.{0} :=
  TopCat.of (DoubleCylinder f g a₀ x₀)

/-- The stable homotopy of the double mapping cylinder, from that of the first space. -/
abbrev cylinderLeft (f : C(A, X)) (g : C(A, Y)) (a₀ : A) (x₀ : X) :
    suspensionSpectrum X x₀ ⟶
      suspensionSpectrum (doubleCylinderSpace f g a₀ x₀) (DoubleCylinder.base f g a₀ x₀) :=
  suspensionMap (DoubleCylinder.ofLeft f g a₀ x₀) rfl

/-- The stable homotopy of the double mapping cylinder, from that of the second space. -/
abbrev cylinderRight (f : C(A, X)) (x₀ : X) (hg : g a₀ = y₀) :
    suspensionSpectrum Y y₀ ⟶
      suspensionSpectrum (doubleCylinderSpace f g a₀ x₀) (DoubleCylinder.base f g a₀ x₀) :=
  suspensionMap (DoubleCylinder.ofRight f g a₀ x₀) (DoubleCylinder.ofRight_base hg)

/-- The collapse of the first space, on suspension spectra. -/
abbrev cylinderCollapse (f : C(A, X)) (g : C(A, Y)) (a₀ : A) (x₀ : X) (y₀ : Y) :
    suspensionSpectrum (doubleCylinderSpace f g a₀ x₀) (DoubleCylinder.base f g a₀ x₀) ⟶
      suspensionSpectrum (coneSpace g a₀ y₀) (coneBase g a₀ y₀) :=
  suspensionMap (DoubleCylinder.collapseLeft f g a₀ x₀ y₀) rfl

/-- The boundary of the Mayer–Vietoris sequence. -/
def cylinderBoundary (f : C(A, X)) (x₀ : X) (hg : g a₀ = y₀) (k : ℤ) :
    (suspensionSpectrum (doubleCylinderSpace f g a₀ x₀)
        (DoubleCylinder.base f g a₀ x₀)).StableHomotopyGroup k →+
      (suspensionSpectrum A a₀).StableHomotopyGroup (k - ((1 : ℕ) : ℤ)) :=
  (coneBoundary g hg k).comp (stableHomotopyHom (cylinderCollapse f g a₀ x₀ y₀) k)

/-- The two composites out of the space that is glued along agree on stable homotopy. -/
theorem cylinderLeft_map_eq_cylinderRight_map (hf : f a₀ = x₀) (hg : g a₀ = y₀) (k : ℤ)
    (c : (suspensionSpectrum A a₀).StableHomotopyGroup k) :
    stableHomotopyMap (cylinderLeft f g a₀ x₀) k (stableHomotopyMap (suspensionMap f hf) k c) =
      stableHomotopyMap (cylinderRight f x₀ hg) k
        (stableHomotopyMap (suspensionMap g hg) k c) := by
  refine (stableHomotopyMap_suspensionMap_comp (Z'' := doubleCylinderSpace f g a₀ x₀) f hf
    (DoubleCylinder.ofLeft f g a₀ x₀) rfl k c).trans
    (Eq.trans ?_ (stableHomotopyMap_suspensionMap_comp (Z'' := doubleCylinderSpace f g a₀ x₀) g hg
      (DoubleCylinder.ofRight f g a₀ x₀)
      (DoubleCylinder.ofRight_base hg) k c).symm)
  exact congrFun (stableHomotopyMap_suspensionMap_congr (Z' := doubleCylinderSpace f g a₀ x₀) _ _
    (DoubleCylinder.homotopicRel_ofLeft_ofRight hf) k) c

theorem cylinderCollapse_left (k : ℤ) (c : (suspensionSpectrum X x₀).StableHomotopyGroup k) :
    stableHomotopyMap (cylinderCollapse f g a₀ x₀ y₀) k
      (stableHomotopyMap (cylinderLeft f g a₀ x₀) k c) = 0 := by
  have e : cylinderLeft f g a₀ x₀ ≫ cylinderCollapse f g a₀ x₀ y₀ =
      trivialMap (suspensionSpectrum X x₀)
        (suspensionSpectrum (coneSpace g a₀ y₀) (coneBase g a₀ y₀)) :=
    Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x => by
      induction x using Quot.ind with
      | mk a => exact (mk_eq_base_iff _ _ n _).2 (Or.inr rfl))
  rw [← Function.comp_apply (f := stableHomotopyMap (cylinderCollapse f g a₀ x₀ y₀) k),
    ← stableHomotopyMap_comp, e, stableHomotopyMap_trivialMap]

theorem cylinderCollapse_right (hg : g a₀ = y₀) (k : ℤ)
    (c : (suspensionSpectrum Y y₀).StableHomotopyGroup k) :
    stableHomotopyMap (cylinderCollapse f g a₀ x₀ y₀) k
        (stableHomotopyMap (cylinderRight f x₀ hg) k c) =
      stableHomotopyMap (coneInclusion g a₀ y₀) k c :=
  (stableHomotopyMap_suspensionMap_comp (Z' := doubleCylinderSpace f g a₀ x₀)
    (Z'' := coneSpace g a₀ y₀) (DoubleCylinder.ofRight f g a₀ x₀)
    (DoubleCylinder.ofRight_base hg) (DoubleCylinder.collapseLeft f g a₀ x₀ y₀) rfl k c).trans rfl

/-- A class of the cylinder killed by the collapse comes from the first space. -/
theorem exists_cylinderLeft_eq_of_collapse_eq_zero (hf : f a₀ = x₀) (hg : g a₀ = y₀) (k : ℤ)
    (c : (suspensionSpectrum (doubleCylinderSpace f g a₀ x₀)
      (DoubleCylinder.base f g a₀ x₀)).StableHomotopyGroup k)
    (hc : stableHomotopyMap (cylinderCollapse f g a₀ x₀ y₀) k c = 0) :
    ∃ x, stableHomotopyMap (cylinderLeft f g a₀ x₀) k x = c := by
  refine (exact_suspensionMap_coneInclusion
    (X := doubleCylinderSpace f g a₀ x₀) (DoubleCylinder.ofLeft f g a₀ x₀) rfl k c).1 ?_
  refine (congrFun (stableHomotopyMap_suspensionMap_congr
    (Z := doubleCylinderSpace f g a₀ x₀)
    (Z' := coneSpace (X := doubleCylinderSpace f g a₀ x₀) (DoubleCylinder.ofLeft f g a₀ x₀) x₀
      (DoubleCylinder.base f g a₀ x₀))
    rfl (DoubleCylinder.coneSection_base hf hg)
    (DoubleCylinder.homotopicRel_coneSection_collapseLeft hf hg) k) c).trans ?_
  refine (stableHomotopyMap_suspensionMap_comp (Z := doubleCylinderSpace f g a₀ x₀)
    (Z' := coneSpace g a₀ y₀)
    (Z'' := coneSpace (X := doubleCylinderSpace f g a₀ x₀) (DoubleCylinder.ofLeft f g a₀ x₀) x₀
      (DoubleCylinder.base f g a₀ x₀))
    (DoubleCylinder.collapseLeft f g a₀ x₀ y₀) rfl
    (DoubleCylinder.coneSection hf hg) (DoubleCylinder.coneSection_base hf hg) k c).symm.trans ?_
  exact (congrArg _ hc).trans (stableHomotopyMap_zero _ k)

/-- Exactness of the Mayer–Vietoris sequence at the double mapping cylinder. -/
theorem cylinderBoundary_eq_zero_iff (hf : f a₀ = x₀) (hg : g a₀ = y₀) (k : ℤ)
    (c : (suspensionSpectrum (doubleCylinderSpace f g a₀ x₀)
      (DoubleCylinder.base f g a₀ x₀)).StableHomotopyGroup k) :
    cylinderBoundary f x₀ hg k c = 0 ↔
      ∃ x y, stableHomotopyMap (cylinderLeft f g a₀ x₀) k x +
        stableHomotopyMap (cylinderRight f x₀ hg) k y = c := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := (exact_coneInclusion_boundary g hg k _).1 h
    obtain ⟨x, hx⟩ := exists_cylinderLeft_eq_of_collapse_eq_zero hf hg k
      (c - stableHomotopyMap (cylinderRight f x₀ hg) k y) <| by
        change stableHomotopyHom (cylinderCollapse f g a₀ x₀ y₀) k (_ - _) = 0
        rw [map_sub, sub_eq_zero]
        exact hy.symm.trans (cylinderCollapse_right hg k y).symm
    exact ⟨x, y, by rw [hx, sub_add_cancel]⟩
  · rintro ⟨x, y, rfl⟩
    rw [map_add]
    change coneBoundary g hg k (stableHomotopyMap _ k _) +
      coneBoundary g hg k (stableHomotopyMap _ k _) = 0
    rw [cylinderCollapse_left, map_zero, zero_add, cylinderCollapse_right]
    exact (exact_coneInclusion_boundary g hg k _).2 ⟨y, rfl⟩

/-- The boundary of the Mayer–Vietoris sequence is killed by the second map. -/
theorem suspensionMap_cylinderBoundary (hg : g a₀ = y₀) (k : ℤ)
    (c : (suspensionSpectrum (doubleCylinderSpace f g a₀ x₀)
      (DoubleCylinder.base f g a₀ x₀)).StableHomotopyGroup k) :
    stableHomotopyMap (suspensionMap g hg) (k - ((1 : ℕ) : ℤ))
      (cylinderBoundary f x₀ hg k c) = 0 :=
  (exact_coneBoundary_suspensionMap g hg k _).2 ⟨_, rfl⟩

end StableHomotopy

end Canon

end
