import Canon.RepresentationTheory.Categorification.KLR.Module

noncomputable section

open CategoryTheory

universe v

namespace SimpleGraph

variable {I : Type*} {G : SimpleGraph I} {k : Type*} [CommRing k]

namespace GradedKlrModule

variable {μ : I →₀ ℕ} {J : Type*} [DecidableEq J] (M : J → G.GradedKlrModule.{v} k μ)

/-- The degree-`d` part of `⊕_j M_j`: the vectors whose every component has degree `d`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
p. 35, unnumbered. -/
def directSumGrading (d : ℤ) : Submodule k (DirectSum J fun j => (M j).carrier) where
  carrier := {x | ∀ j, x j ∈ (M j).grading d}
  add_mem' {x y} hx hy j := by
    rw [DirectSum.add_apply]
    exact add_mem (hx j) (hy j)
  zero_mem' j := by
    rw [DirectSum.zero_apply]
    exact zero_mem _
  smul_mem' c x hx j := by
    rw [DirectSum.smul_apply]
    exact (M j).grading d |>.smul_mem c (hx j)

/-- The inclusion of a summand keeps degrees.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
p. 35, unnumbered. -/
theorem of_mem_directSumGrading {j : J} {d : ℤ} {y : (M j).carrier} (hy : y ∈ (M j).grading d) :
    DirectSum.of (fun j => (M j).carrier) j y ∈ directSumGrading M d := by
  intro j'
  by_cases hj : j = j'
  · subst hj
    rw [DirectSum.of_eq_same]
    exact hy
  · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hj)]
    exact zero_mem _

/-- The componentwise grading of `⊕_j M_j` is internal.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
p. 35, unnumbered. -/
theorem directSumGrading_isInternal : DirectSum.IsInternal (directSumGrading M) := by
  classical
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨?_, ?_⟩
  · refine iSupIndep_def.2 fun d => Submodule.disjoint_def.2 fun x hx hx' => ?_
    refine DFinsupp.ext fun j => ?_
    let C := DirectSum.component k J (fun j => (M j).carrier) j
    have hle : (⨆ (e) (_ : e ≠ d), directSumGrading M e).map C ≤
        ⨆ (e) (_ : e ≠ d), (M j).grading e := by
      rw [Submodule.map_iSup]
      refine iSup_mono fun e => ?_
      rw [Submodule.map_iSup]
      exact iSup_mono fun _ => Submodule.map_le_iff_le_comap.2 fun y hy => hy j
    have hind :=
      ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 (M j).isInternal).1
    exact (Submodule.disjoint_def.1 (iSupIndep_def.1 hind d)) (x j) (hx j)
      (hle (Submodule.mem_map_of_mem hx'))
  · refine eq_top_iff.2 fun x _ => ?_
    rw [← DirectSum.sum_support_of x]
    refine Submodule.sum_mem _ fun j _ => ?_
    have htop :=
      ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 (M j).isInternal).2
    have hy : x j ∈ ⨆ d, (M j).grading d := htop ▸ Submodule.mem_top
    exact Submodule.iSup_induction
      (motive := fun y => DirectSum.of _ j y ∈ ⨆ d, directSumGrading M d) _ hy
      (fun d y hy => Submodule.mem_iSup_of_mem d (of_mem_directSumGrading M hy))
      (by rw [map_zero]; exact zero_mem _) fun a b ha hb => by rw [map_add]; exact add_mem ha hb

/-- The direct sum `⊕_j M_j` of graded `R(μ)`-modules, graded componentwise.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
p. 35, unnumbered. -/
def directSum : G.GradedKlrModule k μ where
  carrier := DirectSum J fun j => (M j).carrier
  instTower := inferInstanceAs
    (IsScalarTower k (G.KlrHull k μ.degree) (Π₀ j, (M j).carrier))
  grading := directSumGrading M
  isInternal := directSumGrading_isInternal M
  gen_smul_mem g d x hx j := by
    rw [DirectSum.smul_apply]
    exact (M j).gen_smul_mem g d _ (hx j)
  klrUnit_smul x := DFinsupp.ext fun j => by
    rw [DirectSum.smul_apply]
    exact (M j).klrUnit_smul _

/-- A finite direct sum of finitely generated modules is finitely generated.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
p. 35, unnumbered. -/
theorem directSum_finite [Finite J]
    (hM : ∀ j, Module.Finite (G.KlrHull k μ.degree) (M j).carrier) :
    Module.Finite (G.KlrHull k μ.degree) (directSum M).carrier :=
  have := hM
  Module.Finite.instDFinsupp _

/-- A direct sum of zero modules is zero.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
p. 35, unnumbered. -/
theorem directSum_eq_zero (hM : ∀ j (y : (M j).carrier), y = 0) (x : (directSum M).carrier) :
    x = 0 :=
  DFinsupp.ext fun j => (hM j _).trans rfl

variable {M} {M' M'' : J → G.GradedKlrModule.{v} k μ}

/-- The direct sum of graded maps, componentwise.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
p. 35, unnumbered. -/
def directSumMap (f : ∀ j, M j ⟶ M' j) : directSum M ⟶ directSum M' :=
  ⟨DirectSum.lmap fun j => (f j).hom, fun d (x : DirectSum J fun j => (M j).carrier) hx j =>
    (f j).map_mem d (x j) (hx j)⟩

/-- The direct sum of identities is the identity.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
p. 35, unnumbered. -/
theorem directSumMap_id : directSumMap (fun j => 𝟙 (M j)) = 𝟙 (directSum M) :=
  Hom.ext (LinearMap.ext fun _ => DFinsupp.ext fun _ => rfl)

/-- The direct sum of composites is the composite of the direct sums.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
p. 35, unnumbered. -/
theorem directSumMap_comp (f : ∀ j, M j ⟶ M' j) (g : ∀ j, M' j ⟶ M'' j) :
    directSumMap (fun j => f j ≫ g j) = directSumMap f ≫ directSumMap g :=
  Hom.ext (LinearMap.ext fun _ => DFinsupp.ext fun _ => rfl)

end GradedKlrModule

end SimpleGraph
