/-
The half twist of two boxes in a vacua modular functor.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Readout.TopEnergy
import Canon.TopologicalTheories.ConformalBlocks.SkeinFunctor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BoxRelations
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BoxUpper
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.HalfTurnFamily
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Spheres.Vacua

/-!
# The half twist of two boxes in a vacua modular functor

A section on the sphere with two boxes and a third point is known from its values at the highest
vector of the first box, the vectors of the second and a lowest vector at the third.  Invariance
leaves the first two of these values: one is symmetric in the boxes and the other changes its sign
with their exchange.  The half twist multiplies them by the exponentials of their energies.

## Main results

* `FarTopology.ConformalBlocks.exists_threePointBlock`: sections as forms of three vectors.
* `FarTopology.ConformalBlocks.IsVacuaModularFunctor.quadratic_halfTurn`: the equation of degree
  two.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff
open BordismB BordismB.MarkedSurface CFT CFT.Propagation Function LieAlgebra
  LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace FarTopology.ConformalBlocks

section Three

variable {n K : ℕ} {hN : 2 ≤ n + 2}

/-- The `j`th point of the sphere with three points. -/
abbrev threeIndex (j : Fin 3) : PointIndex (standardSphere 3) 0 :=
  Sum.inl (standardNumbering 3 j)

/-- Every point is one of the three. -/
theorem threeIndex_surjective : Surjective threeIndex := by
  rintro (p | i)
  · obtain ⟨j, rfl⟩ := (standardNumbering 3).surjective p
    exact ⟨j, rfl⟩
  · exact i.elim0

/-- The three points are different. -/
theorem threeIndex_injective : Injective threeIndex :=
  Sum.inl_injective.comp (standardNumbering 3).injective

variable {L : (standardSphere 3).points → Weight (n + 2) K}

section Vectors

open Classical

/-- Vectors at the three points as a family. -/
def threeVectors (a : slModule hN (pointWeight hN L (threeIndex 0)))
    (b : slModule hN (pointWeight hN L (threeIndex 1)))
    (z : slModule hN (pointWeight hN L (threeIndex 2))) :
    ∀ i : PointIndex (standardSphere 3) 0, slModule hN (pointWeight hN L i) :=
  update (update (update (fun _ => 0) (threeIndex 0) a) (threeIndex 1) b) (threeIndex 2) z

variable (a : slModule hN (pointWeight hN L (threeIndex 0)))
  (b : slModule hN (pointWeight hN L (threeIndex 1)))
  (z : slModule hN (pointWeight hN L (threeIndex 2)))

/-- The vector at the first point. -/
theorem threeVectors_zero : threeVectors a b z (threeIndex 0) = a := by
  rw [threeVectors, update_of_ne (threeIndex_injective.ne (by decide)),
    update_of_ne (threeIndex_injective.ne (by decide)), update_self]

/-- The vector at the second point. -/
theorem threeVectors_one : threeVectors a b z (threeIndex 1) = b := by
  rw [threeVectors, update_of_ne (threeIndex_injective.ne (by decide)), update_self]

/-- The vector at the third point. -/
theorem threeVectors_two : threeVectors a b z (threeIndex 2) = z := by
  rw [threeVectors, update_self]

end Vectors

/-- The points in the order of three-point forms: the first, the third, the second. -/
def threeEquiv : Option (Option Unit) ≃ PointIndex (standardSphere 3) 0 :=
  Equiv.ofBijective (fun o => o.elim (threeIndex 0) fun o' =>
      o'.elim (threeIndex 2) fun _ => threeIndex 1)
    ⟨by rintro (_ | (_ | _)) (_ | (_ | _)) h <;> first | rfl |
        exact absurd (threeIndex_injective h) (by decide),
      fun i => by
        obtain ⟨j, rfl⟩ := threeIndex_surjective i
        fin_cases j
        exacts [⟨none, rfl⟩, ⟨some (some ()), rfl⟩, ⟨some none, rfl⟩]⟩

/-- The standard sphere is connected. -/
theorem connectedSpace_standardCurve :
    ConnectedSpace (standardCurve 3).complexStructure.Curve :=
  Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) _ zero_le_one)

/-- The weights in that order. -/
abbrev threeWeight (L : (standardSphere 3).points → Weight (n + 2) K) :
    Option (Option Unit) → Weight (n + 2) K :=
  fun k => pointWeight hN L (threeEquiv k)

/-- **A section as a form of three vectors**: a block on the three points with its values. -/
theorem exists_threePointBlock (Φ : flatSections hN L) :
    letI := connectedSpace_standardCurve
    ∃ ψ : slVacua hN ((standardCurve 3).insertion.reindex threeEquiv) (threeWeight (hN := hN) L),
      (ψ = 0 → vacuumValue hN L (standardCurve 3) Φ = 0) ∧ ∀ a b z,
        threePointForm (H := fun k => slModule hN (threeWeight (hN := hN) L k)) ψ.1 a z b =
          Φ.1 0 (standardCurve 3) (PiTensorProduct.tprod ℂ (threeVectors a b z)) := by
  have := connectedSpace_standardCurve
  have : Nonempty (PointIndex (standardSphere 3) 0) := ⟨threeIndex 0⟩
  let := Classical.decEq (PointIndex (standardSphere 3) 0)
  obtain ⟨E, hE⟩ := exists_slVacua_equiv_reindex hN threeEquiv (standardCurve 3).insertion
    (pointWeight hN L)
  have hm : Φ.1 0 (standardCurve 3) ∈
      slVacua hN (standardCurve 3).insertion (pointWeight hN L) :=
    vacua_eq_slVacua hN (standardCurve 3) L ▸ (vacuumValue hN L (standardCurve 3) Φ).2
  refine ⟨E.symm ⟨_, hm⟩, fun h => ?_, fun a b z => ?_⟩
  · exact Subtype.ext (congrArg Subtype.val
      ((LinearEquiv.symm_apply_eq _).1 h |>.trans (map_zero E)))
  · have h := hE (E.symm ⟨_, hm⟩) (PiTensorProduct.tprod ℂ (threeVectors a b z))
    rw [LinearEquiv.apply_symm_apply, PiTensorProduct.reindex_tprod] at h
    refine Eq.trans ?_ h.symm
    rw [threePointForm_apply]
    simp only [pairTensor, LinearMap.compl₂_apply, LinearEquiv.coe_coe,
      PiTensorProduct.subsingletonEquiv_symm_apply, insertNone_tprod]
    refine congrArg _ (congrArg _ (funext fun k => ?_))
    rcases k with _ | _ | _
    · exact (threeVectors_zero a b z).symm
    · exact (threeVectors_two a b z).symm
    · exact (threeVectors_one a b z).symm

/-- Casts read at equal indices. -/
theorem moduleCast_congr_index {ι : Type*} {w : ι → Weight (n + 2) K}
    (u : ∀ i, slModule hN (w i)) {v : Weight (n + 2) K} {i j : ι} (e : i = j) (h : w i = v)
    (h' : w j = v) : moduleCast hN h (u i) = moduleCast hN h' (u j) := by
  subst e
  rfl

/-- **The exchange of the first two vectors** by the half twist. -/
theorem pushForm_halfTurn_threeVectors
    (hl : ∀ p : (standardSphere 3).points,
      L ⟨(halfTurn 3 (by norm_num) 0).1 p,
        ((halfTurn 3 (by norm_num) 0).2.apply_mem_points_iff p).2 p.2⟩ = L p)
    (h : pointWeight hN L (threeIndex 0) = pointWeight hN L (threeIndex 1))
    (Φ : Module.Dual ℂ (StateSpace hN L 0)) (a : slModule hN (pointWeight hN L (threeIndex 0)))
    (b : slModule hN (pointWeight hN L (threeIndex 1)))
    (z : slModule hN (pointWeight hN L (threeIndex 2))) :
    pushForm hN (halfTurn 3 (by norm_num) 0) L L hl Φ
        (PiTensorProduct.tprod ℂ (threeVectors a b z)) =
      Φ (PiTensorProduct.tprod ℂ
        (threeVectors (moduleCast hN h.symm b) (moduleCast hN h a) z)) := by
  refine (congrArg Φ (pullTensor_tprod hl _)).trans (congrArg Φ (congrArg _ (funext fun i => ?_)))
  have hidx : ∀ j, indexEquiv (halfTurn 3 (by norm_num) 0) 0 (threeIndex j) =
      threeIndex (Equiv.swap 0 1 j) := fun j =>
    congrArg Sum.inl (Subtype.ext (halfTurn_apply 3 (by norm_num) 0 j))
  obtain ⟨j, rfl⟩ := threeIndex_surjective i
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j with rfl | rfl | rfl
  · refine (moduleCast_congr_index _
      ((hidx 0).trans (congrArg threeIndex (Equiv.swap_apply_left 0 1))) _ h.symm).trans ?_
    exact (congrArg (moduleCast hN h.symm) (threeVectors_one a b z)).trans
      (threeVectors_zero (moduleCast hN h.symm b) (moduleCast hN h a) z).symm
  · refine (moduleCast_congr_index _
      ((hidx 1).trans (congrArg threeIndex (Equiv.swap_apply_right 0 1))) _ h).trans ?_
    exact (congrArg (moduleCast hN h) (threeVectors_zero a b z)).trans
      (threeVectors_one (moduleCast hN h.symm b) (moduleCast hN h a) z).symm
  · refine (moduleCast_congr_index _ ((hidx 2).trans (congrArg threeIndex
      (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)))) _ rfl).trans ?_
    exact (congrArg (moduleCast hN rfl) (threeVectors_two a b z)).trans
      (threeVectors_two (moduleCast hN h.symm b) (moduleCast hN h a) z).symm

/-- The vectors of the box at a second weight equal to the first. -/
theorem box_moduleCast {w w' : Weight (n + 2) K} (h : w = w') {ε : Fin (n + 2) → slModule hN w}
    (hε0 : ε 0 = slHighestVector hN w)
    (hεpos : ∀ i f, VanishesBelow 1 f → ∀ x, op (slRep hN w) f x (ε i) = 0)
    (hεX : ∀ X i, op (slRep hN w) 1 X (ε i) = ∑ k, X.1 k i • ε k) :
    moduleCast hN h (ε 0) = slHighestVector hN w' ∧
      (∀ i f, VanishesBelow 1 f → ∀ x,
        op (slRep hN w') f x (moduleCast hN h (ε i)) = 0) ∧
      ∀ X i, op (slRep hN w') 1 X (moduleCast hN h (ε i)) =
        ∑ k, X.1 k i • moduleCast hN h (ε k) := by
  subst h
  exact ⟨hε0, hεpos, hεX⟩

/-- The energies of the symmetric square: the exponential is `x s`. -/
theorem exp_energy_symmetric (n K : ℕ) :
    Complex.exp (-((Real.pi : ℂ) * Complex.I *
        ((2 * ((1 * (1 - 1 / ((n : ℝ) + 2)) + 1 * (1 * ((n : ℝ) + 1))) /
              (2 * ((K : ℝ) + n + 2))) -
          (4 * (1 - 1 / ((n : ℝ) + 2)) + 2 * (1 * ((n : ℝ) + 1))) / (2 * ((K : ℝ) + n + 2)) :
            ℝ) : ℂ))) =
      (levelFraming (n + 2) K : ℂ) * levelParameter (n + 2) K := by
  have h1 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
  have h2 : (K : ℂ) + n + 2 ≠ 0 := by exact_mod_cast (show K + n + 2 ≠ 0 by omega)
  have h3 : (n : ℂ) + 2 + K ≠ 0 := by exact_mod_cast (show n + 2 + K ≠ 0 by omega)
  simp only [levelFraming, levelParameter, Units.val_mk0, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- The energies of the exterior square: the exponential with the sign is `-x / s`. -/
theorem exp_energy_exterior (n K : ℕ) :
    -Complex.exp (-((Real.pi : ℂ) * Complex.I *
        ((2 * ((1 * (1 - 1 / ((n : ℝ) + 2)) + 1 * (1 * ((n : ℝ) + 1))) /
              (2 * ((K : ℝ) + n + 2))) -
          (2 * (1 - 2 / ((n : ℝ) + 2)) + 2 * (n : ℝ)) / (2 * ((K : ℝ) + n + 2)) : ℝ) : ℂ))) =
      -(levelFraming (n + 2) K : ℂ) / levelParameter (n + 2) K := by
  have h1 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
  have h2 : (K : ℂ) + n + 2 ≠ 0 := by exact_mod_cast (show K + n + 2 ≠ 0 by omega)
  have h3 : (n : ℂ) + 2 + K ≠ 0 := by exact_mod_cast (show n + 2 + K ≠ 0 by omega)
  simp only [levelFraming, levelParameter, Units.val_mk0, neg_div, ← Complex.exp_sub]
  congr 2
  push_cast
  field_simp
  ring

/-- The weight of the box. -/
theorem conformalWeight_box {w : Weight (n + 2) K} (h : w.1 = boxShift (n + 2) 0) :
    conformalWeight w = (1 * (1 - 1 / ((n : ℝ) + 2)) + 1 * (1 * ((n : ℝ) + 1))) /
      (2 * ((K : ℝ) + n + 2)) := by
  rw [conformalWeight_eq_of_single (k := (0 : Fin (n + 1))) (c := 1) fun i => by
    rw [h]
    simp only [boxShift, Fin.val_zero, Fin.ext_iff]
    split_ifs <;> simp_all]
  simp

/-- The weight of a point dual to twice the box. -/
theorem conformalWeight_two_boxes {w : Weight (n + 2) K}
    (h : ∀ i : Fin (n + 1), w.1 i.rev = boxShift (n + 2) 0 i + boxShift (n + 2) 0 i) :
    conformalWeight w = (4 * (1 - 1 / ((n : ℝ) + 2)) + 2 * (1 * ((n : ℝ) + 1))) /
      (2 * ((K : ℝ) + n + 2)) := by
  let l : LevelLabel (show 2 ≤ n + 2 by omega) K := ⟨w.1, w.2⟩
  let w' : Weight (n + 2) K := (ModularFunctor.LabelSet.dual l).weight
  rw [conformalWeight_eq_of_rev (w' := w') fun i => rfl,
    conformalWeight_eq_of_single (w := w') (k := (0 : Fin (n + 1))) (c := 2) fun i => by
      refine (h i).trans ?_
      simp only [boxShift, Fin.val_zero, Fin.ext_iff]
      split_ifs <;> simp_all]
  simp
  ring_nf

/-- The weight of a point dual to the exterior square of the box. -/
theorem conformalWeight_exterior {w : Weight (n + 2) K}
    (h : ∀ i : Fin (n + 1), w.1 i.rev = boxShift (n + 2) 0 i + boxShift (n + 2) 1 i) :
    conformalWeight w = (2 * (1 - 2 / ((n : ℝ) + 2)) + 2 * (n : ℝ)) /
      (2 * ((K : ℝ) + n + 2)) := by
  let l : LevelLabel (show 2 ≤ n + 2 by omega) K := ⟨w.1, w.2⟩
  let w' : Weight (n + 2) K := (ModularFunctor.LabelSet.dual l).weight
  rw [conformalWeight_eq_of_rev (w' := w') fun i => rfl]
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [conformalWeight_eq_of_single (w := w') (k := (0 : Fin 1)) (c := 0) fun i => by
      refine (h i).trans ?_
      fin_cases i
      simp [boxShift]]
    simp
  · rw [conformalWeight_eq_of_single (w := w') (k := (⟨1, by omega⟩ : Fin (n + 1))) (c := 1)
      fun i => by
        refine (h i).trans ?_
        simp only [boxShift, Fin.val_zero, Fin.val_one, Fin.ext_iff]
        by_cases h1 : (i : ℕ) = 1 <;> by_cases h0 : (i : ℕ) = 0 <;> simp_all]
    simp
    ring_nf

end Three

namespace IsVacuaModularFunctor

/-- **The half twist of two boxes in three points** satisfies the equation with the roots `x s`
and `-x / s`. -/
theorem quadratic_halfTurn {N K : ℕ} {hN : 2 ≤ N} {W : BordismB.ModularFunctor (LevelLabel hN K)}
    (hW : IsVacuaModularFunctor W) (β : LevelLabel hN K)
    (hβ : β.weight.1 = boxShift N ⟨0, by omega⟩) (x : LevelLabel hN K)
    (v : W.obj (standardLabeled ![β, β, x])) :
    W.map (standardHom (halfTurn 3 (by omega) 0) _ (halfTurn_apply 3 (by omega) 0)
        (pairLabel_swap ![β, β, x] rfl) 0)
      (W.map (standardHom (halfTurn 3 (by omega) 0) _ (halfTurn_apply 3 (by omega) 0)
        (pairLabel_swap ![β, β, x] rfl) 0) v) =
      ((levelFraming N K : ℂ) * levelParameter N K +
          -(levelFraming N K : ℂ) / levelParameter N K) •
        W.map (standardHom (halfTurn 3 (by omega) 0) _ (halfTurn_apply 3 (by omega) 0)
          (pairLabel_swap ![β, β, x] rfl) 0) v -
      ((levelFraming N K : ℂ) * levelParameter N K *
          (-(levelFraming N K : ℂ) / levelParameter N K)) • v := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  replace hβ : β.weight.1 = boxShift (n + 2) 0 := hβ
  obtain ⟨e, hmap, -, -⟩ := hW
  set X := standardLabeled ![β, β, x]
  set f : X ⟶ X := standardHom (halfTurn 3 (by omega) 0) _ (halfTurn_apply 3 (by omega) 0)
    (pairLabel_swap ![β, β, x] rfl) 0
  let L : (standardSphere 3).points → Weight (n + 2) K := labelWeight X
  let c : PointedCurve X.toMarkedSurface 0 := standardCurve 3
  let φ : Morphism.MarkedDiffeo X.toMarkedSurface X.toMarkedSurface := halfTurn 3 (by omega) 0
  have hw : ∀ j, pointWeight hN L (threeIndex j) = (![β, β, x] j).weight := fun j =>
    congrArg LevelLabel.weight (standardLabeled_label ![β, β, x] j)
  have h01 : pointWeight hN L (threeIndex 0) = pointWeight hN L (threeIndex 1) :=
    (hw 0).trans (hw 1).symm
  have hb0 : (pointWeight hN L (threeIndex 0)).1 = boxShift (n + 2) 0 := (hw 0).symm ▸ hβ
  obtain ⟨ε, hε0, hεpos, hεX⟩ := exists_box_slRep (hN := hN) hb0
  obtain ⟨hδ0, hδpos, hδX⟩ := box_moduleCast h01 hε0 hεpos hεX
  obtain ⟨V, z, -, -, hzV, hz, -, hkill, hlow, hzwt⟩ :=
    exists_lowest_slRep (hN := hN) (pointWeight hN L (threeIndex 2))
  have hX : RiemannSurface.holomorphicOneForms (standardCurve 3).complexStructure.Curve = ⊥ :=
    letI := connectedSpace_standardCurve
    (standardCurve 3).complexStructure.holomorphicOneForms_eq_bot_of_isOfType
      (Surface.isOfType_of_homeomorph_standard
        (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm))
  have := connectedSpace_standardCurve
  -- the values which determine a section
  let T : Fin (n + 2) → StateSpace hN L 0 := fun k =>
    PiTensorProduct.tprod ℂ (threeVectors (ε 0) (moduleCast hN h01 (ε k)) z)
  let E : Fin (n + 2) → W.obj X →ₗ[ℂ] ℂ := fun k =>
    LinearMap.applyₗ (T k) ∘ₗ (vacua hN c L).subtype ∘ₗ vacuumValue hN L c ∘ₗ (e X).toLinearMap
  have hEinj : ∀ y, (∀ k, E k y = 0) → y = 0 := fun y hy => by
    obtain ⟨ψ, hψ0, hψ⟩ := exists_threePointBlock (e X y)
    refine (e X).map_eq_zero_iff.1 ((bijective_vacuumValue hN L c).1
      ((hψ0 ?_).trans (map_zero _).symm))
    refine eq_zero_of_box_values hX _ (threeWeight (hN := hN) L) hz (hkill z hzV) hlow
      (ε := fun k => moduleCast hN h01 (ε k)) hδ0 hδpos hδX ψ fun k => ?_
    exact (congrArg (fun a => threePointForm
      (H := fun k => slModule hN (threeWeight (hN := hN) L k)) ψ.1 a z
        (moduleCast hN h01 (ε k))) hε0.symm).trans ((hψ (ε 0) _ z).trans (hy k))
  -- the weight of a value
  have hwt : ∀ k y, E k y ≠ 0 → ∀ i : Fin (n + 1), (pointWeight hN L (threeIndex 2)).1 i.rev =
      boxShift (n + 2) 0 i + boxShift (n + 2) k i := fun k y hy i => by
    obtain ⟨ψ, -, hψ⟩ := exists_threePointBlock (e X y)
    refine (weight_of_value_ne_zero _ (threeWeight (hN := hN) L) hzwt
      (z := moduleCast hN h01 (ε k)) (fun i => op_coroot_box hδX k i) ψ ?_ i).trans ?_
    · rw [show slHighestVector hN (threeWeight (hN := hN) L none) = ε 0 from hε0.symm]
      exact fun h => hy ((hψ (ε 0) _ z).symm.trans h)
    · exact congrArg (fun r : Fin (n + 1) → ℤ => r i + boxShift (n + 2) k i) hb0
  -- the exchange changes the sign of the second value
  have hanti : ∀ y, (e X y).1 0 c (PiTensorProduct.tprod ℂ
      (threeVectors (ε 1) (moduleCast hN h01 (ε 0)) z)) = -E 1 y := fun y => by
    obtain ⟨ψ, -, hψ⟩ := exists_threePointBlock (e X y)
    let M : sl (Fin (n + 2)) ℂ := single 1 0 (by simp) (1 : ℂ)
    have hMv : ∀ {w : Weight (n + 2) K} (u : Fin (n + 2) → slModule hN w),
        (∀ X i, op (slRep hN w) 1 X (u i) = ∑ k, X.1 k i • u k) →
          op (slRep hN w) 1 M (u 0) = u 1 := fun u hu => by
      rw [hu, Finset.sum_eq_single 1 (fun k _ hk => by simp [M, hk.symm])
        (fun h => absurd (Finset.mem_univ 1) h)]
      simp [M]
    have h := (mem_conformalBlocks_iff_threePointForm
      (ρ := fun k => slRep hN (threeWeight (hN := hN) L k))).1 ψ.2 1
      ((standardCurve 3).insertion.reindex threeEquiv).one_mem_expansions M (ε 0) z
      (moduleCast hN h01 (ε 0))
    have h' : threePointForm (H := fun k => slModule hN (threeWeight (hN := hN) L k)) ψ.1
          (ε 1) z (moduleCast hN h01 (ε 0)) +
        threePointForm (H := fun k => slModule hN (threeWeight (hN := hN) L k)) ψ.1
          (ε 0) z (moduleCast hN h01 (ε 1)) = 0 := by
      have h0 : op (slRep hN (threeWeight (hN := hN) L none)) 1 M (ε 0) = ε 1 := hMv ε hεX
      have h1 : op (slRep hN (threeWeight (hN := hN) L (some (some ())))) 1 M
          (moduleCast hN h01 (ε 0)) = moduleCast hN h01 (ε 1) :=
        hMv (fun i => moduleCast hN h01 (ε i)) hδX
      have h2 : op (slRep hN (threeWeight (hN := hN) L (some none))) 1 M z = 0 :=
        hlow 1 0 _ (by simp)
      have h3 : threePointForm (H := fun k => slModule hN (threeWeight (hN := hN) L k)) ψ.1
          (ε 0) 0 (moduleCast hN h01 (ε 0)) = 0 :=
        LinearMap.congr_fun (map_zero _) _
      simpa only [Pi.one_apply, h0, h1, h2, h3, zero_add] using h
    replace h' := (congrArg₂ (· + ·) (hψ _ _ z) (hψ _ _ z)).symm.trans h'
    exact eq_neg_of_add_eq_zero_left h'
  have hhalf : ∀ k y, E k (W.map f y) = Complex.exp (-((Real.pi : ℂ) * Complex.I *
      (2 * conformalWeight (pointWeight hN L (threeIndex 0)) -
        conformalWeight (pointWeight hN L (threeIndex 2))))) *
      (e X y).1 0 c (PiTensorProduct.tprod ℂ
        (threeVectors (ε k) (moduleCast hN h01 (ε 0)) z)) := fun k y => by
    have : Subsingleton (AlgebraicTopology.singularCohomologyB ℤ
        X.toMarkedSurface.surface.carrier ℤ 1) := subsingleton_cohomology_standardSphere 3
    have hΨ := (isPushforward_iff _).1 (hmap _ _ f y φ rfl 0 c _ (c.isImage_image φ))
    rw [ghostFactor_of_subsingleton] at hΨ
    have h1 := (LinearMap.congr_fun hΨ (T k)).trans
      (pushForm_halfTurn_threeVectors _ h01 _ _ _ _)
    replace h1 := (apply_image_halfTurn (e X (W.map f y))
      (u := threeVectors (ε 0) (moduleCast hN h01 (ε k)) z)
      (δ := fun i => (conformalWeight (pointWeight hN L i) : ℂ)) fun i => ?_).symm.trans h1
    swap
    · obtain ⟨j, rfl⟩ := threeIndex_surjective i
      refine sugawaraOperator_zero_of_killed ?_
      fin_cases j
      · exact fun f hf x => (congrArg _ (threeVectors_zero _ _ _)).trans (hεpos 0 f hf x)
      · exact fun f hf x => (congrArg _ (threeVectors_one _ _ _)).trans (hδpos k f hf x)
      · exact fun f hf x => (congrArg _ (threeVectors_two _ _ _)).trans (hkill z hzV f hf x)
    rw [Complex.exp_neg, eq_inv_mul_iff_mul_eq₀ (Complex.exp_ne_zero _)]
    refine Eq.trans ?_ (h1.trans ?_)
    · rw [show conformalWeight (pointWeight hN L (threeIndex 1)) =
        conformalWeight (pointWeight hN L (threeIndex 0)) from congrArg _ h01.symm, two_mul]
      push_cast
      rfl
    · have hf0 : f.toMorphism.weight = 0 := rfl
      simp [hf0, moduleCast_trans]
      rfl
  set a : ℂ := (levelFraming (n + 2) K : ℂ) * levelParameter (n + 2) K
  set b : ℂ := -(levelFraming (n + 2) K : ℂ) / levelParameter (n + 2) K
  -- the eigenvalue on each value
  have heig : ∀ k y, E k (W.map f y) = (if k = 0 then a else b) * E k y := fun k y => by
    by_cases hk0 : k = 0
    · subst hk0
      rw [hhalf, if_pos rfl]
      by_cases h0 : E 0 y = 0
      · rw [h0, mul_zero]
        exact mul_eq_zero_of_right _ h0
      · rw [show (a : ℂ) = _ from (exp_energy_symmetric n K).symm, conformalWeight_box hb0,
          conformalWeight_two_boxes (hwt 0 y h0)]
        push_cast
        rfl
    rw [if_neg hk0]
    have hvan : k ≠ 1 → ∀ u, E k u = 0 := fun hk1 u => by
      by_contra hne
      have hk1' : 1 < (k : ℕ) := by
        have h0 : (k : ℕ) ≠ 0 := fun h => hk0 (Fin.ext h)
        have h1 : (k : ℕ) ≠ 1 := fun h => hk1 (Fin.ext (by simpa using h))
        omega
      let i : Fin (n + 1) := ⟨k.val - 1, by omega⟩
      have h := hwt k u hne i
      have hnn := weight_nonneg (pointWeight hN L (threeIndex 2)) i.rev
      simp only [boxShift, i, Fin.val_zero] at h hnn
      split_ifs at h <;> omega
    by_cases hk1 : k = 1
    · subst hk1
      rw [hhalf, hanti]
      by_cases h0 : E 1 y = 0
      · rw [h0, neg_zero, mul_zero, mul_zero]
      · rw [show (b : ℂ) = _ from (exp_energy_exterior n K).symm, conformalWeight_box hb0,
          conformalWeight_exterior (hwt 1 y h0), neg_mul, mul_neg]
        push_cast
        rfl
    · rw [hvan hk1, hvan hk1, mul_zero]
  refine sub_eq_zero.1 (hEinj _ fun k => ?_)
  simp only [map_sub, map_smul, smul_eq_mul, heig]
  split_ifs <;> ring

end IsVacuaModularFunctor

end FarTopology.ConformalBlocks

end
