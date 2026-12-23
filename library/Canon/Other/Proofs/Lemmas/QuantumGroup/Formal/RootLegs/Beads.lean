import Canon.Other.Proofs.Lemmas.QuantumGroup.BeadLegs.Basic
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClaspInvariant
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RibbonElement
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Merge

/-!
# Beads in the completed tensor powers of `U_√ℏ`

The bead of two legs is the R-matrix in them, first leg first, and the bead of one leg twice is
the inverse ribbon element in it. A subring that these beads normalise, that contains their
commutators and is stable under merging is the core of a system of legs.

## Main definitions

* `Canon.FormalQuantumGroup.rootRMatrix`, `ribbonUnit`: the R-matrix and the ribbon element.
* `Canon.FormalQuantumGroup.legBead`: the beads.
* `Canon.FormalQuantumGroup.IsLegCore`: what is asked of a core.
* `Canon.FormalQuantumGroup.IsLegCore.beadLegs`: the system of legs of a core.
-/

open scoped TensorProduct
open PowerSeries Canon.LegMerge

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} {N : ℕ}

/-- The universal R-matrix in the square of `U_√ℏ`, as a unit. -/
def rootRMatrix (h : IsStandardData D d w) : (RootPower D.a d 2)ˣ :=
  Units.map ((rootMk D.a d 2).comp (HAdic.squareParameter (k := k))).toMonoidHom
    ⟨rMatrixSeries D d w h, rMatrixInvSeries D d w h,
      (rMatrixInvSeries_mul_rMatrixSeries D d w h).2,
      (rMatrixInvSeries_mul_rMatrixSeries D d w h).1⟩

theorem coe_rootRMatrix (h : IsStandardData D d w) :
    (rootRMatrix h : RootPower D.a d 2) =
      rootMk D.a d 2 (HAdic.squareParameter (k := k) (rMatrixSeries D d w h)) := rfl

theorem coe_rootRMatrix_inv (h : IsStandardData D d w) :
    (↑(rootRMatrix h)⁻¹ : RootPower D.a d 2) =
      rootMk D.a d 2 (HAdic.squareParameter (k := k) (rMatrixInvSeries D d w h)) := rfl

theorem exists_ribbon_unit (h : IsStandardData D d w) :
    ∃ r : (RootPower D.a d 1)ˣ, IsRibbonSum D d w r := by
  obtain ⟨r, hr⟩ := exists_isRibbonSum d D w h
  obtain ⟨x, hx, hx'⟩ := hr.exists_inverse
  exact ⟨⟨r, x, hx', hx⟩, hr⟩

/-- The ribbon element of `U_√ℏ`, as a unit. -/
def ribbonUnit (h : IsStandardData D d w) : (RootPower D.a d 1)ˣ :=
  (exists_ribbon_unit h).choose

theorem isRibbonSum_ribbonUnit (h : IsStandardData D d w) :
    IsRibbonSum D d w (ribbonUnit h : RootPower D.a d 1) :=
  (exists_ribbon_unit h).choose_spec

/-- The embedding of two different legs. -/
def pairLeg {p q : Fin N} (hpq : p ≠ q) : Fin 2 ↪ Fin N where
  toFun := ![p, q]
  inj' i j := by fin_cases i <;> fin_cases j <;> simp [hpq, hpq.symm]

@[simp]
theorem pairLeg_zero {p q : Fin N} (hpq : p ≠ q) : pairLeg hpq 0 = p := rfl

@[simp]
theorem pairLeg_one {p q : Fin N} (hpq : p ≠ q) : pairLeg hpq 1 = q := rfl

/-- The bead of the legs `p`, `q`: the R-matrix in them if they differ, the inverse ribbon element
in the leg if they are equal. -/
def legBead (h : IsStandardData D d w) (p q : Fin N) : (RootPower D.a d N)ˣ :=
  if hpq : p = q then
    Units.map (rootPlace D.a d ⟨fun _ : Fin 1 ↦ p, Function.injective_of_subsingleton
      _⟩).toMonoidHom
      (ribbonUnit h)⁻¹
  else Units.map (rootPlace D.a d (pairLeg hpq)).toMonoidHom (rootRMatrix h)

theorem coe_legBead_of_ne (h : IsStandardData D d w) {p q : Fin N} (hpq : p ≠ q) :
    (legBead h p q : RootPower D.a d N) = rootPlace D.a d (pairLeg hpq) (rootRMatrix h) := by
  rw [legBead, dif_neg hpq]
  rfl

theorem coe_legBead_self (h : IsStandardData D d w) (p : Fin N) :
    (legBead h p p : RootPower D.a d N) =
      rootPlace D.a d ⟨fun _ : Fin 1 ↦ p, Function.injective_of_subsingleton _⟩
        ↑(ribbonUnit h)⁻¹ := by
  rw [legBead, dif_pos rfl]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- A placed element lies on the legs it is placed in. -/
theorem rootPlace_mem_legSupp {a : I → I → ℤ} {m : ℕ} (σ : Fin m ↪ Fin N) (x : RootPower a d m) :
    rootPlace a d σ x ∈ legSupp a d (Finset.univ.image σ) := by
  obtain ⟨u, rfl⟩ := rootMk_surjective (a := a) (d := d) x
  refine mem_legSupp.2 ⟨_, fun j ↦ ?_, (rootPlace_rootMk σ u).symm⟩
  rw [mapAlgHom_apply, coeff_map]
  induction coeff j u using PiTensorProduct.induction_on with
  | smul_tprod c f =>
    change placeLegs σ (c • PiTensorProduct.tprod k f) ∈ _
    rw [map_smul]
    refine Subalgebra.smul_mem _ ?_ c
    rw [placeLegs, tensorPowerLift, PiTensorProduct.liftAlgHom_apply,
      PiTensorProduct.lift.tprod]
    simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply,
      AlgHom.toLinearMap_apply]
    refine list_prod_mem fun z hz ↦ ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz
    exact inLeg_mem (Finset.mem_image_of_mem σ (Finset.mem_univ i)) _
  | add x y hx hy =>
    change placeLegs σ (x + y) ∈ _
    rw [map_add]
    exact add_mem hx hy

theorem legBead_mem (h : IsStandardData D d w) (p q : Fin N) :
    (legBead h p q : RootPower D.a d N) ∈ legSupp D.a d {p, q} ∧
      (↑(legBead h p q)⁻¹ : RootPower D.a d N) ∈ legSupp D.a d {p, q} := by
  by_cases hpq : p = q
  · subst hpq
    rw [legBead, dif_pos rfl]
    exact ⟨legSupp_mono (fun z hz ↦ by simpa [eq_comm] using hz) (rootPlace_mem_legSupp _ _),
      legSupp_mono (fun z hz ↦ by simpa [eq_comm] using hz) (rootPlace_mem_legSupp _ _)⟩
  · have hsub : Finset.univ.image (pairLeg hpq) ≤ ({p, q} : Finset (Fin N)) := fun z hz ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      fin_cases i <;> simp
    rw [legBead, dif_neg hpq]
    exact ⟨legSupp_mono hsub (rootPlace_mem_legSupp _ _),
      legSupp_mono hsub (rootPlace_mem_legSupp _ _)⟩

omit [Fintype I] [DecidableEq I] in
/-- Merging renames the legs of a placed element that misses the leg in front. -/
theorem rootMerge_rootPlace {a : I → I → ℤ} {m : ℕ} {p q : Fin N} (hpq : p ≠ q)
    (σ τ : Fin m ↪ Fin N) (hp : ∀ i, σ i ≠ p) (hτ : ∀ i, τ i = if σ i = q then p else σ i)
    (x : RootPower a d m) :
    rootMerge a d p q (rootPlace a d σ x) = rootPlace a d τ x := by
  obtain ⟨u, rfl⟩ := rootMk_surjective (a := a) (d := d) x
  rw [rootPlace_rootMk, rootPlace_rootMk, rootMerge_rootMk]
  congr 1
  ext j
  simp only [coeffwise, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, mapAlgHom_apply, coeff_map,
    RingHom.coe_coe]
  induction coeff j u using PiTensorProduct.induction_on with
  | add x y hx hy => simp [hx, hy]
  | smul_tprod c f =>
    rw [map_smul, map_smul, map_smul]
    congr 1
    have key : ∀ L : List (Fin m), legMerge k (Free I k) p q
        (L.map fun i ↦ inLeg (k := k) (σ i) (f i)).prod =
          (L.map fun i ↦ inLeg (k := k) (τ i) (f i)).prod := fun L ↦ by
      induction L using List.reverseRecOn with
      | nil => simp [legMerge_one]
      | append_singleton L i ih =>
        rw [List.map_append, List.map_append, List.prod_append, List.prod_append,
          List.map_singleton, List.map_singleton, List.prod_singleton, List.prod_singleton,
          legMerge_mul_inLeg hpq (hp i), ih, hτ i]
    simpa [placeLegs, tensorPowerLift, List.ofFn_eq_map] using key (List.finRange m)

/-- What is asked of the core of the powers of `U_√ℏ`: it is normalised by the beads, contains
their commutators, is stable under merging, and a bead between two merged legs is an inverse
ribbon element of the merged leg modulo it. -/
structure IsLegCore (h : IsStandardData D d w) (K : Subring (RootPower D.a d N)) : Prop where
  conj_mem : ∀ p q : Fin N, ∀ x ∈ K,
    (legBead h p q : RootPower D.a d N) * x * (↑(legBead h p q)⁻¹ : RootPower D.a d N) ∈ K
  conj_inv_mem : ∀ p q : Fin N, ∀ x ∈ K,
    (↑(legBead h p q)⁻¹ : RootPower D.a d N) * x * (legBead h p q : RootPower D.a d N) ∈ K
  commutator_mem : ∀ p q : Fin N × Fin N,
    ((legBead h p.1 p.2 * legBead h q.1 q.2 * (legBead h p.1 p.2)⁻¹ * (legBead h q.1 q.2)⁻¹ :
      (RootPower D.a d N)ˣ) : RootPower D.a d N) ∈ K
  merge_mem : ∀ {p q : Fin N} {x : RootPower D.a d N}, p ≠ q → x ∈ K →
    rootMerge D.a d p q x ∈ K
  merge_crossing : ∀ {p q : Fin N} {S : Finset (Fin N)} {x : RootPower D.a d N}
    (f : Fin N × Fin N) (e : Bool), p ≠ q → f = (p, q) ∨ f = (q, p) → x ∈ K →
      x ∈ legSupp D.a d S → q ∉ S →
        ∃ y ∈ K, rootMerge D.a d p q
            ((if e then legBead h f.1 f.2 else (legBead h f.1 f.2)⁻¹ : (RootPower D.a d N)ˣ) * x) =
          (if e then legBead h p p else (legBead h p p)⁻¹ : (RootPower D.a d N)ˣ) * y

/-- The system of legs of a core in the `N`-th power of `U_√ℏ`. -/
def IsLegCore.beadLegs {h : IsStandardData D d w} {K : Subring (RootPower D.a d N)}
    (hK : IsLegCore h K) : BeadLegs (Fin N) (RootPower D.a d N) where
  supp := legSupp D.a d
  core := K
  bead := legBead h
  merge := rootMerge D.a d
  supp_mono := legSupp_mono
  bead_mem p q := (legBead_mem h p q).1
  bead_inv_mem p q := (legBead_mem h p q).2
  commute_of_disjoint := commute_of_mem_legSupp
  conj_mem := hK.conj_mem
  conj_inv_mem := hK.conj_inv_mem
  commutator_mem := hK.commutator_mem
  merge_one := rootMerge_one
  merge_mem_supp hpq hx := rootMerge_mem hpq hx
  merge_mem_core := hK.merge_mem
  merge_mul_left := rootMerge_mul_left
  merge_mul_right := rootMerge_mul_right
  merge_bead_fst {p q c} hpq hcp hcq := by
    rw [coe_legBead_of_ne h hcq.symm, coe_legBead_of_ne h hcp.symm]
    exact rootMerge_rootPlace hpq _ _ (fun i ↦ by fin_cases i <;> simp [hpq.symm, hcp])
      (fun i ↦ by fin_cases i <;> simp [hcq]) _
  merge_bead_snd {p q c} hpq hcp hcq := by
    rw [coe_legBead_of_ne h hcq, coe_legBead_of_ne h hcp]
    exact rootMerge_rootPlace hpq _ _ (fun i ↦ by fin_cases i <;> simp [hpq.symm, hcp])
      (fun i ↦ by fin_cases i <;> simp [hcq]) _
  merge_bead_self {p q} hpq := by
    rw [coe_legBead_self, coe_legBead_self]
    exact rootMerge_rootPlace hpq _ _ (fun _ ↦ hpq.symm) (fun _ ↦ by simp) _
  merge_assoc := rootMerge_assoc
  merge_merge := rootMerge_rootMerge
  merge_crossing := hK.merge_crossing

end Canon.FormalQuantumGroup

end
