import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Deformation.Transport
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Ext

/-!
# Forgetting legs of the completed tensor powers of `U_√ℏ`

The counit in all legs outside an embedded set is left inverse to placing in that set and takes
the tensor powers of the core subalgebra into each other.

## Main definitions

* `Canon.FormalQuantumGroup.rootProject`: the counit outside a set of legs.

## Main statements

* `Canon.FormalQuantumGroup.rootProject_rootPlace`: it is left inverse to placing.
* `Canon.FormalQuantumGroup.IsStandardData.rootPlace_mem_iff`: placing reflects the core.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} {m n : ℕ}

variable (k I) in
/-- A leg among those of `σ` to its place there, any other leg to its counit. -/
def projectLeg (σ : Fin m ↪ Fin n) (j : Fin n) : Free I k →ₐ[k] ⨂[k] _ : Fin m, Free I k := by
  classical
  exact if h : ∃ i, σ i = j then
    PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin m ↦ Free I k) h.choose
  else (Algebra.ofId k _).comp (counit I k)

omit [Algebra ℚ k] in
theorem projectLeg_apply (σ : Fin m ↪ Fin n) (i : Fin m) :
    projectLeg k I σ (σ i) =
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin m ↦ Free I k) i := by
  have h : ∃ i', σ i' = σ i := ⟨i, rfl⟩
  rw [projectLeg, dif_pos h, σ.injective h.choose_spec]

variable (k I) in
/-- The counit in the legs outside those of `σ`. -/
def projectLegs (σ : Fin m ↪ Fin n) :
    (⨂[k] _ : Fin n, Free I k) →ₐ[k] ⨂[k] _ : Fin m, Free I k :=
  tensorPowerLift (projectLeg k I σ) fun j l hjl x y ↦ by
    classical
    unfold projectLeg
    split_ifs with hj hl
    · refine commute_singleAlgHom (fun e ↦ hjl ?_) x y
      rw [← hj.choose_spec, ← hl.choose_spec, e]
    · exact Algebra.commute_algebraMap_right (counit I k y)
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin m ↦ Free I k) hj.choose x)
    all_goals
      exact Algebra.commute_algebraMap_left (R := k) (A := ⨂[k] _ : Fin m, Free I k) (counit I k x)
        _

omit [Algebra ℚ k] in
theorem projectLegs_single (σ : Fin m ↪ Fin n) (j : Fin n) (x : Free I k) :
    projectLegs k I σ (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n ↦ Free I k) j x) =
      projectLeg k I σ j x :=
  tensorPowerLift_single _ _ j x

variable {a : I → I → ℤ} {d : I → kˣ}

/-- The projected relators are relators or vanish. -/
theorem mapAlgHom_projectLegs_rel (σ : Fin m ↪ Fin n) (j : Fin n) {r : PowerSeries (Free I k)}
    (hr : Rel d a r) :
    mapAlgHom (projectLegs k I σ) (legSeries j r) = 0 ∨
      ∃ i, mapAlgHom (projectLegs k I σ) (legSeries j r) = legSeries i r := by
  have e : mapAlgHom (projectLegs k I σ) (legSeries j r) = mapAlgHom (projectLeg k I σ j) r :=
    PowerSeries.ext fun p ↦ by
      simp [legSeries, mapAlgHom_apply, projectLegs_single, -PiTensorProduct.singleAlgHom_apply]
  by_cases h : ∃ i, σ i = j
  · obtain ⟨i, rfl⟩ := h
    exact Or.inr ⟨i, by rw [e, projectLeg_apply]; rfl⟩
  · refine Or.inl (PowerSeries.ext fun p ↦ ?_)
    have h0 := congrArg (coeff p) (mapAlgHom_counit_rel (k := k) hr)
    rw [e, projectLeg, dif_neg h]
    simp only [mapAlgHom_apply, coeff_map, map_zero, RingHom.coe_coe, AlgHom.comp_apply] at h0 ⊢
    rw [h0, map_zero]

variable (a d) in
/-- The counit in the legs of a completed tensor power outside those of `σ`. -/
def rootProject (σ : Fin m ↪ Fin n) : RootPower a d n →ₐ[PowerSeries k] RootPower a d m :=
  let f : RootPower a d n →ₐ[k] RootPower a d m :=
    (rootRelationIdeal a d n).ringCon.liftₐ
      ((rootMk a d m).comp (mapAlgHom (projectLegs k I σ))) fun x y hxy ↦ by
        refine rootMk_eq_rootMk_iff.2 ?_
        simp only [RingHom.coe_coe]
        rw [← map_sub]
        refine HAdic.map_mem_closedSpan (mapAlgHom (projectLegs k I σ)).toRingHom
          (by simp [mapAlgHom_apply, PowerSeries.map_X]) ?_ ((TwoSidedIdeal.rel_iff _ _ _).1 hxy)
        rintro _ ⟨_, ⟨j, r, hr, rfl⟩, rfl⟩
        change mapAlgHom (projectLegs k I σ) (HAdic.squareParameter (k := k) (legSeries j r)) ∈ _
        rw [HAdic.mapAlgHom_squareParameter]
        rcases mapAlgHom_projectLegs_rel σ j hr with e | ⟨i, e⟩ <;> rw [e]
        · rw [map_zero]
          exact TwoSidedIdeal.zero_mem _
        · exact HAdic.subset_closedSpan _ ⟨_, ⟨i, r, hr, rfl⟩, rfl⟩
  { f.toRingHom with
    commutes' := fun r ↦ by
      change rootMk a d m (mapAlgHom (projectLegs k I σ) (scalarSeries r)) =
        rootMk a d m (scalarSeries r)
      congr 1
      ext j
      simp [scalarSeries, mapAlgHom_apply] }

theorem rootProject_rootMk (σ : Fin m ↪ Fin n) (u : PowerSeries (⨂[k] _ : Fin n, Free I k)) :
    rootProject a d σ (rootMk a d n u) = rootMk a d m (mapAlgHom (projectLegs k I σ) u) :=
  rfl

/-- Projecting is left inverse to placing. -/
theorem rootProject_rootPlace (σ : Fin m ↪ Fin n) (x : RootPower a d m) :
    rootProject a d σ (rootPlace a d σ x) = x := by
  obtain ⟨u, rfl⟩ := rootMk_surjective (a := a) (d := d) x
  rw [rootPlace_rootMk, rootProject_rootMk]
  congr 1
  ext j
  simp only [mapAlgHom_apply, coeff_map, RingHom.coe_coe]
  exact DFunLike.congr_fun (f := (projectLegs k I σ).comp (placeLegs σ)) (g := AlgHom.id k _)
    (PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ by
      simp [placeLegs, tensorPowerLift_single, projectLegs_single, projectLeg_apply,
        -PiTensorProduct.singleAlgHom_apply]) _

/-- Outside the legs kept a leg projects to a scalar. -/
theorem exists_rootProject_singleLeg (σ : Fin m ↪ Fin n) {j : Fin n} (hj : ¬∃ i, σ i = j)
    (x : RootPower a d 1) :
    ∃ r, rootProject a d σ (rootPlace a d (singleLeg j) x) =
      algebraMap (PowerSeries k) (RootPower a d m) r := by
  obtain ⟨u, rfl⟩ := rootMk_surjective (a := a) (d := d) x
  let ε : (⨂[k] _ : Fin 1, Free I k) →ₐ[k] k :=
    tensorPowerLift (fun _ ↦ counit I k) fun _ _ _ _ _ ↦ Commute.all _ _
  refine ⟨mapAlgHom ε u, ?_⟩
  rw [rootPlace_rootMk, rootProject_rootMk, algebraMap_rootPower]
  congr 1
  ext p
  simp only [scalarSeries, mapAlgHom_apply, coeff_map, RingHom.coe_coe]
  have e : (projectLegs k I σ).comp (placeLegs (singleLeg j)) =
      (Algebra.ofId k _).comp ε := PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun y ↦ by
    simp only [ε, AlgHom.comp_apply, placeLegs, tensorPowerLift_single, projectLegs_single]
    rw [show singleLeg j i = j from rfl, projectLeg, dif_neg hj]
    rw [AlgHom.comp_apply]
  exact DFunLike.congr_fun e _

namespace IsStandardData

variable [Fintype I] [DecidableEq I] {D : CartanDatum I} {w : List I} (h : IsStandardData D d w)

variable (h1 : (1 : RootPower D.a d 1) ∈ coreTensorPower D d w h 1)
  (hmul : ∀ x ∈ coreTensorPower D d w h 1, ∀ y ∈ coreTensorPower D d w h 1,
    x * y ∈ coreTensorPower D d w h 1)

include h1 in
/-- The unit lies in every tensor power of the core subalgebra if it lies in the core. -/
theorem one_mem_coreTensorPower : (1 : RootPower D.a d n) ∈ coreTensorPower D d w h n := by
  have := h.prod_rootPlace_mem (n := n) (g := fun _ ↦ 1) fun _ ↦ h1
  simpa [List.ofFn_eq_map] using this

include h1 hmul in
/-- Products of lists of elements of a power of the core subalgebra lie in it. -/
theorem list_prod_mem_coreTensorPower {L : List (RootPower D.a d n)}
    (hL : ∀ x ∈ L, x ∈ coreTensorPower D d w h n) : L.prod ∈ coreTensorPower D d w h n := by
  induction L with
  | nil => simpa using h.one_mem_coreTensorPower h1
  | cons x L ih =>
    rw [List.prod_cons]
    exact h.mul_mem_coreTensorPower hmul (hL x List.mem_cons_self)
      (ih fun y hy ↦ hL y (List.mem_cons_of_mem _ hy))

include h1 in
/-- The core subalgebra placed in a leg lies in the tensor power. -/
theorem singleLeg_mem (j : Fin n) {x : RootPower D.a d 1}
    (hx : x ∈ coreTensorPower D d w h 1) :
    rootPlace D.a d (singleLeg j) x ∈ coreTensorPower D d w h n := by
  classical
  have := h.prod_rootPlace_mem (n := n) (g := Function.update 1 j x) fun i ↦ by
    rcases eq_or_ne i j with rfl | hi <;> simp [*]
  have e : (fun i ↦ rootPlace D.a d (singleLeg i)
      (Function.update (1 : Fin n → RootPower D.a d 1) j x i)) =
      Pi.mulSingle j (rootPlace D.a d (singleLeg j) x) := funext fun i ↦ by
    rcases eq_or_ne i j with rfl | hi <;> simp [*]
  rwa [e, FiniteType.EnvelopingPower.prod_ofFn_mulSingle] at this

include h1 hmul in
/-- An algebra map between tensor powers that takes the core in each leg into a tensor power of
the core takes the whole power there. -/
theorem map_mem_of_singleLeg (f : RootPower D.a d m →ₐ[PowerSeries k] RootPower D.a d n)
    (hf : ∀ i, ∀ y ∈ coreTensorPower D d w h 1,
      f (rootPlace D.a d (singleLeg i) y) ∈ coreTensorPower D d w h n)
    {x : RootPower D.a d m} (hx : x ∈ coreTensorPower D d w h m) :
    f x ∈ coreTensorPower D d w h n := by
  refine h.map_mem_coreTensorPower f.toLinearMap (fun J ↦ ?_) hx
  rw [AlgHom.toLinearMap_apply, h.coreTensorBasis_eq_prod, map_list_prod, List.map_ofFn]
  refine h.list_prod_mem_coreTensorPower h1 hmul fun y hy ↦ ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
  exact hf i _ (h.coreTensorBasis_mem_coreTensorPower _)

include h1 hmul in
/-- Placing takes the tensor powers of the core subalgebra into each other. -/
theorem rootPlace_mem (σ : Fin m ↪ Fin n) {x : RootPower D.a d m}
    (hx : x ∈ coreTensorPower D d w h m) :
    rootPlace D.a d σ x ∈ coreTensorPower D d w h n := by
  refine h.map_mem_of_singleLeg h1 hmul _ (fun i y hy ↦ ?_) hx
  rw [rootPlace_rootPlace,
    show (singleLeg i).trans σ = singleLeg (σ i) from Function.Embedding.ext fun _ ↦ rfl]
  exact h.singleLeg_mem h1 _ hy

include h1 hmul in
/-- Projecting takes the tensor powers of the core subalgebra into each other. -/
theorem rootProject_mem (σ : Fin m ↪ Fin n) {x : RootPower D.a d n}
    (hx : x ∈ coreTensorPower D d w h n) :
    rootProject D.a d σ x ∈ coreTensorPower D d w h m := by
  refine h.map_mem_of_singleLeg h1 hmul _ (fun j y hy ↦ ?_) hx
  by_cases hj : ∃ i, σ i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [show singleLeg (σ i) = (singleLeg i).trans σ from Function.Embedding.ext fun _ ↦ rfl,
      ← rootPlace_rootPlace, rootProject_rootPlace]
    exact h.singleLeg_mem h1 _ hy
  · obtain ⟨r, hr⟩ := exists_rootProject_singleLeg σ hj y
    rw [hr, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (h.one_mem_coreTensorPower h1)

include h1 hmul in
/-- Placing reflects the tensor powers of the core subalgebra. -/
theorem rootPlace_mem_iff (σ : Fin m ↪ Fin n) {x : RootPower D.a d m} :
    rootPlace D.a d σ x ∈ coreTensorPower D d w h n ↔ x ∈ coreTensorPower D d w h m :=
  ⟨fun hx ↦ rootProject_rootPlace σ x ▸ h.rootProject_mem h1 hmul σ hx,
    fun hx ↦ h.rootPlace_mem h1 hmul σ hx⟩

end IsStandardData

end Canon.FormalQuantumGroup

end
