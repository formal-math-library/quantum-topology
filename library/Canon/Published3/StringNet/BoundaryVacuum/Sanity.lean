import Canon.Lemmas.StringNet.GappedBoundary.VacuumState
import Canon.Published3.StringNet.BoundaryVacuum
import Canon.StringNet.GappedBoundary.Model.Sanity

/-!
# Tests for the vacuum of the Levin–Wen model with a gapped boundary

* Every vertex term keeps the vacuum, and the vacuum is not zero.
* When the unit object represents its class, the spins are the unit constraints.
* The vacuum does not depend on how the representative is identified with the unit object.
* Different simple objects on the boundary give different states.
-/

namespace Published3.BoundaryVacuumSanity

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat StringNet
open SurfaceSpaceSanity (pureState siteMap_pureState)
open SurfaceLatticeModelSanity (pureState_ne_zero pureState_eq_zero_of_edge
  pureState_eq_zero_of_boundaryEdge)
open scoped TensorProduct

universe w v u v₂ u₂

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] {V W E : Type} (L : SurfaceLattice V W E)

/-- Value. When a bulk vertex carries the unit object itself, its spin is the unit constraint. -/
theorem unitSpin_refl : unitSpin k (Iso.refl (𝟙_ C)) true = (λ_ (𝟙_ C)).inv ∧
    unitSpin k (Iso.refl (𝟙_ C)) false = (λ_ (𝟙_ C)).hom := by
  constructor
  · change 𝟙 _ ≫ (λ_ (𝟙_ C)).inv ≫ (𝟙 _ ⊗ₘ 𝟙 _) = _
    simp
  · change (𝟙 _ ⊗ₘ 𝟙 _) ≫ (λ_ (𝟙_ C)).hom ≫ 𝟙 _ = _
    simp

omit [Preadditive C] [Linear k C] in
/-- Value. When the bulk edge at a boundary vertex carries the unit object itself, the spin is the
unit constraint of the module category. -/
theorem unitBoundarySpin_refl (m : M) :
    unitBoundarySpin k (Iso.refl (𝟙_ C)) m true = (λₗ[C] m).inv ∧
      unitBoundarySpin k (Iso.refl (𝟙_ C)) m false = (λₗ[C] m).hom := by
  constructor
  · change (λₗ[C] m).inv ≫ 𝟙 _ ⊵ₗ m = _
    simp
  · change 𝟙 _ ⊵ₗ m ≫ (λₗ[C] m).hom = _
    simp

variable [IsFusion k C] (m : SimpleClass M)

open Classical in
/-- The vacuum is a product of vectors at the sites. -/
theorem boundaryVacuum_eq_pureState :
    boundaryVacuum k C L m = (pureState (fun _ => Pi.single (SimpleClass.unit k C) 1)
      (fun _ => Pi.single m 1)
      (fun v => Pi.single (fun _ => SimpleClass.unit k C)
        (unitSpin k (SimpleClass.nonempty_unit_out_iso k).some (L.split v)))
      (fun w => Pi.single (SimpleClass.unit k C, m, m)
        (unitBoundarySpin k (SimpleClass.nonempty_unit_out_iso k).some m.out
          (L.boundarySplit w))) : L.Space k C M) :=
  rfl

/-- Property. The term of a bulk vertex keeps the vacuum. -/
theorem vertexTerm_boundaryVacuum [Finite E] [Finite (SimpleClass C)] (v : V) :
    L.vertexTerm k C M v (boundaryVacuum k C L m) = boundaryVacuum k C L m := by
  classical
  cases nonempty_fintype E
  cases nonempty_fintype (SimpleClass C)
  rw [boundaryVacuum_eq_pureState]
  simp only [SurfaceLattice.vertexTerm, finsum_eq_sum_of_fintype, LinearMap.sum_apply,
    siteMap_pureState]
  refine Eq.trans (Fintype.sum_eq_single (fun _ : E => SimpleClass.unit k C) fun l hl => ?_) ?_
  · obtain ⟨e, he⟩ : ∃ e, l e ≠ SimpleClass.unit k C := Function.ne_iff.1 hl
    refine pureState_eq_zero_of_edge _ e ?_
    simp [SurfaceLattice.relabel, he]
  · try dsimp only
    refine congr (congr (congr (congrArg _ ?_) rfl) ?_) rfl
    · funext e
      simp [SurfaceLattice.relabel]
    · funext u
      rcases eq_or_ne u v with rfl | hu
      · funext t
        by_cases ht : t = fun _ => SimpleClass.unit k C
        · subst ht
          simp
        · simp [ht]
      · first
          | (simp [hu]; done)
          | (simp only [Function.update, dif_neg hu]; rfl)

/-- Property. The term of a boundary vertex keeps the vacuum. -/
theorem boundaryVertexTerm_boundaryVacuum [Finite E] [Finite W] [Finite (SimpleClass C)]
    [Finite (SimpleClass M)] (w : W) :
    L.boundaryVertexTerm k C M w (boundaryVacuum k C L m) = boundaryVacuum k C L m := by
  classical
  cases nonempty_fintype E
  cases nonempty_fintype W
  cases nonempty_fintype (SimpleClass C)
  cases nonempty_fintype (SimpleClass M)
  rw [boundaryVacuum_eq_pureState]
  simp only [SurfaceLattice.boundaryVertexTerm, finsum_eq_sum_of_fintype, LinearMap.sum_apply,
    Fintype.sum_prod_type, siteMap_pureState]
  refine Eq.trans (Fintype.sum_eq_single (fun _ : E => SimpleClass.unit k C) fun l hl => ?_) ?_
  · obtain ⟨e, he⟩ : ∃ e, l e ≠ SimpleClass.unit k C := Function.ne_iff.1 hl
    refine Finset.sum_eq_zero fun n _ => pureState_eq_zero_of_edge _ e ?_
    simp [SurfaceLattice.relabel, he]
  refine Eq.trans (Fintype.sum_eq_single (fun _ : W => m) fun n hn => ?_) ?_
  · obtain ⟨u, hu⟩ : ∃ u, n u ≠ m := Function.ne_iff.1 hn
    refine pureState_eq_zero_of_boundaryEdge _ u ?_
    simp [SurfaceLattice.relabel, hu]
  · try dsimp only
    refine congr (congr (congr (congrArg _ ?_) ?_) rfl) ?_
    · funext e
      simp [SurfaceLattice.relabel]
    · funext u
      simp [SurfaceLattice.relabel]
    · funext u
      rcases eq_or_ne u w with rfl | hu
      · funext t
        by_cases ht : t = (SimpleClass.unit k C, m, m)
        · subst ht
          simp
        · simp [ht]
      · first
          | (simp [hu]; done)
          | (simp only [Function.update, dif_neg hu]; rfl)

omit [IsFusion k C] in
/-- The spin of a bulk vertex is not zero. -/
theorem unitSpin_ne_zero {u : C} (hu : 𝟙 u ≠ 0) (i : u ≅ 𝟙_ C) (b : Bool) : unitSpin k i b ≠ 0 := by
  have h : (i.hom ≫ (λ_ (𝟙_ C)).inv ≫ (i.inv ⊗ₘ i.inv)) ≫
      (i.hom ⊗ₘ i.hom) ≫ (λ_ (𝟙_ C)).hom ≫ i.inv = 𝟙 u := by
    simp
  intro h0
  refine hu (h.symm.trans ?_)
  cases b
  · exact (congrArg (_ ≫ ·) h0).trans Limits.comp_zero
  · exact (congrArg (· ≫ _) h0).trans Limits.zero_comp

omit [Preadditive C] [Linear k C] [IsFusion k C] in
/-- The spin of a boundary vertex is not zero. -/
theorem unitBoundarySpin_ne_zero {u : C} (i : u ≅ 𝟙_ C) {x : M} (hx : 𝟙 x ≠ 0) (b : Bool) :
    unitBoundarySpin k i x b ≠ 0 := by
  have h : ((λₗ[C] x).inv ≫ i.inv ⊵ₗ x) ≫ i.hom ⊵ₗ x ≫ (λₗ[C] x).hom = 𝟙 x := by
    simp
  intro h0
  refine hx (h.symm.trans ?_)
  cases b
  · exact (congrArg (_ ≫ ·) h0).trans Limits.comp_zero
  · exact (congrArg (· ≫ _) h0).trans Limits.zero_comp

/-- Property. The vacuum is not zero. -/
theorem boundaryVacuum_ne_zero [Fintype V] [Fintype W] [Fintype E] :
    boundaryVacuum k C L m ≠ 0 := by
  classical
  rw [boundaryVacuum_eq_pureState]
  refine pureState_ne_zero _ (fun _ => by simp) (fun _ => by simp) (fun v h => ?_) fun w h => ?_
  · have h1 := congrFun h fun _ => SimpleClass.unit k C
    rw [Pi.single_eq_same] at h1
    exact unitSpin_ne_zero (id_nonzero _) _ _ h1
  · have h1 := congrFun h (SimpleClass.unit k C, m, m)
    rw [Pi.single_eq_same] at h1
    exact unitBoundarySpin_ne_zero _ (id_nonzero _) _ h1

/-- Property. On a lattice with boundary, different simple objects on the boundary give different
states. -/
theorem injective_boundaryVacuum [Nonempty W] [Fintype V] [Fintype W] [Fintype E] :
    Function.Injective fun m : SimpleClass M => boundaryVacuum k C L m := by
  classical
  intro m m' h
  replace h : boundaryVacuum k C L m = boundaryVacuum k C L m' := h
  by_contra hm
  obtain ⟨w⟩ := ‹Nonempty W›
  refine boundaryVacuum_ne_zero L m (Eq.trans ?_ ((congrArg (L.siteMap k C M 1
    (Function.update 1 w (SurfaceLattice.relabel k m m)) 1 1) h).trans ?_))
  · rw [boundaryVacuum_eq_pureState, siteMap_pureState]
    congr 1
    funext u
    rcases eq_or_ne u w with rfl | hu
    · simp [SurfaceLattice.relabel]
    · simp [Function.update_of_ne hu]
  · rw [boundaryVacuum_eq_pureState, siteMap_pureState]
    refine pureState_eq_zero_of_boundaryEdge _ w ?_
    simp [SurfaceLattice.relabel, hm]

omit [IsFusion k C] in
/-- The spin of a bulk vertex for a multiple of an isomorphism. -/
theorem unitSpin_smul [MonoidalPreadditive C] [MonoidalLinear k C] {u : C} {i j : u ≅ 𝟙_ C} {c : kˣ}
    (h : j.hom = (c : k) • i.hom) (h' : j.inv = ((c⁻¹ : kˣ) : k) • i.inv) (b : Bool) :
    unitSpin k j b = ((if b then c⁻¹ else c : kˣ) : k) • unitSpin k i b := by
  cases b
  · change (j.hom ⊗ₘ j.hom) ≫ (λ_ (𝟙_ C)).hom ≫ j.inv =
      (c : k) • ((i.hom ⊗ₘ i.hom) ≫ (λ_ (𝟙_ C)).hom ≫ i.inv)
    rw [h, h']
    simp [MonoidalCategory.tensorHom_def, smul_smul]
  · change j.hom ≫ (λ_ (𝟙_ C)).inv ≫ (j.inv ⊗ₘ j.inv) =
      ((c⁻¹ : kˣ) : k) • (i.hom ≫ (λ_ (𝟙_ C)).inv ≫ (i.inv ⊗ₘ i.inv))
    rw [h, h']
    simp [MonoidalCategory.tensorHom_def, smul_smul]

omit [IsFusion k C] in
/-- The spin of a boundary vertex for a multiple of an isomorphism. -/
theorem unitBoundarySpin_smul [ActionLinear k C M] {u : C} {i j : u ≅ 𝟙_ C} {c : kˣ}
    (h : j.hom = (c : k) • i.hom) (h' : j.inv = ((c⁻¹ : kˣ) : k) • i.inv) (x : M) (b : Bool) :
    unitBoundarySpin k j x b = ((if b then c⁻¹ else c : kˣ) : k) • unitBoundarySpin k i x b := by
  cases b
  · change j.hom ⊵ₗ x ≫ (λₗ[C] x).hom = (c : k) • (i.hom ⊵ₗ x ≫ (λₗ[C] x).hom)
    rw [h, ActionLinear.smul_actionHomLeft, Linear.smul_comp]
  · change (λₗ[C] x).inv ≫ j.inv ⊵ₗ x = ((c⁻¹ : kˣ) : k) • ((λₗ[C] x).inv ≫ i.inv ⊵ₗ x)
    rw [h', ActionLinear.smul_actionHomLeft, Linear.comp_smul]

open Classical in
/-- Property. The vacuum does not depend on the isomorphism `j` that identifies the representative
of the class of the unit object with the unit object. -/
theorem boundaryVacuum_eq_state [MonoidalPreadditive C] [MonoidalLinear k C] [ActionLinear k C M]
    [Fintype V] [Fintype W] [Fintype E] (j : (SimpleClass.unit k C).out ≅ 𝟙_ C) :
    boundaryVacuum k C L m = (pureState (fun _ => Pi.single (SimpleClass.unit k C) 1)
      (fun _ => Pi.single m 1)
      (fun v => Pi.single (fun _ => SimpleClass.unit k C) (unitSpin k j (L.split v)))
      (fun w => Pi.single (SimpleClass.unit k C, m, m)
        (unitBoundarySpin k j m.out (L.boundarySplit w))) : L.Space k C M) := by
  let i : (SimpleClass.unit k C).out ≅ 𝟙_ C := (SimpleClass.nonempty_unit_out_iso k).some
  obtain ⟨c, hc, hc'⟩ : ∃ c : kˣ, j.hom = (c : k) • i.hom ∧ j.inv = ((c⁻¹ : kˣ) : k) • i.inv := by
    obtain ⟨a, ha⟩ := (IsFusion.unit_end (k := k) (C := C)).2 (i.inv ≫ j.hom)
    obtain ⟨b, hb⟩ := (IsFusion.unit_end (k := k) (C := C)).2 (j.inv ≫ i.hom)
    have ha' : a • 𝟙 (𝟙_ C) = i.inv ≫ j.hom := (Algebra.algebraMap_eq_smul_one a).symm.trans ha
    have hb' : b • 𝟙 (𝟙_ C) = j.inv ≫ i.hom := (Algebra.algebraMap_eq_smul_one b).symm.trans hb
    have := IsFusion.simple_unit k C
    have hab : a * b = 1 := smul_left_injective k (id_nonzero (𝟙_ C)) (by
      have h := congrArg₂ (· ≫ ·) ha' hb'
      simpa [smul_smul, mul_comm b a] using h)
    refine ⟨⟨a, b, hab, (mul_comm b a).trans hab⟩, ?_, ?_⟩
    · change j.hom = a • i.hom
      rw [← Category.comp_id i.hom, ← Linear.comp_smul, ha', Iso.hom_inv_id_assoc]
    · change j.inv = b • i.inv
      rw [← Category.id_comp i.inv, ← Linear.smul_comp, hb', Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
  have hV : (fun v => (Pi.single (fun _ => SimpleClass.unit k C) (unitSpin k j (L.split v)) :
      L.BulkSite k C v)) = fun v => ((if L.split v then c⁻¹ else c : kˣ) : k) •
        (Pi.single (fun _ => SimpleClass.unit k C) (unitSpin k i (L.split v)) : L.BulkSite k C v) :=
    funext fun v => by
      rw [← Pi.single_smul, unitSpin_smul hc hc']
  have hW : (fun w => (Pi.single (SimpleClass.unit k C, m, m)
      (unitBoundarySpin k j m.out (L.boundarySplit w)) : L.BoundarySite k C M w)) =
        fun w => ((if L.boundarySplit w then c⁻¹ else c : kˣ) : k) • (Pi.single
          (SimpleClass.unit k C, m, m) (unitBoundarySpin k i m.out (L.boundarySplit w)) :
            L.BoundarySite k C M w) :=
    funext fun v => by
      rw [← Pi.single_smul, unitBoundarySpin_smul hc hc']
  have h1 : (∏ v, (if L.split v then c⁻¹ else c)) * ∏ w, (if L.boundarySplit w then c⁻¹ else c) =
      1 := by
    have h := L.prod_ends fun _ b => if b then c⁻¹ else c
    refine Eq.trans ?_ (h.trans (by simp))
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    cases L.split v <;> simp
  rw [hV, hW, pureState, MultilinearMap.map_smul_univ, MultilinearMap.map_smul_univ,
    TensorProduct.smul_tmul_smul, ← Units.coe_prod, ← Units.coe_prod, ← Units.val_mul, h1,
    Units.val_one, one_smul]
  rfl

end Published3.BoundaryVacuumSanity
