import Canon.RepresentationTheory.Hecke.TypeA


noncomputable section

namespace HeckeAlgebra

namespace Agreement

theorem sigma_mul_comm_of_far {n : ℕ} (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    BraidGroup.sigma i * BraidGroup.sigma j =
      (BraidGroup.sigma j * BraidGroup.sigma i : BraidGroup n) := by
  have hm : ∀ a b : Fin (n - 1), a.val + 2 ≤ b.val ∨ b.val + 2 ≤ a.val →
      CoxeterMatrix.A (n - 1) a b = 2 := by
    intro a b hab
    show (if a = b then 1 else _) = 2
    rw [if_neg (by rintro rfl; omega), if_neg (by omega)]
  have := PresentedGroup.one_of_mem (rels := (CoxeterMatrix.A (n - 1)).braidRelationsSet)
    ⟨(i, j), rfl⟩
  simp only [Function.uncurry_apply_pair, CoxeterMatrix.braidRelation, map_mul, map_inv,
    map_list_prod, List.map_map] at this
  have h2 := mul_inv_eq_one.1 this
  rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, hm i j (.inl h), hm j i (.inr h)] at h2
  simp only [CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Function.comp_apply] at h2
  exact h2

theorem sigma_braid {n : ℕ} (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    BraidGroup.sigma i * BraidGroup.sigma j * BraidGroup.sigma i =
      (BraidGroup.sigma j * BraidGroup.sigma i * BraidGroup.sigma j : BraidGroup n) := by
  have hm : ∀ a b : Fin (n - 1), a.val + 1 = b.val ∨ b.val + 1 = a.val →
      CoxeterMatrix.A (n - 1) a b = 3 := by
    intro a b hab
    show (if a = b then 1 else _) = 3
    rw [if_neg (by rintro rfl; omega), if_pos (by omega)]
  have := PresentedGroup.one_of_mem (rels := (CoxeterMatrix.A (n - 1)).braidRelationsSet)
    ⟨(i, j), rfl⟩
  simp only [Function.uncurry_apply_pair, CoxeterMatrix.braidRelation, map_mul, map_inv,
    map_list_prod, List.map_map] at this
  have h2 := mul_inv_eq_one.1 this
  rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, hm i j (.inl h), hm j i (.inr h)] at h2
  simp only [mul_assoc, CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Function.comp_apply] at h2 ⊢
  exact h2.symm

theorem lift_braidRelation_eq_one {n : ℕ} {G : Type*} [Group G] (f : Fin (n - 1) → G)
    (hfar : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → f i * f j = f j * f i)
    (hbraid : ∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j) :
    ∀ r ∈ (CoxeterMatrix.A (n - 1)).braidRelationsSet, FreeGroup.lift f r = 1 := by
  rintro _ ⟨⟨i, j⟩, rfl⟩
  simp only [Function.uncurry_apply_pair, CoxeterMatrix.braidRelation, map_mul, map_inv,
    map_list_prod, List.map_map]
  rw [mul_inv_eq_one, CoxeterSystem.braidWord, CoxeterSystem.braidWord,
    (CoxeterMatrix.A (n - 1)).symmetric j i]
  by_cases hij : i = j
  · subst hij; rfl
  by_cases hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val
  · have hm : CoxeterMatrix.A (n - 1) i j = 3 := by
      show (if i = j then 1 else _) = 3
      rw [if_neg hij, if_pos (by omega)]
    rw [hm]
    simp only [CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append,
      List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Function.comp_apply, FreeGroup.lift_apply_of]
    rcases hadj with h | h
    · simpa only [mul_assoc] using (hbraid i j h).symm
    · simpa only [mul_assoc] using hbraid j i h
  · have hm : CoxeterMatrix.A (n - 1) i j = 2 := by
      show (if i = j then 1 else _) = 2
      rw [if_neg hij, if_neg (by omega)]
    rw [hm]
    simp only [CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append,
      List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Function.comp_apply, FreeGroup.lift_apply_of]
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hfar i j (by omega)
    · exact (hfar j i (by omega)).symm

end Agreement

variable {Λ : Type*} [CommRing Λ] {x : Λˣ} {z : Λ} {n : ℕ}

theorem existsUnique_algHom_T_eq {A : Type*} [Ring A] [Algebra Λ A] (t : Fin (n - 1) → Aˣ)
    (hfar : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → (t i : A) * t j = t j * t i)
    (hbraid : ∀ i j : Fin (n - 1), i.val + 1 = j.val →
      (t i : A) * t j * t i = t j * t i * t j)
    (hquad : ∀ i : Fin (n - 1),
      (↑x⁻¹ : Λ) • (t i : A) - (x : Λ) • (↑(t i)⁻¹ : A) = algebraMap Λ A z) :
    ∃! φ : HeckeAlgebra Λ x z n →ₐ[Λ] A, ∀ i, φ (T i) = t i := by
  have hrel := Agreement.lift_braidRelation_eq_one t
    (fun i j h => Units.ext (by simpa only [Units.val_mul] using hfar i j h))
    (fun i j h => Units.ext (by simpa only [Units.val_mul] using hbraid i j h))
  let g : BraidGroup n →* Aˣ := PresentedGroup.toGroup hrel
  have hg : ∀ i : Fin (n - 1), g (BraidGroup.sigma i) = t i := fun i =>
    PresentedGroup.toGroup.of hrel
  let F : MonoidAlgebra Λ (BraidGroup n) →ₐ[Λ] A :=
    MonoidAlgebra.lift Λ A (BraidGroup n) ((Units.coeHom A).comp g)
  have hF : ∀ b, F (MonoidAlgebra.of Λ _ b) = (g b : A) := fun b => by
    simp only [F, MonoidAlgebra.lift_of, MonoidHom.comp_apply, Units.coeHom_apply]
  refine ⟨RingQuot.liftAlgHom Λ ⟨F, ?_⟩, fun i => ?_, fun ψ hψ => ?_⟩
  · rintro _ _ ⟨i⟩
    rw [map_sub, map_smul, map_smul, hF, hF, map_inv, hg, AlgHom.commutes, hquad]
  · change RingQuot.liftAlgHom Λ ⟨F, _⟩ (RingQuot.mkAlgHom Λ _ (MonoidAlgebra.of Λ _ _)) = _
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, hF, hg]
  · apply RingQuot.ringQuot_ext'
    refine MonoidAlgebra.algHom_ext (fun b => ?_) (Subsingleton.elim _ _)
    have hu : ψ.toMonoidHom.comp ofBraid = (Units.coeHom A).comp g := by
      have h1 : (ψ.toMonoidHom.comp (ofBraid (x := x) (z := z))).toHomUnits = g := by
        apply PresentedGroup.ext
        intro i
        apply Units.ext
        exact (hψ i).trans (congrArg Units.val (hg i)).symm
      ext b
      rw [← h1]
      rfl
    have h2 : ψ (ofBraid b) = (g b : A) := DFunLike.congr_fun hu b
    change ψ (ofBraid b) =
      RingQuot.liftAlgHom Λ ⟨F, _⟩ (RingQuot.mkAlgHom Λ _ (MonoidAlgebra.of Λ _ b))
    rw [RingQuot.liftAlgHom_mkAlgHom_apply]
    exact h2.trans (hF b).symm

theorem exists_units_of_algHom {A : Type*} [Ring A] [Algebra Λ A]
    (φ : HeckeAlgebra Λ x z n →ₐ[Λ] A) :
    ∃ t : Fin (n - 1) → Aˣ, (∀ i, (t i : A) = φ (T i)) ∧
      (∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → (t i : A) * t j = t j * t i) ∧
      (∀ i j : Fin (n - 1), i.val + 1 = j.val → (t i : A) * t j * t i = t j * t i * t j) ∧
      (∀ i : Fin (n - 1),
        (↑x⁻¹ : Λ) • (t i : A) - (x : Λ) • (↑(t i)⁻¹ : A) = algebraMap Λ A z) := by
  let u : BraidGroup n →* Aˣ := (φ.toMonoidHom.comp (ofBraid (x := x) (z := z))).toHomUnits
  have hu : ∀ b, (u b : A) = φ (ofBraid b) := fun b => rfl
  refine ⟨fun i => u (BraidGroup.sigma i), fun i => hu _, fun i j h => ?_, fun i j h => ?_,
    fun i => ?_⟩
  · rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul,
      Agreement.sigma_mul_comm_of_far i j h]
  · rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← map_mul,
      ← map_mul, ← map_mul, ← map_mul, Agreement.sigma_braid i j h]
  · have hq : (↑x⁻¹ : Λ) • ofBraid (BraidGroup.sigma i) -
        (x : Λ) • ofBraid (BraidGroup.sigma i)⁻¹ =
          algebraMap Λ (HeckeAlgebra Λ x z n) z := by
      have h := RingQuot.mkAlgHom_rel Λ (Rel.quadratic (Λ := Λ) (x := x) (z := z) i)
      rw [map_sub, map_smul, map_smul, AlgHom.commutes] at h
      exact h
    have h' := congrArg φ hq
    rw [map_sub, map_smul, map_smul, AlgHom.commutes] at h'
    rw [← map_inv, hu, hu]
    exact h'

theorem algHom_equiv_families (A : Type*) [Ring A] [Algebra Λ A] :
    ∃ e : (HeckeAlgebra Λ x z n →ₐ[Λ] A) ≃
      {t : Fin (n - 1) → Aˣ //
        (∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → (t i : A) * t j = t j * t i) ∧
        (∀ i j : Fin (n - 1), i.val + 1 = j.val → (t i : A) * t j * t i = t j * t i * t j) ∧
        (∀ i : Fin (n - 1),
          (↑x⁻¹ : Λ) • (t i : A) - (x : Λ) • (↑(t i)⁻¹ : A) = algebraMap Λ A z)},
      ∀ φ i, ((e φ).1 i : A) = φ (T i) := by
  classical
  have hE := fun φ : HeckeAlgebra Λ x z n →ₐ[Λ] A => exists_units_of_algHom φ
  let fwd : (HeckeAlgebra Λ x z n →ₐ[Λ] A) → _ := fun φ =>
    (⟨(hE φ).choose, (hE φ).choose_spec.2⟩ :
      {t : Fin (n - 1) → Aˣ //
        (∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → (t i : A) * t j = t j * t i) ∧
        (∀ i j : Fin (n - 1), i.val + 1 = j.val → (t i : A) * t j * t i = t j * t i * t j) ∧
        (∀ i : Fin (n - 1),
          (↑x⁻¹ : Λ) • (t i : A) - (x : Λ) • (↑(t i)⁻¹ : A) = algebraMap Λ A z)})
  have hfwd : ∀ φ i, ((fwd φ).1 i : A) = φ (T i) := fun φ => (hE φ).choose_spec.1
  refine ⟨Equiv.ofBijective fwd ⟨fun φ ψ h => ?_, fun t => ?_⟩, hfwd⟩
  · obtain ⟨χ, -, hχ⟩ := existsUnique_algHom_T_eq (fwd φ).1 (fwd φ).2.1 (fwd φ).2.2.1
      (fwd φ).2.2.2
    have h1 := hχ φ (fun i => (hfwd φ i).symm)
    have h2 := hχ ψ (fun i => by rw [h, hfwd])
    rw [h1, h2]
  · obtain ⟨χ, hχ, -⟩ := existsUnique_algHom_T_eq t.1 t.2.1 t.2.2.1 t.2.2.2
    refine ⟨χ, Subtype.ext (funext fun i => Units.ext ?_)⟩
    rw [hfwd, hχ]

end HeckeAlgebra

end
