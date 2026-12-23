import Canon.RepresentationTheory.QuantumGroup.TuraevInvariant.Artin


namespace TuraevBraid

open TensorProduct TensorPower

local notation "tp" => PiTensorProduct.tprod

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

noncomputable def extendRight (n : ℕ) :
    (⨂[F]^(n + 1) W ≃ₗ[F] ⨂[F]^(n + 1) W) →* (⨂[F]^(n + 2) W ≃ₗ[F] ⨂[F]^(n + 2) W) where
  toFun e := (mulEquiv (n := n + 1) (m := 1)).symm ≪≫ₗ
    TensorProduct.congr e (LinearEquiv.refl F (⨂[F]^1 W)) ≪≫ₗ
    mulEquiv (n := n + 1) (m := 1)
  map_one' := by
    refine LinearEquiv.ext fun v => ?_
    obtain ⟨w, rfl⟩ := (mulEquiv (R := F) (M := W) (n := n + 1) (m := 1)).surjective v
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add] at hs ht ⊢; rw [hs, ht]
    | tmul x y => simp
  map_mul' e e' := by
    refine LinearEquiv.ext fun v => ?_
    obtain ⟨w, rfl⟩ := (mulEquiv (R := F) (M := W) (n := n + 1) (m := 1)).surjective v
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add] at hs ht ⊢; rw [hs, ht]
    | tmul x y => simp

theorem extendRight_mulEquiv (n : ℕ) (e : ⨂[F]^(n + 1) W ≃ₗ[F] ⨂[F]^(n + 1) W)
    (x : ⨂[F]^(n + 1) W) (y : ⨂[F]^1 W) :
    extendRight n e (mulEquiv (n := n + 1) (m := 1) (x ⊗ₜ y)) =
      mulEquiv (n := n + 1) (m := 1) (e x ⊗ₜ y) := by
  simp [extendRight]


theorem mulEquiv_insertPair_tmul {n : ℕ} (i : Fin n) (f : Fin (n + 1) → W) (g : Fin 1 → W)
    (t : W ⊗[F] W) :
    mulEquiv (n := n + 1) (m := 1)
      (insertPair (n + 1) (i : Fin (n + 1 - 1)) f t ⊗ₜ[F] tp F g) =
      insertPair (n + 2) (i.castSucc : Fin (n + 2 - 1)) (Fin.append f g : Fin (n + 1 + 1) → W)
        t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]
  | tmul x y =>
    rw [insertPair_tmul', insertPair_tmul', mulEquiv_tmul_tprod]
    congr 1
    funext k
    simp only [append_apply_dite, upd2, Function.update_apply, lo, hi, Fin.ext_iff,
      Fin.val_castSucc]
    split_ifs <;> first | rfl | omega

theorem braidGeneratorAction_castSucc_tprod (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W) {n : ℕ}
    (i : Fin n) (f : Fin (n + 1) → W) (g : Fin 1 → W) :
    QuantumGroup.braidGeneratorAction c (n + 2) (i.castSucc : Fin (n + 2 - 1))
        (mulEquiv (n := n + 1) (m := 1) (tp F f ⊗ₜ tp F g)) =
      mulEquiv (n := n + 1) (m := 1)
        (QuantumGroup.braidGeneratorAction c (n + 1) (i : Fin (n + 1 - 1)) (tp F f) ⊗ₜ
          tp F g) := by
  rw [mulEquiv_tmul_tprod, braidGeneratorAction_tprod, braidGeneratorAction_tprod,
    mulEquiv_insertPair_tmul]
  have e1 : (Fin.append f g : Fin (n + 1 + 1) → W) (lo (i.castSucc : Fin (n + 2 - 1))) =
      f (lo (i : Fin (n + 1 - 1))) := by
    simp only [append_apply_dite, lo, Fin.val_castSucc]
    split_ifs with h
    · rfl
    · have := i.isLt; omega
  have e2 : (Fin.append f g : Fin (n + 1 + 1) → W) (hi (i.castSucc : Fin (n + 2 - 1))) =
      f (hi (i : Fin (n + 1 - 1))) := by
    simp only [append_apply_dite, hi, Fin.val_castSucc]
    split_ifs with h
    · rfl
    · have := i.isLt; omega
  rw [e1, e2]

theorem braidGeneratorAction_castSucc_mulEquiv (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W) {n : ℕ}
    (i : Fin n) (x : ⨂[F]^(n + 1) W) (y : ⨂[F]^1 W) :
    QuantumGroup.braidGeneratorAction c (n + 2) (i.castSucc : Fin (n + 2 - 1))
        (mulEquiv (n := n + 1) (m := 1) (x ⊗ₜ y)) =
      mulEquiv (n := n + 1) (m := 1)
        (QuantumGroup.braidGeneratorAction c (n + 1) (i : Fin (n + 1 - 1)) x ⊗ₜ y) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod s g =>
      simp only [map_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
        braidGeneratorAction_castSucc_tprod]
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]

theorem braidGroupRepresentation_addStrand (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W) (n : ℕ)
    (h₁ : ∀ r ∈ (CoxeterMatrix.A (n + 1 - 1)).braidRelationsSet,
      QuantumGroup.braidWordHom c (n + 1) r = 1)
    (h₂ : ∀ r ∈ (CoxeterMatrix.A (n + 2 - 1)).braidRelationsSet,
      QuantumGroup.braidWordHom c (n + 2) r = 1) (β : BraidGroup (n + 1)) :
    QuantumGroup.braidGroupRepresentation c (n + 2) h₂ (BraidGroup.addStrand n β) =
      extendRight n (QuantumGroup.braidGroupRepresentation c (n + 1) h₁ β) := by
  refine PresentedGroup.generated_by _ (MonoidHom.eqLocus
    ((QuantumGroup.braidGroupRepresentation c (n + 2) h₂).comp (BraidGroup.addStrand n))
    ((extendRight n).comp (QuantumGroup.braidGroupRepresentation c (n + 1) h₁)))
    (fun i => ?_) β
  change QuantumGroup.braidGroupRepresentation c (n + 2) h₂
      (BraidGroup.addStrand n (BraidGroup.sigma (n := n + 1) i)) =
    extendRight n (QuantumGroup.braidGroupRepresentation c (n + 1) h₁
      (BraidGroup.sigma (n := n + 1) i))
  have ha : BraidGroup.addStrand n (BraidGroup.sigma (n := n + 1) i) =
      BraidGroup.sigma (n := n + 2) i.castSucc := PresentedGroup.toGroup.of _
  have hr2 : QuantumGroup.braidGroupRepresentation c (n + 2) h₂
      (BraidGroup.sigma (n := n + 2) i.castSucc) =
      QuantumGroup.braidGeneratorAction c (n + 2) i.castSucc := PresentedGroup.toGroup.of _
  have hr1 : QuantumGroup.braidGroupRepresentation c (n + 1) h₁
      (BraidGroup.sigma (n := n + 1) i) =
      QuantumGroup.braidGeneratorAction c (n + 1) i := PresentedGroup.toGroup.of _
  rw [ha, hr2, hr1]
  refine LinearEquiv.ext fun v => ?_
  obtain ⟨w, rfl⟩ := (mulEquiv (R := F) (M := W) (n := n + 1) (m := 1)).surjective v
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul x y =>
    rw [extendRight_mulEquiv]
    exact braidGeneratorAction_castSucc_mulEquiv c i x y

end TuraevBraid


namespace TuraevBraid

open TensorProduct TensorPower

local notation "tp" => PiTensorProduct.tprod

section Tuples

variable {W : Type*}

theorem vecTwo_apply (a b : W) (j : Fin 2) : ![a, b] j = if (j : ℕ) = 0 then a else b := by
  fin_cases j <;> rfl

end Tuples

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

theorem mulEquiv_tmul_tensorSquareEquiv {n : ℕ} (f : Fin n → W) (g : Fin (n + 2) → W)
    (hg : ∀ k : Fin n, g (Fin.castAdd 2 k) = f k) (s : W ⊗[F] W) :
    mulEquiv (n := n) (m := 2) (tp F f ⊗ₜ tensorSquareEquiv s) =
      insertPair (n + 2) (Fin.last n : Fin (n + 2 - 1)) g s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, hs, ht]
  | tmul a b =>
    rw [tensorSquareEquiv_tmul, mulEquiv_tmul_tprod, insertPair_tmul']
    congr 1
    funext k
    simp only [append_apply_dite, vecTwo_apply, upd2, Function.update_apply, lo, hi,
      Fin.ext_iff, Fin.val_last]
    split_ifs with h1 h2 h3 h4 <;> first | rfl | omega | skip
    · rw [← hg]
      rfl

theorem braidGeneratorAction_last_tprod (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W) {n : ℕ}
    (f : Fin n → W) (t : W ⊗[F] W) :
    QuantumGroup.braidGeneratorAction c (n + 2) (Fin.last n : Fin (n + 2 - 1))
        (mulEquiv (n := n) (m := 2) (tp F f ⊗ₜ tensorSquareEquiv t)) =
      mulEquiv (n := n) (m := 2) (tp F f ⊗ₜ tensorSquareEquiv (c t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, hs, ht]
  | tmul a b =>
    have hg : ∀ k : Fin n, (Fin.append f ![a, b] : Fin (n + 2) → W) (Fin.castAdd 2 k) = f k :=
      fun k => Fin.append_left _ _ _
    rw [mulEquiv_tmul_tensorSquareEquiv f _ hg, mulEquiv_tmul_tensorSquareEquiv f _ hg,
      insertPair_tmul', braidGeneratorAction_tprod, insertPair_upd2]
    congr 3
    · simp [upd2, lo, hi, Fin.ext_iff]
    · simp [upd2]

theorem braidGeneratorAction_last_mulEquiv (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W) {n : ℕ}
    (x : ⨂[F]^n W) (t : W ⊗[F] W) :
    QuantumGroup.braidGeneratorAction c (n + 2) (Fin.last n : Fin (n + 2 - 1))
        (mulEquiv (n := n) (m := 2) (x ⊗ₜ tensorSquareEquiv t)) =
      mulEquiv (n := n) (m := 2) (x ⊗ₜ tensorSquareEquiv (c t)) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    simp only [← TensorProduct.smul_tmul', map_smul, braidGeneratorAction_last_tprod]
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]

end TuraevBraid


namespace TuraevBraid

section Operator

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem braidGroupRep_wordProd (S : EnhancedYangBaxterOperator K V) (n : ℕ)
    (h : TuraevBraid.ArtinRelatorsActTrivially S n) (w : List (Fin (n - 1) × Bool)) :
    TuraevBraid.braidGroupRep S n h (TuraevBraid.wordProd n w) =
      QuantumGroup.braidWordHom S.R n (FreeGroup.mk w) := by
  induction w with
  | nil => simp [TuraevBraid.wordProd, ← FreeGroup.one_eq_mk]
  | cons a w ih =>
    have hmk : FreeGroup.mk (a :: w) = FreeGroup.mk [a] * FreeGroup.mk w := by
      rw [FreeGroup.mul_mk]
      rfl
    have hσ : TuraevBraid.braidGroupRep S n h (BraidGroup.sigma a.1) =
        QuantumGroup.braidWordHom S.R n (FreeGroup.of a.1) := PresentedGroup.toGroup.of h
    rw [hmk, map_mul, ← ih]
    simp only [TuraevBraid.wordProd, List.map_cons, List.prod_cons, map_mul]
    congr 1
    obtain ⟨i, b⟩ := a
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, map_inv]
      rw [hσ, ← map_inv]
      rfl
    · simp only [↓reduceIte]
      exact hσ

theorem turaevInvariant_eq_braidTrace (S : EnhancedYangBaxterOperator K V) (n : ℕ)
    (h : TuraevBraid.ArtinRelatorsActTrivially S n) (w : List (Fin (n - 1) × Bool)) :
    S.turaevInvariant n w =
      ((S.a ^ (-GeometricBraid.wordWrithe w) * S.b ^ (-(n : ℤ)) : Kˣ) : K) *
        TuraevBraid.braidTrace S n h (TuraevBraid.wordProd n w) := by
  rw [EnhancedYangBaxterOperator.turaevInvariant, TuraevBraid.braidTrace, braidGroupRep_wordProd]

end Operator

end TuraevBraid


namespace TuraevBraid

theorem exponentSum_relator (n : ℕ) : ∀ r ∈ (CoxeterMatrix.A (n - 1)).braidRelationsSet,
    FreeGroup.lift (fun _ : Fin (n - 1) => Multiplicative.ofAdd (1 : ℤ)) r = 1 := by
  rintro _ ⟨⟨i, j⟩, rfl⟩
  simp only [Function.uncurry_apply_pair, CoxeterMatrix.braidRelation, map_mul, map_inv,
    map_list_prod, List.map_map, Function.comp_def, FreeGroup.lift_apply_of, List.map_const',
    List.prod_replicate, CoxeterSystem.length_alternatingWord, (CoxeterMatrix.A _).symmetric i j,
    mul_inv_cancel]

noncomputable def writheHom (n : ℕ) : BraidGroup n →* Multiplicative ℤ :=
  PresentedGroup.toGroup (exponentSum_relator n)

theorem writheHom_sigma (n : ℕ) (i : Fin (n - 1)) :
    writheHom n (BraidGroup.sigma i) = Multiplicative.ofAdd 1 :=
  PresentedGroup.toGroup.of (exponentSum_relator n)

theorem writheHom_wordProd (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    writheHom n (wordProd n w) = Multiplicative.ofAdd (GeometricBraid.wordWrithe w) := by
  induction w with
  | nil => simp [TuraevBraid.wordProd, GeometricBraid.wordWrithe]
  | cons a w ih =>
    have hw : GeometricBraid.wordWrithe (a :: w) =
        (if a.2 then 1 else -1) + GeometricBraid.wordWrithe w := by
      simp [GeometricBraid.wordWrithe]
    have hp : TuraevBraid.wordProd n (a :: w) =
        (if a.2 then BraidGroup.sigma (n := n) a.1 else (BraidGroup.sigma (n := n) a.1)⁻¹) *
          TuraevBraid.wordProd n w := by
      simp [TuraevBraid.wordProd]
    rw [hp, map_mul, ih, hw, ofAdd_add]
    congr 1
    cases a.2 <;> simp [writheHom_sigma]

theorem writheDescends (n : ℕ) : TuraevBraid.WritheDescendsStatement n :=
  ⟨writheHom n, writheHom_wordProd n⟩

theorem writheDescends_unfolded (n : ℕ) :
    ∃ wr : BraidGroup n →* Multiplicative ℤ, ∀ w : List (Fin (n - 1) × Bool),
      wr (TuraevBraid.wordProd n w) = Multiplicative.ofAdd (GeometricBraid.wordWrithe w) :=
  writheDescends n

end TuraevBraid
