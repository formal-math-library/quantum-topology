import Canon.Lemmas.Topology.Knot.Khovanov.CrossingCancel
import Canon.Topology.Knot.Khovanov.Functor.Coloured
import Canon.Topology.Knot.Khovanov.Functor.Quantum.Sanity

/-!
# Tests for the Reshetikhin–Turaev functor of quantum `sl₂`

With `q = -s²` the loop is `q + q⁻¹`, the cup and the cap satisfy the snake identity, the crossings
are inverse to one another, satisfy the skein relation of the Jones polynomial and absorb kinks,
and a functor is neither zero nor blind to the sign of a crossing.
-/

noncomputable section

namespace QuantumSl2.ColouredSanity

open CategoryTheory MonoidalCategory BraidRep WeightModuleB
open scoped Kronecker

universe u

variable {k : Type u} [Field k] (s : kˣ)

/-- The cup in `V ⊗ V` is the negated invariant vector. -/
theorem stdCup_comp_hom : stdCup s ≫ (stdSq (s ^ 2)).hom = -coev (s ^ 2) :=
  (Category.assoc _ _ _).trans
    ((congrArg _ (Iso.inv_hom_id _)).trans (Category.comp_id _))

/-- The cap on `V ⊗ V` is the invariant form. -/
theorem inv_comp_stdCap : (stdSq (s ^ 2)).inv ≫ stdCap s = ev (s ^ 2) :=
  Iso.inv_hom_id_assoc _ _

/-- The cap followed by the cup, in `V ⊗ V`. -/
theorem stdCap_comp_stdCup :
    stdCap s ≫ stdCup s =
      (stdSq (s ^ 2)).hom ≫ (-(ev (s ^ 2) ≫ coev (s ^ 2))) ≫ (stdSq (s ^ 2)).inv :=
  (Category.assoc _ _ _).trans <| congrArg _ <| (Category.assoc _ _ _).symm.trans <|
    congrArg (· ≫ (stdSq (s ^ 2)).inv) (Preadditive.comp_neg _ _)

/-- The entries of the cup: `v₁ ⊗ v₀ - s² v₀ ⊗ v₁`. -/
theorem stdCup_apply (i j : Fin 2) :
    (stdCup s ≫ (stdSq (s ^ 2)).hom).1 (i, j) () =
      if (i, j) = (0, 1) then -(s : k) ^ 2 else if (i, j) = (1, 0) then 1 else 0 := by
  rw [stdCup_comp_hom]
  show -coevMatrix (s ^ 2) (i, j) () = _
  fin_cases i <;> fin_cases j <;> simp [coevMatrix]

/-- A cap and a cup make a loop, worth `q + q⁻¹` for `q = -s²`, as Jones's unknot. -/
theorem stdCup_comp_stdCap :
    stdCup s ≫ stdCap s = (-(s : k) ^ 2 + (-(s : k) ^ 2)⁻¹) • 𝟙 _ := by
  refine (Category.assoc _ _ _).trans ((congrArg ((-coev (s ^ 2)) ≫ ·) (inv_comp_stdCap s)).trans ?_)
  refine (Preadditive.neg_comp _ _).trans ((congrArg Neg.neg (coev_comp_ev (s ^ 2))).trans ?_)
  refine (neg_smul _ _).symm.trans (congrArg (· • 𝟙 _) ?_)
  simp [inv_neg, add_comm]

/-- The snake: a cup to the right of a strand, then a cap to the left, is the strand. -/
theorem snake :
    (ρ_ (stdModule (s ^ 2))).inv ≫ stdModule (s ^ 2) ◁ (stdCup s ≫ (stdSq (s ^ 2)).hom) ≫
      (α_ _ _ _).inv ≫ ((stdSq (s ^ 2)).inv ≫ stdCap s) ▷ stdModule (s ^ 2) ≫
        (λ_ (stdModule (s ^ 2))).hom = 𝟙 _ := by
  erw [stdCup_comp_hom, inv_comp_stdCap]
  apply hom_ext
  let L : Matrix (Fin 2) (Fin 2) k := (1 : Matrix (Fin 2) (Fin 2) k).submatrix id (Equiv.punitProd (Fin 2)) *
      (evMatrix (s ^ 2) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k)) *
      (1 : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) k).submatrix id
        (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin 2)).symm *
      ((1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ (-coevMatrix (s ^ 2))) *
      (1 : Matrix (Fin 2 × Unit) (Fin 2 × Unit) k).submatrix id
        (Equiv.prodPUnit (Fin 2)).symm
  change L = 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [L, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, evMatrix, coevMatrix,
      Matrix.one_apply]

/-- The braiding of `V` with itself, as a morphism. -/
abbrev braid : stdModule (s ^ 2) ⊗ stdModule (s ^ 2) ⟶ stdModule (s ^ 2) ⊗ stdModule (s ^ 2) :=
  ⟨braidingMatrix _ _, braidingMatrix_mem _ _ isRestricted_stdModule isRestricted_stdModule⟩

/-- The inverse braiding of `V` with itself, as a morphism. -/
abbrev braidInv :
    stdModule (s ^ 2) ⊗ stdModule (s ^ 2) ⟶ stdModule (s ^ 2) ⊗ stdModule (s ^ 2) :=
  ⟨braidingInvMatrix _ _, braidingInvMatrix_mem _ _ isRestricted_stdModule isRestricted_stdModule⟩

/-- The braiding of `V ⊗ V` is `s` less `s⁻¹` times the map through the unit. -/
theorem braid_eq : braid s = (s : k) • 𝟙 _ + (-(s : k)⁻¹) • (ev (s ^ 2) ≫ coev (s ^ 2)) := by
  apply hom_ext
  let M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
    braidingMatrix (stdModule (s ^ 2)) (stdModule (s ^ 2))
  let C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k := coevMatrix (s ^ 2) * evMatrix (s ^ 2)
  show M = (s : k) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k) + (-(s : k)⁻¹) • C
  ext ⟨i, j⟩ ⟨a, b⟩
  refine (braidingMatrix_stdModule_apply s i j a b).trans ?_
  have hs : (s : k) ≠ 0 := s.ne_zero
  simp only [Matrix.add_apply, Matrix.smul_apply, C]
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, coevMatrix, evMatrix, lam] <;> field_simp <;> ring

/-- The inverse braiding of `V ⊗ V` is `s⁻¹` less `s` times the map through the unit. -/
theorem braidInv_eq :
    braidInv s = (s : k)⁻¹ • 𝟙 _ + (-(s : k)) • (ev (s ^ 2) ≫ coev (s ^ 2)) := by
  have hs : (s : k) ≠ 0 := s.ne_zero
  have h1 : braidInv s ≫ braid s = 𝟙 _ := hom_ext (braidingMatrix_mul_braidingInvMatrix _ _)
  have hE : (ev (s ^ 2) ≫ coev (s ^ 2)) ≫ ev (s ^ 2) ≫ coev (s ^ 2) =
      ((s : k) ^ 2 + ((s : k) ^ 2)⁻¹) • (ev (s ^ 2) ≫ coev (s ^ 2)) := by
    rw [Category.assoc, ← Category.assoc (coev (s ^ 2)), coev_comp_ev, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp]
    simp
  have h2 : braid s ≫ ((s : k)⁻¹ • 𝟙 _ + (-(s : k)) • (ev (s ^ 2) ≫ coev (s ^ 2))) = 𝟙 _ := by
    rw [braid_eq]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id, hE, smul_smul]
    match_scalars <;> field_simp
    ring
  calc braidInv s = braidInv s ≫ braid s ≫ _ := by rw [h2, Category.comp_id]
    _ = _ := by rw [← Category.assoc, h1, Category.id_comp]

omit s in
/-- Conjugating a combination of the identity and a map. -/
theorem conj_combination {C : Type*} [Category C] [Preadditive C] [Linear k C] {A B : C}
    (e : A ≅ B) (a b c : k) (g : B ⟶ B) :
    e.hom ≫ (c • (a • 𝟙 B + b • g)) ≫ e.inv =
      (c * a) • 𝟙 A - (c * b) • (e.hom ≫ (-g) ≫ e.inv) := by
  simp [smul_smul]

/-- The positive crossing is `q` less `q²` times cap-cup, for `q = -s²`. -/
theorem stdCrossingPos_eq :
    stdCrossingPos s = (-(s : k) ^ 2) • 𝟙 _ - (-(s : k) ^ 2) ^ 2 • (stdCap s ≫ stdCup s) := by
  have hs : (s : k) ≠ 0 := s.ne_zero
  refine (congrArg (fun f => (stdSq (s ^ 2)).hom ≫ ((-(s : k) ^ 3) • f) ≫ (stdSq (s ^ 2)).inv)
    (braidInv_eq s)).trans ((conj_combination _ _ _ _ _).trans ?_)
  rw [stdCap_comp_stdCup]
  congr 2 <;> field_simp

/-- The negative crossing is `q⁻¹` less `q⁻²` times cap-cup, for `q = -s²`. -/
theorem stdCrossingNeg_eq :
    stdCrossingNeg s =
      (-(s : k) ^ 2)⁻¹ • 𝟙 _ - ((-(s : k) ^ 2) ^ 2)⁻¹ • (stdCap s ≫ stdCup s) := by
  have hs : (s : k) ≠ 0 := s.ne_zero
  refine (congrArg (fun f => (stdSq (s ^ 2)).hom ≫ ((-((s⁻¹ : kˣ) : k) ^ 3) • f) ≫
    (stdSq (s ^ 2)).inv) (braid_eq s)).trans ((conj_combination _ _ _ _ _).trans ?_)
  rw [stdCap_comp_stdCup, Units.val_inv_eq_inv_val]
  congr 2 <;> field_simp

/-- The two crossings are inverse to one another, as the second Reidemeister move asks. -/
theorem stdCrossing_inverse :
    stdCrossingPos s ≫ stdCrossingNeg s = 𝟙 _ ∧ stdCrossingNeg s ≫ stdCrossingPos s = 𝟙 _ := by
  have hs : (s : k) ≠ 0 := s.ne_zero
  have hU : (stdCap s ≫ stdCup s) ≫ stdCap s ≫ stdCup s =
      (-(s : k) ^ 2 + (-(s : k) ^ 2)⁻¹) • (stdCap s ≫ stdCup s) := by
    rw [Category.assoc, ← Category.assoc (stdCup s), stdCup_comp_stdCap, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp]
  constructor <;>
  · rw [stdCrossingPos_eq, stdCrossingNeg_eq]
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id, hU, smul_smul]
    match_scalars <;> field_simp <;> ring

/-- The skein relation of the Jones polynomial: `q⁻² J₊ - q² J₋ = (q⁻¹ - q) J₀` for `q = -s²`. -/
theorem skein :
    ((-(s : k) ^ 2) ^ 2)⁻¹ • stdCrossingPos s - (-(s : k) ^ 2) ^ 2 • stdCrossingNeg s =
      ((-(s : k) ^ 2)⁻¹ - -(s : k) ^ 2) • 𝟙 _ := by
  have hs : (s : k) ≠ 0 := s.ne_zero
  rw [stdCrossingPos_eq, stdCrossingNeg_eq]
  match_scalars <;> field_simp <;> ring

/-- The positive crossing in `V ⊗ V`. -/
theorem inv_comp_stdCrossingPos :
    (stdSq (s ^ 2)).inv ≫ stdCrossingPos s ≫ (stdSq (s ^ 2)).hom =
      (-(s : k) ^ 2) • 𝟙 _ + (-(s : k) ^ 2) ^ 2 • (ev (s ^ 2) ≫ coev (s ^ 2)) := by
  rw [stdCrossingPos_eq, stdCap_comp_stdCup]
  simp

/-- A positive kink disappears: the crossing with its right strand closed up is the strand. -/
theorem kink :
    (ρ_ (stdModule (s ^ 2))).inv ≫ stdModule (s ^ 2) ◁ (stdCup s ≫ (stdSq (s ^ 2)).hom) ≫
      (α_ _ _ _).inv ≫
        ((stdSq (s ^ 2)).inv ≫ stdCrossingPos s ≫ (stdSq (s ^ 2)).hom) ▷ stdModule (s ^ 2) ≫
      (α_ _ _ _).hom ≫ stdModule (s ^ 2) ◁ ((stdSq (s ^ 2)).inv ≫ stdCap s) ≫
        (ρ_ (stdModule (s ^ 2))).hom = 𝟙 _ := by
  have hs : (s : k) ≠ 0 := s.ne_zero
  erw [stdCup_comp_hom, inv_comp_stdCap, inv_comp_stdCrossingPos]
  apply hom_ext
  let X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
    (-(s : k) ^ 2) • 1 + (-(s : k) ^ 2) ^ 2 • (coevMatrix (s ^ 2) * evMatrix (s ^ 2))
  have hX : ∀ i j a b, X (i, j) (a, b) =
      (-(s : k) ^ 2) * (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k) (i, j) (a, b) +
        (-(s : k) ^ 2) ^ 2 * (coevMatrix (s ^ 2) (i, j) () * evMatrix (s ^ 2) () (a, b)) := by
    intro i j a b
    simp [X, Matrix.mul_apply]
  let L : Matrix (Fin 2) (Fin 2) k := (1 : Matrix (Fin 2) (Fin 2) k).submatrix id (Equiv.prodPUnit (Fin 2)) *
      ((1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ evMatrix (s ^ 2)) *
      (1 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) k).submatrix id
        (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin 2)) *
      (X ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k)) *
      (1 : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) k).submatrix id
        (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin 2)).symm *
      ((1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ (-coevMatrix (s ^ 2))) *
      (1 : Matrix (Fin 2 × Unit) (Fin 2 × Unit) k).submatrix id
        (Equiv.prodPUnit (Fin 2)).symm
  change L = 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [L, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hX, evMatrix, coevMatrix,
      Matrix.one_apply] <;>
    field_simp <;> ring

/-- The stack of the two crossings is isotopic to two vertical strands, and a functor sends both
pictures to the identity. -/
theorem map_crossing_cancel (J : ReshetikhinTuraevFunctor s) :
    J.map (.mk ⟨rfl, rfl⟩ Khovanov.Tangle.crossingPos) ≫
      J.map (.mk ⟨rfl, rfl⟩ Khovanov.Tangle.crossingNeg) = 𝟙 _ := by
  obtain ⟨X, hX, h, v, hst, hv, heq⟩ := Khovanov.Tangle.exists_crossing_cancel
  have := J.map_comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hX _ _ h hst
  exact this.symm.trans ((congrArg J.map heq).trans (J.map_id hX v hv))

/-- The empty tangle goes to the identity. -/
theorem map_empty (J : ReshetikhinTuraevFunctor s) :
    J.map (.mk (k := 0) (l := 0) ⟨rfl, rfl⟩ Khovanov.Tangle.empty) = 𝟙 _ :=
  J.map_id _ _ Khovanov.Tangle.image_empty

/-- Whatever is a cap stacked on a cup, such as an unknot, goes to `q + q⁻¹`. -/
theorem map_loop (J : ReshetikhinTuraevFunctor s) {Z : TangleSkeleton}
    (hZ : Z.bottom = 0 ∧ Z.top = 0) (h : Tangle Z)
    (hh : Khovanov.Tangle.cap.IsStack Khovanov.Tangle.cup h) :
    J.map (.mk hZ h) = (-(s : k) ^ 2 + (-(s : k) ^ 2)⁻¹) • 𝟙 _ := by
  refine (J.map_comp (X := Khovanov.Tangle.cupSkeleton) (Y := Khovanov.Tangle.capSkeleton)
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hZ _ _ h hh).trans ?_
  erw [J.map_cup _ _ rfl, J.map_cap _ _ rfl]
  exact stdCup_comp_stdCap s

/-- The value of an unlink of loops side by side is the product of the values. -/
theorem map_juxt_scalar (J : ReshetikhinTuraevFunctor s) {X Y Z : TangleSkeleton}
    (hX : X.bottom = 0 ∧ X.top = 0) (hY : Y.bottom = 0 ∧ Y.top = 0)
    (hZ : Z.bottom = 0 ∧ Z.top = 0) (f : Tangle X) (g : Tangle Y) (h : Tangle Z)
    (hh : Khovanov.Tangle.IsJuxt f g h) {x y : k} (hx : J.map (.mk hX f) = x • 𝟙 _)
    (hy : J.map (.mk hY g) = y • 𝟙 _) : J.map (.mk hZ h) = (x * y) • 𝟙 _ := by
  rw [J.map_juxt hX hY (show Z.bottom = 0 + 0 ∧ Z.top = 0 + 0 from hZ) f g h hh, hx, hy]
  simp [MonoidalCategory.tensorHom_def, smul_smul, mul_comm]

/-- The cup is not zero, so a functor is not zero. -/
theorem map_cup_ne_zero (J : ReshetikhinTuraevFunctor s) :
    J.map (.mk (k := 0) (l := 2) ⟨rfl, rfl⟩ Khovanov.Tangle.cup) ≠ 0 := by
  rw [J.map_cup _ _ rfl]
  intro h
  have := stdCup_apply s 1 0
  rw [h, Limits.zero_comp] at this
  exact zero_ne_one this

/-- Unless `q² = 1`, a functor tells the positive crossing from the negative one. -/
theorem map_crossing_ne (J : ReshetikhinTuraevFunctor s) (hq : (s : k) ^ 4 ≠ 1) :
    J.map (.mk ⟨rfl, rfl⟩ Khovanov.Tangle.crossingPos) ≠
      J.map (.mk ⟨rfl, rfl⟩ Khovanov.Tangle.crossingNeg) := by
  rw [J.map_crossingPos, J.map_crossingNeg]
  intro h
  have hs : (s : k) ≠ 0 := s.ne_zero
  have hn : (stdSq (s ^ 2)).inv ≫ stdCrossingNeg s ≫ (stdSq (s ^ 2)).hom =
      (-(s : k) ^ 2)⁻¹ • 𝟙 _ + ((-(s : k) ^ 2) ^ 2)⁻¹ • (ev (s ^ 2) ≫ coev (s ^ 2)) := by
    rw [stdCrossingNeg_eq, stdCap_comp_stdCup]
    simp
  have e := inv_comp_stdCrossingPos s
  rw [h, hn] at e
  have e' : ((-(s : k) ^ 2)⁻¹ • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k) +
      ((-(s : k) ^ 2) ^ 2)⁻¹ • (coevMatrix (s ^ 2) * evMatrix (s ^ 2))) =
      (-(s : k) ^ 2) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k) +
      (-(s : k) ^ 2) ^ 2 • (coevMatrix (s ^ 2) * evMatrix (s ^ 2)) := congrArg Subtype.val e
  have e'' := congrFun (congrFun e' (0, 0)) (0, 0)
  simp [Matrix.mul_apply, coevMatrix, evMatrix] at e''
  field_simp at e''
  exact hq e''.symm

end QuantumSl2.ColouredSanity

end
