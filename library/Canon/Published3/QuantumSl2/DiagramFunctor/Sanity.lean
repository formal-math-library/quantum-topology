/-
Tests for the Temperley–Lieb functor of quantum `sl₂`.
-/
import Canon.Lemmas.Links3.QuantumSl2.ClaspImage
import Canon.Lemmas.Links3.QuantumSl2.DiagramTensor
import Canon.Published3.QuantumSl2.DiagramFunctor
import Canon.Published3.TemperleyLieb.TensorFunctor

/-!
# Tests for the Temperley–Lieb functor

The functor takes a cap and a cup to the invariant form and the invariant tensor, the bracket of a
crossing to the braiding, diagrams side by side to tensor products, and a Jones–Wenzl idempotent to
the projection onto the highest summand. Up to numbers its maps are those of the functor in which
the fundamental module and its dual alternate.
-/

namespace Published3.QuantumSl2.DiagramFunctorSanity

open CategoryTheory TemperleyLiebB TemperleyLieb
open CategoryTheory.MonoidalCategory hiding tensorHom tensorHom_comp_tensorHom
open CategoryTheory.Semisimple (tensorPowAddIso)
open _root_.QuantumSl2 (TiltingCat)

universe u

variable {k : Type u} [Field k] {q : kˣ}

/-- A cap, as a morphism of the Temperley–Lieb category. -/
noncomputable def cap (k : Type u) [Field k] (δ : k) : TLCat.obj k δ 2 ⟶ TLCat.obj k δ 0 :=
  (Finsupp.single (Diagram.capAt 0 le_rfl) 1 : Diagram 2 0 →₀ k)

/-- A cup, as a morphism of the Temperley–Lieb category. -/
noncomputable def cup (k : Type u) [Field k] (δ : k) : TLCat.obj k δ 0 ⟶ TLCat.obj k δ 2 :=
  (Finsupp.single (Diagram.cupAt 0 le_rfl) 1 : Diagram 0 2 →₀ k)

/-- The functor takes a cap to the invariant form of the fundamental module. -/
theorem map_cap : TiltingCat.fundamental q ◁ (ρ_ _).inv ≫ (diagramFunctor q).map (cap k _) =
    TiltingCat.cap q := by
  refine (congrArg (TiltingCat.fundamental q ◁ (ρ_ _).inv ≫ ·) (hom_capAt_zero 0)).trans ?_
  change TiltingCat.fundamental q ◁ (ρ_ _).inv ≫ (α_ _ _ (𝟙_ (TiltingCat q))).inv ≫
    TiltingCat.cap q ▷ _ ≫ (λ_ _).hom = _
  rw [← rightUnitor_tensor_inv_assoc, ← rightUnitor_inv_naturality_assoc, unitors_equal,
    Iso.inv_hom_id, Category.comp_id]

/-- The functor takes a cup to the invariant tensor of the fundamental module. -/
theorem map_cup : (diagramFunctor q).map (cup k _) ≫ TiltingCat.fundamental q ◁ (ρ_ _).hom =
    TiltingCat.cup q := by
  refine (congrArg (· ≫ TiltingCat.fundamental q ◁ (ρ_ _).hom) (hom_cupAt_zero 0)).trans ?_
  change ((λ_ _).inv ≫ TiltingCat.cup q ▷ _ ≫ (α_ _ _ (𝟙_ (TiltingCat q))).hom) ≫
    TiltingCat.fundamental q ◁ (ρ_ _).hom = _
  rw [Category.assoc, Category.assoc, ← rightUnitor_tensor_hom, rightUnitor_naturality,
    ← unitors_equal, Iso.inv_hom_id_assoc]

/-- The functor is linear on morphisms. -/
theorem linear : (diagramFunctor q).Linear k :=
  ⟨fun f r => map_smul (diagramHom q) r f⟩

/-- The functor is additive on morphisms. -/
theorem additive : (diagramFunctor q).Additive :=
  ⟨fun {_ _ f g} => map_add (diagramHom q) f g⟩

/-- The Kauffman bracket of a crossing, `s` times the identity plus `s⁻¹` times a cap followed by a
cup, goes to the braiding of the fundamental module for `q = s ^ 2`. -/
theorem map_crossing (s : kˣ) :
    TiltingCat.fundamental (s ^ 2) ◁ (ρ_ _).inv ≫
      (diagramFunctor (s ^ 2)).map ((s : k) • 𝟙 _ + (s : k)⁻¹ • (cap k _ ≫ cup k _)) ≫
        TiltingCat.fundamental (s ^ 2) ◁ (ρ_ _).hom =
      (β_ (TiltingCat.fundamental (s ^ 2)) (TiltingCat.fundamental (s ^ 2))).hom := by
  have := linear (q := s ^ 2)
  have := additive (q := s ^ 2)
  have key : ∀ {A B D : TiltingCat (s ^ 2)} (e : A ≅ B) (c : B ⟶ D) (d : D ⟶ B),
      e.hom ≫ ((s : k) • 𝟙 B + (s : k)⁻¹ • (c ≫ d)) ≫ e.inv =
        (s : k) • 𝟙 A + (s : k)⁻¹ • ((e.hom ≫ c) ≫ d ≫ e.inv) := fun e c d => by
    simp
  rw [TiltingCat.braiding_fundamental, ← map_cap, ← map_cup, Functor.map_add, Functor.map_smul,
    Functor.map_smul, Functor.map_comp, CategoryTheory.Functor.map_id]
  exact key (whiskerLeftIso (TiltingCat.fundamental (s ^ 2)) (ρ_ _).symm) _ _

/-- The functor takes diagrams side by side to the tensor product of their morphisms. -/
theorem map_tensorHom {m n m' n' : ℕ} (f : TLCat.obj k _ m ⟶ TLCat.obj k _ n)
    (g : TLCat.obj k _ m' ⟶ TLCat.obj k _ n') :
    (diagramFunctor q).map (tensorHom f g) ≫
        (tensorPowAddIso (TiltingCat.fundamental q) n n').hom =
      (tensorPowAddIso (TiltingCat.fundamental q) m m').hom ≫
        ((diagramFunctor q).map f ⊗ₘ (diagramFunctor q).map g) :=
  diagramHom_tensorLin f g

/-- The functor takes the Jones–Wenzl idempotent on `n` strands to the projection of `V^{⊗n}` onto
its highest summand. -/
theorem map_jonesWenzl {n : ℕ} (h : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt q (j : ℤ) ≠ 0) :
    (diagramFunctor q).map (jonesWenzl k _ n : TLCat.obj k _ n ⟶ TLCat.obj k _ n) =
      (weylSummand q n h).r ≫ (weylSummand q n h).i :=
  diagramHom_jonesWenzl

/-- The morphism of a combination of diagrams in the basis of the words. -/
theorem toLin'_diagramHom {m n : ℕ} (f : Diagram m n →₀ k) :
    Matrix.toLin' ((diagramHom q f).hom.1.1.submatrix (letters q n).symm (letters q m).symm) =
      tensorMap (fundamentalForm q) f := by
  induction f using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, map_zero]
    exact map_zero Matrix.toLin'
  | add f g hf hg =>
    rw [map_add, map_add, ← hf, ← hg]
    exact map_add Matrix.toLin' _ _
  | single d r =>
    rw [diagramHom_single, tensorMap_single]
    refine Eq.trans (congrArg Matrix.toLin' ?_)
      (map_smul Matrix.toLin' r (tensorMatrix (fundamentalForm q) d))
    ext t s
    change r * tensorMatrix (fundamentalForm q) d _ _ = r * _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Multiplying the form by a square multiplies the matrix of a diagram by a number that depends on
the numbers of its points only. -/
theorem tensorMatrix_of_eq_sq_mul {E E' : GL (Fin 2) k} (r : kˣ)
    (h : ∀ x y, E' x y = (r : k) ^ 2 * E x y)
    (h' : ∀ x y, E'⁻¹ x y = ((r⁻¹ : kˣ) : k) ^ 2 * E⁻¹ x y) {m n : ℕ} (d : Diagram m n) :
    tensorMatrix E' d = ((r ^ m * r⁻¹ ^ n : kˣ) : k) • tensorMatrix E d := by
  induction d using diagram_induction with
  | id n => simp [tensorMatrix_id]
  | cap j n p hj b hb =>
    have hcap : tensorMatrix E' (Diagram.capAt j hj) =
        ((r ^ 2 : kˣ) : k) • tensorMatrix E (Diagram.capAt j hj) := by
      ext t s
      rw [Matrix.smul_apply, tensorMatrix_capAt, tensorMatrix_capAt, h]
      simp
    rw [tensorMatrix_capAt_comp, tensorMatrix_capAt_comp, hb, hcap, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← Units.val_mul, mul_right_comm, ← pow_add]
  | cup j m n hj a ha =>
    have hcup : tensorMatrix E' (Diagram.cupAt j hj) =
        ((r⁻¹ ^ 2 : kˣ) : k) • tensorMatrix E (Diagram.cupAt j hj) := by
      ext t s
      rw [Matrix.smul_apply, tensorMatrix_cupAt, tensorMatrix_cupAt, h']
      simp
    rw [tensorMatrix_comp_cupAt, tensorMatrix_comp_cupAt, ha, hcup, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← Units.val_mul, mul_left_comm, ← pow_add, add_comm 2]

/-- In the basis of the words, and up to a number for each pair of objects, the maps are those of the
functor in which the fundamental module and its dual alternate, at `-q`. -/
theorem submatrix_diagramHom_neg (r : kˣ) {m n : ℕ} (f : Diagram m n →₀ k) :
    (TemperleyLieb.diagramHom (-r ^ 2) f).1.submatrix (words (-r ^ 2) 1 n).symm
        (words (-r ^ 2) 1 m).symm =
      ((r ^ m * r⁻¹ ^ n : kˣ) : k) • (QuantumSl2.diagramHom (r ^ 2) f).hom.1.1.submatrix
        (letters (r ^ 2) n).symm (letters (r ^ 2) m).symm := by
  have h : tensorMap (quantumForm (-r ^ 2)) f =
      ((r ^ m * r⁻¹ ^ n : kˣ) : k) • tensorMap (fundamentalForm (r ^ 2)) f := by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg, smul_add]
    | single d c =>
      rw [tensorMap_single, tensorMap_single, tensorMatrix_of_eq_sq_mul r _ _ d, map_smul,
        smul_comm]
      · intro x y
        fin_cases x <;> fin_cases y <;> simp [quantumForm, fundamentalForm]
      · intro x y
        fin_cases x <;> fin_cases y <;> simp [quantumForm, fundamentalForm]
  rw [← toLin'_diagramHom] at h
  have h' := congrArg LinearMap.toMatrix' h
  rw [map_smul, LinearMap.toMatrix'_toLin'] at h'
  refine Eq.trans (Matrix.ext fun t s => ?_) h'
  change LinearMap.toMatrix' (tensorMap (quantumForm (-r ^ 2)) f)
    (words (-r ^ 2) 1 n ((words (-r ^ 2) 1 n).symm t))
      (words (-r ^ 2) 1 m ((words (-r ^ 2) 1 m).symm s)) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end Published3.QuantumSl2.DiagramFunctorSanity
