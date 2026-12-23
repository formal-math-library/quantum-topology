/-
Tests for the trivalent vertices of modules of quantum `sl₂`.
-/
import Canon.Lemmas.Links3.QuantumSl2.WeylVertex
import Canon.Published3.QuantumSl2.WeylVertex
import Canon.Published3.TemperleyLieb.TrivalentVertex.Sanity

/-!
# Tests for the trivalent vertices

A vertex with a leg of the colour `1` followed by the reflected vertex is the multiplication by a
quotient of quantum integers, and vertices with different legs at the bottom compose to zero. The
vertices with two legs of the colour `1` are computed in coordinates.
-/

namespace Published3.QuantumSl2.WeylVertexSanity

open CategoryTheory MonoidalCategory TemperleyLiebB Recoupling Recoupling.TrivalentVertexSanity
open CategoryTheory.Semisimple (tensorPowAddIso)
open _root_.QuantumSl2

open scoped Kronecker
open QuantumGroup (qInt)

universe u

variable {k : Type u} [Field k] {q : kˣ} {a b c : ℕ}
  {ha : ∀ j : ℕ, 1 ≤ j → j ≤ a → qInt q (j : ℤ) ≠ 0}
  {hb : ∀ j : ℕ, 1 ≤ j → j ≤ b → qInt q (j : ℤ) ≠ 0}
  {hc : ∀ j : ℕ, 1 ≤ j → j ≤ c → qInt q (j : ℤ) ≠ 0}

/-- **The value of a bubble.** The vertex of the colours `t + 1`, `1` and `t`, followed by the
reflected vertex, is the multiplication by `-[t + 2] / [t + 1]`. -/
theorem bubble {t : ℕ} (h1 : ∀ j : ℕ, 1 ≤ j → j ≤ 1 → qInt q (j : ℤ) ≠ 0)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ t → qInt q (j : ℤ) ≠ 0)
    (h' : ∀ j : ℕ, 1 ≤ j → j ≤ t + 1 → qInt q (j : ℤ) ≠ 0)
    (h2 : ∀ j : ℕ, 1 ≤ j → j ≤ t + 2 → qInt q (j : ℤ) ≠ 0) :
    weylVertex q h' h1 h ≫ weylCovertex q h' h1 h =
      -(qInt q ((t : ℤ) + 2) / qInt q ((t : ℤ) + 1)) • 𝟙 (tiltingWeyl q t h) := by
  refine (weylVertex_comp_weylCovertex.trans (congrArg (fun x : TLCat.obj k _ t ⟶ TLCat.obj k _ t =>
    (weylSummand q t h).i ≫ (diagramFunctor q).map x ≫ (weylSummand q t h).r)
      (vertex_comp_covertex_succ_one k _ t (isUnit_eval_S h2)))).trans ?_
  refine (congrArg (_ ≫ ·) (diagramHom_comp_r _)).trans ?_
  rw [Linear.comp_smul, Retract.retract]
  congr 1
  refine (congrArg (_ * ·) (eps_jonesWenzl (-(q : k) - (q : k)⁻¹) t)).trans ?_
  have h3 := eval_S_loopValue q (t + 1)
  push_cast at h3
  have h4 : (-1 : k) ^ t * ((-1) ^ t)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero t (neg_ne_zero.2 one_ne_zero))
  rw [mul_one, eval_S_loopValue, h3, Ring.inverse_eq_inv', add_assoc, one_add_one_eq_two, mul_inv,
    div_eq_mul_inv, pow_succ]
  linear_combination -(qInt q ((t : ℤ) + 2) * (qInt q ((t : ℤ) + 1))⁻¹) * h4

/-- **Schur's lemma.** For different colours `c` and `c'` the vertex with the legs `a`, `b`, `c`
followed by the reflected vertex with the legs `a`, `b`, `c'` is zero. -/
theorem schur {c' : ℕ} (hcc : c ≠ c') (hc' : ∀ j : ℕ, 1 ≤ j → j ≤ c' → qInt q (j : ℤ) ≠ 0) :
    weylVertex q ha hb hc ≫ weylCovertex q ha hb hc' = 0 := by
  refine (weylVertex_comp_weylCovertex.trans (congrArg
    (fun x : TLCat.obj k _ c ⟶ TLCat.obj k _ c' =>
      (weylSummand q c hc).i ≫ (diagramFunctor q).map x ≫ (weylSummand q c' hc').r)
      (vertex_comp_covertex_of_ne k _ a b hcc fun j hj => ?_))).trans ?_
  · rcases lt_max_iff.1 hj with hj | hj
    · exact isUnit_eval_S hc j hj
    · exact isUnit_eval_S hc' j hj
  · refine (congrArg (fun x => (weylSummand q c hc).i ≫ x ≫ (weylSummand q c' hc').r)
      (map_zero (diagramHom q))).trans ?_
    rw [Limits.zero_comp, Limits.comp_zero]

/-- A vertex in terms of a given combination of diagrams. -/
theorem weylVertex_eq {x : Diagram c (a + b) →₀ k}
    (hx : vertex k (-(q : k) - (q : k)⁻¹) a b c = x) :
    weylVertex q ha hb hc = (weylSummand q c hc).i ≫ diagramHom q x ≫
      (tensorPowAddIso (TiltingCat.fundamental q) a b).hom ≫
        ((weylSummand q a ha).r ⊗ₘ (weylSummand q b hb).r) := by
  subst hx
  rfl

/-- A vertex whose triple is not admissible is zero: there is no morphism `V_1 → V_1 ⊗ V_1`. -/
theorem weylVertex_one_one_one (h : ∀ j : ℕ, 1 ≤ j → j ≤ 1 → qInt q (j : ℤ) ≠ 0) :
    weylVertex q h h h = 0 := by
  rw [weylVertex_eq (x := 0) (vertex_one_one_one k _), map_zero, Limits.zero_comp, Limits.comp_zero]

/-- The inclusion of `V_1` into `V ⊗ 𝟙` in coordinates. -/
theorem weylSummand_one_i (h : ∀ j : ℕ, 1 ≤ j → j ≤ 1 → qInt q (j : ℤ) ≠ 0) (x : Fin 2)
    (y : Fin 2) : (weylSummand q 1 h).i.hom.1.1 (x, ()) y = (1 : Matrix (Fin 2) (Fin 2) k) x y := by
  let M : Matrix Unit (Fin 1) k := (weylSummand q 0 fun j h1 hj => h j h1 (by omega)).i.hom.1.1
  have hM : M () 0 = 1 := Matrix.one_apply_eq (α := k) ()
  change ((1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ M * highestI q 0) (x, ()) y = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  fin_cases x <;> fin_cases y <;>
    simp [hM, highestI, leftStack, highestI0, highestI1, shiftMat_apply, Matrix.one_apply]

/-- The coordinates of a morphism to `V_1 ⊗ V_1` in terms of those of the morphism to `V ⊗ V`. -/
theorem apply_of_comp_i (h : ∀ j : ℕ, 1 ≤ j → j ≤ 1 → qInt q (j : ℤ) ≠ 0) {X : TiltingCat q}
    {f : X ⟶ tiltingWeyl q 1 h ⊗ tiltingWeyl q 1 h}
    {g : X ⟶ BraidRep.tensorPow (TiltingCat.fundamental q) (1 + 1)}
    (hfg : f ≫ ((weylSummand q 1 h).i ⊗ₘ (weylSummand q 1 h).i) =
      g ≫ (tensorPowAddIso (TiltingCat.fundamental q) 1 1).hom) (x y : Fin 2) (z : X.obj.obj.ι) :
    f.hom.1.1 (x, y) z = g.hom.1.1 (x, y, ()) z := by
  let W : Matrix (Fin 2 × Fin 2) X.obj.obj.ι k := f.hom.1.1
  let I : Matrix (Fin 2 × Unit) (Fin 2) k := (weylSummand q 1 h).i.hom.1.1
  have hI : ∀ s t, I (s, ()) t = (1 : Matrix (Fin 2) (Fin 2) k) s t := weylSummand_one_i h
  have h1 : (I ⊗ₖ I * W) ((x, ()), (y, ())) z = W (x, y) z := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [Matrix.kroneckerMap_apply, hI, Matrix.one_apply]
  have h2 : letters q 2 (x, y, ()) = Fin.append (letters q 1 (x, ())) (letters q 1 (y, ())) := by
    funext i
    fin_cases i <;> rfl
  have h3 := congrArg (fun f => f.hom.1.1 ((x, ()), (y, ())) z) hfg
  exact h1.symm.trans (h3.trans (comp_tensorPowAddIso_apply g h2 z))

/-- A vertex as a map to the tensor power, in terms of a given combination of diagrams. -/
theorem weylVertex_comp_i_eq {x : Diagram c (a + b) →₀ k}
    (hx : vertex k (-(q : k) - (q : k)⁻¹) a b c = x) :
    weylVertex q ha hb hc ≫ ((weylSummand q a ha).i ⊗ₘ (weylSummand q b hb).i) =
      ((weylSummand q c hc).i ≫ diagramHom q x) ≫
        (tensorPowAddIso (TiltingCat.fundamental q) a b).hom := by
  subst hx
  exact weylVertex_comp_i.trans (Category.assoc _ _ _).symm

/-- The vertex of the colours `1`, `1` and `2` is the inclusion of the highest summand. It takes the
highest weight vector `v₀` to `v₀ ⊗ v₀`. -/
theorem weylVertex_one_one_two (h : ∀ j : ℕ, 1 ≤ j → j ≤ 1 → qInt q (j : ℤ) ≠ 0)
    (h2 : ∀ j : ℕ, 1 ≤ j → j ≤ 2 → qInt q (j : ℤ) ≠ 0) :
    (weylVertex q h h h2).hom.1.1 ((0 : Fin 2), (0 : Fin 2)) (0 : Fin 3) = 1 := by
  have h1 := weylVertex_comp_i_eq (ha := h) (hb := h) (hc := h2) (vertex_one_one_two k _)
  refine (apply_of_comp_i h h1 0 0 (0 : Fin 3)).trans ?_
  refine (congrArg (fun f => f.hom.1.1 ((0 : Fin 2), (0 : Fin 2), ()) (0 : Fin 3))
    ((congrArg ((weylSummand q 2 h2).i ≫ ·) diagramHom_jonesWenzl).trans
      ((weylSummand q 2 h2).retract_assoc _))).trans ?_
  let M : Matrix (Fin 2 × Unit) (Fin 2) k := (weylSummand q 1 h).i.hom.1.1
  have hM : ∀ s t, M (s, ()) t = (1 : Matrix (Fin 2) (Fin 2) k) s t := weylSummand_one_i h
  change ((1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ M * highestI q 1) (0, 0, ()) 0 = 1
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [hM, highestI, leftStack, highestI0, shiftMat_apply, Matrix.one_apply]

/-- The vertex of the colours `1`, `1` and `0` is a cup. -/
theorem vertex_one_one_zero (δ : k) :
    vertex k δ 1 1 0 = (Finsupp.single (Diagram.cupAt 0 le_rfl) 1 : Diagram 0 2 →₀ k) := by
  have h : triad 1 0 0 (rfl : 1 + 0 = 1) (rfl : 1 + 0 = 1) (rfl : 0 + 0 = 0) =
      Diagram.cupAt 0 le_rfl := Subtype.ext (by decide)
  have key : compose δ (Finsupp.single (Diagram.id 0) 1) (compose δ (Finsupp.single
      (triad 1 0 0 (rfl : 1 + 0 = 1) (rfl : 1 + 0 = 1) (rfl : 0 + 0 = 0)) (1 : k))
      (tensorLin (Finsupp.single (Diagram.id 1) 1) (Finsupp.single (Diagram.id 1) 1))) =
        Finsupp.single (Diagram.cupAt 0 le_rfl) 1 := by
    rw [h, tensorLin_id_id, compose_id_left, compose_id_right]
  exact (vertex_eq k δ 1 0 0 rfl rfl rfl).trans key

/-- The coordinates of a morphism from `V_0`. -/
theorem comp_apply_zero (h0 : ∀ j : ℕ, 1 ≤ j → j ≤ 0 → qInt q (j : ℤ) ≠ 0) {Y : TiltingCat q}
    (f : BraidRep.tensorPow (TiltingCat.fundamental q) 0 ⟶ Y) (y : Y.obj.obj.ι) :
    ((weylSummand q 0 h0).i ≫ f).hom.1.1 y (0 : Fin 1) = f.hom.1.1 y () := by
  let M : Matrix Unit (Fin 1) k := (weylSummand q 0 h0).i.hom.1.1
  let F : Matrix Y.obj.obj.ι Unit k := f.hom.1.1
  have hM : M () 0 = 1 := Matrix.one_apply_eq (α := k) ()
  change (F * M) y 0 = F y ()
  rw [Matrix.mul_apply, Fintype.sum_unique]
  exact (congrArg (_ * ·) hM).trans (mul_one _)

/-- The vertex of the colours `1`, `1` and `0` is the cup `q v₀ ⊗ v₁ - v₁ ⊗ v₀`. -/
theorem weylVertex_one_one_zero (h : ∀ j : ℕ, 1 ≤ j → j ≤ 1 → qInt q (j : ℤ) ≠ 0)
    (h0 : ∀ j : ℕ, 1 ≤ j → j ≤ 0 → qInt q (j : ℤ) ≠ 0) (x y : Fin 2) :
    (weylVertex q h h h0).hom.1.1 (x, y) (0 : Fin 1) = !![0, (q : k); -1, 0] x y := by
  have h1 := weylVertex_comp_i_eq (ha := h) (hb := h) (hc := h0) (vertex_one_one_zero _)
  rw [hom_cupAt_zero] at h1
  have h2 := cupFirst_apply q (BraidRep.tensorPow (TiltingCat.fundamental q) 0) x y () ()
  have h3 := comp_apply_zero h0 (cupFirst q (BraidRep.tensorPow (TiltingCat.fundamental q) 0))
    (x, y, ())
  have h4 : (1 : Matrix Unit Unit k) () () = 1 := Matrix.one_apply_eq ()
  exact (apply_of_comp_i h h1 x y (0 : Fin 1)).trans (h3.trans (h2.trans
    ((congrArg (!![0, (q : k); -1, 0] x y * ·) h4).trans (mul_one _))))

/-- The coordinates of a morphism from `V_1 ⊗ V_1` in terms of those of the morphism from
`V ⊗ V`. -/
theorem comp_apply_one (h : ∀ j : ℕ, 1 ≤ j → j ≤ 1 → qInt q (j : ℤ) ≠ 0) {X : TiltingCat q}
    (g : BraidRep.tensorPow (TiltingCat.fundamental q) (1 + 1) ⟶ X) (z : X.obj.obj.ι)
    (x y : Fin 2) : (((weylSummand q 1 h).i ⊗ₘ (weylSummand q 1 h).i) ≫
      (tensorPowAddIso (TiltingCat.fundamental q) 1 1).inv ≫ g).hom.1.1 z (x, y) =
        g.hom.1.1 z (x, y, ()) := by
  let J := ((weylSummand q 1 h).i ⊗ₘ (weylSummand q 1 h).i) ≫
    (tensorPowAddIso (TiltingCat.fundamental q) 1 1).inv
  let M : Matrix (Fin 2 × Fin 2 × Unit) (Fin 2 × Fin 2) k := J.hom.1.1
  let G : Matrix X.obj.obj.ι (Fin 2 × Fin 2 × Unit) k := g.hom.1.1
  let I : Matrix (Fin 2 × Unit) (Fin 2) k := (weylSummand q 1 h).i.hom.1.1
  have hI : ∀ s t, I (s, ()) t = (1 : Matrix (Fin 2) (Fin 2) k) s t := weylSummand_one_i h
  have hM : ∀ s t, M (s, t, ()) (x, y) =
      (1 : Matrix (Fin 2) (Fin 2) k) s x * (1 : Matrix (Fin 2) (Fin 2) k) t y := fun s t => by
    have h2 : letters q 2 (s, t, ()) = Fin.append (letters q 1 (s, ())) (letters q 1 (t, ())) := by
      funext i
      fin_cases i <;> rfl
    have h3 : J ≫ (tensorPowAddIso (TiltingCat.fundamental q) 1 1).hom =
        (weylSummand q 1 h).i ⊗ₘ (weylSummand q 1 h).i := by
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← hI, ← hI]
    exact (comp_tensorPowAddIso_apply J h2 (x, y)).symm.trans
      (congrArg (fun f => f.hom.1.1 ((s, ()), (t, ())) (x, y)) h3)
  refine (congrArg (fun f : tiltingWeyl q 1 h ⊗ tiltingWeyl q 1 h ⟶ X => f.hom.1.1 z (x, y))
    (Category.assoc _ _ g).symm).trans ?_
  change (G * M) z (x, y) = G z (x, y, ())
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [Fintype.sum_prod_type, hM, Matrix.one_apply]

/-- The reflected vertex of the colours `1`, `1` and `0` is a cap. -/
theorem covertex_one_one_zero (δ : k) :
    covertex k δ 1 1 0 = (Finsupp.single (Diagram.capAt 0 le_rfl) 1 : Diagram 2 0 →₀ k) := by
  refine (congrArg (flipLin (m := 0) (n := 2)) (vertex_one_one_zero _)).trans ?_
  refine Finsupp.mapDomain_single.trans ?_
  rw [Diagram.cupAt, Diagram.flip_flip]

/-- A reflected vertex in terms of a given combination of diagrams. -/
theorem weylCovertex_eq {x : Diagram (a + b) c →₀ k}
    (hx : covertex k (-(q : k) - (q : k)⁻¹) a b c = x) :
    weylCovertex q ha hb hc = ((weylSummand q a ha).i ⊗ₘ (weylSummand q b hb).i) ≫
      (tensorPowAddIso (TiltingCat.fundamental q) a b).inv ≫
        diagramHom q x ≫ (weylSummand q c hc).r := by
  subst hx
  rfl

/-- The coordinates of a morphism to `V_0`. -/
theorem comp_r_zero_apply (h0 : ∀ j : ℕ, 1 ≤ j → j ≤ 0 → qInt q (j : ℤ) ≠ 0) {X : TiltingCat q}
    (f : X ⟶ BraidRep.tensorPow (TiltingCat.fundamental q) 0) (x : X.obj.obj.ι) :
    (f ≫ (weylSummand q 0 h0).r).hom.1.1 (0 : Fin 1) x = f.hom.1.1 () x := by
  let M : Matrix (Fin 1) Unit k := (weylSummand q 0 h0).r.hom.1.1
  let F : Matrix Unit X.obj.obj.ι k := f.hom.1.1
  have hM : M 0 () = 1 := Matrix.one_apply_eq (α := k) ()
  change (M * F) 0 x = F () x
  rw [Matrix.mul_apply, Fintype.sum_unique]
  exact (congrArg (· * _) hM).trans (one_mul _)

/-- The reflected vertex of the colours `1`, `1` and `0` is the cap `v₀ ⊗ v₁ ↦ -1`,
`v₁ ⊗ v₀ ↦ q⁻¹`. -/
theorem weylCovertex_one_one_zero (h : ∀ j : ℕ, 1 ≤ j → j ≤ 1 → qInt q (j : ℤ) ≠ 0)
    (h0 : ∀ j : ℕ, 1 ≤ j → j ≤ 0 → qInt q (j : ℤ) ≠ 0) (x y : Fin 2) :
    (weylCovertex q h h h0).hom.1.1 (0 : Fin 1) (x, y) =
      !![0, -1; ((q⁻¹ : kˣ) : k), 0] x y := by
  have h1 := capFirst_apply q (BraidRep.tensorPow (TiltingCat.fundamental q) 0) x y () ()
  have h2 : (1 : Matrix Unit Unit k) () () = 1 := Matrix.one_apply_eq ()
  have h3 := comp_r_zero_apply h0 (capFirst q (BraidRep.tensorPow (TiltingCat.fundamental q) 0))
    (x, y, ())
  have h4 := comp_apply_one h (capFirst q (BraidRep.tensorPow (TiltingCat.fundamental q) 0) ≫
    (weylSummand q 0 h0).r) (0 : Fin 1) x y
  rw [weylCovertex_eq (covertex_one_one_zero _), hom_capAt_zero]
  exact h4.trans (h3.trans (h1.trans ((congrArg (!![0, -1; ((q⁻¹ : kˣ) : k), 0] x y * ·) h2).trans
    (mul_one _))))

end Published3.QuantumSl2.WeylVertexSanity
