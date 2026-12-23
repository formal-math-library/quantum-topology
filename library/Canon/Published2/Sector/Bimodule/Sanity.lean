/-
Tests for the bimodule of an amplified endomorphism.
-/
import Canon.Published2.Sector.Bimodule

/-!
# Tests for the bimodule of an amplified endomorphism

The intertwiners are all the maps between the bimodules. The bimodule of the identity is the
algebra, and the bimodule of a product is the tensor product of the bimodules, in the same order.
-/

namespace Published2.AmplifiedEndBimoduleSanity

open CategoryTheory TensorProduct MulOpposite MonoidalCategory AmplifiedEnd

universe w u

variable {k : Type w} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- A map of bimodules as a linear map of columns. -/
private def columnsMap {ρ σ : AmplifiedEnd k A}
    (f : ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) ρ.columns ⟶ ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) σ.columns) :
    ρ.columns →ₗ[A ⊗[k] Aᵐᵒᵖ] σ.columns :=
  f.hom

/-- Property. Different intertwiners give different maps of bimodules. -/
theorem bimoduleFunctor_faithful : (bimoduleFunctor k A).Faithful where
  map_injective {ρ σ} s t h := by
    have h₁ (x : ρ.columns) : s.1.mulVec x.1 = t.1.mulVec x.1 :=
      congrArg (fun f : bimodule ρ ⟶ bimodule σ => (columnsMap f x).1) h
    apply Subtype.ext
    rw [← show s.1 * ρ 1 = s.1 from (s.2.1 1).trans s.2.2,
      ← show t.1 * ρ 1 = t.1 from (t.2.1 1).trans t.2.2]
    ext i j
    exact congrFun (h₁ (ρ.oneColumn j)) i

/-- Property. Every map between the bimodules of two amplified endomorphisms is given by an
intertwiner. -/
theorem bimoduleFunctor_full : (bimoduleFunctor k A).Full where
  map_surjective {ρ σ} f := by
    let g : ρ.columns →ₗ[A ⊗[k] Aᵐᵒᵖ] σ.columns := columnsMap f
    let t : Matrix σ.index ρ.index A := Matrix.of fun i j => (g (ρ.oneColumn j)).1 i
    have ht (x : ρ.columns) : t.mulVec x.1 = (g x).1 := by
      conv_rhs => rw [← ρ.sum_oneColumn x, map_sum, Submodule.coe_sum]
      ext i
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, coe_smul_columns, Matrix.mulVec_smul, (g (ρ.oneColumn j)).2]
      rfl
    have ht' (a : A) : t * ρ a = σ a * t := by
      rw [← mul_one a, map_mul ρ.toHom, mul_one, ← Matrix.mul_assoc]
      ext i j
      have h := ht ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • ρ.oneColumn j)
      rw [map_smul, coe_smul_columns, coe_smul_columns, one_smul, one_smul, Matrix.mulVec_mulVec]
        at h
      exact congrFun h i
    refine ⟨⟨t, ht', ?_⟩, ?_⟩
    · ext i j
      exact congrFun (g (ρ.oneColumn j)).2 i
    · exact congrArg ModuleCat.ofHom (LinearMap.ext fun x => Subtype.ext (ht x))

private theorem nonempty_iso {R : Type*} [Ring R] {X Y : ModuleCat.{u} R} (f : X ⟶ Y)
    (hf : Function.Bijective f.hom) : Nonempty (X ≅ Y) :=
  ⟨(LinearEquiv.ofBijective f.hom hf).toModuleIso⟩

/-- Value. The bimodule of the identity is the algebra itself. -/
theorem bimodule_unit :
    Nonempty (bimodule (𝟙_ (AmplifiedEnd k A)) ≅ 𝟙_ (Subfactor.BimodCatB k A)) := by
  let g : (AmplifiedEnd.id k A).columns →+ Subfactor.regularBimod k A :=
    { toFun := fun x => Subfactor.regularBimod.equiv k A (x.1 ())
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine nonempty_iso (Subfactor.bimodTensor.homOfPure
    (X := ModuleCat.of _ (AmplifiedEnd.id k A).columns) g fun a b x => ?_)
    ⟨fun x y h => ?_, fun y => ?_⟩
  · show Subfactor.regularBimod.equiv k A
      ((a ⊗ₜ[k] b • x : (AmplifiedEnd.id k A).columns).1 ()) = _
    rw [coe_smul_columns]
    refine (congrArg _ ?_).trans (Subfactor.regularBimod.smul_equiv a b (x.1 ())).symm
    exact (Fintype.sum_unique fun _ : Unit => a * (x.1 () * b.unop)).trans
      (mul_assoc a (x.1 ()) b.unop).symm
  · exact Subtype.ext (funext fun _ => h)
  · let a : A := (Subfactor.regularBimod.equiv k A).symm y
    exact ⟨⟨fun _ => a,
      funext fun _ => (Fintype.sum_unique fun _ : Unit => 1 * a).trans (one_mul a)⟩, rfl⟩

variable (ρ σ : AmplifiedEnd k A)

private theorem comp_mulVec (a : A) (x : ρ.index → A) (y : σ.index → A) :
    (ρ.comp σ a).mulVec (fun p => (σ (x p.1)).mulVec y p.2) =
      fun p => (σ ((ρ a).mulVec x p.1)).mulVec y p.2 := by
  ext p
  show ∑ q : ρ.index × σ.index, σ (ρ a p.1 q.1) p.2 q.2 * (σ (x q.1)).mulVec y q.2 = _
  rw [Fintype.sum_prod_type]
  show ∑ j, (σ (ρ a p.1 j)).mulVec ((σ (x j)).mulVec y) p.2 = _
  simp only [Matrix.mulVec_mulVec, ← map_mul]
  show _ = (σ (∑ j, ρ a p.1 j * x j)).mulVec y p.2
  rw [map_sum, Matrix.sum_mulVec, Finset.sum_apply]

/-- The product of a column of `ρ` and a column of `σ`. -/
private def mulColumn (x : ρ.columns) (y : σ.columns) : (ρ.comp σ).columns :=
  ⟨fun p => (σ (x.1 p.1)).mulVec y.1 p.2, (comp_mulVec ρ σ 1 x.1 y.1).trans (by rw [x.2])⟩

private theorem mulColumn_smul (x : ρ.columns) (b : A) (y : σ.columns) :
    mulColumn ρ σ (((1 : A) ⊗ₜ[k] op b) • x) y = mulColumn ρ σ x ((b ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • y) := by
  apply Subtype.ext
  show (fun p => (σ ((((1 : A) ⊗ₜ[k] op b) • x : ρ.columns).1 p.1)).mulVec y.1 p.2 :
    (ρ.comp σ).index → A) =
      fun p => (σ (x.1 p.1)).mulVec ((b ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • y : σ.columns).1 p.2
  rw [coe_smul_columns, coe_smul_columns, Matrix.mulVec_smul, x.2, one_smul]
  simp only [Matrix.mulVec_mulVec, ← map_mul]
  rfl

private theorem smul_mulColumn (x : ρ.columns) (a : A) (b : Aᵐᵒᵖ) (y : σ.columns) :
    mulColumn ρ σ ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x) (((1 : A) ⊗ₜ[k] b) • y) =
      (a ⊗ₜ[k] b) • mulColumn ρ σ x y := by
  apply Subtype.ext
  rw [coe_smul_columns, Matrix.mulVec_smul]
  refine Eq.trans ?_ (congrArg (b • ·) (comp_mulVec ρ σ a x.1 y.1)).symm
  show (fun p => (σ (((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x : ρ.columns).1 p.1)).mulVec
    (((1 : A) ⊗ₜ[k] b) • y : σ.columns).1 p.2 : (ρ.comp σ).index → A) = _
  rw [coe_smul_columns, coe_smul_columns, Matrix.mulVec_smul (σ 1), y.2, one_smul]
  simp only [Matrix.mulVec_smul]
  rfl

/-- The product of columns, as a map on pairs. -/
private def mulColumnHom : ρ.columns →+ σ.columns →+ (ρ.comp σ).columns :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (mulColumn ρ σ x) fun _ _ =>
    Subtype.ext (funext fun _ => congrFun (Matrix.mulVec_add _ _ _) _)) fun x x' => by
      refine AddMonoidHom.ext fun y => Subtype.ext (funext fun p => ?_)
      show (σ (x.1 p.1 + x'.1 p.1)).mulVec y.1 p.2 = _
      rw [map_add, Matrix.add_mulVec]
      rfl

/-- The row `j` of a column of the product, made fixed by `σ(1)`. -/
private def rowColumn (z : (ρ.comp σ).columns) (j : ρ.index) : σ.columns :=
  ⟨(σ 1).mulVec fun n => z.1 (j, n), by
    show (σ 1).mulVec ((σ 1).mulVec _) = _
    rw [Matrix.mulVec_mulVec, ← map_mul, one_mul]⟩

private theorem rowColumn_add (z z' : (ρ.comp σ).columns) (j : ρ.index) :
    rowColumn ρ σ (z + z') j = rowColumn ρ σ z j + rowColumn ρ σ z' j :=
  Subtype.ext (Matrix.mulVec_add (σ 1) (fun n => z.1 (j, n)) fun n => z'.1 (j, n))

private theorem rowColumn_mulColumn (x : ρ.columns) (y : σ.columns) (j : ρ.index) :
    rowColumn ρ σ (mulColumn ρ σ x y) j = (x.1 j ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • y := by
  apply Subtype.ext
  rw [coe_smul_columns, one_smul]
  show (σ 1).mulVec ((σ (x.1 j)).mulVec y.1) = _
  rw [Matrix.mulVec_mulVec, ← map_mul, one_mul]

private theorem sum_mulColumn (z : (ρ.comp σ).columns) :
    ∑ j, mulColumn ρ σ (ρ.oneColumn j) (rowColumn ρ σ z j) = z := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  refine Eq.trans ?_ z.2
  ext p
  rw [Finset.sum_apply]
  refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
  refine Finset.sum_congr rfl fun j _ => ?_
  show (σ (ρ 1 p.1 j)).mulVec ((σ 1).mulVec fun n => z.1 (j, n)) p.2 = _
  rw [Matrix.mulVec_mulVec, ← map_mul, mul_one]
  rfl

/-- Property. The bimodule of the product of `ρ` and `σ` is the tensor product of their
bimodules. -/
theorem bimodule_tensor (ρ σ : AmplifiedEnd k A) :
    Nonempty (bimodule (ρ ⊗ σ) ≅ bimodule ρ ⊗ bimodule σ) := by
  let X := ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) ρ.columns
  let Y := ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) σ.columns
  let g := Subfactor.bimodTensor.liftAddHom (k := k) (A := A) (B := A) (C := A) (X := X) (Y := Y)
    (mulColumnHom ρ σ) (fun c x y => by
      have hc : algebraMap k A c ⊗ₜ[k] (1 : Aᵐᵒᵖ) = 1 ⊗ₜ op (algebraMap k A c) := by
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
        rfl
      exact (congrArg (fun r => mulColumn ρ σ (r • x) y) hc).trans (mulColumn_smul ρ σ x _ y))
    (mulColumn_smul ρ σ)
  have hg (x : X) (y : Y) : g (Subfactor.bimodTensor.tmul x y) = mulColumn ρ σ x y :=
    Subfactor.bimodTensor.liftAddHom_tmul ..
  let h (z : (ρ.comp σ).columns) : Subfactor.bimodTensor X Y :=
    ∑ j, Subfactor.bimodTensor.tmul (X := X) (Y := Y) (ρ.oneColumn j) (rowColumn ρ σ z j)
  have hadd (z z' : (ρ.comp σ).columns) : h (z + z') = h z + h z' := by
    refine Eq.trans ?_ Finset.sum_add_distrib
    exact Finset.sum_congr rfl fun j _ =>
      (congrArg _ (rowColumn_add ρ σ z z' j)).trans (Subfactor.bimodTensor.tmul_add ..)
  refine (nonempty_iso (Subfactor.bimodTensor.homOfPure
    (X := Subfactor.bimodTensor X Y) (Z := ModuleCat.of _ (ρ.comp σ).columns) g fun a b t => ?_)
    (Function.bijective_iff_has_inverse.2 ⟨h, fun t => ?_, fun z => ?_⟩)).map Iso.symm
  · induction t using Subfactor.bimodTensor.induction with
    | h x y =>
      rw [Subfactor.bimodTensor.smul_tmul, hg, hg]
      exact smul_mulColumn ρ σ x a b y
    | hadd s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add]
  · show h (g t) = t
    induction t using Subfactor.bimodTensor.induction with
    | h x y =>
      rw [hg]
      let e : X →+ Subfactor.bimodTensor X Y :=
        AddMonoidHom.mk' (Subfactor.bimodTensor.tmul · y) (Subfactor.bimodTensor.add_tmul · · y)
      refine (Finset.sum_congr rfl fun j _ => ?_).trans
        ((map_sum e _ _).symm.trans (congrArg e (ρ.sum_oneColumn x)))
      rw [rowColumn_mulColumn]
      exact (Subfactor.bimodTensor.tmul_balanced (X := X) (Y := Y) _ _ _).symm
    | hadd s t hs ht => rw [map_add, hadd, hs, ht]
  · show g (h z) = z
    exact (map_sum g _ _).trans
      ((Finset.sum_congr rfl fun j _ => hg _ _).trans (sum_mulColumn ρ σ z))

end Published2.AmplifiedEndBimoduleSanity
