import Canon.RepresentationTheory.GeometricLanglands.Trace
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin

universe u w₁ v₁ u₁

open CategoryTheory

namespace CategoryTheory.Bicategory.Shadow

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- Cyclicity past an identity is the unitor, `⟪𝟙 ≫ g⟫ ≅ ⟪g ≫ 𝟙⟫`. -/
private theorem cyc_id_left' {D : Type*} [Category D] (S : Shadow B D) {a : B} (g : a ⟶ a) :
    (S.cyc (𝟙 a) g).hom = (S.obj a).map ((λ_ g).hom ≫ (ρ_ g).inv) := by
  have h1 : (S.cyc g (𝟙 a)).hom = (S.obj a).map ((ρ_ g).hom ≫ (λ_ g).inv) := by
    rw [Functor.map_comp, ← S.cyc_id, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
      Functor.map_id, Category.comp_id]
  rw [← cancel_epi (S.cyc g (𝟙 a)).hom, S.cyc_cyc, h1, ← Functor.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Functor.map_id]

/-- The identity 1-cell induces the identity on traces. -/
private theorem trMap_id' {D : Type*} [Category D] (S : Shadow B D) {a : B} (F : a ⟶ a) :
    S.trMap (Adjunction.id a) ((ρ_ F).hom ≫ (λ_ F).inv) = 𝟙 _ := by
  rw [Shadow.trMap, cyc_id_left', ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_id]
  congr 1
  simp only [Adjunction.id]
  bicategory

/-- Degenerate case, the empty surface: `Z(∅)` is the unit, `Θ(∅)` the identity 1-cell (its own
adjoint), `F = id`; then `Θ(M_{id,∅})` is the identification `ε : Tr(𝟙) ≅ k` itself. -/
theorem thetaSeriesTrace_empty {k : Type u} [CommRing k] (S : Shadow B (ModuleCat.{u} k)) (x : B)
    (ε : (S.obj x).obj (𝟙 x) ≅ MonoidalCategory.tensorUnit (ModuleCat.{u} k)) :
    S.thetaSeriesTrace ε (Adjunction.id x) (ρ_ (𝟙 x)) = ε.hom.hom := by
  unfold thetaSeriesTrace
  rw [← unitors_inv_equal, trMap_id', Category.id_comp]

/-- The left zigzag with its coherence made explicit. -/
theorem leftZigzag_eq' {a b : B} {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    leftZigzag η ε = η ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε := by
  bicategory

/-- The right zigzag with its coherence made explicit. -/
theorem rightZigzag_eq' {a b : B} {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    rightZigzag η ε = g ◁ η ≫ (α_ g f g).inv ≫ ε ▷ g := by
  bicategory

end CategoryTheory.Bicategory.Shadow

namespace ThetaSeriesTraceSanity

open MonoidalCategory BraidedCategory

/-- Cyclic associativity of the symmetry of `ℚ`-modules. -/
theorem braiding_cyc_assoc (f g h : ModuleCat.{0} ℚ) :
    (β_ (f ⊗ g) h).hom ≫ (α_ h f g).inv =
      (α_ f g h).hom ≫ (β_ f (g ⊗ h)).hom ≫ (α_ g h f).hom ≫ (β_ g (h ⊗ f)).hom := by
  apply ModuleCat.MonoidalCategory.tensor_ext₃'
  intro x y z
  rfl

/-- The braiding shadow on the one-object bicategory of `ℚ`-modules: the trace of a module
`W` is `W`, cyclicity is the symmetry `W ⊗ W' ≅ W' ⊗ W`. -/
noncomputable def braidingShadow :
    Bicategory.Shadow (MonoidalSingleObj (ModuleCat.{0} ℚ)) (ModuleCat.{0} ℚ) where
  obj _ := 𝟭 (ModuleCat.{0} ℚ)
  cyc f g := BraidedCategory.braiding (C := ModuleCat.{0} ℚ) f g
  cyc_naturality_left φ g := BraidedCategory.braiding_naturality_left (C := ModuleCat.{0} ℚ) φ g
  cyc_naturality_right := by
    intros
    exact BraidedCategory.braiding_naturality_right (C := ModuleCat.{0} ℚ) _ _
  cyc_cyc f g := SymmetricCategory.symmetry (C := ModuleCat.{0} ℚ) f g
  cyc_id f := braiding_leftUnitor (C := ModuleCat.{0} ℚ) f
  cyc_assoc f g h := braiding_cyc_assoc f g h

/-- The single object. -/
abbrev star : MonoidalSingleObj (ModuleCat.{0} ℚ) := MonoidalSingleObj.star _

/-- The module `ℚ²`. -/
abbrev V : ModuleCat.{0} ℚ := ModuleCat.of ℚ (Fin 2 → ℚ)

/-- Coevaluation `1 ↦ e₀ ⊗ e₀ + e₁ ⊗ e₁`. -/
noncomputable def coev : 𝟙_ (ModuleCat.{0} ℚ) ⟶ V ⊗ V :=
  ModuleCat.ofHom (X := ℚ) (Y := TensorProduct ℚ (Fin 2 → ℚ) (Fin 2 → ℚ))
    (LinearMap.toSpanSingleton ℚ _
      ((![1, 0] : Fin 2 → ℚ) ⊗ₜ (![1, 0] : Fin 2 → ℚ) + (![0, 1] : Fin 2 → ℚ) ⊗ₜ ![0, 1]))

/-- Evaluation by the dot product. -/
noncomputable def ev : V ⊗ V ⟶ 𝟙_ (ModuleCat.{0} ℚ) :=
  ModuleCat.ofHom (X := TensorProduct ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)) (Y := ℚ)
    (TensorProduct.lift (dotProductBilin ℚ ℚ))

/-- The value of the coevaluation. -/
theorem coev_apply (r : ℚ) :
    coev.hom r = r • ((![1, 0] : V) ⊗ₜ[ℚ] (![1, 0] : V) + (![0, 1] : V) ⊗ₜ[ℚ] (![0, 1] : V)) :=
  rfl

/-- The value of the evaluation. -/
theorem ev_apply (v w : V) : ev.hom (v ⊗ₜ[ℚ] w) = dotProduct (v : Fin 2 → ℚ) w :=
  rfl

/-- Helper tactic: evaluate a composite of monoidal structure maps of `ℚ`-modules on tensors. -/
macro "eval_tensor" : tactic => `(tactic| repeat (first
  | simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply,
      TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul', map_add, map_smul]
  | rw [ModuleCat.MonoidalCategory.whiskerRight_apply]
  | rw [ModuleCat.MonoidalCategory.whiskerLeft_apply]
  | rw [ModuleCat.MonoidalCategory.associator_hom_apply]
  | rw [ModuleCat.MonoidalCategory.associator_inv_apply]
  | rw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
  | rw [ModuleCat.MonoidalCategory.rightUnitor_hom_apply]
  | rw [ModuleCat.MonoidalCategory.rightUnitor_inv_apply]
  | rw [ModuleCat.MonoidalCategory.braiding_hom_apply]
  | rw [coev_apply]
  | rw [ev_apply]))

/-- A vector of `ℚ²` is the sum of its coordinates times the basis vectors. -/
theorem vec_id (v : Fin 2 → ℚ) :
    dotProduct ![1, 0] v • (![1, 0] : Fin 2 → ℚ) + dotProduct ![0, 1] v • ![0, 1] = v := by
  ext i
  fin_cases i <;> simp only [dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul,
    zero_mul, mul_one, mul_zero, add_zero, zero_add]

/-- The same with the dot product in the other order. -/
theorem vec_id' (v : Fin 2 → ℚ) :
    dotProduct v ![1, 0] • (![1, 0] : Fin 2 → ℚ) + dotProduct v ![0, 1] • ![0, 1] = v := by
  ext i
  fin_cases i <;> simp only [dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one,
    mul_zero, add_zero, zero_add]

/-- The first zigzag identity for `(coev, ev)`. -/
theorem left_tri : coev ▷ V ≫ (α_ V V V).hom ≫ V ◁ ev = (λ_ V).hom ≫ (ρ_ V).inv := by
  rw [← cancel_mono (ρ_ V).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro r v
  eval_tensor
  rw [vec_id]

/-- The second zigzag identity for `(coev, ev)`. -/
theorem right_tri : V ◁ coev ≫ (α_ V V V).inv ≫ ev ▷ V = (ρ_ V).hom ≫ (λ_ V).inv := by
  rw [← cancel_mono (λ_ V).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro v r
  eval_tensor
  rw [vec_id']

/-- `ℚ²` as a 1-cell of the one-object bicategory. -/
abbrev Vh : star ⟶ star := V

/-- `ℚ² ⊣ ℚ²` by coevaluation and the dot product. -/
noncomputable def adjV : Bicategory.Adjunction Vh Vh where
  unit := coev
  counit := ev
  left_triangle := by rw [Bicategory.Shadow.leftZigzag_eq']; exact left_tri
  right_triangle := by rw [Bicategory.Shadow.rightZigzag_eq']; exact right_tri

/-- The invariance isomorphism `e = λ ≫ diag(a, b) : 𝟙 ≫ Θ(Σ) ≅ Θ(Σ)` on `Θ(Σ) = ℚ²`. -/
noncomputable def diagMonodromy (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) :
    𝟙_ (ModuleCat.{0} ℚ) ⊗ V ≅ V :=
  λ_ V ≪≫ (LinearEquiv.piCongrRight (fun i : Fin 2 =>
    LinearEquiv.smulOfNeZero ℚ ℚ (![a, b] i)
      (by fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, ne_eq, ha, hb, not_false_eq_true]))).toModuleIso

/-- The value of the invariance isomorphism. -/
theorem diagMonodromy_apply (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (r : ℚ) (v : V) :
    (diagMonodromy a b ha hb).hom.hom (r ⊗ₜ[ℚ] v) = fun i => ![a, b] i * (r * v i) :=
  rfl

/-- Test (Lefschetz): for `Z(Σ) = ⋆` and `f = 𝟙` (trace `ℚ`), `Θ(Σ) = ℚ²` self-dual by the dot
product and the invariance datum `e = λ ≫ diag(a, b)`, the functional `Θ(M_{F,Σ})` on the trace `ℚ`
sends `1` to `tr diag(a, b) = a + b`. -/
theorem thetaSeriesTrace_diag (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) :
    braidingShadow.thetaSeriesTrace (Iso.refl _) adjV (f := 𝟙 star) (diagMonodromy a b ha hb)
      (1 : ℚ) = a + b := by
  change ((((ρ_ (𝟙_ _)).inv ≫ 𝟙_ _ ◁ coev ≫ (α_ (𝟙_ _) V V).inv ≫
      ((diagMonodromy a b ha hb).hom ≫ (ρ_ V).inv) ▷ V ≫ (α_ V (𝟙_ _) V).hom) ≫
      (β_ V (𝟙_ _ ⊗ V)).hom ≫ ((α_ (𝟙_ _) V V).hom ≫ 𝟙_ _ ◁ ev ≫ (ρ_ (𝟙_ _)).hom)) ≫
      𝟙 (𝟙_ (ModuleCat.{0} ℚ))).hom (1 : ℚ) = a + b
  eval_tensor
  rw [diagMonodromy_apply, diagMonodromy_apply]
  norm_num [dotProduct, Fin.sum_univ_two]

/-- Test instance: the monodromy `diag(2, 3)` has trace `5` (not `det = 6`, not `dim = 2`). -/
theorem thetaSeriesTrace_diag_two_three :
    braidingShadow.thetaSeriesTrace (Iso.refl _) adjV (f := 𝟙 star)
      (diagMonodromy 2 3 two_ne_zero three_ne_zero) (1 : ℚ) = 5 := by
  rw [thetaSeriesTrace_diag]
  norm_num

/-- The identity invariance datum `e = λ ≫ diag(1, 1)` (with `Z(Σ) = ⋆`, `f = 𝟙`, `Θ(Σ) = ℚ²`):
the functional sends `1` to `dim Θ(Σ) = 2`. -/
theorem thetaSeriesTrace_id :
    braidingShadow.thetaSeriesTrace (Iso.refl _) adjV (f := 𝟙 star)
      (diagMonodromy 1 1 one_ne_zero one_ne_zero) (1 : ℚ) = 2 := by
  rw [thetaSeriesTrace_diag]
  norm_num

end ThetaSeriesTraceSanity
