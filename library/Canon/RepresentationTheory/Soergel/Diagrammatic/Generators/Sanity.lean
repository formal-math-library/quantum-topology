import Canon.RepresentationTheory.Soergel.Diagrammatic.Generators
import Canon.RepresentationTheory.Soergel.Diagrammatic.Basic.Sanity
import Canon.RepresentationTheory.Soergel.Diagrammatic.GraphCategory.Model
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Linear.FunctorCategory

universe u v w

open Module TensorProduct CategoryTheory MonoidalCategory
open CoxeterSystem (braidWord)
open scoped ChangeOfRings

section Coherence

variable {C : Type*} [Category C] [MonoidalCategory C]

private theorem lbox_unit (b : 𝟙_ C ⟶ 𝟙_ C) : (λ_ (𝟙_ C)).inv ≫ b ▷ 𝟙_ C ≫ (λ_ _).hom = b := by
  monoidal

private theorem rbox_unit (b : 𝟙_ C ⟶ 𝟙_ C) : (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ b ≫ (ρ_ _).hom = b := by
  monoidal

private theorem lbox_tensor (b : 𝟙_ C ⟶ 𝟙_ C) (X Y : C) :
    (λ_ (X ⊗ Y)).inv ≫ b ▷ (X ⊗ Y) ≫ (λ_ _).hom = ((λ_ X).inv ≫ b ▷ X ≫ (λ_ _).hom) ▷ Y := by
  monoidal

private theorem rbox_tensor (b : 𝟙_ C ⟶ 𝟙_ C) (X Y : C) :
    (ρ_ (X ⊗ Y)).inv ≫ (X ⊗ Y) ◁ b ≫ (ρ_ _).hom = X ◁ ((ρ_ Y).inv ≫ Y ◁ b ≫ (ρ_ _).hom) := by
  monoidal

end Coherence

namespace CoxeterMatrix.Realization

variable {B : Type u} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h}

section Generators

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  (G : P.SoergelGenerators C)

/-- The left action of `f` on the empty diagram is the box `f`. -/
theorem SoergelGenerators.polyLeft_unit (f : SymmetricAlgebra k (Dual k h)) :
    G.polyLeft f (𝟙_ C) = G.box f :=
  lbox_unit _

/-- The right action of `f` on the empty diagram is the box `f`. -/
theorem SoergelGenerators.polyRight_unit (f : SymmetricAlgebra k (Dual k h)) :
    G.polyRight f (𝟙_ C) = G.box f :=
  rbox_unit _

/-- The left action on `X ⊗ Y` is the left action on `X`, whiskered by `Y`: a box in the
leftmost region of `X ⊗ Y` sits left of `X`. -/
theorem SoergelGenerators.polyLeft_tensor (f : SymmetricAlgebra k (Dual k h)) (X Y : C) :
    G.polyLeft f (X ⊗ Y) = G.polyLeft f X ▷ Y :=
  lbox_tensor _ X Y

/-- The right action on `X ⊗ Y` is `X` whiskering the right action on `Y`: a box in the
rightmost region of `X ⊗ Y` sits right of `Y`. -/
theorem SoergelGenerators.polyRight_tensor (f : SymmetricAlgebra k (Dual k h)) (X Y : C) :
    G.polyRight f (X ⊗ Y) = X ◁ G.polyRight f Y :=
  rbox_tensor _ X Y

/-- The left action is natural: a box in the leftmost region slides along any morphism. -/
theorem SoergelGenerators.polyLeft_comp (f : SymmetricAlgebra k (Dual k h)) {X Y : C}
    (φ : X ⟶ Y) : G.polyLeft f X ≫ φ = φ ≫ G.polyLeft f Y := by
  simp only [SoergelGenerators.polyLeft, Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]

/-- A box in the leftmost region and a box in the rightmost region commute around any morphism:
`polyLeft f Y ∘ φ ∘ polyRight g X = φ ∘ polyRight g X ∘ polyLeft f X`. This is the bimodule
compatibility `f · (φ · g) = (f · φ) · g`; the Hom spaces are `R`-bimodules only when whiskering
is `k`-bilinear (`[MonoidalPreadditive C] [MonoidalLinear k C]`, as in
`DiagrammaticHeckeModel`), which is not assumed here. -/
theorem SoergelGenerators.polyLeft_polyRight_comm (f g : SymmetricAlgebra k (Dual k h)) {X Y : C}
    (φ : X ⟶ Y) :
    G.polyRight g X ≫ φ ≫ G.polyLeft f Y = G.polyLeft f X ≫ G.polyRight g X ≫ φ := by
  rw [← G.polyLeft_comp f φ, ← Category.assoc, ← G.polyLeft_comp f (G.polyRight g X),
    Category.assoc]

/-- Transport of 1-tensors along an equality of words. -/
private theorem map_eqToHom_one
    (Φ : C ⥤ ModuleCat.{v} (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)))
    (one : ∀ x : List B, Φ.obj ((x.map G.obj).foldr (· ⊗ ·) (𝟙_ C))) (x y : List B) (e : x = y)
    (p : (x.map G.obj).foldr (· ⊗ ·) (𝟙_ C) = (y.map G.obj).foldr (· ⊗ ·) (𝟙_ C)) :
    (Φ.map (eqToHom p)).hom (one x) = one y := by
  subst e
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.id_coe,
    id_eq]

/-- The crossing recovers the `2m_st`-valent generator of `(s, t)` for `m_st = 2`. -/
theorem SoergelGenerators.vertex_eq_crossing (s t : B) (hm : M s t = 2) (hst : s ≠ t)
    (hm0 : M s t ≠ 0) :
    G.vertex s t hst hm0 =
      eqToHom (by simp only [braidWord, hm]; rfl) ≫ G.crossing s t hm ≫
        eqToHom (by simp only [braidWord, M.symmetric t s, hm]; rfl) := by
  simp only [SoergelGenerators.crossing, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id, eqToHom_trans_assoc, Category.id_comp]

/-- If the 4-valent generator sends the 1-tensor to the 1-tensor (the Soergel bimodule map
`B_s B_t ≅ B_t B_s`), so does the crossing `B_s ⊗ (B_t ⊗ 𝟙) → B_t ⊗ (B_s ⊗ 𝟙)`. -/
theorem SoergelGenerators.crossing_one
    (Φ : C ⥤ ModuleCat.{v} (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)))
    (one : ∀ x : List B, Φ.obj ((x.map G.obj).foldr (· ⊗ ·) (𝟙_ C))) (s t : B)
    (hm : M s t = 2) (hst : s ≠ t) (hm0 : M s t ≠ 0)
    (hv : (Φ.map (G.vertex s t hst hm0)).hom (one _) = one _) :
    (Φ.map (G.crossing s t hm)).hom (one [s, t]) = one [t, s] := by
  have h₁ : [s, t] = braidWord M s t := by simp only [braidWord, hm]; rfl
  have h₂ : braidWord M t s = [t, s] := by simp only [braidWord, M.symmetric t s, hm]; rfl
  simp only [SoergelGenerators.crossing, Functor.map_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  rw [map_eqToHom_one G Φ one _ _ h₁, hv, map_eqToHom_one G Φ one _ _ h₂]

/-- The 6-valent vertex recovers the `2m_st`-valent generator of `(s, t)` for `m_st = 3`. -/
theorem SoergelGenerators.vertex_eq_sixValentVertex (s t : B) (hm : M s t = 3) (hst : s ≠ t)
    (hm0 : M s t ≠ 0) :
    G.vertex s t hst hm0 =
      eqToHom (by simp only [braidWord, hm]; rfl) ≫ G.sixValentVertex s t hm ≫
        eqToHom (by simp only [braidWord, M.symmetric t s, hm]; rfl) := by
  simp only [SoergelGenerators.sixValentVertex, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id, eqToHom_trans_assoc, Category.id_comp]

/-- If the 6-valent generator sends the 1-tensor to the 1-tensor (the bimodule map
`B_t B_s B_t → B_s B_t B_s`), so does the 6-valent vertex on `tst → sts`. -/
theorem SoergelGenerators.sixValentVertex_one
    (Φ : C ⥤ ModuleCat.{v} (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)))
    (one : ∀ x : List B, Φ.obj ((x.map G.obj).foldr (· ⊗ ·) (𝟙_ C))) (s t : B)
    (hm : M s t = 3) (hst : s ≠ t) (hm0 : M s t ≠ 0)
    (hv : (Φ.map (G.vertex s t hst hm0)).hom (one _) = one _) :
    (Φ.map (G.sixValentVertex s t hm)).hom (one [t, s, t]) = one [s, t, s] := by
  have h₁ : [t, s, t] = braidWord M s t := by simp only [braidWord, hm]; rfl
  have h₂ : braidWord M t s = [s, t, s] := by simp only [braidWord, M.symmetric t s, hm]; rfl
  simp only [SoergelGenerators.sixValentVertex, Functor.map_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  rw [map_eqToHom_one G Φ one _ _ h₁, hv, map_eqToHom_one G Φ one _ _ h₂]

end Generators

section Category

variable {W : Type*} [Group W] {cs : CoxeterSystem M W}
  (D : P.DiagrammaticHeckeModel.{u, w} cs)

/-- The empty circle of colour `s` (cup then cap) is zero: it contains a needle. -/
theorem DiagrammaticHeckeModel.cup_cap (s : B) : D.gens.cup s ≫ D.gens.cap s = 0 := by
  simp only [SoergelGenerators.cup, SoergelGenerators.cap, Category.assoc,
    reassoc_of% (D.needle s), Limits.zero_comp, Limits.comp_zero]

/-- The zigzag identity: `B_s` is self-adjoint with unit the cup and counit the cap,
`(id ⊗ cap) ∘ (cup ⊗ id) = id` up to unitors and associator. -/
theorem DiagrammaticHeckeModel.zigzag (s : B) :
    (λ_ _).inv ≫ D.gens.cup s ▷ D.gens.obj s ≫ (α_ _ _ _).hom ≫
      D.gens.obj s ◁ D.gens.cap s ≫ (ρ_ _).hom = 𝟙 _ := by
  simp only [SoergelGenerators.cup, SoergelGenerators.cap, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← reassoc_of% (D.frobenius s), reassoc_of% (D.unit s)]
  rw [D.counit']

/-- The cup turns the end dot into the start dot (the dot is cyclic). -/
theorem DiagrammaticHeckeModel.cup_endDot (s : B) :
    D.gens.cup s ≫ D.gens.obj s ◁ D.gens.endDot s ≫ (ρ_ _).hom = D.gens.startDot s := by
  simp only [SoergelGenerators.cup, Category.assoc]
  rw [D.counit', Category.comp_id]

/-- A polynomial fixed by `s` slides across an `s`-line: left and right actions agree on `B_s`
(forcing with `∂_s f = 0`). -/
theorem DiagrammaticHeckeModel.polyLeft_eq_polyRight (s : B)
    (f : SymmetricAlgebra k (Dual k h)) (hf : P.polyAction cs (cs.simple s) f = f) :
    D.gens.polyLeft f (D.gens.obj s) = D.gens.polyRight f (D.gens.obj s) := by
  have h0 : (D.gens.box 0 : 𝟙_ D.C ⟶ 𝟙_ D.C) = 0 := map_zero D.gens.box
  have hF := D.forcing s f 0 (by rw [hf, mul_zero, sub_self])
  rw [hf, h0, Limits.zero_comp, Limits.comp_zero, add_zero] at hF
  exact hF

end Category

section EliasKhovanov

open ComplementaryLemmas.GraphCategory (model generators)

variable {n : ℕ} {P' : (CoxeterMatrix.A n).Realization k (Fin (n + 1) → k)}
  (hP : ∀ i, P'.coroot i = Pi.single i.castSucc 1 - Pi.single i.succ 1 ∧
    P'.root i = LinearMap.proj (R := k) (φ := fun _ ↦ k) i.castSucc -
      LinearMap.proj (R := k) (φ := fun _ ↦ k) i.succ)
  {W : Type*} [Group W] {cs : CoxeterSystem (CoxeterMatrix.A n) W}
include hP

/-- The realization of `DC_1` is Demazure surjective. -/
theorem EliasKhovanovCategory.isDemazureSurjective : P'.IsDemazureSurjective := by
  refine fun i ↦ ⟨fun c ↦ ⟨Pi.single i.castSucc c, ?_⟩,
    fun c ↦ ⟨c • LinearMap.proj (R := k) (φ := fun _ ↦ k) i.castSucc, ?_⟩⟩
  · simp [(hP i).2, (Fin.castSucc_lt_succ (i := i)).ne']
  · simp [(hP i).1, (Fin.castSucc_lt_succ (i := i)).ne]

variable [IsDomain k]

/-- In `DC_1` the barbell of colour `i` is `x_i - x_{i+1}`. -/
theorem EliasKhovanovCategory.boxGenerator_sub (i : Fin n) :
    ((generators P' cs).boxGenerator i.castSucc - (generators P' cs).boxGenerator i.succ :
        𝟙_ (EliasKhovanovCategory P' hP cs) ⟶ 𝟙_ _) =
      (generators P' cs).startDot i ≫ (generators P' cs).endDot i := by
  have h := (model P' cs (isDemazureSurjective hP)).barbell i
  rw [(hP i).2, map_sub, map_sub] at h
  exact h.symm

/-- In `DC_1` the box `x_j` slides across an `i`-line when `j ∉ {i, i+1}`. -/
theorem EliasKhovanovCategory.boxGenerator_slide (i : Fin n) (j : Fin (n + 1))
    (hj₁ : j ≠ i.castSucc) (hj₂ : j ≠ i.succ) :
    (λ_ _).inv ≫ ((generators P' cs).boxGenerator j :
        𝟙_ (EliasKhovanovCategory P' hP cs) ⟶ 𝟙_ _) ▷ (generators P' cs).obj i ≫ (λ_ _).hom =
      (ρ_ _).inv ≫ (generators P' cs).obj i ◁ (generators P' cs).boxGenerator j ≫ (ρ_ _).hom := by
  refine DiagrammaticHeckeModel.polyLeft_eq_polyRight (model P' cs (isDemazureSurjective hP)) i
    (SymmetricAlgebra.ι k _ (LinearMap.proj (R := k) (φ := fun _ ↦ k) j)) ?_
  simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
    CoxeterSystem.inv_simple, representation_simple]
  congr 1
  ext v
  simp only [(hP i).1, (hP i).2, LinearMap.coe_comp, LinearMap.coe_single, Function.comp_apply,
    LinearMap.dualMap_apply, preReflection_apply, LinearMap.sub_apply, LinearMap.coe_proj,
    Function.eval, Pi.sub_apply, Pi.smul_apply, ne_eq, hj₁, not_false_eq_true, Pi.single_eq_of_ne,
    hj₂, sub_self, smul_eq_mul, mul_zero, sub_zero]

/-- `B_i ⊗ B_i ≅ B_i ⊕ B_i` in `DC_1`: two orthogonal retractions `B_i → B_i ⊗ B_i → B_i` summing
to the identity (via `δ = x_i`, `∂_i x_i = 1`). -/
theorem EliasKhovanovCategory.exists_retractions (i : Fin n) {X : EliasKhovanovCategory P' hP cs}
    (hX : X = ⟨[i]⟩) : ∃ (ι₁ ι₂ : X ⟶ X ⊗ X) (π₁ π₂ : X ⊗ X ⟶ X),
      ι₁ ≫ π₁ = 𝟙 _ ∧ ι₂ ≫ π₂ = 𝟙 _ ∧ ι₁ ≫ π₂ = 0 ∧ ι₂ ≫ π₁ = 0 ∧
        π₁ ≫ ι₁ + π₂ ≫ ι₂ = 𝟙 _ := by
  subst hX
  refine DiagrammaticHeckeModel.exists_retractions (model P' cs (isDemazureSurjective hP)) i
    (SymmetricAlgebra.ι k _ (LinearMap.proj (R := k) (φ := fun _ ↦ k) i.castSucc)) ?_
  have hs : P'.polyAction cs (cs.simple i)
      (SymmetricAlgebra.ι k _ (LinearMap.proj (R := k) (φ := fun _ ↦ k) i.castSucc)) =
      SymmetricAlgebra.ι k _ (LinearMap.proj (R := k) (φ := fun _ ↦ k) i.castSucc - P'.root i) := by
    simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
      CoxeterSystem.inv_simple, representation_simple]
    congr 1
    ext v
    simp [LinearMap.dualMap_apply, preReflection_apply, (hP i).1, (hP i).2,
      (Fin.castSucc_lt_succ (i := i)).ne]
  rw [hs, mul_one, map_sub, sub_sub_cancel]

end EliasKhovanov

section UnitModel

variable {k' : Type v} [CommRing k'] {h' : Type w} [AddCommGroup h'] [Module k' h']
  [Module.Free k' h'] [Module.Finite k' h'] {P' : M.Realization k' h'} (x : h')

/-- R2 in the unit model (vertex = identity of `k ⊗ k ⊗ k`): the two crossings of a distant pair
compose to the identity of `B_s ⊗ (B_t ⊗ 𝟙)`. -/
theorem SoergelGenerators.unitModel_crossing_crossing (s t : B) (hm : M s t = 2) :
    (SoergelGenerators.unitModel P' x).crossing s t hm ≫
      (SoergelGenerators.unitModel P' x).crossing t s (by rw [M.symmetric]; exact hm) = 𝟙 _ := by
  simp only [SoergelGenerators.crossing, SoergelGenerators.unitModel, Category.assoc]
  erw [eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_trans_assoc,
    eqToHom_trans, eqToHom_refl]

/-- In the unit model the 6-valent vertex of an adjacent pair is the identity of
`k ⊗ (k ⊗ (k ⊗ k))` (its two boundary words both have three letters). -/
theorem SoergelGenerators.unitModel_sixValentVertex (s t : B) (hm : M s t = 3) :
    (SoergelGenerators.unitModel P' x).sixValentVertex s t hm = 𝟙 _ := by
  simp only [SoergelGenerators.sixValentVertex, SoergelGenerators.unitModel]
  erw [eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl]

/-- A scaled unit model: the unit model with start dots `a_s • 𝟙`, end dots `b_s • 𝟙` and
`2m_st`-valent vertices `c_st •` (the unit model's), so that vertices are order-sensitive when
`c_st ≠ c_ts`. -/
noncomputable def SoergelGenerators.scaledModel (P'' : M.Realization k' h') (v₀ : h')
    (a b : B → k') (c : B → B → k') :
    P''.SoergelGenerators (ModuleCat.{v} k') :=
  { SoergelGenerators.unitModel P'' v₀ with
    startDot := fun s ↦ a s • 𝟙 _
    endDot := fun s ↦ b s • 𝟙 _
    vertex := fun s t hst hm ↦ c s t • (SoergelGenerators.unitModel P'' v₀).vertex s t hst hm }

/-- In the unit model the cup is the inverse left unitor `k ≅ k ⊗ k`. -/
theorem SoergelGenerators.unitModel_cup (s : B) :
    (SoergelGenerators.unitModel P' x).cup s = (λ_ _).inv := by
  simp only [SoergelGenerators.cup, SoergelGenerators.unitModel, Category.id_comp]

/-- In the unit model the cap is the left unitor `k ⊗ k ≅ k`. -/
theorem SoergelGenerators.unitModel_cap (s : B) :
    (SoergelGenerators.unitModel P' x).cap s = (λ_ _).hom := by
  simp only [SoergelGenerators.cap, SoergelGenerators.unitModel, Category.comp_id]

/-- In the scaled model the cup is `a_s • λ⁻¹`: one start dot, then the split. -/
theorem SoergelGenerators.scaledModel_cup (a b : B → k') (c : B → B → k') (s : B) :
    (SoergelGenerators.scaledModel P' x a b c).cup s = a s • (λ_ _).inv := by
  simp only [SoergelGenerators.cup, SoergelGenerators.scaledModel, SoergelGenerators.unitModel,
    Linear.smul_comp, Category.id_comp]

/-- In the scaled model the cap is `b_s • λ`: the merge, then one end dot. -/
theorem SoergelGenerators.scaledModel_cap (a b : B → k') (c : B → B → k') (s : B) :
    (SoergelGenerators.scaledModel P' x a b c).cap s = b s • (λ_ _).hom := by
  simp only [SoergelGenerators.cap, SoergelGenerators.scaledModel, SoergelGenerators.unitModel]
  erw [Linear.comp_smul, Category.comp_id]
  rfl

/-- In the unit model the left action of `f` on the empty diagram is the scalar `f(x)`.
-/
theorem SoergelGenerators.unitModel_polyLeft (f : SymmetricAlgebra k' (Dual k' h')) :
    (SoergelGenerators.unitModel P' x).polyLeft f (𝟙_ _) =
      algebraMap k' (End (𝟙_ (ModuleCat.{v} k')))
        (SymmetricAlgebra.lift (Module.Dual.eval k' h' x) f) :=
  ((SoergelGenerators.unitModel P' x).polyLeft_unit f).trans rfl

/-- In the unit model the right action of `f` on the empty diagram is the scalar `f(x)`.
-/
theorem SoergelGenerators.unitModel_polyRight (f : SymmetricAlgebra k' (Dual k' h')) :
    (SoergelGenerators.unitModel P' x).polyRight f (𝟙_ _) =
      algebraMap k' (End (𝟙_ (ModuleCat.{v} k')))
        (SymmetricAlgebra.lift (Module.Dual.eval k' h' x) f) :=
  ((SoergelGenerators.unitModel P' x).polyRight_unit f).trans rfl

/-- In the scaled model the crossing of a distant pair is `c_st • 𝟙`: the vertex of `(s, t)`, not
of `(t, s)`: `c_st •` the unit model's crossing. -/
theorem SoergelGenerators.scaledModel_crossing (a b : B → k') (c : B → B → k') (s t : B)
    (hm : M s t = 2) :
    (SoergelGenerators.scaledModel P' x a b c).crossing s t hm =
      c s t • (SoergelGenerators.unitModel P' x).crossing s t hm := by
  simp only [SoergelGenerators.crossing]
  erw [Linear.smul_comp, Linear.comp_smul]
  rfl

/-- In the scaled model the 6-valent vertex of an adjacent pair is `c_st • 𝟙`: the vertex of
`(s, t)`, not of `(t, s)`: `c_st •` the unit model's. -/
theorem SoergelGenerators.scaledModel_sixValentVertex (a b : B → k') (c : B → B → k')
    (s t : B) (hm : M s t = 3) :
    (SoergelGenerators.scaledModel P' x a b c).sixValentVertex s t hm =
      c s t • (SoergelGenerators.unitModel P' x).sixValentVertex s t hm := by
  simp only [SoergelGenerators.sixValentVertex]
  erw [Linear.smul_comp, Linear.comp_smul]
  rfl

/-- R2 in the scaled model: the crossings of `(s, t)` and of `(t, s)` compose to
`c_st c_ts • 𝟙`, each using its own ordered vertex once. -/
theorem SoergelGenerators.scaledModel_crossing_crossing (a b : B → k') (c : B → B → k')
    (s t : B) (hm : M s t = 2) :
    (SoergelGenerators.scaledModel P' x a b c).crossing s t hm ≫
      (SoergelGenerators.scaledModel P' x a b c).crossing t s (by rw [M.symmetric]; exact hm) =
      (c s t * c t s) • 𝟙 _ := by
  have e : ∀ (s t : B) (hm : M s t = 2),
      (SoergelGenerators.scaledModel P' x a b c).crossing s t hm =
        c s t • (SoergelGenerators.unitModel P' x).crossing s t hm := by
    intro s t hm
    simp only [SoergelGenerators.crossing]
    erw [Linear.smul_comp, Linear.comp_smul]
    rfl
  rw [e, e]
  erw [Linear.smul_comp, Linear.comp_smul, smul_smul, unitModel_crossing_crossing]
  rfl

/-- The round trip of 6-valent vertices in the scaled model: `tst → sts → tst` is
`c_st c_ts • 𝟙`, each vertex used once with its own ordered scalar. -/
theorem SoergelGenerators.scaledModel_sixValentVertex_sixValentVertex (a b : B → k')
    (c : B → B → k') (s t : B) (hm : M s t = 3) :
    (SoergelGenerators.scaledModel P' x a b c).sixValentVertex s t hm ≫
      (SoergelGenerators.scaledModel P' x a b c).sixValentVertex t s
        (by rw [M.symmetric]; exact hm) =
      (c s t * c t s) • 𝟙 _ := by
  rw [SoergelGenerators.scaledModel_sixValentVertex, SoergelGenerators.scaledModel_sixValentVertex]
  erw [Linear.smul_comp, Linear.comp_smul, smul_smul, unitModel_sixValentVertex,
    unitModel_sixValentVertex, Category.comp_id]
  rfl

end UnitModel

section EndofunctorModel

attribute [local instance] endofunctorMonoidalCategory

variable {k' : Type v} [CommRing k'] {h' : Type w} [AddCommGroup h'] [Module k' h']
  [Module.Free k' h'] [Module.Finite k' h'] (P' : M.Realization k' h') (x : h')

/-- A model of the generators in the `k`-linear monoidal category of endofunctors of
`k`-modules under composition (not symmetric): every `B_s` is the identity functor, the box `f`
is the scalar `f(x)` on the identity functor, and the dots and the trivalent and `2m_st`-valent
vertices are `0`. A box acts differently on the two sides of a functor that is not `k`-linear,
such as restriction of scalars along a ring endomorphism `σ` of `k`. -/
noncomputable def SoergelGenerators.endModel :
    P'.SoergelGenerators (ModuleCat.{v} k' ⥤ ModuleCat.{v} k') where
  obj _ := 𝟭 _
  box := (Algebra.ofId k' (End (𝟙_ (ModuleCat.{v} k' ⥤ ModuleCat.{v} k')))).comp
    (SymmetricAlgebra.lift (Module.Dual.eval k' h' x))
  startDot _ := 0
  endDot _ := 0
  merge _ := 0
  split _ := 0
  vertex _ _ _ _ := 0

/-- In the endofunctor model the left action of `f` on the functor `restrictScalars σ` is the
scalar `f(x)` acting on `N` itself: the box sits left of the functor, before `σ` is applied. -/
theorem SoergelGenerators.endModel_polyLeft_restrictScalars (σ : k' →+* k')
    (f : SymmetricAlgebra k' (Dual k' h')) (N : ModuleCat.{v} k') (n : N) :
    (((SoergelGenerators.endModel P' x).polyLeft f
      (ModuleCat.restrictScalars.{v} σ)).app N).hom n =
      (SymmetricAlgebra.lift (Module.Dual.eval k' h' x) f • n : N) :=
  rfl

/-- In the endofunctor model the right action of `f` on the functor `restrictScalars σ` is the
scalar `f(x)` acting on the restricted module, i.e. `σ(f(x))` on `N`: the box sits right of the
functor. With `polyLeft_restrictScalars` it separates the two actions when `σ(f(x)) ≠ f(x)`. -/
theorem SoergelGenerators.endModel_polyRight_restrictScalars (σ : k' →+* k')
    (f : SymmetricAlgebra k' (Dual k' h')) (N : ModuleCat.{v} k') (n : N) :
    (((SoergelGenerators.endModel P' x).polyRight f
      (ModuleCat.restrictScalars.{v} σ)).app N).hom n =
      (σ (SymmetricAlgebra.lift (Module.Dual.eval k' h' x) f) • n : N) :=
  rfl

end EndofunctorModel

section BoxUnitModel

variable {k' : Type v} [CommRing k'] {n : ℕ} {P' : M.Realization k' (Fin (n + 1) → k')}
  (v' : Fin (n + 1) → k')

/-- In the unit model at `v ∈ k^{n+1}` the box generator `x_i` acts by its value `v_i`. -/
theorem SoergelGenerators.unitModel_boxGenerator (i : Fin (n + 1)) :
    (SoergelGenerators.unitModel P' v').boxGenerator i =
      algebraMap k' (End (𝟙_ (ModuleCat.{v} k'))) (v' i) := by
  simp only [SoergelGenerators.boxGenerator, SoergelGenerators.unitModel, AlgHom.coe_comp,
    Function.comp_apply, SymmetricAlgebra.lift_ι_apply, Module.Dual.eval_apply,
    LinearMap.proj_apply, Algebra.ofId_apply]

/-- Two box generators differ at a point with different coordinates: `x_i ≠ x_j` in the unit
model at `v` when `v_i ≠ v_j`. -/
theorem SoergelGenerators.unitModel_boxGenerator_ne (i j : Fin (n + 1)) (hv : v' i ≠ v' j) :
    (SoergelGenerators.unitModel P' v').boxGenerator i ≠
      (SoergelGenerators.unitModel P' v').boxGenerator j := by
  rw [SoergelGenerators.unitModel_boxGenerator, SoergelGenerators.unitModel_boxGenerator]
  intro hij
  apply hv
  have h1 := congrArg (fun φ : End (𝟙_ (ModuleCat.{v} k')) ↦ φ.hom (1 : k')) hij
  simp only [Algebra.algebraMap_eq_smul_one, End.one_def] at h1
  exact (mul_one (v' i)).symm.trans ((h1 : v' i * 1 = v' j * 1).trans (mul_one (v' j)))

end BoxUnitModel

section BottSamelson

variable {k' : Type v} [CommRing k'] {h' : Type w} [AddCommGroup h'] [Module k' h']
  [Module.Free k' h'] [Module.Finite k' h'] (P' : M.Realization k' h')
  {W : Type*} [Group W] (cs : CoxeterSystem M W)

set_option hygiene false in
local notation "φ[" s "]" => ((Algebra.TensorProduct.map (P'.invariantSubalgebra cs s).val
  (AlgHom.id k' (SymmetricAlgebra k' (Dual k' h')))).toRingHom :
    P'.invariantSubalgebra cs s ⊗[k'] SymmetricAlgebra k' (Dual k' h') →+*
      SymmetricAlgebra k' (Dual k' h') ⊗[k'] SymmetricAlgebra k' (Dual k' h'))

set_option maxSynthPendingDepth 3 in
/-- The split followed by the dot on its right leg is the identity of `B_s`:
`(id ⊗ m_s) ∘ j_s^a = id` (Frobenius counit law, Libedinsky §5.2). -/
theorem bottSamelsonSplit_endDot (s : B) :
    P'.bottSamelsonSplit cs s ≫ (P'.bottSamelsonStep cs s).map (P'.bottSamelsonEndDot cs s) =
      𝟙 _ := by
  rw [bottSamelsonSplit, bottSamelsonEndDot]
  erw [← CategoryTheory.Functor.map_comp,
    (ModuleCat.extendRestrictScalarsAdj.{max v w} φ[s]).right_triangle_components]
  exact CategoryTheory.Functor.map_id _ _

set_option maxSynthPendingDepth 3 in
/-- The dot `m_s` sends `1 ⊗ m ∈ B_s` to `m ∈ R` (`f ⊗ g ↦ fg` at `f = 1`). -/
theorem bottSamelsonEndDot_one_tmul (s : B) (m : P'.bottSamelson cs []) :
    (P'.bottSamelsonEndDot cs s).hom
      ((ModuleCat.extendRestrictScalarsAdj.{max v w} φ[s]).unit.app
        ((ModuleCat.restrictScalars φ[s]).obj (P'.bottSamelson cs [])) m) = m := by
  rw [bottSamelsonEndDot]
  exact congrArg (fun f ↦ f.hom m)
    ((ModuleCat.extendRestrictScalarsAdj.{max v w} φ[s]).right_triangle_components
      (P'.bottSamelson cs []))

set_option maxSynthPendingDepth 3 in
/-- The split followed by the dot on its left (outer) leg is the identity of `B_s`:
`(m_s ⊗ id) ∘ j_s^a = id`, the other Frobenius counit law (Libedinsky §5.2). -/
theorem bottSamelsonSplit_counit (s : B) :
    P'.bottSamelsonSplit cs s ≫
      (ModuleCat.extendRestrictScalarsAdj.{max v w} φ[s]).counit.app (P'.bottSamelson cs [s]) =
      𝟙 _ := by
  rw [bottSamelsonSplit]
  exact (ModuleCat.extendRestrictScalarsAdj.{max v w} φ[s]).left_triangle_components _

set_option maxSynthPendingDepth 3 in
/-- The split `j_s^a` sends `1 ⊗ m ∈ B_s` to `1 ⊗ 1 ⊗ m ∈ B_s B_s` (`f ⊗ g ↦ f ⊗ 1 ⊗ g`). -/
theorem bottSamelsonSplit_one_tmul (s : B) (m : P'.bottSamelson cs []) :
    (P'.bottSamelsonSplit cs s).hom
      ((ModuleCat.extendRestrictScalarsAdj.{max v w} φ[s]).unit.app
        ((ModuleCat.restrictScalars φ[s]).obj (P'.bottSamelson cs [])) m) =
    (ModuleCat.extendRestrictScalarsAdj.{max v w} φ[s]).unit.app
      ((ModuleCat.restrictScalars φ[s]).obj (P'.bottSamelson cs [s]))
      ((ModuleCat.extendRestrictScalarsAdj.{max v w} φ[s]).unit.app
        ((ModuleCat.restrictScalars φ[s]).obj (P'.bottSamelson cs [])) m) := rfl

set_option hygiene false in
local notation "e[" s "]" => ((1 : SymmetricAlgebra k' (Dual k' h') ⊗[k']
    SymmetricAlgebra k' (Dual k' h')) ⊗ₜ[_, φ[s]] (1 : SymmetricAlgebra k' (Dual k' h')) :
      P'.bottSamelson cs [s])

set_option hygiene false in
local notation "y[" s "]" => (SymmetricAlgebra.ι k' (Dual k' h') (P'.root s) ⊗ₜ[k']
    (1 : SymmetricAlgebra k' (Dual k' h')) +
  (1 : SymmetricAlgebra k' (Dual k' h')) ⊗ₜ[k'] SymmetricAlgebra.ι k' (Dual k' h') (P'.root s))

set_option maxSynthPendingDepth 3 in
set_option backward.isDefEq.respectTransparency false in
/-- The start dot sends `1 ∈ R` to `½(α_s ⊗ 1 + 1 ⊗ α_s) ∈ B_s`. -/
theorem bottSamelsonStartDot_one [Invertible (2 : k')] (s : B) :
    (P'.bottSamelsonStartDot cs s).hom (1 : SymmetricAlgebra k' (Dual k' h')) =
      ((⅟2 : k') • y[s]) • e[s] := by
  show ((1 : SymmetricAlgebra k' (Dual k' h')) ⊗ₜ[k'] (1 : SymmetricAlgebra k' (Dual k' h')) *
    (⅟2 : k') • y[s]) • e[s] = _
  exact congrArg (fun t ↦ t • e[s]) (by rw [← Algebra.TensorProduct.one_def, one_mul])

set_option maxSynthPendingDepth 3 in
set_option backward.isDefEq.respectTransparency false in
/-- The start dot followed by the end dot is multiplication by `α_s` (the barbell). -/
theorem bottSamelsonStartDot_endDot [Invertible (2 : k')] (s : B)
    (m : SymmetricAlgebra k' (Dual k' h')) :
    (P'.bottSamelsonStartDot cs s ≫ P'.bottSamelsonEndDot cs s).hom m =
      (SymmetricAlgebra.ι k' _ (P'.root s) * m : SymmetricAlgebra k' (Dual k' h')) := by
  have h1 : (P'.bottSamelsonEndDot cs s).hom e[s] = (1 : SymmetricAlgebra k' (Dual k' h')) :=
    bottSamelsonEndDot_one_tmul P' cs s (1 : SymmetricAlgebra k' (Dual k' h'))
  have h2 : (P'.bottSamelsonStartDot cs s ≫ P'.bottSamelsonEndDot cs s).hom m =
      (m ⊗ₜ[k'] (1 : SymmetricAlgebra k' (Dual k' h')) * (⅟2 : k') • y[s]) •
        (P'.bottSamelsonEndDot cs s).hom e[s] :=
    (P'.bottSamelsonEndDot cs s).hom.map_smul
      (m ⊗ₜ[k'] (1 : SymmetricAlgebra k' (Dual k' h')) * (⅟2 : k') • y[s]) e[s]
  refine h2.trans ?_
  rw [h1]
  change Algebra.TensorProduct.lmul' k' (m ⊗ₜ[k'] (1 : SymmetricAlgebra k' (Dual k' h')) *
    (⅟2 : k') • y[s]) * (1 : SymmetricAlgebra k' (Dual k' h')) = _
  rw [mul_one, map_mul, map_smul, map_add, Algebra.TensorProduct.lmul'_apply_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.lmul'_apply_tmul, mul_one,
    mul_one, one_mul, ← two_smul k', smul_smul, invOf_mul_self, one_smul, mul_comm]

set_option maxSynthPendingDepth 3 in
set_option backward.isDefEq.respectTransparency false in
/-- Libedinsky's `m_s^a` sends `1 ∈ R` to `α_s ⊗ 1 + 1 ⊗ α_s ∈ B_s` (no `½`). -/
theorem bottSamelsonRootDot_one [Invertible (2 : k')] (s : B) :
    (P'.bottSamelsonRootDot cs s).hom (1 : SymmetricAlgebra k' (Dual k' h')) = y[s] • e[s] := by
  show ((1 : SymmetricAlgebra k' (Dual k' h')) ⊗ₜ[k'] (1 : SymmetricAlgebra k' (Dual k' h')) *
    y[s]) • e[s] = _
  exact congrArg (fun t ↦ t • e[s]) (by rw [← Algebra.TensorProduct.one_def, one_mul])

set_option maxSynthPendingDepth 3 in
set_option backward.isDefEq.respectTransparency false in
/-- `m_s ∘ m_s^a` is multiplication by `2α_s` (Libedinsky's normalisation). -/
theorem bottSamelsonRootDot_endDot [Invertible (2 : k')] (s : B)
    (m : SymmetricAlgebra k' (Dual k' h')) :
    (P'.bottSamelsonRootDot cs s ≫ P'.bottSamelsonEndDot cs s).hom m =
      ((SymmetricAlgebra.ι k' _ (P'.root s) + SymmetricAlgebra.ι k' _ (P'.root s)) * m :
        SymmetricAlgebra k' (Dual k' h')) := by
  have h1 : (P'.bottSamelsonEndDot cs s).hom e[s] = (1 : SymmetricAlgebra k' (Dual k' h')) :=
    bottSamelsonEndDot_one_tmul P' cs s (1 : SymmetricAlgebra k' (Dual k' h'))
  have h2 : (P'.bottSamelsonRootDot cs s ≫ P'.bottSamelsonEndDot cs s).hom m =
      (m ⊗ₜ[k'] (1 : SymmetricAlgebra k' (Dual k' h')) * y[s]) •
        (P'.bottSamelsonEndDot cs s).hom e[s] :=
    (P'.bottSamelsonEndDot cs s).hom.map_smul
      (m ⊗ₜ[k'] (1 : SymmetricAlgebra k' (Dual k' h')) * y[s]) e[s]
  refine h2.trans ?_
  rw [h1]
  change Algebra.TensorProduct.lmul' k' (m ⊗ₜ[k'] (1 : SymmetricAlgebra k' (Dual k' h')) *
    y[s]) * (1 : SymmetricAlgebra k' (Dual k' h')) = _
  rw [mul_one, map_mul, map_add, Algebra.TensorProduct.lmul'_apply_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.lmul'_apply_tmul, mul_one,
    mul_one, one_mul, mul_comm]

end BottSamelson

end CoxeterMatrix.Realization

namespace QuadraticMap

/-- On the zero space every form is `(-1)^{m/2}`-definite, for every `m` (odd or even). -/
theorem isSignDefinite_of_subsingleton {R V : Type*} [CommRing R] [PartialOrder R]
    [AddCommGroup V] [Module R V] [Subsingleton V] (Q : QuadraticMap R V R) (m : ℤ) :
    Q.IsSignDefinite m :=
  ⟨fun _ x hx ↦ absurd (Subsingleton.elim x 0) hx, fun _ v ↦ Subsingleton.elim v 0⟩

/-- For odd `m` a nonzero space is never `(-1)^{m/2}`-definite, even for `x²` on `ℤ`. -/
theorem not_sq_isSignDefinite_one : ¬ (sq : QuadraticMap ℤ ℤ ℤ).IsSignDefinite 1 :=
  fun h ↦ one_ne_zero (h.2 odd_one 1)

/-- `-x²` on `ℤ` is `(-1)^{2/2}`-definite (`(-1) · (-x²) = x² > 0`). -/
theorem neg_sq_isSignDefinite_two : (-sq : QuadraticMap ℤ ℤ ℤ).IsSignDefinite 2 := by
  refine ⟨fun _ x hx ↦ ?_, fun h ↦ by rw [Int.odd_iff] at h; omega⟩
  simpa only [Int.reduceNeg, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    EuclideanDomain.div_self, isUnit_one, Int.natAbs_of_isUnit, pow_one, smul_neg, neg_smul,
    one_smul, neg_neg, sq_apply, mul_self_pos] using hx

/-- `x²` on `ℤ` is not `(-1)^{2/2}`-definite (it is positive, the sign asks for negative). -/
theorem not_sq_isSignDefinite_two : ¬ (sq : QuadraticMap ℤ ℤ ℤ).IsSignDefinite 2 := by
  intro h
  have h1 := h.1 even_two 1 one_ne_zero
  simp only [Int.reduceNeg, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    EuclideanDomain.div_self, isUnit_one, Int.natAbs_of_isUnit, pow_one, neg_smul, one_smul,
    neg_apply, sq_apply, mul_one, Int.neg_pos, Int.reduceLT] at h1

end QuadraticMap
