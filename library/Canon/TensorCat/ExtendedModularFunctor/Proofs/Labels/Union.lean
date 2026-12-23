/-
Extended spaces of a disjoint union of sets of circles.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Space
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Extended spaces of a disjoint union

When the space of a simple labelling of a disjoint union of index sets is the tensor product of
those of its parts, the same holds for the extended spaces: a pair of families of multilinear
maps gives the family of their products.

## Main results

* `BordismPresentation.ModularFunctor.Labels.bijective_tensor_pi`: the tensor product of two
  finite products.
* `BordismPresentation.ModularFunctor.Labels.Ext.unionEquiv`: the isomorphism.
-/

universe v u w

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory TensorCat
open scoped TensorProduct

noncomputable section

namespace BordismPresentation.ModularFunctor.Labels

/-- Isomorphisms of the products of the factors identify the tensor product of two finite
products with the product. -/
theorem bijective_tensor_pi {α β γ : Type*} [Finite α] [Finite β] (f : γ ≃ α × β)
    {A : α → Type w} {B : β → Type w} {Z : γ → Type w} [∀ a, AddCommGroup (A a)]
    [∀ a, Module ℂ (A a)] [∀ b, AddCommGroup (B b)] [∀ b, Module ℂ (B b)]
    [∀ k, AddCommGroup (Z k)] [∀ k, Module ℂ (Z k)]
    (u : ∀ k, A (f k).1 ⊗[ℂ] B (f k).2 ≃ₗ[ℂ] Z k) :
    Function.Bijective (LinearMap.pi fun k => (u k).toLinearMap ∘ₗ
      TensorProduct.map (LinearMap.proj (f k).1 : (∀ a, A a) →ₗ[ℂ] _)
        (LinearMap.proj (f k).2 : (∀ b, B b) →ₗ[ℂ] _)) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofEquiv _ f.symm
  set L := LinearMap.pi fun k => (u k).toLinearMap ∘ₗ
    TensorProduct.map (LinearMap.proj (f k).1 : (∀ a, A a) →ₗ[ℂ] _)
      (LinearMap.proj (f k).2 : (∀ b, B b) →ₗ[ℂ] _)
  let M : (∀ k, Z k) →ₗ[ℂ] (∀ a, A a) ⊗[ℂ] (∀ b, B b) :=
    ∑ k, TensorProduct.map (LinearMap.single ℂ A (f k).1) (LinearMap.single ℂ B (f k).2) ∘ₗ
      (u k).symm.toLinearMap ∘ₗ LinearMap.proj k
  have hLM : ∀ y, L (M y) = y := fun y => by
    funext k
    simp only [L, M, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.coe_sum,
      Finset.sum_apply, map_sum]
    rw [Finset.sum_eq_single k]
    · rw [← LinearMap.comp_apply (TensorProduct.map (LinearMap.proj (f k).1)
        (LinearMap.proj (f k).2)), ← TensorProduct.map_comp, LinearMap.proj_comp_single_same,
        LinearMap.proj_comp_single_same, TensorProduct.map_id]
      simp
    · intro k' _ hk
      have hne : f k' ≠ f k := fun h => hk (f.injective h)
      rw [← LinearMap.comp_apply (TensorProduct.map (LinearMap.proj (f k).1)
        (LinearMap.proj (f k).2)), ← TensorProduct.map_comp]
      rcases Prod.ext_iff.not.1 hne |> not_and_or.1 with h | h
      · rw [LinearMap.proj_comp_single_ne _ _ _ _ (Ne.symm h), TensorProduct.map_zero_left]
        simp
      · rw [LinearMap.proj_comp_single_ne _ _ _ _ (Ne.symm h), TensorProduct.map_zero_right]
        simp
    · simp
  have hML : M ∘ₗ L = LinearMap.id := by
    refine TensorProduct.ext' fun x y => ?_
    simp only [L, M, LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.pi_apply, LinearMap.proj_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.id_apply]
    refine (f.sum_comp fun p : α × β =>
      LinearMap.single ℂ A p.1 (x p.1) ⊗ₜ[ℂ] LinearMap.single ℂ B p.2 (y p.2)).trans ?_
    simp only [Fintype.sum_prod_type, ← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul,
      LinearMap.coe_single, Finset.univ_sum_single]
  refine ⟨fun a b h => ?_, fun y => ⟨M y, hLM y⟩⟩
  exact (LinearMap.congr_fun hML a).symm.trans
    ((congrArg M h).trans (LinearMap.congr_fun hML b))

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]

namespace Ext

/-- The values of an element at equal labellings and equal morphisms agree. -/
theorem eval_congr {ι : Type} {V : (ι → SimpleClass C) → FGModuleCat.{0} ℂ} {l : ι → C}
    (F : Ext V l) {lab lab' : ι → SimpleClass C} (h : lab = lab')
    {φ : ∀ i, l i ⟶ (lab i).out} {φ' : ∀ i, l i ⟶ (lab' i).out}
    (hφ : ∀ i, φ i ≫ eqToHom (congrArg SimpleClass.out (congrFun h i)) = φ' i) :
    congrLab V h (F lab φ) = F lab' φ' := by
  subst h
  rw [show φ = φ' from funext fun i => by simpa using hφ i]
  rfl

variable {ιX ιS ιT : Type} {VX : (ιX → SimpleClass C) → FGModuleCat.{0} ℂ}
  {VS : (ιS → SimpleClass C) → FGModuleCat.{0} ℂ}
  {VT : (ιT → SimpleClass C) → FGModuleCat.{0} ℂ} (e : ιX ≃ ιS ⊕ ιT)
  (u : ∀ a b, VX (Sum.elim a b ∘ e) ≃ₗ[ℂ] VS a ⊗[ℂ] VT b) (lS : ιS → C) (lT : ιT → C)

omit [Linear ℂ C] in
/-- A simple labelling of a disjoint union is made of those of its parts. -/
theorem elim_restrict (lab : ιX → SimpleClass C) :
    Sum.elim (fun i => lab (e.symm (.inl i))) (fun j => lab (e.symm (.inr j))) ∘ e = lab :=
  funext fun k => by
    show Sum.elim _ _ (e k) = lab k
    rcases h : e k with i | j <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
      exact congrArg lab (e.symm_apply_eq.2 h.symm)

omit [Preadditive C] [Linear ℂ C] in
/-- Two identifications in opposite directions cancel. -/
theorem eqToHom_cancel {X X' Y : C} (p : X = X') (q : X' = X) (f : X ⟶ Y) :
    eqToHom p ≫ eqToHom q ≫ f = f := by
  subst p
  simp

omit [Linear ℂ C] in
/-- The morphisms at the circles of the first part. -/
def restrictLeft (lab : ιX → SimpleClass C) (φ : ∀ k, Sum.elim lS lT (e k) ⟶ (lab k).out)
    (i : ιS) : lS i ⟶ (lab (e.symm (.inl i))).out :=
  eqToHom (by simp) ≫ φ (e.symm (.inl i))

omit [Linear ℂ C] in
/-- The morphisms at the circles of the second part. -/
def restrictRight (lab : ιX → SimpleClass C) (φ : ∀ k, Sum.elim lS lT (e k) ⟶ (lab k).out)
    (j : ιT) : lT j ⟶ (lab (e.symm (.inr j))).out :=
  eqToHom (by simp) ≫ φ (e.symm (.inr j))

/-- The product of two elements at a labelling, bilinearly. -/
def tensorValue (lab : ιX → SimpleClass C) (φ : ∀ k, Sum.elim lS lT (e k) ⟶ (lab k).out) :
    Ext VS lS ⊗[ℂ] Ext VT lT →ₗ[ℂ] VX lab :=
  (congrLab VX (elim_restrict e lab)).toLinearMap ∘ₗ (u _ _).symm.toLinearMap ∘ₗ
    TensorProduct.map
      { toFun := fun F => F _ (restrictLeft e lS lT lab φ)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      { toFun := fun G => G _ (restrictRight e lS lT lab φ)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }

/-- The value of a product. -/
theorem tensorValue_tmul (lab : ιX → SimpleClass C)
    (φ : ∀ k, Sum.elim lS lT (e k) ⟶ (lab k).out) (F : Ext VS lS) (G : Ext VT lT) :
    tensorValue e u lS lT lab φ (F ⊗ₜ G) = congrLab VX (elim_restrict e lab)
      ((u _ _).symm (F _ (restrictLeft e lS lT lab φ) ⊗ₜ G _ (restrictRight e lS lT lab φ))) :=
  rfl

section

variable [DecidableEq ιX] [DecidableEq ιS] [DecidableEq ιT]

omit [Linear ℂ C] [DecidableEq ιT] in
/-- Changing a morphism of the first part changes the restriction there alone. -/
theorem restrict_update_left (lab : ιX → SimpleClass C)
    (φ : ∀ k, Sum.elim lS lT (e k) ⟶ (lab k).out) (i : ιS)
    (v : Sum.elim lS lT (e (e.symm (.inl i))) ⟶ (lab (e.symm (.inl i))).out) :
    restrictLeft e lS lT lab (Function.update φ (e.symm (.inl i)) v) =
        Function.update (restrictLeft e lS lT lab φ) i (eqToHom (by simp) ≫ v) ∧
      restrictRight e lS lT lab (Function.update φ (e.symm (.inl i)) v) =
        restrictRight e lS lT lab φ := by
  refine ⟨funext fun i' => ?_, funext fun j => ?_⟩
  · by_cases h : i' = i
    · subst h; simp [restrictLeft]
    · rw [Function.update_of_ne h]
      simp only [restrictLeft]
      rw [Function.update_of_ne (by simpa using h)]
  · simp only [restrictRight]
    rw [Function.update_of_ne (by simp)]

omit [Linear ℂ C] [DecidableEq ιS] in
/-- Changing a morphism of the second part changes the restriction there alone. -/
theorem restrict_update_right (lab : ιX → SimpleClass C)
    (φ : ∀ k, Sum.elim lS lT (e k) ⟶ (lab k).out) (j : ιT)
    (v : Sum.elim lS lT (e (e.symm (.inr j))) ⟶ (lab (e.symm (.inr j))).out) :
    restrictLeft e lS lT lab (Function.update φ (e.symm (.inr j)) v) =
        restrictLeft e lS lT lab φ ∧
      restrictRight e lS lT lab (Function.update φ (e.symm (.inr j)) v) =
        Function.update (restrictRight e lS lT lab φ) j (eqToHom (by simp) ≫ v) := by
  refine ⟨funext fun i => ?_, funext fun j' => ?_⟩
  · simp only [restrictLeft]
    rw [Function.update_of_ne (by simp)]
  · by_cases h : j' = j
    · subst h; simp [restrictRight]
    · rw [Function.update_of_ne h]
      simp only [restrictRight]
      rw [Function.update_of_ne (by simpa using h)]

end

/-- The product of two elements as a linear map. -/
def ofTensor : Ext VS lS ⊗[ℂ] Ext VT lT →ₗ[ℂ] Ext VX fun k => Sum.elim lS lT (e k) where
  toFun z lab :=
    { toFun := fun φ => tensorValue e u lS lT lab φ z
      map_update_add' := fun φ k a b => by
        classical
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add z z' hz hz' =>
          simp only [map_add, hz, hz']
          abel
        | tmul F G =>
          obtain ⟨s, rfl⟩ := e.symm.surjective k
          rcases s with i | j
          · simp only [tensorValue_tmul, (restrict_update_left e lS lT lab φ i _).1,
              (restrict_update_left e lS lT lab φ i _).2, Preadditive.comp_add,
              MultilinearMap.map_update_add, TensorProduct.add_tmul, map_add]
          · simp only [tensorValue_tmul, (restrict_update_right e lS lT lab φ j _).1,
              (restrict_update_right e lS lT lab φ j _).2, Preadditive.comp_add,
              MultilinearMap.map_update_add, TensorProduct.tmul_add, map_add]
      map_update_smul' := fun φ k c a => by
        classical
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add z z' hz hz' => simp only [map_add, hz, hz', smul_add]
        | tmul F G =>
          obtain ⟨s, rfl⟩ := e.symm.surjective k
          rcases s with i | j
          · simp only [tensorValue_tmul, (restrict_update_left e lS lT lab φ i _).1,
              (restrict_update_left e lS lT lab φ i _).2, Linear.comp_smul,
              MultilinearMap.map_update_smul, ← TensorProduct.smul_tmul', map_smul]
          · simp only [tensorValue_tmul, (restrict_update_right e lS lT lab φ j _).1,
              (restrict_update_right e lS lT lab φ j _).2, Linear.comp_smul,
              MultilinearMap.map_update_smul, TensorProduct.tmul_smul, map_smul] }
  map_add' z z' := funext fun lab => MultilinearMap.ext fun φ =>
    map_add (tensorValue e u lS lT lab φ) z z'
  map_smul' c z := funext fun lab => MultilinearMap.ext fun φ =>
    map_smul (tensorValue e u lS lT lab φ) c z

/-- The values of a product. -/
theorem ofTensor_tmul (F : Ext VS lS) (G : Ext VT lT) (lab : ιX → SimpleClass C)
    (φ : ∀ k, Sum.elim lS lT (e k) ⟶ (lab k).out) :
    ofTensor e u lS lT (F ⊗ₜ G) lab φ = congrLab VX (elim_restrict e lab)
      ((u _ _).symm (F _ (restrictLeft e lS lT lab φ) ⊗ₜ G _ (restrictRight e lS lT lab φ))) :=
  rfl

variable {lS lT}
  (DS : ∀ i, Decomposition (fun a : SimpleClass C => a.out) (lS i))
  (DT : ∀ j, Decomposition (fun a : SimpleClass C => a.out) (lT j))

/-- The decompositions at the circles of both parts. -/
def elimDecomposition :
    ∀ s, Decomposition (fun a : SimpleClass C => a.out) (Sum.elim lS lT s)
  | .inl i => DS i
  | .inr j => DT j

/-- Summands at all circles are summands at those of both parts. -/
def coordSplit : Coord (fun k => elimDecomposition DS DT (e k)) ≃ Coord DS × Coord DT :=
  (e.piCongrLeft fun s => Fin (elimDecomposition DS DT s).n).trans
    (Equiv.sumPiEquivProdPi fun s => Fin (elimDecomposition DS DT s).n)

omit [Linear ℂ C] in
/-- Summands at equal circles have equal classes and projections. -/
theorem summand_congr {s s' : ιS ⊕ ιT} (h : s = s') (c : Fin (elimDecomposition DS DT s).n) :
    ∃ hi : (elimDecomposition DS DT s).idx c = (elimDecomposition DS DT s').idx (h ▸ c),
      (elimDecomposition DS DT s).π c ≫ eqToHom (congrArg SimpleClass.out hi) =
        eqToHom (congrArg (Sum.elim lS lT) h) ≫ (elimDecomposition DS DT s').π (h ▸ c) := by
  subst h
  exact ⟨rfl, by simp⟩

variable [MonoidalCategory C] [IsFusion ℂ C] [Fintype ιX] [Fintype ιS] [Fintype ιT]

omit [MonoidalCategory C] [IsFusion ℂ C] [Fintype ιX] [Fintype ιS] [Fintype ιT] in
/-- The coordinates of a product are the products of the coordinates. -/
theorem evalCoord_ofTensor (F : Ext VS lS) (G : Ext VT lT)
    (c : Coord fun k => elimDecomposition DS DT (e k)) :
    ∃ h : Sum.elim (coordLab DS (coordSplit e DS DT c).1)
          (coordLab DT (coordSplit e DS DT c).2) ∘ e =
        coordLab (fun k => elimDecomposition DS DT (e k)) c,
      evalCoord VX (fun k => elimDecomposition DS DT (e k)) (ofTensor e u lS lT (F ⊗ₜ G)) c =
        congrLab VX h ((u _ _).symm (evalCoord VS DS F (coordSplit e DS DT c).1 ⊗ₜ
          evalCoord VT DT G (coordSplit e DS DT c).2)) := by
  set cS := (coordSplit e DS DT c).1 with hcS
  set cT := (coordSplit e DS DT c).2 with hcT
  set lab := coordLab (fun k => elimDecomposition DS DT (e k)) c with hlab
  have hS := fun i => summand_congr DS DT (e.apply_symm_apply (.inl i)) (c (e.symm (.inl i)))
  have hT := fun j => summand_congr DS DT (e.apply_symm_apply (.inr j)) (c (e.symm (.inr j)))
  have ha : (fun i => lab (e.symm (.inl i))) = coordLab DS cS := funext fun i => (hS i).1
  have hb : (fun j => lab (e.symm (.inr j))) = coordLab DT cT := funext fun j => (hT j).1
  have hab : Sum.elim (coordLab DS cS) (coordLab DT cT) ∘ e = lab := by
    rw [← ha, ← hb]
    exact elim_restrict e lab
  refine ⟨hab, ?_⟩
  have hF : congrLab VS ha (F _ (restrictLeft e lS lT lab fun k =>
      (elimDecomposition DS DT (e k)).π (c k))) = evalCoord VS DS F cS :=
    eval_congr F ha fun i => by
      obtain ⟨_, hπ⟩ := hS i
      simp only [restrictLeft, Category.assoc]
      refine (congrArg (eqToHom _ ≫ ·) hπ).trans ?_
      exact eqToHom_cancel _ _ _
  have hG : congrLab VT hb (G _ (restrictRight e lS lT lab fun k =>
      (elimDecomposition DS DT (e k)).π (c k))) = evalCoord VT DT G cT :=
    eval_congr G hb fun j => by
      obtain ⟨_, hπ⟩ := hT j
      simp only [restrictRight, Category.assoc]
      refine (congrArg (eqToHom _ ≫ ·) hπ).trans ?_
      exact eqToHom_cancel _ _ _
  rw [evalCoord_apply, ofTensor_tmul, ← hF, ← hG]
  clear hF hG
  generalize coordLab DS cS = a at ha hab ⊢
  generalize coordLab DT cT = b at hb hab ⊢
  subst ha hb
  rfl

/-- The product of extended spaces of the parts is that of the disjoint union. -/
theorem ofTensor_bijective (lS : ιS → C) (lT : ιT → C) :
    Function.Bijective (ofTensor e u lS lT) := by
  classical
  have DS := fun i => (nonempty_decomposition (lS i)).some
  have DT := fun j => (nonempty_decomposition (lT j)).some
  have hh : ∀ c : Coord fun k => elimDecomposition DS DT (e k),
      Sum.elim (coordLab DS (coordSplit e DS DT c).1)
          (coordLab DT (coordSplit e DS DT c).2) ∘ e =
        coordLab (fun k => elimDecomposition DS DT (e k)) c := fun c =>
    (evalCoord_ofTensor e u DS DT (0 : Ext VS lS) (0 : Ext VT lT) c).1
  let L := LinearMap.pi fun c : Coord fun k => elimDecomposition DS DT (e k) =>
    ((u _ _).symm.trans (congrLab VX (hh c))).toLinearMap ∘ₗ
      TensorProduct.map
        (LinearMap.proj (coordSplit e DS DT c).1 : (∀ a, VS (coordLab DS a)) →ₗ[ℂ] _)
        (LinearMap.proj (coordSplit e DS DT c).2 : (∀ b, VT (coordLab DT b)) →ₗ[ℂ] _)
  have hsq : (evalCoord VX fun k => elimDecomposition DS DT (e k)) ∘ₗ ofTensor e u lS lT =
      L ∘ₗ (TensorProduct.congr (coordEquiv VS DS) (coordEquiv VT DT)).toLinearMap := by
    refine TensorProduct.ext' fun F G => funext fun c => ?_
    exact (evalCoord_ofTensor e u DS DT F G c).2
  have hL : Function.Bijective L := bijective_tensor_pi (coordSplit e DS DT) _
  refine (Function.Bijective.of_comp_iff' (coordEquiv VX
    fun k => elimDecomposition DS DT (e k)).bijective _).1 ?_
  show Function.Bijective ((evalCoord VX _) ∘ₗ ofTensor e u lS lT)
  rw [hsq]
  exact hL.comp (LinearEquiv.bijective _)

/-- The extended space of a disjoint union is the tensor product. -/
def unionEquiv (lS : ιS → C) (lT : ιT → C) :
    Ext VX (fun k => Sum.elim lS lT (e k)) ≃ₗ[ℂ] Ext VS lS ⊗[ℂ] Ext VT lT :=
  (LinearEquiv.ofBijective (ofTensor e u lS lT) (ofTensor_bijective e u lS lT)).symm

omit [Fintype ιX] [Fintype ιS] [Fintype ιT] [MonoidalCategory C] [IsFusion ℂ C] in
/-- Morphisms of labels act on products factor by factor. -/
theorem map_ofTensor {lS lS' : ιS → C} {lT lT' : ιT → C} (η : ∀ i, lS i ⟶ lS' i)
    (ξ : ∀ j, lT j ⟶ lT' j)
    (ζ : ∀ k, Sum.elim lS lT (e k) ⟶ Sum.elim lS' lT' (e k))
    (hl : ∀ i, eqToHom (by simp) ≫ ζ (e.symm (.inl i)) = η i ≫ eqToHom (by simp))
    (hr : ∀ j, eqToHom (by simp) ≫ ζ (e.symm (.inr j)) = ξ j ≫ eqToHom (by simp))
    (z : Ext VS lS ⊗[ℂ] Ext VT lT) :
    map ζ (ofTensor e u lS lT z) = ofTensor e u lS' lT' (TensorProduct.map (map η) (map ξ) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul F G =>
    refine funext fun lab => MultilinearMap.ext fun φ => ?_
    rw [map_apply, ofTensor_tmul, TensorProduct.map_tmul, ofTensor_tmul, map_apply, map_apply]
    have h1 : restrictLeft e lS lT lab (fun k => ζ k ≫ φ k) =
        fun i => η i ≫ restrictLeft e lS' lT' lab φ i := funext fun i => by
      simp only [restrictLeft]
      rw [← Category.assoc, hl, Category.assoc]
    have h2 : restrictRight e lS lT lab (fun k => ζ k ≫ φ k) =
        fun j => ξ j ≫ restrictRight e lS' lT' lab φ j := funext fun j => by
      simp only [restrictRight]
      rw [← Category.assoc, hr, Category.assoc]
    rw [h1, h2]

end Ext

end BordismPresentation.ModularFunctor.Labels

end
