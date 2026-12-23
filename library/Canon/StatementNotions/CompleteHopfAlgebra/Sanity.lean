import Canon.Lemmas.StatementNotions.CompleteHopf.Existence
import Canon.Lemmas.StatementNotions.CompleteHopf.FreeGroup
import Canon.Lemmas.StatementNotions.CompleteHopf.Functions
import Canon.Lemmas.StatementNotions.CompleteHopf.GroupAlgebra
import Canon.Lemmas.StatementNotions.CompleteHopf.Properties
import Canon.Lemmas.StatementNotions.CompleteHopf.Transport
import Canon.StatementNotions.CompleteHopfAlgebra
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Polynomial.Degree.Units

/-!
# Tests for complete Hopf algebras

* Every filtered Hopf algebra has a completion that is a complete Hopf algebra.
* The completed group algebra is a complete Hopf algebra, with an involutive antipode and with the
  kernel of the counit as the first step of its filtration.
* With the discrete filtration a complete Hopf algebra is a Hopf algebra.  In particular the
  functions on a finite set with an operation form one exactly if the set is a group.
* A complete Hopf algebra is complete: only zero lies in every step of the filtration, every
  coherent sequence has a limit, and `1 - x` is invertible for `x` of positive order.  So
  polynomials, with the variable of positive order, do not form one.
* The laws are not void: tensors that agree with the values of the comultiplication to a given order
  exist.
* The counit and the antipode are determined by the comultiplication, and have the usual values on
  group-like and on primitive elements.
* Isomorphisms compose, have inverses and preserve orders.  Isomorphisms of groups give isomorphisms
  of the completed group algebras, and for the functions on finite groups the isomorphisms come from
  those of the groups.
* The completed group algebra of a free group is isomorphic to the series in non-commuting
  variables.
-/

noncomputable section

open GoldmanTuraev Group
open scoped TensorProduct

universe u

namespace StatementNotions.CompleteHopfAlgebraSanity

/-- **The completion of a filtered Hopf algebra** `H` is a complete Hopf algebra, with the completed
comultiplication, counit and antipode.  Here `A` is the inverse limit of the quotients `H ⧸ E m`,
and `f` is the map from `H` to it. -/
theorem exists_completion {k : Type*} {H : Type u} [CommRing k] [Ring H] [HopfAlgebra k H]
    {E : ℕ → Submodule k H} (hE : E 0 = ⊤) (hE' : Antitone E)
    (hmul : ∀ {i j x y}, x ∈ E i → y ∈ E j → x * y ∈ E (i + j))
    (hΔ : ∀ {m x}, x ∈ E m → Coalgebra.comul (R := k) x ∈ tensorFiltration E E m)
    (hε : ∀ {x}, x ∈ E 1 → Coalgebra.counit (R := k) x = 0)
    (hS : ∀ {m x}, x ∈ E m → HopfAlgebra.antipode k x ∈ E m) :
    ∃ (A A₂ : Type u) (_ : Ring A) (_ : Algebra k A) (_ : Ring A₂) (_ : Algebra k A₂)
      (F : ℕ → Submodule k A) (F₂ : ℕ → Submodule k A₂) (l r Δ : A →ₐ[k] A₂)
      (T : CompleteHopfAlgebra F F₂ l r Δ) (f : H →ₐ[k] A), (∃ e : A ≃ₗ[k] filtrationCompletion E,
        (∀ x, e (f x) = filtrationCompletion.of E x) ∧
          ∀ m, (F m).map e.toLinearMap = filtrationCompletion.filtration E m) ∧
        ∀ x, Δ (f x) = tensorLift l r (TensorProduct.map f.toLinearMap f.toLinearMap
            (Coalgebra.comul x)) ∧ T.counit (f x) = Coalgebra.counit x ∧
          T.antipode (f x) = f (HopfAlgebra.antipode k x) :=
  exists_completeHopfAlgebra_completion hE hE' hmul hΔ hε hS

/-- The tensor product of discrete filtrations is discrete. -/
theorem tensorFiltration_discrete {k M N : Type*} [CommRing k] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] :
    tensorFiltration (fun m => if m = 0 then ⊤ else (⊥ : Submodule k M))
      (fun m => if m = 0 then ⊤ else (⊥ : Submodule k N)) = fun m => if m = 0 then ⊤ else ⊥ :=
  funext iSup_map₂_discrete

section Functions

variable {k X : Type*} [Field k] [Finite X] {μ : X → X → X} {l r Δ : (X → k) →ₐ[k] (X × X → k)}

/-- **Functions on a finite set.**  With the discrete filtration, the functions on a finite set
with the comultiplication `f ↦ ((x, y) ↦ f (x * y))` of an operation form a complete Hopf algebra
exactly if the operation is that of a group. -/
theorem functions_iff (hl : ∀ f p, l f p = f p.1) (hr : ∀ f p, r f p = f p.2)
    (hΔ : ∀ f p, Δ f p = f (μ p.1 p.2)) :
    Nonempty (CompleteHopfAlgebra (fun m => if m = 0 then ⊤ else ⊥)
        (fun m => if m = 0 then ⊤ else ⊥) l r Δ) ↔
      ∃ _ : Group X, ∀ x y, x * y = μ x y := by
  classical
  have := Fintype.ofFinite X
  constructor
  · rintro ⟨H⟩
    obtain ⟨e, he⟩ := H.counit.eq_piEvalAlgHom
    have hbij : Function.Bijective (tensorLift l r) := bijective_mul'_map hl hr
    have happ : ∀ t p, tensorLift l r t p = evalPair p.1 p.2 t := mul'_map_apply hl hr
    have hsep : ∀ x y : X, (∀ f : X → k, f x = f y) → x = y := fun x y h => by
      have h1 := h (Pi.single y 1)
      rw [Pi.single_eq_same] at h1
      exact of_not_not fun hne => one_ne_zero (h1.symm.trans (Pi.single_eq_of_ne hne 1))
    have hmem : ∀ {f : X → k} {t}, tensorLift l r t = Δ f → Δ f - tensorLift l r t ∈
        if 1 = 0 then ⊤ else (⊥ : Submodule k (X × X → k)) := fun h => by
      rw [h, sub_self]
      exact zero_mem _
    have hassoc : ∀ x y z, μ (μ x y) z = μ x (μ y z) := fun x y z => hsep _ _ fun f => by
      obtain ⟨t, ht⟩ := hbij.2 (Δ f)
      obtain ⟨s, hs⟩ := LinearMap.lTensor_surjective (X → k) hbij.2
        (Δ.toLinearMap.lTensor (X → k) t)
      have h := H.coassoc 1 f t s (hmem ht) (by rw [hs, sub_self]; exact zero_mem _)
      rw [tensorFiltration_discrete] at h
      have h' := sub_eq_zero.1 ((Submodule.mem_bot k).1 h)
      have h1 := congrArg (evalPair (x, y) z) h'
      rw [evalPair_rTensor fun g => hΔ g (x, y)] at h1
      have h2 := h1.trans ((evalPair_assoc hl hr x y z s).trans (congrArg (evalPair x (y, z)) hs))
      rw [evalPair_lTensor fun g => hΔ g (y, z), ← happ t (_, z), ← happ t (x, _), ht, hΔ, hΔ] at h2
      exact h2
    have hone : ∀ x, μ e x = x := fun x => hsep _ _ fun f => by
      obtain ⟨t, ht⟩ := hbij.2 (Δ f)
      have h := sub_eq_zero.1 ((Submodule.mem_bot k).1 (H.counit_left 1 f t (hmem ht)))
      have h1 := congrFun h x
      rw [lid_rTensor_apply (fun g => by rw [he]; rfl) t x, ← happ t (e, x), ht, hΔ] at h1
      exact h1
    have hinv : ∀ x, ∃ y, μ y x = e := fun x => by
      obtain ⟨t, ht⟩ := hbij.2 (Δ (Pi.single e 1))
      have h := sub_eq_zero.1 ((Submodule.mem_bot k).1 (H.antipode_left 1 _ t (hmem ht)))
      have h1 := congrFun h x
      rw [mul'_rTensor_eq_sum, he] at h1
      have h2 : ∑ y, H.antipode (Pi.single y 1) x * evalPair y x t ≠ 0 := by
        rw [h1]
        simp
      obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
      refine ⟨y, of_not_not fun hne => hy ?_⟩
      rw [← happ t (y, x), ht, hΔ, Pi.single_eq_of_ne hne, mul_zero]
    choose ι hι using hinv
    let _ : Mul X := ⟨μ⟩
    let _ : One X := ⟨e⟩
    let _ : Inv X := ⟨ι⟩
    exact ⟨Group.ofLeftAxioms hassoc hone hι, fun _ _ => rfl⟩
  · rintro ⟨_, hμ⟩
    exact ⟨{
      counit := Pi.evalAlgHom k _ 1
      antipode := LinearMap.funLeft k k (·⁻¹)
      filtration_zero := if_pos rfl
      antitone := antitone_discrete
      mul_mem := mul_mem_discrete
      complete := isCompletion_id_iff.1 (isCompletion_discrete Function.bijective_id)
      commute := fun x y => mul_comm _ _
      square_mul_mem := mul_mem_discrete
      square := by
        rw [tensorFiltration_discrete]
        exact isCompletion_discrete (bijective_mul'_map hl hr)
      comul_mem := mem_discrete_of_imp fun h => by rw [h, map_zero]
      counit_eq_zero := fun {x} hx => by
        rw [if_neg one_ne_zero, Submodule.mem_bot] at hx
        rw [hx, map_zero]
      antipode_mem := mem_discrete_of_imp fun h => by rw [h, map_zero]
      coassoc := fun m f t s ht hs => by
        rw [tensorFiltration_discrete] at hs ⊢
        exact functions_coassoc_discrete hl hr hΔ
          (fun x y z => by simp only [← hμ, mul_assoc]) m f t s ht hs
      counit_left := fun m f t ht => functions_law_discrete hl hr hΔ ht
        (fun x => lid_rTensor_apply (fun _ => rfl) t x) fun x => by rw [← hμ, one_mul]
      counit_right := fun m f t ht => functions_law_discrete hl hr hΔ ht
        (fun x => rid_lTensor_apply (fun _ => rfl) t x) fun x => by rw [← hμ, mul_one]
      antipode_left := fun m f t ht => functions_law_discrete hl hr hΔ ht
        (fun x => mul'_rTensor_apply (fun _ _ => rfl) t x) fun x => by
          rw [← hμ, inv_mul_cancel]; rfl
      antipode_right := fun m f t ht => functions_law_discrete hl hr hΔ ht
        (fun x => mul'_lTensor_apply (fun _ _ => rfl) t x) fun x => by
          rw [← hμ, mul_inv_cancel]; rfl }⟩

end Functions

section HopfAlgebra

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- The tensor square is its own model. -/
theorem tensorLift_include (t : A ⊗[k] A) :
    tensorLift (k := k) Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight t =
      t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add, hs, ht]
  | tmul x y =>
    refine (Algebra.TensorProduct.tmul_mul_tmul x 1 1 y).trans ?_
    rw [mul_one, one_mul]

/-- **Hopf algebras.**  For the discrete filtration, a complete Hopf algebra is a Hopf algebra. -/
theorem discrete_iff (Δ : A →ₐ[k] A ⊗[k] A) (ε : A →ₐ[k] k) (S : A →ₗ[k] A) :
    (∃ H : CompleteHopfAlgebra (fun m => if m = 0 then ⊤ else ⊥)
        (fun m => if m = 0 then ⊤ else ⊥) Algebra.TensorProduct.includeLeft
        Algebra.TensorProduct.includeRight Δ, H.counit = ε ∧ H.antipode = S) ↔
      (∀ x, TensorProduct.assoc k A A A (Δ.toLinearMap.rTensor A (Δ x)) =
        Δ.toLinearMap.lTensor A (Δ x)) ∧
      (∀ x, ε.toLinearMap.rTensor A (Δ x) = 1 ⊗ₜ x) ∧
      (∀ x, ε.toLinearMap.lTensor A (Δ x) = x ⊗ₜ 1) ∧
      (∀ x, LinearMap.mul' k A (S.rTensor A (Δ x)) = algebraMap k A (ε x)) ∧
      ∀ x, LinearMap.mul' k A (S.lTensor A (Δ x)) = algebraMap k A (ε x) := by
  have hid : tensorLift (k := k) (A := A) Algebra.TensorProduct.includeLeft
      Algebra.TensorProduct.includeRight = LinearMap.id := LinearMap.ext tensorLift_include
  constructor
  · rintro ⟨H, rfl, rfl⟩
    have hmem : ∀ x, Δ x - tensorLift Algebra.TensorProduct.includeLeft
        Algebra.TensorProduct.includeRight (Δ x) ∈
          if 1 = 0 then ⊤ else (⊥ : Submodule k (A ⊗[k] A)) := fun x => by
        rw [tensorLift_include, sub_self]
        exact zero_mem _
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
    · have h := H.coassoc 1 x (Δ x) (Δ.toLinearMap.lTensor A (Δ x)) (hmem x) (by
        rw [hid, LinearMap.lTensor_id, LinearMap.id_apply, sub_self]
        exact zero_mem _)
      rw [hid, LinearMap.rTensor_id] at h
      rw [tensorFiltration_discrete] at h
      rw [sub_eq_zero.1 ((Submodule.mem_bot k).1 h), LinearMap.id_apply,
        LinearEquiv.apply_symm_apply]
    · have h := sub_eq_zero.1 ((Submodule.mem_bot k).1 (H.counit_left 1 x (Δ x) (hmem x)))
      exact (TensorProduct.lid k A).injective (h.trans (by simp))
    · have h := sub_eq_zero.1 ((Submodule.mem_bot k).1 (H.counit_right 1 x (Δ x) (hmem x)))
      exact (TensorProduct.rid k A).injective (h.trans (by simp))
    · exact sub_eq_zero.1 ((Submodule.mem_bot k).1 (H.antipode_left 1 x (Δ x) (hmem x)))
    · exact sub_eq_zero.1 ((Submodule.mem_bot k).1 (H.antipode_right 1 x (Δ x) (hmem x)))
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hlaw : ∀ {m : ℕ} {x : A} {t : A ⊗[k] A} {a b : A},
        Δ x - tensorLift Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight t ∈
          (if m = 0 then ⊤ else (⊥ : Submodule k (A ⊗[k] A))) → (Δ x = t → a = b) →
        a - b ∈ if m = 0 then ⊤ else (⊥ : Submodule k A) := fun ht h =>
      mem_discrete_of_imp (fun h0 => sub_eq_zero.2
        (h ((sub_eq_zero.1 h0).trans (tensorLift_include _)))) ht
    exact ⟨{
      counit := ε
      antipode := S
      filtration_zero := if_pos rfl
      antitone := antitone_discrete
      mul_mem := mul_mem_discrete
      complete := isCompletion_id_iff.1 (isCompletion_discrete Function.bijective_id)
      commute := fun x y => by simp
      square_mul_mem := mul_mem_discrete
      square := by
        rw [tensorFiltration_discrete, hid]
        exact isCompletion_discrete Function.bijective_id
      comul_mem := mem_discrete_of_imp fun h => by rw [h, map_zero]
      counit_eq_zero := fun {x} hx => by
        rw [if_neg one_ne_zero, Submodule.mem_bot] at hx
        rw [hx, map_zero]
      antipode_mem := mem_discrete_of_imp fun h => by rw [h, map_zero]
      coassoc := fun m x t s ht hs => by
        rw [tensorFiltration_discrete] at hs ⊢
        rw [hid] at ht hs ⊢
        rw [LinearMap.lTensor_id] at hs
        rw [LinearMap.rTensor_id]
        dsimp only at hs ⊢
        split_ifs at ht hs ⊢
        · trivial
        · rw [Submodule.mem_bot, sub_eq_zero, LinearMap.id_apply] at ht hs ⊢
          rw [← hs, ← ht, ← h1, LinearEquiv.symm_apply_apply]
      counit_left := fun m x t ht => hlaw ht fun h => by rw [← h, h2]; simp
      counit_right := fun m x t ht => hlaw ht fun h => by rw [← h, h3]; simp
      antipode_left := fun m x t ht => hlaw ht fun h => by rw [← h, h4]
      antipode_right := fun m x t ht => hlaw ht fun h => by rw [← h, h5] }, rfl, rfl⟩

end HopfAlgebra

section Isomorphisms

variable {k A A₂ B B₂ C C₂ : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring A₂] [Algebra k A₂]
  [Ring B] [Algebra k B] [Ring B₂] [Algebra k B₂] [Ring C] [Algebra k C] [Ring C₂] [Algebra k C₂]
  {F : ℕ → Submodule k A} {F₂ : ℕ → Submodule k A₂} {l r Δ : A →ₐ[k] A₂}
  {G : ℕ → Submodule k B} {G₂ : ℕ → Submodule k B₂} {l' r' Δ' : B →ₐ[k] B₂}
  {K : ℕ → Submodule k C} {K₂ : ℕ → Submodule k C₂} {l'' r'' Δ'' : C →ₐ[k] C₂}

/-- The identity is an isomorphism. -/
theorem isIso_id (H : CompleteHopfAlgebra F F₂ l r Δ) : H.IsIso H (AlgHom.id k A) :=
  ⟨Function.bijective_id, fun _ => Submodule.map_id _, AlgHom.comp_id _, fun _ => rfl,
    AlgHom.id k A₂, Function.bijective_id, fun _ => Submodule.map_id _, rfl, rfl, rfl⟩

/-- A composite of isomorphisms is an isomorphism. -/
theorem isIso_comp {H : CompleteHopfAlgebra F F₂ l r Δ} {H' : CompleteHopfAlgebra G G₂ l' r' Δ'}
    {H'' : CompleteHopfAlgebra K K₂ l'' r'' Δ''} {φ : A →ₐ[k] B} {χ : B →ₐ[k] C}
    (hφ : H.IsIso H' φ) (hχ : H'.IsIso H'' χ) : H.IsIso H'' (χ.comp φ) := by
  obtain ⟨h1, h2, h3, h4, ψ, h5, h6, h7, h8, h9⟩ := hφ
  obtain ⟨g1, g2, g3, g4, ω, g5, g6, g7, g8, g9⟩ := hχ
  refine ⟨g1.comp h1, fun m => ?_, ?_, fun x => ?_, ω.comp ψ, g5.comp h5, fun m => ?_, ?_, ?_, ?_⟩
  · rw [AlgHom.comp_toLinearMap, Submodule.map_comp, h2, g2]
  · rw [← AlgHom.comp_assoc, g3, h3]
  · rw [AlgHom.comp_apply, h4, g4]; rfl
  · rw [AlgHom.comp_toLinearMap, Submodule.map_comp, h6, g6]
  all_goals rw [AlgHom.comp_assoc]
  · rw [h7, ← AlgHom.comp_assoc, g7, AlgHom.comp_assoc]
  · rw [h8, ← AlgHom.comp_assoc, g8, AlgHom.comp_assoc]
  · rw [h9, ← AlgHom.comp_assoc, g9, AlgHom.comp_assoc]

/-- An isomorphism preserves the order of an element. -/
theorem isIso_mem_iff {H : CompleteHopfAlgebra F F₂ l r Δ} {H' : CompleteHopfAlgebra G G₂ l' r' Δ'}
    {φ : A →ₐ[k] B} (hφ : H.IsIso H' φ) (m : ℕ) (x : A) : φ x ∈ G m ↔ x ∈ F m := by
  rw [← hφ.2.1]
  exact ⟨fun ⟨y, hy, hyx⟩ => hφ.1.1 hyx ▸ hy, fun h => ⟨x, h, rfl⟩⟩

/-- The inverse of an isomorphism is an isomorphism. -/
theorem isIso_symm {H : CompleteHopfAlgebra F F₂ l r Δ} {H' : CompleteHopfAlgebra G G₂ l' r' Δ'}
    {φ : A ≃ₐ[k] B} (hφ : H.IsIso H' φ) : H'.IsIso H φ.symm := by
  obtain ⟨-, h1, -, -, ψ, h2, h3, h4, h5, h6⟩ := hφ
  have hψ : ∀ {f : A →ₐ[k] A₂} {g : B →ₐ[k] B₂}, ψ.comp f = g.comp (φ : A →ₐ[k] B) →
      ∀ x, (AlgEquiv.ofBijective ψ h2).symm (g x) = f (φ.symm x) := fun {f g} h x =>
    (AlgEquiv.symm_apply_eq _).2 (((DFunLike.congr_fun h (φ.symm x)).trans
      (congrArg g (φ.apply_symm_apply x))).symm)
  refine H'.isIso_of_comul H φ.symm.bijective (fun m x => ?_) (AlgEquiv.ofBijective ψ h2).symm
    (fun m z => ?_) (hψ h4) (hψ h5) (hψ h6)
  · rw [← h1]
    exact ⟨fun h => ⟨_, h, φ.apply_symm_apply x⟩, fun ⟨y, hy, hyx⟩ =>
      (φ.symm_apply_eq.2 hyx.symm).symm ▸ hy⟩
  · rw [← h3]
    exact ⟨fun h => ⟨_, h, (AlgEquiv.ofBijective ψ h2).apply_symm_apply z⟩, fun ⟨y, hy, hyz⟩ =>
      ((AlgEquiv.ofBijective ψ h2).symm_apply_eq.2 hyz.symm).symm ▸ hy⟩

end Isomorphisms

section DiscreteIsomorphisms

variable {k : Type*} [CommRing k]

/-- **Isomorphisms of Hopf algebras.** For the discrete filtrations an isomorphism of complete Hopf
algebras is a bijective homomorphism of algebras that is compatible with the comultiplications. -/
theorem isIso_discrete_iff {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    {Δ : A →ₐ[k] A ⊗[k] A} {Δ' : B →ₐ[k] B ⊗[k] B}
    (H : CompleteHopfAlgebra (fun m => if m = 0 then ⊤ else ⊥) (fun m => if m = 0 then ⊤ else ⊥)
      Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight Δ)
    (H' : CompleteHopfAlgebra (fun m => if m = 0 then ⊤ else ⊥) (fun m => if m = 0 then ⊤ else ⊥)
      Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight Δ') (φ : A →ₐ[k] B) :
    H.IsIso H' φ ↔
      Function.Bijective φ ∧ ∀ x, Algebra.TensorProduct.map φ φ (Δ x) = Δ' (φ x) := by
  refine ⟨fun ⟨h1, _, _, _, ψ, _, _, h2, h3, h4⟩ => ⟨h1, fun x => ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
  · have h : Algebra.TensorProduct.map φ φ = ψ := Algebra.TensorProduct.ext' fun a b => by
      have h5 := congrArg₂ (· * ·) (DFunLike.congr_fun h2 a) (DFunLike.congr_fun h3 b)
      simpa [← map_mul] using h5.symm
    rw [h]
    exact DFunLike.congr_fun h4 x
  · have hmem : ∀ {M N : Type _} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
        (e : M ≃ₗ[k] N) (m : ℕ) (x : M), e x ∈ (if m = 0 then ⊤ else (⊥ : Submodule k N)) ↔
          x ∈ if m = 0 then ⊤ else (⊥ : Submodule k M) := fun e m x =>
      ⟨mem_discrete_of_imp e.map_eq_zero_iff.1, mem_discrete_of_imp e.map_eq_zero_iff.2⟩
    let e := AlgEquiv.ofBijective φ h1
    exact H.isIso_of_comul H' h1 (hmem e.toLinearEquiv) (Algebra.TensorProduct.congr e e)
      (hmem (Algebra.TensorProduct.congr e e).toLinearEquiv) (fun x => by simp [e])
      (fun x => by simp [e]) h2

end DiscreteIsomorphisms

section FunctionIsomorphisms

variable {k X Y : Type*} [Field k] [Finite X] {μ : X → X → X} {ν : Y → Y → Y}
  {l r Δ : (X → k) →ₐ[k] (X × X → k)} {l' r' Δ' : (Y → k) →ₐ[k] (Y × Y → k)}

/-- **Isomorphisms of groups.**  For finite groups, the map `f ↦ f ∘ σ` that a bijection `σ` gives
between the functions is an isomorphism exactly if `σ` is one. -/
theorem isIso_functions_iff (hl : ∀ f p, l f p = f p.1) (hr : ∀ f p, r f p = f p.2)
    (hΔ : ∀ f p, Δ f p = f (μ p.1 p.2)) (hl' : ∀ f p, l' f p = f p.1) (hr' : ∀ f p, r' f p = f p.2)
    (hΔ' : ∀ f p, Δ' f p = f (ν p.1 p.2))
    (H : CompleteHopfAlgebra (fun m => if m = 0 then ⊤ else ⊥) (fun m => if m = 0 then ⊤ else ⊥)
      l r Δ)
    (H' : CompleteHopfAlgebra (fun m => if m = 0 then ⊤ else ⊥) (fun m => if m = 0 then ⊤ else ⊥)
      l' r' Δ') (σ : Y ≃ X) {φ : (X → k) →ₐ[k] (Y → k)} (hφ : ∀ f y, φ f y = f (σ y)) :
    H.IsIso H' φ ↔ ∀ y y', σ (ν y y') = μ (σ y) (σ y') := by
  classical
  constructor
  · rintro ⟨-, -, -, -, ψ, -, -, h1, h2, h3⟩ y y'
    have key : ∀ t : (X → k) ⊗[k] (X → k),
        ψ (tensorLift l r t) (y, y') = tensorLift l r t (σ y, σ y') := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [map_add, Pi.add_apply, hs, ht]
      | tmul f g =>
        have h4 := congrArg₂ (· * ·) (congrFun (DFunLike.congr_fun h1 f) (y, y'))
          (congrFun (DFunLike.congr_fun h2 g) (y, y'))
        rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, hl', hr',
          hφ, hφ] at h4
        refine (congrFun (map_mul ψ (l f) (r g)) (y, y')).trans (h4.trans ?_)
        exact (congrArg₂ (· * ·) (hl f (σ y, σ y')) (hr g (σ y, σ y'))).symm
    refine of_not_not fun hne => one_ne_zero (α := k) ?_
    obtain ⟨t, ht⟩ := (bijective_mul'_map hl hr).2 (Δ (Pi.single (σ (ν y y')) 1))
    have h4 := congrFun (DFunLike.congr_fun h3 (Pi.single (σ (ν y y')) 1)) (y, y')
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hΔ', hφ, Pi.single_eq_same, ← ht] at h4
    refine h4.symm.trans ((key t).trans ?_)
    refine (congrFun ht _).trans ((hΔ _ _).trans (Pi.single_eq_of_ne (Ne.symm hne) _))
  · intro h
    have hmem : ∀ {M N : Type _} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
        (e : M ≃ₗ[k] N) (m : ℕ) (x : M), e x ∈ (if m = 0 then ⊤ else (⊥ : Submodule k N)) ↔
          x ∈ if m = 0 then ⊤ else (⊥ : Submodule k M) := fun e m x =>
      ⟨mem_discrete_of_imp e.map_eq_zero_iff.1, mem_discrete_of_imp e.map_eq_zero_iff.2⟩
    let e : (X → k) ≃ₐ[k] (Y → k) := AlgEquiv.piCongrLeft' k (fun _ => k) σ.symm
    have he : φ = e := AlgHom.ext fun f => funext fun y => hφ f y
    subst he
    refine H.isIso_of_comul H' e.bijective (hmem e.toLinearEquiv)
      (AlgEquiv.piCongrLeft' k (fun _ => k) (σ.prodCongr σ).symm) (hmem (AlgEquiv.piCongrLeft' k
        (fun _ => k) (σ.prodCongr σ).symm).toLinearEquiv) (fun f => funext fun p => ?_)
      (fun f => funext fun p => ?_) fun f => funext fun p => ?_
    · exact (hl f _).trans (hl' (e f) p).symm
    · exact (hr f _).trans (hr' (e f) p).symm
    · exact (hΔ f _).trans ((congrArg f (h p.1 p.2)).symm.trans (hΔ' (e f) p).symm)

end FunctionIsomorphisms

section GroupAlgebra

open GroupAlgebraCompletion

variable (k : Type*) [Field k]

/-- **The completed group algebra** is a complete Hopf algebra, in which the elements of the group
are group-like, with counit one and antipode the inverse. -/
theorem exists_groupAlgebra (G : Type*) [Group G] :
    ∃ H : CompleteHopfAlgebra (filtration k G) (filtration k (G × G)) (includeLeft k G)
        (includeRight k G) (comul k G), ∀ g,
      let x := of k G (MonoidAlgebra.single g 1)
      comul k G x = includeLeft k G x * includeRight k G x ∧ H.counit x = 1 ∧
        H.antipode x = of k G (MonoidAlgebra.single g⁻¹ 1) := by
  obtain ⟨H, h1, h2⟩ := exists_completeHopfAlgebra_groupAlgebra k G
  refine ⟨H, fun g => ⟨?_, h1 g, h2 g⟩⟩
  have h : MonoidAlgebra.mapDomainAlgHom k k ((MonoidHom.id G).prod (MonoidHom.id G))
      (MonoidAlgebra.single g 1) =
        MonoidAlgebra.mapDomainAlgHom k k (MonoidHom.inl G G) (MonoidAlgebra.single g 1) *
          MonoidAlgebra.mapDomainAlgHom k k (MonoidHom.inr G G) (MonoidAlgebra.single g 1) := by
    simp [MonoidAlgebra.single_mul_single]
  exact (congrArg (of k (G × G)) h).trans (map_mul _ _ _)

variable {k} {G G' : Type*} [Group G] [Group G']

/-- The completed group algebra is an involutive Hopf algebra whose filtration begins with the
kernel of the counit, as the source asks of its filtered Hopf algebras. -/
theorem groupAlgebra_involutive (H : CompleteHopfAlgebra (filtration k G) (filtration k (G × G))
      (includeLeft k G) (includeRight k G) (comul k G)) (x : GroupAlgebraCompletion k G) :
    H.antipode (H.antipode x) = x ∧ (x ∈ filtration k G 1 ↔ H.counit x = 0) := by
  obtain ⟨H', h⟩ := exists_groupAlgebra k G
  obtain rfl := H.eq H'
  have hof : ∀ a : MonoidAlgebra k G, H.antipode (H.antipode (of k G a)) = of k G a ∧
      H.counit (of k G a) = GroupAlgebra.aug k G a := fun a => by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, and_self]
    | single g c =>
      rw [← mul_one c, ← smul_eq_mul, ← MonoidAlgebra.smul_single, map_smul, map_smul, map_smul,
        map_smul, map_smul, (h g).2.2, (h g⁻¹).2.2, inv_inv, (h g).2.1, GroupAlgebra.aug_single]
      exact ⟨rfl, rfl⟩
  refine ⟨sub_eq_zero.1 (H.eq_zero fun m => ?_), H.counit_eq_zero, fun hx => ?_⟩
  · obtain ⟨a, ha⟩ := exists_sub_of_mem m x
    have h1 := sub_mem (H.antipode_mem (H.antipode_mem ha)) ha
    rwa [map_sub, map_sub, (hof a).1, sub_sub_sub_cancel_right] at h1
  · obtain ⟨a, ha⟩ := exists_sub_of_mem 1 x
    have h1 := H.counit_eq_zero ha
    rw [map_sub, hx, zero_sub, neg_eq_zero, (hof a).2] at h1
    rw [← sub_add_cancel x (of k G a)]
    refine add_mem ha (of_mem_filtration_iff.2 ?_)
    rwa [GroupAlgebra.augPow_one, GroupAlgebra.mem_augSub]

/-- An isomorphism of groups gives an isomorphism of the completed group algebras. -/
theorem isIso_groupAlgebra (f : G ≃* G')
    (H : CompleteHopfAlgebra (filtration k G) (filtration k (G × G)) (includeLeft k G)
      (includeRight k G) (comul k G))
    (H' : CompleteHopfAlgebra (filtration k G') (filtration k (G' × G')) (includeLeft k G')
      (includeRight k G') (comul k G')) : H.IsIso H' (map k f) := by
  obtain ⟨e, he, he'⟩ := exists_mapEquiv (k := k) f
  obtain ⟨e₂, he₂, he₂'⟩ := exists_mapEquiv (k := k) (f.prodCongr f)
  have h : ⇑(map k (f : G →* G')) = e := funext fun x => (he x).symm
  have h₂ : ∀ {g : G →* G × G} {g' : G' →* G' × G'}, (∀ x, f.prodCongr f (g x) = g' (f x)) →
      ∀ x, e₂ (map k g x) = map k g' (map k f x) := fun {g g'} hg x =>
    (he₂ _).trans ((map_map _ _ x).trans ((congrArg (fun g => map k g x)
      (MonoidHom.ext hg : (f.prodCongr f : G × G →* G' × G').comp g = g'.comp f)).trans
        (map_map _ _ x).symm))
  exact H.isIso_of_comul H' (h ▸ e.bijective) (fun m x => he x ▸ he' m x) e₂ he₂'
    (h₂ fun _ => Prod.ext rfl (map_one f)) (h₂ fun _ => Prod.ext (map_one f) rfl) (h₂ fun _ => rfl)

open GradedCompletion in
/-- **Free groups.**  In characteristic zero the completed group algebra of the free group on `X` is
isomorphic to the algebra of series in non-commuting variables `X_x`, which are primitive, by
`x ↦ exp X_x`. -/
theorem exists_isIso_freeGroup [CharZero k] {X : Type*}
    (H : CompleteHopfAlgebra (filtration k (FreeGroup X)) (filtration k (FreeGroup X × FreeGroup X))
      (includeLeft k (FreeGroup X)) (includeRight k (FreeGroup X)) (comul k (FreeGroup X))) :
    ∃ (l r Δ : GradedCompletion (FreeAlgebra.gradedPart k X) →ₐ[k] GradedCompletion
        (tensorFiltration (FreeAlgebra.gradedPart k X) (FreeAlgebra.gradedPart k X)))
      (H' : CompleteHopfAlgebra (A₂ := GradedCompletion (tensorFiltration
        (FreeAlgebra.gradedPart k X) (FreeAlgebra.gradedPart k X))) (degreeGE _) (degreeGE _) l r Δ)
      (φ : GroupAlgebraCompletion k (FreeGroup X) →ₐ[k]
        GradedCompletion (FreeAlgebra.gradedPart k X)), H.IsIso H' φ ∧
        ∀ x, φ (of k _ (MonoidAlgebra.single (.of x) 1)) = exp (FreeGroup.magnusVar k X x) ∧
          Δ (FreeGroup.magnusVar k X x) =
            l (FreeGroup.magnusVar k X x) + r (FreeGroup.magnusVar k X x) := by
  obtain ⟨H', φ, h, h'⟩ := StatementNotions.exists_isIso_freeGroup H
  exact ⟨_, _, _, H', φ, h, fun x => ⟨h' x, map_freeComul_magnusVar x⟩⟩

end GroupAlgebra

section Properties

variable {k A A₂ : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring A₂] [Algebra k A₂]
  {F : ℕ → Submodule k A} {F₂ : ℕ → Submodule k A₂} {l r Δ : A →ₐ[k] A₂}

/-- Only zero lies in every step of the filtration. -/
theorem eq_zero (H : CompleteHopfAlgebra F F₂ l r Δ) {x : A} (hx : ∀ m, x ∈ F m) : x = 0 :=
  H.eq_zero hx

/-- Every coherent sequence has exactly one limit. -/
theorem existsUnique_limit (H : CompleteHopfAlgebra F F₂ l r Δ) {a : ℕ → A}
    (ha : ∀ m m', m ≤ m' → a m' - a m ∈ F m) : ∃! x, ∀ m, x - a m ∈ F m := by
  obtain ⟨x, hx⟩ := H.isCompletion.exists_limit ha
  refine ⟨x, hx, fun y hy => sub_eq_zero.1 (H.eq_zero fun m => ?_)⟩
  have h := sub_mem (hy m) (hx m)
  rwa [LinearMap.id_apply, sub_sub_sub_cancel_right] at h

/-- **The geometric series** converges. -/
theorem isUnit_one_sub (H : CompleteHopfAlgebra F F₂ l r Δ) {x : A} (hx : x ∈ F 1) :
    IsUnit (1 - x) :=
  H.isUnit_one_sub hx

/-- **The laws are not void.**  Each value of the comultiplication agrees to every order with some
tensor `t`, and `(id ⊗ Δ) t` does with some tensor of three factors. -/
theorem exists_tensor (H : CompleteHopfAlgebra F F₂ l r Δ) (m : ℕ) :
    (∀ x, ∃ t, Δ x - tensorLift l r t ∈ F₂ m) ∧
      ∀ t, ∃ s, Δ.toLinearMap.lTensor A t - (tensorLift l r).lTensor A s ∈
        tensorFiltration F F₂ m := by
  refine ⟨fun x => H.isCompletion_square.exists_sub_mem m (Δ x), fun t => ?_⟩
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add t t' ht ht' =>
    obtain ⟨s, hs⟩ := ht
    obtain ⟨s', hs'⟩ := ht'
    exact ⟨s + s', by rw [map_add, map_add, add_sub_add_comm]; exact add_mem hs hs'⟩
  | tmul x y =>
    obtain ⟨t, ht⟩ := H.isCompletion_square.exists_sub_mem m (Δ y)
    refine ⟨x ⊗ₜ t, ?_⟩
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, ← TensorProduct.tmul_sub]
    exact tmul_mem_tensorFiltration (zero_add m) (H.filtration_zero ▸ Submodule.mem_top) ht

/-- The completed tensor square for the discrete filtrations is the tensor square. -/
theorem bijective_tensorLift (H : CompleteHopfAlgebra (fun m => if m = 0 then ⊤ else ⊥)
    (fun m => if m = 0 then ⊤ else ⊥) l r Δ) : Function.Bijective (tensorLift l r) := by
  have h := H.isCompletion_square
  rw [tensorFiltration_discrete] at h
  refine ⟨(injective_iff_map_eq_zero _).2 fun t ht => ?_, fun z => ?_⟩
  · exact (Submodule.mem_bot k).1 (h.mem_iff (m := 1) |>.1 (ht ▸ zero_mem _))
  · obtain ⟨t, ht⟩ := h.exists_sub_mem 1 z
    exact ⟨t, (sub_eq_zero.1 ((Submodule.mem_bot k).1 ht)).symm⟩

/-- The counit and the antipode are determined by the comultiplication. -/
theorem subsingleton : Subsingleton (CompleteHopfAlgebra F F₂ l r Δ) :=
  ⟨fun H H' => H.eq H'⟩

/-- A group-like element is invertible, and the antipode gives its inverse. -/
theorem antipode_of_groupLike (H : CompleteHopfAlgebra F F₂ l r Δ) {g : A} (hg : Δ g = l g * r g)
    (hε : H.counit g = 1) : H.antipode g * g = 1 ∧ g * H.antipode g = 1 :=
  H.antipode_mul_self hg hε

/-- On a primitive element the counit vanishes and the antipode is the negative. -/
theorem antipode_of_primitive (H : CompleteHopfAlgebra F F₂ l r Δ) {x : A} (hx : Δ x = l x + r x) :
    H.counit x = 0 ∧ H.antipode x = -x :=
  H.antipode_of_primitive hx

end Properties

open Polynomial in
/-- **Polynomials** with the variable of positive order are not complete. -/
theorem isEmpty_polynomial {k A₂ : Type*} [Field k] [Ring A₂] [Algebra k A₂]
    {F : ℕ → Submodule k k[X]} (hF : X ∈ F 1) {F₂ : ℕ → Submodule k A₂} {l r Δ : k[X] →ₐ[k] A₂} :
    IsEmpty (CompleteHopfAlgebra F F₂ l r Δ) :=
  ⟨fun H => by
    have h := natDegree_eq_zero_of_isUnit (H.isUnit_one_sub hF)
    rw [← natDegree_neg, neg_sub, ← C_1, natDegree_X_sub_C] at h
    exact one_ne_zero h⟩

end StatementNotions.CompleteHopfAlgebraSanity

end
