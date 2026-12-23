import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColourContinuity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColourSubstitution

/-!
# Substituted coupons vary continuously

A substitution of colours that keeps some colours, with their bases, at every parameter and moves
the others at every parameter gives continuous families of coupons. Weight modules of large
dimension serve as colours that are moved.

## Main results

* `Canon.UnrolledWeightModule.exists_lt_finrank`
* `Canon.UnrolledWeightModule.isContinuousMorphism_substituteBox`
-/

noncomputable section

open CategoryTheory MonoidalCategory Filter
open scoped Topology

namespace Canon

open SlicedTangle

namespace UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo]

/-- There are weight modules of every large dimension. -/
theorem exists_lt_finrank (N : ℕ) :
    ∃ V : UnrolledWeightModule r, N < Module.finrank ℂ V.obj := by
  have h0 : Module.finrank ℂ (highestWeightModule r 0).obj = r := Module.finrank_fin_fun ℂ
  induction N with
  | zero => exact ⟨highestWeightModule r 0, h0.symm ▸ NeZero.pos r⟩
  | succ N ih =>
    obtain ⟨V, hV⟩ := ih
    refine ⟨V ⊗ highestWeightModule r 0, ?_⟩
    show N + 1 < Module.finrank ℂ (TensorProduct ℂ V.obj (highestWeightModule r 0).obj)
    rw [Module.finrank_tensorProduct, h0]
    nlinarith [Nat.AtLeastTwo.one_lt (n := r)]

private theorem repr_eq_of_sigma_eq {ι κ : Type} {X X₀ Y Y₀ : UnrolledWeightModule r}
    {b : Module.Basis ι ℂ X.obj} {b₀ : Module.Basis ι ℂ X₀.obj} {c : Module.Basis κ ℂ Y.obj}
    {c₀ : Module.Basis κ ℂ Y₀.obj}
    (hX : (⟨X, b⟩ : Σ' X : UnrolledWeightModule r, Module.Basis ι ℂ X.obj) = ⟨X₀, b₀⟩)
    (hY : (⟨Y, c⟩ : Σ' X : UnrolledWeightModule r, Module.Basis κ ℂ X.obj) = ⟨Y₀, c₀⟩)
    {f : X ⟶ Y} {f₀ : X₀ ⟶ Y₀} (hf : HEq f f₀) (i : ι) (j : κ) :
    c.repr (linearMap f (b i)) j = c₀.repr (linearMap f₀ (b₀ i)) j := by
  cases hX
  cases hY
  cases hf
  rfl

private theorem endsBasis_sigma_eq {κ : Type*} {ι : κ → Type} [∀ k, Fintype (ι k)]
    {F F₀ : κ → UnrolledWeightModule r} {b : ∀ k, Module.Basis (ι k) ℂ (F k).obj}
    {b₀ : ∀ k, Module.Basis (ι k) ℂ (F₀ k).obj} : ∀ {s : List (TangleEnd κ)},
    (∀ e ∈ s, (⟨F e.1, b e.1⟩ : Σ' X : UnrolledWeightModule r, Module.Basis (ι e.1) ℂ X.obj) =
      ⟨F₀ e.1, b₀ e.1⟩) →
    (⟨endsObject F s, endsBasis b s⟩ :
      Σ' X : UnrolledWeightModule r, Module.Basis (EndsIndex ι s) ℂ X.obj) =
      ⟨endsObject F₀ s, endsBasis b₀ s⟩
  | [], _ => rfl
  | (k, o) :: s, h => by
    have h₁ := h (k, o) List.mem_cons_self
    have h₂ := endsBasis_sigma_eq (s := s) fun e he => h e (List.mem_cons_of_mem _ he)
    have key : ∀ {α β : Type} [Fintype α] {X X₀ Y Y₀ : UnrolledWeightModule r}
        {p : Module.Basis α ℂ X.obj} {p₀ : Module.Basis α ℂ X₀.obj} {q : Module.Basis β ℂ Y.obj}
        {q₀ : Module.Basis β ℂ Y₀.obj},
        (⟨X, p⟩ : Σ' X : UnrolledWeightModule r, Module.Basis α ℂ X.obj) = ⟨X₀, p₀⟩ →
        (⟨Y, q⟩ : Σ' X : UnrolledWeightModule r, Module.Basis β ℂ X.obj) = ⟨Y₀, q₀⟩ →
        ((⟨X ⊗ Y, tensorBasis p q⟩ : Σ' X : UnrolledWeightModule r, Module.Basis (α × β) ℂ X.obj) =
          ⟨X₀ ⊗ Y₀, tensorBasis p₀ q₀⟩) ∧
        ((⟨(Xᘁ : UnrolledWeightModule r) ⊗ Y, tensorBasis (dualModuleBasis p) q⟩ :
            Σ' X : UnrolledWeightModule r, Module.Basis (α × β) ℂ X.obj) =
          ⟨(X₀ᘁ : UnrolledWeightModule r) ⊗ Y₀, tensorBasis (dualModuleBasis p₀) q₀⟩) := by
      intro α β _ X X₀ Y Y₀ p p₀ q q₀ hp hq
      cases hp
      cases hq
      exact ⟨rfl, rfl⟩
    cases o
    exacts [(key h₁ h₂).2, (key h₁ h₂).1]

variable {A : Type*} [TopologicalSpace A] {a₀ : A}

/-- Substituted coupons vary continuously when the substitution of a colour is either constant or
moves it at every parameter. -/
theorem isContinuousMorphism_substituteBox {σ : A → UnrolledWeightModule r → UnrolledWeightModule r}
    {ι : UnrolledWeightModule r → Type} [∀ V, Fintype (ι V)]
    {b : ∀ a V, Module.Basis (ι V) ℂ (σ a V).obj}
    (hσ : ∀ V, ((∀ a, σ a V = V) ∧ ∀ a a', (⟨σ a V, b a V⟩ :
        Σ' X : UnrolledWeightModule r, Module.Basis (ι V) ℂ X.obj) = ⟨σ a' V, b a' V⟩) ∨
      ∀ a, σ a V ≠ V)
    {s t : List (TangleEnd (UnrolledWeightModule r))}
    (box : CouponColour (UnrolledWeightModule r) s t) :
    IsContinuousMorphism a₀ (fun a => endsBasis (F := id ∘ σ a) (b a) s)
      (fun a => endsBasis (F := id ∘ σ a) (b a) t)
      fun a => pullCoupon id (σ a) (fun _ _ f => f) (substituteBox (σ a)) box := by
  intro i j
  refine (continuousAt_const (y := (endsBasis (F := id ∘ σ a₀) (b a₀) t).repr (linearMap
    (pullCoupon id (σ a₀) (fun _ _ f => f) (substituteBox (σ a₀)) box)
      (endsBasis (F := id ∘ σ a₀) (b a₀) s i)) j)).congr (Eventually.of_forall fun a => ?_)
  by_cases hmove : ∃ e ∈ s ++ t, ∀ a, σ a e.1 ≠ e.1
  · obtain ⟨e, he, hmove⟩ := hmove
    have hz : ∀ a, pullCoupon id (σ a) (fun _ _ f => f) (substituteBox (σ a)) box = 0 := fun a => by
      have hn : ¬(s.map (Prod.map (σ a) _root_.id) = s ∧
          t.map (Prod.map (σ a) _root_.id) = t) := fun hst => by
        rcases List.mem_append.1 he with he | he
        · exact hmove a (congrArg Prod.fst (List.map_inj_left.1
              (hst.1.trans (List.map_id _).symm) e he))
        · exact hmove a (congrArg Prod.fst (List.map_inj_left.1
              (hst.2.trans (List.map_id _).symm) e he))
      simp [pullCoupon, substituteBox, castBox, dif_neg hn]
    simp only [hz]
    exact (congrFun (congrArg DFunLike.coe (map_zero _)) j).trans
      (congrFun (congrArg DFunLike.coe (map_zero _)) j).symm
  · push Not at hmove
    have hfix : ∀ e ∈ s ++ t, (∀ a, σ a e.1 = e.1) ∧ ∀ a a', (⟨σ a e.1, b a e.1⟩ :
        Σ' X : UnrolledWeightModule r, Module.Basis (ι e.1) ℂ X.obj) = ⟨σ a' e.1, b a' e.1⟩ :=
      fun e he => (hσ e.1).resolve_right fun h => (hmove e he).elim h
    have hf : ∀ a, HEq (pullCoupon id (σ a) (fun _ _ f => f) (substituteBox (σ a)) box) box := by
      intro a
      have hs : s.map (Prod.map (σ a) _root_.id) = s :=
        map_ends_eq_self fun e he => (hfix e (List.mem_append_left _ he)).1 a
      have ht : t.map (Prod.map (σ a) _root_.id) = t :=
        map_ends_eq_self fun e he => (hfix e (List.mem_append_right _ he)).1 a
      simp [pullCoupon, substituteBox, castBox, dif_pos (And.intro hs ht)]
    exact repr_eq_of_sigma_eq
      (endsBasis_sigma_eq (F := id ∘ σ a₀) (F₀ := id ∘ σ a) fun e he =>
        (hfix e (List.mem_append_left _ he)).2 a₀ a)
      (endsBasis_sigma_eq (F := id ∘ σ a₀) (F₀ := id ∘ σ a) fun e he =>
        (hfix e (List.mem_append_right _ he)).2 a₀ a)
      ((hf a₀).trans (hf a).symm) i j

end UnrolledWeightModule

end Canon

end
