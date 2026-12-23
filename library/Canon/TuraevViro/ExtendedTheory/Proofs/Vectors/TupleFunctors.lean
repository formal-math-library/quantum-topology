/-
Spaces that depend on tuples of objects, and their values at simple objects.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.SimpleFamily
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Spaces of tuples of objects

A rule gives every tuple of objects of a linear category a vector space and every tuple of morphisms
a linear map, which is linear in each morphism.  When the objects are sums of simple ones, such
rules and the maps between them are determined by the tuples of simple objects.

## Main definitions

* `ShortProofs.TuraevViroExtended.Vectors.IsTupleFunctor`: such rules.

## Main results

* `IsTupleFunctor.induction`: the vectors at simple objects generate all.
* `IsTupleFunctor.exists_extension_equiv`: isomorphisms at simple objects extend to all.
-/

open CategoryTheory

universe w v u t t'

noncomputable section

namespace ShortProofs.TuraevViroExtended.Vectors

open Pieces (IsSimpleFamily)

variable {k : Type w} [Field k] {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]
  {Λ : Type} {F : (Λ → E) → Type t} [∀ Y, AddCommGroup (F Y)] [∀ Y, Module k (F Y)]
  {F' : (Λ → E) → Type t'} [∀ Y, AddCommGroup (F' Y)] [∀ Y, Module k (F' Y)]

/-- Maps of spaces for tuples of morphisms, functorial and linear in every morphism. -/
structure IsTupleFunctor (m : ∀ {Y Y' : Λ → E}, (∀ l, Y l ⟶ Y' l) → F Y →ₗ[k] F Y') : Prop where
  id (Y : Λ → E) (x : F Y) : m (fun l => 𝟙 (Y l)) x = x
  comp {Y Y' Y'' : Λ → E} (g : ∀ l, Y l ⟶ Y' l) (h : ∀ l, Y' l ⟶ Y'' l) (x : F Y) :
    m (fun l => g l ≫ h l) x = m h (m g x)
  multilinear (Y Y' : Λ → E) : ∃ M : MultilinearMap k (fun l => Y l ⟶ Y' l) (F Y →ₗ[k] F Y'),
    ∀ g, M g = m g

variable {m : ∀ {Y Y' : Λ → E}, (∀ l, Y l ⟶ Y' l) → F Y →ₗ[k] F Y'}
  {m' : ∀ {Y Y' : Λ → E}, (∀ l, Y l ⟶ Y' l) → F' Y →ₗ[k] F' Y'}
  {J : Type*} {s : J → E}

namespace IsTupleFunctor

section Sums

variable [Fintype Λ] [DecidableEq Λ]

/-- The map of sums of morphisms. -/
theorem sum (h : IsTupleFunctor m) {n : Λ → ℕ} {Y Y' : Λ → E} (g : ∀ l, Fin (n l) → (Y l ⟶ Y' l))
    (x : F Y) : m (fun l => ∑ i, g l i) x = ∑ b : ∀ l, Fin (n l), m (fun l => g l (b l)) x := by
  obtain ⟨M, hM⟩ := h.multilinear Y Y'
  have h₁ := M.map_sum g
  simp only [hM] at h₁
  rw [h₁, LinearMap.sum_apply]

/-- A vector is the sum of its images through a decomposition of every object. -/
theorem sum_comp (h : IsTupleFunctor m) {n : Λ → ℕ} {Y Y' : Λ → E} {W : ∀ l, Fin (n l) → E}
    {p : ∀ l i, Y l ⟶ W l i} {q : ∀ l i, W l i ⟶ Y' l} {g : ∀ l, Y l ⟶ Y' l}
    (hg : ∀ l, ∑ i, p l i ≫ q l i = g l) (x : F Y) :
    ∑ b : ∀ l, Fin (n l), m (fun l => q l (b l)) (m (fun l => p l (b l)) x) = m g x := by
  obtain rfl : (fun l => ∑ i, p l i ≫ q l i) = g := funext hg
  rw [h.sum]
  exact Finset.sum_congr rfl fun b _ => (h.comp _ _ x).symm

end Sums

/-- A property of vectors that holds for images of vectors at a generating family and for sums
holds for all vectors. -/
theorem induction [Finite Λ] (h : IsTupleFunctor m) (hs : GeneratesSummands s) {Y : Λ → E}
    {P : F Y → Prop} (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (of : ∀ (X : Λ → J) (g : ∀ l, s (X l) ⟶ Y l) (x : F fun l => s (X l)), P (m g x)) (x : F Y) :
    P x := by
  classical
  have := Fintype.ofFinite Λ
  choose n j p q hpq using fun l => hs (Y l)
  rw [← h.id Y x, ← h.sum_comp hpq x]
  exact Finset.sum_induction _ P add zero fun b _ => of _ _ _

/-- Linear maps that agree on the images of vectors at a generating family are equal. -/
theorem linearMap_ext [Finite Λ] (h : IsTupleFunctor m) (hs : GeneratesSummands s) {Y : Λ → E}
    {W : Type*} [AddCommGroup W] [Module k W] {L L' : F Y →ₗ[k] W}
    (H : ∀ (X : Λ → J) (g : ∀ l, s (X l) ⟶ Y l) (x : F fun l => s (X l)),
      L (m g x) = L' (m g x)) : L = L' :=
  LinearMap.ext fun x => h.induction (P := fun x => L x = L' x) hs (by rw [map_zero, map_zero])
    (fun x y hx hy => by rw [map_add, map_add, hx, hy]) H x

/-- Linear maps at the members of a simple family are natural. -/
theorem natural_of_simple [Finite Λ] (h : IsTupleFunctor m) (h' : IsTupleFunctor m')
    (hs : IsSimpleFamily k s) (α : ∀ X : Λ → J, (F fun l => s (X l)) →ₗ[k] F' fun l => s (X l))
    {X X' : Λ → J} (g : ∀ l, s (X l) ⟶ s (X' l)) (x : F fun l => s (X l)) :
    α X' (m g x) = m' g (α X x) := by
  classical
  have := Fintype.ofFinite Λ
  obtain ⟨M, hM⟩ := h.multilinear (fun l => s (X l)) fun l => s (X' l)
  obtain ⟨M', hM'⟩ := h'.multilinear (fun l => s (X l)) fun l => s (X' l)
  rw [← hM, ← hM']
  by_cases e : X = X'
  · subst e
    choose r hr using fun l => hs.exists_eq_smul (g l)
    obtain rfl : g = fun l => r l • 𝟙 (s (X l)) := funext hr
    rw [M.map_smul_univ, M'.map_smul_univ, hM, hM', LinearMap.smul_apply, LinearMap.smul_apply,
      h.id, h'.id, map_smul]
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 e
    rw [M.map_coord_zero l (hs.eq_zero hl _), M'.map_coord_zero l (hs.eq_zero hl _),
      LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- Linear maps at the members of a simple family extend to all objects. -/
theorem exists_extension [Finite Λ] (h : IsTupleFunctor m) (h' : IsTupleFunctor m')
    (hs : IsSimpleFamily k s)
    (α : ∀ X : Λ → J, (F fun l => s (X l)) →ₗ[k] F' fun l => s (X l)) :
    ∃ β : ∀ Y, F Y →ₗ[k] F' Y,
      (∀ {Y Y' : Λ → E} (g : ∀ l, Y l ⟶ Y' l) (x : F Y), β Y' (m g x) = m' g (β Y x)) ∧
        ∀ X, β (fun l => s (X l)) = α X := by
  classical
  have := Fintype.ofFinite Λ
  choose n j p q hpq using hs.generates
  let β (Y : Λ → E) : F Y →ₗ[k] F' Y := ∑ b : ∀ l, Fin (n (Y l)), m' (fun l => q (Y l) (b l)) ∘ₗ
    α (fun l => j (Y l) (b l)) ∘ₗ m (fun l => p (Y l) (b l))
  have hβ {Y : Λ → E} {X : Λ → J} (g : ∀ l, Y l ⟶ s (X l)) (x : F Y) :
      α X (m g x) = m' g (β Y x) := by
    rw [← h.sum_comp (p := fun l => p (Y l)) (q := fun l i => q (Y l) i ≫ g l) (g := g)
      (fun l => ?_) x]
    · simp only [β, LinearMap.sum_apply, map_sum, LinearMap.comp_apply,
        h.natural_of_simple h' hs α, ← h'.comp]
    · simp only [← Category.assoc, ← Preadditive.sum_comp, hpq, Category.id_comp]
  refine ⟨β, fun {Y Y'} g x => ?_, fun X => LinearMap.ext fun x => ?_⟩
  · rw [← h'.sum_comp (p := fun l i => g l ≫ p (Y' l) i) (q := fun l => q (Y' l)) (g := g)
      (fun l => ?_) (β Y x)]
    · exact (LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun b _ => congrArg _
        ((congrArg (α _) (h.comp _ _ x).symm).trans (hβ _ x)))
    · simp only [Category.assoc, ← Preadditive.comp_sum, hpq, Category.comp_id]
  · have := hβ (fun l => 𝟙 (s (X l))) x
    rw [h.id, h'.id] at this
    exact this.symm

/-- **Isomorphisms at the members of a simple family extend to all objects.** -/
theorem exists_extension_equiv [Finite Λ] (h : IsTupleFunctor m) (h' : IsTupleFunctor m')
    (hs : IsSimpleFamily k s)
    (α : ∀ X : Λ → J, (F fun l => s (X l)) ≃ₗ[k] F' fun l => s (X l)) :
    ∃ β : ∀ Y, F Y ≃ₗ[k] F' Y,
      (∀ {Y Y' : Λ → E} (g : ∀ l, Y l ⟶ Y' l) (x : F Y), β Y' (m g x) = m' g (β Y x)) ∧
        ∀ X x, β (fun l => s (X l)) x = α X x := by
  obtain ⟨β, hβ, hα⟩ := h.exists_extension h' hs fun X => (α X).toLinearMap
  obtain ⟨γ, hγ, hα'⟩ := h'.exists_extension h hs fun X => (α X).symm.toLinearMap
  have h₁ (Y) (x : F Y) : γ Y (β Y x) = x := by
    induction x using h.induction hs.generates with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | of X g x => rw [hβ, hγ, hα, hα']; exact congrArg _ ((α X).symm_apply_apply x)
  have h₂ (Y) (x : F' Y) : β Y (γ Y x) = x := by
    induction x using h'.induction hs.generates with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | of X g x => rw [hγ, hβ, hα, hα']; exact congrArg _ ((α X).apply_symm_apply x)
  exact ⟨fun Y => LinearEquiv.ofLinearMap (β Y) (γ Y) (LinearMap.ext (h₂ Y)) (LinearMap.ext (h₁ Y)),
    hβ, fun X x => LinearMap.congr_fun (hα X) x⟩

/-- The tuples may be numbered otherwise. -/
theorem reindex {Λ' : Type} (h : IsTupleFunctor m) (σ : Λ ≃ Λ') :
    IsTupleFunctor (k := k) (F := fun Y : Λ' → E => F fun l => Y (σ l))
      fun {Y Y'} (g : ∀ l, Y l ⟶ Y' l) => m fun l => g (σ l) where
  id Y x := h.id _ x
  comp g g' x := h.comp _ _ x
  multilinear Y Y' := by
    classical
    obtain ⟨M, hM⟩ := h.multilinear (fun l => Y (σ l)) fun l => Y' (σ l)
    have e (g : ∀ l, Y l ⟶ Y' l) (l : Λ) (u : Y (σ l) ⟶ Y' (σ l)) :
        (fun j => Function.update g (σ l) u (σ j)) = Function.update (fun j => g (σ j)) l u :=
      Function.update_comp_eq_of_injective' g σ.injective l u
    refine ⟨MultilinearMap.mk' (fun g => m fun l => g (σ l)) (fun g j u v => ?_)
      (fun g j c u => ?_), fun g => rfl⟩
    · obtain ⟨l, rfl⟩ := σ.surjective j
      simp only [← hM, e, M.map_update_add]
    · obtain ⟨l, rfl⟩ := σ.surjective j
      simp only [← hM, e, M.map_update_smul]

end IsTupleFunctor

end ShortProofs.TuraevViroExtended.Vectors

end
