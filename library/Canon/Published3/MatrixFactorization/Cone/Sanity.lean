/-
Tests for the mapping cones of homomorphisms of matrix factorizations.
-/
import Canon.Algebra.Homology.MatrixFactorization.KoszulFactorization
import Canon.Published3.MatrixFactorization.Cone
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Tests for mapping cones of factorizations

* `N` includes into the cone of `f : M → N`, and a homomorphism `g` from `N` extends to the cone
  exactly when `f` followed by `g` is null-homotopic.
* The cone of `f` is contractible exactly when `f` is a homotopy equivalence.
* On the factorization `{2, 2}` of `4` over the integers, multiplication by `3` has a contractible
  cone and multiplication by `2` has not.
-/

namespace Published3.FactorizationConeSanity

open CategoryTheory Factorization

universe v u

variable {R : Type u} [CommRing R] {w : R} {M N : Duplex.{v} R w}

/-- The second factor includes into the cone, and homomorphisms extend from it to the cone when
their composition with `f` is null-homotopic. -/
theorem exists_inclusion (f : M ⟶ N) : ∃ i : N ⟶ cone f, ∀ (P : Duplex.{v} R w) (g : N ⟶ P),
    (∃ k : cone f ⟶ P, i ≫ k = g) ↔ Nonempty (Duplex.Homotopy (f ≫ g) 0) := by
  refine ⟨⟨LinearMap.inr R M.X₁ N.X₀, LinearMap.inr R M.X₀ N.X₁, ?_, ?_⟩, fun P g => ⟨?_, ?_⟩⟩
  · exact LinearMap.ext fun x => Prod.ext (show (0 : M.X₀) = -M.d₁ 0 by simp)
      (show N.d₀ x = f.f₁ 0 + N.d₀ x by simp)
  · exact LinearMap.ext fun x => Prod.ext (show (0 : M.X₁) = -M.d₀ 0 by simp)
      (show N.d₁ x = f.f₀ 0 + N.d₁ x by simp)
  · rintro ⟨⟨k₀, k₁, h₀, h₁⟩, rfl⟩
    change M.X₁ × N.X₀ →ₗ[R] P.X₀ at k₀
    change M.X₀ × N.X₁ →ₗ[R] P.X₁ at k₁
    refine ⟨⟨k₁ ∘ₗ LinearMap.inl R M.X₀ N.X₁, k₀ ∘ₗ LinearMap.inl R M.X₁ N.X₀,
      LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_⟩⟩
    · have h : k₀ (-M.d₀ x, f.f₀ x + N.d₁ 0) = P.d₁ (k₁ (x, 0)) := LinearMap.congr_fun h₁ (x, 0)
      change k₀ (0, f.f₀ x) - 0 = k₀ (M.d₀ x, 0) + P.d₁ (k₁ (x, 0))
      rw [← h, ← map_add]
      simp
    · have h : k₁ (-M.d₁ x, f.f₁ x + N.d₀ 0) = P.d₀ (k₀ (x, 0)) := LinearMap.congr_fun h₀ (x, 0)
      change k₁ (0, f.f₁ x) - 0 = k₁ (M.d₁ x, 0) + P.d₀ (k₀ (x, 0))
      rw [← h, ← map_add]
      simp
  · rintro ⟨h⟩
    refine ⟨⟨h.h₁.coprod g.f₀, h.h₀.coprod g.f₁, LinearMap.ext fun (x : M.X₁ × N.X₀) => ?_,
      LinearMap.ext fun (x : M.X₀ × N.X₁) => ?_⟩, ?_⟩
    · have e : g.f₁ (f.f₁ x.1) - 0 = h.h₀ (M.d₁ x.1) + P.d₀ (h.h₁ x.1) :=
        LinearMap.congr_fun h.eq₁ x.1
      have c : g.f₁ (N.d₀ x.2) = P.d₀ (g.f₀ x.2) := LinearMap.congr_fun g.comm₀ x.2
      change h.h₀ (-M.d₁ x.1) + g.f₁ (f.f₁ x.1 + N.d₀ x.2) = P.d₀ (h.h₁ x.1 + g.f₀ x.2)
      rw [map_neg, map_add, map_add, c, ← sub_zero (g.f₁ (f.f₁ x.1)), e]
      abel
    · have e : g.f₀ (f.f₀ x.1) - 0 = h.h₁ (M.d₀ x.1) + P.d₁ (h.h₀ x.1) :=
        LinearMap.congr_fun h.eq₀ x.1
      have c : g.f₀ (N.d₁ x.2) = P.d₁ (g.f₁ x.2) := LinearMap.congr_fun g.comm₁ x.2
      change h.h₁ (-M.d₀ x.1) + g.f₀ (f.f₀ x.1 + N.d₁ x.2) = P.d₁ (h.h₀ x.1 + g.f₁ x.2)
      rw [map_neg, map_add, map_add, c, ← sub_zero (g.f₀ (f.f₀ x.1)), e]
      abel
    · exact Duplex.Hom.ext (LinearMap.coprod_inr _ _) (LinearMap.coprod_inr _ _)

/-- A homomorphism is a homotopy equivalence exactly when its cone is contractible. -/
theorem isIso_iff (f : M ⟶ N) :
    IsIso ((Quotient.functor (Duplex.homotopic (R := R) (w := w))).map f) ↔
      Nonempty (Duplex.Homotopy (𝟙 (cone f)) 0) := by
  let F := Quotient.functor (Duplex.homotopic.{v} (R := R) (w := w))
  constructor
  · intro hf
    obtain ⟨g, hg⟩ := F.map_surjective (inv (F.map f))
    obtain ⟨s⟩ : Duplex.homotopic (f ≫ g) (𝟙 M) := (Quotient.functor_map_eq_iff _ _ _).1 (by
      rw [Functor.map_comp, hg, IsIso.hom_inv_id, CategoryTheory.Functor.map_id])
    obtain ⟨t⟩ : Duplex.homotopic (g ≫ f) (𝟙 N) := (Quotient.functor_map_eq_iff _ _ _).1 (by
      rw [Functor.map_comp, hg, IsIso.inv_hom_id, CategoryTheory.Functor.map_id])
    have hs₀ (x : M.X₀) : g.f₀ (f.f₀ x) - x = s.h₁ (M.d₀ x) + M.d₁ (s.h₀ x) :=
      LinearMap.congr_fun s.eq₀ x
    have hs₁ (x : M.X₁) : g.f₁ (f.f₁ x) - x = s.h₀ (M.d₁ x) + M.d₀ (s.h₁ x) :=
      LinearMap.congr_fun s.eq₁ x
    have ht₀ (x : N.X₀) : f.f₀ (g.f₀ x) - x = t.h₁ (N.d₀ x) + N.d₁ (t.h₀ x) :=
      LinearMap.congr_fun t.eq₀ x
    have ht₁ (x : N.X₁) : f.f₁ (g.f₁ x) - x = t.h₀ (N.d₁ x) + N.d₀ (t.h₁ x) :=
      LinearMap.congr_fun t.eq₁ x
    have hf₀ (x : M.X₀) : f.f₁ (M.d₀ x) = N.d₀ (f.f₀ x) := LinearMap.congr_fun f.comm₀ x
    have hf₁ (x : M.X₁) : f.f₀ (M.d₁ x) = N.d₁ (f.f₁ x) := LinearMap.congr_fun f.comm₁ x
    have hg₀ (x : N.X₀) : g.f₁ (N.d₀ x) = M.d₀ (g.f₀ x) := LinearMap.congr_fun g.comm₀ x
    have hg₁ (x : N.X₁) : g.f₀ (N.d₁ x) = M.d₁ (g.f₁ x) := LinearMap.congr_fun g.comm₁ x
    let p₀ : M.X₀ →ₗ[R] N.X₁ := f.f₁ ∘ₗ s.h₀ - t.h₀ ∘ₗ f.f₀
    let p₁ : M.X₁ →ₗ[R] N.X₀ := f.f₀ ∘ₗ s.h₁ - t.h₁ ∘ₗ f.f₁
    have hp₀ (x : M.X₀) : N.d₁ (p₀ x) = -p₁ (M.d₀ x) := by
      change N.d₁ (f.f₁ (s.h₀ x) - t.h₀ (f.f₀ x)) =
        -(f.f₀ (s.h₁ (M.d₀ x)) - t.h₁ (f.f₁ (M.d₀ x)))
      have a := congrArg f.f₀ (hs₀ x)
      have b := ht₀ (f.f₀ x)
      simp only [map_sub, map_add, hf₀, ← hf₁] at a b ⊢
      linear_combination (norm := module) b - a
    have hp₁ (x : M.X₁) : N.d₀ (p₁ x) = -p₀ (M.d₁ x) := by
      change N.d₀ (f.f₀ (s.h₁ x) - t.h₁ (f.f₁ x)) =
        -(f.f₁ (s.h₀ (M.d₁ x)) - t.h₀ (f.f₀ (M.d₁ x)))
      have a := congrArg f.f₁ (hs₁ x)
      have b := ht₁ (f.f₁ x)
      simp only [map_sub, map_add, hf₁, ← hf₀] at a b ⊢
      linear_combination (norm := module) b - a
    refine ⟨⟨((s.h₁ - g.f₀ ∘ₗ p₁).coprod g.f₀).prod ((t.h₀ ∘ₗ p₁).coprod (-t.h₀)),
      ((s.h₀ - g.f₁ ∘ₗ p₀).coprod g.f₁).prod ((t.h₁ ∘ₗ p₀).coprod (-t.h₁)),
      LinearMap.ext fun (x : M.X₁ × N.X₀) => Prod.ext ?_ ?_,
      LinearMap.ext fun (x : M.X₀ × N.X₁) => Prod.ext ?_ ?_⟩⟩
    · change x.1 - 0 = s.h₀ (-M.d₁ x.1) - g.f₁ (p₀ (-M.d₁ x.1)) + g.f₁ (f.f₁ x.1 + N.d₀ x.2) +
        -M.d₀ (s.h₁ x.1 - g.f₀ (p₁ x.1) + g.f₀ x.2)
      have a := hs₁ x.1
      have b := congrArg g.f₁ (hp₁ x.1)
      simp only [map_sub, map_add, map_neg, hg₀] at a b ⊢
      linear_combination (norm := module) -a - b
    · change x.2 - 0 = t.h₁ (p₀ (-M.d₁ x.1)) + -t.h₁ (f.f₁ x.1 + N.d₀ x.2) +
        (f.f₀ (s.h₁ x.1 - g.f₀ (p₁ x.1) + g.f₀ x.2) + N.d₁ (t.h₀ (p₁ x.1) + -t.h₀ x.2))
      have a := ht₀ x.2
      have b := ht₀ (p₁ x.1)
      have c : p₁ x.1 = f.f₀ (s.h₁ x.1) - t.h₁ (f.f₁ x.1) := rfl
      simp only [map_sub, map_add, map_neg, hp₁] at a b ⊢
      linear_combination (norm := module) b - a + c
    · change x.1 - 0 = s.h₁ (-M.d₀ x.1) - g.f₀ (p₁ (-M.d₀ x.1)) + g.f₀ (f.f₀ x.1 + N.d₁ x.2) +
        -M.d₁ (s.h₀ x.1 - g.f₁ (p₀ x.1) + g.f₁ x.2)
      have a := hs₀ x.1
      have b := congrArg g.f₀ (hp₀ x.1)
      simp only [map_sub, map_add, map_neg, hg₁] at a b ⊢
      linear_combination (norm := module) -a - b
    · change x.2 - 0 = t.h₀ (p₁ (-M.d₀ x.1)) + -t.h₀ (f.f₀ x.1 + N.d₁ x.2) +
        (f.f₁ (s.h₀ x.1 - g.f₁ (p₀ x.1) + g.f₁ x.2) + N.d₀ (t.h₁ (p₀ x.1) + -t.h₁ x.2))
      have a := ht₁ x.2
      have b := ht₁ (p₀ x.1)
      have c : p₀ x.1 = f.f₁ (s.h₀ x.1) - t.h₀ (f.f₀ x.1) := rfl
      simp only [map_sub, map_add, map_neg, hp₀] at a b ⊢
      linear_combination (norm := module) b - a + c
  · rintro ⟨h₀, h₁, e₀, e₁⟩
    change M.X₁ × N.X₀ →ₗ[R] M.X₀ × N.X₁ at h₀
    change M.X₀ × N.X₁ →ₗ[R] M.X₁ × N.X₀ at h₁
    have l₀ (m : M.X₁) (n : N.X₀) : h₀ (-m, n) = h₀ (0, n) - h₀ (m, 0) := by
      rw [← map_sub]
      simp
    have l₁ (m : M.X₀) (n : N.X₁) : h₁ (-m, n) = h₁ (0, n) - h₁ (m, 0) := by
      rw [← map_sub]
      simp
    have e₀' (m : M.X₁) (n : N.X₀) : (m, n) - 0 = h₁ (-M.d₁ m, f.f₁ m + N.d₀ n) +
        (-M.d₀ (h₀ (m, n)).1, f.f₀ (h₀ (m, n)).1 + N.d₁ (h₀ (m, n)).2) :=
      LinearMap.congr_fun e₀ (m, n)
    have e₁' (m : M.X₀) (n : N.X₁) : (m, n) - 0 = h₀ (-M.d₀ m, f.f₀ m + N.d₁ n) +
        (-M.d₁ (h₁ (m, n)).1, f.f₁ (h₁ (m, n)).1 + N.d₀ (h₁ (m, n)).2) :=
      LinearMap.congr_fun e₁ (m, n)
    let g : N ⟶ M := ⟨LinearMap.fst R _ _ ∘ₗ h₀ ∘ₗ LinearMap.inr R _ _,
      LinearMap.fst R _ _ ∘ₗ h₁ ∘ₗ LinearMap.inr R _ _,
      LinearMap.ext fun n => by
        have := congrArg Prod.fst (e₀' 0 n)
        change (h₁ (0, N.d₀ n)).1 = M.d₀ (h₀ (0, n)).1
        simp at this
        linear_combination (norm := module) -this,
      LinearMap.ext fun n => by
        have := congrArg Prod.fst (e₁' 0 n)
        change (h₀ (0, N.d₁ n)).1 = M.d₁ (h₁ (0, n)).1
        simp at this
        linear_combination (norm := module) -this⟩
    have hfg : F.map (f ≫ g) = F.map (𝟙 M) := (Quotient.functor_map_eq_iff _ _ _).2
      ⟨⟨LinearMap.fst R _ _ ∘ₗ h₁ ∘ₗ LinearMap.inl R _ _,
        LinearMap.fst R _ _ ∘ₗ h₀ ∘ₗ LinearMap.inl R _ _,
        LinearMap.ext fun m => by
          have := congrArg Prod.fst (e₁' m 0)
          change (h₀ (0, f.f₀ m)).1 - m = (h₀ (M.d₀ m, 0)).1 + M.d₁ (h₁ (m, 0)).1
          simp [l₀] at this
          linear_combination (norm := module) -this,
        LinearMap.ext fun m => by
          have := congrArg Prod.fst (e₀' m 0)
          change (h₁ (0, f.f₁ m)).1 - m = (h₁ (M.d₁ m, 0)).1 + M.d₀ (h₀ (m, 0)).1
          simp [l₁] at this
          linear_combination (norm := module) -this⟩⟩
    have hgf : F.map (g ≫ f) = F.map (𝟙 N) := (Quotient.functor_map_eq_iff _ _ _).2
      ⟨⟨-(LinearMap.snd R _ _ ∘ₗ h₀ ∘ₗ LinearMap.inr R _ _),
        -(LinearMap.snd R _ _ ∘ₗ h₁ ∘ₗ LinearMap.inr R _ _),
        LinearMap.ext fun n => by
          have := congrArg Prod.snd (e₀' 0 n)
          change f.f₀ (h₀ (0, n)).1 - n = -(h₁ (0, N.d₀ n)).2 + N.d₁ (-(h₀ (0, n)).2)
          simp at this ⊢
          linear_combination (norm := module) -this,
        LinearMap.ext fun n => by
          have := congrArg Prod.snd (e₁' 0 n)
          change f.f₁ (h₁ (0, n)).1 - n = -(h₀ (0, N.d₁ n)).2 + N.d₀ (-(h₁ (0, n)).2)
          simp at this ⊢
          linear_combination (norm := module) -this⟩⟩
    exact ⟨F.map g, (F.map_comp f g).symm.trans (hfg.trans (F.map_id M)),
      (F.map_comp g f).symm.trans (hgf.trans (F.map_id N))⟩

/-- On `{2, 2}` over the integers, multiplication by `3` has a contractible cone: it is its own
inverse up to homotopy, as `3 * 3 - 1` is a multiple of `2`. -/
theorem contractible_three : Nonempty (Duplex.Homotopy
    (𝟙 (cone ((3 : ℤ) • 𝟙 (Duplex.rankOne (2 : ℤ) 2 (w := 4) rfl)))) 0) := by
  rw [← isIso_iff]
  let F := Quotient.functor (Duplex.homotopic.{0} (R := ℤ) (w := 4))
  let k := (3 : ℤ) • 𝟙 (Duplex.rankOne (2 : ℤ) 2 (w := 4) rfl)
  have h : F.map (k ≫ k) = F.map (𝟙 _) := (Quotient.functor_map_eq_iff _ _ _).2
    ⟨⟨(2 : ℤ) • LinearMap.id, (2 : ℤ) • LinearMap.id, LinearMap.ext fun (x : ℤ) => by
      change 3 * (3 * x) - x = 2 * (2 * x) + 2 * (2 * x)
      ring, LinearMap.ext fun (x : ℤ) => by
      change 3 * (3 * x) - x = 2 * (2 * x) + 2 * (2 * x)
      ring⟩⟩
  have h' := (F.map_comp k k).symm.trans (h.trans (F.map_id _))
  exact ⟨F.map k, h', h'⟩

/-- On `{2, 2}` over the integers, multiplication by `2` does not have a contractible cone. -/
theorem not_contractible_two : ¬ Nonempty (Duplex.Homotopy
    (𝟙 (cone ((2 : ℤ) • 𝟙 (Duplex.rankOne (2 : ℤ) 2 (w := 4) rfl)))) 0) := by
  rw [← isIso_iff]
  intro hk
  let F := Quotient.functor (Duplex.homotopic.{0} (R := ℤ) (w := 4))
  let k := (2 : ℤ) • 𝟙 (Duplex.rankOne (2 : ℤ) 2 (w := 4) rfl)
  obtain ⟨g, hg⟩ := F.map_surjective (inv (F.map k))
  obtain ⟨s⟩ : Duplex.homotopic (k ≫ g) (𝟙 _) := (Quotient.functor_map_eq_iff _ _ _).1 (by
    rw [Functor.map_comp, hg, IsIso.hom_inv_id, CategoryTheory.Functor.map_id])
  let a : ℤ →ₗ[ℤ] ℤ := g.f₀
  let b : ℤ →ₗ[ℤ] ℤ := s.h₁
  let c : ℤ →ₗ[ℤ] ℤ := s.h₀
  have h : a ((2 : ℤ) • 1) - 1 = b ((2 : ℤ) • 1) + 2 * c 1 := LinearMap.congr_fun s.eq₀ (1 : ℤ)
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  omega

end Published3.FactorizationConeSanity
