import Canon.Published2.KnotDGA.TameAutomorphism
import Mathlib.Tactic.NormNum

/-!
# Tests of tame automorphisms

The tame automorphisms are the tame isomorphisms of the algebra without differential to itself, they
are invertible and keep degrees, and they may change a generator by others of the same degree only.
-/

namespace Published2.KnotDGA.TameAutomorphismSanity

open KnotContact NgDGA

variable {R : Type*} [CommRing R] {X M : Type*} [AddCommMonoid M] {deg : X → M}

/-- The algebra map of a permutation of the generators. -/
private noncomputable abbrev P (R : Type*) [CommRing R] {X : Type*} (σ : Equiv.Perm X) :
    FreeAlgebra R X →ₐ[R] FreeAlgebra R X :=
  FreeAlgebra.lift R fun x => FreeAlgebra.ι R (σ x)

/-- The composites of elementary automorphisms. -/
private abbrev elementary (R : Type*) [CommRing R] (deg : X → M) :
    Submonoid (FreeAlgebra R X →ₐ[R] FreeAlgebra R X) :=
  .closure {F | IsElementaryAutomorphism deg 0 0 F}

/-- A permutation carries an elementary automorphism to one. -/
private theorem conj {σ : Equiv.Perm X} (hσ : ∀ x, deg (σ x) = deg x)
    {E : FreeAlgebra R X →ₐ[R] FreeAlgebra R X} (hE : IsElementaryAutomorphism deg 0 0 E) :
    ∃ E', IsElementaryAutomorphism deg 0 0 E' ∧ P R σ * E = E' * P R σ := by
  obtain ⟨⟨x, u, v, hv, hv', hx, hy⟩, -⟩ := hE
  refine ⟨P R σ * E * P R σ.symm, ⟨⟨σ x, u, P R σ v, ?_, ?_, ?_, fun y h => ?_⟩, by simp⟩, ?_⟩
  · rw [hσ]
    exact map_mem_homog (fun y => by simpa [hσ] using ι_mem_homog (R := R) deg (σ y)) hv
  · have := Subalgebra.mem_map.2 ⟨v, hv', (rfl : P R σ v = _)⟩
    rw [AlgHom.map_adjoin] at this
    refine Algebra.adjoin_mono ?_ this
    rintro _ ⟨_, ⟨y, h, rfl⟩, rfl⟩
    exact ⟨σ y, by simpa using h, by simp⟩
  · simp [hx]
  · simp [hy (σ.symm y) (by simpa [Equiv.symm_apply_eq] using h)]
  · exact FreeAlgebra.hom_ext (funext fun y => by simp)

/-- A permutation carries a composite of elementary automorphisms to one. -/
private theorem conj_mem {σ : Equiv.Perm X} (hσ : ∀ x, deg (σ x) = deg x)
    {G : FreeAlgebra R X →ₐ[R] FreeAlgebra R X} (hG : G ∈ elementary R deg) :
    ∃ G' ∈ elementary R deg, P R σ * G = G' * P R σ := by
  induction hG using Submonoid.closure_induction_left with
  | one => exact ⟨1, one_mem _, rfl⟩
  | mul_left E hE G _ ih =>
    obtain ⟨G', hG', h⟩ := ih
    obtain ⟨E', hE', h'⟩ := conj hσ hE
    exact ⟨E' * G', mul_mem (Submonoid.subset_closure hE') hG', by
      rw [← mul_assoc, h', mul_assoc, h, mul_assoc]⟩

/-- A tame automorphism is a permutation of the generators, followed by elementary automorphisms. -/
private theorem exists_eq_mul {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R X}
    (hF : F ∈ tameMonoid R deg) : ∃ σ : Equiv.Perm X, (∀ x, deg (σ x) = deg x) ∧
      ∃ G ∈ elementary R deg, F = G * P R σ := by
  induction hF using Submonoid.closure_induction_left with
  | one => exact ⟨1, fun _ => rfl, 1, one_mem _, FreeAlgebra.hom_ext (funext fun y => by simp)⟩
  | mul_left E hE F _ ih =>
    obtain ⟨σ, hσ, G, hG, rfl⟩ := ih
    rcases hE with hE | ⟨τ, hτ, hE⟩
    · exact ⟨σ, hσ, E * G, mul_mem (Submonoid.subset_closure hE) hG, (mul_assoc ..).symm⟩
    · obtain rfl : E = P R τ := FreeAlgebra.hom_ext (funext fun y => by simp [hE])
      obtain ⟨G', hG', h⟩ := conj_mem hτ hG
      refine ⟨τ * σ, fun x => (hτ _).trans (hσ x), G', hG', ?_⟩
      rw [← mul_assoc, h, mul_assoc]
      exact congrArg _ (FreeAlgebra.hom_ext (funext fun y => by simp))

/-- The tame automorphisms are the tame isomorphisms from the free algebra to itself for the zero
differentials. -/
theorem mem_tameMonoid {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R X} :
    F ∈ tameMonoid R deg ↔ IsTameIsomorphism deg deg 0 0 F := by
  constructor
  · intro hF
    obtain ⟨σ, hσ, G, hG, rfl⟩ := exists_eq_mul hF
    refine ⟨σ, 0, G, hσ, by simp, ?_, rfl⟩
    clear hF
    induction hG using Submonoid.closure_induction_left with
    | one => exact .refl
    | mul_left E hE G _ ih => exact ih.tail ⟨E, hE, rfl⟩
  · rintro ⟨σ, D₀, G, hσ, -, hG, rfl⟩
    have h : ∀ s, Relation.ReflTransGen (fun s t : (FreeAlgebra R X →ₗ[R] FreeAlgebra R X) ×
        (FreeAlgebra R X →ₐ[R] FreeAlgebra R X) =>
        ∃ E, IsElementaryAutomorphism deg s.1 t.1 E ∧ t.2 = E * s.2) (D₀, 1) s →
        s.2 ∈ tameMonoid R deg := fun s hs => by
      induction hs with
      | refl => exact one_mem _
      | tail _ h ih =>
        obtain ⟨E, hE, h⟩ := h
        exact h ▸ mul_mem (Submonoid.subset_closure (.inl ⟨hE.1, by simp⟩)) ih
    exact mul_mem (h _ hG) (Submonoid.subset_closure (.inr ⟨σ, hσ, by simp⟩))

/-- Tame automorphisms are invertible. -/
theorem isUnit_of_mem_tameMonoid {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R X}
    (hF : F ∈ tameMonoid R deg) : IsUnit F := by
  classical
  refine (Submonoid.closure_le (S := IsUnit.submonoid _)).2 (fun E hE => ?_) hF
  rcases hE with ⟨⟨x, u, v, -, hv, hx, h⟩, -⟩ | ⟨σ, -, h⟩
  · let E' : FreeAlgebra R X →ₐ[R] FreeAlgebra R X := FreeAlgebra.lift R fun y =>
      if y = x then ((u⁻¹ : Rˣ) : R) • (FreeAlgebra.ι R x - v) else FreeAlgebra.ι R y
    have hE' (y : X) : E' (FreeAlgebra.ι R y) =
        if y = x then ((u⁻¹ : Rˣ) : R) • (FreeAlgebra.ι R x - v) else FreeAlgebra.ι R y :=
      FreeAlgebra.lift_ι_apply ..
    have fix (G : FreeAlgebra R X →ₐ[R] FreeAlgebra R X)
        (hG : ∀ y, y ≠ x → G (FreeAlgebra.ι R y) = FreeAlgebra.ι R y) : G v = v := by
      refine (Algebra.adjoin_le (S := AlgHom.equalizer G (AlgHom.id R _)) ?_ hv : _)
      rintro _ ⟨y, hy, rfl⟩
      exact hG y hy
    refine ⟨⟨E, E', FreeAlgebra.hom_ext (funext fun y => ?_),
      FreeAlgebra.hom_ext (funext fun y => ?_)⟩, rfl⟩ <;>
    rcases eq_or_ne y x with rfl | hy
    · simp [hE', hx, fix E h, smul_smul]
    · simp [hE', hy, h y hy]
    · simp [hE', hx, fix E' fun y hy => by simp [hE', hy], smul_smul]
    · simp [hE', hy, h y hy]
  · exact ⟨⟨E, P R σ.symm, FreeAlgebra.hom_ext (funext fun y => by simp [h]),
      FreeAlgebra.hom_ext (funext fun y => by simp [h])⟩, rfl⟩

/-- Tame automorphisms keep degrees. -/
theorem map_mem_homog_of_mem_tameMonoid {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R X}
    (hF : F ∈ tameMonoid R deg) {k : M} {p : FreeAlgebra R X} (hp : p ∈ homog R deg k) :
    F p ∈ homog R deg k := by
  induction hF using Submonoid.closure_induction_left generalizing p with
  | one => exact hp
  | mul_left E hE F _ ih =>
    refine map_mem_homog (F := E) (fun x => ?_) (ih hp)
    rcases hE with ⟨⟨y, u, v, hv, -, hy, h⟩, -⟩ | ⟨σ, hσ, h⟩
    · rcases eq_or_ne x y with rfl | hx
      · rw [hy]
        exact add_mem (Submodule.smul_mem _ _ (ι_mem_homog deg x)) hv
      · rw [h x hx]
        exact ι_mem_homog deg x
    · rw [h x, ← hσ x]
      exact ι_mem_homog deg (σ x)

/-- A generator of degree `2` may be changed by the square of one of degree `1`, and the two
generators may not be exchanged. -/
theorem tame_two (deg : Bool → ℕ) (h₀ : deg false = 2) (h₁ : deg true = 1) :
    let x := FreeAlgebra.ι (X := Bool) ℚ
    FreeAlgebra.lift ℚ (fun i => bif i then x true else x false + x true * x true) ∈ tameMonoid ℚ deg ∧
      FreeAlgebra.lift ℚ (fun i => x !i) ∉ tameMonoid ℚ deg := by
  intro x
  constructor
  · refine Submonoid.subset_closure
      (.inl ⟨⟨false, 1, x true * x true, ?_, ?_, ?_, fun y hy => ?_⟩, by simp⟩)
    · rw [h₀, ← one_add_one_eq_two, ← h₁]
      exact mul_mem_homog (ι_mem_homog deg true) (ι_mem_homog deg true)
    · have h : x true ∈ Algebra.adjoin ℚ (x '' {false}ᶜ) := Algebra.subset_adjoin ⟨true, by simp, rfl⟩
      exact mul_mem h h
    · simp [x]
    · obtain rfl : y = true := by simpa using hy
      exact FreeAlgebra.lift_ι_apply ..
  · intro h
    have h' := map_mem_homog_of_mem_tameMonoid h (ι_mem_homog deg false)
    rw [FreeAlgebra.lift_ι_apply, h₀] at h'
    have e := congrArg (FreeAlgebra.lift ℚ fun _ => (1 : ℚ)) (parity_of_mem_homog h')
    norm_num [x, h₁] at e

/-- Two generators may be exchanged exactly if they have the same degree, and a generator may not be
sent to its negative. -/
theorem isGeneratorPermutation_two (deg : Bool → ℕ) :
    let x := FreeAlgebra.ι (X := Bool) ℚ
    (IsGeneratorPermutation deg (FreeAlgebra.lift ℚ fun i => x !i) ↔ deg true = deg false) ∧
      ¬ IsGeneratorPermutation deg (FreeAlgebra.lift ℚ fun i => bif i then x i else -x i) := by
  intro x
  refine ⟨⟨fun ⟨σ, hσ, h⟩ => ?_, fun h => ⟨Bool.involutive_not.toPerm, ?_, fun i => ?_⟩⟩, fun ⟨σ, _, h⟩ => ?_⟩
  · have h' := h false
    rw [FreeAlgebra.lift_ι_apply] at h'
    rw [← hσ false, ← FreeAlgebra.ι_injective h']
    rfl
  · rintro (_ | _) <;> simp [h]
  · exact FreeAlgebra.lift_ι_apply ..
  · have e := congrArg (FreeAlgebra.lift ℚ fun _ => (1 : ℚ)) (h false)
    norm_num [x] at e

end Published2.KnotDGA.TameAutomorphismSanity
