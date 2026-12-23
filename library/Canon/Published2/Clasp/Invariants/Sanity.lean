/-
Tests for the invariants of rows of clasped strands.
-/
import Canon.Lemmas.TemperleyLieb.CapSpan
import Canon.Lemmas.TemperleyLieb.FusionStep
import Canon.Lemmas.TemperleyLieb.JonesWenzl
import Canon.Lemmas.TemperleyLieb.Monoidal
import Canon.Published2.Clasp.Invariants
import Mathlib.CategoryTheory.Idempotents.Karoubi

/-!
# Tests for the invariants of rows of clasped strands

* For clasps that are idempotents, the invariants are the morphisms that the clasps fix, and these
  are the morphisms to the unit from the direct summand given by the clasps, in the idempotent
  completion.
* Without clasps all morphisms to the unit are invariants.
* In the Temperley–Lieb category, with the Jones–Wenzl idempotents as clasps: one clasp on `n ≥ 1`
  strands has no invariant except zero, as each diagram joins two of its strands; two single strands
  have the cap.
-/

namespace Published2.Clasp.InvariantsSanity

universe u v w

open CategoryTheory MonoidalCategory

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {α : Type w} {V : α → C}

/-- Property. Idempotents side by side are an idempotent. -/
theorem row_comp_row (p : ∀ c, V c ⟶ V c) (hp : ∀ c, p c ≫ p c = p c) (s : List α) :
    row p s ≫ row p s = row p s := by
  induction s with
  | nil => exact Category.comp_id _
  | cons c s ih => exact (tensorHom_comp_tensorHom _ _ _ _).trans (by rw [hp, ih]; rfl)

/-- Property. A row of strands without clasps is an identity. -/
theorem row_id (s : List α) : row (fun c => 𝟙 (V c)) s = 𝟙 (Skein.tensorWord V s) := by
  induction s with
  | nil => rfl
  | cons c s ih => exact (congrArg (𝟙 (V c) ⊗ₘ ·) ih).trans (id_tensorHom_id _ _)

variable (k : Type*) [CommRing k] [Preadditive C] [Linear k C]

/-- Property. For idempotent clasps, the invariants are the morphisms that the clasps fix. -/
theorem mem_invariants_iff (p : ∀ c, V c ⟶ V c) (hp : ∀ c, p c ≫ p c = p c) (s : List α)
    (f : Skein.tensorWord V s ⟶ 𝟙_ C) : f ∈ invariants k p s ↔ row p s ≫ f = f := by
  refine ⟨?_, fun h => ⟨f, h⟩⟩
  rintro ⟨g, rfl⟩
  change row p s ≫ row p s ≫ g = row p s ≫ g
  rw [← Category.assoc, row_comp_row p hp]

/-- Link. For idempotent clasps, the invariants are the morphisms to the unit of the direct summand
that the clasps project to, an object of Mathlib's idempotent completion. -/
theorem mem_invariants_iff_exists_karoubi (p : ∀ c, V c ⟶ V c) (hp : ∀ c, p c ≫ p c = p c)
    (s : List α) (f : Skein.tensorWord V s ⟶ 𝟙_ C) :
    f ∈ invariants k p s ↔
      ∃ g : (⟨Skein.tensorWord V s, row p s, row_comp_row p hp s⟩ : Idempotents.Karoubi C) ⟶
        (Idempotents.toKaroubi C).obj (𝟙_ C), g.f = f := by
  rw [mem_invariants_iff k p hp]
  refine ⟨fun h => ⟨⟨f, ?_⟩, rfl⟩, ?_⟩
  · exact ((congrArg (row p s ≫ ·) (Category.comp_id f)).trans h)
  · rintro ⟨g, rfl⟩
    exact Idempotents.Karoubi.p_comp g

/-- Value. Without clasps, all morphisms to the unit are invariants. -/
theorem invariants_id (s : List α) : invariants k (fun c => 𝟙 (V c)) s = ⊤ := by
  refine top_unique fun f _ => ⟨f, ?_⟩
  change row _ s ≫ f = f
  rw [row_id, Category.id_comp]

end General

section TemperleyLieb

open TemperleyLiebB

variable {k : Type u} [CommRing k] {δ : k}

/-- A Jones–Wenzl idempotent on `n ≥ 1` strands followed by any morphism to the unit is zero, as
every diagram joins two neighbouring strands. -/
theorem clasp_comp (hδ : IsUnit δ) {n : ℕ} (hn : 0 < n) {P : TL k δ n} (hP : IsInternalClasp P)
    (f : Diagram n 0 →₀ k) : compose δ P f = 0 := by
  refine compose_eq_zero_of_mem_capSpan hδ (fun i hi => ?_) fun d _ => d.not_isMonic_of_lt hn
  have e : (show Diagram n n →₀ k from TL.gen k δ i hi) =
      Finsupp.single (Diagram.cupCap i hi) 1 := TL.basis_apply _
  rw [← e]
  exact ((isInternalClasp_iff_isJonesWenzlIdempotent _).1 hP).2.2 i hi

/-- Value. In the Temperley–Lieb category, one Jones–Wenzl idempotent on `n ≥ 1` strands has no
invariant except zero. -/
theorem invariants_clasp (hδ : IsUnit δ) (P : ∀ n, TLCat.obj k δ n ⟶ TLCat.obj k δ n)
    (hP : ∀ n, IsInternalClasp (δ := δ) (P n)) {n : ℕ} (hn : 0 < n) :
    invariants k P [n] = ⊥ := by
  have h1 : row P [n] = P n := tensorLin_id_zero _
  refine eq_bot_iff.2 ?_
  rintro _ ⟨f, rfl⟩
  exact (congrArg (· ≫ f) h1).trans (clasp_comp hδ hn (hP n) f)

/-- Value. The same for the Jones–Wenzl idempotent on two strands as the second clasp of a row,
after the one on no strand. -/
theorem invariants_clasp_second (hδ : IsUnit δ) :
    invariants k (V := TLCat.obj k δ) (fun n => jonesWenzl k δ n) [0, 2] = ⊥ := by
  have h1 : row (V := TLCat.obj k δ) (fun n => jonesWenzl k δ n) [0, 2] = jonesWenzl k δ 2 :=
    eq_of_heq ((tensorLin_id_zero_left_heq _).trans (heq_of_eq (tensorLin_id_zero _)))
  have h2 : IsInternalClasp (jonesWenzl k δ 2) := isInternalClasp_jonesWenzl fun j hj => by
    interval_cases j <;> simp [hδ]
  refine eq_bot_iff.2 ?_
  rintro _ ⟨f, rfl⟩
  exact (congrArg (· ≫ f) h1).trans (clasp_comp hδ two_pos h2 f)

/-- Value. Two single strands, whose Jones–Wenzl idempotents are identities, have an invariant that
is not zero, the cap. -/
theorem invariants_two_strands [Nontrivial k] :
    invariants k (V := TLCat.obj k δ) (fun n => jonesWenzl k δ n) [1, 1] ≠ ⊥ := by
  have h1 : row (V := TLCat.obj k δ) (fun n => jonesWenzl k δ n) [1, 1] = 𝟙 _ :=
    row_id (V := TLCat.obj k δ) [1, 1]
  refine Submodule.ne_bot_iff _ |>.2 ⟨(Finsupp.single Diagram.cap 1 : Diagram 2 0 →₀ k),
    ⟨_, (congrArg (· ≫ _) h1).trans (Category.id_comp _)⟩, ?_⟩
  exact Finsupp.single_ne_zero.2 one_ne_zero

end TemperleyLieb

end Published2.Clasp.InvariantsSanity
