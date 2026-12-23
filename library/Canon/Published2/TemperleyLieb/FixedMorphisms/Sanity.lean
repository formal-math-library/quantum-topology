import Canon.Lemmas.Links2.TemperleyLieb.ClaspKills
import Canon.Published2.TemperleyLieb.FixedMorphisms
import Canon.TemperleyLieb.JonesWenzl.Sanity

/-!
# Tests for the morphisms fixed by an element of a Temperley–Lieb algebra
-/

namespace Published2.TemperleyLieb.FixedMorphismsSanity

open CategoryTheory TemperleyLiebB

universe u

variable {k : Type u} [CommRing k] {δ : k} {m n : ℕ}

/-- The unit fixes every morphism. -/
theorem fixedMorphisms_one (n : ℕ) : fixedMorphisms (1 : TL k δ m) n = ⊤ :=
  eq_top_iff.2 fun x _ => Category.id_comp x

/-- Zero fixes only zero. -/
theorem fixedMorphisms_zero (n : ℕ) : fixedMorphisms (0 : TL k δ m) n = ⊥ :=
  eq_bot_iff.2 fun _ hx => Eq.trans (Eq.symm hx) Limits.zero_comp

/-- What is placed above an idempotent is fixed by it. -/
theorem comp_mem_fixedMorphisms {P : TL k δ m} (hP : P * P = P)
    (x : TLCat.obj k δ m ⟶ TLCat.obj k δ n) :
    (P : TLCat.obj k δ m ⟶ TLCat.obj k δ m) ≫ x ∈ fixedMorphisms P n :=
  (Category.assoc _ _ x).symm.trans (congrArg (· ≫ x) hP)

/-- The endomorphisms fixed by a Jones–Wenzl idempotent are its multiples. -/
theorem mem_fixedMorphisms_iff_of_isJonesWenzlIdempotent {P : TL k δ m}
    (hP : IsJonesWenzlIdempotent P) (x : TL k δ m) :
    (x : TLCat.obj k δ m ⟶ TLCat.obj k δ m) ∈ fixedMorphisms P m ↔ ∃ c : k, x = c • P := by
  have h := (isInternalClasp_iff_isJonesWenzlIdempotent P).2 hP
  have key : x * P = TL.eps k δ m x • P :=
    TL.mul_clasp (fun _ hD => TL.basis_mul_clasp h.1 (fun _ h' => h.mul_basis h') hD) x
  constructor
  · exact fun hx => ⟨_, Eq.trans (Eq.symm hx) key⟩
  · rintro ⟨c, rfl⟩
    exact show (c • P) * P = c • P by rw [smul_mul_assoc, hP.1]

/-- A diagram with an arc between two bottom points is not fixed by a Jones–Wenzl idempotent. -/
theorem single_notMem_fixedMorphisms [Nontrivial k] {P : TL k δ m} (hP : IsJonesWenzlIdempotent P)
    {D : Diagram m n} (hD : ¬ D.IsMonic) :
    (Finsupp.single D 1 : TLCat.obj k δ m ⟶ TLCat.obj k δ n) ∉ fixedMorphisms P n := by
  intro h
  have h1 := comp_eq_zero ((isInternalClasp_iff_isJonesWenzlIdempotent P).2 hP)
    ((mem_capSubmodule_iff _).2 (single_mem_capSpan hD (1 : k)))
  exact one_ne_zero (Finsupp.single_eq_zero.1 (Eq.trans (Eq.symm h) h1))

end Published2.TemperleyLieb.FixedMorphismsSanity
