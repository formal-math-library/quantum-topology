import Canon.RepresentationTheory.Semisimplification.JordanHolder
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Linarith

universe v u

open CategoryTheory Limits

namespace JordanHolderSanity

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The one-step filtration `X ⊇ 0`, jumping between `0` and `1`, with bounds `-1` and `1`. -/
noncomputable def trivialFiltration (X : C) : FiniteFiltration X where
  step p := if p ≤ 0 then ⊤ else ⊥
  antitone p q h := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact bot_le | (exfalso; omega)
  lo := -1
  hi := 1
  step_lo := by simp only [Int.reduceNeg, Left.neg_nonpos_iff, zero_le_one, ↓reduceIte]
  step_hi := by simp only [Int.reduceLE, ↓reduceIte]

lemma isZero_cokernel_ofLE_of_eq {X : C} (A B : Subobject X) (h : A ≤ B) (e : A = B) :
    IsZero (cokernel (Subobject.ofLE A B h)) := by
  subst e
  rw [Subobject.ofLE_refl]
  exact isZero_cokernel_of_epi _

lemma cokernel_ofLE_bot_top {X : C} (A B : Subobject X) (h : A ≤ B) (hA : A = ⊥) (hB : B = ⊤) :
    Nonempty (cokernel (Subobject.ofLE A B h) ≅ X) := by
  subst hA hB
  have h0 : Subobject.ofLE (⊥ : Subobject X) ⊤ h = 0 :=
    ((isZero_zero C).of_iso Subobject.botCoeIsoZero).eq_of_src _ _
  have : IsIso (⊤ : Subobject X).arrow := (Subobject.isIso_arrow_iff_eq_top _).mpr rfl
  exact ⟨cokernelIsoOfEq h0 ≪≫ cokernelZeroIsoTarget ≪≫ asIso (⊤ : Subobject X).arrow⟩

lemma cokernel_ofLE_congr {X : C} {A A' B B' : Subobject X} (h : A ≤ B) (h' : A' ≤ B')
    (hA : A = A') (hB : B = B') :
    Nonempty (cokernel (Subobject.ofLE A B h) ≅ cokernel (Subobject.ofLE A' B' h')) := by
  subst hA hB
  exact ⟨Iso.refl _⟩

lemma cokernel_ofLE_bot {X : C} (A B : Subobject X) (h : A ≤ B) (hA : A = ⊥) :
    Nonempty (cokernel (Subobject.ofLE A B h) ≅ (B : C)) := by
  subst hA
  have h0 : Subobject.ofLE (⊥ : Subobject X) B h = 0 :=
    ((isZero_zero C).of_iso Subobject.botCoeIsoZero).eq_of_src _ _
  exact ⟨cokernelIsoOfEq h0 ≪≫ cokernelZeroIsoTarget⟩

lemma cokernel_ofLE_top {X : C} (A B : Subobject X) (h : A ≤ B) (hB : B = ⊤) :
    Nonempty (cokernel (Subobject.ofLE A B h) ≅ cokernel A.arrow) := by
  subst hB
  have : IsIso (⊤ : Subobject X).arrow := (Subobject.isIso_arrow_iff_eq_top _).mpr rfl
  exact ⟨cokernel.mapIso _ _ (Iso.refl _) (asIso (⊤ : Subobject X).arrow)
    (by rw [asIso_hom, Subobject.ofLE_arrow, Iso.refl_hom, Category.id_comp])⟩

lemma trivialFiltration_step_succ (X : C) (p : ℤ) (hp : p ≠ 0) :
    (trivialFiltration X).step (p + 1) = (trivialFiltration X).step p := by
  show (if p + 1 ≤ 0 then ⊤ else ⊥) = if p ≤ 0 then ⊤ else ⊥
  split_ifs <;> first | rfl | (exfalso; omega)

lemma isZero_trivialFiltration_gr (X : C) (p : ℤ) (hp : p ≠ 0) :
    IsZero ((trivialFiltration X).gr p) :=
  isZero_cokernel_ofLE_of_eq _ _ _ (trivialFiltration_step_succ X p hp)

/-- The graded piece `Gr^0` of the one-step filtration `X ⊇ 0` is `X`: catches `Gr^p` taken as a
sub (kernel) instead of the quotient `F^p / F^{p+1}`, or the increasing convention.
Catalogue: rt-def-finite-filtration. -/
theorem trivialFiltration_gr_zero (X : C) : Nonempty ((trivialFiltration X).gr 0 ≅ X) :=
  cokernel_ofLE_bot_top _ _ _
    (by show (if (0 : ℤ) + 1 ≤ 0 then ⊤ else ⊥) = ⊥; simp only [zero_add, Int.reduceLE, ↓reduceIte])
    (by show (if (0 : ℤ) ≤ 0 then ⊤ else ⊥) = ⊤; simp only [le_refl, ↓reduceIte])

/-- The graded pieces of a finite filtration vanish outside `[lo, hi)`: catches a dropped bound
`F^lo = X` or `F^hi = 0` (the filtration would not be finite).
Catalogue: rt-def-finite-filtration. -/
theorem isZero_gr_of_lt_lo_or_hi_le {X : C} (F : FiniteFiltration X) (p : ℤ)
    (hp : p < F.lo ∨ F.hi ≤ p) : IsZero (F.gr p) := by
  refine isZero_cokernel_ofLE_of_eq _ _ _ ?_
  rcases hp with hp | hp
  · have h1 := F.antitone (show p + 1 ≤ F.lo by omega)
    have h2 := F.antitone (show p ≤ F.lo by omega)
    rw [F.step_lo] at h1 h2
    rw [eq_top_iff.mpr h1, eq_top_iff.mpr h2]
  · have h1 := F.antitone (show F.hi ≤ p + 1 by omega)
    have h2 := F.antitone (show F.hi ≤ p by omega)
    rw [F.step_hi] at h1 h2
    rw [eq_bot_iff.mpr h1, eq_bot_iff.mpr h2]

/-- The one-step filtration `X ⊇ 0` is Jordan–Hölder iff `X` is simple or zero: catches
⸢irreducible⸣ without ⸢or zero⸣ (the zero pieces `Gr^p`, `p ≠ 0`, would be excluded).
Catalogue: rt-def-jordan-h-lder-filtration. -/
theorem trivialFiltration_isJordanHolder_iff (X : C) :
    (trivialFiltration X).IsJordanHolder ↔ Simple X ∨ IsZero X := by
  obtain ⟨e⟩ := trivialFiltration_gr_zero X
  constructor
  · intro h
    rcases h 0 with hs | hz
    · exact Or.inl (Simple.of_iso e.symm)
    · exact Or.inr (hz.of_iso e.symm)
  · intro h p
    by_cases hp : p = 0
    · subst hp
      rcases h with hs | hz
      · exact Or.inl (Simple.of_iso e)
      · exact Or.inr (hz.of_iso e)
    · exact Or.inr (isZero_trivialFiltration_gr X p hp)

lemma isZero_gr_of_isZero {X : C} (hX : IsZero X) (F : FiniteFiltration X) (p : ℤ) :
    IsZero (F.gr p) :=
  (IsZero.iff_id_eq_zero _).mpr <|
    coequalizer.hom_ext ((IsZero.of_mono (F.step p).arrow hX).eq_of_src _ _)

/-- Degenerate case: every finite filtration of a zero object is Jordan–Hölder (all graded pieces
are zero); catches ⸢irreducible⸣ without ⸢or zero⸣.
Catalogue: rt-def-jordan-h-lder-filtration. -/
theorem isJordanHolder_of_isZero {X : C} (hX : IsZero X) (F : FiniteFiltration X) :
    F.IsJordanHolder :=
  fun p => Or.inr (isZero_gr_of_isZero hX F p)

/-- If only the graded piece `Gr^p` (with `lo ≤ p < hi`) is nonzero, `gr(X) ≅ Gr^p`: catches an
associated graded that is a single fixed piece (e.g. `Gr^lo`) or a product over the wrong range.
Catalogue: rt-con-associated-graded-jordan-h-lder-filtration. -/
theorem assocGraded_iso_of_isZero {X : C} (F : FiniteFiltration X) (p : ℤ)
    (hp : p ∈ Finset.Ico F.lo F.hi) (h : ∀ q, q ≠ p → IsZero (F.gr q)) :
    Nonempty (F.assocGraded ≅ F.gr p) := by
  let f : Finset.Ico F.lo F.hi → C := fun q => F.gr q
  let j : Finset.Ico F.lo F.hi := ⟨p, hp⟩
  refine ⟨(Iso.mk (biproduct.π f j) (biproduct.ι f j) ?_ (biproduct.ι_π_self f j) : ⨁ f ≅ f j)⟩
  refine biproduct.hom_ext' _ _ fun i => ?_
  by_cases hi : i = j
  · rw [hi, biproduct.ι_π_self_assoc, Category.comp_id]
  · exact (h i.1 fun e => hi (Subtype.ext e)).eq_of_src _ _

/-- Test (Simpson: if `E` is already stable, `gr(E) = E`): the one-step filtration has
`gr(X) ≅ X`; catches `Gr^lo` (here zero) in place of the sum, and kernels for cokernels.
Catalogue: rt-con-associated-graded-jordan-h-lder-filtration. -/
theorem assocGraded_trivialFiltration (X : C) :
    Nonempty ((trivialFiltration X).assocGraded ≅ X) := by
  obtain ⟨e⟩ := assocGraded_iso_of_isZero (trivialFiltration X) 0
    (by
      show (0 : ℤ) ∈ Finset.Ico (-1) 1
      simp only [Int.reduceNeg, Finset.mem_Ico, Left.neg_nonpos_iff, zero_le_one, zero_lt_one,
        and_self])
    fun q hq => isZero_trivialFiltration_gr X q hq
  obtain ⟨e'⟩ := trivialFiltration_gr_zero X
  exact ⟨e ≪≫ e'⟩

/-- Degenerate case: the associated graded of any finite filtration of a zero object is zero;
catches a carrier that adds a fixed nonzero summand.
Catalogue: rt-con-associated-graded-jordan-h-lder-filtration. -/
theorem isZero_assocGraded_of_isZero {X : C} (hX : IsZero X) (F : FiniteFiltration X) :
    IsZero F.assocGraded :=
  (IsZero.iff_id_eq_zero _).mpr <|
    biproduct.hom_ext' _ _ fun j => (isZero_gr_of_isZero hX F j.1).eq_of_src _ _

lemma step_eq_of_isZero_gr {X : C} (F : FiniteFiltration X) (p : ℤ) (h : IsZero (F.gr p)) :
    F.step (p + 1) = F.step p := by
  have : Epi (Subobject.ofLE (F.step (p + 1)) (F.step p) (F.antitone (by omega))) :=
    Preadditive.epi_of_isZero_cokernel _ h
  have : IsIso (Subobject.ofLE (F.step (p + 1)) (F.step p) (F.antitone (by omega))) :=
    isIso_of_mono_of_epi _
  exact le_antisymm (F.antitone (by omega)) (Subobject.le_of_comm
    (inv (Subobject.ofLE (F.step (p + 1)) (F.step p) (F.antitone (by omega))))
    (by rw [IsIso.inv_comp_eq, Subobject.ofLE_arrow]))

lemma isZero_of_isZero_assocGraded {X : C} (F : FiniteFiltration X) (h : IsZero F.assocGraded) :
    IsZero X := by
  have h' : IsZero (⨁ fun q : Finset.Ico F.lo F.hi => F.gr q) := h
  have hgr : ∀ p ∈ Finset.Ico F.lo F.hi, IsZero (F.gr p) := fun p hp =>
    (IsZero.iff_id_eq_zero _).mpr <| by
      rw [← biproduct.ι_π_self (fun q : Finset.Ico F.lo F.hi => F.gr q) ⟨p, hp⟩,
        h'.eq_of_tgt (biproduct.ι _ _) 0, zero_comp]
  have key : ∀ n : ℕ, F.lo + n ≤ F.hi → F.step (F.lo + n) = ⊤ := by
    intro n
    induction n with
    | zero => intro _; rw [Int.natCast_zero, add_zero, F.step_lo]
    | succ n ih =>
      intro hn
      rw [Int.natCast_succ, ← add_assoc,
        step_eq_of_isZero_gr F _ (hgr _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)), ih (by omega)]
  by_contra hX
  have := Subobject.nontrivial_of_not_isZero hX
  by_cases hle : F.lo ≤ F.hi
  · have hbt := key (F.hi - F.lo).toNat (by omega)
    rw [show F.lo + ((F.hi - F.lo).toNat : ℤ) = F.hi by omega, F.step_hi] at hbt
    exact bot_ne_top hbt
  · have := F.antitone (show F.hi ≤ F.lo by omega)
    rw [F.step_lo, F.step_hi] at this
    exact top_ne_bot (le_bot_iff.mp this)

/-- A simple object is a constituent of itself: catches a constituent predicate that is empty or
asks for a subobject rather than a graded piece.
Catalogue: rt-def-jordan-h-lder-constituents-semisimplification. -/
theorem isJordanHolderConstituent_self (X : C) [Simple X] : IsJordanHolderConstituent X X := by
  obtain ⟨e⟩ := trivialFiltration_gr_zero X
  exact ⟨trivialFiltration X, (trivialFiltration_isJordanHolder_iff X).mpr (Or.inl ‹_›), 0,
    fun hz => Simple.not_isZero X (hz.of_iso e.symm), ⟨e⟩⟩

/-- Every constituent is simple (irreducible): catches zero graded pieces allowed as constituents
("the nonzero graded pieces").
Catalogue: rt-def-jordan-h-lder-constituents-semisimplification. -/
theorem simple_of_isJordanHolderConstituent {X Y : C} (h : IsJordanHolderConstituent X Y) :
    Simple Y := by
  obtain ⟨F, hF, p, hnz, ⟨e⟩⟩ := h
  rcases hF p with hs | hz
  · exact Simple.of_iso e.symm
  · exact absurd hz hnz

/-- Non-instance: a zero object has no constituents; catches zero graded pieces allowed.
Catalogue: rt-def-jordan-h-lder-constituents-semisimplification. -/
theorem not_isJordanHolderConstituent_of_isZero {X : C} (hX : IsZero X) (Y : C) :
    ¬ IsJordanHolderConstituent X Y := by
  rintro ⟨F, -, p, hnz, -⟩
  exact hnz (isZero_gr_of_isZero hX F p)

/-- A simple object is its own semisimplification; catches an empty relation or a
semisimplification formed from kernels.
Catalogue: rt-def-jordan-h-lder-constituents-semisimplification. -/
theorem isSemisimplification_self (X : C) [Simple X] : IsSemisimplification X X :=
  ⟨trivialFiltration X, (trivialFiltration_isJordanHolder_iff X).mpr (Or.inl ‹_›),
    assocGraded_trivialFiltration X⟩

/-- A semisimplification is semisimple, a finite direct sum of simple-or-zero objects: catches a
dropped Jordan–Hölder condition (any finite filtration, e.g. `X ⊇ 0` for non-semisimple `X`).
Catalogue: rt-def-jordan-h-lder-constituents-semisimplification. -/
theorem isSemisimplification_semisimple {X S : C} (h : IsSemisimplification X S) :
    ∃ (J : Type) (_ : Finite J) (f : J → C), (∀ j, Simple (f j) ∨ IsZero (f j)) ∧
      Nonempty (S ≅ ⨁ f) := by
  obtain ⟨F, hF, ⟨e⟩⟩ := h
  exact ⟨Finset.Ico F.lo F.hi, inferInstance, fun p => F.gr p, fun p => hF p, ⟨e.symm⟩⟩

/-- Degenerate case: a semisimplification of a zero object is zero.
Catalogue: rt-def-jordan-h-lder-constituents-semisimplification. -/
theorem isZero_of_isSemisimplification {X S : C} (hX : IsZero X)
    (h : IsSemisimplification X S) : IsZero S := by
  obtain ⟨F, -, ⟨e⟩⟩ := h
  exact (isZero_assocGraded_of_isZero hX F).of_iso e.symm

/-- The filtration `X ⊇ B ⊇ 0` of `X ≅ A ⊞ B`, with `F^1 = B` (through `biprod.inr`). -/
noncomputable def biprodFiltration {X A B : C} (e : X ≅ A ⊞ B) : FiniteFiltration X where
  step p := if p ≤ 0 then ⊤ else if p ≤ 1 then Subobject.mk (biprod.inr ≫ e.inv) else ⊥
  antitone p q h := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | (exfalso; omega)
  lo := 0
  hi := 2
  step_lo := by simp only [le_refl, ↓reduceIte]
  step_hi := by simp only [Int.reduceLE, ↓reduceIte]

lemma biprodFiltration_step_zero {X A B : C} (e : X ≅ A ⊞ B) :
    (biprodFiltration e).step 0 = ⊤ := by
  show (if (0 : ℤ) ≤ 0 then ⊤ else
    if (0 : ℤ) ≤ 1 then Subobject.mk (biprod.inr ≫ e.inv) else ⊥) = _
  rw [if_pos le_rfl]

lemma biprodFiltration_step_one {X A B : C} (e : X ≅ A ⊞ B) :
    (biprodFiltration e).step (0 + 1) = Subobject.mk (biprod.inr ≫ e.inv) := by
  show (if (0 : ℤ) + 1 ≤ 0 then ⊤ else
    if (0 : ℤ) + 1 ≤ 1 then Subobject.mk (biprod.inr ≫ e.inv) else ⊥) = _
  rw [if_neg (by omega), if_pos (by omega)]

lemma biprodFiltration_step_two {X A B : C} (e : X ≅ A ⊞ B) :
    (biprodFiltration e).step (1 + 1) = ⊥ := by
  show (if (1 : ℤ) + 1 ≤ 0 then ⊤ else
    if (1 : ℤ) + 1 ≤ 1 then Subobject.mk (biprod.inr ≫ e.inv) else ⊥) = _
  rw [if_neg (by omega), if_neg (by omega)]

/-- `Gr^0 = X / B ≅ A`. -/
lemma biprodFiltration_gr_zero {X A B : C} (e : X ≅ A ⊞ B) :
    Nonempty ((biprodFiltration e).gr 0 ≅ A) := by
  obtain ⟨e₀⟩ := cokernel_ofLE_congr (B' := ⊤) _ le_top (biprodFiltration_step_one e)
    (biprodFiltration_step_zero e)
  obtain ⟨e₁⟩ := cokernel_ofLE_top (Subobject.mk (biprod.inr ≫ e.inv)) ⊤ le_top rfl
  exact ⟨e₀ ≪≫ e₁ ≪≫
    cokernel.mapIso _ (biprod.inr ≫ e.inv) (Subobject.underlyingIso _) (Iso.refl _)
      (by rw [Iso.refl_hom, Category.comp_id, Subobject.underlyingIso_hom_comp_eq_mk]) ≪≫
    cokernel.mapIso _ biprod.inr (Iso.refl _) e
      (by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.refl_hom,
        Category.id_comp]) ≪≫
    (colimit.isColimit _).coconePointUniqueUpToIso (biprod.isCokernelInrCokernelFork A B)⟩

/-- `Gr^1 = B / 0 ≅ B`. -/
lemma biprodFiltration_gr_one {X A B : C} (e : X ≅ A ⊞ B) :
    Nonempty ((biprodFiltration e).gr 1 ≅ B) := by
  obtain ⟨e₀⟩ := cokernel_ofLE_bot _ _ ((biprodFiltration e).antitone
    (show (1 : ℤ) ≤ 1 + 1 by omega)) (biprodFiltration_step_two e)
  have h1 : (biprodFiltration e).step 1 = Subobject.mk (biprod.inr ≫ e.inv) :=
    biprodFiltration_step_one e
  exact ⟨e₀ ≪≫ Subobject.underlying.mapIso (eqToIso h1) ≪≫ Subobject.underlyingIso _⟩

/-- A filtration with bounds `0`, `2`, `Gr^0 ≅ A` and `Gr^1 ≅ B` has `gr(X) ≅ A ⊞ B`. -/
lemma assocGraded_iso_biprod {X A B : C} (F : FiniteFiltration X) (hlo : F.lo = 0)
    (hhi : F.hi = 2) (eA : F.gr 0 ≅ A) (eB : F.gr 1 ≅ B) : Nonempty (F.assocGraded ≅ A ⊞ B) := by
  let f : Finset.Ico F.lo F.hi → C := fun q => F.gr q
  let j₀ : Finset.Ico F.lo F.hi := ⟨0, by rw [hlo, hhi]; decide⟩
  let j₁ : Finset.Ico F.lo F.hi := ⟨1, by rw [hlo, hhi]; decide⟩
  have h01 : j₀ ≠ j₁ := fun h => zero_ne_one (congrArg Subtype.val h)
  have hj : ∀ j, j = j₀ ∨ j = j₁ := fun ⟨p, hp⟩ => by
    rw [hlo, hhi, Finset.mem_Ico] at hp
    rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  refine ⟨(Iso.mk (biprod.lift (biproduct.π f j₀ ≫ eA.hom) (biproduct.π f j₁ ≫ eB.hom))
    (biprod.desc (eA.inv ≫ biproduct.ι f j₀) (eB.inv ≫ biproduct.ι f j₁)) ?_ ?_ : ⨁ f ≅ _)⟩
  · refine biproduct.hom_ext' _ _ fun j => ?_
    rw [biprod.lift_desc, Preadditive.comp_add, Category.comp_id]
    rcases hj j with rfl | rfl
    · simp only [Category.assoc, Iso.hom_inv_id_assoc, biproduct.ι_π_self_assoc,
        biproduct.ι_π_ne_assoc _ h01, zero_comp, add_zero]
    · simp only [Category.assoc, Iso.hom_inv_id_assoc, biproduct.ι_π_self_assoc,
        biproduct.ι_π_ne_assoc _ h01.symm, zero_comp, zero_add]
  · apply biprod.hom_ext' <;> apply biprod.hom_ext
    · simp only [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst,
        biproduct.ι_π_self_assoc, Iso.inv_hom_id, Category.comp_id, biprod.inl_fst]
    · simp only [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd,
        biproduct.ι_π_ne_assoc _ h01, zero_comp, comp_zero, Category.comp_id, biprod.inl_snd]
    · simp only [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst,
        biproduct.ι_π_ne_assoc _ h01.symm, zero_comp, comp_zero, Category.comp_id, biprod.inr_fst]
    · simp only [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd,
        biproduct.ι_π_self_assoc, Iso.inv_hom_id, Category.comp_id, biprod.inr_snd]

/-- Test (already semisimple): an object isomorphic to `A ⊞ B` with `A`, `B` simple is its own
semisimplification, through `X ⊇ B ⊇ 0`; catches a semisimplification keeping only one graded
piece, or a Jordan–Hölder condition that forbids zero pieces.
Catalogue: rt-def-jordan-h-lder-constituents-semisimplification. -/
theorem isSemisimplification_of_iso_biprod {X A B : C} [Simple A] [Simple B] (e : X ≅ A ⊞ B) :
    IsSemisimplification X X := by
  obtain ⟨eA⟩ := biprodFiltration_gr_zero e
  obtain ⟨eB⟩ := biprodFiltration_gr_one e
  obtain ⟨eg⟩ := assocGraded_iso_biprod (biprodFiltration e) rfl rfl eA eB
  refine ⟨biprodFiltration e, fun p => ?_, ⟨eg ≪≫ e.symm⟩⟩
  by_cases h0 : p = 0
  · subst h0; exact Or.inl (Simple.of_iso eA)
  by_cases h1 : p = 1
  · subst h1; exact Or.inl (Simple.of_iso eB)
  refine Or.inr (isZero_gr_of_lt_lo_or_hi_le _ p ?_)
  show p < 0 ∨ 2 ≤ p
  omega

/-- A direct sum of two simple objects is its own semisimplification.
Catalogue: rt-def-jordan-h-lder-constituents-semisimplification. -/
theorem isSemisimplification_biprod (A B : C) [Simple A] [Simple B] :
    IsSemisimplification (A ⊞ B) (A ⊞ B) :=
  isSemisimplification_of_iso_biprod (Iso.refl _)

/-- Non-instance: a simple object is not Jordan equivalent to a zero object; catches a Jordan
equivalence that ignores the object (e.g. "both have some finite filtration").
Catalogue: rt-def-semisimplified-cohomology-class. -/
theorem not_jordanEquivalent_simple_zero {X Y : C} [Simple X] (hY : IsZero Y) :
    ¬ JordanEquivalent X Y := by
  rintro ⟨S, ⟨F, -, ⟨e⟩⟩, hYS⟩
  exact Simple.not_isZero X
    (isZero_of_isZero_assocGraded F ((isZero_of_isSemisimplification hY hYS).of_iso e))

/-- A finite filtration of a simple object jumps exactly once, inside `[lo, hi)`. -/
lemma exists_jump_of_simple (X : C) [Simple X] (F : FiniteFiltration X) :
    ∃ p ∈ Finset.Ico F.lo F.hi, F.step p = ⊤ ∧ F.step (p + 1) = ⊥ := by
  classical
  have hne : (⊤ : Subobject X) ≠ ⊥ := top_ne_bot
  have hex : ∃ n : ℕ, F.step (F.lo + n) ≠ ⊤ := by
    by_cases hle : F.lo ≤ F.hi
    · refine ⟨(F.hi - F.lo).toNat, ?_⟩
      rw [show F.lo + ((F.hi - F.lo).toNat : ℤ) = F.hi by omega, F.step_hi]
      exact hne.symm
    · exfalso
      have := F.antitone (show F.hi ≤ F.lo by omega)
      rw [F.step_lo, F.step_hi] at this
      exact hne (le_bot_iff.mp this)
  have hm : F.step (F.lo + Nat.find hex) ≠ ⊤ := Nat.find_spec hex
  have hm0 : Nat.find hex ≠ 0 := fun h => by
    rw [h, Int.natCast_zero, add_zero, F.step_lo] at hm
    exact hm rfl
  have hp : F.step (F.lo + Nat.find hex - 1) = ⊤ := by
    have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [not_not, show F.lo + ((Nat.find hex - 1 : ℕ) : ℤ) = F.lo + Nat.find hex - 1 by omega]
      at this
    exact this
  have hp1 : F.step (F.lo + Nat.find hex - 1 + 1) = ⊥ := by
    rw [sub_add_cancel]
    exact (IsSimpleOrder.eq_bot_or_eq_top _).resolve_right hm
  refine ⟨F.lo + Nat.find hex - 1, Finset.mem_Ico.mpr ⟨by omega, ?_⟩, hp, hp1⟩
  by_contra h
  have := F.antitone (show F.hi ≤ F.lo + Nat.find hex - 1 by omega)
  rw [hp, F.step_hi] at this
  exact hne (le_bot_iff.mp this)

/-- Test (Simpson, in full form): every finite filtration of a simple object `X` has
`gr(X) ≅ X`; catches an associated graded over the wrong index range or built from kernels.
Catalogue: rt-con-associated-graded-jordan-h-lder-filtration. -/
theorem assocGraded_of_simple (X : C) [Simple X] (F : FiniteFiltration X) :
    Nonempty (F.assocGraded ≅ X) := by
  obtain ⟨p, hpI, hp, hp1⟩ := exists_jump_of_simple X F
  obtain ⟨e⟩ := assocGraded_iso_of_isZero F p hpI fun q hq => by
    refine isZero_cokernel_ofLE_of_eq _ _ _ ?_
    rcases lt_or_gt_of_ne hq with h | h
    · have h1 := F.antitone (show q + 1 ≤ p by omega)
      have h2 := F.antitone (show q ≤ p by omega)
      rw [hp] at h1 h2
      rw [eq_top_iff.mpr h1, eq_top_iff.mpr h2]
    · have h1 := F.antitone (show p + 1 ≤ q + 1 by omega)
      have h2 := F.antitone (show p + 1 ≤ q by omega)
      rw [hp1] at h1 h2
      rw [eq_bot_iff.mpr h1, eq_bot_iff.mpr h2]
  obtain ⟨e'⟩ := cokernel_ofLE_bot_top _ _ (F.antitone (by omega)) hp1 hp
  exact ⟨e ≪≫ e'⟩

/-- A semisimplification of a simple object is isomorphic to it: catches a semisimplification
relation that is not determined by the object.
Catalogue: rt-def-jordan-h-lder-constituents-semisimplification. -/
theorem iso_of_isSemisimplification_simple {X S : C} [Simple X]
    (h : IsSemisimplification X S) : Nonempty (S ≅ X) := by
  obtain ⟨F, -, ⟨e⟩⟩ := h
  obtain ⟨e'⟩ := assocGraded_of_simple X F
  exact ⟨e.symm ≪≫ e'⟩

/-- Jordan-equivalent simple objects are isomorphic: catches a Jordan equivalence coarser than
⸢common semisimplification⸣ (e.g. same number of constituents).
Catalogue: rt-def-semisimplified-cohomology-class. -/
theorem iso_of_jordanEquivalent_simple {X Y : C} [Simple X] [Simple Y]
    (h : JordanEquivalent X Y) : Nonempty (X ≅ Y) := by
  obtain ⟨S, hX, hY⟩ := h
  obtain ⟨eX⟩ := iso_of_isSemisimplification_simple hX
  obtain ⟨eY⟩ := iso_of_isSemisimplification_simple hY
  exact ⟨eX.symm ≪≫ eY⟩

/-- Under (*), an object all of whose compact subobjects are zero is zero: catches (*) asking only
that the colimit of compact subobjects exists, or a cocone with zero legs.
Catalogue: rt-def-condition-category-generation-compact-subobjects. -/
theorem isZero_of_isGeneratedByCompactSubobjects (hC : IsGeneratedByCompactSubobjects C) (X : C)
    (h : ∀ P : Subobject X, IsDirectSumCompact (P : C) → IsZero (P : C)) : IsZero X :=
  (IsZero.iff_id_eq_zero X).mpr <|
    (hC X).some.hom_ext fun P => (h P.1 P.2).eq_of_src _ _

/-- Degenerate case: a zero object is compact (`Hom(0, -)` is the zero functor, which preserves
all direct sums); catches the `Type`-valued Hom functor, under which compactness never holds
(the empty coproduct in `Type` is empty, `Hom(0, 0)` is a point).
Catalogue: rt-def-condition-category-generation-compact-subobjects. -/
theorem isDirectSumCompact_of_isZero {X : C} (hX : IsZero X) : IsDirectSumCompact X := by
  have hz : ∀ Y : C, IsZero ((preadditiveCoyoneda.obj (Opposite.op X)).obj Y) := fun Y =>
    @AddCommGrpCat.isZero_of_subsingleton _ ⟨fun a b => hX.eq_of_src a b⟩
  intro J
  refine ⟨fun {K} => ⟨fun {c} _ => ⟨?_⟩⟩⟩
  exact
    { desc := fun _ => 0
      fac := fun _ _ => (hz _).eq_of_src _ _
      uniq := fun _ _ _ => (hz _).eq_of_src _ _ }

/-- Compactness (`Hom(X, -)` commutes with direct sums) is invariant under isomorphism. -/
lemma isDirectSumCompact_of_iso {X Y : C} (e : X ≅ Y) (hX : IsDirectSumCompact X) :
    IsDirectSumCompact Y := fun J =>
  have := hX J
  preservesColimitsOfShape_of_natIso (preadditiveCoyoneda.mapIso e.symm.op)

/-- A compact object is the colimit of its compact subobjects (`⊤` is terminal in the diagram):
catches a diagram or cocone that is not the inclusions of the compact subobjects.
Catalogue: rt-def-condition-category-generation-compact-subobjects. -/
theorem compactSubobjectsCocone_isColimit (X : C) (hX : IsDirectSumCompact X) :
    Nonempty (IsColimit (compactSubobjectsCocone X)) := by
  have hiso : IsIso (⊤ : Subobject X).arrow := (Subobject.isIso_arrow_iff_eq_top _).mpr rfl
  let e : ((⊤ : Subobject X) : C) ≅ X := asIso (⊤ : Subobject X).arrow
  let top : {P : Subobject X // IsDirectSumCompact (P : C)} :=
    ⟨⊤, isDirectSumCompact_of_iso e.symm hX⟩
  have tX : IsTerminal top :=
    IsTerminal.ofUniqueHom (fun P => homOfLE (le_top : P.1 ≤ ⊤))
      fun _ _ => Subsingleton.elim _ _
  exact ⟨(colimitOfDiagramTerminal tX _).ofIsoColimit
    (Cocone.ext e fun P => by
      dsimp [compactSubobjectsCocone, compactSubobjectsDiagram]
      exact Subobject.underlying_arrow _)⟩

/-- Admitting case: a category all of whose objects are compact satisfies (*).
Catalogue: rt-def-condition-category-generation-compact-subobjects. -/
theorem isGeneratedByCompactSubobjects_of_forall_isDirectSumCompact
    (h : ∀ X : C, IsDirectSumCompact X) : IsGeneratedByCompactSubobjects C :=
  fun X => compactSubobjectsCocone_isColimit X (h X)

/-- Exclusion: the infinite direct sum `ℚ^(ℕ)` is not compact in `ModuleCat ℚ`. The morphisms
`φ : ℚ^(ℕ) ⟶ ∐_{n : ℕ} ℚ` killed by all but finitely many projections form a subgroup containing
the image of every leg `Hom(ℚ^(ℕ), ℚ) → Hom(ℚ^(ℕ), ∐ ℚ)`; if `Hom(ℚ^(ℕ), -)` preserved the
coproduct they would be all morphisms, but `single n 1 ↦ ιₙ 1` is not among them. Catches a
compactness predicate that holds for every object (e.g. `IsDirectSumCompact X := True`).
Catalogue: rt-def-condition-category-generation-compact-subobjects. -/
theorem not_isDirectSumCompact_finsupp :
    ¬ IsDirectSumCompact (ModuleCat.of ℚ (ℕ →₀ ℚ)) := by
  intro hX
  let X := ModuleCat.of ℚ (ℕ →₀ ℚ)
  let f : ℕ → ModuleCat.{0} ℚ := fun _ => ModuleCat.of ℚ ℚ
  let π : ℕ → (∐ f ⟶ ModuleCat.of ℚ ℚ) := fun n =>
    Sigma.desc fun j => if j = n then 𝟙 _ else 0
  let G := preadditiveCoyoneda.obj (Opposite.op X)
  have := hX ℕ
  have hc := isColimitOfPreserves G (colimit.isColimit (Discrete.functor f))
  let H : AddSubgroup (X ⟶ ∐ f) :=
    { carrier := {φ | ∃ N, ∀ n, N ≤ n → φ ≫ π n = 0}
      zero_mem' := ⟨0, fun n _ => zero_comp⟩
      add_mem' := by
        rintro φ ψ ⟨N, hN⟩ ⟨M, hM⟩
        exact ⟨max N M, fun n hn => by
          rw [Preadditive.add_comp, hN n (le_of_max_le_left hn),
            hM n (le_of_max_le_right hn), add_zero]⟩
      neg_mem' := by
        rintro φ ⟨N, hN⟩
        exact ⟨N, fun n hn => by rw [Preadditive.neg_comp, hN n hn, neg_zero]⟩ }
  have key : ∀ j (h : X ⟶ f j), h ≫ Sigma.ι f j ∈ H := fun j h =>
    ⟨j + 1, fun n hn => by rw [Category.assoc, Sigma.ι_desc, if_neg (by omega), comp_zero]⟩
  have hq : AddCommGrpCat.ofHom (QuotientAddGroup.mk' H) = 0 := by
    refine hc.hom_ext fun ⟨j⟩ => ?_
    ext h
    exact (QuotientAddGroup.eq_zero_iff _).mpr (key j h)
  let g : X ⟶ ∐ f := ModuleCat.ofHom
    (Finsupp.linearCombination ℚ fun n => (Sigma.ι f n).hom (1 : ℚ))
  obtain ⟨N, hN⟩ : g ∈ H :=
    (QuotientAddGroup.eq_zero_iff g).mp (congrArg (fun q => q.hom g) hq)
  have h1 : (g ≫ π N).hom (Finsupp.single N 1) = 1 := by
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      Finsupp.linearCombination_single, one_smul, ← LinearMap.comp_apply,
      ← ModuleCat.hom_comp, Sigma.ι_desc, if_pos rfl, ModuleCat.hom_id, LinearMap.id_apply]
  rw [hN N le_rfl, ModuleCat.hom_zero, LinearMap.zero_apply] at h1
  exact zero_ne_one h1

/-- The full flag `ℚ² ⊇ ℚ e₁ ⊇ 0` of `ℚ ⊞ ℚ` in `ModuleCat ℚ` (Deligne, Weil II, (0.10)). -/
noncomputable def rationalFlagFiltration :
    FiniteFiltration (ModuleCat.of ℚ ℚ ⊞ ModuleCat.of ℚ ℚ) :=
  biprodFiltration (Iso.refl _)

end JordanHolderSanity

namespace RepresentationSemisimplificationSanity

open JordanHolderSanity

attribute [local instance] Abelian.hasFiniteBiproducts

universe w u' v'

variable {k : Type u'} {G : Type v'} [Field k] [Group G]

/-- Test (Simpson): an irreducible representation is its own semisimplification; catches an
empty relation or one formed from subrepresentations.
Catalogue: rt-def-semisimplification. -/
theorem isSemisimplification_self_of_simple {V : Type w} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) [Simple (Rep.of ρ)] : ρ.IsSemisimplification ρ :=
  isSemisimplification_self (Rep.of ρ)

/-- The semisimplification of a representation is a finite direct sum of irreducible (or zero)
representations: catches ⸢isomorphic to ρ⸣ (ρ need not be semisimple).
Catalogue: rt-def-semisimplification. -/
theorem isSemisimplification_semisimple_rep {V W : Type w} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {ρ : Representation k G V} {σ : Representation k G W}
    (h : ρ.IsSemisimplification σ) :
    ∃ (J : Type) (_ : Finite J) (f : J → Rep.{w} k G),
      (∀ j, Simple (f j) ∨ IsZero (f j)) ∧ Nonempty (Rep.of σ ≅ ⨁ f) :=
  isSemisimplification_semisimple h

/-- Test (already semisimple): a representation that is a direct sum of two irreducible
representations is its own semisimplification.
Catalogue: rt-def-semisimplification. -/
theorem isSemisimplification_self_of_iso_biprod {V : Type w} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) {A B : Rep.{w} k G} [Simple A] [Simple B]
    (e : Rep.of ρ ≅ A ⊞ B) : ρ.IsSemisimplification ρ :=
  isSemisimplification_of_iso_biprod e

/-- Degenerate case: the semisimplification of the zero representation is zero.
Catalogue: rt-def-semisimplification. -/
theorem isZero_of_isSemisimplification_rep {V W : Type w} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {ρ : Representation k G V} {σ : Representation k G W}
    (hρ : IsZero (Rep.of ρ)) (h : ρ.IsSemisimplification σ) : IsZero (Rep.of σ) :=
  isZero_of_isSemisimplification hρ h

/-- Representations with a common semisimplification define the same class: catches a quotient by
isomorphism (conjugacy) or by "σ is a semisimplification of ρ".
Catalogue: rt-def-semisimplified-cohomology-class. -/
theorem mk_eq_of_isSemisimplification {n : ℕ} (ρ σ : Representation k G (Fin n → k))
    (S : Rep.{u'} k G) (hρ : IsSemisimplification (Rep.of ρ) S)
    (hσ : IsSemisimplification (Rep.of σ) S) :
    (Quot.mk _ ρ : Representation.SemisimplifiedCohomologyClass k G n) = Quot.mk _ σ :=
  Quot.sound ⟨S, hρ, hσ⟩

/-- A representation has the class of its semisimplification when that is irreducible.
Catalogue: rt-def-semisimplified-cohomology-class. -/
theorem mk_eq_of_simple {n : ℕ} (ρ σ : Representation k G (Fin n → k)) [Simple (Rep.of σ)]
    (h : ρ.IsSemisimplification σ) :
    (Quot.mk _ ρ : Representation.SemisimplifiedCohomologyClass k G n) = Quot.mk _ σ :=
  mk_eq_of_isSemisimplification ρ σ (Rep.of σ) h (isSemisimplification_self (Rep.of σ))

/-- Degenerate case: in rank zero there is exactly one semisimplified class.
Catalogue: rt-def-semisimplified-cohomology-class. -/
theorem subsingleton_rank_zero :
    Subsingleton (Representation.SemisimplifiedCohomologyClass k G 0) := by
  refine ⟨fun a b => Quot.inductionOn a fun ρ => Quot.inductionOn b fun σ => ?_⟩
  have : ρ = σ := MonoidHom.ext fun g => LinearMap.ext fun v => Subsingleton.elim _ _
  rw [this]

/-- Every representation on `k¹` is irreducible (a simple object of `Rep k G`). -/
lemma simple_of_rank_one (ρ : Representation k G (Fin 1 → k)) : Simple (Rep.of ρ) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro hf h0
      subst h0
      have h1 : 𝟙 (Rep.of ρ) = 0 := by
        rw [← IsIso.inv_hom_id (0 : Y ⟶ Rep.of ρ), comp_zero]
      have := congrArg (fun φ : Rep.of ρ ⟶ Rep.of ρ => φ.hom (fun _ => (1 : k)) 0) h1
      change (1 : k) = 0 at this
      exact one_ne_zero this
    · intro hf
      have hinj : Function.Injective f.hom := (Rep.mono_iff_injective f).1 inferInstance
      obtain ⟨y, hy⟩ : ∃ y, f.hom y ≠ 0 := by
        by_contra! h
        exact hf (Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext h)))
      have hy0 : f.hom y 0 ≠ 0 := fun h =>
        hy (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
      have hsurj : Function.Surjective f.hom := fun z =>
        ⟨(z 0 / f.hom y 0) • y, by
          rw [map_smul]
          funext i
          rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hy0]⟩
      have : IsIso ((forget (Rep k G)).map f) :=
        (isIso_iff_bijective _).mpr ⟨hinj, hsurj⟩
      exact isIso_of_reflects_iso f (forget (Rep k G))

/-- The sign character of `Multiplicative (ZMod 2)` on `ℚ¹`. -/
def signRep : Representation ℚ (Multiplicative (ZMod 2)) (Fin 1 → ℚ) where
  toFun g := if g = 1 then LinearMap.id else -LinearMap.id
  map_one' := if_pos rfl
  map_mul' a b := by
    have h : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = Multiplicative.ofAdd 1 := fun g => by
      have : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases this (Multiplicative.toAdd g) with h | h
      · exact Or.inl (by rw [← ofAdd_toAdd g, h]; rfl)
      · exact Or.inr (by rw [← ofAdd_toAdd g, h])
    have hg : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide
    have h2 : (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) = 1 := by
      decide
    rcases h a with rfl | rfl <;> rcases h b with rfl | rfl
    · rw [one_mul, if_pos rfl]; ext; simp
    · rw [one_mul, if_pos rfl, if_neg hg]; ext; simp
    · rw [mul_one, if_pos rfl, if_neg hg]; ext; simp
    · rw [h2, if_pos rfl, if_neg hg]; ext; simp

/-- The equivalence generated by Jordan equivalence on rank one is contained in isomorphism
(rank-one representations are simple). -/
lemma iso_of_eqvGen_rank_one {ρ σ : Representation k G (Fin 1 → k)}
    (hr : Relation.EqvGen (fun ρ σ : Representation k G (Fin 1 → k) =>
      JordanEquivalent (Rep.of ρ) (Rep.of σ)) ρ σ) : Nonempty (Rep.of ρ ≅ Rep.of σ) := by
  induction hr with
  | rel x y hxy =>
    have := simple_of_rank_one x
    have := simple_of_rank_one y
    exact iso_of_jordanEquivalent_simple hxy
  | refl x => exact ⟨Iso.refl _⟩
  | symm x y _ ih => exact ⟨ih.some.symm⟩
  | trans x y z _ _ ih₁ ih₂ => exact ⟨ih₁.some ≪≫ ih₂.some⟩

/-- Non-instance (class-level separation): the trivial and the sign character of
`Multiplicative (ZMod 2)` on `ℚ¹` have different semisimplified classes; catches a quotient that
forgets the representation (e.g. by dimension or by "both have a semisimplification").
Catalogue: rt-def-semisimplified-cohomology-class. -/
theorem trivial_ne_sign :
    (Quot.mk _ (Representation.trivial ℚ (Multiplicative (ZMod 2)) (Fin 1 → ℚ)) :
      Representation.SemisimplifiedCohomologyClass ℚ (Multiplicative (ZMod 2)) 1) ≠
      Quot.mk _ signRep := by
  intro h
  obtain ⟨e⟩ := iso_of_eqvGen_rank_one (Quot.eqvGen_exact h)
  have hg : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide
  have hc := Rep.hom_comm_apply e.hom (Multiplicative.ofAdd 1) (fun _ => (1 : ℚ))
  have h0 : e.hom.hom (fun _ => (1 : ℚ)) = 0 := by
    simp only [Representation.trivial_apply, signRep, MonoidHom.coe_mk,
      OneHom.coe_mk, if_neg hg, LinearMap.neg_apply, LinearMap.id_apply] at hc
    funext i
    have := congrFun hc i
    simp only [Pi.neg_apply] at this
    change _ = (0 : ℚ)
    generalize (e.hom.hom fun _ => (1 : ℚ)) i = a at this ⊢
    linarith
  have := Rep.inv_hom_apply _ _ e (fun _ => (1 : ℚ))
  rw [h0, map_zero] at this
  exact one_ne_zero (congrFun this 0).symm

end RepresentationSemisimplificationSanity
